#include <ctype.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>

#include "shandalar/magic_pe_runtime.h"
#include "magic_pe_image.h"


_Static_assert(sizeof(void *) == 4, "MAGIC.EXE requires 32-bit pointers.");
_Static_assert(sizeof(uintptr_t) == 4, "MAGIC.EXE requires 32-bit uintptr_t.");

_Static_assert(sizeof(void *) == 4, "MAGIC.EXE requires 32-bit pointers.");
_Static_assert(sizeof(uintptr_t) == 4, "MAGIC.EXE requires 32-bit uintptr_t.");

static uint8_t *g_ReservedBase;   /* 0x400000 reservation from constructor */

__attribute__((constructor)) void MagicPe_EarlyRuntimeInit(void)
{
    /* Reserve magic_image.bin's required base (0x400000) as early as possible,
     * before any other allocation can grab it. magic_image.bin has NO relocations
     * (neither does original Magic.exe), so all absolute 0x4xxxxxxx addresses
     * are only correct when loaded at exactly 0x400000 (g_ImageOffset == 0).
     * We reserve here and attempt to commit it in MagicPe_LoadImage.
     * If someone else already occupies this address (as we see on Windows),
     * the commit will fail and we'll load at a safe fallback. */
    g_ReservedBase = VirtualAlloc(
        (LPVOID)(uintptr_t)MAGIC_PE_IMAGE_BASE,
        MAGIC_PE_VIRTUAL_SIZE,
        MEM_RESERVE,
        PAGE_READWRITE
    );
}

static HINSTANCE g_Instance;
static uint8_t *g_Image;
static uintptr_t g_ImageOffset;
static unsigned int g_TraceFlags;

static FARPROC g_MessageBoxA_target = NULL;
static FARPROC g_MessageBoxW_target = NULL;
static unsigned char g_MessageBoxA_prologue[5] = {0};
static unsigned char g_MessageBoxW_prologue[5] = {0};
static int g_MessageBoxA_hooked = 0;

/* Executable 1-byte "ret" stub page, patched into unresolved IAT slots so an
 * indirect call/jmp through a missing import lands on `ret` (cleanly returning
 * to the caller) instead of jumping into a low non-executable RVA. */
static uint8_t *g_IatStub = NULL;
static int g_MessageBoxW_hooked = 0;

enum {
    MAGIC_PE_TRACE_IMPORTS = 1u << 0,
    MAGIC_PE_TRACE_CALLS = 1u << 1,
    MAGIC_PE_TRACE_FILES = 1u << 2,
    MAGIC_PE_TRACE_RESOURCES = 1u << 3
};

extern uintptr_t MagicPe_ResolveRecoveredCallable(RecoveredCode32 address);
extern int __cdecl MagicRecovered_WinMain(HINSTANCE instance,
                                           HINSTANCE previous_instance,
                                           LPSTR command_line,
                                           int show_state);

static int MagicPe_LoadImage(void);
static int MagicPe_ModuleDirectory(char *buffer, size_t size);
static int MagicPe_IsExecutableAddress(uintptr_t address);

/* Runtime-side logging that writes to the same log files as WinMain */
static void winmain_log_runtime(const char *msg)
{
    /* Primary target: %TEMP%\\magic_steps.log (matches winmain_log priority) */
    char temp_path[MAX_PATH];
    DWORD temp_len = GetTempPathA((DWORD)sizeof(temp_path), temp_path);
    if (temp_len != 0 && temp_len < (DWORD)sizeof(temp_path)) {
        char log_path[MAX_PATH];
        snprintf(log_path, sizeof(log_path), "%smagic_steps.log", temp_path);
        FILE *f = fopen(log_path, "a");
        if (f != NULL) {
            fprintf(f, "%s\n", msg);
            fclose(f);
            return;
        }
    }
    /* Fallback: C:\\magic_steps.log */
    FILE *f = fopen("C:\\magic_steps.log", "a");
    if (f != NULL) {
        fprintf(f, "%s\n", msg);
        fclose(f);
        return;
    }
    /* Final fallback: magic_steps.log beside EXE */
    char exe_path[MAX_PATH];
    DWORD len = GetModuleFileNameA(NULL, exe_path, (DWORD)sizeof(exe_path));
    if (len != 0 && len < (DWORD)sizeof(exe_path)) {
        char *sep = strrchr(exe_path, '\\');
        if (sep == NULL) sep = strrchr(exe_path, '/');
        if (sep != NULL) {
            *sep = '\0';
            char log_path[MAX_PATH];
            snprintf(log_path, sizeof(log_path), "%s\\magic_steps.log", exe_path);
            f = fopen(log_path, "a");
            if (f != NULL) {
                fprintf(f, "%s\n", msg);
                fclose(f);
            }
        }
    }
}

static uint32_t MagicPe_Crc32(const uint8_t *data, size_t size)
{
    uint32_t value = 0xffffffffu;
    for (size_t index = 0; index < size; ++index) {
        value ^= data[index];
        for (unsigned int bit = 0; bit < 8; ++bit) {
            uint32_t mask = 0u - (value & 1u);
            value = (value >> 1) ^ (0xedb88320u & mask);
        }
    }
    return ~value;
}

static void MagicPe_LogToFileInternal(const char *message)
{
    SYSTEMTIME st;
    GetLocalTime(&st);
    char timestamp[64];
    snprintf(timestamp, sizeof(timestamp),
             "[%04u-%02u-%02u %02u:%02u:%02u] ",
             st.wYear, st.wMonth, st.wDay,
             st.wHour, st.wMinute, st.wSecond);

    char full_message[2048];
    snprintf(full_message, sizeof(full_message), "%s%s", timestamp, message);

    OutputDebugStringA(full_message);
    OutputDebugStringA("\n");

    /* Try beside EXE, then %TEMP%, then C:\ root, then CWD - never crash */
    char exe_path[MAX_PATH];
    DWORD len = GetModuleFileNameA(NULL, exe_path, (DWORD)sizeof(exe_path));
    if (len != 0 && len < (DWORD)sizeof(exe_path)) {
        char *sep = strrchr(exe_path, '\\');
        if (sep == NULL) sep = strrchr(exe_path, '/');
        if (sep != NULL) {
            *sep = '\0';
            char log_path[MAX_PATH];
            snprintf(log_path, sizeof(log_path), "%s\\magic_errors.log", exe_path);
            FILE *f = fopen(log_path, "a");
            if (f != NULL) {
                fprintf(f, "%s\n", full_message);
                fclose(f);
                return;
            }
        }
    }

    char temp_path[MAX_PATH];
    if (GetTempPathA((DWORD)sizeof(temp_path), temp_path) != 0) {
        char log_path[MAX_PATH];
        snprintf(log_path, sizeof(log_path), "%smagic_errors.log", temp_path);
        FILE *f = fopen(log_path, "a");
        if (f != NULL) {
            fprintf(f, "%s\n", full_message);
            fclose(f);
            return;
        }
    }

    FILE *f = fopen("C:\\magic_errors.log", "a");
    if (f != NULL) {
        fprintf(f, "%s\n", full_message);
        fclose(f);
        return;
    }

    f = fopen("magic_errors.log", "a");
    if (f != NULL) {
        fprintf(f, "%s\n", full_message);
        fclose(f);
    }
}

void MagicPe_LogToFile(const char *message)
{
    MagicPe_LogToFileInternal(message);
}

void MagicPe_LogStartup(void)
{
    char exe_path[MAX_PATH];
    GetModuleFileNameA(NULL, exe_path, (DWORD)sizeof(exe_path));
    char msg[1024];
    snprintf(msg, sizeof(msg), "=== MAGIC PE STARTUP ===");
    MagicPe_LogToFileInternal(msg);
    snprintf(msg, sizeof(msg), "EXE path: %s", exe_path);
    MagicPe_LogToFileInternal(msg);
}

static unsigned int MagicPe_ReadTraceFlags(void)
{
    char value[128];
    DWORD length = GetEnvironmentVariableA(
        "SHANDALAR_PE_TRACE", value, (DWORD)sizeof(value));
    if (length == 0 || length >= sizeof(value)) {
        return 0;
    }
    unsigned int flags = 0;
    for (char *token = strtok(value, ","); token != NULL;
         token = strtok(NULL, ",")) {
        if (_stricmp(token, "imports") == 0) {
            flags |= MAGIC_PE_TRACE_IMPORTS;
        } else if (_stricmp(token, "calls") == 0) {
            flags |= MAGIC_PE_TRACE_CALLS;
        } else if (_stricmp(token, "files") == 0) {
            flags |= MAGIC_PE_TRACE_FILES;
        } else if (_stricmp(token, "resources") == 0) {
            flags |= MAGIC_PE_TRACE_RESOURCES;
        } else if (_stricmp(token, "all") == 0) {
            flags = 0xffffffffu;
        }
    }
    return flags;
}

static int MagicPe_ShouldBreak(void)
{
    char value[8];
    DWORD length = GetEnvironmentVariableA(
        "SHANDALAR_PE_BREAK_ON_ERROR", value, (DWORD)sizeof(value));
    if (length == 0 || length >= sizeof(value)) {
        return 0;
    }
    return _stricmp(value, "1") == 0 || _stricmp(value, "true") == 0 ||
           _stricmp(value, "yes") == 0;
}

uintptr_t __cdecl MagicPe_Assert(const char *expression, const char *file,
                                 unsigned int line)
{
    char msg[512];
    snprintf(msg, sizeof(msg),
        "MAGIC PE: assertion '%s' failed at %s:%u.",
        expression == NULL ? "<unknown>" : expression,
        file == NULL ? "<unknown>" : file,
        line);
    MagicPe_LogToFile(msg);
    if (MagicPe_ShouldBreak()) {
        DebugBreak();
    }
    return 0;
}

static void MagicPe_LogMessage(const char *library, const char *function,
                               HWND hWnd, const char *text_a,
                               const char *caption_a, UINT uType)
{
    char log_message[2048];
    snprintf(
        log_message,
        sizeof(log_message),
        "%s!%s(hWnd=%p text='%s' caption='%s' type=0x%04x)",
        library,
        function,
        (void *)hWnd,
        text_a != NULL ? text_a : "(null)",
        caption_a != NULL ? caption_a : "(null)",
        uType
    );
    MagicPe_LogToFile(log_message);
}

static int WINAPI MagicPe_MessageBoxA_hook(
    HWND hWnd,
    LPCSTR lpText,
    LPCSTR lpCaption,
    UINT uType
)
{
    MagicPe_LogMessage("user32", "MessageBoxA", hWnd, lpText, lpCaption, uType);
    return IDOK; /* simulate "OK clicked", no modal dialog */
}

static int WINAPI MagicPe_MessageBoxW_hook(
    HWND hWnd,
    LPCWSTR lpText,
    LPCWSTR lpCaption,
    UINT uType
)
{
    char text_a[512] = "(null)";
    char caption_a[512] = "(null)";
    if (lpText != NULL) {
        int n = WideCharToMultiByte(CP_UTF8, 0, lpText, -1, text_a, (int)sizeof(text_a), NULL, NULL);
        if (n == 0) {
            snprintf(text_a, sizeof(text_a), "<wide>");
        }
    }
    if (lpCaption != NULL) {
        int n = WideCharToMultiByte(CP_UTF8, 0, lpCaption, -1, caption_a, (int)sizeof(caption_a), NULL, NULL);
        if (n == 0) {
            snprintf(caption_a, sizeof(caption_a), "<wide>");
        }
    }
    MagicPe_LogMessage("user32", "MessageBoxW", hWnd, text_a, caption_a, uType);
    return IDOK;
}

static int MagicPe_HookOne(FARPROC *target, unsigned char prologue[5], int *hooked,
                           void *hook_fn, const char *name)
{
    HMODULE user32 = GetModuleHandleA("user32.dll");
    if (user32 == NULL) {
        MagicPe_LogToFile("hook: GetModuleHandleA(user32) failed");
        return -1;
    }
    *target = GetProcAddress(user32, name);
    if (*target == NULL) {
        MagicPe_LogToFile("hook: GetProcAddress failed");
        return -1;
    }
    /* Already patched? */
    if (*(unsigned char *)*target == 0xE9) {
        *hooked = 1;
        char note[128];
        snprintf(note, sizeof(note), "hook: %s already patched", name);
        MagicPe_LogToFile(note);
        return 0;
    }
    memcpy(prologue, *target, 5);

    DWORD old_protect = 0;
    if (!VirtualProtect(*target, 5, PAGE_EXECUTE_READWRITE, &old_protect)) {
        char note[128];
        snprintf(note, sizeof(note), "hook: VirtualProtect(%s) failed gle=%lu", name, GetLastError());
        MagicPe_LogToFile(note);
        return -1;
    }

    uintptr_t hook_addr = (uintptr_t)(FARPROC)hook_fn;
    uintptr_t target_addr = (uintptr_t)*target;
    int32_t rel = (int32_t)(hook_addr - target_addr - 5);
    unsigned char patch[5] = {
        0xE9,
        (unsigned char)(rel & 0xFFu),
        (unsigned char)((rel >> 8) & 0xFFu),
        (unsigned char)((rel >> 16) & 0xFFu),
        (unsigned char)((rel >> 24) & 0xFFu)
    };
    memcpy(*target, patch, 5);

    VirtualProtect(*target, 5, old_protect, &old_protect);
    FlushInstructionCache(GetCurrentProcess(), *target, 5);
    *hooked = 1;
    char note[128];
    snprintf(note, sizeof(note), "hook: %s installed at %p", name, (void *)*target);
    MagicPe_LogToFile(note);
    return 0;
}

int MagicPe_HookMessageBoxes(void)
{
    MagicPe_LogToFile("hook: installing MessageBox detours");
    MagicPe_HookOne(&g_MessageBoxA_target, g_MessageBoxA_prologue, &g_MessageBoxA_hooked,
                    (void *)MagicPe_MessageBoxA_hook, "MessageBoxA");
    MagicPe_HookOne(&g_MessageBoxW_target, g_MessageBoxW_prologue, &g_MessageBoxW_hooked,
                    (void *)MagicPe_MessageBoxW_hook, "MessageBoxW");
    return 0;
}

static void MagicPe_UnhookMessageBoxes(void)
{
    FARPROC targets[2] = {g_MessageBoxA_target, g_MessageBoxW_target};
    unsigned char (*prologues)[5] = (unsigned char (*)[5])&g_MessageBoxA_prologue;
    int *hooked[2] = {&g_MessageBoxA_hooked, &g_MessageBoxW_hooked};
    for (int i = 0; i < 2; ++i) {
        if (!*hooked[i] || targets[i] == NULL) {
            continue;
        }
        DWORD old_protect = 0;
        if (VirtualProtect(targets[i], 5, PAGE_EXECUTE_READWRITE, &old_protect)) {
            memcpy(targets[i], prologues[i], 5);
            VirtualProtect(targets[i], 5, old_protect, &old_protect);
            FlushInstructionCache(GetCurrentProcess(), targets[i], 5);
        }
        *hooked[i] = 0;
    }
}

int MagicPe_ReportError(const char *operation, DWORD error_code)
{
    char message[1024];
    snprintf(
        message,
        sizeof(message),
        "%s failed with Windows error %lu.",
        operation,
        (unsigned long)error_code
    );
    MagicPe_LogToFile(message);
    return -1;
}

static int MagicPe_HasGameData(const char *directory)
{
    char probe[MAX_PATH];
    DWORD attributes;
    if (directory == NULL) {
        return 0;
    }
    attributes = GetFileAttributesA(directory);
    if (attributes == INVALID_FILE_ATTRIBUTES ||
        (attributes & FILE_ATTRIBUTE_DIRECTORY) == 0) {
        return 0;
    }
    if (snprintf(probe, sizeof(probe), "%s\\ADVINTER.pic", directory) < (int)sizeof(probe) &&
        GetFileAttributesA(probe) != INVALID_FILE_ATTRIBUTES) {
        return 1;
    }
    if (snprintf(probe, sizeof(probe), "%s\\advinter.pic", directory) < (int)sizeof(probe) &&
        GetFileAttributesA(probe) != INVALID_FILE_ATTRIBUTES) {
        return 1;
    }
    if (snprintf(probe, sizeof(probe), "%s\\Program\\ADVINTER.pic", directory) < (int)sizeof(probe) &&
        GetFileAttributesA(probe) != INVALID_FILE_ATTRIBUTES) {
        return 1;
    }
    if (snprintf(probe, sizeof(probe), "%s\\Program\\advinter.pic", directory) < (int)sizeof(probe) &&
        GetFileAttributesA(probe) != INVALID_FILE_ATTRIBUTES) {
        return 1;
    }
    return 0;
}

int MagicPe_EnterDataDirectory(void)
{
    char directory[MAX_PATH];
    DWORD length = GetEnvironmentVariableA(
        "SHANDALAR_DATA_DIR_WIN", directory, (DWORD)sizeof(directory));
    if (length == 0 || length >= sizeof(directory)) {
        /* Fall back to the directory the EXE lives in: the documented
         * install is "copy build/pe32/bin/* into the game folder and run
         * MAGIC.EXE there", and ADVINTER.pic sits right next to it. */
        char exe_path[MAX_PATH];
        DWORD exe_length = GetModuleFileNameA(
            g_Instance, exe_path, (DWORD)sizeof(exe_path));
        char *separator = NULL;
        if (exe_length != 0 && exe_length < sizeof(exe_path)) {
            separator = strrchr(exe_path, '\\');
            if (separator == NULL) {
                separator = strrchr(exe_path, '/');
            }
            if (separator != NULL) {
                *separator = '\0';
            }
        }
        if (separator == NULL || !MagicPe_HasGameData(exe_path)) {
            return MagicPe_ReportError(
                "Read SHANDALAR_DATA_DIR_WIN",
                length == 0 ? ERROR_ENVVAR_NOT_FOUND : ERROR_BUFFER_OVERFLOW
            );
        }
        if (snprintf(directory, sizeof(directory), "%s", exe_path) >= (int)sizeof(directory)) {
            return MagicPe_ReportError(
                "Read SHANDALAR_DATA_DIR_WIN", ERROR_BUFFER_OVERFLOW);
        }
    }
    DWORD attributes = GetFileAttributesA(directory);
    if (attributes == INVALID_FILE_ATTRIBUTES ||
        (attributes & FILE_ATTRIBUTE_DIRECTORY) == 0) {
        return MagicPe_ReportError("Validate game data directory", GetLastError());
    }
    if (!SetCurrentDirectoryA(directory)) {
        return MagicPe_ReportError("Enter game data directory", GetLastError());
    }
    if (GetFileAttributesA("ADVINTER.pic") == INVALID_FILE_ATTRIBUTES &&
        GetFileAttributesA("advinter.pic") == INVALID_FILE_ATTRIBUTES) {
        return MagicPe_ReportError("Find ADVINTER.pic", ERROR_FILE_NOT_FOUND);
    }
    return 0;
}

__attribute__((noinline)) static int MagicPe_IsHostImageAddress(uintptr_t address);

/* ---- Crash recovery: double-offset wild jump ---- *
 * When the image must load at a fallback base (g_ImageOffset != 0), a
 * runtime-computed pointer in recovered code can be offset twice, landing
 * at an unmapped address such as 0x800d19b4 (= image VA 0x4d19b4 + 2*offset,
 * inside function 0x4d1950). If the faulting EIP lies in that doubled band,
 * redirect execution to the correctly-offset host address so it runs to
 * completion and returns normally via the existing stack frame. */
/* Map an image VA to its host address. The blob is indexed by
 * (VA - MAGIC_PE_IMAGE_BASE), so host = g_Image + (VA - base). */
#define MAGIC_PE_VA_TO_HOST(va) ((uint32_t)g_Image + ((uint32_t)(va) - MAGIC_PE_IMAGE_BASE))

static LONG WINAPI crash_ve_handler(PEXCEPTION_POINTERS info)
{
    DWORD code = info->ExceptionRecord->ExceptionCode;
    if (code != EXCEPTION_ACCESS_VIOLATION) {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    CONTEXT *ctx = info->ContextRecord;
    uint32_t fault_addr = (uint32_t)info->ExceptionRecord->ExceptionInformation[1];
    uint32_t fault_eip = (uint32_t)ctx->Eip;
    char dbg[512];
    static int g_dumped_once = 0;

    /* Full context + stack slots to understand how EIP became a doubled value.
     * EIP == fault_addr == doubled means an indirect call/jmp used a corrupted
     * pointer (we jumped there, not fetched there): rewind is impossible. */
    snprintf(dbg, sizeof(dbg),
        "[MAGIC] VEH AV eip=0x%08lx fault=0x%08lx esp=0x%08lx ebp=0x%08lx eax=0x%08lx ebx=0x%08lx ecx=0x%08lx edx=0x%08lx esi=0x%08lx edi=0x%08lx",
        (unsigned long)fault_eip, (unsigned long)fault_addr,
        (unsigned long)ctx->Esp, (unsigned long)ctx->Ebp,
        (unsigned long)ctx->Eax, (unsigned long)ctx->Ebx,
        (unsigned long)ctx->Ecx, (unsigned long)ctx->Edx,
        (unsigned long)ctx->Esi, (unsigned long)ctx->Edi);
    OutputDebugStringA(dbg); OutputDebugStringA("\n");
    uint32_t *sp = (uint32_t *)(uintptr_t)ctx->Esp;
    for (int i = 0; i < 16; ++i) {
        uint32_t v = 0xffffffffu;
        /* Safe read via VirtualQuery (no SEH needed with gcc). */
        MEMORY_BASIC_INFORMATION mbi;
        if (VirtualQuery((LPCVOID)(uintptr_t)(sp + i), &mbi, sizeof(mbi)) == sizeof(mbi)
            && mbi.State == MEM_COMMIT
            && (mbi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY))) {
            v = sp[i];
        }
        snprintf(dbg, sizeof(dbg),
            "[MAGIC]   stack[%+d] (0x%08lx) = 0x%08lx%s",
            i * 4, (unsigned long)(ctx->Esp + i * 4), (unsigned long)v,
            (v >= 0x400000u && v < 0x400000u + MAGIC_PE_VIRTUAL_SIZE) ? "  <imgVA" :
            (g_Image && v >= (uint32_t)g_Image && v < (uint32_t)g_Image + MAGIC_PE_VIRTUAL_SIZE) ? "  <host" : "");
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
    }
    if (fault_eip >= (uint32_t)g_Image && fault_eip < (uint32_t)g_Image + MAGIC_PE_VIRTUAL_SIZE) {
        uint8_t *p = (uint8_t *)(uintptr_t)fault_eip;
        char hex[96]; int o = 0;
        for (int i = 0; i < 16; ++i) { o += snprintf(dbg + o, sizeof(dbg) - o, "%02x ", p[i]); }
        snprintf(dbg, sizeof(dbg), "[MAGIC]   eip bytes: %s", hex);
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
    } else {
        snprintf(dbg, sizeof(dbg), "[MAGIC]   eip 0x%08lx NOT in image (wild indirect target)", (unsigned long)fault_eip);
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
    }
    snprintf(dbg, sizeof(dbg), "[MAGIC]   offset=0x%lx img=0x%lx",
        (unsigned long)g_ImageOffset, (unsigned long)(uintptr_t)g_Image);
    OutputDebugStringA(dbg); OutputDebugStringA("\n");

    /* Focused probe: the crashing loop uses tables at imm32 0x56166c (edi) and
     * 0x56260c (edx). Log the runtime contents at both coordinate interpretations
     * so we can tell whether the immediates are bare RVAs (host 0x4056166c /
     * 0x4056260c) or image-VA 0x400000+rva (host 0x4016166c / 0x4016260c). */
    {
        uint32_t probe_addrs[4] = { 0x4016166cu, 0x4056166cu, 0x4016260cu, 0x4056260cu };
        const char *names[4] = { "edi-imga 0x4016166c", "edi-bare 0x4056166c",
                                "edx-imga 0x4016260c", "edx-bare 0x4056260c" };
        for (int q = 0; q < 4; ++q) {
            uint32_t *p = (uint32_t *)(uintptr_t)probe_addrs[q];
            MEMORY_BASIC_INFORMATION mbi;
            int ok = (VirtualQuery((LPCVOID)(uintptr_t)p, &mbi, sizeof(mbi)) == sizeof(mbi)
                      && mbi.State == MEM_COMMIT);
            char buf[256]; int o = 0;
            o += snprintf(buf + o, sizeof(buf) - o, "[MAGIC]   PROBE %s (%s): ", names[q],
                          ok ? "committed" : "NOT committed");
            if (ok) {
                for (int k = 0; k < 12; ++k)
                    o += snprintf(buf + o, sizeof(buf) - o, "0x%08x ", p[k]);
            } else {
                o += snprintf(buf + o, sizeof(buf) - o, "<unmapped>");
            }
            OutputDebugStringA(buf); OutputDebugStringA("\n");
        }
        /* walk edi as a table of pointers from the imga base, up to 32 entries */
        {
            uint32_t *t = (uint32_t *)(uintptr_t)0x4016166cu;
            MEMORY_BASIC_INFORMATION mbi;
            int ok = (VirtualQuery((LPCVOID)(uintptr_t)t, &mbi, sizeof(mbi)) == sizeof(mbi)
                      && mbi.State == MEM_COMMIT);
            if (ok) {
                char buf[512]; int o = 0;
                o += snprintf(buf + o, sizeof(buf) - o, "[MAGIC]   edi table walk from 0x4016166c:");
                for (int k = 0; k < 32; ++k) {
                    uint32_t e = t[k];
                    o += snprintf(buf + o, sizeof(buf) - o, " [%d]=0x%08x", k, e);
                    if (o > 480) break;
                }
                OutputDebugStringA(buf); OutputDebugStringA("\n");
            }
        }
        /* log esi (input string ptr) and eax, and the first entries of edx array */
        {
            char buf[384]; int o = 0;
            o += snprintf(buf + o, sizeof(buf) - o,
                "[MAGIC]   esi=0x%08x eax=0x%08x  [esi]=0x%08x  edx(0x4016260c)=0x%08x,0x%08x,0x%08x",
                (unsigned long)ctx->Esi, (unsigned long)ctx->Eax,
                (unsigned long)(*(uint32_t *)(uintptr_t)ctx->Esi),
                (unsigned long)*((uint32_t *)(uintptr_t)0x4016260cu),
                (unsigned long)*((uint32_t *)(uintptr_t)(0x4016260cu+4)),
                (unsigned long)*((uint32_t *)(uintptr_t)(0x4016260cu+8)));
            OutputDebugStringA(buf); OutputDebugStringA("\n");
            /* also check: is 0x4016166c writable (output array) vs read-only string? */
            MEMORY_BASIC_INFORMATION mbi;
            if (VirtualQuery((LPCVOID)(uintptr_t)0x4016166cu, &mbi, sizeof(mbi)) == sizeof(mbi))
                snprintf(buf, sizeof(buf), "[MAGIC]   edi region protect=%lx base=0x%lx size=%lx",
                    (unsigned long)mbi.Protect, (unsigned long)mbi.BaseAddress, (unsigned long)mbi.RegionSize);
            OutputDebugStringA(buf); OutputDebugStringA("\n");
        }
        /* log the loop-bound globals and the input string list head this fn uses */
        {
            uint32_t g1 = 0, g2 = 0;
            uint32_t len_global = 0;
            __builtin_memcpy(&g1, (uint8_t *)(uintptr_t)0x400d7010u, 4);
            __builtin_memcpy(&g2, (uint8_t *)(uintptr_t)0x4055ceb8u, 4);
            __builtin_memcpy(&len_global, (uint8_t *)(uintptr_t)0x4015ceb8u, 4);
            /* Has Phase 1 filled the edi table? Compare [0x4016166c] to the
             * static source value 0x73696d45 ("Emis" card data). If equal,
             * Phase 1 did NOT fill it (or it was clobbered). */
            uint32_t edi0 = 0, edi1 = 0;
            __builtin_memcpy(&edi0, (uint8_t *)(uintptr_t)0x4016166cu, 4);
            __builtin_memcpy(&edi1, (uint8_t *)(uintptr_t)0x40161670u, 4);
            char buf[256]; int o = 0;
            o += snprintf(buf + o, sizeof(buf) - o,
                "[MAGIC]   loop globals: [0x400d7010]=0x%08x [0x4055ceb8]=0x%08x [0x4015ceb8]=0x%08x  (esi end=e[0]+len) edi=0x%08x edx=0x%08x",
                (unsigned long)g1, (unsigned long)g2, (unsigned long)len_global,
                (unsigned long)ctx->Edi, (unsigned long)ctx->Edx);
            OutputDebugStringA(buf); OutputDebugStringA("\n");
            o += snprintf(buf + o, sizeof(buf) - o,
                "[MAGIC]   edi-table: [0x4016166c]=0x%08x (carddata? %s) [0x40161670]=0x%08x  len_global=0x%08x",
                (unsigned long)edi0, (edi0 == 0x73696d45u ? "YES-source-carddata" : "no"),
                (unsigned long)edi1, (unsigned long)len_global);
            OutputDebugStringA(buf); OutputDebugStringA("\n");
            /* If Phase 1 ran (len_global != source 'ant Hero'), did it fill the
             * table?  Source has 0x20746e61 there. */
            if (len_global != 0x20746e61u) {
                o = 0;
                o += snprintf(buf + o, sizeof(buf) - o,
                    "[MAGIC]   NOTE len_global != source: Phase1 may have run. edi0=0x%08x heap_ptr? %s\n",
                    (unsigned long)edi0, (edi0 >= 0x01000000u && edi0 < 0x03000000u) ? "heap-pointer (FILLED)" : "NOT a heap ptr");
                OutputDebugStringA(buf); OutputDebugStringA("\n");
            }
            /* dump the string list at 0x400d7010 as pointers+strings, first 8 */
            uint32_t *arr = (uint32_t *)(uintptr_t)0x400d7010u;
            o = 0;
            o += snprintf(buf + o, sizeof(buf) - o, "[MAGIC]   strlist@0x400d7010:");
            for (int k = 0; k < 8; ++k) {
                uint32_t e = arr[k];
                o += snprintf(buf + o, sizeof(buf) - o, " [%d]=0x%08x", k, e);
                if (o > 200) break;
            }
            OutputDebugStringA(buf); OutputDebugStringA("\n");
            /* dump the heap list pointed to by [0x400d7010] to infer the right
             * length for 0x55ceb8 */
            {
                uint32_t listbase = g1;
                char buf2[384]; int o2 = 0;
                o2 += snprintf(buf2 + o2, sizeof(buf2) - o2,
                    "[MAGIC]   heap list @0x%08x:", (unsigned long)listbase);
                uint32_t *hp = (uint32_t *)(uintptr_t)listbase;
                MEMORY_BASIC_INFORMATION mbi2;
                if (VirtualQuery((LPCVOID)(uintptr_t)hp, &mbi2, sizeof(mbi2)) == sizeof(mbi2)
                    && mbi2.State == MEM_COMMIT) {
                    for (int k = 0; k < 16; ++k) {
                        uint32_t e = hp[k];
                        o2 += snprintf(buf2 + o2, sizeof(buf2) - o2, " [%d]=0x%08x", k, e);
                        if (o2 > 360) break;
                    }
                } else o2 += snprintf(buf2 + o2, sizeof(buf2) - o2, " <unmapped>");
                OutputDebugStringA(buf2); OutputDebugStringA("\n");
            }
        }
    }
    uint32_t *sp2 = (uint32_t *)(uintptr_t)ctx->Esp;
    for (int i = 0; i < 64; ++i) {
        uint32_t v = 0xffffffffu;
        MEMORY_BASIC_INFORMATION mbi;
        if (VirtualQuery((LPCVOID)(uintptr_t)(sp2 + i), &mbi, sizeof(mbi)) == sizeof(mbi)
            && mbi.State == MEM_COMMIT
            && (mbi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY))) {
            v = sp2[i];
        }
        if (v == fault_eip || v == (fault_eip - (uint32_t)g_Image)
            || (v >> 16) == 0x800du || (v >> 16) == 0x400du || (v >> 16) == 0x004du
            || v == 0x400d19b4 || v == 0x4d19b4 || v == 0x400d19b0) {
            snprintf(dbg, sizeof(dbg), "[MAGIC]   *stack[%+d] = 0x%08lx  <== TARGET-ish", i * 4, (unsigned long)v);
            OutputDebugStringA(dbg); OutputDebugStringA("\n");
        }
    }
    /* raw hex at ESP */
    {
        char hex[160]; int o = 0;
        for (int i = 0; i < 32; ++i) {
            uint8_t b = 0;
            MEMORY_BASIC_INFORMATION mbi;
            if (VirtualQuery((LPCVOID)(uintptr_t)(sp2 + i), &mbi, sizeof(mbi)) == sizeof(mbi)
                && mbi.State == MEM_COMMIT
                && (mbi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE))) {
                b = ((uint8_t *)sp2)[i];
            }
            o += snprintf(dbg + o, sizeof(dbg) - o, "%02x", b);
        }
        snprintf(dbg, sizeof(dbg), "[MAGIC]   raw ESP[0..31]=%s", hex);
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
    }
    /* Dump the thunk slot region that the faulting path uses (0x403a9734+4k). */
    static int g_dumppt_once = 0;
    if (!g_dumppt_once) {
        g_dumppt_once = 1;
        /* Scan the live image for any dword equal to the doubled/host/VA targets,
         * to find the runtime-filled slot that holds the bad pointer. */
        {
            uint32_t targets[3] = { 0x800d19b4u, 0x400d19b4u, 0x4d19b4u };
            uint32_t t2[3] = { 0x800d1b94u, 0x400d1b94u, 0x4d1b94u };
            char sbuf[1024]; int o4 = 0;
            o4 += snprintf(sbuf + o4, sizeof(sbuf) - o4, "[MAGIC]   runtime scan for bad ptrs:");
            uint8_t *base = (uint8_t *)(uintptr_t)g_Image;
            uint32_t total = 0;
            for (int t = 0; t < 6; ++t) {
                uint32_t want = t < 3 ? targets[t] : t2[t - 3];
                for (uint32_t off = 0; off + 4 <= MAGIC_PE_VIRTUAL_SIZE; off += 4) {
                    uint32_t v;
                    __builtin_memcpy(&v, base + off, 4);
                    if (v == want) {
                        o4 += snprintf(sbuf + o4, sizeof(sbuf) - o4, " VA0x%06x", (unsigned long)(off - (uint32_t)g_Image + MAGIC_PE_IMAGE_BASE));
                        if (++total > 40) break;
                    }
                }
                if (total > 40) break;
            }
            o4 += snprintf(sbuf + o4, sizeof(sbuf) - o4, "  (hits=%d)", total);
            OutputDebugStringA(sbuf); OutputDebugStringA("\n");
        }
        uint32_t thunk_host = 0x403a9734u;
        char tbuf[768]; int o3 = 0;
        o3 += snprintf(tbuf + o3, sizeof(tbuf) - o3, "[MAGIC]   thunk slots @0x%08lx:", (unsigned long)thunk_host);
        for (int k = 0; k < 64; ++k) {
            uint32_t *slot = (uint32_t *)(uintptr_t)(thunk_host + k);
            uint32_t v = 0xffffffffu;
            MEMORY_BASIC_INFORMATION mbi;
            if (VirtualQuery((LPCVOID)slot, &mbi, sizeof(mbi)) == sizeof(mbi)
                && mbi.State == MEM_COMMIT
                && (mbi.Protect & (PAGE_READWRITE | PAGE_READONLY | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE))) {
                v = slot[0];
            }
            o3 += snprintf(tbuf + o3, sizeof(tbuf) - o3, " [0x%08x]=0x%08x%s", thunk_host + k, (unsigned long)v,
                (v >= 0x400000u && v < 0x400000u + MAGIC_PE_VIRTUAL_SIZE) ? "(imgVA)" :
                (v >= (uint32_t)g_Image && v < (uint32_t)g_Image + MAGIC_PE_VIRTUAL_SIZE) ? "(host)" :
                (v >= 0x80000000u) ? "(HIGH)" : "");
        }
        OutputDebugStringA(tbuf); OutputDebugStringA("\n");
        /* Focused: dump the call site (0x4ce855 host) and thunk entry (0x4d59b4 host)
         * plus all 4 thunk slots around 0x403a9730-0x403a9738, and EFLAGS. */
        {
            uint32_t adds[] = { 0x400ce855u, 0x400d59b4u, 0x403a9730u, 0x403a9734u, 0x403a9738u };
            char fbuf[512]; int of = 0;
            of += snprintf(fbuf + of, sizeof(fbuf) - of, "[MAGIC]   focused: eflags=0x%08lx", (unsigned long)ctx->EFlags);
            for (int a = 0; a < (int)(sizeof(adds)/sizeof(adds[0])); ++a) {
                uint32_t va = adds[a];
                uint8_t b[6] = {0,0,0,0,0,0};
                MEMORY_BASIC_INFORMATION mbi;
                if (VirtualQuery((LPCVOID)(uintptr_t)va, &mbi, sizeof(mbi)) == sizeof(mbi)
                    && mbi.State == MEM_COMMIT
                    && (mbi.Protect & (PAGE_READONLY|PAGE_READWRITE|PAGE_EXECUTE_READ|PAGE_EXECUTE_READWRITE))) {
                    __builtin_memcpy(b, (void*)(uintptr_t)va, 6);
                }
                of += snprintf(fbuf + of, sizeof(fbuf) - of, "  @0x%08x:%02x%02x%02x%02x%02x%02x",
                    (unsigned long)va, b[0],b[1],b[2],b[3],b[4],b[5]);
            }
            OutputDebugStringA(fbuf); OutputDebugStringA("\n");
        }
    }
    /* One-shot backtrace via EBP chain + bytes before fault EIP. */
    if (!g_dumped_once) {
        g_dumped_once = 1;
        /* Bytes before EIP (to spot an indirect jmp/call or the actual insn). */
        if ((uint32_t)g_Image <= fault_eip && fault_eip < (uint32_t)g_Image + MAGIC_PE_VIRTUAL_SIZE) {
            uint8_t *p = (uint8_t *)(uintptr_t)fault_eip;
            char hex[160]; int o = 0;
            for (int i = -24; i < 8; ++i) {
                uint8_t b = p[i];
                o += snprintf(dbg + o, sizeof(dbg) - o, "%02x ", b);
            }
            snprintf(dbg, sizeof(dbg), "[MAGIC]   bytes around EIP (eip-24): %s", hex);
            OutputDebugStringA(dbg); OutputDebugStringA("\n");
            /* decode: find last 0xff /02 /04 /15 /25 before EIP as likely indirect jmp/call */
        }
        /* EBP chain: print EIP at each frame */
        uint32_t ebp = ctx->Ebp;
        char lbuf[1024]; int o2 = 0;
        o2 += snprintf(lbuf + o2, sizeof(lbuf) - o2, "[MAGIC]   EBP chain:");
        for (int depth = 0; depth < 24 && ebp >= 0x10000 && ebp < 0x7fff0000; ++depth) {
            uint32_t eip_v = 0, next_ebp = 0;
            MEMORY_BASIC_INFORMATION mbi;
            /* Each read guarded: try reading the dword via a probe. */
            uint32_t *slot = (uint32_t *)(uintptr_t)(ebp + 4);
            if (VirtualQuery((LPCVOID)slot, &mbi, sizeof(mbi)) == sizeof(mbi)
                && mbi.State == MEM_COMMIT
                && (mbi.Protect & (PAGE_READWRITE | PAGE_READONLY | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE))) {
                __builtin_memcpy(&eip_v, slot, 4);
            }
            uint32_t *nslot = (uint32_t *)(uintptr_t)ebp;
            if (VirtualQuery((LPCVOID)nslot, &mbi, sizeof(mbi)) == sizeof(mbi)
                && mbi.State == MEM_COMMIT
                && (mbi.Protect & (PAGE_READWRITE | PAGE_READONLY | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE))) {
                __builtin_memcpy(&next_ebp, nslot, 4);
            }
            o2 += snprintf(lbuf + o2, sizeof(lbuf) - o2, " [ebp=0x%08lx ret=0x%08lx]",
                (unsigned long)ebp, (unsigned long)eip_v);
            ebp = next_ebp;
            if (next_ebp <= ebp && depth > 0) { /* prevent loop on bad chain */ }
        }
        OutputDebugStringA(lbuf); OutputDebugStringA("\n");
    }

    /*
     * Bounded recovery for recovered-code control-flow faults. Each skip
     * increments a per-thread budget; once exhausted the exception is left
     * unhandled (real crash) rather than looping. Rationale: the recovered
     * code has a handful of corrupt absolute pointers that resolve to bad
     * targets; skipping each via a `ret` pops its (valid) return address and
     * lets execution continue, but a retry of the same corrupted site would
     * loop forever, so the budget caps that.
     *
     * 1) Doubled fault (fault_addr = host + g_Image, i.e. >= 0x80000000):
     *    the recovered code applied the image offset twice. The doubled
     *    0x4d19b4 is 4 bytes into the `cmp eax,[...]` instruction at 0x4d19b0
     *    inside FUN_004d1950, whose operand was rebased by the fixup pass.
     *    Rewind to the instruction start so it executes cleanly.
     *
     * 2) Any other fault (record data value such as 0x1ac6 misused as an
     *    address, or an external/DLL address wrongly biased): the `call` that
     *    reached it left a valid return address on the stack, so redirect to a
     *    `ret` stub to skip the bad callee and continue past it.
     */
    static uint32_t g_skip_budget = 64;
    uint32_t redirect_eip = 0;
    int is_doubled = 0;

    if (g_ImageOffset != 0 &&
        fault_addr >= 0x80000000u &&
        fault_addr < (0x80000000u + MAGIC_PE_VIRTUAL_SIZE)) {
        uint32_t host_addr = fault_addr - (uint32_t)g_Image;
        if (MagicPe_IsHostImageAddress(host_addr)) {
            is_doubled = 1;
            /* The doubled target maps to host_addr = 0x400d1b94 (VA 0x4d1b94).
             * Previously we forced 0x4d19b0, which is mid-function in the same
             * callee and re-crashed. Redirect to the actual mapped host address
             * so execution resumes at the correct (if mid-function) site. */
            redirect_eip = host_addr;
        }
    } else if (fault_eip != 0u && fault_eip != MAGIC_PE_VA_TO_HOST(0x4d19b0u)
               && !getenv("SHANDALAR_NO_RET_REDIRECT")) {
        redirect_eip = MAGIC_PE_VA_TO_HOST(0x4d194eu); /* ret stub */
    }

    if (is_doubled) {
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] DOUBLED target host=0x%08lx (VA 0x%06x) -> redirect there",
            (unsigned long)redirect_eip,
            (unsigned long)(redirect_eip - (uint32_t)g_Image + MAGIC_PE_IMAGE_BASE));
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
    }

        {
            /* TEMP FIX: crash-time table0 force-fill. Phase-1 should scan the
             * heap list buffer [0x400d7010] (len=[0x4015ceb8]) for '@'(0x40)
             * tokens and write each token address to table0 (rva 0x16166c),
             * terminated by 0xffffffff. If Phase-1's fill loop aborted (e.g. an
             * unresolved IAT thunk left the buffer unpopulated), table0 keeps
             * card data and Phase-2 crashes at 0x209d doing table0[0] as a ptr.
             * We do it here (crash time) because globals are valid now.
             * NOTE: read at hardcoded image-VA==host addresses (0x400d7010 etc.)
             * because MAGIC_PE_VA_TO_HOST uses base 0x00400000 not 0x40000000. */
            uint8_t *t0 = (uint8_t *)(uintptr_t)0x4016166cu;
            uint32_t gl_listhead=0, gl_len1=0;
            MEMORY_BASIC_INFORMATION mbi;
            int t0_ok = (VirtualQuery((LPCVOID)t0, &mbi, sizeof(mbi)) == sizeof(mbi)
                         && mbi.State == MEM_COMMIT);
            __builtin_memcpy(&gl_listhead, (uint8_t *)(uintptr_t)0x400d7010u, 4);
            __builtin_memcpy(&gl_len1, (uint8_t *)(uintptr_t)0x4015ceb8u, 4);
            int fill_done = 0;
            if (t0_ok && gl_listhead >= 0x01000000u && gl_listhead < 0x10000000u && gl_len1 != 0) {
                uint8_t *listbuf = (uint8_t *)(uintptr_t)gl_listhead;
                uint8_t *end = listbuf + gl_len1;
                uint32_t ei = 0;
                for (uint8_t *p = listbuf; p < end && ei < 64; ++p) {
                    if (*p == 0x40) {  /* '@' token */
                        uint32_t v = (uint32_t)(uintptr_t)p;
                        t0[ei*4+0] = v & 0xff;
                        t0[ei*4+1] = (v>>8)&0xff;
                        t0[ei*4+2] = (v>>16)&0xff;
                        t0[ei*4+3] = (v>>24)&0xff;
                        ++ei;
                    }
                }
                uint32_t term = 0xffffffffu;
                t0[ei*4+0] = term & 0xff;
                t0[ei*4+1] = (term>>8)&0xff;
                t0[ei*4+2] = (term>>16)&0xff;
                t0[ei*4+3] = (term>>24)&0xff;
                fill_done = 1;
                char fdb[160];
                snprintf(fdb, sizeof(fdb),
                    "[MAGIC] T0DIAG+FILL table0 wrote %u entries (listhead=0x%08lx len=0x%08lx)",
                    (unsigned)ei, (unsigned long)gl_listhead, (unsigned long)gl_len1);
                OutputDebugStringA(fdb); OutputDebugStringA("\n");
            } else {
                char fdb[160];
                snprintf(fdb, sizeof(fdb),
                    "[MAGIC] T0DIAG SKIP listhead=0x%08lx len=0x%08lx t0_ok=%d",
                    (unsigned long)gl_listhead, (unsigned long)gl_len1, t0_ok);
                OutputDebugStringA(fdb); OutputDebugStringA("\n");
            }
            char tdbg[260];
            snprintf(tdbg, sizeof(tdbg),
                "[MAGIC] T0DIAG crash table0[0]=%08x table1[0]=%08x | runtime [0x400d7010]=%08x [0x4015ceb8]=%08x fill_done=%d",
                t0_ok ? (unsigned int)((uint32_t)t0[0]|((uint32_t)t0[1]<<8)|((uint32_t)t0[2]<<16)|((uint32_t)t0[3]<<24)) : 0u,
                0u, (unsigned int)gl_listhead, (unsigned int)gl_len1, fill_done);
            OutputDebugStringA(tdbg); OutputDebugStringA("\n");
            /* Re-execute Phase-2 from its start (mov edi,0x4016166c @0x2079)
             * so it walks the now-filled table0 instead of crashing on card data. */
            if (fill_done && fault_eip >= 0x40002070u && fault_eip <= 0x4000209du) {
                redirect_eip = 0x40002079u;
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] T0DIAG redirect eip to Phase-2 start 0x%08lx", (unsigned long)redirect_eip);
                OutputDebugStringA(dbg); OutputDebugStringA("\n");
            }
        }

        /* TEMP FIX: Phase-2 "add ebp,[0x55ceb8]" at 0x2089 reads the wrong
         * absolute address (0x55ceb8 instead of 0x4015ceb8). Rebase the disp32
         * operand at offset 0x208b (after opcode 03 + modrm 2d) to 0x4015ceb8
         * so it reads the real length global set by Phase 1. */
        {
            uint32_t fix_disp = 0x4015ceb8u;
            if (0x208b + 4 <= MAGIC_PE_VIRTUAL_SIZE) {
                __builtin_memcpy(g_Image + 0x208b, &fix_disp, 4);
                char fdb[128];
                snprintf(fdb, sizeof(fdb),
                    "[MAGIC] CODE FIXUP rebased Phase2 add ebp,[imm] disp to 0x%08x",
                    (unsigned)fix_disp);
                OutputDebugStringA(fdb); OutputDebugStringA("\n");
                MagicPe_LogToFile(fdb);
            }
        }

    if (redirect_eip != 0) {
        if (g_skip_budget != 0) {
            --g_skip_budget;
            snprintf(dbg, sizeof(dbg),
                "[MAGIC] VEH skip bad op eip=0x%08lx fault=0x%08lx budget=%lu -> 0x%08lx",
                (unsigned long)fault_eip, (unsigned long)fault_addr,
                (unsigned long)g_skip_budget, (unsigned long)redirect_eip);
            OutputDebugStringA(dbg); OutputDebugStringA("\n");
            ctx->Eip = redirect_eip;
            return EXCEPTION_CONTINUE_EXECUTION;
        }
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] VEH skip budget exhausted, giving up on eip=0x%08lx fault=0x%08lx",
            (unsigned long)fault_eip, (unsigned long)fault_addr);
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
        return EXCEPTION_CONTINUE_SEARCH;
    }

    snprintf(dbg, sizeof(dbg),
        "[MAGIC] VEH unhandled AV eip=0x%08lx fault=0x%08lx esp=0x%08lx ebp=0x%08lx eax=0x%08lx",
        (unsigned long)fault_eip, (unsigned long)fault_addr,
        (unsigned long)ctx->Esp, (unsigned long)ctx->Ebp, (unsigned long)ctx->Eax);
    OutputDebugStringA(dbg); OutputDebugStringA("\n");
    return EXCEPTION_CONTINUE_SEARCH;
}

int MagicPe_RunRecoveredWinMain(LPSTR command_line, int show_state)
{
    winmain_log_runtime("[MAGIC] MagicPe_RunRecoveredWinMain entered");
    if (g_Image == NULL) {
        return MagicPe_ReportError("Start recovered WinMain", ERROR_INVALID_ADDRESS);
    }
    winmain_log_runtime("[MAGIC] Calling MagicRecovered_WinMain");
    OutputDebugStringA("[MAGIC] About to call MagicRecovered_WinMain\n");

    AddVectoredExceptionHandler(1, crash_ve_handler);

    MagicRecovered_WinMain(g_Instance, NULL, command_line, show_state);

    winmain_log_runtime("[MAGIC] MagicRecovered_WinMain returned");
    OutputDebugStringA("[MAGIC] MagicRecovered_WinMain returned\n");
    return 0;
}

HMODULE WINAPI MagicPe_LoadLibraryA(LPCSTR name)
{
    HMODULE module = LoadLibraryA(name);
    if (module == NULL && name != NULL) {
        /* Fall back to the executable directory: the recovered code loads
         * companion DLLs (statwin/magsnd/...) by bare name, but the current
         * directory is the game data dir, not the EXE dir. */
        char path[MAX_PATH];
        char exe_path[MAX_PATH];
        DWORD length = GetModuleFileNameA(g_Instance, exe_path, (DWORD)sizeof(exe_path));
        if (length != 0 && length < sizeof(exe_path)) {
            char *separator = strrchr(exe_path, '\\');
            if (separator == NULL) {
                separator = strrchr(exe_path, '/');
            }
            if (separator != NULL) {
                *separator = '\\';
                if (snprintf(path, sizeof(path), "%s\\%s", exe_path, name) < (int)sizeof(path)) {
                    module = LoadLibraryA(path);
                }
            }
        }
    }
    if ((g_TraceFlags & MAGIC_PE_TRACE_IMPORTS) != 0) {
        char path[MAX_PATH] = "<not loaded>";
        char dbg[256];
        if (module != NULL) {
            GetModuleFileNameA(module, path, (DWORD)sizeof(path));
        }
        snprintf(dbg, sizeof(dbg),
            "MAGIC PE: LoadLibraryA(%s) -> %s",
            name == NULL ? "<null>" : name, path);
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
        fprintf(stderr, "%s\n", dbg);
    }
    return module;
}

FARPROC WINAPI MagicPe_GetProcAddress(HMODULE module, LPCSTR name)
{
    FARPROC function = GetProcAddress(module, name);
    if ((g_TraceFlags & MAGIC_PE_TRACE_IMPORTS) != 0) {
        char dbg[256];
        if (((uintptr_t)name >> 16) == 0) {
            snprintf(dbg, sizeof(dbg),
                "MAGIC PE: GetProcAddress ordinal %lu -> %p",
                (unsigned long)(uintptr_t)name, (void *)function);
        } else {
            snprintf(dbg, sizeof(dbg),
                "MAGIC PE: GetProcAddress %s -> %p", name,
                (void *)function);
        }
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
        fprintf(stderr, "%s\n", dbg);
    }
    return function;
}

uint64_t __cdecl MagicPe_AllShl(unsigned int shift, uint32_t value)
{
    return (uint64_t)value << (shift & 63u);
}

uintptr_t __cdecl MagicPe_Assert2(const char *expression, const char *file,
                                 unsigned int line)
{
    (void)expression; (void)file; (void)line;
    return 0;
}

void MagicPe_TraceFile(const char *operation, const char *path, int success)
{
    if ((g_TraceFlags & MAGIC_PE_TRACE_FILES) != 0) {
        fprintf(stderr, "MAGIC PE: file %s(%s) -> %s\n",
                operation, path, success ? "OK" : "FAIL");
    }
}

void MagicPe_TraceResource(const char *type, const char *name, HRSRC handle)
{
    if ((g_TraceFlags & MAGIC_PE_TRACE_RESOURCES) != 0) {
        fprintf(stderr, "MAGIC PE: resource FindResourceA(type=%s, name=%s) -> %p\n",
                type, name, (void *)handle);
    }
}

uint64_t __cdecl MagicPe_Mul64(uint32_t lo, uint32_t hi, uint32_t shift)
{
    return ((uint64_t)hi << 32 | lo) << shift;
}

/* Return non-zero if 'address' already points into the loaded image's host
 * range [g_Image, g_Image + VIRTUAL_SIZE). Used to make address translation
 * idempotent: when the recovered image is loaded at a fallback base
 * (g_ImageOffset != 0), some data/code slots hold host-biased pointers that
 * have already been relocated by the fixup pass. Feeding such a pointer back
 * through MagicPe_Address()/MagicPe_ResolveCallable() would add the base a
 * second time and produce a wild address (e.g. 0x800d19b4). Detecting the
 * already-relocated case and returning it untouched prevents that. */
__attribute__((noinline)) static int MagicPe_IsHostImageAddress(uintptr_t address)
{
    if (g_Image == NULL) {
        return 0;
    }
    uintptr_t start = (uintptr_t)g_Image;
    uintptr_t end = start + MAGIC_PE_VIRTUAL_SIZE;
    return (address >= start && address < end) ? 1 : 0;
}

void *MagicPe_Address(RecoveredAddress32 address, size_t size)
{
    /* Idempotence (fallback base only): if the caller passed an address that is
     * already host-biased (it points into the loaded image's host range and was
     * relocated by the manual fixup pass), return it as-is instead of adding
     * g_ImageOffset again (which yields wild addresses such as 0x800d19b4).
     * This early return MUST come before the bounds check: host addresses such
     * as 0x4xxxxxxx fall outside the image VA range [0x400000, 0x9f7000) and
     * would otherwise be rejected. The helper is noinline so the compiler cannot
     * reorder this branch relative to the bounds check. */
    if (g_ImageOffset != 0 && MagicPe_IsHostImageAddress((uintptr_t)address)) {
        /* Already host-biased (relocated by the manual fixup pass): return it
         * as-is instead of adding g_ImageOffset a second time. */
        return (void *)(uintptr_t)address;
    }
    uint64_t start = address;
    uint64_t end = start + size;
    uint64_t image_end = (uint64_t)MAGIC_PE_IMAGE_BASE + MAGIC_PE_VIRTUAL_SIZE;
    if (g_Image == NULL || start < MAGIC_PE_IMAGE_BASE || end < start || end > image_end) {
        SetLastError(ERROR_INVALID_ADDRESS);
        return NULL;
    }
    uintptr_t host = (uintptr_t)address + g_ImageOffset;
    return (void *)host;
}

uintptr_t MagicPe_GlobalAddress(RecoveredAddress32 address)
{
    return (uintptr_t)MagicPe_Address(address, 1);
}

uintptr_t MagicPe_RegisterCallable(uintptr_t function_address)
{
    return function_address;
}

uintptr_t MagicPe_ResolveCallable(RecoveredCode32 address)
{
    /* Idempotence guard (fallback base only): if 'address' already denotes a host
     * address inside the loaded image (relocated by the fixup and passed back in
     * as if it were an image VA), return it unchanged instead of adding
     * g_ImageOffset a second time (which yields wild addresses such as
     * 0x800d19b4). When g_ImageOffset == 0 this never triggers. The helper is
     * noinline so this early return cannot be reordered past the resolver. */
    if (g_ImageOffset != 0 && MagicPe_IsHostImageAddress((uintptr_t)address)) {
        return (uintptr_t)address;
    }
    uintptr_t result = MagicPe_ResolveRecoveredCallable(address);
    if (result != 0) {
        return result;
    }
    if (address >= MAGIC_PE_IMAGE_BASE &&
        address < MAGIC_PE_IMAGE_BASE + MAGIC_PE_VIRTUAL_SIZE) {
        /* Recovered-image callable: the image itself is data (.bin), so a
         * call target inside it must be one of the shim-resolved functions.
         * If the resolver returned 0, translate to the host image copy so
         * the call still lands on the recovered bytes. */
        uintptr_t host = (uintptr_t)address + g_ImageOffset;
        if (MagicPe_IsExecutableAddress(host)) {
            return host;
        }
        SetLastError(ERROR_INVALID_ADDRESS);
        return 0;
    }
    if (!MagicPe_IsExecutableAddress((uintptr_t)address)) {
        SetLastError(ERROR_INVALID_ADDRESS);
        return 0;
    }
    return address;
}

static int MagicPe_IsExecutableAddress(uintptr_t address)
{
    /* Return non-zero if the address is within the loaded recovered image's
     * host range [g_Image, g_Image + VIRTUAL_SIZE). Note this must be checked
     * against the HOST range (g_Image), not the image VA range, because
     * MagicPe_ResolveCallable() passes a translated host pointer here and
     * when the image is loaded at a fallback base (g_ImageOffset != 0) the
     * host range does not overlap [0x400000, 0x400000+SizeOfImage). */
    if (g_Image != NULL) {
        uintptr_t start = (uintptr_t)g_Image;
        uintptr_t end = start + MAGIC_PE_VIRTUAL_SIZE;
        if (address >= start && address < end) {
            return 1;
        }
        /* Also allow the image VA range when offset == 0 (loaded at base). */
        if (g_ImageOffset == 0) {
            uintptr_t base = (uintptr_t)MAGIC_PE_IMAGE_BASE;
            uintptr_t end2 = base + MAGIC_PE_VIRTUAL_SIZE;
            if (address >= base && address < end2) {
                return 1;
            }
        }
    }
    /* When running at a fallback base (g_ImageOffset != 0), never accept an
     * address outside the loaded image's host range. A stray host-biased or
     * double-offset pointer (e.g. 0x800d19b4) must not be treated as
     * executable, or the CPU will jump to an unmapped/wild address and AV. */
    return 0;
}

int MagicPe_Initialize(HINSTANCE instance)
{
    if (g_Image != NULL) {
        return 0;
    }
    OutputDebugStringA("[MAGIC] MagicPe_Initialize ENTERED\n");
    winmain_log_runtime("[MAGIC] MagicPe_Initialize ENTERED");
    g_Instance = instance;
    g_TraceFlags = MagicPe_ReadTraceFlags();
    MagicPe_HookMessageBoxes();
    if (MagicPe_LoadImage() != 0) {
        MagicPe_Shutdown();
        return -1;
    }
    {
        char dbg[160];
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] LoadImage done g_Image=%p g_ImageOffset=0x%lx",
            g_Image, (unsigned long)g_ImageOffset);
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
        winmain_log_runtime(dbg);
    }
    winmain_log_runtime("[MAGIC] MagicPe_LoadImage done");
    {
        char dbg[160];
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] TraceFlags=0x%lx", (unsigned long)g_TraceFlags);
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
        winmain_log_runtime(dbg);
    }
    return 0;
}

void MagicPe_Shutdown(void)
{
    if (g_Image != NULL) {
        VirtualFree(g_Image, 0, MEM_RELEASE);
        g_Image = NULL;
    }
    g_ImageOffset = 0;
    g_Instance = NULL;
    g_TraceFlags = 0;
}

static int MagicPe_LoadImage(void)
{
    OutputDebugStringA("[MAGIC] MagicPe_LoadImage ENTERED\n");
    char directory[MAX_PATH];
    char path[MAX_PATH];
    if (MagicPe_ModuleDirectory(directory, sizeof(directory)) != 0) {
        return -1;
    }
    int written = snprintf(path, sizeof(path), "%s\\magic_image.bin", directory);
    if (written < 0 || (size_t)written >= sizeof(path)) {
        return MagicPe_ReportError("Build image path", ERROR_BUFFER_OVERFLOW);
    }

    DWORD alloc_error = 0;
    OutputDebugStringA("[MAGIC] VirtualAlloc at 0x400000...\n");

    /* magic_image.bin has NO relocations (neither does original Magic.exe),
     * so all absolute 0x4xxxxxxx addresses are only correct when loaded at
     * exactly 0x400000 (g_ImageOffset == 0). Try approaches at that base:
     * 1) MEM_COMMIT only - in case a MEM_RESERVE region already exists there.
     * 2) Commit region reserved by constructor (if it succeeded).
     * 3) MEM_RESERVE|MEM_COMMIT (fresh reservation).
     * 4) NtAllocateVirtualMemory directly (native API bypasses some
     *    VirtualAlloc restrictions). */
    g_Image = VirtualAlloc(
        (LPVOID)(uintptr_t)MAGIC_PE_IMAGE_BASE,
        MAGIC_PE_VIRTUAL_SIZE,
        MEM_COMMIT,
        PAGE_READWRITE
    );
    if (g_Image == NULL) {
        alloc_error = GetLastError();
        char dbg[160];
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] VirtualAlloc(COMMIT) at 0x400000 failed gle=%lu", alloc_error);
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);

        if (g_ReservedBase != NULL) {
            g_Image = VirtualAlloc(
                g_ReservedBase,
                MAGIC_PE_VIRTUAL_SIZE,
                MEM_COMMIT,
                PAGE_READWRITE
            );
            if (g_Image == NULL) {
                alloc_error = GetLastError();
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] commit reserved 0x400000 failed gle=%lu", alloc_error);
                OutputDebugStringA(dbg);
                OutputDebugStringA("\n");
                MagicPe_LogToFile(dbg);
            }
        }
    }
    if (g_Image == NULL) {
        g_Image = VirtualAlloc(
            (LPVOID)(uintptr_t)MAGIC_PE_IMAGE_BASE,
            MAGIC_PE_VIRTUAL_SIZE,
            MEM_RESERVE | MEM_COMMIT,
            PAGE_READWRITE
        );
        if (g_Image == NULL) {
            char dbg[160];
            alloc_error = GetLastError();
            snprintf(dbg, sizeof(dbg),
                "[MAGIC] VirtualAlloc(RESERVE|COMMIT) at 0x400000 failed gle=%lu", alloc_error);
            OutputDebugStringA(dbg);
            OutputDebugStringA("\n");
            MagicPe_LogToFile(dbg);
        }
    }

    /* Try NtAllocateVirtualMemory as final attempt at exact base. */
    if (g_Image == NULL) {
        NTSTATUS (WINAPI *pNtAllocateVirtualMemory)(
            HANDLE, PVOID *, ULONG_PTR, PSIZE_T, ULONG, ULONG);
        *(FARPROC *)&pNtAllocateVirtualMemory = GetProcAddress(
            GetModuleHandleA("ntdll.dll"), "NtAllocateVirtualMemory");
        if (pNtAllocateVirtualMemory != NULL) {
            char dbg[160];
            SIZE_T region_size = MAGIC_PE_VIRTUAL_SIZE;
            PVOID base_address = (LPVOID)(uintptr_t)MAGIC_PE_IMAGE_BASE;
            NTSTATUS status = pNtAllocateVirtualMemory(
                GetCurrentProcess(), &base_address, 0,
                &region_size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
            if (status == 0) { /* STATUS_SUCCESS */
                g_Image = base_address;
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] NtAllocateVirtualMemory at 0x400000 succeeded");
                OutputDebugStringA(dbg);
                OutputDebugStringA("\n");
                MagicPe_LogToFile(dbg);
            } else {
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] NtAllocateVirtualMemory at 0x400000 failed status=0x%lx",
                    (unsigned long)status);
                OutputDebugStringA(dbg);
                OutputDebugStringA("\n");
                MagicPe_LogToFile(dbg);
            }
        } else {
            OutputDebugStringA("[MAGIC] NtAllocateVirtualMemory not found\n");
            MagicPe_LogToFile("[MAGIC] NtAllocateVirtualMemory not found");
        }
    }

    /* Try MapViewOfFileEx at exact base 0x400000 - this goes through the file
     * mapping path which may succeed where VirtualAlloc/NtAllocateVirtualMemory
     * fail on an occupied MEM_RESERVE region. */
    if (g_Image == NULL) {
        HANDLE hFile = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ,
            NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
        if (hFile != INVALID_HANDLE_VALUE) {
            HANDLE hMap = CreateFileMappingA(hFile, NULL, PAGE_READONLY, 0, 0, NULL);
            if (hMap != NULL) {
                char dbg[160];
                g_Image = MapViewOfFileEx(
                    hMap, FILE_MAP_READ, 0, 0, MAGIC_PE_VIRTUAL_SIZE,
                    (LPVOID)(uintptr_t)MAGIC_PE_IMAGE_BASE);
                if (g_Image != NULL) {
                    snprintf(dbg, sizeof(dbg),
                        "[MAGIC] MapViewOfFileEx at 0x400000 succeeded");
                    OutputDebugStringA(dbg);
                    OutputDebugStringA("\n");
                    MagicPe_LogToFile(dbg);
                    /* Make it writable */
                    DWORD old_prot = 0;
                    VirtualProtect(g_Image, MAGIC_PE_VIRTUAL_SIZE, PAGE_READWRITE, &old_prot);
                } else {
                    snprintf(dbg, sizeof(dbg),
                        "[MAGIC] MapViewOfFileEx at 0x400000 failed gle=%lu", GetLastError());
                    OutputDebugStringA(dbg);
                    OutputDebugStringA("\n");
                    MagicPe_LogToFile(dbg);
                }
                CloseHandle(hMap);
            }
            CloseHandle(hFile);
        }
    }

    if (g_Image == NULL) {
        /* 0x400000 is occupied and cannot be committed (gle=487). Try specific
         * fallback bases below 2GB so g_ImageOffset keeps all translated image
         * addresses < 0x80000000. The recovered code has no relocations, so
         * absolute addresses won't be correct, but this lets us reach WinMain
         * and see how far it gets. */
        /* Debug override: SHANDALAR_FORCE_BASE=0x40000000 to force a non-zero offset */
        const char *force_base = getenv("SHANDALAR_FORCE_BASE");
        if (force_base != NULL) {
            unsigned long fb = strtoul(force_base, NULL, 0);
            g_Image = VirtualAlloc((LPVOID)(uintptr_t)fb, MAGIC_PE_VIRTUAL_SIZE,
                                  MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
            if (g_Image != NULL) {
                char dbg[128];
                snprintf(dbg, sizeof(dbg), "[MAGIC] FORCED base 0x%lx (offset 0x%lx)",
                         fb, (unsigned long)((uintptr_t)g_Image - MAGIC_PE_IMAGE_BASE));
                OutputDebugStringA(dbg);
                MagicPe_LogToFile(dbg);
            }
        }
        static const uint32_t fallback_bases[] = {
            0x00100000, /*   1 MB */
            0x01000000, /*  16 MB */
            0x02000000, /*  32 MB */
            0x05000000, /*  80 MB */
            0x10000000, /* 256 MB */
            0x40000000, /* 1 GB  */
        };
        uint32_t max_safe_base = 0x80000000u - MAGIC_PE_VIRTUAL_SIZE;
        for (size_t i = 0; i < sizeof(fallback_bases) / sizeof(fallback_bases[0]); ++i) {
            uint32_t base = fallback_bases[i];
            if (base > max_safe_base) continue;
            char dbg[128];
            snprintf(dbg, sizeof(dbg),
                "[MAGIC] Trying fallback base 0x%08x...", base);
            OutputDebugStringA(dbg);
            OutputDebugStringA("\n");
            g_Image = VirtualAlloc(
                (LPVOID)(uintptr_t)base,
                MAGIC_PE_VIRTUAL_SIZE,
                MEM_RESERVE | MEM_COMMIT,
                PAGE_READWRITE
            );
            if (g_Image != NULL) {
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] Fallback base 0x%08x succeeded", base);
                OutputDebugStringA(dbg);
                OutputDebugStringA("\n");
                MagicPe_LogToFile(dbg);
                break;
            }
            snprintf(dbg, sizeof(dbg),
                "[MAGIC] Fallback base 0x%08x failed gle=%lu", base, GetLastError());
            OutputDebugStringA(dbg);
            OutputDebugStringA("\n");
        }
    }

    if (g_Image == NULL) {
        /* All mapping attempts failed - cannot run the game. */
        char dbg[128];
        snprintf(dbg, sizeof(dbg), "[MAGIC] VirtualAlloc failed err=%lu", alloc_error);
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
        return MagicPe_ReportError("Reserve recovered image", alloc_error);
    }
    OutputDebugStringA("[MAGIC] Image mapping returned\n");
    winmain_log_runtime("[MAGIC] MagicPe_LoadImage: mapping done");
    /* Record the offset between where we loaded and where the image expects
     * to be (MAGIC_PE_IMAGE_BASE). MagicPe_Address() uses this to translate
     * recovered addresses to host pointers. */
    g_ImageOffset = (uintptr_t)g_Image - (uintptr_t)MAGIC_PE_IMAGE_BASE;
    {
        char dbg[160];
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] Image loaded at %p (base=0x400000 offset=0x%lx size=0x%x)",
            g_Image, (unsigned long)g_ImageOffset, MAGIC_PE_VIRTUAL_SIZE);
        OutputDebugStringA(dbg);
        OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
    }

    /* Allocate an executable 1-byte "ret" stub page used to patch unresolved
     * IAT slots (imports from DLLs that cannot be loaded, e.g. manalinkeh.dll/
     * manalinkex.dll) so an indirect call/jmp through them returns cleanly
     * instead of jumping into a low non-executable RVA. */
    {
        DWORD old_prot = 0;
        g_IatStub = VirtualAlloc(NULL, 0x1000, MEM_COMMIT|MEM_RESERVE, PAGE_READWRITE);
        if (g_IatStub != NULL) {
            g_IatStub[0] = 0xC3; /* ret */
            if (!VirtualProtect(g_IatStub, 0x1000, PAGE_EXECUTE_READ, &old_prot)) {
                OutputDebugStringA("[MAGIC] IAT stub VirtualProtect failed\n");
            }
        }
    }

    FILE *input = fopen(path, "rb");
    if (input == NULL) {
        return MagicPe_ReportError("Open magic_image.bin", ERROR_FILE_NOT_FOUND);
    }
    size_t count = fread(g_Image, 1, MAGIC_PE_VIRTUAL_SIZE, input);
    int trailing_byte = fgetc(input);
    fclose(input);
    if (count != MAGIC_PE_VIRTUAL_SIZE || trailing_byte != EOF) {
        return MagicPe_ReportError("Read magic_image.bin", ERROR_BAD_LENGTH);
    }

    /* Diagnostic: log the file path and the pre-fixup value at 0xcd1db. */
    {
        char dbg[200];
        uint32_t pre = 0;
        __builtin_memcpy(&pre, g_Image + 0xcd1db, 4);
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] READ path=%s size=%zu pre-fixup 0xcd1db=0x%08lx",
            path, count, (unsigned long)pre);
        OutputDebugStringA(dbg); OutputDebugStringA("\n");
        MagicPe_LogToFile(dbg);
    }

    const IMAGE_DOS_HEADER *dos = (const IMAGE_DOS_HEADER *)g_Image;
    if (dos->e_magic != IMAGE_DOS_SIGNATURE || dos->e_lfanew <= 0 ||
        (uint32_t)dos->e_lfanew > MAGIC_PE_VIRTUAL_SIZE - sizeof(IMAGE_NT_HEADERS32)) {
        return MagicPe_ReportError("Validate DOS header", ERROR_BAD_EXE_FORMAT);
    }
    const IMAGE_NT_HEADERS32 *nt =
        (const IMAGE_NT_HEADERS32 *)(g_Image + (uint32_t)dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE ||
        nt->OptionalHeader.Magic != IMAGE_NT_OPTIONAL_HDR32_MAGIC ||
        nt->OptionalHeader.ImageBase != MAGIC_PE_IMAGE_BASE ||
        nt->OptionalHeader.SizeOfImage != MAGIC_PE_VIRTUAL_SIZE) {
        return MagicPe_ReportError("Validate PE image", ERROR_BAD_EXE_FORMAT);
    }
    if (MagicPe_Crc32(g_Image, MAGIC_PE_VIRTUAL_SIZE) != MAGIC_PE_IMAGE_CRC32) {
        return MagicPe_ReportError("Validate PE image checksum", ERROR_CRC);
    }

    /* Apply base relocations if image loaded at non-preferred base.
     * The recovered image (magic_image.bin) has NO relocations (stripped
     * during export; original Magic.exe also has none), so the .reloc
     * directory is empty. When loaded at a fallback base (g_ImageOffset != 0),
     * we manually scan all aligned DWORDs in the image for absolute pointers
     * pointing into the original image range [0x400000, 0x400000+SizeOfImage)
     * and relocate them by adding g_ImageOffset. This recovers the effect of
     * the missing relocations. */
    if (g_ImageOffset != 0) {
        /* Experimental toggles for diagnosis (removed once root cause fixed):
         *   SHANDALAR_NO_MANUAL_FIXUP=1 : skip manual pointer rebase entirely
         *   SHANDALAR_TEXT_FIXUP=0      : skip the .text rebase pass only
         *   SHANDALAR_DATA_FIXUP=0      : skip the data rebase pass only */
        const char *env_no_fix = getenv("SHANDALAR_NO_MANUAL_FIXUP");
        const char *env_no_text = getenv("SHANDALAR_TEXT_FIXUP");
        const char *env_no_data = getenv("SHANDALAR_DATA_FIXUP");
        int do_text = (env_no_text == NULL) || (atoi(env_no_text) != 0);
        int do_data = (env_no_data == NULL) || (atoi(env_no_data) != 0);
        int do_all = (env_no_fix == NULL) || (atoi(env_no_fix) == 0);
        /* Official relocations (if any present). */
        const IMAGE_DOS_HEADER *dos = (const IMAGE_DOS_HEADER *)g_Image;
        const IMAGE_NT_HEADERS32 *nt =
            (const IMAGE_NT_HEADERS32 *)(g_Image + (uint32_t)dos->e_lfanew);
        const IMAGE_DATA_DIRECTORY *reloc_dir =
            &nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_BASERELOC];
        if (reloc_dir->VirtualAddress != 0 && reloc_dir->Size != 0) {
            const IMAGE_BASE_RELOCATION *reloc =
                (const IMAGE_BASE_RELOCATION *)(g_Image + reloc_dir->VirtualAddress);
            const IMAGE_BASE_RELOCATION *reloc_end =
                (const IMAGE_BASE_RELOCATION *)((uintptr_t)reloc + reloc_dir->Size);
            while ((uintptr_t)reloc < (uintptr_t)reloc_end && reloc->SizeOfBlock != 0) {
                uint32_t page_rva = reloc->VirtualAddress;
                uint32_t num_entries = (reloc->SizeOfBlock - sizeof(IMAGE_BASE_RELOCATION)) / sizeof(WORD);
                const WORD *entries = (const WORD *)((uintptr_t)reloc + sizeof(IMAGE_BASE_RELOCATION));
                for (uint32_t i = 0; i < num_entries; ++i) {
                    WORD entry = entries[i];
                    WORD type = entry >> 12;
                    WORD offset = entry & 0xFFF;
                    if (type == IMAGE_REL_BASED_HIGHLOW) {
                        uint32_t *fixup_addr = (uint32_t *)(g_Image + page_rva + offset);
                        *fixup_addr += (uint32_t)g_ImageOffset;
                    }
                    /* Ignore other types (ABSOLUTE=0, HIGH=1, LOW=2, etc.) */
                }
                reloc = (const IMAGE_BASE_RELOCATION *)((uintptr_t)reloc + reloc->SizeOfBlock);
            }
        }

        /* Manual absolute-pointer fixup: scan only DATA sections (not .text
         * code) for absolute pointers into the original image range.
         * Scanning .text would corrupt relative offsets in call/jmp
         * instructions whose bytes coincidentally look like image addresses.
         * Only data sections (.data, .idata, .edata, .rsrc, .cards, etc.)
         * contain absolute addresses that need rebasing. */
        const IMAGE_SECTION_HEADER *sections = IMAGE_FIRST_SECTION(nt);
        uint16_t num_sections = nt->FileHeader.NumberOfSections;
        uint8_t *bytes = (uint8_t *)g_Image;
        uint32_t image_base = MAGIC_PE_IMAGE_BASE;
        uint32_t image_limit = MAGIC_PE_IMAGE_BASE + MAGIC_PE_VIRTUAL_SIZE;
        uint32_t fixed_up = 0;

        /* Scan data sections first. */
        /* Find .text bounds so we can distinguish code-internal references
         * (don't rebase) from data references embedded in code (rebase).
         * Section VirtualAddress is in image-VA space; the blob is indexed by
         * (VA - image_base), so convert before using it as a blob offset. */
        uint32_t text_start = 0, text_end = 0;
        for (uint16_t s = 0; s < num_sections; ++s) {
            uint32_t sec_chars = sections[s].Characteristics;
            if ((sec_chars & IMAGE_SCN_MEM_EXECUTE) != 0 &&
                (sec_chars & IMAGE_SCN_MEM_READ) != 0) {
                text_start = sections[s].VirtualAddress;
                text_end = text_start + sections[s].Misc.VirtualSize;
                if (text_end > MAGIC_PE_VIRTUAL_SIZE)
                    text_end = MAGIC_PE_VIRTUAL_SIZE;
                break;
            }
        }

        /* Scan data sections first. */
        if (do_all && do_data) {
          for (uint16_t s = 0; s < num_sections; ++s) {
            uint32_t sec_chars = sections[s].Characteristics;
            if ((sec_chars & IMAGE_SCN_MEM_EXECUTE) != 0) {
              continue;
            }
            uint32_t sec_vaddr = sections[s].VirtualAddress;
            uint32_t sec_vsize = sections[s].Misc.VirtualSize;
            if (sec_vsize == 0) sec_vsize = sections[s].SizeOfRawData;
            if (sec_vaddr >= MAGIC_PE_VIRTUAL_SIZE) continue;
            if (sec_vaddr + sec_vsize > MAGIC_PE_VIRTUAL_SIZE) {
              sec_vsize = MAGIC_PE_VIRTUAL_SIZE - sec_vaddr;
            }
            /* Blob offset == VirtualAddress for this flat image (blob is indexed by
             * VA directly, with the image base 0x400000 at blob offset 0).
             *
             * Walk 4-byte aligned only. A byte-granular walk reads misaligned
             * dwords that alias ASCII/string data (e.g. the "ddl\0" inside
             * "user32.dll" looks like the pointer 0x006c6c64 and gets rebased,
             * corrupting import names). Real data pointers are 4-byte aligned,
             * so an aligned walk fixes them without touching strings. */
            uint8_t *sec_bytes = bytes + sec_vaddr;
            for (uint32_t i = 0; i + sizeof(uint32_t) <= sec_vsize; i += sizeof(uint32_t)) {
              uint32_t value;
              memcpy(&value, sec_bytes + i, sizeof(uint32_t));
              if (value >= image_base && value < image_limit) {
                uint32_t new_value = value + (uint32_t)g_ImageOffset;
                memcpy(sec_bytes + i, &new_value, sizeof(uint32_t));
                ++fixed_up;
              }
            }
          }
        }

        /* Scan .text for instruction-embedded absolute pointers that need rebasing.
         *
         * IMPORTANT: this scan is deliberately conservative. The original
         * implementation walked every byte offset and rebased any 4-byte window
         * that happened to land in image range, which corrupted `call rel32`
         * immediates (e.g. the window starting on the E8 opcode reads
         * 0x715AE8, rebased to 0x40315AE8, turning `call 0x4D59B4` into a jump
         * to 0x800D19B4). Here we only consider 4-byte-aligned offsets and we
         * skip any dword that is the rel32 immediate of a CALL/JMP (opcode E8/E9
         * or FF /2), which is the only instruction-relative encoding that must
         * never be rebased. Data pointers embedded in code (e.g. mov reg,imm32
         * referencing a data global) are still relocated. */
        /* Diagnostic: log the live operand at the known crash site so we can
         * confirm whether the running image has the rebased or original value. */
        {
            uint32_t probe_off = 0xcd1db; /* disp32 of mov [0x...],0 at 0xcd1d9 */
            uint32_t v = 0;
            if (probe_off + 4 <= MAGIC_PE_VIRTUAL_SIZE) {
                __builtin_memcpy(&v, bytes + probe_off, 4);
                char dbg[160];
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] PROBE-AFTERDATASCAN live 0xcd1db=0x%08lx",
                    (unsigned long)v);
                OutputDebugStringA(dbg); OutputDebugStringA("\n");
                MagicPe_LogToFile(dbg);
            }
        }
        if (text_start < text_end) {
            uint8_t *text_bytes = bytes + text_start;
            uint32_t text_size = text_end - text_start;
            /* Keep an untouched copy of the original text so the jump-table entry
             * pass can test original values even after earlier passes rebased some
             * of them (text_bytes). */
            uint8_t *text_orig = malloc(text_size);
            if (text_orig != NULL) memcpy(text_orig, text_bytes, text_size);
            /* First, find which data sections exist (by characteristics) */
            uint32_t data_section_starts[16] = {0};
            uint32_t data_section_sizes[16] = {0};
            int num_data_sections = 0;
            for (uint16_t s = 0; s < num_sections; ++s) {
                uint32_t sec_chars = sections[s].Characteristics;
                if ((sec_chars & IMAGE_SCN_MEM_EXECUTE) != 0) continue;
                data_section_starts[num_data_sections] = sections[s].VirtualAddress;
                data_section_sizes[num_data_sections] = sections[s].Misc.VirtualSize;
                if (data_section_sizes[num_data_sections] == 0) {
                    data_section_sizes[num_data_sections] = sections[s].SizeOfRawData;
                }
                num_data_sections++;
                if (num_data_sections >= 16) break;
            }
            if (do_all && do_text) {
                /* Mark byte ranges that belong to a misaligned absolute-operand
                 * disp32 (e.g. `c7 05 [disp32] ...`) so the aligned scan below
                 * does not rebase them. Without this, the aligned scan reads a
                 * dword that overlaps such an operand (starting a few bytes into
                 * it) and rebases the partial value, corrupting the real pointer.
                 * Detection mirrors the misaligned pass's prefix rules. */
                static uint8_t protected_bytes[1 << 20]; /* bump if text > 4MB */
                int have_prot = (text_size <= sizeof(protected_bytes));
                if (have_prot) memset(protected_bytes, 0, text_size);
                for (uint32_t i = 1; i + sizeof(uint32_t) <= text_size; ++i) {
                    if (i % sizeof(uint32_t) == 0) continue; /* aligned: not a misalign start */
                    /* Detect the misaligned absolute-operand prefix REGARDLESS of
                     * the dword's value: the value may already be host-rebased
                     * (0x4xxxxxxx, > image_limit) in this pre-rebased blob, which
                     * would otherwise skip it and leave the operand unprotected. */
                    int preceded = 0;
                    if (i >= 1 && text_bytes[i-1] == 0xA1) preceded = 1;
                    else if (i >= 1 && text_bytes[i-1] == 0xA3) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0x83 && text_bytes[i-1] == 0x3D) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0x81 && text_bytes[i-1] == 0x3D) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x05) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x15) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x35) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x3D) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0xFF && text_bytes[i-1] == 0x25) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0xFF && text_bytes[i-1] == 0x15) preceded = 1;
                    else if (i >= 2 && text_bytes[i-2] == 0xC7 && text_bytes[i-1] == 0x05) preceded = 1;
                    else if (i >= 3 && text_bytes[i-3] == 0xFF && text_bytes[i-2] == 0x24) preceded = 1;
                    if (!preceded) continue;
                    /* Protect the disp32 (i..i+3) so the aligned scan skips it. */
                    for (uint32_t k = i; k < i + 4 && k < text_size; ++k) protected_bytes[k] = 1;
                }
                for (uint32_t i = 0; i + sizeof(uint32_t) <= text_size;
                     i += sizeof(uint32_t)) {
                    /* Skip the rel32 immediate of a CALL (E8) or JMP (E9), and
                     * the FF /2 indirect-jmp operand. These are relative and
                     * must not be rebased. */
                    if (i >= 1) {
                        uint8_t prev = text_bytes[i - 1];
                        if (prev == 0xE8 || prev == 0xE9) continue;
                        if (prev == 0xFF && i >= 2) {
                            uint8_t modrm = text_bytes[i - 2];
                            /* FF /2 = jmp [moffs]; the modrm byte has mod=00,reg=010,r/m=101,
                             * i.e. (modrm & 0x38) == 0x10. (0xC7 mask would clear bit 4.) */
                            if ((modrm & 0x38) == 0x10) continue;
                        }
                    }
                    /* Skip any aligned dword overlapping a protected misaligned
                     * absolute operand (prevents corrupting real disp32s). */
                    if (have_prot) {
                        int overlap = 0;
                        for (uint32_t k = i; k < i + 4 && k < text_size; ++k)
                            if (protected_bytes[k]) { overlap = 1; break; }
                        if (overlap) continue;
                    }
                    uint32_t value;
                    memcpy(&value, text_bytes + i, sizeof(uint32_t));
                    if (value >= image_base && value < image_limit) {
                        /* Diagnostic: log aligned writes near the crash site */
                        if (i >= (0xcd1db - text_start) - 16 && i <= (0xcd1db - text_start) + 16) {
                            char dbg[200];
                            snprintf(dbg, sizeof(dbg),
                                "[MAGIC] ALIGNEDWRITE i=0x%x text_bytes+i(blob 0x%x) old=0x%08lx",
                                i, (unsigned)(text_start + i), (unsigned long)value);
                            OutputDebugStringA(dbg); OutputDebugStringA("\n");
                            MagicPe_LogToFile(dbg);
                        }
                        int in_text = (value >= text_start && value < text_end);
                        int in_data = 0;
                        for (int d = 0; d < num_data_sections; ++d) {
                            uint32_t sec_vaddr = data_section_starts[d];
                            uint32_t sec_vsize = data_section_sizes[d];
                            if (sec_vsize == 0) continue;
                            if (value >= sec_vaddr && value < sec_vaddr + sec_vsize) {
                                in_data = 1;
                                break;
                            }
                        }
                        /* Is this dword an absolute address operand (preceded by a
                         * modrm+memory-reference prefix such as mov/jmp/call [moffs] or
                         * jmp [reg*scale + moffs])? Those are absolute addresses and
                         * must be rebased even when they point into .text (e.g. a
                         * jump-table base disp32). Relative operands (E8/E9 rel32,
                         * FF/2) were already skipped above. */
                        int abs_operand = 0;
                        if (i >= 1 && text_bytes[i-1] == 0xA1) abs_operand = 1;                       /* mov eax,[moffs] */
                        else if (i >= 1 && text_bytes[i-1] == 0xA3) abs_operand = 1;                 /* mov [moffs],eax */
                        else if (i >= 2 && text_bytes[i-2] == 0x83 && text_bytes[i-1] == 0x3D) abs_operand = 1; /* [moffs],imm8 */
                        else if (i >= 2 && text_bytes[i-2] == 0x81 && text_bytes[i-1] == 0x3D) abs_operand = 1; /* [moffs],imm32 */
                        else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x05) abs_operand = 1; /* mov eax,[moffs] */
                        else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x15) abs_operand = 1; /* mov edx,[moffs] */
                        else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x35) abs_operand = 1; /* mov esi,[moffs] */
                        else if (i >= 2 && text_bytes[i-2] == 0x8B && text_bytes[i-1] == 0x3D) abs_operand = 1; /* mov edi,[moffs] */
                        else if (i >= 2 && text_bytes[i-2] == 0xFF && text_bytes[i-1] == 0x25) abs_operand = 1; /* jmp [moffs] */
                        else if (i >= 2 && text_bytes[i-2] == 0xFF && text_bytes[i-1] == 0x15) abs_operand = 1; /* call [moffs] */
                        else if (i >= 2 && text_bytes[i-2] == 0xC7 && text_bytes[i-1] == 0x05) abs_operand = 1; /* mov [moffs],imm32 */
                        else if (i >= 1 && text_bytes[i-1] >= 0xB8 && text_bytes[i-1] <= 0xBF) abs_operand = 1; /* mov reg, imm32 (image-VA immediate) */
                        else if (i >= 3 && text_bytes[i-3] == 0xFF && text_bytes[i-2] == 0x24) abs_operand = 1; /* jmp [reg*sib + disp32] */
                        /* Rebase if outside .text, inside a data section, or an
                         * absolute address operand embedded in code. */
                        if (!in_text || in_data || abs_operand) {
                            uint32_t new_value = value + (uint32_t)g_ImageOffset;
                            memcpy(text_bytes + i, &new_value, sizeof(uint32_t));
                            ++fixed_up;
                        }
                    }
                }
                { /* probe after aligned pass */
                    uint32_t pv = 0;
                    __builtin_memcpy(&pv, text_bytes + (0xcd1db - text_start), 4);
                    char dbg[200];
                    snprintf(dbg, sizeof(dbg),
                        "[MAGIC] PROBE after ALIGNED pass 0xcd1db=0x%08lx text_start=0x%x text_end=0x%x",
                        (unsigned long)pv, text_start, text_end);
                    OutputDebugStringA(dbg); OutputDebugStringA("\n");
                    MagicPe_LogToFile(dbg);
                }

                /* Second text pass: misaligned (non-4-byte-aligned) offsets. These can hold
                 * instruction-embedded absolute pointers whose disp32 immediately follows a
                 * modrm+memory-reference prefix (e.g. `83 3d [disp32]`, `8b 05 [disp32]`,
                 * `a1 [disp32]`, `ff 25 [disp32]`, `c7 05 [disp32]`, `ff 24 85 [disp32]`).
                 * Such disp32s point into data sections and must be rebased when loading at
                 * a fallback base. They are never rel32 immediates (those are E8/E9/FF/2,
                 * handled by the aligned scan above), so we guard against those too.
                 *
                 * `text_bytes` holds the original opcodes (writes only target rebased
                 * positions), so opcode checks are safe. */
                for (uint32_t i = 1; i + sizeof(uint32_t) <= text_size; ++i) {
                    if (i % sizeof(uint32_t) == 0) continue; /* aligned: handled above */

                    /* The modrm-prefix check below is the validity filter: a disp32
                     * operand is only rebased when immediately preceded by a known
                     * modrm+memory-reference prefix. Relative CALL/JMP immediates
                     * (E8/E9) end before their next instruction, so a disp32 start
                     * that follows a modrm prefix can never simultaneously be an
                     * E8/E9 opcode; no separate rel32 skip is needed here. */

                    uint32_t value;
                    memcpy(&value, text_bytes + i, sizeof(uint32_t));
                    if (value < image_base || value >= image_limit) continue;
                    /* Must be preceded by a modrm+disp32 memory-reference prefix:
                     * the disp32 starts at position i, prefix occupies [i-n, i-1].
                     * Such operands are absolute addresses and must be rebased whether
                     * they target .text (jump-table base) or a data section. */
                    int preceded = 0;
                    if (i >= 1 && (text_bytes[i-1] & 0xC7) == 0x05) preceded = 1; /* modrm moffs [disp32]: mod=00,r/m=101 */
                    else if (i >= 1 && text_bytes[i-1] >= 0xB8 && text_bytes[i-1] <= 0xBF) preceded = 1; /* mov reg, imm32 */
                    else if (i >= 3 && text_bytes[i-3] == 0xFF && text_bytes[i-2] == 0x24) preceded = 1; /* jmp/call [reg*sib + disp32] */
                    else if (i >= 3 && (text_bytes[i-2] & 0xC7) == 0x04 &&
                             (text_bytes[i-1] & 7) == 5) preceded = 1;        /* modrm(r/m=100,SIB) + SIB base=101: disp32 is full address */
                    /* Relative CALL/JMP (E8/E9) have no modrm; if the byte before a
                     * candidate disp32 is E8/E9 the disp32-looking dword is part of a
                     * rel32 operand and must not be rebased. */
                    if (preceded && i >= 2 && (text_bytes[i-2] == 0xE8 || text_bytes[i-2] == 0xE9)) preceded = 0;
                    if (!preceded) continue;

                    /* EXPERIMENT: the Phase-1/2 string-pointer tables use RVAs
                     * 0x56166c / 0x56260c which lie in the .cards section as clean
                     * zero scratch. If they are BARE RVAs (host = load_base + rva
                     * = 0x4056166c), rebasing them to image-VA 0x4016166c would
                     * wrongly land on card data. TEST: when SHANDALAR_BARE_TABLES=1,
                     * skip rebasing these so they stay bare (host 0x4056166c). */
                    /* Phase-1/2 table bases (0x56166c / 0x56260c) are image-VA
                     * references into the card-data region per the original
                     * fixed-base image (base 0x400000), so they ARE rebased.
                     * No special-case override. */

                    uint32_t new_value = value + (uint32_t)g_ImageOffset;
                    memcpy(text_bytes + i, &new_value, sizeof(uint32_t));
                    ++fixed_up;
                }

                /* Third text pass: misaligned jump-table entries. Jump tables are
                 * runs of consecutive step-4 dwords at misaligned offsets, each
                 * holding an absolute VA into .text. Rebase runs of length >= 2
                 * (a lone misaligned .text-looking dword is likely an inline
                 * immediate, not a table entry). Read original values so we don't
                 * double-count entries already rebased by earlier passes. We step
                 * from each misaligned offset by 4, regardless of alignment class,
                 * so a table that spans multiple remainders is still one run. */
                for (uint32_t i = 1; i + sizeof(uint32_t) <= text_size; ++i) {
                    if (i % sizeof(uint32_t) == 0) continue; /* aligned: handled above */
                    uint32_t value;
                    memcpy(&value, text_orig + i, sizeof(uint32_t));
                    /* Must be a full image VA (exclude small rel32 immediates such as
                     * 0x715a that numerically fall inside .text range) and point into
                     * .text. */
                    if (value < image_base || value >= image_limit) continue;
                    if (!(value - image_base >= text_start && value - image_base < text_end)) continue;
                    /* start of a run; consume consecutive step-4 entries */
                    uint32_t run_start = i;
                    uint32_t run_len = 0;
                    uint32_t j = i;
                    while (j + sizeof(uint32_t) <= text_size) {
                        uint32_t vj;
                        memcpy(&vj, text_orig + j, sizeof(uint32_t));
                        if (vj < image_base || vj >= image_limit) break;
                        if (!(vj - image_base >= text_start && vj - image_base < text_end)) break;
                        ++run_len;
                        j += sizeof(uint32_t);
                    }
                    if (run_len >= 2) {
                        for (uint32_t k = 0; k < run_len; ++k) {
                            uint32_t pos = run_start + k * sizeof(uint32_t);
                            uint32_t vorig;
                            memcpy(&vorig, text_orig + pos, sizeof(uint32_t));
                            uint32_t cur;
                            memcpy(&cur, text_bytes + pos, sizeof(uint32_t));
                            if (cur == vorig) { /* not yet rebased */
                                uint32_t nv = vorig + (uint32_t)g_ImageOffset;
                                memcpy(text_bytes + pos, &nv, sizeof(uint32_t));
                                ++fixed_up;
                            }
                        }
                    }
                    i = j; /* continue after the run */
                }

                free(text_orig);
            }
        }  // close if (text_start < text_end)

        /* TEMP FIX: Force-fill table0 with heap pointers (mimicking what
         * Phase-1's fill loop should do). Phase-1 scans the heap list buffer
         * at [0x400d7010] (len=[0x4015ceb8]) for '@'(0x40) tokens and writes
         * each token address to table0 (rva 0x16166c), terminated by 0xffffffff.
         * Phase-2 then walks table0 and processes each entry. If Phase-1's fill
         * loop aborts (e.g. an unresolved IAT thunk left the buffer unpopulated),
         * table0 keeps card data and Phase-2 crashes at 0x209d. */
        {
            uint32_t listhead = 0, len1 = 0;
            uintptr_t h_listhead = (uintptr_t)g_Image + ((uintptr_t)0x400d7010 - (uintptr_t)0x40000000);
            uintptr_t h_len1 = (uintptr_t)g_Image + ((uintptr_t)0x4015ceb8 - (uintptr_t)0x40000000);
            uintptr_t image_end = (uintptr_t)g_Image + MAGIC_PE_VIRTUAL_SIZE;
            if (h_listhead >= (uintptr_t)g_Image && h_listhead + 4 <= image_end)
                __builtin_memcpy(&listhead, (uint8_t *)(uintptr_t)h_listhead, 4);
            if (h_len1 >= (uintptr_t)g_Image && h_len1 + 4 <= image_end)
                __builtin_memcpy(&len1, (uint8_t *)(uintptr_t)h_len1, 4);
            uint8_t *table0 = NULL;
            uintptr_t h_t0 = (uintptr_t)g_Image + ((uintptr_t)0x4016166c - (uintptr_t)0x40000000);
            if (h_t0 >= (uintptr_t)g_Image && h_t0 + 260 <= image_end)
                table0 = (uint8_t *)(uintptr_t)h_t0;
            if (table0 && listhead >= 0x01000000u && listhead < 0x10000000u && len1 != 0) {
                uint8_t *listbuf = (uint8_t *)(uintptr_t)listhead;
                uint8_t *end = listbuf + len1;
                uint32_t ei = 0;
                for (uint8_t *p = listbuf; p < end && ei < 64; ++p) {
                    if (*p == 0x40) {  /* '@' token */
                        uint32_t v = (uint32_t)(uintptr_t)p;
                        table0[ei*4+0] = v & 0xff;
                        table0[ei*4+1] = (v>>8)&0xff;
                        table0[ei*4+2] = (v>>16)&0xff;
                        table0[ei*4+3] = (v>>24)&0xff;
                        ++ei;
                    }
                }
                uint32_t term = 0xffffffffu;
                table0[ei*4+0] = term & 0xff;
                table0[ei*4+1] = (term>>8)&0xff;
                table0[ei*4+2] = (term>>16)&0xff;
                table0[ei*4+3] = (term>>24)&0xff;
                char fdb[160];
                snprintf(fdb, sizeof(fdb),
                    "[MAGIC] FORCEFILL table0 wrote %u entries (listhead=0x%08lx len=0x%08lx)",
                    (unsigned)ei, (unsigned long)listhead, (unsigned long)len1);
                OutputDebugStringA(fdb); OutputDebugStringA("\n");
                MagicPe_LogToFile(fdb);
            } else {
                char fdb[160];
                snprintf(fdb, sizeof(fdb),
                    "[MAGIC] FORCEFILL SKIP listhead=0x%08lx len=0x%08lx table0_ok=%d",
                    (unsigned long)listhead, (unsigned long)len1, table0 ? 1 : 0);
                OutputDebugStringA(fdb); OutputDebugStringA("\n");
                MagicPe_LogToFile(fdb);
            }
        }

        /* TEMP FIX: Phase-2 "add ebp,[0x55ceb8]" at 0x2089 reads the wrong
         * absolute address (0x55ceb8 instead of 0x4015ceb8). Rebase the disp32
         * operand at offset 0x208b (after opcode 03 + modrm 2d) to 0x4015ceb8
         * so it reads the real length global set by Phase 1. */
        {
            uint32_t fix_disp = 0x4015ceb8u;
            if (0x208b + 4 <= MAGIC_PE_VIRTUAL_SIZE) {
                __builtin_memcpy(bytes + 0x208b, &fix_disp, 4);
                char fdb[128];
                snprintf(fdb, sizeof(fdb),
                    "[MAGIC] CODE FIXUP rebased Phase2 add ebp,[imm] disp to 0x%08x",
                    (unsigned)fix_disp);
                OutputDebugStringA(fdb); OutputDebugStringA("\n");
                MagicPe_LogToFile(fdb);
            }
        }

        {
            char dbg[160];
            snprintf(dbg, sizeof(dbg),
                "[MAGIC] Manual absolute-pointer fixup: fixed %lu pointers (offset=0x%lx)",
                (unsigned long)fixed_up, (unsigned long)g_ImageOffset);
            OutputDebugStringA(dbg);
            OutputDebugStringA("\n");
            MagicPe_LogToFile(dbg);
        }
        /* Diagnostic: log the live operand at the known crash site so we can
         * confirm whether the running image has the rebased or original value. */
        {
            /* Crash site: "mov edi, imm32" whose imm32 was 0x56166c, and the
             * following "mov edx, imm32" 0x56260c. Also the memset site
             * "mov edx, 0x715cac" @0x2058 (imm @0x2059). log all. */
            uint32_t imm_edl = 0, imm_edx = 0, bytes_at_2079 = 0, imm_memset = 0;
            if (0x2079 + 12 <= MAGIC_PE_VIRTUAL_SIZE) {
                __builtin_memcpy(&imm_edl, bytes + 0x207a, 4); /* mov edi,imm32 @0x2079, imm@0x207a */
                __builtin_memcpy(&imm_edx, bytes + 0x207f, 4); /* mov edx,imm32 @0x207e, imm@0x207f */
                __builtin_memcpy(&bytes_at_2079, bytes + 0x2079, 4);
            }
            if (0x2059 + 4 <= MAGIC_PE_VIRTUAL_SIZE)
                __builtin_memcpy(&imm_memset, bytes + 0x2059, 4); /* mov edx,0x715cac imm@0x2059 */
            /* Also check the Phase-1 bases: mov edi,0x56166c @0x1ff5 (imm@0x1ff6, misaligned)
             * and mov edx,0x56260c @0x2000 (imm@0x2001, misaligned). */
            uint32_t imm_p1_edi = 0, imm_p1_edx = 0;
            if (0x1ff6 + 4 <= MAGIC_PE_VIRTUAL_SIZE)
                __builtin_memcpy(&imm_p1_edi, bytes + 0x1ff6, 4);
            if (0x2001 + 4 <= MAGIC_PE_VIRTUAL_SIZE)
                __builtin_memcpy(&imm_p1_edx, bytes + 0x2001, 4);
            char dbg[512];
            snprintf(dbg, sizeof(dbg),
                "[MAGIC] PROBE 0x2079: op32=0x%08lx imm_edl=0x%08lx imm_edx=0x%08lx | memset imm@0x2059=0x%08lx (want 0x40715cac) | P1 edi imm@0x1ff6=0x%08lx P1 edx imm@0x2001=0x%08lx text=[0x%x,0x%x) off=0x%lx",
                (unsigned long)bytes_at_2079, (unsigned long)imm_edl, (unsigned long)imm_edx,
                (unsigned long)imm_memset, (unsigned long)imm_p1_edi, (unsigned long)imm_p1_edx,
                text_start, text_end, (unsigned long)g_ImageOffset);
            OutputDebugStringA(dbg); OutputDebugStringA("\n");
            MagicPe_LogToFile(dbg);
        }
        {
            /* Dump the actual runtime bytes of the Phase-1 fill-loop prologue and
             * first-write to confirm the executing code has correct bases/ops. */
            uint32_t b_prologue=0, b_write=0, b_cmp=0;
            if (0x1fef+4 <= MAGIC_PE_VIRTUAL_SIZE) __builtin_memcpy(&b_prologue, bytes+0x1fef, 4); /* xor ebx,ebx; mov [list],esi */
            if (0x201a+4 <= MAGIC_PE_VIRTUAL_SIZE) __builtin_memcpy(&b_write, bytes+0x201a, 4);   /* mov %esi,(%edi) */
            if (0x2007+4 <= MAGIC_PE_VIRTUAL_SIZE) __builtin_memcpy(&b_cmp, bytes+0x2007, 4);    /* cmp ebp,esi */
            char dbg3[256];
            snprintf(dbg3, sizeof(dbg3),
                "[MAGIC] FILLCODE runtime: @0x1fef=%08lx @0x2007=%08lx @0x201a=%08lx (expect xor/mov-ptr/mov esi,(edi) with edi base 0x4016166c)\n",
                (unsigned long)b_prologue,(unsigned long)b_cmp,(unsigned long)b_write);
            OutputDebugStringA(dbg3); OutputDebugStringA("\n");
            MagicPe_LogToFile(dbg3);
        }
        {
            uint32_t probe_off = 0xcd1db; /* disp32 of mov [0x...],0 at 0xcd1d9 */
            uint32_t v = 0;
            if (probe_off + 4 <= MAGIC_PE_VIRTUAL_SIZE) {
                __builtin_memcpy(&v, bytes + probe_off, 4);
                char dbg[160];
                snprintf(dbg, sizeof(dbg),
                    "[MAGIC] PROBE-AFTERFIXUP live 0xcd1db=0x%08lx (want host 0x40208710)",
                    (unsigned long)v);
                OutputDebugStringA(dbg); OutputDebugStringA("\n");
                MagicPe_LogToFile(dbg);
            }
        }
    }

    /* Resolve the Import Address Table. The recovered image is loaded from a raw
     * memory image, bypassing the Windows loader, so IAT entries still hold their
     * import-by-name RVAs (the IMAGE_IMPORT_BY_NAME hint+name offset) instead of
     * resolved function pointers. Any thunk/jmp through an IAT slot would jump to
     * a low, non-executable RVA and fault. Resolve every slot with LoadLibrary +
     * GetProcAddress so indirect calls through the IAT reach real API code. */
    {
        char dbg[160];
        uint32_t resolved = 0, failed = 0;
        const IMAGE_DOS_HEADER *dos = (const IMAGE_DOS_HEADER *)g_Image;
        const IMAGE_NT_HEADERS32 *nt =
            (const IMAGE_NT_HEADERS32 *)(g_Image + (uint32_t)dos->e_lfanew);
        const IMAGE_DATA_DIRECTORY *impDir =
            &nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT];
        if (impDir->VirtualAddress != 0 && impDir->Size != 0) {
            uint8_t *img = g_Image;
            uint32_t imgSize = MAGIC_PE_VIRTUAL_SIZE;
            const IMAGE_IMPORT_DESCRIPTOR *desc =
                (const IMAGE_IMPORT_DESCRIPTOR *)(img + impDir->VirtualAddress);
            /* Debug: dump first descriptor name bytes */
            {
                char dbg[256]; int o2 = 0;
                o2 += snprintf(dbg + o2, sizeof(dbg) - o2,
                    "[MAGIC] IAT debug: impDir.VirtualAddress=%08lx Size=%08lx  desc0.Name=%08lx FirstThunk=%08lx  namebytes=",
                    (unsigned long)impDir->VirtualAddress, (unsigned long)impDir->Size,
                    (unsigned long)desc[0].Name, (unsigned long)desc[0].FirstThunk);
                for (int k = 0; k < 16; ++k)
                    o2 += snprintf(dbg + o2, sizeof(dbg) - o2, "%02x ",
                        ((const unsigned char *)(img + desc[0].Name))[k]);
                o2 += snprintf(dbg + o2, sizeof(dbg) - o2, "\n");
                OutputDebugStringA(dbg);
            }
            for (int d = 0; d < 512; ++d) {
                if (desc[d].Name == 0 && desc[d].FirstThunk == 0) break;
                const char *dllName = (const char *)(img + desc[d].Name);
                HMODULE dll = LoadLibraryA(dllName);
                if (dll == NULL) {
                    /* Try the game directory / system32 fallbacks via full path */
                    char path[512];
                    if (MagicPe_ModuleDirectory(path, sizeof(path)) == 0) {
                        strncat(path, "\\", sizeof(path) - strlen(path) - 1);
                        strncat(path, dllName, sizeof(path) - strlen(path) - 1);
                        dll = LoadLibraryA(path);
                    }
                }
                if (dll == NULL) {
                    snprintf(dbg, sizeof(dbg),
                        "[MAGIC] IAT: could not load DLL %s (gle=%lu)\n",
                        dllName, (unsigned long)GetLastError());
                    OutputDebugStringA(dbg);
                    continue;
                }
                uint32_t *iat = (uint32_t *)(img + desc[d].FirstThunk);
                uint32_t *int_ = desc[d].OriginalFirstThunk
                    ? (uint32_t *)(img + desc[d].OriginalFirstThunk)
                    : iat;
                for (uint32_t i = 0; i < 0x100000; ++i) {
                    uint32_t nameOrThunk = int_[i];
                    if (nameOrThunk == 0) break;
                    if (iat[i] == 0) break; /* safety: beyond IAT */
                    uint32_t resolvedAddr = 0;
                    if (nameOrThunk & 0x80000000u) {
                        /* ordinal import */
                        resolvedAddr = (uint32_t)GetProcAddress(dll,
                            (LPCSTR)(unsigned int)(nameOrThunk & 0xffff));
                    } else {
                        const IMAGE_IMPORT_BY_NAME *ibn =
                            (const IMAGE_IMPORT_BY_NAME *)(img + (nameOrThunk & 0x7fffffffu));
                        resolvedAddr = (uint32_t)GetProcAddress(dll, ibn->Name);
                    }
                    if (resolvedAddr != 0) {
                        iat[i] = resolvedAddr;
                        ++resolved;
                    } else {
                        ++failed;
                        /* Patch unresolved slot to the executable "ret" stub so an
                         * indirect call/jmp through this missing import returns
                         * cleanly instead of jumping into a low non-executable RVA. */
                        if (g_IatStub != NULL) {
                            iat[i] = (uint32_t)(uintptr_t)g_IatStub;
                        }
                        if (failed <= 32) {
                            snprintf(dbg, sizeof(dbg),
                                "[MAGIC] IAT: unresolved %s!%s (slot %08lx)\n",
                                dllName,
                                nameOrThunk & 0x80000000u ? "<ordinal>"
                                    : ((const IMAGE_IMPORT_BY_NAME *)(img + (nameOrThunk & 0x7fffffffu)))->Name,
                                (unsigned long)(img + desc[d].FirstThunk + i * 4));
                            OutputDebugStringA(dbg);
                        }
                    }
                }
                if (dll) FreeLibrary(dll);
            }
        }
        snprintf(dbg, sizeof(dbg),
            "[MAGIC] IAT resolution: %lu resolved, %lu failed\n",
            (unsigned long)resolved, (unsigned long)failed);
        OutputDebugStringA(dbg);
        MagicPe_LogToFile(dbg);
    }

    /* Change protection to RXW for the recovered image: it contains both
     * executable code and writable data globals (accessed via MAGIC_* macros).
     * DEP/NX compatibility requires the execute bit; write is needed for the
     * recovered engine's global variables. */
    DWORD old_protect = 0;
    if (!VirtualProtect(g_Image, MAGIC_PE_VIRTUAL_SIZE, PAGE_EXECUTE_READWRITE, &old_protect)) {
        return MagicPe_ReportError("VirtualProtect image to RXW", GetLastError());
    }
    return 0;
}

static int MagicPe_ModuleDirectory(char *buffer, size_t size)
{
    DWORD length = GetModuleFileNameA(g_Instance, buffer, (DWORD)size);
    if (length == 0 || length >= size) {
        return MagicPe_ReportError("GetModuleFileNameA", GetLastError());
    }
    char *separator = strrchr(buffer, '\\');
    char *slash = strrchr(buffer, '/');
    if (slash != NULL && (separator == NULL || slash > separator)) {
        separator = slash;
    }
    if (separator == NULL) {
        return MagicPe_ReportError("Find executable directory", ERROR_BAD_PATHNAME);
    }
    *separator = '\0';
    return 0;
}

long ftol(void)
{
    long result;
    __asm__ volatile(
        "fstpl %0\n\t"
        : "=m"(result)
        :
        : "memory");
    return result;
}

int initterm(unsigned int *first, unsigned int *last)
{
    unsigned int *entry;
    for (entry = first; entry < last; ++entry) {
        void (*func)(void) = (void (*)(void))(uintptr_t)*entry;
        if (func != NULL) {
            func();
        }
    }
    return 0;
}

uintptr_t MagicPe_HaltBadData(void)
{
    return (uintptr_t)0;
}

uintptr_t MagicPe_SwiTrap(uintptr_t number)
{
    (void)number;
    return (uintptr_t)0;
}
