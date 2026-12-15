#!/usr/bin/env python3
"""Full-instruction differential check: Kraken x86-64 `step1` vs physical x86-64 CPU.

Usage:
  diff_kraken_cpu.py [--scheme sphincs|xmss] --unexecuted FILE [--update-sites] [--elf PATH] [--kat-hex PATH]
                     [--tamper-offset N] [--undef-seed N]

Runs the real linked Linux x86-64 ELF (`liblean_pq_native.so` by default) loaded via `dlopen` with
live ASLR inside a guarded `mmap` stack and `PROT_READ` input buffers flanked by `PROT_NONE` guard
pages under a native C `ptrace(PTRACE_SINGLESTEP)` tracer, recording `rip`, all 16 GPRs, and
`eflags` at EVERY executed hardware instruction from `sphincs_verify` entry through `ret`, plus
the `sphincsStackSize`-byte stack at entry and exit. Then runs `run-elf-x64 --trace-bin --stack-init-bin
--stack-exit-bin` on the same live ASLR layout and initial state to check bit-for-bit PC, GPR, and
defined status-flag agreement at every step, and the stack bytes at exit (not per-step memory
snapshots). The read-only inputs, tables and GOT slots are compared, on each side, with their
entry image.

With `--scheme xmss` the run is of `xmss_verify`, reached through `lpq_xmss_verify`, on leanXMSS's
known answer, with `xmssStackSize` bytes of stack and the round constants as the only table.

The instruction sites of the scheme's proved functions (nine, or seven for leanXMSS) that the run
does not execute must be exactly the committed list `--unexecuted` (`symbol+0xoffset` per line);
`--update-sites` rewrites it.
"""

import argparse
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import linked_layout  # noqa: E402


PTRACE_TRACER_C = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#define VERIFY_STACK_SIZE @STACK@
// Bytes of stack above the proved frame, for the frames of the exported function and the wrapper.
#define STACK_SLACK @SLACK@
#define PK_SIZE @PK@
#define MSG_SIZE @MSG@
#define SIG_SIZE @SIG@
#define SIG_SIZE_STR "@SIG@"
#define STACK_PAGES @PAGES@
#define GUARD_PAGE_SIZE 4096

static uint8_t *alloc_guarded_ro(const uint8_t *src, size_t len) {
    size_t data_pages = (len + GUARD_PAGE_SIZE - 1) / GUARD_PAGE_SIZE;
    size_t total = (data_pages + 2) * GUARD_PAGE_SIZE;
    uint8_t *base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap guarded ro"); _exit(14); }
    if (mprotect(base, GUARD_PAGE_SIZE, PROT_NONE) != 0) { perror("mprotect lo"); _exit(14); }
    if (mprotect(base + (data_pages + 1) * GUARD_PAGE_SIZE, GUARD_PAGE_SIZE, PROT_NONE) != 0) {
        perror("mprotect hi"); _exit(14);
    }
    uint8_t *ptr = base + (data_pages + 1) * GUARD_PAGE_SIZE - len;
    memcpy(ptr, src, len);
    if (mprotect(base + GUARD_PAGE_SIZE, data_pages * GUARD_PAGE_SIZE, PROT_READ) != 0) {
        perror("mprotect ro"); _exit(14);
    }
    return ptr;
}

#define LEAN_XMSS @XMSS@
#define LEAF_INDEX @LEAF@u

#if LEAN_XMSS
// lpq_xmss_verify(pk, pk_len, msg, msg_len, leaf_index, sig, sig_len): the last on the stack.
typedef int32_t (*verify_fn)(const uint8_t*, size_t, const uint8_t*, size_t, uint32_t, const uint8_t*, size_t);
#else
typedef int32_t (*verify_fn)(const uint8_t*, size_t, const uint8_t*, size_t, const uint8_t*, size_t);
#endif

__attribute__((noinline))
static int32_t call_on_stack(
    verify_fn fn, const uint8_t *pk, const uint8_t *msg, const uint8_t *sig, void *stk_top
) {
    int32_t ret;
    register const uint8_t *r_rdi __asm__("rdi") = pk;
    register size_t r_rsi __asm__("rsi") = PK_SIZE;
    register const uint8_t *r_rdx __asm__("rdx") = msg;
    register size_t r_rcx __asm__("rcx") = MSG_SIZE;
#if LEAN_XMSS
    register uint64_t r_r8  __asm__("r8")  = LEAF_INDEX;
    register const uint8_t *r_r9  __asm__("r9")  = sig;
#else
    register const uint8_t *r_r8  __asm__("r8")  = sig;
    register size_t r_r9  __asm__("r9")  = SIG_SIZE;
#endif
    __asm__ volatile (
        "movq %%rsp, %%r11\n\t"
        "movq %[stk], %%rsp\n\t"
        "pushq %%r11\n\t"
#if LEAN_XMSS
        "subq $16, %%rsp\n\t"
        "pushq $" SIG_SIZE_STR "\n\t"
#else
        "subq $8, %%rsp\n\t"
#endif
        "callq *%[fn]\n\t"
#if LEAN_XMSS
        "addq $24, %%rsp\n\t"
#else
        "addq $8, %%rsp\n\t"
#endif
        "popq %%rsp\n\t"
        : "=a"(ret), "+r"(r_rdi), "+r"(r_rsi), "+r"(r_rdx), "+r"(r_rcx), "+r"(r_r8), "+r"(r_r9)
        : [fn] "r"(fn), [stk] "r"(stk_top)
        : "r10", "r11", "memory", "cc"
    );
    return ret;
}

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static void read_hex_line(FILE *f, uint8_t *out, size_t n) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t len = getline(&line, &cap, f);
    if (len < (ssize_t)(2 * n)) {
        fprintf(stderr, "short hex line\n");
        exit(2);
    }
    for (size_t i = 0; i < n; i++) {
        out[i] = (uint8_t)((hexval(line[2 * i]) << 4) | hexval(line[2 * i + 1]));
    }
    free(line);
}

static uint64_t find_load_bias(pid_t pid, const char *elf_real, uint64_t first_load_diff) {
    char path[128];
    snprintf(path, sizeof(path), "/proc/%d/maps", pid);
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen maps"); exit(3); }
    char line[1024];
    int found = 0;
    uint64_t best_off = ~0ULL;
    uint64_t best_bias = 0;
    while (fgets(line, sizeof(line), f)) {
        unsigned long long start = 0, end = 0, foff = 0;
        char perms[16], dev[32], mapped[512];
        mapped[0] = '\0';
        int n = sscanf(line, "%llx-%llx %15s %llx %31s %*s %511[^\n]", &start, &end, perms, &foff, dev, mapped);
        if (n < 6) continue;
        char *p = mapped;
        while (*p == ' ' || *p == '\t') p++;
        char resolved[4096];
        if (!realpath(p, resolved)) continue;
        if (strcmp(resolved, elf_real) != 0) continue;
        if (!found || foff < best_off) {
            found = 1;
            best_off = foff;
            best_bias = (uint64_t)start - (uint64_t)foff - first_load_diff;
        }
    }
    fclose(f);
    if (!found) { fprintf(stderr, "ELF %s not found in /proc/%d/maps\n", elf_real, pid); exit(4); }
    return best_bias;
}

static void read_child_mem(pid_t pid, uint64_t addr, uint8_t *buf, size_t len) {
    char path[128];
    snprintf(path, sizeof(path), "/proc/%d/mem", pid);
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen mem"); exit(5); }
    if (fseeko(f, (off_t)addr, SEEK_SET) != 0) { perror("fseeko mem"); exit(5); }
    if (fread(buf, 1, len, f) != len) { perror("fread mem"); exit(5); }
    fclose(f);
}

static void write_hex_json(FILE *f, const uint8_t *buf, size_t len) {
    fputc('"', f);
    for (size_t i = 0; i < len; i++) fprintf(f, "%02x", buf[i]);
    fputc('"', f);
}

static void write_regs_record(FILE *f, const struct user_regs_struct *r) {
    uint64_t rec[18] = {
        r->rip, r->rax, r->rbx, r->rcx, r->rdx, r->rsi, r->rdi, r->rbp, r->rsp,
        r->r8, r->r9, r->r10, r->r11, r->r12, r->r13, r->r14, r->r15, r->eflags
    };
    if (fwrite(rec, sizeof(uint64_t), 18, f) != 18) {
        perror("fwrite trace");
        exit(6);
    }
}

static void write_bin_file(const char *path, const uint8_t *buf, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) { perror("fopen bin"); exit(6); }
    if (fwrite(buf, 1, len, f) != len) { perror("fwrite bin"); exit(6); }
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc < 15) {
        fprintf(stderr, "usage: tracer ELF_SO KAT_HEX TAMPER_OFF FIRST_LOAD_DIFF ENTRY_VADDR MEMCPY_VADDR MEMSET_VADDR RC_VADDR GOT_MEMCPY GOT_MEMSET SNAP_JSON TRACE_BIN STACK_INIT_BIN STACK_EXIT_BIN\n");
        return 2;
    }
    const char *elf_so = argv[1];
    const char *kat_hex = argv[2];
    int tamper_off = atoi(argv[3]);
    uint64_t first_load_diff = strtoull(argv[4], NULL, 0);
    uint64_t entry_vaddr = strtoull(argv[5], NULL, 0);
    uint64_t memcpy_vaddr = strtoull(argv[6], NULL, 0);
    uint64_t memset_vaddr = strtoull(argv[7], NULL, 0);
    uint64_t rc_vaddr = strtoull(argv[8], NULL, 0);
    uint64_t got_memcpy_vaddr = strtoull(argv[9], NULL, 0);
    uint64_t got_memset_vaddr = strtoull(argv[10], NULL, 0);
    const char *snap_path = argv[11];
    const char *trace_path = argv[12];
    const char *stack_init_path = argv[13];
    const char *stack_exit_path = argv[14];

    char elf_real[4096];
    if (!realpath(elf_so, elf_real)) { perror("realpath"); return 2; }

    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0) { perror("PTRACE_TRACEME"); _exit(10); }
        void *h = dlopen(elf_real, RTLD_NOW);
        if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); _exit(11); }
        verify_fn vfn = (verify_fn)dlsym(h, "@EXPORT@");
        if (!vfn) { fprintf(stderr, "dlsym failed\n"); _exit(12); }

        FILE *kf = fopen(kat_hex, "r");
        if (!kf) { perror("fopen kat"); _exit(13); }
        uint8_t pk_tmp[PK_SIZE], msg_tmp[MSG_SIZE], sig_tmp[SIG_SIZE];
        read_hex_line(kf, pk_tmp, PK_SIZE);
        read_hex_line(kf, sig_tmp, SIG_SIZE);
        fclose(kf);
        for (int i = 0; i < MSG_SIZE; i++) msg_tmp[i] = (uint8_t)((7 * i + 3) & 0xff);
        if (tamper_off >= 0 && tamper_off < SIG_SIZE) sig_tmp[tamper_off] ^= 0x01;

        uint8_t *pk_ro = alloc_guarded_ro(pk_tmp, PK_SIZE);
        uint8_t *msg_ro = alloc_guarded_ro(msg_tmp, MSG_SIZE);
        uint8_t *sig_ro = alloc_guarded_ro(sig_tmp, SIG_SIZE);

        // STACK_PAGES writable pages between PROT_NONE guards: the tightest 4 KiB page-aligned
        // envelope covering VERIFY_STACK_SIZE plus the exported function's wrapper frame (STACK_SLACK).
        size_t stk_pages = STACK_PAGES;
        uint8_t *stk_base = mmap(NULL, stk_pages * GUARD_PAGE_SIZE, PROT_READ | PROT_WRITE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (stk_base == MAP_FAILED) { perror("mmap guarded stack"); _exit(15); }
        if (mprotect(stk_base, GUARD_PAGE_SIZE, PROT_NONE) != 0) { perror("mprotect stk lo"); _exit(15); }
        if (mprotect(stk_base + (stk_pages - 1) * GUARD_PAGE_SIZE, GUARD_PAGE_SIZE, PROT_NONE) != 0) {
            perror("mprotect stk hi"); _exit(15);
        }
        uint8_t *stk_top = stk_base + GUARD_PAGE_SIZE + VERIFY_STACK_SIZE + STACK_SLACK;

        raise(SIGSTOP);
        int32_t rc = call_on_stack(vfn, pk_ro, msg_ro, sig_ro, stk_top);
        _exit(rc == 0 ? 0 : 1);
    }

    int status = 0;
    if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status)) {
        fprintf(stderr, "child did not stop at initial SIGSTOP\n");
        return 3;
    }

    uint64_t load_bias = find_load_bias(pid, elf_real, first_load_diff);
    uint64_t live_entry = load_bias + entry_vaddr;

    // Set int3 software breakpoint at live @ENTRY@ entry.
    errno = 0;
    long orig_word = ptrace(PTRACE_PEEKTEXT, pid, (void*)live_entry, NULL);
    if (errno != 0) { perror("PTRACE_PEEKTEXT"); return 4; }
    long bp_word = (orig_word & ~0xFFL) | 0xCCL;
    if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)bp_word) != 0) { perror("PTRACE_POKETEXT bp"); return 4; }
    if (ptrace(PTRACE_CONT, pid, NULL, NULL) != 0) { perror("PTRACE_CONT"); return 4; }

    if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) {
        fprintf(stderr, "child did not hit @ENTRY@ breakpoint (status=0x%x)\n", status);
        return 5;
    }

    struct user_regs_struct regs_entry;
    if (ptrace(PTRACE_GETREGS, pid, NULL, &regs_entry) != 0) { perror("PTRACE_GETREGS entry"); return 5; }
    regs_entry.rip -= 1;
    if (regs_entry.rip != live_entry) {
        fprintf(stderr, "unexpected rip 0x%llx != 0x%llx\n", (unsigned long long)regs_entry.rip, (unsigned long long)live_entry);
        return 5;
    }
    if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)orig_word) != 0) { perror("PTRACE_POKETEXT restore"); return 5; }
    if (ptrace(PTRACE_SETREGS, pid, NULL, &regs_entry) != 0) { perror("PTRACE_SETREGS"); return 5; }

    uint64_t ret_addr = 0;
    read_child_mem(pid, regs_entry.rsp, (uint8_t*)&ret_addr, 8);
    uint8_t pk[PK_SIZE], msg[MSG_SIZE], sig[SIG_SIZE], rc_init[192], stk_init[VERIFY_STACK_SIZE];
    read_child_mem(pid, regs_entry.rdi, pk, PK_SIZE);
    read_child_mem(pid, regs_entry.rsi, msg, MSG_SIZE);
    read_child_mem(pid, regs_entry.rdx, sig, SIG_SIZE);
    read_child_mem(pid, load_bias + rc_vaddr, rc_init, 192);
    read_child_mem(pid, regs_entry.rsp - VERIFY_STACK_SIZE, stk_init, VERIFY_STACK_SIZE);
    write_bin_file(stack_init_path, stk_init, VERIFY_STACK_SIZE);

    uint64_t got_memcpy_val = 0, got_memset_val = 0;
    read_child_mem(pid, load_bias + got_memcpy_vaddr, (uint8_t*)&got_memcpy_val, 8);
    read_child_mem(pid, load_bias + got_memset_vaddr, (uint8_t*)&got_memset_val, 8);
    if (got_memcpy_val != load_bias + memcpy_vaddr || got_memset_val != load_bias + memset_vaddr) {
        fprintf(stderr, "live GOT target mismatch!\n");
        return 6;
    }

    FILE *tf = fopen(trace_path, "wb");
    if (!tf) { perror("fopen trace"); return 6; }
    write_regs_record(tf, &regs_entry);

    struct user_regs_struct cur = regs_entry;
    uint64_t hw_steps = 1;
    while (cur.rip != ret_addr) {
        if (ptrace(PTRACE_SINGLESTEP, pid, NULL, NULL) != 0) { perror("PTRACE_SINGLESTEP"); return 7; }
        if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) {
            fprintf(stderr, "child stopped unexpectedly at hw_step=%llu (status=0x%x sig=%d)\n",
                    (unsigned long long)hw_steps, status, WIFSTOPPED(status) ? WSTOPSIG(status) : -1);
            return 7;
        }
        if (ptrace(PTRACE_GETREGS, pid, NULL, &cur) != 0) { perror("PTRACE_GETREGS loop"); return 7; }
        write_regs_record(tf, &cur);
        hw_steps++;
        if (hw_steps > 20000000ULL) {
            fprintf(stderr, "exceeded 20M hardware steps\n");
            return 8;
        }
    }
    fclose(tf);

    uint8_t stk_exit[VERIFY_STACK_SIZE];
    uint64_t ret_addr_exit = 0, got_memcpy_exit = 0, got_memset_exit = 0;
    uint8_t pk_exit[PK_SIZE], msg_exit[MSG_SIZE], sig_exit[SIG_SIZE], rc_exit[192];
    read_child_mem(pid, regs_entry.rsp - VERIFY_STACK_SIZE, stk_exit, VERIFY_STACK_SIZE);
    read_child_mem(pid, regs_entry.rsp, (uint8_t*)&ret_addr_exit, 8);
    read_child_mem(pid, regs_entry.rdi, pk_exit, PK_SIZE);
    read_child_mem(pid, regs_entry.rsi, msg_exit, MSG_SIZE);
    read_child_mem(pid, regs_entry.rdx, sig_exit, SIG_SIZE);
    read_child_mem(pid, load_bias + rc_vaddr, rc_exit, 192);
    read_child_mem(pid, load_bias + got_memcpy_vaddr, (uint8_t*)&got_memcpy_exit, 8);
    read_child_mem(pid, load_bias + got_memset_vaddr, (uint8_t*)&got_memset_exit, 8);
    write_bin_file(stack_exit_path, stk_exit, VERIFY_STACK_SIZE);

    const char *modified = ret_addr_exit != ret_addr ? "the return address"
        : memcmp(pk_exit, pk, PK_SIZE) != 0 ? "the public key"
        : memcmp(msg_exit, msg, MSG_SIZE) != 0 ? "the message"
        : memcmp(sig_exit, sig, SIG_SIZE) != 0 ? "the signature"
        : memcmp(rc_exit, rc_init, 192) != 0 ? "the round constants"
        : got_memcpy_exit != got_memcpy_val ? "the memcpy GOT slot"
        : got_memset_exit != got_memset_val ? "the memset GOT slot" : NULL;
    if (modified) {
        fprintf(stderr, "hardware read-only region modified during @ENTRY@: %s\n", modified);
        return 8;
    }

    ptrace(PTRACE_KILL, pid, NULL, NULL);
    waitpid(pid, &status, 0);

    FILE *sf = fopen(snap_path, "w");
    if (!sf) { perror("fopen snap"); return 9; }
    fprintf(sf, "{\n");
    fprintf(sf, "  \"arch\": \"x86_64\",\n");
    fprintf(sf, "  \"elf_path\": \"%s\",\n", elf_real);
    fprintf(sf, "  \"load_bias\": %llu,\n", (unsigned long long)load_bias);
    fprintf(sf, "  \"entry_vaddr_live\": %llu,\n", (unsigned long long)live_entry);
    fprintf(sf, "  \"ret_addr\": %llu,\n", (unsigned long long)ret_addr);
    fprintf(sf, "  \"rax_exit\": %llu,\n", (unsigned long long)cur.rax);
    fprintf(sf, "  \"hw_steps\": %llu,\n", (unsigned long long)hw_steps);
    fprintf(sf, "  \"live_rodata\": {\"rc\": %llu},\n",
            (unsigned long long)(load_bias + rc_vaddr));
    fprintf(sf, "  \"live_got_addrs\": {\"memcpy\": %llu, \"memset\": %llu},\n",
            (unsigned long long)(load_bias + got_memcpy_vaddr), (unsigned long long)(load_bias + got_memset_vaddr));
    fprintf(sf, "  \"live_got_vals\": {\"memcpy\": %llu, \"memset\": %llu},\n",
            (unsigned long long)got_memcpy_val, (unsigned long long)got_memset_val);
    fprintf(sf, "  \"regs_entry\": {\n");
    fprintf(sf, "    \"rax\": %llu, \"rbx\": %llu, \"rcx\": %llu, \"rdx\": %llu,\n",
            (unsigned long long)regs_entry.rax, (unsigned long long)regs_entry.rbx,
            (unsigned long long)regs_entry.rcx, (unsigned long long)regs_entry.rdx);
    fprintf(sf, "    \"rsi\": %llu, \"rdi\": %llu, \"rbp\": %llu, \"rsp\": %llu,\n",
            (unsigned long long)regs_entry.rsi, (unsigned long long)regs_entry.rdi,
            (unsigned long long)regs_entry.rbp, (unsigned long long)regs_entry.rsp);
    fprintf(sf, "    \"r8\": %llu, \"r9\": %llu, \"r10\": %llu, \"r11\": %llu,\n",
            (unsigned long long)regs_entry.r8, (unsigned long long)regs_entry.r9,
            (unsigned long long)regs_entry.r10, (unsigned long long)regs_entry.r11);
    fprintf(sf, "    \"r12\": %llu, \"r13\": %llu, \"r14\": %llu, \"r15\": %llu, \"rip\": %llu, \"eflags\": %llu\n",
            (unsigned long long)regs_entry.r12, (unsigned long long)regs_entry.r13,
            (unsigned long long)regs_entry.r14, (unsigned long long)regs_entry.r15,
            (unsigned long long)regs_entry.rip, (unsigned long long)regs_entry.eflags);
    fprintf(sf, "  },\n");
    fprintf(sf, "  \"pk_hex\": "); write_hex_json(sf, pk, PK_SIZE); fprintf(sf, ",\n");
    fprintf(sf, "  \"msg_hex\": "); write_hex_json(sf, msg, MSG_SIZE); fprintf(sf, ",\n");
    fprintf(sf, "  \"sig_hex\": "); write_hex_json(sf, sig, SIG_SIZE); fprintf(sf, "\n");
    fprintf(sf, "}\n");
    fclose(sf);

    printf("TRACED physical x86_64 CPU (guarded stack + RO inputs): load_bias=0x%llx rsp=0x%llx hw_steps=%llu rax=%llu\n",
           (unsigned long long)load_bias, (unsigned long long)regs_entry.rsp,
           (unsigned long long)hw_steps, (unsigned long long)cur.rax);
    return 0;
}
"""


# What differs between the schemes in the tracer: the exported function that reaches the proved
# entry, and the stack above the proved frame that its frames get. leanXMSS's 8 KiB are an
# allowance, not a measured bound: `lpq_xmss_verify`'s frame holds a decoded signature, more than
# 4 KiB.
# The leaf index of leanXMSS's known answer, which `known_answer.hex` does not hold
# (`cli/CheckXmssBytesKat.lean`'s `knownLeafIndex`).
XMSS_KNOWN_LEAF_INDEX = 0xA5C37E19

TRACER = {
    "sphincs": {"export": "lpq_sphincs_verify", "slack": 1024},
    "xmss": {"export": "lpq_xmss_verify", "slack": 8192},
}


def tracer_source(scheme, sizes):
    """The tracer's C source for `scheme`, with the sizes of its statement (`statement_sizes`)."""
    cfg = linked_layout.SCHEMES[scheme]
    slack = TRACER[scheme]["slack"]
    pages = -(-(sizes["stack"] + slack) // 4096) + 2
    subst = {
        "@STACK@": sizes["stack"], "@PK@": sizes["pk"], "@MSG@": sizes["msg"], "@SIG@": sizes["sig"],
        "@PAGES@": pages, "@SLACK@": slack,
        "@XMSS@": int(scheme == "xmss"), "@LEAF@": XMSS_KNOWN_LEAF_INDEX if scheme == "xmss" else 0,
        "@EXPORT@": TRACER[scheme]["export"], "@ENTRY@": cfg["entry"],
    }
    src = PTRACE_TRACER_C
    for key, value in subst.items():
        src = src.replace(key, str(value))
    return src


def main():
    parser = argparse.ArgumentParser(description="Full-instruction differential check: Kraken x86-64 vs physical CPU")
    parser.add_argument("--scheme", choices=sorted(linked_layout.SCHEMES), default="sphincs")
    parser.add_argument("--elf", help="Path to linked x86-64 .so (default: bindings/target/release/liblean_pq_native.so)")
    parser.add_argument("--kat-hex", help="Path to known_answer.hex")
    parser.add_argument("--tamper-offset", type=int, default=-1, help="Flip bit 0 of sig[offset] (-1 for valid)")
    parser.add_argument("--undef-seed", type=int, default=0, help="Seed for Kraken Effects.undefined")
    parser.add_argument("--unexecuted", required=True, help="Committed list of the sites the run does not execute")
    parser.add_argument("--update-sites", action="store_true", help="Rewrite --unexecuted instead of checking it")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    args = parser.parse_args()

    run_dir = pathlib.Path(__file__).resolve().parent
    native_dir = run_dir.parent
    repo_root = native_dir.parents[1]
    elf_path = pathlib.Path(args.elf) if args.elf else repo_root / "bindings/target/release/liblean_pq_native.so"
    crate = f"lean_{args.scheme}"
    kat_path = pathlib.Path(args.kat_hex) if args.kat_hex else repo_root / f"crates/{crate}/tests/{crate}/known_answer.hex"

    funcs, rodata, got_slots, fn_sizes, _, _ = linked_layout.inspect_elf(
        "x86_64", elf_path, args.clang, args.objdump,
        ["--no-wrappers"] if args.scheme == "xmss" else [], scheme=args.scheme
    )
    _, _, first_diff = linked_layout.elf_type(elf_path)

    run_elf_bin = native_dir / ".lake/build/bin/run-elf-x64"
    if not run_elf_bin.exists():
        subprocess.run(["lake", "build", "run-elf-x64"], cwd=native_dir, check=True)

    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = pathlib.Path(tmp)
        tracer_c = tmp_p / "ptrace_tracer.c"
        tracer_bin = tmp_p / "ptrace_tracer"
        tracer_c.write_text(tracer_source(args.scheme, linked_layout.statement_sizes("x86_64", args.scheme)))
        subprocess.run([args.clang, "-O2", str(tracer_c), "-ldl", "-o", str(tracer_bin)], check=True)

        snap_json = tmp_p / "snap.json"
        trace_bin = tmp_p / "trace.bin"
        stack_init_bin = tmp_p / "stack_init.bin"
        stack_exit_bin = tmp_p / "stack_exit.bin"
        layout_json = tmp_p / "layout.json"

        subprocess.run(
            [
                str(tracer_bin),
                str(elf_path.resolve()),
                str(kat_path.resolve()),
                str(args.tamper_offset),
                hex(first_diff),
                hex(funcs[linked_layout.SCHEMES[args.scheme]["entry"]][0]),
                hex(funcs["memcpy"][0]),
                hex(funcs["memset"][0]),
                hex(rodata["rc"]),
                hex(got_slots["memcpy"]),
                hex(got_slots["memset"]),
                str(snap_json),
                str(trace_bin),
                str(stack_init_bin),
                str(stack_exit_bin),
            ],
            check=True,
        )

        snap = json.loads(snap_json.read_text())
        expected_rax = 1 if args.tamper_offset < 0 else 0
        if snap["rax_exit"] != expected_rax:
            raise SystemExit(f"physical CPU returned rax={snap['rax_exit']}, expected {expected_rax}")

        if args.scheme == "sphincs":
            subprocess.run(
                [
                    sys.executable,
                    str(run_dir / "elf_witness.py"),
                    "--arch", "x86_64",
                    "--elf", str(elf_path),
                    "--snapshot", str(snap_json),
                    "--emit-layout-json", str(layout_json),
                ],
                check=True,
            )
        else:
            # `xmss_witness.py` writes no layout for x86-64 `xmss_verify` (it stops at the alignment
            # directives that pad zero bytes), so the layout is the checked one at the live load bias.
            layout = linked_layout.layout_json("x86_64", funcs, rodata, got_slots, fn_sizes, snap["load_bias"])
            if snap["live_rodata"] != layout["rodata"] or snap["live_got_addrs"] != layout["got_slots"]:
                raise SystemExit("snapshot live rodata or GOT addresses disagree with the shifted ELF layout")
            for sym in ("memcpy", "memset"):
                if snap["live_got_vals"][sym] != layout["funcs"][sym]["vaddr"]:
                    raise SystemExit(f"snapshot live GOT target for {sym} disagrees with the shifted ELF layout")
            layout_json.write_text(json.dumps(layout))

        subprocess.run(
            [
                str(run_elf_bin),
                "--scheme", args.scheme,
                "--layout", str(layout_json),
                "--snapshot", str(snap_json),
                "--trace-bin", str(trace_bin),
                "--stack-init-bin", str(stack_init_bin),
                "--stack-exit-bin", str(stack_exit_bin),
                "--undef-seed", str(args.undef_seed),
            ],
            check=True,
        )

        # Kraken agreed with every hardware `rip`, so the trace gives the executed sites.
        bias = snap["load_bias"]
        data = trace_bin.read_bytes()
        executed = {struct.unpack_from("<Q", data, off)[0] - bias for off in range(0, len(data), 144)}
        linked_layout.check_sites(
            args.unexecuted, linked_layout.site_names(funcs, fn_sizes, "x86_64"), executed, args.update_sites
        )


if __name__ == "__main__":
    main()
