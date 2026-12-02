#!/usr/bin/env python3
"""Full-instruction differential check: Kraken x86-64 `step1` vs physical x86-64 CPU.

Usage:
  diff_kraken_cpu.py [--elf PATH] [--kat-hex PATH] [--tamper-offset N] [--undef-seed N] [--min-unique-pcs N]

Runs the real linked Linux x86-64 ELF (`liblean_pq_native.so` by default) loaded via `dlopen` with
live ASLR inside a guarded `mmap` stack and `PROT_READ` input buffers flanked by `PROT_NONE` guard
pages under a native C `ptrace(PTRACE_SINGLESTEP)` tracer, recording `rip`, all 16 GPRs, and
`eflags` at EVERY executed hardware instruction from `sphincs_verify` entry through `ret`, plus
the full 22,304-byte stack and read-only footprint at entry and exit. Then runs `lake exe
run-elf-x64 --trace-bin --trace-with-flags --stack-init-bin --stack-exit-bin` on the same live
ASLR layout and initial state to check bit-for-bit PC, GPR, and defined status-flag agreement at
every step and full 30,348-byte memory agreement at exit (not per-step memory snapshots).
"""

import argparse
import importlib.util
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile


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

#define SPHINCS_STACK_SIZE 22304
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

typedef int32_t (*verify_fn)(const uint8_t*, size_t, const uint8_t*, size_t, const uint8_t*, size_t);

__attribute__((noinline))
static int32_t call_on_stack(
    verify_fn fn, const uint8_t *pk, const uint8_t *msg, const uint8_t *sig, void *stk_top
) {
    int32_t ret;
    register const uint8_t *r_rdi __asm__("rdi") = pk;
    register size_t r_rsi __asm__("rsi") = 32;
    register const uint8_t *r_rdx __asm__("rdx") = msg;
    register size_t r_rcx __asm__("rcx") = 32;
    register const uint8_t *r_r8  __asm__("r8")  = sig;
    register size_t r_r9  __asm__("r9")  = 7740;
    __asm__ volatile (
        "movq %%rsp, %%r11\n\t"
        "movq %[stk], %%rsp\n\t"
        "pushq %%r11\n\t"
        "subq $8, %%rsp\n\t"
        "callq *%[fn]\n\t"
        "addq $8, %%rsp\n\t"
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
    if (argc < 16) {
        fprintf(stderr, "usage: tracer ELF_SO KAT_HEX TAMPER_OFF FIRST_LOAD_DIFF ENTRY_VADDR MEMCPY_VADDR MEMSET_VADDR RC_VADDR LH_VADDR GOT_MEMCPY GOT_MEMSET SNAP_JSON TRACE_BIN STACK_INIT_BIN STACK_EXIT_BIN\n");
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
    uint64_t lh_vaddr = strtoull(argv[9], NULL, 0);
    uint64_t got_memcpy_vaddr = strtoull(argv[10], NULL, 0);
    uint64_t got_memset_vaddr = strtoull(argv[11], NULL, 0);
    const char *snap_path = argv[12];
    const char *trace_path = argv[13];
    const char *stack_init_path = argv[14];
    const char *stack_exit_path = argv[15];

    char elf_real[4096];
    if (!realpath(elf_so, elf_real)) { perror("realpath"); return 2; }

    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0) { perror("PTRACE_TRACEME"); _exit(10); }
        void *h = dlopen(elf_real, RTLD_NOW);
        if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); _exit(11); }
        verify_fn vfn = (verify_fn)dlsym(h, "lpq_sphincs_verify");
        if (!vfn) { fprintf(stderr, "dlsym failed\n"); _exit(12); }

        FILE *kf = fopen(kat_hex, "r");
        if (!kf) { perror("fopen kat"); _exit(13); }
        uint8_t pk_tmp[32], msg_tmp[32], sig_tmp[7740];
        read_hex_line(kf, pk_tmp, 32);
        read_hex_line(kf, sig_tmp, 7740);
        fclose(kf);
        for (int i = 0; i < 32; i++) msg_tmp[i] = (uint8_t)((7 * i + 3) & 0xff);
        if (tamper_off >= 0 && tamper_off < 7740) sig_tmp[tamper_off] ^= 0x01;

        uint8_t *pk_ro = alloc_guarded_ro(pk_tmp, 32);
        uint8_t *msg_ro = alloc_guarded_ro(msg_tmp, 32);
        uint8_t *sig_ro = alloc_guarded_ro(sig_tmp, 7740);

        // 6 writable pages (24,576 B) between PROT_NONE guards: the tightest 4 KiB page-aligned
        // envelope covering SPHINCS_STACK_SIZE (22,304 B) plus lpq_sphincs_verify's wrapper frame.
        size_t stk_pages = 8;
        uint8_t *stk_base = mmap(NULL, stk_pages * GUARD_PAGE_SIZE, PROT_READ | PROT_WRITE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (stk_base == MAP_FAILED) { perror("mmap guarded stack"); _exit(15); }
        if (mprotect(stk_base, GUARD_PAGE_SIZE, PROT_NONE) != 0) { perror("mprotect stk lo"); _exit(15); }
        if (mprotect(stk_base + (stk_pages - 1) * GUARD_PAGE_SIZE, GUARD_PAGE_SIZE, PROT_NONE) != 0) {
            perror("mprotect stk hi"); _exit(15);
        }
        uint8_t *stk_top = stk_base + GUARD_PAGE_SIZE + SPHINCS_STACK_SIZE + 1024;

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

    // Set int3 software breakpoint at live sphincs_verify entry.
    errno = 0;
    long orig_word = ptrace(PTRACE_PEEKTEXT, pid, (void*)live_entry, NULL);
    if (errno != 0) { perror("PTRACE_PEEKTEXT"); return 4; }
    long bp_word = (orig_word & ~0xFFL) | 0xCCL;
    if (ptrace(PTRACE_POKETEXT, pid, (void*)live_entry, (void*)bp_word) != 0) { perror("PTRACE_POKETEXT bp"); return 4; }
    if (ptrace(PTRACE_CONT, pid, NULL, NULL) != 0) { perror("PTRACE_CONT"); return 4; }

    if (waitpid(pid, &status, 0) < 0 || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) {
        fprintf(stderr, "child did not hit sphincs_verify breakpoint (status=0x%x)\n", status);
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
    uint8_t pk[32], msg[32], sig[7740], rc_init[192], lh_init[24], stk_init[SPHINCS_STACK_SIZE];
    read_child_mem(pid, regs_entry.rdi, pk, 32);
    read_child_mem(pid, regs_entry.rsi, msg, 32);
    read_child_mem(pid, regs_entry.rdx, sig, 7740);
    read_child_mem(pid, load_bias + rc_vaddr, rc_init, 192);
    read_child_mem(pid, load_bias + lh_vaddr, lh_init, 24);
    read_child_mem(pid, regs_entry.rsp - SPHINCS_STACK_SIZE, stk_init, SPHINCS_STACK_SIZE);
    write_bin_file(stack_init_path, stk_init, SPHINCS_STACK_SIZE);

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
        if (hw_steps > 5000000ULL) {
            fprintf(stderr, "exceeded 5M hardware steps\n");
            return 8;
        }
    }
    fclose(tf);

    uint8_t stk_exit[SPHINCS_STACK_SIZE];
    uint64_t ret_addr_exit = 0, got_memcpy_exit = 0, got_memset_exit = 0;
    uint8_t pk_exit[32], msg_exit[32], sig_exit[7740], rc_exit[192], lh_exit[24];
    read_child_mem(pid, regs_entry.rsp - SPHINCS_STACK_SIZE, stk_exit, SPHINCS_STACK_SIZE);
    read_child_mem(pid, regs_entry.rsp, (uint8_t*)&ret_addr_exit, 8);
    read_child_mem(pid, regs_entry.rdi, pk_exit, 32);
    read_child_mem(pid, regs_entry.rsi, msg_exit, 32);
    read_child_mem(pid, regs_entry.rdx, sig_exit, 7740);
    read_child_mem(pid, load_bias + rc_vaddr, rc_exit, 192);
    read_child_mem(pid, load_bias + lh_vaddr, lh_exit, 24);
    read_child_mem(pid, load_bias + got_memcpy_vaddr, (uint8_t*)&got_memcpy_exit, 8);
    read_child_mem(pid, load_bias + got_memset_vaddr, (uint8_t*)&got_memset_exit, 8);
    write_bin_file(stack_exit_path, stk_exit, SPHINCS_STACK_SIZE);

    if (ret_addr_exit != ret_addr ||
        memcmp(pk_exit, pk, 32) != 0 ||
        memcmp(msg_exit, msg, 32) != 0 ||
        memcmp(sig_exit, sig, 7740) != 0 ||
        memcmp(rc_exit, rc_init, 192) != 0 ||
        memcmp(lh_exit, lh_init, 24) != 0 ||
        got_memcpy_exit != got_memcpy_val ||
        got_memset_exit != got_memset_val) {
        fprintf(stderr, "hardware read-only region modified during sphincs_verify!\n");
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
    fprintf(sf, "  \"live_rodata\": {\"rc\": %llu, \"lh\": %llu},\n",
            (unsigned long long)(load_bias + rc_vaddr), (unsigned long long)(load_bias + lh_vaddr));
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
    fprintf(sf, "  \"pk_hex\": "); write_hex_json(sf, pk, 32); fprintf(sf, ",\n");
    fprintf(sf, "  \"msg_hex\": "); write_hex_json(sf, msg, 32); fprintf(sf, ",\n");
    fprintf(sf, "  \"sig_hex\": "); write_hex_json(sf, sig, 7740); fprintf(sf, "\n");
    fprintf(sf, "}\n");
    fclose(sf);

    printf("TRACED physical x86_64 CPU (guarded stack + RO inputs): load_bias=0x%llx rsp=0x%llx hw_steps=%llu rax=%llu\n",
           (unsigned long long)load_bias, (unsigned long long)regs_entry.rsp,
           (unsigned long long)hw_steps, (unsigned long long)cur.rax);
    return 0;
}
"""


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def first_pt_load_diff(elf_path):
    data = pathlib.Path(elf_path).read_bytes()
    _, _, _, _, phoff, _, _, _, phentsize, phnum = struct.unpack_from("<HHIQQQIHHH", data, 16)
    for i in range(phnum):
        off = phoff + i * phentsize
        p_type, _, p_offset, p_vaddr = struct.unpack_from("<IIQQ", data, off)
        if p_type == 1:
            return p_vaddr - p_offset
    raise SystemExit(f"no PT_LOAD in {elf_path}")


def main():
    parser = argparse.ArgumentParser(description="Full-instruction differential check: Kraken x86-64 vs physical CPU")
    parser.add_argument("--elf", help="Path to linked x86-64 .so (default: bindings/target/release/liblean_pq_native.so)")
    parser.add_argument("--kat-hex", help="Path to known_answer.hex")
    parser.add_argument("--tamper-offset", type=int, default=-1, help="Flip bit 0 of sig[offset] (-1 for valid)")
    parser.add_argument("--undef-seed", type=int, default=0, help="Seed for Kraken Effects.undefined")
    parser.add_argument("--min-unique-pcs", type=int, default=0, help="Fail if fewer unique PCs execute")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--objdump", default=os.environ.get("OBJDUMP", "llvm-objdump"))
    args = parser.parse_args()

    run_dir = pathlib.Path(__file__).resolve().parent
    native_dir = run_dir.parent
    repo_root = native_dir.parents[1]
    elf_path = pathlib.Path(args.elf) if args.elf else repo_root / "bindings/target/release/liblean_pq_native.so"
    kat_path = pathlib.Path(args.kat_hex) if args.kat_hex else repo_root / "crates/lean_sphincs/tests/lean_sphincs/known_answer.hex"
    asm_path = native_dir / "rustc/asm/signatures-x86_64.s"

    cle = load_module(run_dir / "check-linked-elf.py", "check_linked_elf")
    ew = load_module(run_dir / "elf_witness.py", "elf_witness")
    funcs, rodata, got_slots, _ = ew.inspect_elf(cle, "x86_64", asm_path, elf_path, args.clang, args.objdump)
    first_diff = first_pt_load_diff(elf_path)

    run_elf_bin = native_dir / ".lake/build/bin/run-elf-x64"
    if not run_elf_bin.exists():
        subprocess.run(["lake", "build", "run-elf-x64"], cwd=native_dir, check=True)

    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = pathlib.Path(tmp)
        tracer_c = tmp_p / "ptrace_tracer.c"
        tracer_bin = tmp_p / "ptrace_tracer"
        tracer_c.write_text(PTRACE_TRACER_C)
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
                hex(funcs["sphincs_verify"][0]),
                hex(funcs["memcpy"][0]),
                hex(funcs["memset"][0]),
                hex(rodata["rc"]),
                hex(rodata["lh"]),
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

        subprocess.run(
            [
                str(run_elf_bin),
                "--layout", str(layout_json),
                "--snapshot", str(snap_json),
                "--trace-bin", str(trace_bin),
                "--trace-with-flags",
                "--stack-init-bin", str(stack_init_bin),
                "--stack-exit-bin", str(stack_exit_bin),
                "--undef-seed", str(args.undef_seed),
                "--min-unique-pcs", str(args.min_unique_pcs),
            ],
            check=True,
        )


if __name__ == "__main__":
    main()
