#!/usr/bin/env python3
"""Runs a static Linux ELF of x86-64 or AArch64 under the Unicorn emulator, on any host.

Usage:
  emulate_elf.py ELF

`ELF` is a program with no C library and no arguments, as `empirical-check.sh` links `replay-kat.c`: its `PT_LOAD`
segments are mapped at their addresses, it starts at its entry on an aligned stack, and it makes two system calls,
`write` (whose bytes go to this process's standard output) and `exit_group` (whose status this process exits with).
Any other system call, a trap or an unmapped access fails.
"""

import struct
import sys

from unicorn import (UC_ARCH_ARM64, UC_ARCH_X86, UC_HOOK_INSN, UC_HOOK_INTR, UC_MODE_64, UC_MODE_ARM, Uc, UcError)
from unicorn import arm64_const as A64
from unicorn import x86_const as X86

PAGE = 0x1000
STACK_TOP = 0x7000_0000
STACK_SIZE = 0x10_0000
EM_X86_64, EM_AARCH64 = 62, 183
# The registers of a system call (its number, its three arguments, its result), the stack pointer and the program
# counter; then the numbers of `write` and `exit_group`.
ABI = {
    EM_X86_64: (X86.UC_X86_REG_RAX, (X86.UC_X86_REG_RDI, X86.UC_X86_REG_RSI, X86.UC_X86_REG_RDX), X86.UC_X86_REG_RAX,
                X86.UC_X86_REG_RSP, X86.UC_X86_REG_RIP, 1, 231),
    EM_AARCH64: (A64.UC_ARM64_REG_X8, (A64.UC_ARM64_REG_X0, A64.UC_ARM64_REG_X1, A64.UC_ARM64_REG_X2),
                 A64.UC_ARM64_REG_X0, A64.UC_ARM64_REG_SP, A64.UC_ARM64_REG_PC, 64, 94),
}


def load(mu, elf):
    """Maps the `PT_LOAD` segments of `elf` and returns its entry."""
    if elf[:6] != b"\x7fELF\x02\x01":
        sys.exit("not a little-endian ELF64 file")
    entry, phoff = struct.unpack_from("<QQ", elf, 24)
    phentsize, phnum = struct.unpack_from("<HH", elf, 54)
    mapped = set()
    for i in range(phnum):
        p_type, _, offset, vaddr, _, filesz, memsz, _ = struct.unpack_from("<IIQQQQQQ", elf, phoff + i * phentsize)
        if p_type != 1 or memsz == 0:
            continue
        for page in range(vaddr // PAGE, (vaddr + memsz + PAGE - 1) // PAGE):
            if page not in mapped:
                mapped.add(page)
                mu.mem_map(page * PAGE, PAGE)
        mu.mem_write(vaddr, elf[offset:offset + filesz])
    return entry


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    with open(sys.argv[1], "rb") as f:
        elf = f.read()
    machine = struct.unpack_from("<H", elf, 18)[0]
    if machine not in ABI:
        sys.exit(f"machine {machine}: neither x86-64 nor AArch64")
    number, args, result, sp, pc, sys_write, sys_exit = ABI[machine]
    mu = Uc(UC_ARCH_X86, UC_MODE_64) if machine == EM_X86_64 else Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    entry = load(mu, elf)
    mu.mem_map(STACK_TOP - STACK_SIZE, STACK_SIZE)
    mu.reg_write(sp, STACK_TOP - 0x100)
    status = []

    def syscall(mu, *_):
        n, (a, b, c) = mu.reg_read(number), [mu.reg_read(r) for r in args]
        if n == sys_write and a == 1:
            sys.stdout.buffer.write(bytes(mu.mem_read(b, c)))
            mu.reg_write(result, c)
        elif n == sys_exit:
            status.append(a & 0xff)
            mu.emu_stop()
        else:
            print(f"system call {n}: neither write to standard output nor exit_group", file=sys.stderr)
            status.append(2)
            mu.emu_stop()

    def interrupt(mu, intno, _):
        # 2 is a supervisor call (`svc`). Any other exception is a trap.
        if intno == 2:
            syscall(mu)
        else:
            print(f"exception {intno} at {mu.reg_read(pc):#x}", file=sys.stderr)
            status.append(2)
            mu.emu_stop()

    if machine == EM_X86_64:
        mu.hook_add(UC_HOOK_INSN, syscall, None, 1, 0, X86.UC_X86_INS_SYSCALL)
    mu.hook_add(UC_HOOK_INTR, interrupt)
    try:
        mu.emu_start(entry, 0)
    except UcError as e:
        sys.stdout.flush()
        sys.exit(f"{e} at {mu.reg_read(pc):#x}")
    sys.stdout.flush()
    if not status:
        sys.exit("the program stopped without exit_group")
    sys.exit(status[0])


if __name__ == "__main__":
    main()
