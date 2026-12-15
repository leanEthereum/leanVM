#!/usr/bin/env python3
"""End-to-end positive and adversarial mutation tests for the pure Lean linked-ELF verifiers
(`check-linked-elf-x64` and `check-linked-elf-arm`).

Verifies:
- Positive: real `bindings/target/release/liblean_pq_native.so` (if built), freshly linked
  x86-64 and AArch64 shared libraries (`ld.lld` and GNU `ld.bfd`), static `ET_EXEC` binaries
  (x86-64 `ld.bfd` and `ld.lld`, AArch64 `ld.lld`) whose GOT lies in a read-only segment, and
  section-header-stripped (`e_shnum = 0`) versions of the shared libraries and of the x86-64
  `ld.bfd` and AArch64 static binaries (using only `--entry-hint` on the two wrappers so all
  callees, `.rodata` tables, and GOT slots are discovered purely by decoding).
- GOT of a file that may run without a dynamic loader (no `PT_INTERP`): musl's static startup
  (`crt1.o`, `rcrt1.o`) does not apply `PT_GNU_RELRO`, so a static `ET_EXEC`, a static PIE
  (`DF_1_PIE`) or a shared library with an entry point (`-e _start`) whose GOT slots lie in a
  writable segment MUST fail, covered by `PT_GNU_RELRO` (the linkers' default layout) or not
  (`-z norelro`), while the same PIE with a `PT_INTERP` MUST pass. An `ET_EXEC` without
  `PT_INTERP` whose read-only GOT slot has a relocation, which nothing applies, MUST fail. Without
  section headers, nothing shows that a static binary has no `IRELATIVE` records, so one with a
  writable segment MUST fail.
- Lazy binding: glibc writes `GOT[1]`, `GOT[2]` and the `DT_TLSDESC_GOT` word with no relocation
  record, so a library linked with `-z lazy` whose `DT_PLTGOT` or `DT_TLSDESC_GOT` puts such a word
  on a proved GOT slot MUST fail, while the same library unchanged, or linked with `-z now`, MUST
  pass.
- `PT_DYNAMIC`: glibc's loader writes it with no relocation record (`DT_DEBUG`, for one), so a
  library whose `PT_DYNAMIC` covers a proved GOT slot MUST fail.
- Relocation write widths: `R_X86_64_TLSDESC` (16 bytes) at a GOT slot or a `.rodata` table less
  8, `R_AARCH64_TLSDESC` at a `.rodata` table less 8, a relocation type outside the allow list, and
  a static `ET_EXEC` with an `IRELATIVE` record, in an allocated relocation section of another
  name and without section headers, MUST fail.
- Negative (35+ targeted mutations + 100 randomized `PT_DYNAMIC` fuzz cases, every targeted one
  MUST fail with non-zero exit and zero panics under `LEAN_ABORT_ON_PANIC=1`):
  1-18. Code/rodata flips, relaxed `GOTPCRELX`, GOT relocation tampering, writable `.rodata`,
        exec/absent `PT_GNU_STACK`, `.dynsym` export (with and without `e_shnum=0`), NEON word,
        relocations overlapping `.text`/`.rodata`, `R_X86_64_RELATIVE` `symIdx!=0` / `addend<0`.
  19.   Real GNU `ld.bfd` relaxed `GOTPCRELX` (`movq@GOTPCREL -> leaq`) when `--no-relax` omitted.
  20-38. Targeted `PT_DYNAMIC` corruptions (`DT_TEXTREL`, `DF_TEXTREL`, `DT_REL`, `DT_RELR`,
        `DT_PLTREL=DT_REL`, `DT_JMPREL` without `DT_PLTREL`, bad `DT_RELAENT`/`DT_SYMENT`,
        out-of-bounds `DT_SYMTAB`/`DT_STRTAB`/`DT_RELA`/`DT_STRSZ`/`DT_HASH`/`DT_GNU_HASH`,
        `PT_DYNAMIC` past EOF / misaligned / ending before its `DT_NULL`, missing `PT_DYNAMIC` on
        `ET_DYN`, duplicate `PT_DYNAMIC`).
  39.   100 deterministic randomized `PT_DYNAMIC` fuzz mutations asserting zero panics/crashes.
- Caller check and copies: every synthetic binary links an exported entry that calls both wrappers
  (`run/linked-elf-caller.c`); `run/linked-elf-evil.c`, an entry that never calls them, MUST fail
  (and pass with `--no-require-caller`); a second, renamed copy of the proved objects (renamed with
  `llvm-objcopy`, which the test requires) MUST fail; a caller that calls through the GOT MUST
  pass: on x86-64 `linked-elf-caller.c` compiled with `-fno-plt`, on AArch64 an assembly caller
  (`adrp`, `ldr`, `blr`), as a compiler can emit direct calls despite `-fno-plt`.
- Copies across the two schemes, for the four checkers (`check-linked-elf-{x64,arm}` and
  `check-linked-elf-xmss-{x64,arm}`): the `bool` wrappers of the two schemes have the same
  instructions apart from their callee, so a library that holds both schemes' wrappers MUST pass all
  four, with its `.symtab` and section headers and without them. A second copy of one scheme's
  wrappers that calls the proved verifier MUST fail that scheme's checker and pass the other's; a
  copy of one scheme's wrappers that calls an unproved function (a stub in place of the verifier), a
  second copy of the verifiers, and one of the verifiers and the wrappers that call them, MUST fail
  all four. Only a wrapper of the other scheme that calls the other scheme's checked verifier is no
  copy, so each of these MUST fail the scheme's own checker: a second copy of its verifier with one
  call patched to reach the other scheme's proved verifier; a copy of its wrappers that calls the
  other scheme's proved verifier (its `checked` wrapper compares the signature's length with its own
  scheme's, so it is not the other scheme's wrapper); a copy of its wrappers that calls a second
  copy of the other scheme's verifier. On AArch64, a second copy of the verifiers in an executable
  segment whose address is not a multiple of four MUST fail both checkers.
"""

import glob
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[2]
BIN_X64 = ROOT / ".lake/build/bin/check-linked-elf-x64"
BIN_ARM = ROOT / ".lake/build/bin/check-linked-elf-arm"
BIN_XMSS_X64 = ROOT / ".lake/build/bin/check-linked-elf-xmss-x64"
BIN_XMSS_ARM = ROOT / ".lake/build/bin/check-linked-elf-xmss-arm"
ASM_DIR = ROOT.parents[1] / "Bridge/rustc/asm"
NATIVE_SO = REPO / "bindings/target/release/liblean_pq_native.so"


def find_lld() -> str:
    for cand in [shutil.which("ld.lld")]:
        if cand:
            return cand
    # Lean's elan toolchain ships `ld.lld` right beside `lean` / `clang`.
    lean_bin = shutil.which("lean")
    if lean_bin:
        cand = Path(lean_bin).resolve().parent / "ld.lld"
        if cand.is_file():
            return str(cand)
    for p in sorted(glob.glob(os.path.expanduser("~/.elan/toolchains/*/bin/ld.lld"))):
        if os.path.isfile(p):
            return p
    for p in sorted(glob.glob(os.path.expanduser("~/.rustup/toolchains/*/lib/rustlib/*/bin/rust-lld"))):
        if os.path.isfile(p):
            return p
    raise SystemExit("error: could not locate ld.lld / rust-lld")


def find_clang() -> str:
    for cand in [shutil.which("clang")]:
        if cand:
            return cand
    lean_bin = shutil.which("lean")
    if lean_bin:
        cand = Path(lean_bin).resolve().parent / "clang"
        if cand.is_file():
            return str(cand)
    raise SystemExit("error: could not locate clang")


def find_llvm_objcopy() -> str:
    """`llvm-objcopy` from `PATH` or rustup's `llvm-tools`. GNU `objcopy` rewrites only the objects
    of the architectures it was built for, so it cannot stand in for the AArch64 ones."""
    cand = shutil.which("llvm-objcopy")
    if cand:
        return cand
    for p in sorted(glob.glob(os.path.expanduser("~/.rustup/toolchains/*/lib/rustlib/*/bin/llvm-objcopy"))):
        if os.path.isfile(p):
            return p
    raise SystemExit(
        "error: could not locate llvm-objcopy (any LLVM version): put it on PATH or run "
        "`rustup component add llvm-tools`; GNU objcopy cannot rewrite the AArch64 objects"
    )


def parse_elf_phdrs(buf: bytes):
    e_phoff, e_shoff = struct.unpack_from("<QQ", buf, 32)
    e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHHHH", buf, 54)
    phdrs = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from(
            "<IIQQQQQQ", buf, off
        )
        phdrs.append((off, p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz))
    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size = struct.unpack_from("<IIQQQQ", buf, off)
        shdrs.append((off, sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size))
    shstr_off = shdrs[e_shstrndx][5] if e_shnum > e_shstrndx else 0
    shstr_sz = shdrs[e_shstrndx][6] if e_shnum > e_shstrndx else 0
    shstr = buf[shstr_off : shstr_off + shstr_sz]
    named_shdrs = []
    for row in shdrs:
        end = shstr.find(b"\x00", row[1])
        name = shstr[row[1] : end].decode("ascii", "replace") if end >= 0 else ""
        named_shdrs.append((name,) + row)
    return phdrs, named_shdrs


def vaddr_to_file_off(phdrs, va: int) -> int:
    for _, p_type, _, p_offset, p_vaddr, p_filesz, _ in phdrs:
        if p_type == 1 and p_vaddr <= va < p_vaddr + p_filesz:
            return p_offset + (va - p_vaddr)
    raise AssertionError(f"vaddr {va:#x} not in any PT_LOAD")


def parse_summary_addrs(out: str) -> tuple[dict[str, int], dict[str, int], dict[str, int]]:
    code, rodata, got = {}, {}, {}
    for line in out.splitlines():
        m = re.match(r"^\s*(code|rodata|got)\s+(\S+):\s+(0x[0-9a-fA-F]+)", line)
        if m:
            kind, name, va = m.group(1), m.group(2), int(m.group(3), 16)
            if kind == "code":
                code[name] = va
            elif kind == "rodata":
                rodata[name] = va
            else:
                got[name] = va
    return code, rodata, got


def run_cli(bin_path: Path, args: list[str]) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["LEAN_ABORT_ON_PANIC"] = "1"
    return subprocess.run([str(bin_path)] + args, capture_output=True, text=True, env=env)


def expect_ok(label: str, bin_path: Path, args: list[str]) -> str:
    r = run_cli(bin_path, args)
    if r.returncode != 0:
        raise AssertionError(f"[FAIL] expected OK for {label}, got exit {r.returncode}:\n{r.stdout}\n{r.stderr}")
    print(f"  PASS [pos] {label}")
    return r.stdout


def expect_fail(label: str, bin_path: Path, args: list[str], substr: str = "") -> None:
    r = run_cli(bin_path, args)
    if r.returncode == 0:
        raise AssertionError(f"[FAIL] expected rejection for {label}, but verifier accepted!\n{r.stdout}")
    if r.returncode < 0 or r.returncode >= 128:
        raise AssertionError(f"[FAIL] {label} crashed/panicked with exit {r.returncode}:\n{r.stderr}")
    combined = r.stdout + r.stderr
    if substr and substr not in combined:
        raise AssertionError(f"[FAIL] {label} failed as expected, but missing `{substr}` in:\n{combined}")
    print(f"  PASS [neg] {label} -> {combined.strip().splitlines()[-1]}")


def compile_c(clang: str, arch: str, d: Path, name: str, no_plt: bool = False) -> Path:
    """Compile `run/linked-elf-<name>.c` (an exported binding entry) for `arch`."""
    src = ROOT / "run" / f"linked-elf-{name}.c"
    obj = d / f"{name}-{arch}{'-noplt' if no_plt else ''}.o"
    extra = ["-fno-plt"] if no_plt else []
    if arch == "x86_64":
        extra.append("-Wa,-mrelax-relocations=no")
    subprocess.run(
        [clang, f"--target={arch}-unknown-linux-musl", "-O2", "-fPIC", "-ffreestanding"] + extra
        + ["-c", str(src), "-o", str(obj)],
        check=True,
    )
    return obj


def build_shared(
    clang: str,
    linker: str,
    arch: str,
    d: Path,
    hide_all: bool = True,
    no_relax: bool = True,
    tag: str = "lld",
    caller: str = "caller",
    no_plt: bool = False,
    extra_objs: tuple[Path, ...] = (),
    now: bool = True,
) -> Path:
    """A shared library of the proved objects and a caller, linked with `-z now` unless `now` is off,
    in which case `-z lazy` leaves it lazily bound."""
    target = f"{arch}-unknown-linux-musl"
    s1 = ASM_DIR / f"signatures-{arch}.s"
    s2 = ASM_DIR / f"wrapper-{arch}.s"
    o1 = d / f"sig-{arch}-{tag}-{'nr' if no_relax else 'rel'}.o"
    o2 = d / f"wrap-{arch}-{tag}-{'nr' if no_relax else 'rel'}.o"
    kind = f"{caller}{'-noplt' if no_plt else ''}{'-extra' if extra_objs else ''}{'' if now else '-lazy'}"
    out = d / f"sphincs-{arch}-{tag}-{kind}-{'hidden' if hide_all else 'exported'}-{'nr' if no_relax else 'rel'}.so"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if (arch == "x86_64" and no_relax) else []
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s1), "-o", str(o1)], check=True)
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s2), "-o", str(o2)], check=True)
    o3 = compile_c(clang, arch, d, caller, no_plt)
    cmd = [linker, "-shared", "-z", "noexecstack", "-z", "relro", "-z", "now" if now else "lazy"]
    if no_relax:
        cmd.append("--no-relax")
    if hide_all:
        vs = d / f"hide-{arch}-{tag}.ver"
        vs.write_text("{ global: lpq_sphincs_verify; local: *; };\n")
        cmd.append(f"--version-script={vs}")
    cmd += [str(o1), str(o2), str(o3)] + [str(o) for o in extra_objs] + ["-o", str(out)]
    subprocess.run(cmd, check=True)
    return out


# The linkers leave the GOT of a static `ET_EXEC` in a writable segment, under `-z relro` too, and no
# flag moves it. This script puts it, with the `.data.rel.ro` that a static link never relocates, in
# the read-only segment of `.rodata`.
RO_GOT_SCRIPT = """PHDRS {
  text PT_LOAD FILEHDR PHDRS FLAGS(5);
  rodata PT_LOAD FLAGS(4);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  . = 0x400000 + SIZEOF_HEADERS;
  .text : { *(.text .text.*) } :text
  . = ALIGN(CONSTANT(MAXPAGESIZE));
  .rodata : { *(.rodata .rodata.*) } :rodata
  .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) } :rodata
  .got : { *(.got) } :rodata
}
"""

# An AArch64 entry that calls both wrappers through their GOT slots (`adrp`, `ldr`, `blr`), and only
# so: compiled C can call them directly despite `-fno-plt`. It holds the call edges only, as the
# checkers do not run it.
ARM_GOT_CALLER = """.text
.globl lpq_sphincs_verify
.type lpq_sphincs_verify, %function
lpq_sphincs_verify:
\tstp x29, x30, [sp, #-16]!
\tadrp x16, :got:sphincs_verify_checked
\tldr x16, [x16, :got_lo12:sphincs_verify_checked]
\tblr x16
\tadrp x16, :got:sphincs_verify_bool
\tldr x16, [x16, :got_lo12:sphincs_verify_bool]
\tblr x16
\tldp x29, x30, [sp], #16
\tret
.size lpq_sphincs_verify, .-lpq_sphincs_verify
"""

R_AARCH64_ADR_GOT_PAGE = 311
R_AARCH64_LD64_GOT_LO12_NC = 312


def arm_got_caller(clang: str, d: Path) -> Path:
    """`ARM_GOT_CALLER` assembled, after a check that each of its two calls loads its target through
    a GOT relocation pair (`R_AARCH64_ADR_GOT_PAGE`, `R_AARCH64_LD64_GOT_LO12_NC`)."""
    o = assemble(clang, "aarch64", d, "got-caller-aarch64", ARM_GOT_CALLER)
    types = [info & 0xFFFFFFFF for _, _, info in rela_entries(o.read_bytes(), ".rela.text")]
    assert types.count(R_AARCH64_ADR_GOT_PAGE) == 2 and types.count(R_AARCH64_LD64_GOT_LO12_NC) == 2, (
        f"expected two GOT relocation pairs in {o}, got types {types}"
    )
    return o


def exec_objects(clang: str, arch: str, d: Path, tag: str, no_plt: bool) -> list[Path]:
    """The objects of an executable: a `_start` stub, the proved objects, and a caller (with
    `no_plt`, one that calls through the GOT)."""
    target = f"{arch}-unknown-linux-musl"
    s1 = ASM_DIR / f"signatures-{arch}.s"
    s2 = ASM_DIR / f"wrapper-{arch}.s"
    stub = d / f"stub-{arch}.s"
    stub.write_text('.text\n.globl _start\n_start:\n\tret\n.section .note.GNU-stack,"",@progbits\n')
    o1 = d / f"sig-static-{arch}-{tag}.o"
    o2 = d / f"wrap-static-{arch}-{tag}.o"
    o3 = d / f"stub-static-{arch}-{tag}.o"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s1), "-o", str(o1)], check=True)
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s2), "-o", str(o2)], check=True)
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(stub), "-o", str(o3)], check=True)
    o4 = arm_got_caller(clang, d) if no_plt and arch == "aarch64" else compile_c(clang, arch, d, "caller", no_plt)
    return [o3, o1, o2, o4]


def page_flags(arch: str) -> list[str]:
    """AArch64 kernels can run with 64 KiB pages, so RELRO must end on a 64 KiB boundary to cover
    the GOT."""
    return ["-z", "common-page-size=65536"] if arch == "aarch64" else []


def build_static_exec(
    clang: str,
    linker: str,
    arch: str,
    d: Path,
    tag: str,
    no_plt: bool = False,
    ro_got: bool = True,
    relro: bool = True,
    extra_objs: tuple[Path, ...] = (),
) -> Path:
    """A static `ET_EXEC` of `exec_objects`, its GOT in a read-only segment (`RO_GOT_SCRIPT`) unless
    `ro_got` is off, in which case the linker's own layout leaves it writable, covered by
    `PT_GNU_RELRO` if `relro`."""
    layout = "-rogot" if ro_got else "" if relro else "-norelro"
    kind = f"{'-noplt' if no_plt else ''}{layout}{'-extra' if extra_objs else ''}"
    out = d / f"sphincs-static-{arch}-{tag}{kind}.elf"
    objs = exec_objects(clang, arch, d, tag, no_plt) + list(extra_objs)
    script = d / "ro-got.ld"
    script.write_text(RO_GOT_SCRIPT)
    subprocess.run(
        [linker, "-static", "-z", "noexecstack", "-z", "relro" if relro else "norelro", "-z", "now", "--no-relax"]
        + page_flags(arch)
        + (["-T", str(script)] if ro_got else [])
        + [str(o) for o in objs] + ["-o", str(out)],
        check=True,
    )
    return out


def build_pie(clang: str, linker: str, arch: str, d: Path, static: bool) -> Path:
    """A position-independent executable (`-pie`, which sets `DF_1_PIE`) of `exec_objects` with a
    caller that calls through the GOT, its GOT writable and covered by `PT_GNU_RELRO`: with
    `static`, a static PIE without `PT_INTERP` (`--no-dynamic-linker`, as `-static-pie` links),
    else one whose `PT_INTERP` names musl's dynamic loader."""
    out = d / f"sphincs-{'static-' if static else ''}pie-{arch}.elf"
    interp = ["--no-dynamic-linker"] if static else [f"--dynamic-linker=/lib/ld-musl-{arch}.so.1"]
    subprocess.run(
        [linker, "-pie", "-z", "noexecstack", "-z", "relro", "-z", "now", "--no-relax"] + interp + page_flags(arch)
        + [str(o) for o in exec_objects(clang, arch, d, "pie", no_plt=True)] + ["-o", str(out)],
        check=True,
    )
    return out


def build_entry_shared(clang: str, linker: str, arch: str, d: Path) -> Path:
    """A shared library with an entry point (`-e _start`, `-Bsymbolic`) of `exec_objects` with a
    caller that calls through the GOT: no `PT_INTERP` and no `DF_1_PIE`, yet the kernel starts it as
    a static PIE. Its GOT is writable and covered by `PT_GNU_RELRO`."""
    out = d / f"sphincs-entry-{arch}.so"
    vs = d / f"hide-entry-{arch}.ver"
    vs.write_text("{ global: lpq_sphincs_verify; local: *; };\n")
    subprocess.run(
        [linker, "-shared", "-Bsymbolic", "-e", "_start", "-z", "noexecstack", "-z", "relro", "-z", "now",
         "--no-relax", f"--version-script={vs}"] + page_flags(arch)
        + [str(o) for o in exec_objects(clang, arch, d, "entry", no_plt=True)] + ["-o", str(out)],
        check=True,
    )
    return out


def dup_objects(clang: str, objcopy: str, arch: str, d: Path) -> tuple[Path, Path]:
    """A second copy of the proved objects, every symbol renamed `dup_<name>` so that it links."""
    target = f"{arch}-unknown-linux-musl"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    outs = []
    for src in (ASM_DIR / f"signatures-{arch}.s", ASM_DIR / f"wrapper-{arch}.s"):
        o = d / f"dup-{src.stem}.o"
        subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(src), "-o", str(o)], check=True)
        subprocess.run([objcopy, "--prefix-symbols=dup_", str(o)], check=True)
        outs.append(o)
    return outs[0], outs[1]


# An unproved function in place of a verifier: it accepts every signature.
STUB_VERIFY = {
    "x86_64": ".text\n.globl stub_verify\n.type stub_verify,@function\nstub_verify:\n  movl $1, %eax\n  ret\n",
    "aarch64": ".text\n.globl stub_verify\n.type stub_verify,%function\nstub_verify:\n  mov x0, #1\n  ret\n",
}


# An exported entry that calls the four wrappers of the two schemes.
BOTH_CALLER = """
#define ARGS const unsigned char *pk, unsigned long pkl, const unsigned char *m, unsigned long ml, \\
             const unsigned char *s, unsigned long sl
unsigned long sphincs_verify_bool(const unsigned char *, const unsigned char *, const unsigned char *);
unsigned long sphincs_verify_checked(ARGS);
unsigned long xmss_verify_bool(const unsigned char *, const unsigned char *, const unsigned char *);
unsigned long xmss_verify_checked(ARGS);
int entry(int xmss, ARGS) {
  if (xmss) return xmss_verify_checked(pk, pkl, m, ml, s, sl) != 0 || xmss_verify_bool(pk, m, s) != 1;
  return sphincs_verify_checked(pk, pkl, m, ml, s, sl) != 0 || sphincs_verify_bool(pk, m, s) != 1;
}
"""


def proved_object(clang: str, objcopy: str, arch: str, d: Path, stem: str, tag: str = "",
                  objcopy_args: tuple[str, ...] = ()) -> Path:
    """`rustc/asm/<stem>-<arch>.s` assembled, then rewritten by `llvm-objcopy` with `objcopy_args`."""
    o = d / f"{stem}-{arch}{tag}.o"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    subprocess.run([clang, f"--target={arch}-unknown-linux-musl"] + asm_extra
                   + ["-c", str(ASM_DIR / f"{stem}-{arch}.s"), "-o", str(o)], check=True)
    if objcopy_args:
        subprocess.run([objcopy, *objcopy_args, str(o)], check=True)
    return o


def build_both(clang: str, objcopy: str, linker: str, arch: str, d: Path, name: str,
               extra_objs: tuple[Path, ...] = ()) -> Path:
    """A shared library of both schemes' proved code, the four wrappers, `BOTH_CALLER` (the only
    exported symbol) and `extra_objs`, linked with `--no-relax`, `-z relro` and `-z now`."""
    objs = [proved_object(clang, objcopy, arch, d, s) for s in ("signatures", "wrapper", "xmss-wrapper")]
    src = d / "both-caller.c"
    src.write_text(BOTH_CALLER)
    caller = d / f"both-caller-{arch}.o"
    c_extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    subprocess.run([clang, f"--target={arch}-unknown-linux-musl", "-O2", "-fPIC", "-ffreestanding"] + c_extra
                   + ["-c", str(src), "-o", str(caller)], check=True)
    vs = d / "entry.ver"
    vs.write_text("{ global: entry; local: *; };\n")
    out = d / f"{name}-{arch}.so"
    subprocess.run([linker, "-shared", "-z", "noexecstack", "-z", "relro", "-z", "now", "--no-relax",
                    f"--version-script={vs}"] + [str(o) for o in objs + [caller, *extra_objs]] + ["-o", str(out)],
                   check=True)
    return out


def symbol_spans(buf: bytes) -> dict[str, tuple[int, int]]:
    """The `.symtab` value and size of each named symbol."""
    _, shdrs = parse_elf_phdrs(buf)
    symtab = [s for s in shdrs if s[3] == 2][0]
    strtab = shdrs[struct.unpack_from("<I", buf, symtab[1] + 40)[0]]  # sh_link
    out = {}
    for j in range(symtab[7] // 24):
        st_name, _, _, _, st_value, st_size = struct.unpack_from("<IBBHQQ", buf, symtab[6] + j * 24)
        nm = buf[strtab[6] + st_name : buf.index(b"\x00", strtab[6] + st_name)].decode("ascii", "replace")
        if nm:
            out[nm] = (st_value, st_size)
    return out


def retarget_call(raw: bytearray, arch: str, fn: str, target: str) -> None:
    """Patch the first direct call (`call rel32`, `bl`) that the function `fn` of the linked file
    `raw` makes to a function of its own object (a `dup_` symbol) so that it calls `target`."""
    spans = symbol_spans(bytes(raw))
    phdrs, _ = parse_elf_phdrs(bytes(raw))
    start, size = spans[fn]
    callees = {va for nm, (va, _) in spans.items() if nm.startswith("dup_")}
    dest = spans[target][0]
    off = vaddr_to_file_off(phdrs, start)
    if arch == "x86_64":
        for i in range(size - 4):
            if raw[off + i] == 0xE8:
                (rel,) = struct.unpack_from("<i", raw, off + i + 1)
                if start + i + 5 + rel in callees:
                    struct.pack_into("<i", raw, off + i + 1, dest - (start + i + 5))
                    return
    else:
        for i in range(0, size, 4):
            (w,) = struct.unpack_from("<I", raw, off + i)
            if w & 0xFC000000 == 0x94000000:
                imm = w & 0x3FFFFFF
                rel = imm - (1 << 26) if imm >> 25 else imm
                if start + i + 4 * rel in callees:
                    struct.pack_into("<I", raw, off + i, 0x94000000 | (((dest - (start + i)) // 4) & 0x3FFFFFF))
                    return
    raise AssertionError(f"no direct call to patch in `{fn}` ({arch})")


def test_copies_across_schemes(clang: str, objcopy: str, linker: str, d: Path) -> tuple[int, int]:
    """The copy checks of the four checkers on libraries that hold both schemes (module docstring).
    Returns the counts of positive and negative cases."""
    pos = neg = 0
    for arch, checkers in (("x86_64", (BIN_X64, BIN_XMSS_X64)), ("aarch64", (BIN_ARM, BIN_XMSS_ARM))):
        both = build_both(clang, objcopy, linker, arch, d, "both")
        for b in checkers:
            expect_ok(f"{arch} {b.name}: both schemes' wrappers", b, ["--wrappers", "all", str(both)])
            pos += 1
        # Without `.symtab` and section headers, each checker finds the other scheme's verifier by decoding.
        spans = symbol_spans(both.read_bytes())
        bare = d / f"both-bare-{arch}.so"
        strip_symtab(both, bare)
        strip_shdrs(bare, bare)
        for b, verify in zip(checkers, ("sphincs_verify", "xmss_verify")):
            hints = [arg for w in (f"{verify}_bool", f"{verify}_checked")
                     for arg in ("--entry-hint", f"{w}={spans[w][0]:#x}")]
            expect_ok(f"{arch} {b.name}: both schemes' wrappers, no `.symtab`, no section headers", b,
                      ["--wrappers", "all"] + hints + [str(bare)])
            pos += 1
        schemes = (("wrapper", "sphincs_verify", checkers[0], checkers[1]),
                   ("xmss-wrapper", "xmss_verify", checkers[1], checkers[0]))
        for stem, verify, own, other in schemes:
            renames: list[str] = []
            for w in (f"{verify}_bool", f"{verify}_checked"):
                renames += ["--redefine-sym", f"{w}=dup_{w}"]
            dup = proved_object(clang, objcopy, arch, d, stem, "-dupw", tuple(renames))
            lib = build_both(clang, objcopy, linker, arch, d, f"both-dup-{stem}", (dup,))
            expect_fail(f"{arch} {own.name}: a second copy of its wrappers that calls the proved `{verify}`", own,
                        ["--wrappers", "all", str(lib)], f"copies of proved function `{verify}_bool`")
            expect_ok(f"{arch} {other.name}: a second copy of the other scheme's wrappers", other,
                      ["--wrappers", "all", str(lib)])
            neg += 1
            pos += 1
        stub = assemble(clang, arch, d, f"stub-verify-{arch}", STUB_VERIFY[arch])
        for stem, verify in (("wrapper", "sphincs_verify"), ("xmss-wrapper", "xmss_verify")):
            renames = ["--redefine-sym", f"{verify}=stub_verify"]
            for w in (f"{verify}_bool", f"{verify}_checked"):
                renames += ["--redefine-sym", f"{w}=stub_{w}"]
            dup = proved_object(clang, objcopy, arch, d, stem, "-stub", tuple(renames))
            lib = build_both(clang, objcopy, linker, arch, d, f"both-stub-{stem}", (dup, stub))
            for b, own in zip(checkers, ("sphincs_verify", "xmss_verify")):
                expect_fail(f"{arch} {b.name}: a copy of the `{verify}` wrappers that calls a stub", b,
                            ["--wrappers", "all", str(lib)], f"copies of proved function `{own}_bool`")
                neg += 1
        dup_sig = proved_object(clang, objcopy, arch, d, "signatures", "-dup", ("--prefix-symbols=dup_",))
        dup_wrappers = tuple(proved_object(clang, objcopy, arch, d, s, "-dup", ("--prefix-symbols=dup_",))
                             for s in ("wrapper", "xmss-wrapper"))
        for name, extra, what in (("both-dup-signatures", (dup_sig,), "the verifiers"),
                                  ("both-dup-all", (dup_sig, *dup_wrappers), "the verifiers and the wrappers that call them")):
            lib = build_both(clang, objcopy, linker, arch, d, name, extra)
            for b, verify in zip(checkers, ("sphincs_verify", "xmss_verify")):
                expect_fail(f"{arch} {b.name}: a second copy of {what}", b, ["--wrappers", "all", str(lib)],
                            f"copies of proved function `{verify}`")
                neg += 1
        # A second copy of each verifier, one of whose calls reaches the other scheme's proved verifier.
        raw = bytearray(build_both(clang, objcopy, linker, arch, d, "both-dup-signatures", (dup_sig,)).read_bytes())
        retarget_call(raw, arch, "dup_sphincs_verify", "xmss_verify")
        retarget_call(raw, arch, "dup_xmss_verify", "sphincs_verify")
        lib = d / f"both-dup-cross-call-{arch}.so"
        lib.write_bytes(raw)
        for b, verify in zip(checkers, ("sphincs_verify", "xmss_verify")):
            expect_fail(f"{arch} {b.name}: a second copy of `{verify}` with a call to the other scheme's verifier", b,
                        ["--wrappers", "all", str(lib)], f"copies of proved function `{verify}`")
            neg += 1
        if arch == "aarch64":
            # The same second copy of the verifiers, in an executable segment that starts two bytes later, so
            # that its instructions are not at multiples of four bytes from its start. The caller check reads
            # no such segment, so it is off.
            raw = bytearray(build_both(clang, objcopy, linker, arch, d, "both-dup-signatures", (dup_sig,)).read_bytes())
            for off, p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz in parse_elf_phdrs(bytes(raw))[0]:
                if p_type == 1 and p_flags & 1:
                    struct.pack_into("<QQQQQ", raw, off + 8, p_offset + 2, p_vaddr + 2, p_vaddr + 2,
                                     p_filesz - 2, p_memsz - 2)
            lib = d / "both-dup-unaligned-segment-aarch64.so"
            lib.write_bytes(raw)
            for b, verify in zip(checkers, ("sphincs_verify", "xmss_verify")):
                expect_fail(f"{arch} {b.name}: a second copy of `{verify}` in a segment at an unaligned address", b,
                            ["--wrappers", "all", "--no-require-caller", str(lib)],
                            f"copies of proved function `{verify}`")
                neg += 1
        for (stem, verify, own, _), other_verify in zip(schemes, ("xmss_verify", "sphincs_verify")):
            # A copy of the wrappers that calls the other scheme's proved verifier: its `bool` wrapper is the
            # other scheme's, its `checked` wrapper is not.
            renames = ["--redefine-sym", f"{verify}={other_verify}"]
            for w in (f"{verify}_bool", f"{verify}_checked"):
                renames += ["--redefine-sym", f"{w}=cross_{w}"]
            cross = proved_object(clang, objcopy, arch, d, stem, "-cross", tuple(renames))
            lib = build_both(clang, objcopy, linker, arch, d, f"both-cross-{stem}", (cross,))
            expect_fail(f"{arch} {own.name}: a copy of its wrappers that calls the proved `{other_verify}`", own,
                        ["--wrappers", "all", str(lib)], f"copies of proved function `{verify}_checked`")
            neg += 1
            # A copy of the wrappers that calls a second copy of the other scheme's verifier, in a library
            # without a second copy of this scheme's verifier (its section goes, and the unwind table that
            # refers to it).
            alt_sig = proved_object(clang, objcopy, arch, d, "signatures", f"-alt-{verify}",
                                    ("--prefix-symbols=alt_", "--remove-section", ".rela.eh_frame",
                                     "--remove-section", ".eh_frame", "--remove-section", f".rela.text.{verify}",
                                     "--remove-section", f".text.{verify}"))
            renames = ["--redefine-sym", f"{verify}=alt_{other_verify}"]
            for w in (f"{verify}_bool", f"{verify}_checked"):
                renames += ["--redefine-sym", f"{w}=alt_{w}"]
            alt = proved_object(clang, objcopy, arch, d, stem, "-alt", tuple(renames))
            lib = build_both(clang, objcopy, linker, arch, d, f"both-alt-{stem}", (alt_sig, alt))
            expect_fail(f"{arch} {own.name}: a copy of its wrappers that calls a second copy of `{other_verify}`", own,
                        ["--wrappers", "all", str(lib)], f"copies of proved function `{verify}_bool`")
            neg += 1
    return pos, neg


def assemble(clang: str, arch: str, d: Path, name: str, src: str) -> Path:
    """Assemble `src` for `arch` into `d/<name>.o`."""
    s = d / f"{name}.s"
    s.write_text(src + '.section .note.GNU-stack,"",@progbits\n')
    o = d / f"{name}.o"
    subprocess.run([clang, f"--target={arch}-unknown-linux-musl", "-c", str(s), "-o", str(o)], check=True)
    return o


def rela_entries(buf: bytes, section: str = ".rela.dyn") -> list[tuple[int, int, int]]:
    """`(file offset, r_offset, r_info)` of each record of the `SHT_RELA` section `section`."""
    _, shdrs = parse_elf_phdrs(buf)
    sec = [s for s in shdrs if s[0] == section][0]
    return [(r, *struct.unpack_from("<QQ", buf, r)) for r in range(sec[6], sec[6] + sec[7], 24)]


# Keccak's first two round constants, with which the round constant table starts.
KECCAK_RC_HEAD = struct.pack("<QQ", 0x1, 0x8082)


def rodata_tables(buf: bytes, rodata: dict[str, int]) -> tuple[int, int | None]:
    """The addresses of the round constants and of another `.rodata` table (the lowest; none on
    x86-64) of a checker summary (`parse_summary_addrs`: on AArch64 the framed context), told apart
    by their bytes in the linked file `buf`."""
    phdrs, _ = parse_elf_phdrs(buf)
    (rc,) = [va for va in rodata.values() if buf.startswith(KECCAK_RC_HEAD, vaddr_to_file_off(phdrs, va))]
    other = min((va for va in rodata.values() if va != rc), default=None)
    return rc, other


def symbol_values(buf: bytes, names: tuple[str, ...]) -> dict[str, int]:
    """The `.symtab` value of each of `names`."""
    _, shdrs = parse_elf_phdrs(buf)
    symtab = [s for s in shdrs if s[3] == 2][0]
    strtab = shdrs[struct.unpack_from("<I", buf, symtab[1] + 40)[0]]  # sh_link
    out = {}
    for j in range(symtab[7] // 24):
        st_name, _, _, _, st_value, _ = struct.unpack_from("<IBBHQQ", buf, symtab[6] + j * 24)
        nm = buf[strtab[6] + st_name : buf.index(b"\x00", strtab[6] + st_name)].decode("ascii", "replace")
        if nm in names:
            out[nm] = st_value
    return out


def wrapper_hints(exe: Path) -> list[str]:
    """`--entry-hint` arguments that place the two wrappers at their `.symtab` addresses in `exe`."""
    names = ("sphincs_verify_bool", "sphincs_verify_checked")
    code = symbol_values(exe.read_bytes(), names)
    return [arg for name in names for arg in ("--entry-hint", f"{name}={code[name]:#x}")]


DT_FLAGS_1 = 0x6FFFFFFB
DF_1_PIE = 0x08000000
PT_INTERP = 3


def pie_shape(exe: Path) -> tuple[bool, bool]:
    """Whether `exe` sets `DF_1_PIE` in its `DT_FLAGS_1`, and whether it has a `PT_INTERP`."""
    buf = exe.read_bytes()
    phdrs, _ = parse_elf_phdrs(buf)
    (dyn,) = [p for p in phdrs if p[1] == 2]  # PT_DYNAMIC
    entries = [struct.unpack_from("<QQ", buf, dyn[3] + i * 16) for i in range(dyn[5] // 16)]
    pie = any(tag == DT_FLAGS_1 and val & DF_1_PIE for tag, val in entries)
    return pie, any(p[1] == PT_INTERP for p in phdrs)


def strip_shdrs(src: Path, dst: Path) -> None:
    raw = bytearray(src.read_bytes())
    struct.pack_into("<Q", raw, 40, 0)  # e_shoff = 0
    struct.pack_into("<H", raw, 60, 0)  # e_shnum = 0
    struct.pack_into("<H", raw, 62, 0)  # e_shstrndx = 0
    dst.write_bytes(raw)


def strip_symtab(src: Path, dst: Path) -> None:
    strip_bin = shutil.which("llvm-strip") or shutil.which("strip")
    if strip_bin:
        shutil.copy2(src, dst)
        subprocess.run([strip_bin, "--strip-all", str(dst)], check=True)
    else:
        # Zero out e_shnum / e_shoff directly so `.symtab` is absent while `PT_LOAD` and `.rela.dyn` stay intact.
        raw = bytearray(src.read_bytes())
        # Keep `.rela.dyn` / `.dynsym` but zero SHT_SYMTAB type (2 -> 0 SHT_NULL) so `collectSyms` sees no `.symtab`.
        _, shdrs = parse_elf_phdrs(bytes(raw))
        for _, off, _, sh_type, _, _, _, _ in shdrs:
            if sh_type == 2:
                struct.pack_into("<I", raw, off + 4, 0)
        dst.write_bytes(raw)


def main() -> int:
    if not all(b.is_file() for b in (BIN_X64, BIN_ARM, BIN_XMSS_X64, BIN_XMSS_ARM)):
        raise SystemExit(
            f"error: build `check-linked-elf-{{x64,arm}}` and `check-linked-elf-xmss-{{x64,arm}}` first in {ROOT}"
        )
    clang = find_clang()
    lld = find_lld()
    objcopy = find_llvm_objcopy()
    print(f"Testing pure Lean linked-ELF verifiers (clang={clang}, lld={lld}, objcopy={objcopy})")

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)

        # 1. Positive tests
        if NATIVE_SO.is_file():
            expect_ok("x86-64 real bindings/target/release/liblean_pq_native.so", BIN_X64, [str(NATIVE_SO)])

        x64_so = build_shared(clang, lld, "x86_64", d, hide_all=True)
        arm_so = build_shared(clang, lld, "aarch64", d, hide_all=True)

        x64_out = expect_ok("x86-64 cross-linked .so (all 11 fns + 1 rodata + 3 GOT)", BIN_X64, [str(x64_so)])
        arm_out = expect_ok("AArch64 cross-linked .so (all 11 fns + 2 rodata)", BIN_ARM, [str(arm_so)])

        x64_code, x64_ro, x64_got = parse_summary_addrs(x64_out)
        arm_code, arm_ro, _ = parse_summary_addrs(arm_out)

        # Stripped binaries: completely zero out ALL section headers (e_shoff = 0, e_shnum = 0,
        # e_shstrndx = 0) so `.dynsym` and `.rela.dyn` MUST be parsed purely from `PT_DYNAMIC`,
        # AND test BOTH zero-hint auto-discovery (as used on stripped release artifacts) and `--entry-hint`!
        x64_stripped = d / "x64-stripped.so"
        strip_shdrs(x64_so, x64_stripped)
        expect_ok(
            "x86-64 e_shnum=0 stripped .so (PT_DYNAMIC only, zero --entry-hint auto-discovery)",
            BIN_X64,
            [str(x64_stripped)],
        )
        expect_ok(
            "x86-64 e_shnum=0 stripped .so (--wrappers bool, zero --entry-hint auto-discovery)",
            BIN_X64,
            ["--wrappers", "bool", str(x64_stripped)],
        )

        arm_stripped = d / "arm-stripped.so"
        strip_shdrs(arm_so, arm_stripped)
        expect_ok(
            "AArch64 e_shnum=0 stripped .so (PT_DYNAMIC only, zero --entry-hint auto-discovery)",
            BIN_ARM,
            [str(arm_stripped)],
        )
        expect_ok(
            "AArch64 e_shnum=0 stripped .so (--wrappers bool, zero --entry-hint auto-discovery)",
            BIN_ARM,
            ["--wrappers", "bool", str(arm_stripped)],
        )

        # AArch64 ADRP+ADD -> NOP+ADR relaxed .so (linked without --no-relax, as under cargo-zigbuild):
        # MUST fail under strict default, MUST pass under `--allow-aarch64-adrp-relax` even when stripped!
        arm_relaxed = build_shared(clang, lld, "aarch64", d, hide_all=True, no_relax=False, tag="lld")
        arm_relaxed_s = d / "arm-relaxed-stripped.so"
        strip_shdrs(arm_relaxed, arm_relaxed_s)
        expect_fail("AArch64 relaxed ADRP+ADD -> NOP+ADR rejected under strict default", BIN_ARM, [str(arm_relaxed_s)])
        expect_ok(
            "AArch64 e_shnum=0 stripped ADRP-relaxed .so (--allow-aarch64-adrp-relax, zero hints)",
            BIN_ARM,
            ["--allow-aarch64-adrp-relax", str(arm_relaxed_s)],
        )

        # Caller check (on by default): an exported entry that never calls the proved wrappers
        # (`run/linked-elf-evil.c`) MUST fail; `--no-require-caller` turns the check off; a caller
        # that reaches the wrappers through the GOT MUST pass.
        for arch, binp, msg in (("x86_64", BIN_X64, "no call or jump"), ("aarch64", BIN_ARM, "no call outside")):
            evil = build_shared(clang, lld, arch, d, hide_all=True, caller="evil")
            expect_fail(f"{arch} evil.so: exported entry never calls the proved wrappers", binp, [str(evil)], msg)
            expect_ok(f"{arch} evil.so with --no-require-caller", binp, ["--no-require-caller", str(evil)])
            dup1, dup2 = dup_objects(clang, objcopy, arch, d)
            dup = build_shared(clang, lld, arch, d, hide_all=True, extra_objs=(dup1, dup2))
            expect_fail(f"{arch} two copies of the proved code", binp, [str(dup)], "copies of proved function")
        pos_copies, neg_copies = test_copies_across_schemes(clang, objcopy, lld, d)
        x64_noplt = build_shared(clang, lld, "x86_64", d, hide_all=True, no_plt=True)
        expect_ok("x86-64 .so whose caller reaches the wrappers through the GOT (-fno-plt)", BIN_X64, [str(x64_noplt)])
        # Executables that no dynamic loader starts (no `PT_INTERP`): the caller reaches the wrappers
        # through a GOT slot (x86-64 `-fno-plt`, AArch64 `ARM_GOT_CALLER`, which holds no direct
        # call). Their startup code alone can apply `PT_GNU_RELRO`, and musl's (`crt1.o`,
        # `rcrt1.o`) does not, so a slot in a writable segment MUST fail, covered by `PT_GNU_RELRO`
        # or not: on x86-64 the proved code's own GOT check rejects it first, on AArch64 (whose
        # proved code has no GOT slot) the caller check does. A static `ET_EXEC` holds the slot
        # values in the file; a static PIE (`DF_1_PIE`) has `R_*_RELATIVE` relocations for them. The
        # same PIE with musl's dynamic loader as `PT_INTERP` MUST pass. A shared library with an
        # entry point (`-e _start`) and neither `PT_INTERP` nor `DF_1_PIE` runs as a static PIE
        # does, so it MUST fail too.
        for arch, binp, msg in (
            ("x86_64", BIN_X64, "executable without PT_INTERP is in a writable PT_LOAD segment"),
            ("aarch64", BIN_ARM, "no call outside"),
        ):
            st = build_static_exec(clang, lld, arch, d, tag="lld", no_plt=True)
            expect_ok(f"{arch} static ET_EXEC whose caller reaches the wrappers through a read-only GOT", binp, [str(st)])
            for relro in (True, False):
                st_w = build_static_exec(clang, lld, arch, d, tag="lld", no_plt=True, ro_got=False, relro=relro)
                how = "covered by PT_GNU_RELRO" if relro else "-z norelro"
                expect_fail(f"{arch} static ET_EXEC whose GOT slots are writable ({how})", binp, [str(st_w)], msg)
            pie = build_pie(clang, lld, arch, d, static=False)
            assert pie_shape(pie) == (True, True), f"expected DF_1_PIE and PT_INTERP in {pie}"
            expect_ok(f"{arch} PIE with PT_INTERP whose GOT slots are writable (covered by PT_GNU_RELRO)", binp, [str(pie)])
            spie = build_pie(clang, lld, arch, d, static=True)
            assert pie_shape(spie) == (True, False), f"expected DF_1_PIE and no PT_INTERP in {spie}"
            expect_fail(f"{arch} static PIE whose GOT slots are writable (covered by PT_GNU_RELRO)", binp, [str(spie)], msg)
            entry_so = build_entry_shared(clang, lld, arch, d)
            assert pie_shape(entry_so) == (False, False), f"expected neither DF_1_PIE nor PT_INTERP in {entry_so}"
            expect_fail(
                f"{arch} .so with an entry point whose GOT slots are writable (covered by PT_GNU_RELRO)",
                binp,
                [str(entry_so)],
                msg,
            )
        # Under lazy binding, glibc writes `GOT[1]` and `GOT[2]` past `DT_PLTGOT` and the
        # `DT_TLSDESC_GOT` word with no relocation record. A library linked with `-z lazy` MUST pass,
        # and MUST fail once `DT_PLTGOT` or `DT_TLSDESC_GOT` (in the slot of `DT_RELACOUNT`) puts such
        # a word on the `memcpy` GOT slot; with `BIND_NOW` (`-z now`) the same entry MUST pass.
        for now in (False, True):
            so = build_shared(clang, lld, "x86_64", d, hide_all=True, now=now)
            how = "-z now" if now else "-z lazy"
            out = expect_ok(f"x86-64 .so linked with {how}", BIN_X64, [str(so)])
            slot = parse_summary_addrs(out)[2]["memcpy"]
            for name, tag, val in (("DT_PLTGOT", 3, slot - 8), ("DT_TLSDESC_GOT", 0x6FFFFEF7, slot)):
                b = bytearray(so.read_bytes())
                ph, _ = parse_elf_phdrs(bytes(b))
                (dyn,) = [p for p in ph if p[1] == 2]
                tags = [struct.unpack_from("<Q", b, dyn[3] + 16 * i)[0] for i in range(dyn[5] // 16)]
                struct.pack_into("<QQ", b, dyn[3] + 16 * tags.index(0x6FFFFFF9), tag, val)
                p = d / f"lazy-{name}-{'now' if now else 'lazy'}.so"
                p.write_bytes(b)
                label = f"x86-64 .so linked with {how} whose {name} word is the memcpy GOT slot"
                if now:
                    expect_ok(label, BIN_X64, [str(p)])
                else:
                    expect_fail(label, BIN_X64, [str(p)], "which lazy binding writes")
        # glibc's loader writes `PT_DYNAMIC` with no relocation record (`DT_DEBUG`, for one), so a
        # GOT slot inside it MUST fail: the segment, grown over the `.got` that follows it, reaches
        # the `memcpy` slot.
        so = build_shared(clang, lld, "x86_64", d, hide_all=True)
        slot = parse_summary_addrs(expect_ok("x86-64 .so", BIN_X64, [str(so)]))[2]["memcpy"]
        b = bytearray(so.read_bytes())
        ph, _ = parse_elf_phdrs(bytes(b))
        (dyn,) = [p for p in ph if p[1] == 2]
        assert dyn[4] < slot, f"expected .got after .dynamic in {so}"
        size = (slot + 8 - dyn[4] + 15) // 16 * 16
        struct.pack_into("<QQ", b, dyn[0] + 32, size, size)
        p = d / "got-in-dynamic.so"
        p.write_bytes(b)
        expect_fail(
            "x86-64 .so whose PT_DYNAMIC covers the memcpy GOT slot", BIN_X64, [str(p)], "overlaps PT_DYNAMIC"
        )
        pos_extra_caller = 12
        neg_extra_caller = 15

        # 2. Negative mutation tests (x86-64)
        x64_bytes = x64_so.read_bytes()
        x64_phdrs, x64_shdrs = parse_elf_phdrs(x64_bytes)
        x64_rc, _ = rodata_tables(x64_bytes, x64_ro)

        # Mut 1: 1-byte code flip inside `sphincs_verify`
        b = bytearray(x64_bytes)
        off = vaddr_to_file_off(x64_phdrs, x64_code["sphincs_verify"] + 16)
        b[off] ^= 0x01
        p = d / "mut1_code_verify.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 1: 1-byte code flip in sphincs_verify", BIN_X64, [str(p)])

        # Mut 2: 1-byte code flip inside `sphincs_verify_checked`
        b = bytearray(x64_bytes)
        off = vaddr_to_file_off(x64_phdrs, x64_code["sphincs_verify_checked"] + 4)
        b[off] ^= 0x01
        p = d / "mut2_code_checked.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 2: 1-byte code flip in sphincs_verify_checked", BIN_X64, [str(p)])

        # Mut 3: 1-byte `.rodata` flip inside `keccakRC`
        b = bytearray(x64_bytes)
        off = vaddr_to_file_off(x64_phdrs, x64_rc + 8)
        b[off] ^= 0x80
        p = d / "mut3_rodata_rc.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 3: 1-byte .rodata flip in keccakRC", BIN_X64, [str(p)], "rodata byte mismatch")

        # Mut 5: simulated relaxed GOTPCRELX (`ff 15` indirect GOT call -> `67 e8` addr32 direct call)
        b = bytearray(x64_bytes)
        bool_off = vaddr_to_file_off(x64_phdrs, x64_code["sphincs_verify_bool"])
        idx = b.find(b"\xff\x15", bool_off, bool_off + 32)
        assert idx >= 0, "expected ff 15 (callq *sphincs_verify@GOTPCREL) in sphincs_verify_bool"
        b[idx] = 0x67
        b[idx + 1] = 0xE8
        p = d / "mut5_relaxed_gotpcrelx.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 5: relaxed GOTPCRELX (addr32 call)", BIN_X64, [str(p)])

        # Find `.rela.dyn` entry for `memcpy` GOT slot
        memcpy_got = x64_got["memcpy"]
        rela_dyn = [s for s in x64_shdrs if s[0] == ".rela.dyn"][0]
        rela_off, rela_sz = rela_dyn[6], rela_dyn[7]
        memcpy_rela_off = None
        for r in range(rela_off, rela_off + rela_sz, 24):
            r_off, r_info, r_addend = struct.unpack_from("<QQq", x64_bytes, r)
            if r_off == memcpy_got:
                memcpy_rela_off = r
                break
        assert memcpy_rela_off is not None, f"could not locate .rela.dyn entry for memcpy GOT {memcpy_got:#x}"

        # Mut 6: tampered R_X86_64_RELATIVE GOT addend
        b = bytearray(x64_bytes)
        orig_addend = struct.unpack_from("<q", b, memcpy_rela_off + 16)[0]
        struct.pack_into("<q", b, memcpy_rela_off + 16, orig_addend + 16)
        p = d / "mut6_got_addend.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 6: tampered R_X86_64_RELATIVE GOT addend", BIN_X64, [str(p)])

        # Mut 7: tampered GOT relocation type (`R_X86_64_RELATIVE` 8 -> `R_X86_64_GLOB_DAT` 6)
        b = bytearray(x64_bytes)
        orig_info = struct.unpack_from("<Q", b, memcpy_rela_off + 8)[0]
        struct.pack_into("<Q", b, memcpy_rela_off + 8, (orig_info & ~0xFFFFFFFF) | 6)
        p = d / "mut7_got_glob_dat.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 7: R_X86_64_GLOB_DAT instead of RELATIVE", BIN_X64, [str(p)], "non-RELATIVE")

        # Mut 8: writable `.rodata` segment (`PF_W = 2` set on `.rodata` `PT_LOAD`)
        b = bytearray(x64_bytes)
        patched = False
        for ph_off, p_type, p_flags, _, p_vaddr, p_filesz, _ in x64_phdrs:
            if p_type == 1 and p_vaddr <= x64_rc < p_vaddr + p_filesz:
                struct.pack_into("<I", b, ph_off + 4, p_flags | 2)
                patched = True
                break
        assert patched
        p = d / "mut8_writable_rodata.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 8: writable .rodata PT_LOAD (PF_W)", BIN_X64, [str(p)], "not PF_R && !PF_W")

        # Mut 9: executable `PT_GNU_STACK` (`PF_X = 1` set)
        b = bytearray(x64_bytes)
        patched = False
        for ph_off, p_type, p_flags, _, _, _, _ in x64_phdrs:
            if p_type == 0x6474E551:
                struct.pack_into("<I", b, ph_off + 4, p_flags | 1)
                patched = True
                break
        assert patched
        p = d / "mut9_exec_stack.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 9: executable PT_GNU_STACK (PF_X)", BIN_X64, [str(p)], "executable stack")

        # Mut 10: exported `sphincs_verify` in `.dynsym`
        x64_exported = build_shared(clang, lld, "x86_64", d, hide_all=False)
        expect_fail("x86-64 mut 10: exported sphincs_verify in .dynsym", BIN_X64, [str(x64_exported)], "exported in .dynsym")

        # 3. Negative mutation tests (AArch64)
        arm_bytes = arm_so.read_bytes()
        arm_phdrs, _ = parse_elf_phdrs(arm_bytes)
        arm_rc, arm_frame = rodata_tables(arm_bytes, arm_ro)

        # Mut 11: 1-byte `.rodata` flip inside AArch64 `keccakRC`
        b = bytearray(arm_bytes)
        off = vaddr_to_file_off(arm_phdrs, arm_rc + 16)
        b[off] ^= 0x40
        p = d / "mut11_arm_rodata_rc.so"
        p.write_bytes(b)
        expect_fail("AArch64 mut 11: 1-byte .rodata flip in keccakRC", BIN_ARM, [str(p)], "rodata byte mismatch")

        # Mut 11b: 1-byte `.rodata` flip in the framed context
        b = bytearray(arm_bytes)
        off = vaddr_to_file_off(arm_phdrs, arm_frame + 0)
        b[off] ^= 0x01
        p = d / "mut11b_arm_rodata_frame.so"
        p.write_bytes(b)
        expect_fail("AArch64 mut 11b: 1-byte .rodata flip in the framed context", BIN_ARM, [str(p)], "rodata byte mismatch")

        # Mut 12: injected NEON/ASIMD word (`0x4E201C00`: `add v0.16b, v0.16b, v0.16b`) in `sphincs_verify`
        b = bytearray(arm_bytes)
        off = vaddr_to_file_off(arm_phdrs, arm_code["sphincs_verify"] + 16)
        struct.pack_into("<I", b, off, 0x4E201C00)
        p = d / "mut12_arm_neon.so"
        p.write_bytes(b)
        expect_fail("AArch64 mut 12: injected NEON word (0x4E201C00)", BIN_ARM, [str(p)], "non-scalar")

        # Mut 13: absent `PT_GNU_STACK` (`PT_GNU_STACK` -> `PT_NULL`)
        b = bytearray(x64_bytes)
        for ph_off, p_type, _, _, _, _, _ in x64_phdrs:
            if p_type == 0x6474E551:
                struct.pack_into("<I", b, ph_off, 0)
                break
        p = d / "mut13_missing_gnu_stack.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 13: absent PT_GNU_STACK", BIN_X64, [str(p)], "executable stack")

        # Mut 14: section-header-stripped (`e_shnum=0`) binary exporting `sphincs_verify` in `PT_DYNAMIC`
        exp_bytes = x64_exported.read_bytes()
        exp_syms = {}
        e_shoff, = struct.unpack_from("<Q", exp_bytes, 40)
        e_shentsize, e_shnum = struct.unpack_from("<HH", exp_bytes, 58)
        for i in range(e_shnum):
            soff = e_shoff + i * e_shentsize
            _, sh_type, _, _, sh_off, sh_sz, sh_link = struct.unpack_from("<IIQQQQI", exp_bytes, soff)
            if sh_type == 2:
                str_soff = e_shoff + sh_link * e_shentsize
                _, _, _, _, str_off, str_sz = struct.unpack_from("<IIQQQQ", exp_bytes, str_soff)
                strtab = exp_bytes[str_off : str_off + str_sz]
                for j in range(sh_sz // 24):
                    st_name, _, _, _, st_value, _ = struct.unpack_from("<IBBHQQ", exp_bytes, sh_off + j * 24)
                    end = strtab.find(b"\x00", st_name)
                    nm = strtab[st_name:end].decode("ascii", "replace") if end >= 0 else ""
                    if nm in ("sphincs_verify_bool", "sphincs_verify_checked", "sphincs_verify", "memcpy", "memset"):
                        exp_syms[nm] = st_value
        b = bytearray(exp_bytes)
        struct.pack_into("<Q", b, 40, 0)
        struct.pack_into("<H", b, 60, 0)
        struct.pack_into("<H", b, 62, 0)
        p = d / "mut14_shdr_stripped_exported.so"
        p.write_bytes(b)
        expect_fail(
            "x86-64 mut 14: e_shnum=0 binary exporting sphincs_verify via PT_DYNAMIC",
            BIN_X64,
            [
                "--entry-hint", f"sphincs_verify_bool={exp_syms['sphincs_verify_bool']:#x}",
                "--entry-hint", f"sphincs_verify_checked={exp_syms['sphincs_verify_checked']:#x}",
                "--entry-hint", f"sphincs_verify={exp_syms['sphincs_verify']:#x}",
                "--entry-hint", f"memcpy={exp_syms['memcpy']:#x}",
                "--entry-hint", f"memset={exp_syms['memset']:#x}",
                str(p),
            ],
            "exported in .dynsym",
        )

        # Mut 15: dynamic relocation overlapping verified `.text` (`sphincs_verify`)
        b = bytearray(x64_bytes)
        struct.pack_into("<Q", b, memcpy_rela_off, x64_code["sphincs_verify"] + 8)
        p = d / "mut15_rela_in_text.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 15: dynamic relocation overlapping .text", BIN_X64, [str(p)], "relocation overlaps verified code")

        # Mut 16: dynamic relocation overlapping verified `.rodata` (`keccakRC`)
        b = bytearray(x64_bytes)
        struct.pack_into("<Q", b, memcpy_rela_off, x64_rc + 8)
        p = d / "mut16_rela_in_rodata.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 16: dynamic relocation overlapping .rodata", BIN_X64, [str(p)], "relocation overlaps verified rodata")

        # Mut 17: `R_X86_64_RELATIVE` with non-zero `r_sym` index
        b = bytearray(x64_bytes)
        orig_info = struct.unpack_from("<Q", b, memcpy_rela_off + 8)[0]
        struct.pack_into("<Q", b, memcpy_rela_off + 8, (1 << 32) | (orig_info & 0xFFFFFFFF))
        p = d / "mut17_relative_nonzero_sym.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 17: R_X86_64_RELATIVE with symIdx != 0", BIN_X64, [str(p)], "non-zero symbol index")

        # Mut 18: `R_X86_64_RELATIVE` with negative `r_addend`
        b = bytearray(x64_bytes)
        struct.pack_into("<q", b, memcpy_rela_off + 16, -16)
        p = d / "mut18_relative_neg_addend.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 18: R_X86_64_RELATIVE with negative addend", BIN_X64, [str(p)], "negative addend")

        # An `ET_EXEC` without `PT_INTERP` (the `.so` retyped, its GOT segment made read-only) whose
        # GOT slots keep their `R_X86_64_RELATIVE` records: nothing applies them, so a slot holds its
        # file bytes, not the addend.
        b = bytearray(x64_bytes)
        struct.pack_into("<H", b, 16, 2)  # e_type = ET_EXEC
        got_ph = [ph for ph in x64_phdrs if ph[1] == 1 and ph[4] <= memcpy_got < ph[4] + ph[6]]
        assert len(got_ph) == 1 and got_ph[0][2] & 2, "expected the GOT in one writable PT_LOAD"
        struct.pack_into("<I", b, got_ph[0][0] + 4, got_ph[0][2] & ~2)
        p = d / "exec_ro_got_relocated.so"
        p.write_bytes(b)
        expect_fail(
            "x86-64 ET_EXEC without PT_INTERP with a relocation on a read-only GOT slot",
            BIN_X64,
            [str(p)],
            "which nothing applies",
        )

        # 4. Additional linker matrix: GNU ld.bfd ET_DYN, static ET_EXEC (x86-64 ld.bfd & AArch64 ld.lld),
        #    and stripped (`e_shnum=0`) variants of each!
        ld_bfd = shutil.which("ld.bfd")
        pos_extra = 0
        neg_extra = 0
        if ld_bfd:
            bfd_so = build_shared(clang, ld_bfd, "x86_64", d, hide_all=True, no_relax=True, tag="bfd")
            bfd_out = expect_ok("x86-64 GNU ld.bfd ET_DYN .so (all 11 fns + 1 rodata + 3 GOT)", BIN_X64, [str(bfd_so)])
            bfd_code, _, _ = parse_summary_addrs(bfd_out)
            bfd_so_s = d / "bfd-stripped.so"
            strip_shdrs(bfd_so, bfd_so_s)
            expect_ok(
                "x86-64 GNU ld.bfd ET_DYN .so (e_shnum=0, PT_DYNAMIC only)",
                BIN_X64,
                [
                    "--entry-hint", f"sphincs_verify_bool={bfd_code['sphincs_verify_bool']:#x}",
                    "--entry-hint", f"sphincs_verify_checked={bfd_code['sphincs_verify_checked']:#x}",
                    str(bfd_so_s),
                ],
            )
            bfd_exec = build_static_exec(clang, ld_bfd, "x86_64", d, tag="bfd")
            expect_ok("x86-64 GNU ld.bfd static ET_EXEC (e_type=2, no PT_DYNAMIC, read-only GOT)", BIN_X64, [str(bfd_exec)])
            bfd_exec_s = d / "bfd-static-stripped.elf"
            strip_shdrs(bfd_exec, bfd_exec_s)
            expect_ok(
                "x86-64 GNU ld.bfd static ET_EXEC (e_shnum=0, wrapper entry hints)",
                BIN_X64,
                wrapper_hints(bfd_exec) + [str(bfd_exec_s)],
            )
            # ld.bfd's own layout leaves the GOT writable, covered by `PT_GNU_RELRO`.
            bfd_exec_w = build_static_exec(clang, ld_bfd, "x86_64", d, tag="bfd", ro_got=False)
            expect_fail(
                "x86-64 GNU ld.bfd static ET_EXEC whose GOT slots are writable (covered by PT_GNU_RELRO)",
                BIN_X64,
                [str(bfd_exec_w)],
                "executable without PT_INTERP is in a writable PT_LOAD segment",
            )
            # Without section headers, nothing shows that a static ET_EXEC has no `IRELATIVE` records,
            # which a writable segment gives something to write.
            bfd_exec_ws = d / "bfd-static-writable-stripped.elf"
            strip_shdrs(bfd_exec_w, bfd_exec_ws)
            expect_fail(
                "x86-64 GNU ld.bfd static ET_EXEC with a writable segment (e_shnum=0, wrapper entry hints)",
                BIN_X64,
                wrapper_hints(bfd_exec_w) + [str(bfd_exec_ws)],
                "without section headers",
            )
            pos_extra += 4
            neg_extra += 2

            # Mut 19: Real GNU ld.bfd GOTPCRELX relaxation (`movq@GOTPCREL -> leaq` / `addr32 call`)
            bfd_relaxed = build_shared(clang, ld_bfd, "x86_64", d, hide_all=True, no_relax=False, tag="bfd")
            expect_fail("x86-64 mut 19: real GNU ld.bfd GOTPCRELX relaxation", BIN_X64, [str(bfd_relaxed)])
            neg_extra += 1

        arm_exec = build_static_exec(clang, lld, "aarch64", d, tag="lld")
        expect_ok("AArch64 ld.lld static ET_EXEC (e_type=2, no PT_DYNAMIC, read-only GOT)", BIN_ARM, [str(arm_exec)])
        arm_exec_s = d / "arm-static-stripped.elf"
        strip_shdrs(arm_exec, arm_exec_s)
        expect_ok(
            "AArch64 ld.lld static ET_EXEC (e_shnum=0, wrapper entry hints)",
            BIN_ARM,
            wrapper_hints(arm_exec) + [str(arm_exec_s)],
        )
        arm_exec_w = build_static_exec(clang, lld, "aarch64", d, tag="lld", ro_got=False)
        arm_exec_ws = d / "arm-static-writable-stripped.elf"
        strip_shdrs(arm_exec_w, arm_exec_ws)
        expect_fail(
            "AArch64 ld.lld static ET_EXEC with a writable segment (e_shnum=0, wrapper entry hints)",
            BIN_ARM,
            wrapper_hints(arm_exec_w) + [str(arm_exec_ws)],
            "without section headers",
        )
        pos_extra += 2
        neg_extra += 1

        # Relocation write widths. Per architecture, a `.so` with one more relocation, an absolute one
        # (`R_X86_64_64`, `R_AARCH64_ABS64`) on a data word, which each case rewrites.
        rel = {}
        for arch, binp, abs_type in (("x86_64", BIN_X64, 1), ("aarch64", BIN_ARM, 257)):
            extra = assemble(clang, arch, d, f"rel-extra-{arch}", ".data\n.p2align 3\n.quad lpq_extra_target\n")
            so = build_shared(clang, lld, arch, d, hide_all=True, tag="relw", extra_objs=(extra,))
            out = expect_ok(f"{arch} .so with an absolute relocation outside the proved code", binp, [str(so)])
            buf = so.read_bytes()
            rec = next(r for r, _, info in rela_entries(buf) if info & 0xFFFFFFFF == abs_type)
            _, ro, got = parse_summary_addrs(out)
            rel[arch] = (binp, buf, rec, ro, got)

        def mutate_rela(arch: str, name: str, r_offset: int, r_type: int, substr: str) -> None:
            binp, buf, rec, _, _ = rel[arch]
            b = bytearray(buf)
            r_info = struct.unpack_from("<Q", b, rec + 8)[0]
            struct.pack_into("<QQ", b, rec, r_offset, (r_info & ~0xFFFFFFFF) | r_type)
            p = d / f"rela-{arch}-{r_type}-{r_offset:x}.so"
            p.write_bytes(b)
            expect_fail(f"{arch} relocation {name}", binp, [str(p)], substr)

        # `*_TLSDESC` (`R_X86_64_TLSDESC` 36, `R_AARCH64_TLSDESC` 1031) writes 16 bytes: placed 8
        # bytes below a GOT slot or a table, it writes the slot or the table.
        _, x_buf, x_rec, x_ro, x_got = rel["x86_64"]
        mutate_rela("x86_64", "TLSDESC at GOT slot - 8", min(x_got.values()) - 8, 36, "multiple relocations touching")
        mutate_rela(
            "x86_64", "TLSDESC at keccakRC - 8", rodata_tables(x_buf, x_ro)[0] - 8, 36, "relocation overlaps verified rodata"
        )
        _, a_buf, _, a_ro, _ = rel["aarch64"]
        mutate_rela(
            "aarch64",
            "TLSDESC at keccakRC - 8",
            rodata_tables(a_buf, a_ro)[0] - 8,
            1031,
            "relocation overlaps verified rodata",
        )
        # `R_X86_64_PC32` (2) is outside the allow list, wherever it points.
        x_offset = struct.unpack_from("<Q", x_buf, x_rec)[0]
        mutate_rela("x86_64", "type R_X86_64_PC32", x_offset, 2, "unsupported dynamic relocation type")
        # A static ET_EXEC with an `IRELATIVE` record (an ifunc). Its relocation section, renamed so
        # that only its `SHF_ALLOC` flag shows it is applied, MUST fail, and so must the binary with
        # its section headers removed.
        ifunc = assemble(
            clang,
            "x86_64",
            d,
            "ifunc",
            ".text\nimpl: ret\nresolver: leaq impl(%rip), %rax\n\tret\n"
            ".type lpq_ifunc, @gnu_indirect_function\n.set lpq_ifunc, resolver\n"
            ".data\n.p2align 3\n.quad lpq_ifunc\n",
        )
        ifunc_exec = build_static_exec(clang, lld, "x86_64", d, tag="lld", ro_got=False, extra_objs=(ifunc,))
        b = bytearray(ifunc_exec.read_bytes())
        _, ifunc_shdrs = parse_elf_phdrs(bytes(b))
        shstr_off = ifunc_shdrs[struct.unpack_from("<H", b, 62)[0]][6]
        (rela_sec,) = [s for s in ifunc_shdrs if s[3] == 4 and s[7] > 0]  # SHT_RELA, non-empty
        assert rela_sec[4] & 2, f"expected SHF_ALLOC on {rela_sec[0]}"
        name_off = shstr_off + rela_sec[2]
        b[name_off : name_off + len(rela_sec[0])] = b"x" * len(rela_sec[0])
        p = d / "ifunc-static-renamed.elf"
        p.write_bytes(b)
        expect_fail(
            "x86-64 static ET_EXEC with an IRELATIVE record in a renamed allocated section",
            BIN_X64,
            [str(p)],
            "non-empty relocation section " + "x" * len(rela_sec[0]),
        )
        ifunc_exec_s = d / "ifunc-static-stripped.elf"
        strip_shdrs(ifunc_exec, ifunc_exec_s)
        expect_fail(
            "x86-64 static ET_EXEC with an IRELATIVE record (e_shnum=0, wrapper entry hints)",
            BIN_X64,
            wrapper_hints(ifunc_exec) + [str(ifunc_exec_s)],
            "without section headers",
        )
        pos_extra += 2
        neg_extra += 6

        # 5. Targeted & randomized PT_DYNAMIC header fuzzing (19 targeted corruptions + 100 fuzz cases)
        dyn_ph = [p for p in x64_phdrs if p[1] == 2][0]  # PT_DYNAMIC = 2
        dyn_ph_off, _, _, dyn_off, dyn_va, dyn_filesz, _ = dyn_ph
        # Parse existing Elf64_Dyn entries from `x64_bytes`
        dyn_entries = []
        for i in range(dyn_filesz // 16):
            tag, val = struct.unpack_from("<QQ", x64_bytes, dyn_off + i * 16)
            dyn_entries.append((tag, val))
            if tag == 0:
                break
        null_idx = len(dyn_entries) - 1
        assert dyn_entries[null_idx][0] == 0 and (null_idx + 1) * 16 <= dyn_filesz

        def mutate_dyn(name: str, entries_mod, expected_sub: str = "", strip_sh: bool = False):
            nonlocal neg_extra
            b = bytearray(x64_bytes)
            if strip_sh:
                struct.pack_into("<Q", b, 40, 0)
                struct.pack_into("<H", b, 60, 0)
                struct.pack_into("<H", b, 62, 0)
            new_entries = entries_mod(list(dyn_entries))
            assert len(new_entries) * 16 <= dyn_filesz, f"too many dyn entries in {name}"
            for i, (t, v) in enumerate(new_entries):
                struct.pack_into("<QQ", b, dyn_off + i * 16, t, v)
            p = d / f"dyn_{name}.so"
            p.write_bytes(b)
            args = [str(p)]
            if strip_sh:
                args = [
                    "--entry-hint", f"sphincs_verify_bool={x64_code['sphincs_verify_bool']:#x}",
                    "--entry-hint", f"sphincs_verify_checked={x64_code['sphincs_verify_checked']:#x}",
                    str(p),
                ]
            expect_fail(f"PT_DYNAMIC {name}", BIN_X64, args, expected_sub)
            neg_extra += 1

        def replace_or_append(es, tag, val):
            for i, (t, _) in enumerate(es):
                if t == tag:
                    es[i] = (tag, val)
                    return es
            # Replace DT_NULL if room, or overwrite last non-essential entry before DT_NULL
            if len(es) * 16 < dyn_filesz:
                es.insert(len(es) - 1, (tag, val))
            else:
                es[len(es) - 2] = (tag, val)
            return es

        mutate_dyn("DT_TEXTREL", lambda es: replace_or_append(es, 22, 0), "DT_TEXTREL")
        mutate_dyn("DF_TEXTREL_in_DT_FLAGS", lambda es: replace_or_append(es, 30, 0x4), "DF_TEXTREL")
        mutate_dyn("DT_REL", lambda es: replace_or_append(es, 17, 0x1000), "DT_REL")
        mutate_dyn("DT_RELR", lambda es: replace_or_append(es, 36, 0x1000), "DT_RELR")
        mutate_dyn("DT_PLTREL_is_DT_REL", lambda es: replace_or_append(es, 20, 17), "non-RELA DT_PLTREL")
        mutate_dyn("DT_RELAENT_16", lambda es: replace_or_append(es, 9, 16), "DT_RELAENT")
        mutate_dyn("DT_SYMENT_16", lambda es: replace_or_append(es, 11, 16), "DT_SYMENT")
        mutate_dyn("DT_SYMTAB_oob", lambda es: replace_or_append(es, 6, 0xDEAD0000), "DT_SYMTAB", strip_sh=True)
        mutate_dyn("DT_STRTAB_oob", lambda es: replace_or_append(es, 5, 0xDEAD0000), "DT_STRTAB", strip_sh=True)
        mutate_dyn("DT_RELA_oob", lambda es: replace_or_append(es, 7, 0xDEAD0000), "DT_RELA")
        mutate_dyn("DT_STRSZ_oob", lambda es: replace_or_append(es, 10, 0x10000000), "DT_STRTAB", strip_sh=True)
        mutate_dyn("DT_HASH_oob", lambda es: replace_or_append(es, 4, 0xDEAD0000), "DT_HASH", strip_sh=True)
        mutate_dyn("DT_GNU_HASH_oob", lambda es: replace_or_append(es, 0x6FFFFEF5, 0xDEAD0000), "DT_GNU_HASH", strip_sh=True)

        # The last `DT_RELA` record moved to `DT_JMPREL` (in the slots of `DT_RELACOUNT` and
        # `DT_RELAENT`): without `DT_PLTREL`, glibc skips `DT_JMPREL` and musl takes the record size
        # from it, so this MUST fail; with `DT_PLTREL = DT_RELA` (in the slot of `DT_HASH`) it MUST pass.
        def split_plt(es, pltrel: bool):
            tags = [t for t, _ in es]
            rela, relasz = es[tags.index(7)][1], es[tags.index(8)][1]
            es[tags.index(8)] = (8, relasz - 24)
            es[tags.index(0x6FFFFFF9)] = (23, rela + relasz - 24)
            es[tags.index(9)] = (2, 24)
            if pltrel:
                es[tags.index(4)] = (20, 7)
            return es

        mutate_dyn("DT_PLTRELSZ_without_DT_PLTREL", lambda es: split_plt(es, False), "without DT_PLTREL")
        b = bytearray(x64_bytes)
        for i, (t, v) in enumerate(split_plt(list(dyn_entries), True)):
            struct.pack_into("<QQ", b, dyn_off + i * 16, t, v)
        p = d / "dyn_DT_PLTREL_RELA.so"
        p.write_bytes(b)
        expect_ok("PT_DYNAMIC DT_JMPREL with DT_PLTREL = DT_RELA", BIN_X64, [str(p)])
        pos_extra += 1

        # The loader reads entries up to the first `DT_NULL`, whatever `p_filesz` says, so a
        # `PT_DYNAMIC` that ends before its `DT_NULL` MUST fail.
        b = bytearray(x64_bytes)
        struct.pack_into("<QQ", b, dyn_ph_off + 32, null_idx * 16, null_idx * 16)
        p = d / "dyn_no_DT_NULL.so"
        p.write_bytes(b)
        expect_fail("PT_DYNAMIC ending before its DT_NULL", BIN_X64, [str(p)], "no DT_NULL")
        neg_extra += 1

        # PT_DYNAMIC p_filesz extending past EOF
        b = bytearray(x64_bytes)
        struct.pack_into("<Q", b, dyn_ph_off + 32, len(b) + 64)
        struct.pack_into("<Q", b, dyn_ph_off + 40, len(b) + 64)
        p = d / "dyn_past_eof.so"
        p.write_bytes(b)
        expect_fail("PT_DYNAMIC past EOF", BIN_X64, [str(p)], "PT_DYNAMIC")
        neg_extra += 1

        # PT_DYNAMIC p_filesz not a multiple of 16
        b = bytearray(x64_bytes)
        struct.pack_into("<Q", b, dyn_ph_off + 32, dyn_filesz - 8)
        struct.pack_into("<Q", b, dyn_ph_off + 40, dyn_filesz - 8)
        p = d / "dyn_misaligned.so"
        p.write_bytes(b)
        expect_fail("PT_DYNAMIC misaligned p_filesz", BIN_X64, [str(p)], "multiple of 16")
        neg_extra += 1

        # Missing PT_DYNAMIC on ET_DYN
        b = bytearray(x64_bytes)
        struct.pack_into("<I", b, dyn_ph_off, 0)  # PT_NULL
        p = d / "dyn_missing.so"
        p.write_bytes(b)
        expect_fail("PT_DYNAMIC missing on ET_DYN", BIN_X64, [str(p)], "missing PT_DYNAMIC")
        neg_extra += 1

        # Duplicate PT_DYNAMIC
        b = bytearray(x64_bytes)
        for ph_off, p_type, _, _, _, _, _ in x64_phdrs:
            if p_type != 1 and p_type != 2 and p_type != 0x6474E551 and p_type != 0x6474E552:
                struct.pack_into("<I", b, ph_off, 2)  # turn e.g. PT_PHDR/PT_NOTE into second PT_DYNAMIC
                break
        p = d / "dyn_duplicate.so"
        p.write_bytes(b)
        expect_fail("PT_DYNAMIC duplicate segment", BIN_X64, [str(p)], "multiple PT_DYNAMIC")
        neg_extra += 1

        # Attack A (atkA-dyn-desync.so): PT_DYNAMIC p_offset points to a clean copy appended past
        # EOF while p_vaddr still maps to the PT_LOAD segment (ld.so reads p_vaddr, not p_offset).
        b = bytearray(x64_bytes)
        fake_dyn_off = len(b)
        b.extend(x64_bytes[dyn_off : dyn_off + dyn_filesz])
        struct.pack_into("<Q", b, dyn_ph_off + 8, fake_dyn_off)
        p = d / "atkA-dyn-desync.so"
        p.write_bytes(b)
        expect_fail("Attack A: PT_DYNAMIC p_offset/p_vaddr desync", BIN_X64, [str(p)], "p_offset disagrees")
        neg_extra += 1

        # Attack B (atkB-page-remap.so): second PT_LOAD shares a 4 KiB page with the code PT_LOAD
        # using byte-disjoint [p_vaddr, p_vaddr + p_memsz) so a byte-only overlap check misses it.
        b = bytearray(x64_bytes)
        code_ph = next(
            ph for ph in x64_phdrs
            if ph[1] == 1 and (ph[2] & 1) != 0
        )
        code_end = code_ph[4] + code_ph[6]
        # Pick a 16-byte range right after code_end inside the same 4 KiB page (or right before code_ph[4]).
        if (code_end & 0xFFF) != 0 and (code_end & 0xFFF) + 16 <= 0x1000:
            ov_vaddr = code_end
        else:
            ov_vaddr = (code_ph[4] & ~0xFFF)
            assert ov_vaddr + 16 <= code_ph[4], "could not place same-page PT_LOAD"
        # Pad file so ov_off % 4096 == ov_vaddr % 4096.
        pad_needed = ((ov_vaddr & 0xFFF) - (len(b) & 0xFFF)) & 0xFFF
        b.extend(b"\x00" * pad_needed)
        ov_off = len(b)
        b.extend(b"\x90" * 16)
        repurposed = False
        for ph_off, p_type, _, _, _, _, _ in x64_phdrs:
            if p_type not in (1, 2, 0x6474E551, 0x6474E552):
                struct.pack_into("<IIQQQQQQ", b, ph_off, 1, 6, ov_off, ov_vaddr, ov_vaddr, 16, 16, 0x1000)
                repurposed = True
                break
        assert repurposed, "expected a non-essential phdr to turn into overlapping PT_LOAD"
        p = d / "atkB-page-remap.so"
        p.write_bytes(b)
        expect_fail("Attack B: same-page PT_LOAD remap", BIN_X64, [str(p)], "PT_LOAD")
        neg_extra += 1

        # Attack C (atkC-relro-dup.so): duplicate PT_GNU_RELRO header (glibc uses first, musl uses last).
        b = bytearray(x64_bytes)
        relro_ph = next(ph for ph in x64_phdrs if ph[1] == 0x6474E552)
        repurposed = False
        for ph_off, p_type, _, _, _, _, _ in x64_phdrs:
            if p_type not in (1, 2, 0x6474E551, 0x6474E552):
                struct.pack_into("<IIQQQQQQ", b, ph_off, 0x6474E552, 4, 0, 0x1000, 0x1000, 0x1000, 0x1000, 1)
                repurposed = True
                break
        assert repurposed, "expected a non-essential phdr to turn into duplicate PT_GNU_RELRO"
        p = d / "atkC-relro-dup.so"
        p.write_bytes(b)
        expect_fail("Attack C: duplicate PT_GNU_RELRO", BIN_X64, [str(p)], "PT_GNU_RELRO")
        neg_extra += 1

        # Attack C2 (atkC2-relro-partial.so): shrink PT_GNU_RELRO p_memsz so the GOT slot lies inside
        # [p_vaddr, p_vaddr + p_memsz) by bytes, yet sits on a partial tail page left writable by ld.so.
        b = bytearray(x64_bytes)
        relro_ph_off, _, _, _, relro_vaddr, _, relro_memsz = relro_ph
        max_got = max(x64_got.values())
        partial_end = max_got + 8
        assert (partial_end & 0xFFF) != 0, "expected GOT slot end not on exact page boundary"
        partial_sz = partial_end - relro_vaddr
        struct.pack_into("<QQ", b, relro_ph_off + 32, partial_sz, partial_sz)
        p = d / "atkC2-relro-partial.so"
        p.write_bytes(b)
        expect_fail("Attack C2: partial tail-page PT_GNU_RELRO", BIN_X64, [str(p)], "PT_GNU_RELRO")
        neg_extra += 1

        # 100 deterministic randomized PT_DYNAMIC header fuzz cases (zero panics/crashes under LEAN_ABORT_ON_PANIC=1)
        rng = random.Random(0x5EED_D1A6)
        fuzz_rejected = 0
        for fi in range(100):
            b = bytearray(x64_bytes)
            if fi % 2 == 0:
                struct.pack_into("<Q", b, 40, 0)
                struct.pack_into("<H", b, 60, 0)
                struct.pack_into("<H", b, 62, 0)
            mode = fi % 4
            if mode == 0:
                # Corrupt random bytes inside PT_DYNAMIC entries
                for _ in range(rng.randint(1, 6)):
                    pos = dyn_off + rng.randrange(dyn_filesz)
                    b[pos] ^= rng.randint(1, 255)
            elif mode == 1:
                # Replace random dyn entry tag/val with extreme boundary values
                idx = rng.randrange(max(1, dyn_filesz // 16))
                t = rng.choice([0, 4, 5, 6, 7, 8, 9, 10, 11, 17, 20, 22, 23, 30, 36, 0x6FFFFEF5, 0xFFFFFFFFFFFFFFFF])
                v = rng.choice([0, 1, 7, 16, 24, 0xFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF, rng.getrandbits(64)])
                struct.pack_into("<QQ", b, dyn_off + idx * 16, t, v)
            elif mode == 2:
                # Corrupt PT_DYNAMIC program header offset/filesz/memsz
                fld = rng.choice([8, 16, 32, 40])
                struct.pack_into("<Q", b, dyn_ph_off + fld, rng.choice([0, 7, 16, len(b) - 8, len(b) + 16, 0xFFFFFFFFFFFFFFFF]))
            else:
                # Corrupt DT_GNU_HASH header words if present
                gnu_va = next((v for t, v in dyn_entries if t == 0x6FFFFEF5), None)
                if gnu_va is not None:
                    goff = vaddr_to_file_off(x64_phdrs, gnu_va)
                    w_idx = rng.randrange(4)
                    struct.pack_into("<I", b, goff + w_idx * 4, rng.choice([0, 1, 0xFFFF, 0x7FFFFFFF, 0xFFFFFFFF]))
            p = d / f"dyn_fuzz_{fi}.so"
            p.write_bytes(b)
            args = [str(p)] if fi % 2 == 1 else [
                "--entry-hint", f"sphincs_verify_bool={x64_code['sphincs_verify_bool']:#x}",
                "--entry-hint", f"sphincs_verify_checked={x64_code['sphincs_verify_checked']:#x}",
                str(p),
            ]
            r = run_cli(BIN_X64, args)
            if r.returncode < 0 or r.returncode >= 128:
                raise AssertionError(f"PT_DYNAMIC fuzz #{fi} panicked/crashed (rc={r.returncode}):\n{r.stderr}")
            if r.returncode != 0:
                fuzz_rejected += 1
        print(f"  PASS [fuzz] PT_DYNAMIC: 100 randomized header mutations -> 0 panics/crashes ({fuzz_rejected} rejected)")

    total_pos = (1 if NATIVE_SO.is_file() else 0) + 7 + pos_extra + pos_extra_caller + pos_copies
    total_neg = 20 + neg_extra + neg_extra_caller + neg_copies
    print(f"ALL PURE LEAN LINKED-ELF VERIFIER TESTS PASSED ({total_pos} positive, {total_neg} negative, 100 PT_DYNAMIC fuzz)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
