#!/usr/bin/env python3
"""End-to-end positive and adversarial mutation tests for the pure Lean linked-ELF verifiers
(`check-linked-elf-x64` and `check-linked-elf-arm`).

Verifies:
- Positive: real `bindings/target/release/liblean_pq_native.so` (if built), freshly linked
  x86-64 and AArch64 shared libraries (`ld.lld` and GNU `ld.bfd`), static `ET_EXEC` binaries
  (x86-64 `ld.bfd` and AArch64 `ld.lld`), and section-header-stripped (`e_shnum = 0`) versions
  of each (using only `--entry-hint` on the two wrappers so all callees, `.rodata` tables, and
  GOT slots are discovered purely by decoding).
- Negative (35+ targeted mutations + 100 randomized `PT_DYNAMIC` fuzz cases, every targeted one
  MUST fail with non-zero exit and zero panics under `LEAN_ABORT_ON_PANIC=1`):
  1-18. Code/rodata flips, relaxed `GOTPCRELX`, GOT relocation tampering, writable `.rodata`,
        exec/absent `PT_GNU_STACK`, `.dynsym` export (with and without `e_shnum=0`), NEON word,
        relocations overlapping `.text`/`.rodata`, `R_X86_64_RELATIVE` `symIdx!=0` / `addend<0`.
  19.   Real GNU `ld.bfd` relaxed `GOTPCRELX` (`movq@GOTPCREL -> leaq`) when `--no-relax` omitted.
  20-35. Targeted `PT_DYNAMIC` corruptions (`DT_TEXTREL`, `DF_TEXTREL`, `DT_REL`, `DT_RELR`,
        `DT_PLTREL=DT_REL`, bad `DT_RELAENT`/`DT_SYMENT`, out-of-bounds `DT_SYMTAB`/`DT_STRTAB`/
        `DT_RELA`/`DT_STRSZ`/`DT_HASH`/`DT_GNU_HASH`, `PT_DYNAMIC` past EOF / misaligned, missing
        `PT_DYNAMIC` on `ET_DYN`, duplicate `PT_DYNAMIC`).
  36.   100 deterministic randomized `PT_DYNAMIC` fuzz mutations asserting zero panics/crashes.
- Caller check and copies: every synthetic binary links an exported entry that calls both wrappers
  (`run/linked-elf-caller.c`); `run/linked-elf-evil.c`, an entry that never calls them, MUST fail
  (and pass with `--no-require-caller`); a second, renamed copy of the proved objects MUST fail; a
  caller compiled with `-fno-plt` (calls through the GOT) MUST pass on x86-64.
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
REPO = ROOT.parents[1]
BIN_X64 = ROOT / ".lake/build/bin/check-linked-elf-x64"
BIN_ARM = ROOT / ".lake/build/bin/check-linked-elf-arm"
ASM_DIR = ROOT / "rustc/asm"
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
) -> Path:
    target = f"{arch}-unknown-linux-musl"
    s1 = ASM_DIR / f"signatures-{arch}.s"
    s2 = ASM_DIR / f"wrapper-{arch}.s"
    o1 = d / f"sig-{arch}-{tag}-{'nr' if no_relax else 'rel'}.o"
    o2 = d / f"wrap-{arch}-{tag}-{'nr' if no_relax else 'rel'}.o"
    kind = f"{caller}{'-noplt' if no_plt else ''}{'-extra' if extra_objs else ''}"
    out = d / f"sphincs-{arch}-{tag}-{kind}-{'hidden' if hide_all else 'exported'}-{'nr' if no_relax else 'rel'}.so"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if (arch == "x86_64" and no_relax) else []
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s1), "-o", str(o1)], check=True)
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s2), "-o", str(o2)], check=True)
    o3 = compile_c(clang, arch, d, caller, no_plt)
    cmd = [linker, "-shared", "-z", "noexecstack", "-z", "relro", "-z", "now"]
    if no_relax:
        cmd.append("--no-relax")
    if hide_all:
        vs = d / f"hide-{arch}-{tag}.ver"
        vs.write_text("{ global: lpq_sphincs_verify; local: *; };\n")
        cmd.append(f"--version-script={vs}")
    cmd += [str(o1), str(o2), str(o3)] + [str(o) for o in extra_objs] + ["-o", str(out)]
    subprocess.run(cmd, check=True)
    return out


def build_static_exec(
    clang: str, linker: str, arch: str, d: Path, tag: str, no_plt: bool = False, relro: bool = True
) -> Path:
    target = f"{arch}-unknown-linux-musl"
    s1 = ASM_DIR / f"signatures-{arch}.s"
    s2 = ASM_DIR / f"wrapper-{arch}.s"
    stub = d / f"stub-{arch}.s"
    stub.write_text('.text\n.globl _start\n_start:\n\tret\n.section .note.GNU-stack,"",@progbits\n')
    o1 = d / f"sig-static-{arch}-{tag}.o"
    o2 = d / f"wrap-static-{arch}-{tag}.o"
    o3 = d / f"stub-static-{arch}-{tag}.o"
    out = d / f"sphincs-static-{arch}-{tag}{'-noplt' if no_plt else ''}{'' if relro else '-norelro'}.elf"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s1), "-o", str(o1)], check=True)
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(s2), "-o", str(o2)], check=True)
    subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(stub), "-o", str(o3)], check=True)
    o4 = compile_c(clang, arch, d, "caller", no_plt)
    subprocess.run(
        # AArch64 kernels can run with 64 KiB pages, so RELRO must end on a 64 KiB boundary to cover the GOT.
        [linker, "-static", "-z", "noexecstack", "-z", "relro" if relro else "norelro", "-z", "now", "--no-relax"]
        + (["-z", "common-page-size=65536"] if arch == "aarch64" else [])
        + [str(o3), str(o1), str(o2), str(o4), "-o", str(out)],
        check=True,
    )
    return out


def dup_objects(clang: str, arch: str, d: Path) -> tuple[Path, Path]:
    """A second copy of the proved objects, every symbol renamed `dup_<name>` so that it links."""
    objcopy = shutil.which("llvm-objcopy") or shutil.which("objcopy")
    assert objcopy, "llvm-objcopy or objcopy is required"
    target = f"{arch}-unknown-linux-musl"
    asm_extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    outs = []
    for src in (ASM_DIR / f"signatures-{arch}.s", ASM_DIR / f"wrapper-{arch}.s"):
        o = d / f"dup-{src.stem}.o"
        subprocess.run([clang, f"--target={target}"] + asm_extra + ["-c", str(src), "-o", str(o)], check=True)
        subprocess.run([objcopy, "--prefix-symbols=dup_", str(o)], check=True)
        outs.append(o)
    return outs[0], outs[1]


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
    if not BIN_X64.is_file() or not BIN_ARM.is_file():
        raise SystemExit(
            f"error: build `check-linked-elf-x64` and `check-linked-elf-arm` first in {ROOT}"
        )
    clang = find_clang()
    lld = find_lld()
    print(f"Testing pure Lean linked-ELF verifiers (clang={clang}, lld={lld})")

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)

        # 1. Positive tests
        if NATIVE_SO.is_file():
            expect_ok("x86-64 real bindings/target/release/liblean_pq_native.so", BIN_X64, [str(NATIVE_SO)])

        x64_so = build_shared(clang, lld, "x86_64", d, hide_all=True)
        arm_so = build_shared(clang, lld, "aarch64", d, hide_all=True)

        x64_out = expect_ok("x86-64 cross-linked .so (all 8 fns + 2 rodata + 3 GOT)", BIN_X64, [str(x64_so)])
        arm_out = expect_ok("AArch64 cross-linked .so (all 8 fns + 2 rodata)", BIN_ARM, [str(arm_so)])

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
        # that reaches the wrappers through the GOT (`-fno-plt`) MUST pass on x86-64.
        for arch, binp, msg in (("x86_64", BIN_X64, "no call or jump"), ("aarch64", BIN_ARM, "no call outside")):
            evil = build_shared(clang, lld, arch, d, hide_all=True, caller="evil")
            expect_fail(f"{arch} evil.so: exported entry never calls the proved wrappers", binp, [str(evil)], msg)
            expect_ok(f"{arch} evil.so with --no-require-caller", binp, ["--no-require-caller", str(evil)])
            dup1, dup2 = dup_objects(clang, arch, d)
            dup = build_shared(clang, lld, arch, d, hide_all=True, extra_objs=(dup1, dup2))
            expect_fail(f"{arch} two copies of the proved code", binp, [str(dup)], "copies of proved function")
        x64_noplt = build_shared(clang, lld, "x86_64", d, hide_all=True, no_plt=True)
        expect_ok("x86-64 .so whose caller reaches the wrappers through the GOT (-fno-plt)", BIN_X64, [str(x64_noplt)])
        # Static consumers (as Go, Nim and Zig link the static archive): the caller reaches the
        # wrappers through a GOT slot that holds the wrapper address in the file (`-fno-plt`), with no
        # relocation. A writable slot (no RELRO) MUST fail: on x86-64 the proved code's own GOT check
        # rejects it first, on AArch64 (whose proved code has no GOT slot) the caller check does.
        for arch, binp, msg in (("x86_64", BIN_X64, "not covered by PT_GNU_RELRO"), ("aarch64", BIN_ARM, "no call outside")):
            st = build_static_exec(clang, lld, arch, d, tag="lld", no_plt=True)
            expect_ok(f"{arch} static ET_EXEC whose caller reaches the wrappers through the GOT", binp, [str(st)])
            st_w = build_static_exec(clang, lld, arch, d, tag="lld", no_plt=True, relro=False)
            expect_fail(f"{arch} static ET_EXEC whose GOT slots are writable (-z norelro)", binp, [str(st_w)], msg)
        pos_extra_caller = 5
        neg_extra_caller = 6

        # 2. Negative mutation tests (x86-64)
        x64_bytes = x64_so.read_bytes()
        x64_phdrs, x64_shdrs = parse_elf_phdrs(x64_bytes)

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
        off = vaddr_to_file_off(x64_phdrs, x64_ro[".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"] + 8)
        b[off] ^= 0x80
        p = d / "mut3_rodata_rc.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 3: 1-byte .rodata flip in keccakRC", BIN_X64, [str(p)], "rodata byte mismatch")

        # Mut 4: 1-byte `.rodata` flip inside `LAYER_HEIGHTS`
        b = bytearray(x64_bytes)
        off = vaddr_to_file_off(x64_phdrs, x64_ro[".Lanon.bee145f0cb2eac5728ff95be1b200579.2"] + 0)
        b[off] ^= 0x01
        p = d / "mut4_rodata_lh.so"
        p.write_bytes(b)
        expect_fail("x86-64 mut 4: 1-byte .rodata flip in LAYER_HEIGHTS", BIN_X64, [str(p)], "rodata byte mismatch")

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
        rc_va = x64_ro[".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"]
        patched = False
        for ph_off, p_type, p_flags, _, p_vaddr, p_filesz, _ in x64_phdrs:
            if p_type == 1 and p_vaddr <= rc_va < p_vaddr + p_filesz:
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

        # Mut 11: 1-byte `.rodata` flip inside AArch64 `keccakRC`
        b = bytearray(arm_bytes)
        off = vaddr_to_file_off(arm_phdrs, arm_ro[".Lanon.a3eab490d7bb79746d86208fa5d3786c.6"] + 16)
        b[off] ^= 0x40
        p = d / "mut11_arm_rodata_rc.so"
        p.write_bytes(b)
        expect_fail("AArch64 mut 11: 1-byte .rodata flip in keccakRC", BIN_ARM, [str(p)], "rodata byte mismatch")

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
        struct.pack_into("<Q", b, memcpy_rela_off, x64_ro[".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"] + 8)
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

        # 4. Additional linker matrix: GNU ld.bfd ET_DYN, static ET_EXEC (x86-64 ld.bfd & AArch64 ld.lld),
        #    and stripped (`e_shnum=0`) variants of each!
        ld_bfd = shutil.which("ld.bfd")
        pos_extra = 0
        neg_extra = 0
        if ld_bfd:
            bfd_so = build_shared(clang, ld_bfd, "x86_64", d, hide_all=True, no_relax=True, tag="bfd")
            bfd_out = expect_ok("x86-64 GNU ld.bfd ET_DYN .so (all 8 fns + 2 rodata + 3 GOT)", BIN_X64, [str(bfd_so)])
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
            bfd_exec_out = expect_ok("x86-64 GNU ld.bfd static ET_EXEC (e_type=2, no PT_DYNAMIC)", BIN_X64, [str(bfd_exec)])
            bfd_exec_code, _, _ = parse_summary_addrs(bfd_exec_out)
            bfd_exec_s = d / "bfd-static-stripped.elf"
            strip_shdrs(bfd_exec, bfd_exec_s)
            expect_ok(
                "x86-64 GNU ld.bfd static ET_EXEC (e_shnum=0, wrapper entry hints)",
                BIN_X64,
                [
                    "--entry-hint", f"sphincs_verify_bool={bfd_exec_code['sphincs_verify_bool']:#x}",
                    "--entry-hint", f"sphincs_verify_checked={bfd_exec_code['sphincs_verify_checked']:#x}",
                    str(bfd_exec_s),
                ],
            )
            pos_extra += 4

            # Mut 19: Real GNU ld.bfd GOTPCRELX relaxation (`movq@GOTPCREL -> leaq` / `addr32 call`)
            bfd_relaxed = build_shared(clang, ld_bfd, "x86_64", d, hide_all=True, no_relax=False, tag="bfd")
            expect_fail("x86-64 mut 19: real GNU ld.bfd GOTPCRELX relaxation", BIN_X64, [str(bfd_relaxed)])
            neg_extra += 1

        arm_exec = build_static_exec(clang, lld, "aarch64", d, tag="lld")
        arm_exec_out = expect_ok("AArch64 ld.lld static ET_EXEC (e_type=2, no PT_DYNAMIC)", BIN_ARM, [str(arm_exec)])
        arm_exec_code, _, _ = parse_summary_addrs(arm_exec_out)
        arm_exec_s = d / "arm-static-stripped.elf"
        strip_shdrs(arm_exec, arm_exec_s)
        expect_ok(
            "AArch64 ld.lld static ET_EXEC (e_shnum=0, wrapper entry hints)",
            BIN_ARM,
            [
                "--entry-hint", f"sphincs_verify_bool={arm_exec_code['sphincs_verify_bool']:#x}",
                "--entry-hint", f"sphincs_verify_checked={arm_exec_code['sphincs_verify_checked']:#x}",
                str(arm_exec_s),
            ],
        )
        pos_extra += 2

        # 5. Targeted & randomized PT_DYNAMIC header fuzzing (16 targeted corruptions + 100 fuzz cases)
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

    total_pos = (1 if NATIVE_SO.is_file() else 0) + 7 + pos_extra + pos_extra_caller
    total_neg = 19 + neg_extra + neg_extra_caller
    print(f"ALL PURE LEAN LINKED-ELF VERIFIER TESTS PASSED ({total_pos} positive, {total_neg} negative, 100 PT_DYNAMIC fuzz)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
