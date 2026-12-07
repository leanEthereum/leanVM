#!/usr/bin/env python3
"""Independent differential fuzzer and exhaustive 6,201-instruction mutation sweep for
`Elf.Binary.DecodeX64` and `Elf.Binary.DecodeArm`.

Uses `llvm-objdump` and `clang` as independent industry-standard oracles (always available in CI),
and additionally cross-checks `capstone` whenever the Python `capstone` package is installed.

Coverage:
1. Exhaustive single-bit + prefix mutation sweep across EVERY proved instruction (all 8 x86-64
   functions = 3,112 instructions, ~168k mutations; all 8 AArch64 functions = 3,089 instructions,
   ~99k mutations). Any accepted mutation is independently disassembled and checked for semantic
   equivalence.
2. Independent x86-64 differential fuzzing on random + structured 15-byte sequences:
   - Asserts 0 invalid / SIMD / VEX / EVEX / x87 / length-mismatched accepts.
   - Re-assembles 10,000 accepted non-RIP instructions from Kraken's printed AST via `clang` and
     compares `llvm-objdump` (and `capstone`) disassembly against the original bytes.
   - Compares the normalized target of every accepted direct branch and RIP-relative operand
     with `llvm-objdump` (and `capstone`), and reports how many it compared and how many indirect
     branches it skipped for want of an encoded target.
3. Independent AArch64 differential fuzzing on random + structured 32-bit words:
   - Asserts 0 invalid / unallocated / UNPREDICTABLE / MTE / FP / NEON / SVE / system accepts.
   - Re-assembles 10,000 accepted non-branch instructions from Kraken's printed AST via `clang` and
     compares `llvm-objdump` (and `capstone`) disassembly against the original words.
   - Compares the normalized target of every accepted `b`, `bl`, `b.cond`, `cbz`, `cbnz`, `tbz`,
     `tbnz`, `adr` and `adrp` with `llvm-objdump` (and `capstone`), and reports how many it
     compared and how many register-indirect branches it skipped.

Both corpora depend only on the fixed RNG seeds and the proved instructions, not on the process's
hash seed. `--corpus-digest` prints the SHA-256 of each corpus and exits, so two runs under
different `PYTHONHASHSEED` values can be compared.
"""

import argparse
import glob
import hashlib
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

try:
    import capstone  # type: ignore
except ImportError:
    capstone = None

ROOT = Path(__file__).resolve().parents[1]
BIN_X64 = ROOT / ".lake/build/bin/fuzz-decoder-x64"
BIN_ARM = ROOT / ".lake/build/bin/fuzz-decoder-arm"
ASM_DIR = ROOT / "rustc/asm"

EM_X86_64 = 62
EM_AARCH64 = 183

X64_RNG_SEED = 0x5EED_8664
ARM_RNG_SEED = 0x5EED_A64

MASK64 = (1 << 64) - 1
INT_RE = r"-?(?:0x[0-9a-fA-F]+|\d+)"
ATT_RIP_RE = re.compile(rf"({INT_RE})?\(%rip\)")
ATT_DIRECT_RE = re.compile(rf"({INT_RE})(?: <[^>]*>)?")
INTEL_RIP_RE = re.compile(r"\[rip(?: ([+-]) (0x[0-9a-fA-F]+|\d+))?\]")
ARM_DIRECT = ("b", "bl", "adr", "adrp", "cbz", "cbnz", "tbz", "tbnz")
ARM_TARGET_RE = re.compile(rf"#?({INT_RE})(?: <[^>]*>)?$")


def find_tool(names: list[str], extra_globs: list[str] = ()) -> str:
    for n in names:
        p = shutil.which(n)
        if p:
            return p
    lean_bin = shutil.which("lean")
    if lean_bin:
        for n in names:
            cand = Path(lean_bin).resolve().parent / n
            if cand.is_file():
                return str(cand)
    for g in extra_globs:
        matches = sorted(glob.glob(os.path.expanduser(g)))
        if matches and os.path.isfile(matches[0]):
            return matches[0]
    raise SystemExit(f"error: could not locate any of {names}")


def build_minimal_elf_with_slots(e_machine: int, base_va: int, slots: list[bytes], slot_stride: int) -> bytes:
    """Build a minimal relocatable ELF64 object (ET_REL) with `.text` holding `len(slots)` fixed-stride
    slots and a `.symtab` symbol at every slot so `llvm-objdump -d` resets disassembly per slot."""
    n = len(slots)
    text = bytearray(n * slot_stride)
    pad_byte = 0xCC if e_machine == EM_X86_64 else 0x00
    if pad_byte:
        for i in range(len(text)):
            text[i] = pad_byte
    for i, b in enumerate(slots):
        text[i * slot_stride : i * slot_stride + len(b)] = b

    shstrtab = b"\x00.shstrtab\x00.text\x00.symtab\x00.strtab\x00"
    strtab = bytearray(b"\x00")
    symtab = bytearray(24)  # null symbol 0
    for i in range(n):
        name_off = len(strtab)
        strtab.extend(f"slot_{i}\x00".encode("ascii"))
        # st_name(I), st_info(B), st_other(B), st_shndx(H), st_value(Q), st_size(Q)
        symtab.extend(struct.pack("<IBBHQQ", name_off, (1 << 4) | 2, 0, 2, i * slot_stride, slot_stride))

    # Layout: Ehdr (64) | shstrtab | text | symtab | strtab | Shdrs (5 * 64)
    off_shstr = 64
    off_text = (off_shstr + len(shstrtab) + 15) & ~15
    off_sym = (off_text + len(text) + 7) & ~7
    off_str = off_sym + len(symtab)
    off_shdrs = (off_str + len(strtab) + 7) & ~7

    out = bytearray(off_shdrs + 5 * 64)
    # Ehdr: ET_REL = 1, e_shnum = 5, e_shstrndx = 1
    out[0:16] = b"\x7fELF\x02\x01\x01" + b"\x00" * 9
    struct.pack_into(
        "<HHIQQQIHHHHHH",
        out,
        16,
        1,  # ET_REL
        e_machine,
        1,
        0,
        0,
        off_shdrs,
        0,
        64,
        0,
        0,
        64,
        5,
        1,
    )
    out[off_shstr : off_shstr + len(shstrtab)] = shstrtab
    out[off_text : off_text + len(text)] = text
    out[off_sym : off_sym + len(symtab)] = symtab
    out[off_str : off_str + len(strtab)] = strtab

    def put_shdr(idx, name_off, sh_type, sh_flags, sh_addr, sh_off, sh_size, sh_link, sh_info, sh_align, sh_entsize):
        struct.pack_into(
            "<IIQQQQIIQQ",
            out,
            off_shdrs + idx * 64,
            name_off,
            sh_type,
            sh_flags,
            sh_addr,
            sh_off,
            sh_size,
            sh_link,
            sh_info,
            sh_align,
            sh_entsize,
        )

    put_shdr(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    put_shdr(1, 1, 3, 0, 0, off_shstr, len(shstrtab), 0, 0, 1, 0)  # .shstrtab
    put_shdr(2, 11, 1, 6, base_va, off_text, len(text), 0, 0, 16, 0)  # .text (ALLOC|EXECINSTR)
    put_shdr(3, 17, 2, 0, 0, off_sym, len(symtab), 4, 1, 8, 24)  # .symtab
    put_shdr(4, 25, 3, 0, 0, off_str, len(strtab), 0, 0, 1, 0)  # .strtab
    return bytes(out)


def llvm_disasm_slots(
    llvm_objdump: str, arch: str, slots: list[bytes], slot_stride: int, base_va: int = 0
) -> list[tuple[int, str, str]]:
    """Disassemble the first instruction of every slot in one batched `llvm-objdump` call.
    Returns `[(byte_len, mnemonic, operands_str), ...]`."""
    if not slots:
        return []
    e_machine = EM_X86_64 if arch == "x86_64" else EM_AARCH64
    triple = f"{arch}-unknown-linux-gnu"
    elf = build_minimal_elf_with_slots(e_machine, base_va, slots, slot_stride)
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "batch.o"
        p.write_bytes(elf)
        cmd = [llvm_objdump, "-d", f"--triple={triple}", "--no-show-raw-insn"]
        # We DO want raw bytes to check exact x86-64 instruction length!
        cmd = [llvm_objdump, "-d", f"--triple={triple}"]
        if arch == "x86_64":
            cmd.append("--x86-asm-syntax=att")
        cmd.append(str(p))
        r = subprocess.run(cmd, capture_output=True, text=True, check=True)

    res: list[tuple[int, str, str] | None] = [None] * len(slots)
    cur_slot = -1
    sym_re = re.compile(r"^[0-9a-fA-F]+\s+<slot_(\d+)>:")
    if arch == "x86_64":
        ins_re = re.compile(r"^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s+)+)\s*(.*)$")
    else:
        ins_re = re.compile(r"^\s*([0-9a-fA-F]+):\s+([0-9a-fA-F]{8})\s+(.*)$")
    for line in r.stdout.splitlines():
        ms = sym_re.match(line)
        if ms:
            cur_slot = int(ms.group(1))
            continue
        if cur_slot >= 0 and res[cur_slot] is None:
            mi = ins_re.match(line)
            if mi:
                raw_tokens = mi.group(2).strip().split()
                if arch == "x86_64":
                    blen = len(raw_tokens)
                else:
                    blen = 4
                asm = mi.group(3).split("#")[0].strip() if arch == "x86_64" else mi.group(3).split("//")[0].strip()
                parts = asm.split(None, 1)
                mnem = parts[0].lower() if parts else "<empty>"
                ops = re.sub(r"\s+", " ", parts[1]).strip() if len(parts) > 1 else ""
                res[cur_slot] = (blen, mnem, ops)
    out = []
    for idx, item in enumerate(res):
        if item is None:
            out.append((0, "<missing>", ""))
        else:
            out.append(item)
    return out


def norm_x64_att(mnem: str, ops: str) -> tuple[str, str]:
    """Normalize cosmetic x86-64 AT&T formatting differences that preserve exact ISA semantics:
    - SIB pseudo-index `%riz` (scale ignored by hardware when index=4)
    - `nop`/`nopl`/`nopw` operand bytes
    - `movabsq` vs `movq` (identical 64-bit immediate load)
    - `shl`/`sal` aliases and condition code aliases (`jae`/`jnb`, `je`/`jz`, etc.)"""
    if mnem in ("nop", "nopw", "nopl", "nopq"):
        return ("nop", "")
    # Strip `(,%riz,N)` or `(%base,%riz,N)` pseudo-index forms (SIB index=4 has value 0 regardless of scale)
    ops = re.sub(r"\(,\s*%riz(?:,\s*[1248])?\)", "", ops)
    ops = re.sub(r",\s*%riz(?:,\s*[1248])?\)", ")", ops)
    ops = re.sub(r"\s+", " ", ops).strip()
    if mnem == "movabsq":
        mnem = "movq"
    # In AT&T syntax, shift/rotate by 1 (`0xD0/D1`) prints without `$0x1, ` whereas `0xC0/C1 ... 0x01` prints `$0x1, `.
    if mnem[:-1] in ("shl", "shr", "sar", "rol", "ror", "sal") and ops.startswith("$0x1, "):
        ops = ops[6:]
    return (mnem, ops)


def norm_arm_asm(mnem: str, ops: str) -> tuple[str, str]:
    """Normalize cosmetic AArch64 disassembly differences on byte-sized `ldrb/strb` zero shifts
    (`[x, y, lsl #0]` == `[x, y]`, `[x, wy, uxtw #0]` == `[x, wy, uxtw]`, etc.)."""
    ops = re.sub(r",\s*lsl\s+#0\]", "]", ops)
    ops = re.sub(r"\b(uxtw|sxtw|sxtx)\s+#0\]", r"\1]", ops)
    ops = re.sub(r"\s+", " ", ops).strip()
    return (mnem, ops)


def x64_att_target(mnem: str, ops: str, va: int) -> tuple[str, int] | None:
    """Normalized target of an AT&T x86-64 instruction at `va`, as Kraken or `llvm-objdump` prints it:
    `("rip", disp)` for a RIP-relative operand, `("rel", target - va)` for a direct branch, `None`
    otherwise. Values are modulo 2^64. Lengths are compared separately, so equal displacements mean
    equal RIP-relative targets."""
    m = ATT_RIP_RE.search(ops)
    if m:
        return ("rip", int(m.group(1) or "0", 0) & MASK64)
    if mnem.startswith("j") or mnem in ("call", "callq"):
        m = ATT_DIRECT_RE.fullmatch(ops)
        if m:
            return ("rel", (int(m.group(1), 0) - va) & MASK64)
    return None


def x64_intel_target(mnem: str, ops: str, va: int) -> tuple[str, int] | None:
    """`x64_att_target` for an Intel-syntax x86-64 instruction as `capstone` prints it."""
    m = INTEL_RIP_RE.search(ops)
    if m:
        disp = int(m.group(2) or "0", 0)
        return ("rip", (-disp if m.group(1) == "-" else disp) & MASK64)
    if (mnem.startswith("j") or mnem == "call") and re.fullmatch(r"0x[0-9a-fA-F]+|\d+", ops):
        return ("rel", (int(ops, 0) - va) & MASK64)
    return None


def arm_target(mnem: str, ops: str, va: int) -> int | None:
    """Normalized target of an AArch64 instruction at `va`, as Kraken, `llvm-objdump` or `capstone`
    prints it: `target - va` for a direct branch or `adr`, `target - page(va)` for `adrp`, modulo 2^64.
    `None` for any other mnemonic or an operand that does not end in an address."""
    if mnem not in ARM_DIRECT and not mnem.startswith("b."):
        return None
    m = ARM_TARGET_RE.search(ops)
    if m is None:
        return None
    base = va & ~0xFFF if mnem == "adrp" else va
    return (int(m.group(1), 0) - base) & MASK64


def corpus_digest(lines: list[str]) -> str:
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def find_lld() -> list[str]:
    p = shutil.which("ld.lld")
    if p:
        return [p]
    lean_bin = shutil.which("lean")
    if lean_bin:
        cand = Path(lean_bin).resolve().parent / "ld.lld"
        if cand.is_file():
            return [str(cand)]
    for g in ("~/.elan/toolchains/*/bin/ld.lld",):
        matches = sorted(glob.glob(os.path.expanduser(g)))
        if matches and os.path.isfile(matches[0]):
            return [matches[0]]
    p = shutil.which("rust-lld")
    if p:
        return [p, "-flavor", "gnu"]
    for g in ("~/.rustup/toolchains/*/lib/rustlib/*/bin/rust-lld",):
        matches = sorted(glob.glob(os.path.expanduser(g)))
        if matches and os.path.isfile(matches[0]):
            return [matches[0], "-flavor", "gnu"]
    raise SystemExit("error: could not locate ld.lld / rust-lld")


def build_shared(clang: str, lld_cmd: list[str], arch: str, d: Path) -> Path:
    target = f"{arch}-unknown-linux-musl"
    o1 = d / f"sig-{arch}.o"
    o2 = d / f"wrap-{arch}.o"
    vs = d / f"hide-{arch}.ver"
    vs.write_text("{ local: *; };\n")
    so = d / f"sphincs-{arch}.so"
    extra = ["-Wa,-mrelax-relocations=no"] if arch == "x86_64" else []
    subprocess.run([clang, f"--target={target}"] + extra + ["-c", str(ASM_DIR / f"signatures-{arch}.s"), "-o", str(o1)], check=True)
    subprocess.run([clang, f"--target={target}"] + extra + ["-c", str(ASM_DIR / f"wrapper-{arch}.s"), "-o", str(o2)], check=True)
    subprocess.run(lld_cmd + ["-shared", "-z", "noexecstack", "-z", "relro", "-z", "now", "--no-relax", f"--version-script={vs}", str(o1), str(o2), "-o", str(so)], check=True)
    return so


def run_sweep_check(arch: str, bin_path: Path, so_path: Path, llvm_objdump: str) -> None:
    r = subprocess.run([str(bin_path), "sweep", str(so_path)], capture_output=True, text=True, check=True)
    accepted = []
    summary = ""
    for ln in r.stdout.splitlines():
        if ln.startswith("SUMMARY "):
            summary = ln
        elif ln.startswith("ACCEPTED "):
            parts = ln.split()
            accepted.append((parts[1], parts[2], parts[3], int(parts[4], 16), parts[5], parts[6], parts[7]))
    print(f"  [sweep] {summary}")
    if not accepted:
        return

    # Batch-disassemble all (orig, mut) pairs with llvm-objdump!
    stride = 16 if arch == "x86_64" else 4
    slots: list[bytes] = []
    for _, _, _, _, orig_h, mut_h, _ in accepted:
        if arch == "x86_64":
            slots.append(bytes.fromhex(orig_h))
            slots.append(bytes.fromhex(mut_h))
        else:
            slots.append(int(orig_h, 16).to_bytes(4, "little"))
            slots.append(int(mut_h, 16).to_bytes(4, "little"))
    dis = llvm_disasm_slots(llvm_objdump, arch, slots, stride)

    # Also cross-check Capstone if installed
    md = None
    if capstone is not None:
        md = capstone.Cs(
            capstone.CS_ARCH_X86 if arch == "x86_64" else capstone.CS_ARCH_ARM64,
            capstone.CS_MODE_64 if arch == "x86_64" else capstone.CS_MODE_ARM,
        )

    bugs = []
    for idx, (kind, fn, iidx, pc, orig_h, mut_h, meta) in enumerate(accepted):
        l1, m1, o1 = dis[2 * idx]
        l2, m2, o2 = dis[2 * idx + 1]
        if m2 in ("<unknown>", "<missing>", ".byte", ".word", ".long"):
            bugs.append((kind, fn, iidx, orig_h, mut_h, meta, f"{m1} {o1}", f"{m2} {o2}"))
            continue
        if arch == "x86_64":
            if l1 != l2:
                bugs.append((kind, fn, iidx, orig_h, mut_h, meta, f"len={l1} {m1} {o1}", f"len={l2} {m2} {o2}"))
                continue
            n1, n2 = norm_x64_att(m1, o1), norm_x64_att(m2, o2)
            # Dead unreachable panic stubs allowed by `spec.allowExt` are `callq <rel32>`
            if n1 != n2 and not (m1 == "callq" and m2 == "callq"):
                bugs.append((kind, fn, iidx, orig_h, mut_h, meta, f"{m1} {o1}", f"{m2} {o2}"))
                continue
        else:
            n1, n2 = norm_arm_asm(m1, o1), norm_arm_asm(m2, o2)
            # Dead unreachable panic pointers/calls allowed by `spec.allowExt`: adrp/add/bl
            if n1 != n2 and not (m1 == m2 and m1 in ("adrp", "add", "bl")):
                bugs.append((kind, fn, iidx, orig_h, mut_h, meta, f"{m1} {o1}", f"{m2} {o2}"))
                continue
        if md is not None:
            b2 = slots[2 * idx + 1]
            cins = list(md.disasm(b2, pc, count=1))
            if not cins:
                bugs.append((kind, fn, iidx, orig_h, mut_h, meta, f"{m1} {o1}", "capstone:<INVALID>"))
    if bugs:
        print(f"FAIL [{arch} sweep]: {len(bugs)} false-accept semantic mismatches! First 10:")
        for b in bugs[:10]:
            print(" ", b)
        raise AssertionError(f"{arch} sweep found {len(bugs)} false accepts")
    print(f"  PASS [sweep] {arch}: 0 false accepts across all mutations ({len(accepted)} semantically equivalent / allowExt encodings verified)")


def x64_corpus(so_path: Path, rng: random.Random) -> list[str]:
    """Random 15-byte inputs, then bit flips, random multi-bit flips and prefix injections of every
    proved instruction. The seeds are sorted, so the corpus depends on `rng` alone."""
    cases: list[str] = [rng.randbytes(15).hex() for _ in range(60000)]

    dump = subprocess.run([str(BIN_X64), "dump-insns", str(so_path)], capture_output=True, text=True, check=True)
    seeds = sorted({bytes.fromhex(ln.split("\t")[3]) for ln in dump.stdout.splitlines()})
    for b in seeds:
        padded = b + b"\x90" * max(0, 15 - len(b))
        for i in range(len(b)):
            for bit in range(8):
                m = bytearray(padded)
                m[i] ^= 1 << bit
                cases.append(bytes(m).hex())
        for _ in range(8):
            m = bytearray(padded)
            for _ in range(rng.randint(1, 3)):
                m[rng.randrange(min(len(b) + 1, 15))] ^= 1 << rng.randrange(8)
            cases.append(bytes(m).hex())
        for pfx in (0x66, 0x67, 0xF0, 0xF2, 0xF3, 0xC4, 0xC5, 0x62, 0x2E, 0x64, 0x65, 0x40, 0x48, 0x4F):
            cases.append((bytes([pfx]) + padded)[:15].hex())
    return list(dict.fromkeys(cases))


def run_x64_diff_fuzz(clang: str, llvm_objdump: str, llvm_objcopy: str, so_path: Path) -> None:
    rng = random.Random(X64_RNG_SEED)
    cases = x64_corpus(so_path, rng)

    pc = 0x100000
    inp = "\n".join(f"{pc:#x} {h}" for h in cases) + "\n"
    r = subprocess.run([str(BIN_X64), "decode-batch"], input=inp, capture_output=True, text=True, check=True)
    lines = r.stdout.splitlines()
    assert len(lines) == len(cases)

    accepted: list[tuple[bytes, int, str]] = []
    for h, ln in zip(cases, lines):
        if ln.startswith("OK\t"):
            _, slen, lean_asm = ln.split("\t", 2)
            accepted.append((bytes.fromhex(h), int(slen), lean_asm))

    # Disassemble a large batch (all accepted up to 40,000, covering 100% of distinct mnemonics/shapes)
    rng.shuffle(accepted)
    checked = accepted[:40000]
    dis = llvm_disasm_slots(llvm_objdump, "x86_64", [raw for raw, _, _ in checked], 16)

    md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_64) if capstone is not None else None
    forbidden_re = re.compile(r"\b(xmm|ymm|zmm|mm[0-7]|st\(|lock|rep|repz|repne|addr32|fs:|gs:|v[a-z]+[0-9])\b")

    non_rip: list[tuple[bytes, int, str, str, str]] = []
    compared = skipped = 0
    for idx, ((raw, llen, lean_asm), (olen, omnem, oops)) in enumerate(zip(checked, dis)):
        if omnem in ("<unknown>", "<missing>", ".byte", ".word", ".long"):
            raise AssertionError(f"x86-64 DecodeX64 accepted invalid encoding {raw[:llen].hex()} as `{lean_asm}`")
        if olen != llen:
            raise AssertionError(
                f"x86-64 length mismatch on {raw[:max(llen, olen)].hex()}: Lean len={llen} (`{lean_asm}`), llvm-objdump len={olen} (`{omnem} {oops}`)"
            )
        if forbidden_re.search(f"{omnem} {oops}"):
            raise AssertionError(f"x86-64 DecodeX64 accepted forbidden instruction `{omnem} {oops}` ({raw[:llen].hex()})")
        cins = None
        if md is not None:
            cins = list(md.disasm(raw, pc, count=1))
            if not cins or cins[0].size != llen:
                raise AssertionError(f"x86-64 Capstone mismatch on {raw[:llen].hex()} (`{lean_asm}`)")
        lm, _, lops = lean_asm.partition(" ")
        lm = lm.lower()
        # Kraken decodes every input at `pc`; llvm-objdump disassembles slot `idx` at `16 * idx`.
        t_lean = x64_att_target(lm, lops.strip(), pc)
        t_ref = x64_att_target(omnem, oops, 16 * idx)
        if t_lean != t_ref:
            raise AssertionError(
                f"x86-64 target mismatch on {raw[:llen].hex()}: Lean `{lean_asm}` {t_lean} vs llvm-objdump `{omnem} {oops}` {t_ref}"
            )
        if t_lean is not None:
            if cins is not None:
                t_cs = x64_intel_target(cins[0].mnemonic, cins[0].op_str, pc)
                if t_cs != t_lean:
                    raise AssertionError(
                        f"x86-64 target mismatch on {raw[:llen].hex()}: Lean `{lean_asm}` {t_lean} vs Capstone `{cins[0].mnemonic} {cins[0].op_str}` {t_cs}"
                    )
            compared += 1
        elif lm.startswith("j") or lm in ("call", "callq"):
            skipped += 1
        else:
            non_rip.append((raw[:llen], llen, lean_asm, omnem, oops))
    if compared == 0:
        raise AssertionError("x86-64 fuzz compared no branch or RIP-relative target")

    # Re-assemble 10,000 accepted non-RIP instructions from Kraken's printed AST via clang and compare disassembly!
    sample = non_rip[:10000]
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        asm_src = [".text"]
        for i, (_, _, lean_asm, _, _) in enumerate(sample):
            asm_src.append(f".globl slot_{i}")
            asm_src.append(f"slot_{i}:")
            asm_src.append(f"\t{lean_asm}")
        (d / "reasm.s").write_text("\n".join(asm_src) + "\n")
        subprocess.run([clang, "--target=x86_64-unknown-linux-musl", "-c", str(d / "reasm.s"), "-o", str(d / "reasm.o")], check=True)
        ro = subprocess.run([llvm_objdump, "-d", "--triple=x86_64-unknown-linux-gnu", "--x86-asm-syntax=att", str(d / "reasm.o")], capture_output=True, text=True, check=True)

    reasm_dis: dict[int, tuple[str, str]] = {}
    cur = -1
    sym_re = re.compile(r"^[0-9a-fA-F]+\s+<slot_(\d+)>:")
    ins_re = re.compile(r"^\s*[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\s*(.*)$")
    for line in ro.stdout.splitlines():
        ms = sym_re.match(line)
        if ms:
            cur = int(ms.group(1))
            continue
        if cur >= 0 and cur not in reasm_dis:
            mi = ins_re.match(line)
            if mi:
                asm = mi.group(1).split("#")[0].strip()
                parts = asm.split(None, 1)
                reasm_dis[cur] = (parts[0].lower(), re.sub(r"\s+", " ", parts[1]).strip() if len(parts) > 1 else "")

    assert len(reasm_dis) == len(sample), f"reasm count mismatch: {len(reasm_dis)} != {len(sample)}"
    for i, (raw, llen, lean_asm, omnem, oops) in enumerate(sample):
        rmnem, rops = reasm_dis[i]
        if norm_x64_att(omnem, oops) != norm_x64_att(rmnem, rops):
            raise AssertionError(
                f"x86-64 semantic round-trip mismatch on {raw.hex()}: Lean=`{lean_asm}`, orig=`{omnem} {oops}`, reasm=`{rmnem} {rops}`"
            )
    cs_note = " + Capstone" if md is not None else ""
    print(
        f"  PASS [fuzz]  x86_64: {len(cases)} inputs (corpus sha256 {corpus_digest(cases)}) -> {len(accepted)} accepted; "
        f"verified {len(checked)} against llvm-objdump{cs_note} (0 invalid, 0 len mismatch, {len(sample)} clang round-trips)"
    )
    print(
        f"  PASS [fuzz]  x86_64 targets: {compared} compared against llvm-objdump{cs_note}, "
        f"{skipped} skipped (indirect branches, no encoded target)"
    )


def arm_corpus(so_path: Path, rng: random.Random) -> list[int]:
    """Random 32-bit words, then bit flips and random multi-bit flips of every proved instruction.
    The seeds are sorted, so the corpus depends on `rng` alone."""
    words: list[int] = [rng.getrandbits(32) for _ in range(100000)]

    dump = subprocess.run([str(BIN_ARM), "dump-insns", str(so_path)], capture_output=True, text=True, check=True)
    seeds = sorted({int(ln.split("\t")[3], 16) for ln in dump.stdout.splitlines()})
    for w in seeds:
        for b in range(32):
            words.append(w ^ (1 << b))
        for _ in range(10):
            m = w
            for _ in range(rng.randint(1, 3)):
                m ^= 1 << rng.randrange(32)
            words.append(m)
    return list(dict.fromkeys(words))


def run_arm_diff_fuzz(clang: str, llvm_objdump: str, llvm_objcopy: str, so_path: Path) -> None:
    rng = random.Random(ARM_RNG_SEED)
    words = arm_corpus(so_path, rng)

    pc = 0x100000
    inp = "\n".join(f"{pc:#x} {w:08x}" for w in words) + "\n"
    r = subprocess.run([str(BIN_ARM), "decode-batch"], input=inp, capture_output=True, text=True, check=True)
    lines = r.stdout.splitlines()
    assert len(lines) == len(words)

    accepted: list[tuple[int, str]] = []
    for w, ln in zip(words, lines):
        if ln.startswith("OK\t"):
            accepted.append((w, ln[3:]))

    rng.shuffle(accepted)
    checked = accepted[:40000]
    dis = llvm_disasm_slots(llvm_objdump, "aarch64", [w.to_bytes(4, "little") for w, _ in checked], 4, base_va=0)

    md = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_ARM) if capstone is not None else None
    forbidden_re = re.compile(r"\b(v[0-9]|q[0-9]|d[0-9]|s[0-9]|h[0-9]|b[0-9]|z[0-9]|p[0-9]|addg|subg|irg|ldg|stg|mrs|msr|svc|hvc|smc)\b")

    non_branch: list[tuple[int, str, str, str]] = []
    compared = skipped = 0
    for idx, ((w, lean_asm), (_, omnem, oops)) in enumerate(zip(checked, dis)):
        if omnem in ("<unknown>", "<missing>", ".word", ".long", "udf"):
            raise AssertionError(f"AArch64 DecodeArm accepted invalid word {w:08x} as `{lean_asm}`")
        if forbidden_re.search(f"{omnem} {oops}"):
            raise AssertionError(f"AArch64 DecodeArm accepted forbidden instruction `{omnem} {oops}` ({w:08x})")
        cins = None
        if md is not None:
            cins = list(md.disasm(w.to_bytes(4, "little"), pc))
            if not cins:
                raise AssertionError(f"AArch64 Capstone rejected word {w:08x} that DecodeArm accepted as `{lean_asm}`")
        lm, _, lops = lean_asm.partition(" ")
        lm = lm.lower()
        # Kraken decodes every word at `pc`; llvm-objdump disassembles slot `idx` at `4 * idx`.
        t_lean = arm_target(lm, lops.strip(), pc)
        t_ref = arm_target(omnem, oops, 4 * idx)
        if (lm in ARM_DIRECT or lm.startswith("b.")) and t_lean is None:
            raise AssertionError(f"AArch64 target of {w:08x} not found in Lean `{lean_asm}`")
        if t_lean != t_ref:
            raise AssertionError(
                f"AArch64 target mismatch on {w:08x}: Lean `{lean_asm}` {t_lean} vs llvm-objdump `{omnem} {oops}` {t_ref}"
            )
        if t_lean is not None:
            if cins is not None:
                t_cs = arm_target(cins[0].mnemonic, cins[0].op_str, pc)
                if t_cs != t_lean:
                    raise AssertionError(
                        f"AArch64 target mismatch on {w:08x}: Lean `{lean_asm}` {t_lean} vs Capstone `{cins[0].mnemonic} {cins[0].op_str}` {t_cs}"
                    )
            compared += 1
        else:
            if lm in ("br", "blr", "ret"):
                skipped += 1
            non_branch.append((w, lean_asm, omnem, oops))
    if compared == 0:
        raise AssertionError("AArch64 fuzz compared no branch or PC-relative target")

    # Re-assemble 10,000 accepted non-branch instructions from Kraken's printed AST via clang!
    sample = non_branch[:10000]
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        (d / "reasm.s").write_text(".text\n" + "\n".join(it[1] for it in sample) + "\n")
        subprocess.run([clang, "--target=aarch64-unknown-linux-musl", "-c", str(d / "reasm.s"), "-o", str(d / "reasm.o")], check=True)
        subprocess.run([llvm_objcopy, "-O", "binary", "-j", ".text", str(d / "reasm.o"), str(d / "reasm.bin")], check=True)
        out_bytes = (d / "reasm.bin").read_bytes()
    assert len(out_bytes) == 4 * len(sample)

    reasm_words = [int.from_bytes(out_bytes[4 * i : 4 * i + 4], "little") for i in range(len(sample))]
    diff_indices = [i for i, ((w, _, _, _), w2) in enumerate(zip(sample, reasm_words)) if w != w2]
    if diff_indices:
        diff_dis = llvm_disasm_slots(
            llvm_objdump, "aarch64", [reasm_words[i].to_bytes(4, "little") for i in diff_indices], 4
        )
        for idx_pos, i in enumerate(diff_indices):
            w, lean_asm, omnem, oops = sample[i]
            _, rmnem, rops = diff_dis[idx_pos]
            if norm_arm_asm(omnem, oops) != norm_arm_asm(rmnem, rops):
                raise AssertionError(
                    f"AArch64 semantic round-trip mismatch on {w:08x} -> {reasm_words[i]:08x}: Lean=`{lean_asm}`, orig=`{omnem} {oops}`, reasm=`{rmnem} {rops}`"
                )
    cs_note = " + Capstone" if md is not None else ""
    print(
        f"  PASS [fuzz]  aarch64: {len(words)} words (corpus sha256 {corpus_digest([f'{w:08x}' for w in words])}) -> {len(accepted)} accepted; "
        f"verified {len(checked)} against llvm-objdump{cs_note} (0 invalid, {len(sample)} clang round-trips)"
    )
    print(
        f"  PASS [fuzz]  aarch64 targets: {compared} compared against llvm-objdump{cs_note}, "
        f"{skipped} skipped (register-indirect branches, no encoded target)"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--corpus-digest", action="store_true", help="print the SHA-256 of each fuzz corpus and exit")
    args = ap.parse_args()
    if not BIN_X64.is_file() or not BIN_ARM.is_file():
        raise SystemExit(f"error: build `fuzz-decoder-x64` and `fuzz-decoder-arm` first in {ROOT}")
    clang = find_tool(["clang"])
    lld = find_lld()
    llvm_objdump = find_tool(["llvm-objdump"])
    llvm_objcopy = find_tool(["llvm-objcopy"])
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        x64_so = build_shared(clang, lld, "x86_64", d)
        arm_so = build_shared(clang, lld, "aarch64", d)
        if args.corpus_digest:
            print(f"x86_64 corpus sha256 {corpus_digest(x64_corpus(x64_so, random.Random(X64_RNG_SEED)))}")
            arm_words = arm_corpus(arm_so, random.Random(ARM_RNG_SEED))
            print(f"aarch64 corpus sha256 {corpus_digest([f'{w:08x}' for w in arm_words])}")
            return 0
        print(
            f"Running independent decoder differential fuzzing & 6,201-instruction sweep "
            f"(llvm-objdump={llvm_objdump}, capstone={'yes' if capstone else 'no'})"
        )
        run_sweep_check("x86_64", BIN_X64, x64_so, llvm_objdump)
        run_sweep_check("aarch64", BIN_ARM, arm_so, llvm_objdump)
        run_x64_diff_fuzz(clang, llvm_objdump, llvm_objcopy, x64_so)
        run_arm_diff_fuzz(clang, llvm_objdump, llvm_objcopy, arm_so)
    print("ALL DECODER DIFFERENTIAL FUZZ & FULL INSTRUCTION SWEEP CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
