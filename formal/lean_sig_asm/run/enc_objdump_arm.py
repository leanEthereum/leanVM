#!/usr/bin/env python3
"""Compare the A64 encoding relation `Encodes` with `llvm-objdump` on a static AArch64 ELF.

  python3 -I run/enc_objdump_arm.py ELF CODE_ADDRS [--objdump PATH] [--enc-dump PATH]
      [--encoding PATH] [--report OUT.txt] [--forms OUT.lean]

`ELF` and `CODE_ADDRS` are those of `run/bytes_arm_witness.py`: a static AArch64 link of
`sphincs_verify` and the comma-separated addresses of the nine functions.

For every instruction word of the nine functions the script takes

- from `enc-dump` (`cli/EncDump.lean`): the constructor of `NativeRustcArm.Encoding.Encodes`
  (the form) that relates the word to its instruction, and that instruction with every operand
  written out;
- from `llvm-objdump -d -M no-aliases`: the disassembly of the same word,

and compares the mnemonic and every operand: registers, immediates, shifts, extensions, condition
codes, addressing modes, and branch and `ADR`/`ADRP` targets as absolute addresses. The disassembly
is normalised only in how it is written, by the rules of `normalise` below. `llvm-objdump` is
independent of the Lean development: it is LLVM's decoder, generated from LLVM's own description of
the instruction set.

`enc-dump` takes the instruction from the decoder `decodeArmWord`, not from `Encodes`: a relation
does not compute. So the comparison is of the decoder's reading with `llvm-objdump`'s, and it is
about `Encodes` through two theorems: `decodeArmWord_sound` (the word encodes what the decoder
returns) and `Encodes.det` (it encodes nothing else). It is evidence for `Encodes` on the binary
`enc-dump` was built from, with those theorems.

`llvm-objdump` prints some instructions as an alias even with `no-aliases`: the bitfield aliases
(`lsl`, `lsr`, `asr`, `ubfx`, `bfi`, …), the variable shifts under the names `lsl`, `lsr`, `asr`
and `ror`, and `mov` of an immediate. `normalise` turns each back into the instruction, by the
manual's definition of the alias. `mov` of an immediate does not say whether it is `MOVZ`, `MOVN`
or `ORR`, nor how `MOVZ` and `MOVN` split the value into `imm16` and `hw`: for these words the
script compares the register and the value moved, and the report counts them. With `no-aliases`
`llvm-objdump` prints the index of a register-offset address as shifted by the access size even
when the `S` bit is clear, so the address of a load or store is taken from the disassembly without
`no-aliases`, where loads and stores have no alias.

`--report` writes the result: for each form, how many words of the file have it and one of them
with both readings; the forms of `Encodes` the file does not exercise; every disagreement. The
script exits 1 on a disagreement. `--forms` writes `SphincsAsm/Witness/EncArmForms.lean`: for one
word of each form the file exercises, a theorem that the word encodes an instruction by that
constructor, which the Lean kernel checks from the constructor's hypotheses, without the decoder.
Such a theorem says that the word meets the hypotheses of the constructor, not which instruction it
gives: the disassembly beside it is a comment.

No gate runs this script: it needs `llvm-objdump` and the linked file, and the report in the
repository is one run of it.
"""

import argparse
import os
import hashlib
import re
import struct
import subprocess
import sys

# (short name, instructions): `closedSpec.codeFns`, in order, as in `run/bytes_arm_witness.py`.
FNS = [("verify", 1486), ("memcpy", 19), ("memset", 19), ("keccakF", 228), ("update", 90),
       ("finalize", 101), ("hash", 59), ("wots", 876), ("tree", 92)]


def segments(elf: bytes):
    phoff = struct.unpack_from("<Q", elf, 0x20)[0]
    phentsize, phnum = struct.unpack_from("<HH", elf, 0x36)
    out = []
    for i in range(phnum):
        t, _fl, off, va, _pa, fsz, _msz, _al = struct.unpack_from("<IIQQQQQQ", elf, phoff + i * phentsize)
        if t == 1:
            out.append((va, off, fsz))
    return out


def read(elf: bytes, segs, va: int, n: int) -> bytes:
    for sva, off, fsz in segs:
        if sva <= va and va + n <= sva + fsz:
            return elf[off + va - sva: off + va - sva + n]
    raise SystemExit(f"{va:#x}+{n} is not in the file image of a PT_LOAD segment")


def num(tok: str) -> str:
    """An immediate `#0x1f`, `#-0x10`, `#16` or a bare address `0x2107a0`, in decimal."""
    return str(int(tok.lstrip("#"), 0))


def split_ops(text: str):
    """Operands separated by commas outside brackets."""
    ops, depth, cur = [], 0, ""
    for ch in text:
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
        if ch == "," and depth == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        ops.append(cur.strip())
    return ops


def modifier(tok):
    """A shift or extension `lsl #3`, `uxtw`, `sxtw #2`, or none: kind and amount, written out."""
    if tok is None:
        return "lsl #0"
    parts = tok.split()
    return f"{parts[0]} #{num(parts[1]) if len(parts) > 1 else '0'}"


def mem(tok: str, post=None) -> str:
    """A memory operand `[x1]`, `[x1, #8]`, `[x1, #8]!`, `[x1], #8`, `[x1, x2, lsl #3]`."""
    m = re.fullmatch(r"\[([^\]]*)\](!?)", tok)
    assert m, tok
    inner = [x.strip() for x in m.group(1).split(",")]
    base = inner[0]
    if post is not None:
        return f"[{base}], #{num(post)}"
    if len(inner) == 1:
        return f"[{base}, #0]{m.group(2)}"
    if inner[1].startswith("#"):
        return f"[{base}, #{num(inner[1])}]{m.group(2)}"
    return f"[{base}, {inner[1]}, {modifier(inner[2] if len(inner) > 2 else None)}]"


ADDSUB = {"add", "adds", "sub", "subs"}
LOGICAL = {"and", "orr", "eor", "ands", "bic", "orn", "eon", "bics"}
MOVW = {"movz", "movn", "movk"}
LOADSTORE = {"ldr", "str", "ldrb", "strb", "ldrh", "strh", "ldur", "stur", "ldurb", "sturb", "ldurh", "sturh"}


def normalise(text: str) -> str:
    """The disassembly of one instruction, with every operand written out.

    The rules change how an instruction is written, not what it is:
    - immediates and addresses in decimal; the symbol after a target (`<sym+0x10>`) dropped;
    - `hint #0` is `nop`, and `ret` is `ret x30`;
    - a shift or extension that is not printed is `lsl #0`, and one printed without an amount has
      amount 0: on a register operand of an add, subtract or logical instruction, on a move-wide
      immediate, on an add or subtract immediate, and on the index of a register-offset address;
    - a memory operand without an offset has offset 0.
    """
    text = re.sub(r"\s*<[^>]*>", "", text.strip())
    text = re.sub(r"\s*//.*$", "", text)
    parts = text.split(None, 1)
    mn = parts[0]
    ops = split_ops(parts[1]) if len(parts) > 1 else []
    if mn == "hint" and [num(o) for o in ops] == ["0"]:
        return "nop"
    width = 64 if ops and ops[0].startswith("x") else 32
    zero = "xzr" if width == 64 else "wzr"
    # The variable shifts, under the names of their aliases.
    if mn in ("lsl", "lsr", "asr", "ror") and not ops[2].startswith("#"):
        return f"{mn}v {ops[0]}, {ops[1]}, {ops[2]}"
    # The bitfield aliases (Arm ARM: LSL, LSR, ASR (immediate), UBFX, SBFX, BFXIL, UBFIZ, SBFIZ,
    # BFI, BFC, SXTB, SXTH, SXTW, UXTB, UXTH), as immr and imms of UBFM, SBFM and BFM.
    if mn in ("lsl", "lsr", "asr"):
        sh = int(num(ops[2]))
        immr, imms = ((width - sh) % width, width - 1 - sh) if mn == "lsl" else (sh, width - 1)
        return f"{'sbfm' if mn == 'asr' else 'ubfm'} {ops[0]}, {ops[1]}, #{immr}, #{imms}"
    if mn in ("ubfx", "sbfx", "bfxil"):
        lsb, wd = int(num(ops[2])), int(num(ops[3]))
        base = {"ubfx": "ubfm", "sbfx": "sbfm", "bfxil": "bfm"}[mn]
        return f"{base} {ops[0]}, {ops[1]}, #{lsb}, #{lsb + wd - 1}"
    if mn in ("ubfiz", "sbfiz", "bfi"):
        lsb, wd = int(num(ops[2])), int(num(ops[3]))
        base = {"ubfiz": "ubfm", "sbfiz": "sbfm", "bfi": "bfm"}[mn]
        return f"{base} {ops[0]}, {ops[1]}, #{(width - lsb) % width}, #{wd - 1}"
    if mn == "bfc":
        lsb, wd = int(num(ops[1])), int(num(ops[2]))
        return f"bfm {ops[0]}, {zero}, #{(width - lsb) % width}, #{wd - 1}"
    if mn in ("sxtb", "sxth", "sxtw", "uxtb", "uxth"):
        src = ops[0][0] + ops[1][1:]
        imms = {"b": 7, "h": 15, "w": 31}[mn[3]]
        return f"{'sbfm' if mn[0] == 's' else 'ubfm'} {ops[0]}, {src}, #0, #{imms}"
    # `mov` of an immediate: the register and the value, as an unsigned number of the width.
    if mn == "mov" and ops[1].startswith("#"):
        return f"mov {ops[0]}, #{int(num(ops[1])) % 2 ** width}"
    if mn == "ret":
        return "ret " + (ops[0] if ops else "x30")
    if mn in ("adr", "adrp"):
        return f"{mn} {ops[0]}, {num(ops[1])}"
    if mn in ADDSUB:
        if ops[2].startswith("#"):
            return f"{mn} {ops[0]}, {ops[1]}, #{num(ops[2])}, {modifier(ops[3] if len(ops) > 3 else None)}"
        return f"{mn} {ops[0]}, {ops[1]}, {ops[2]}, {modifier(ops[3] if len(ops) > 3 else None)}"
    if mn in LOGICAL:
        if ops[2].startswith("#"):
            return f"{mn} {ops[0]}, {ops[1]}, #{num(ops[2])}"
        return f"{mn} {ops[0]}, {ops[1]}, {ops[2]}, {modifier(ops[3] if len(ops) > 3 else None)}"
    if mn in MOVW:
        return f"{mn} {ops[0]}, #{num(ops[1])}, {modifier(ops[2] if len(ops) > 2 else None)}"
    if mn in ("b", "bl") or mn.startswith("b."):
        return f"{mn} {num(ops[0])}"
    if mn in ("cbz", "cbnz"):
        return f"{mn} {ops[0]}, {num(ops[1])}"
    if mn in ("tbz", "tbnz"):
        return f"{mn} {ops[0]}, #{num(ops[1])}, {num(ops[2])}"
    if mn in ("ldp", "stp"):
        return f"{mn} {ops[0]}, {ops[1]}, {mem(ops[2], ops[3] if len(ops) > 3 else None)}"
    if mn in LOADSTORE:
        return f"{mn} {ops[0]}, {mem(ops[1], ops[2] if len(ops) > 2 else None)}"
    return f"{mn} " + ", ".join(f"#{num(o)}" if o.startswith("#") else o for o in ops) if ops else mn


def mov_value(asm: str):
    """What `mov` of an immediate says of a `movz`, a `movn` or an `orr` of the zero register: the
    register and the value moved. `None` for any other instruction."""
    mn, rest = asm.split(None, 1)
    ops = split_ops(rest)
    width = 64 if ops[0].startswith("x") else 32
    if mn in ("movz", "movn"):
        v = int(ops[1].lstrip("#")) << int(ops[2].split("#")[1])
        return f"mov {ops[0]}, #{(v if mn == 'movz' else ~v) % 2 ** width}"
    if mn == "orr" and ops[1] in ("xzr", "wzr") and ops[2].startswith("#"):
        return f"mov {ops[0]}, #{int(ops[2].lstrip('#')) % 2 ** width}"
    return None


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("elf")
    ap.add_argument("code_addrs")
    ap.add_argument("--objdump", default="llvm-objdump")
    ap.add_argument("--enc-dump", default=".lake/build/bin/enc-dump")
    ap.add_argument("--encoding", default="../elf/Elf/Arm/Encoding.lean")
    ap.add_argument("--report")
    ap.add_argument("--forms")
    ap.add_argument("--words")
    a = ap.parse_args()

    elf = open(a.elf, "rb").read()
    segs = segments(elf)
    code = [int(x, 0) for x in a.code_addrs.split(",")]
    assert len(code) == len(FNS)

    words = []          # (function, pc, word)
    for (name, n), va in zip(FNS, code):
        b = read(elf, segs, va, 4 * n)
        for k in range(n):
            words.append((name, va + 4 * k, struct.unpack_from("<I", b, 4 * k)[0]))

    # What `Encodes` gives each word.
    r = subprocess.run([a.enc_dump], input="".join(f"{pc} {w}\n" for _, pc, w in words),
                       capture_output=True, text=True)
    enc = {}
    for line in r.stdout.splitlines():
        key, form, params, asm = line.split("|", 3)
        pc, w = map(int, key.split())
        enc[(pc, w)] = (form, params, asm)
    if r.returncode != 0 or len(enc) != len(set((pc, w) for _, pc, w in words)):
        raise SystemExit("enc-dump did not give an instruction for every word")

    # What llvm-objdump gives each word: with `no-aliases`, and for loads and stores without.
    dis = {}
    for opts in (["-M", "no-aliases"], []):
        for (name, n), va in zip(FNS, code):
            out = subprocess.run([a.objdump, "-d", *opts, f"--start-address={va:#x}",
                                  f"--stop-address={va + 4 * n:#x}", a.elf],
                                 capture_output=True, text=True, check=True).stdout
            for line in out.splitlines():
                m = re.match(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)$", line)
                if not m:
                    continue
                text = re.sub(r"\s+", " ", re.sub(r"//.*$", "", m.group(3))).strip()
                if opts or text.split()[0] in LOADSTORE | {"ldp", "stp"}:
                    dis[int(m.group(1), 16)] = (int(m.group(2), 16), text)

    spec = open(a.encoding).read()
    all_forms = re.findall(r"^  \| (\w+)", spec[spec.index("inductive Encodes"):], re.M)
    by_form = {}
    bad = []
    by_value = 0        # words that llvm-objdump prints as `mov` of an immediate
    for name, pc, w in words:
        form, params, asm = enc[(pc, w)]
        if pc not in dis or dis[pc][0] != w:
            bad.append(f"{pc:#x} {w:#010x}: llvm-objdump has no instruction for this word")
            continue
        text = dis[pc][1]
        try:
            want = normalise(text)
        except Exception as e:      # an operand the rules do not know
            want = f"<{type(e).__name__}: {text}>"
        have = asm
        if want.startswith("mov "):
            have = mov_value(asm) or asm
            by_value += 1
        if form not in all_forms:
            bad.append(f"{pc:#x} {w:#010x}: enc-dump names no constructor of Encodes: {asm}")
        elif want != have:
            bad.append(f"{pc:#x} {w:#010x} {form}: Encodes `{asm}`, llvm-objdump `{text}` (`{want}`)")
        by_form.setdefault(form, []).append((name, pc, w, params, asm, text))

    version = subprocess.run([a.objdump, "--version"], capture_output=True, text=True).stdout
    version = next((l.strip() for l in version.splitlines() if "version" in l), "?")
    lines = [
        "The A64 encoding relation `Encodes` against llvm-objdump (run/enc_objdump_arm.py)",
        "The instruction compared is the one `decodeArmWord` returns (`enc-dump`): by "
        "`decodeArmWord_sound` and `Encodes.det` it is the one the word encodes.",
        f"ELF sha256 {hashlib.sha256(elf).hexdigest()}, {len(elf)} bytes",
        f"llvm-objdump: {version}",
        f"instruction words compared: {len(words)}, in {len(FNS)} functions "
        f"({', '.join(f'{n} {c}' for n, c in FNS)})",
        f"forms of Encodes: {len(all_forms)}; exercised by the file: "
        f"{sum(1 for f in all_forms if f in by_form)}; disagreements: {len(bad)}",
        f"words compared by register and value only (`mov` of an immediate): {by_value}",
        "",
        "Forms exercised (form, words, first word: address, word, Encodes, llvm-objdump):",
    ]
    for f in all_forms:
        if f in by_form:
            _, pc, w, _, asm, text = by_form[f][0]
            lines.append(f"  {f:<12} {len(by_form[f]):>5}  {pc:#x} {w:#010x}  `{asm}`  `{text}`")
    lines += ["", "Forms not exercised by the file:"]
    missing = [f for f in all_forms if f not in by_form]
    for k in range(0, len(missing), 10):
        lines.append("  " + " ".join(missing[k:k + 10]))
    lines += ["", "Disagreements:"] + ([f"  {b}" for b in bad] or ["  none"])
    report = "\n".join(lines) + "\n"
    if a.report:
        open(a.report, "w").write(report)
    else:
        sys.stdout.write(report)

    if a.forms:
        with open(a.forms, "w") as f:
            f.write(FORMS_HEAD)
            for form in all_forms:
                if form not in by_form:
                    continue
                _, pc, w, params, _, text = by_form[form][0]
                f.write(f"/-- `{text}`, at {pc:#x}. -/\n"
                        f"theorem {form}_word : ∃ i, Encodes {pc:#x} {w:#010x} i :=\n"
                        f"  ⟨_, by apply Encodes.{form}{' ' + params if params else ''} <;> enc_check⟩\n\n")
            f.write("end SphincsAsm.Witness.EncArmForms\n\nend\n")
            for form in all_forms:
                if form in by_form:
                    name = f"SphincsAsm.Witness.EncArmForms.{form}_word"
                    f.write(f"\n/-- info: '{name}' depends on axioms: [propext] -/\n"
                            f"#guard_msgs in\n#print axioms {name}\n")
    if a.words:
        write_words(a.words, words, enc)
    sys.exit(1 if bad else 0)


# The Lean names of each function's bytes and program, in the order of `FNS`.
LEAN = [("verifyBytes", "Sphincs.SphincsVerify.code"), ("memcpyBytes", "Common.Memcpy.code"),
        ("memsetBytes", "Common.Memset.code"), ("keccakFBytes", "Common.KeccakF.code"),
        ("updateBytes", "Common.Update.code"), ("finalizeBytes", "Common.Finalize.code"),
        ("hashBytes", "Common.Hash.code"), ("wotsBytes", "Sphincs.WotsLeaf.code"),
        ("treeBytes", "Sphincs.TreeFold.code")]
CHUNK = 64


def write_words(out: str, words, enc) -> None:
    """`SphincsAsm/Witness/EncArmWords/F<n>P<m>.lean`: every word against its constructor."""
    os.makedirs(out, exist_ok=True)
    pins = []
    for n, ((name, count), (bytes_, prog)) in enumerate(zip(FNS, LEAN)):
        mine = [(pc, w) for f, pc, w in words if f == name]
        assert len(mine) == count
        for m in range(0, count, CHUNK):
            part = mine[m:m + CHUNK]
            thm = f"{name}_words{m // CHUNK}"
            with open(os.path.join(out, f"F{n}P{m // CHUNK}.lean"), "w") as f:
                f.write(WORDS_HEAD.format(n=n, prog=prog, lo=m, hi=m + len(part) - 1))
                for k, (pc, w) in enumerate(part, m):
                    form, params, _ = enc[(pc, w)]
                    f.write(f"set_option maxRecDepth 100000 in\n"
                            f"theorem {name}_w{k} : WordOk {bytes_} {prog} {k} {pc:#x} {w:#010x} := by\n"
                            f"  word_ok (apply Encodes.{form}{' ' + params if params else ''})\n\n")
                f.write(f"/-- Words {m} to {m + len(part) - 1}. -/\ntheorem {thm} :\n")
                for k, (pc, w) in enumerate(part, m):
                    sep = " ∧" if k < m + len(part) - 1 else " :="
                    f.write(f"    WordOk {bytes_} {prog} {k} {pc:#x} {w:#010x}{sep}\n")
                names = [f"{name}_w{k}" for k in range(m, m + len(part))]
                body = ("⟨" + ", ".join(names) + "⟩") if len(names) > 1 else names[0]
                lines, cur = [], " "
                for tok in body.split(" "):
                    if len(cur) + len(tok) + 1 > 100:
                        lines.append(cur)
                        cur = "   "
                    cur += " " + tok
                f.write("\n".join(lines + [cur]) + "\n")
                full = f"SphincsAsm.Witness.EncArmWords.{thm}"
                f.write(f"\nend SphincsAsm.Witness.EncArmWords\n\nend\n\n"
                        f"/-- info: '{full}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
                        f"#guard_msgs in\n#print axioms {full}\n")


WORDS_HEAD = """module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F{n}Bytes

/-!
# Words {lo} to {hi} of `{prog}` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

"""


FORMS_HEAD = """module

public import Elf.Arm.Encoding

/-!
# One word of each form of `Encodes` that the linked file uses

Written by `run/enc_objdump_arm.py`. For each constructor of `NativeRustcArm.Encoding.Encodes` that
an instruction word of the nine functions of the linked file has, one such word, with its address
and the disassembly `llvm-objdump` gives it, and a theorem that the word encodes an instruction by
that constructor. The Lean kernel checks the constructor's hypotheses on the word (`decide`); the
decoder `decodeArmWord` is not used, and this file does not import it. Each theorem depends on
`propext` only.
-/

public section

namespace SphincsAsm.Witness.EncArmForms

open NativeRustcArm.Encoding

/-- A hypothesis of a constructor of `Encodes` on a literal word: decided by evaluation, with the
value of a logical immediate read off the fourth part of `LogicalImm`. -/
local macro "enc_check" : tactic =>
  `(tactic| first | decide | exact ⟨by decide, by decide, by decide, rfl⟩)

"""

if __name__ == "__main__":
    main()
