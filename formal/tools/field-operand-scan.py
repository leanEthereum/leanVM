#!/usr/bin/env python3
"""Check that each `asm!` of `crates/field/src/x86_64.rs`, `x8.rs`, `x4.rs` and `aarch64.rs` binds the registers its
fragment's Lean contract names.

  python3 -I tools/field-operand-scan.py REPO_DIR

The scan reads the files in a narrow form and fails on anything outside it, rather than parse Rust or Lean.
It reads each through `escape-scan.py`'s `read_lean`, with no newline translation, and fails on its hits.

In `x86_64.rs`, `x8.rs` and `x4.rs`, line comments stripped: no block comment, string escape, raw string, character
literal or `mod`; every string literal holds only letters, digits, `_`, `.` and `/`; `asm` is named only by
`use core::arch::asm;` and by `asm!(...)` calls; no `include!`, `global_asm!` or `naked_asm!`; every `cfg` is a
`#[cfg(...)]` on a `macro_rules!` named `*_fragment`, written with braces before the first `asm!`, that expands to exactly one
`include_str!` of a fragment; every `use` is `USES`, with no glob and no `as`, and the intrinsic the spill table is
built with is one of them, so no item of the crate stands in for it. In `x86_64.rs`, `pair` and `spill` are `PAIR` and `SPILL_FN`, `SPILL` is read only by
`spill`, and `spill` is named only by its definition and `spill()` operands. In `x8.rs`, no `SPILL`; `spill` is named
only by `USE_SPILL` and by `spill8`, which is `SPILL8_FN` and named only by its definition and `spill8()` operands;
`x4.rs` alike with `spill4` and `SPILL4_FN` (`WIDE`).
`aarch64.rs` follows the same form with `USES_ARM`, `vdupq_n_u64` for the intrinsic, `v` registers, `OPTIONS_ARM` and
fragments of `asm/aarch64`; it holds no spill table, and `pair`, `single`, `splat` and `modulus` are `PAIR_ARM`,
`SINGLE`, `SPLAT` and `MODULUS_FN`, `modulus`
named only by its definition and `modulus()` operands, which stand for the contract's `modulus` as `spill()` does for
`spill`.

Each `asm!` has for templates one or more fragments (`include_str!` or such a macro, a macro named twice
expanding alike), for operands only `in`, `inout` and `out` of a named `xmm` or `zmm` register, and ends with
`OPTIONS`. Fragments in turn are one program of `Code`, a join `a ++ b ++ ..` of ingested programs, with one
contract. A fragment that reads the `K` inverse's tables instead ends with `OPTIONS_TABLE`, binds `&raw const POWERS`
to one general register and writes others by `out(..) _`; `POWERS` is imported from the crate's root and named only
by those operands, and `lib.rs` declares it once, an immutable `static` of `powers.bin`'s bytes. Its contract
reads the tables only as `Powers s.dmem` of that register, and its frame is `KeepsGprs gprs writes`, `Theorems`
citing a literal list of general registers for `gprs`. A kernel that reads memory through slices (`MEMORY`) also ends
with `OPTIONS_TABLE`, and binds each slice's address or length to a general register by `inout(..) expr => _`; its
function's head, from `fn` to the `asm!`, the expression each register takes and its contract are held verbatim
(`PINNED`), read once by a person against each other, and only such a contract runs with `RunsHere`.

In the Lean files, comments stripped (they nest): every column-0 line matches `statement_lines` or `code_lines`,
so no notation, helper or continuation hides a name; no name is declared twice; every write list is one literal
`[.mmN, ...]`; every name `Theorems` cites is found; a contract names registers only as `xmm s .mmN`, `ymm s .mmN` or
`zmm s .mmN` in its hypotheses and alike with `s'` in its postcondition, which ends with `Keeps writes s s'`; no word of `LEAN_WORDS`
(a notation, a `let`, an option) rebinds a name; the helpers are exactly `HELPERS`; a contract is
`∀ [Host] (..) (s : MachineData), hypotheses → Runs code s fun s' ↦ .. ∧ Keeps writes s s'`, its binders of type
`E`, `K`, `Fin 4 → E`, `Fin 8 → E`, `Fin 4 → K`, `Fin 8 → K`, `BitVec 128`, `BitVec 256`, `BitVec 512` or
`Fin 4 → BitVec 128`, with
none of
`CONTRACT_WORDS`; every line of `Code/X64.lean` matches `CODE_LINES`. `Statement/Arm.lean` and `Code/Arm.lean` follow
the same form with `ARM_HELPERS`, `vreg s .VN` and `List VReg`, and `Statement/Common.lean` holds only
`COMMON_HELPERS`. The other sources of `crates/field/src`, subfolders included, hold no macro, `asm`, `include!`,
`#[path]`, `macro_use` or `extern crate`, which would reach the three files, and its manifest names no dependency
`core`.

For each `asm!` and each fragment it inlines, `Bridge/FieldAsm/Code/X64.lean` names the fragment's program and
`Theorems` its contract and write list. Fails, listing each hit, on a break of the form above and on:

* a register the `asm!` writes (`inout`, `out`) that is not in the write list, or one of the list it does not
  write: rustc would keep a live value in a register the fragment overwrites;
* a register the `asm!` reads (`in`, `inout`) that the contract does not take at the same width, or the reverse;
* a register an `out` or `inout` binds to a value that the postcondition does not name at the same width, or the
  reverse: the Rust would read a result from another register;
* a register the contract takes as `spill` (`spill8`) that the `asm!` does not bind to `spill()` (`spill8()`), or
  the reverse;
* a general register the `asm!` writes that is not in the contract's list, or the reverse, and a register bound to
  `&raw const POWERS` that the contract does not read the tables from, or the reverse;
* a fragment with no contract or two, or a contract whose fragment no `asm!` inlines;
* a spill table `SPILL` that differs from the contract's `spill`.
* a `POWERS` other than `powers.bin`'s bytes on an 8-byte boundary (`POWERS_FROM`, `TABLE_DECL`), the file that
  `Code.powers` reads, exactly as `POWERS_CODE_DEF` through `INGEST_WORDS_PATH`.

It compares registers, not which Rust expression takes which one: two values swapped between registers the contract
names pass it, and the batched kernels' property tests in `primitives` catch them.
"""

import importlib.util
import itertools
import os
import re
import sys

_spec = importlib.util.spec_from_file_location(
    "escape_scan", os.path.join(os.path.dirname(os.path.abspath(__file__)), "escape-scan.py"))
_escape_scan = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_escape_scan)
read_lean = _escape_scan.read_lean

RUST = "crates/field/src/x86_64.rs"
RUST8 = "crates/field/src/x8.rs"
RUST4 = "crates/field/src/x4.rs"
RUST_ARM = "crates/field/src/aarch64.rs"
CODE = "formal/Bridge/FieldAsm/Code/X64.lean"
STATEMENT = "formal/Bridge/FieldAsm/Statement/X64.lean"
CODE_ARM = "formal/Bridge/FieldAsm/Code/Arm.lean"
STATEMENT_ARM = "formal/Bridge/FieldAsm/Statement/Arm.lean"
COMMON = "formal/Bridge/FieldAsm/Statement/Common.lean"

OPTIONS = "options(att_syntax, pure, nomem, nostack, preserves_flags)"
FRAGMENT = re.compile(r'include_str!\("\.\./asm/x86_64/(\w+)\.s"\)')
PAIR = r"fn pair\(lo: u64, hi: u64\) -> __m128i \{\s*unsafe \{ _mm_set_epi64x\(hi as i64, lo as i64\) \}\s*\}"
SPILL_FN = r"fn spill\(\) -> __m128i \{\s*pair\(SPILL as u64, \(SPILL >> 64\) as u64\)\s*\}"
SPILL8_FN = r"fn spill8\(\) -> __m512i \{\s*unsafe \{ _mm512_broadcast_i32x4\(spill\(\)\) \}\s*\}"
SPILL4_FN = r"fn spill4\(\) -> __m256i \{\s*unsafe \{ _mm256_broadcastsi128_si256\(spill\(\)\) \}\s*\}"
USE_SPILL = "use crate::x86_64::spill;"
# The vector files, `x8.rs` and `x4.rs`: each one's spill table function, its form and the intrinsic it builds it with.
WIDE = {"x8": ("spill8", SPILL8_FN, "_mm512_broadcast_i32x4"), "x4": ("spill4", SPILL4_FN, "_mm256_broadcastsi128_si256")}
# The form of every `use`, and the intrinsic each file must import by name from `core::arch::x86_64`.
USES = r"use (core::arch::asm|core::arch::x86_64::\{\w+(, \w+)*\}|crate(::\w+)*(::\{\w+(, \w+)*\})?);"
OPERAND = re.compile(r'(in|inout|out)\("([xyz]mm)(\d+)"\)\s+(\S.*)', re.S)
# A fragment that reads the inverse's tables: its options, its general registers and what they bind.
OPTIONS_TABLE = "options(att_syntax, pure, readonly, nostack)"
GPR = re.compile(r'(in|out)\("(r[a-z0-9]+)"\)\s+(\S.*)', re.S)
TABLE = "&raw const POWERS"
# The kernels that read memory through slices, each read once by a person against its contract: the head of the
# function from `fn` to the `asm!`, its types and its length check by paths no item of the crate can shadow, the
# expression each general register takes, and the contract, which the scan holds verbatim, whitespace collapsed.
MEMORY_GPR = re.compile(r'inout\("(r[a-z0-9]+)"\)\s+(\S.*?)\s+=>\s+_', re.S)
DOT_BASE = (
    r"fn dot_base\(w: &\[\[::core::primitive::u64; 24\]\], k: &\[\[::core::primitive::u64; 8\]\]\) -> Unreduced \{"
    r"\s*::core::assert_eq!\(w\.len\(\), k\.len\(\)\);"
    r"\s*let \(c0, c1, c2\): \(__m128i, __m128i, __m128i\);\s*unsafe \{\s*",
    {"rdi": "w.as_ptr()", "rsi": "k.as_ptr()", "rdx": "w.len()"},
    "DotBase",
)
MEMORY = {"dot_base_avx512": DOT_BASE, "dot_base_avx2": DOT_BASE}
PINNED = {
    "DotBase": "def DotBase (code : Program) (gprs : List Reg64) (writes : List RegMm) : Prop := ∀ [Host] (n : Nat)"
    " (w : Nat → Fin 8 → E) (k : Nat → Fin 8 → K) (s : MachineData), (s.regs.get64 .rdx).toNat = n → (∀ b < n,"
    " ∀ r : Fin 3, Holds s.dmem (s.regs.get64 .rdi + BitVec.ofNat 64 (192 * b + 64 * r.val)) (weightRow (w b) r)) →"
    " (∀ b < n, Holds s.dmem (s.regs.get64 .rsi + BitVec.ofNat 64 (64 * b)) (plane (k b))) → RunsHere code s fun s' ↦"
    " xmm s' .mm0 = dotBase E.c0 w k n ∧ xmm s' .mm1 = dotBase E.c1 w k n ∧ xmm s' .mm2 = dotBase E.c2 w k n ∧"
    " KeepsGprs gprs writes s s'",
}
# The tables' one declaration, in `lib.rs`: `powers.bin`'s bytes, which `Code.powers` reads, on an 8-byte boundary.
LIB = "crates/field/src/lib.rs"
POWERS_DECL = r"^static POWERS: Table = "
POWERS_FROM = 'static POWERS: Table = Table(*include_bytes!("../powers.bin"));'
TABLE_DECL = "#[repr(C, align(8))] struct Table([u8; 6144]);"
# The Lean side of the same file: `Code.powers` reads it, by the one `field_words` path.
POWERS_CODE = "formal/Bridge/FieldAsm/Code/Powers.lean"
POWERS_CODE_DEF = 'def powers : List Nat := field_words "powers"'
INGEST_WORDS = "formal/Bridge/FieldAsm/IngestWords.lean"
INGEST_WORDS_PATH = (
    'let bytes ← IO.FS.readBinFile (code / ".." / ".." / ".." / ".." / "crates" / "field" / s!"{name.getString}.bin")'
)
# The value an operand binds to a spill table, and the width it binds it at.
SPILLS = {"spill()": "xmm", "spill4()": "ymm", "spill8()": "zmm"}
# The same for AArch64, whose fragments read the modulus `0x1B` in both doublewords instead of a spill table.
OPTIONS_ARM = "options(pure, nomem, nostack, preserves_flags)"
FRAGMENT_ARM = re.compile(r'include_str!\("\.\./asm/aarch64/(\w+)\.s"\)')
PAIR_ARM = (
    r"fn pair\(lo: u64, hi: u64\) -> uint64x2_t \{\s*unsafe \{ vcombine_u64\(vcreate_u64\(lo\), vcreate_u64\(hi\)\) \}\s*\}"
)
SINGLE = r"fn single\(a: u64\) -> uint64x2_t \{\s*pair\(a, 0\)\s*\}"
SPLAT = r"fn splat\(a: u64\) -> uint64x2_t \{\s*unsafe \{ vdupq_n_u64\(a\) \}\s*\}"
MODULUS_FN = r"fn modulus\(\) -> uint64x2_t \{\s*splat\(0x1B\)\s*\}"
USES_ARM = r"use (core::arch::asm|core::arch::aarch64::\{\w+(, \w+)*\}|crate(::\w+)*(::\{\w+(, \w+)*\})?);"
OPERAND_ARM = re.compile(r'(in|inout|out)\("(v)(\d+)"\)\s+(\S.*)', re.S)
SPILLS_ARM = {"modulus()": "v"}
OPTIONS_TABLE_ARM = "options(pure, readonly, nostack, preserves_flags)"
GPR_ARM = re.compile(r'(in|out)\("(x\d+)"\)\s+(\S.*)', re.S)


# `read_lean`'s hits on the files read: a character the compilers and the scan can read differently.
READ_HITS: set[str] = set()


def read(repo: str, rel: str) -> str:
    """The text of `rel`, read by `escape-scan.py`'s `read_lean` with no newline translation, its hits kept."""
    text, hits = read_lean(os.path.join(repo, rel), "rustc" if rel.endswith(".rs") else "Lean")
    READ_HITS.update(h.replace(os.path.join(repo, ""), "", 1) for h in hits)
    return text


def strip_line_comments(text: str) -> str:
    """`text` without its `//` comments, outside strings, each of which ends on its line."""
    lines = []
    for line in text.split("\n"):
        quoted = False
        for i, c in enumerate(line):
            quoted ^= c == '"'
            if not quoted and line.startswith("//", i):
                line = line[:i]
                break
        lines.append(line)
    return "\n".join(lines)


def balanced(text: str, start: int) -> int:
    """The index past the bracket that closes the one at `start`."""
    depth = 0
    for i in range(start, len(text)):
        depth += text[i] in "([{"
        depth -= text[i] in ")]}"
        if depth == 0:
            return i + 1
    return len(text)


def arguments(body: str) -> list[str]:
    """`body` split at its top-level commas, without empty items: its strings hold no comma."""
    items, depth, cur = [], 0, ""
    for c in body:
        depth += c in "([{"
        depth -= c in ")]}"
        if c == "," and depth == 0:
            items.append(cur.strip())
            cur = ""
        else:
            cur += c
    return [i for i in items + [cur.strip()] if i]


def rust_form(raw: str, text: str, wide: str | None, arm: bool = False) -> list[str]:
    """The breaks of the narrow form: `raw` the file, `text` without its line comments, `wide` the key of `WIDE` for
    `x8.rs` and `x4.rs`, `arm` for `aarch64.rs`."""
    hits = []
    if "/*" in text:
        hits.append("a block comment, which nests in Rust")
    for bad, what in (("\\", "an escape"), ("'", "a character literal"), ("r#", "a raw string")):
        if bad in text:
            hits.append(f"{what} (`{bad}`)")
    if text.count('"') % 2:
        hits.append("an unmatched `\"`")
    for s in re.findall(r'"([^"]*)"', text):
        if not re.fullmatch(r"[\w./]*", s):
            hits.append(f'a string literal outside `[\\w./]*`: "{s}"')
    text = re.sub(r'"[^"]*"', '""', text)
    if len(re.findall(r"\basm\b", text)) != len(re.findall(r"\basm!\(", text)) + 1 or not re.search(
        r"^use core::arch::asm;$", text, re.M
    ):
        hits.append("`asm` named other than by `use core::arch::asm;` and `asm!(` calls")
    for bad in ("include!", "global_asm", "naked_asm"):
        if bad in text:
            hits.append(f"`{bad}`")
    if len(re.findall(r"\bcfg", text)) != len(re.findall(r"#\[cfg\([^\]]*\)\]\s*macro_rules!", text)):
        hits.append("a `cfg` that is not a `#[cfg(...)]` on a `macro_rules!`")
    if len(re.findall(r"\bmacro_rules!", text)) != len(re.findall(r"\bmacro_rules!\s+\w+\s*\{", text)):
        hits.append("a `macro_rules!` not written with braces")
    if re.search(r"\bmod\b", text):
        hits.append("a `mod`, in which a macro would scope")
    uses = re.findall(r"^use [^;]*;", text, re.M)
    if len(uses) != len(re.findall(r"\buse\b", text)):
        hits.append("a `use` that is not one line at column 0")
    if arm:
        hits += [f"a `use` outside `{USES_ARM}`: `{u}`" for u in uses if not re.fullmatch(USES_ARM, u)]
        if not any(re.fullmatch(r"use core::arch::aarch64::\{.*\bvdupq_n_u64\b.*\};", u) for u in uses):
            hits.append("`vdupq_n_u64` not imported by name from `core::arch::aarch64`")
        if re.search(r"\b(SPILL|spill|spill4|spill8)\b", text):
            hits.append("a spill table, which only `x86_64.rs`, `x8.rs` and `x4.rs` hold")
        for name, body in (("pair", PAIR_ARM), ("single", SINGLE), ("splat", SPLAT), ("modulus", MODULUS_FN)):
            if len(re.findall(rf"\bfn {name}\b", text)) != 1 or not re.search(body, text):
                hits.append(f"`fn {name}` not exactly once, as `{body}`")
        if len(re.findall(r"\bmodulus\b", text)) != len(re.findall(r"\bmodulus\(\)( => _)?,", text)) + 1:
            hits.append("`modulus` named other than by its definition and `modulus()` operands")
        hits += powers_form(uses, text)
        return hits
    hits += [f"a `use` outside `{USES}`: `{u}`" for u in uses if not re.fullmatch(USES, u)]
    if wide and re.search(r"\bPOWERS\b", text):
        hits.append("a `POWERS`, which only `x86_64.rs` and `aarch64.rs` read")
    intrinsic = WIDE[wide][2] if wide else "_mm_set_epi64x"
    if not any(re.fullmatch(r"use core::arch::x86_64::\{.*\b" + intrinsic + r"\b.*\};", u) for u in uses):
        hits.append(f"`{intrinsic}` not imported by name from `core::arch::x86_64`")
    if wide:
        name, body, _ = WIDE[wide]
        if re.search(r"\bSPILL\b", text):
            hits.append("a `SPILL`, which only `x86_64.rs` holds")
        for other in WIDE:
            if other != wide and re.search(rf"\b{WIDE[other][0]}\b", text):
                hits.append(f"a `{WIDE[other][0]}`, which only `{other}.rs` holds")
        if len(re.findall(rf"\bfn {name}\b", text)) != 1 or not re.search(body, text):
            hits.append(f"`fn {name}` not exactly once, as `{body}`")
        if len(re.findall(r"^" + re.escape(USE_SPILL) + "$", text, re.M)) != 1 or len(re.findall(r"\bspill\b", text)) != 2:
            hits.append(f"`spill` named other than by `{USE_SPILL}` and `{name}`")
        if len(re.findall(rf"\b{name}\b", text)) != len(re.findall(rf"\b{name}\(\),", text)) + 1:
            hits.append(f"`{name}` named other than by its definition and `{name}()` operands")
        return hits
    if len(re.findall(r"\bSPILL\s*:", text)) != 1 or len(re.findall(r"\bSPILL\b", text)) != 3:
        hits.append("not exactly one `SPILL`, read only by `spill`")
    for name, body in (("pair", PAIR), ("spill", SPILL_FN)):
        if len(re.findall(rf"\bfn {name}\b", text)) != 1 or not re.search(body, text):
            hits.append(f"`fn {name}` not exactly once, as `{body}`")
    if len(re.findall(r"\bspill\b", text)) != len(re.findall(r"\bspill\(\),", text)) + 1:
        hits.append("`spill` named other than by its definition and `spill()` operands")
    for name, _, _ in WIDE.values():
        if re.search(rf"\b{name}\b", text):
            hits.append(f"a `{name}`, which only a vector file holds")
    return hits + powers_form(uses, text)


def powers_form(uses: list[str], text: str) -> list[str]:
    """The breaks of `POWERS`'s form: imported by name from the crate's root, named only by `&raw const POWERS`
    operands."""
    hits = []
    if not any(re.fullmatch(r"use crate::\{.*\bPOWERS\b.*\};", u) for u in uses):
        hits.append("`POWERS` not imported by name from the crate's root")
    if len(re.findall(r"\bPOWERS\b", text)) != len(re.findall(r"&raw const POWERS,", text)) + 1:
        hits.append("`POWERS` named other than by its `use` and `&raw const POWERS` operands")
    return hits


Reg = tuple[str, int]
Block = tuple[str, set[tuple[str, ...]], set[Reg], set[int], set[Reg], set[Reg], set[str], set[str], dict[str, str], str]


def rust_bindings(
    raw: str, wide: str | None = None, arm: bool = False
) -> tuple[list[Block], list[str], str | None]:
    """Each `asm!`'s function, fragments, read, written, spill and result registers, written general registers and
    those bound to the tables; the form's breaks; the spill table. With `arm`, the modulus stands for the spill
    table."""
    text = strip_line_comments(raw)
    hits = rust_form(raw, text, wide, arm)
    fragment_re, operand_re, options, spill_values, folder, table_options, gpr_re = (
        (FRAGMENT_ARM, OPERAND_ARM, OPTIONS_ARM, SPILLS_ARM, "asm/aarch64", OPTIONS_TABLE_ARM, GPR_ARM) if arm
        else (FRAGMENT, OPERAND, OPTIONS, SPILLS, "asm/x86_64", OPTIONS_TABLE, GPR)
    )
    # Each macro's fragments, each with the `cfg` that selects it: a feature and whether it is on.
    macros: dict[str, dict[str, tuple[str, bool]]] = {}
    first_asm = min((m.start() for m in re.finditer(r"\basm!\(", text)), default=len(text))
    for m in re.finditer(r"\bmacro_rules!\s+(\w+)\s*\{", text):
        if not m.group(1).endswith("_fragment") or m.start() > first_asm:
            hits.append(f"macro `{m.group(1)}` is not named `*_fragment` or comes after an `asm!`")
        body = text[m.end() : balanced(text, m.end() - 1) - 1]
        rule = re.fullmatch(r"\s*\(\)\s*=>\s*\{\s*(.*?)\s*\};?\s*", body, re.S)
        frag = rule and fragment_re.fullmatch(rule.group(1))
        cfg = re.search(r"#\[cfg\(([^\]]*)\)\]\s*\Z", text[: m.start()])
        neg = cfg and re.fullmatch(r"not\((.*)\)", cfg.group(1))
        when = (neg.group(1), False) if neg else (cfg.group(1), True) if cfg else ("", True)
        if frag:
            macros.setdefault(m.group(1), {})[frag.group(1)] = when
        else:
            hits.append(f"macro `{m.group(1)}` does not expand to exactly one fragment of `{folder}`")
    blocks = []
    for m in re.finditer(r"\basm!\(", text):
        fns = list(re.finditer(r"\bfn\s+(\w+)", text[: m.start()]))
        fn = fns[-1].group(1) if fns else "?"
        head = text[fns[-1].start() : m.start()] if fns else ""
        args = arguments(text[m.end() : balanced(text, m.end() - 1) - 1])
        count = next((i for i, x in enumerate(args) if re.match(r"(in|out|inout|options)\(", x)), len(args))
        templates, operands = args[:count] or [""], args[count:]
        # Each template's fragments; a macro named twice expands alike, under one `cfg`.
        parts, names = [], []
        for template in templates:
            frag = fragment_re.fullmatch(template)
            macro = re.fullmatch(r"(\w+)!\(\)", template)
            if frag:
                parts.append({frag.group(1)})
                names.append(None)
            elif macro and macros.get(macro.group(1)):
                parts.append(set(macros[macro.group(1)]))
                names.append(macro.group(1))
            else:
                hits.append(f"`{fn}`'s `asm!` template is not one fragment of `{folder}`: `{template}`")
                parts.append(set())
                names.append(None)
        # The fragments one build inlines: each `cfg` feature on or off throughout.
        frags: set[tuple[str, ...]] = set()
        for choice in itertools.product(*(sorted(p) for p in parts)):
            on: dict[str, bool] = {}
            whens = [macros[n][c] for n, c in zip(names, choice) if n is not None]
            if all(on.setdefault(f, v) == v for f, v in whens):
                frags.add(tuple(choice))
        reads_table = operands[-1:] == [table_options] and (not wide or any(MEMORY_GPR.fullmatch(o) for o in operands))
        if operands[-1:] == [options] or reads_table:
            operands = operands[:-1]
        else:
            hits.append(f"`{fn}`'s `asm!` does not end with `{options}`")
        reads, writes, spills, results, gprs, tables = set(), set(), set(), set(), set(), set()
        memory: dict[str, str] = {}
        for op in operands:
            o = operand_re.fullmatch(op)
            g = gpr_re.fullmatch(op)
            mem = None if arm else MEMORY_GPR.fullmatch(op)
            if mem:
                memory[mem.group(1)] = mem.group(2)
                gprs.add(mem.group(1))
                continue
            if g and g.group(1) == "in" and g.group(3) == TABLE:
                tables.add(g.group(2))
                continue
            if g and g.group(1) == "out" and g.group(3) == "_":
                gprs.add(g.group(2))
                continue
            if o is None:
                hits.append(f"`{fn}`'s `asm!` has an operand that is not `in`, `inout` or `out` of a named register: `{op}`")
                continue
            kind, width, r, value = o.group(1), o.group(2), int(o.group(3)), o.group(4)
            if kind in ("in", "inout"):
                reads.add((width, r))
            if kind in ("inout", "out"):
                writes.add(r)
                if value.rpartition("=>")[2].strip() != "_":
                    results.add((width, r))
            if value.partition("=>")[0].strip() in spill_values:
                spills.add((width, r))
                if spill_values[value.partition("=>")[0].strip()] != width:
                    hits.append(f"`{fn}`'s `asm!` binds `{value}` to a {width} register")
        if reads_table != bool(tables or memory):
            hits.append(f"`{fn}`'s `asm!` reads memory, by `{TABLE}` or slices, but not with `{table_options}`, or the reverse")
        # x86's `KeepsGprs` frees the flags, so a written general register drops `preserves_flags`.
        if gprs and not arm and not reads_table:
            hits.append(f"`{fn}`'s `asm!` writes a general register but not with `{table_options}`")
        blocks.append((fn, frags, reads, writes, spills, results, gprs, tables, memory, head))
    spill = re.search(r"const SPILL: u128 = (0x[0-9a-f_]+);", text)
    return blocks, hits, spill and spill.group(1).replace("_", "")


Contracts = dict[tuple[str, ...], tuple[str, set[Reg], set[Reg], set[int], set[Reg], set[str], set[str]]]

# The helpers' whole declarations, whitespace collapsed: the contracts read registers and frames through them.
# `Statement/Common.lean` holds those of `K` elements, each architecture's statement those of its registers.
COMMON_HELPERS = {
    "low": "def low (v : BitVec 128) : BitVec 64 := v.setWidth 64",
    "bits": "def bits (a : K) : BitVec 64 := a.lane.toBitVec",
    "pair": "def pair (lo hi : K) : BitVec 128 := bits hi ++ bits lo",
    "clmulK": "def clmulK (a b : K) : BitVec 128 := (K.clmul 64 a.lane 0 b.lane 0 0).1.toBitVec"
    " ++ (K.clmul 64 a.lane 0 b.lane 0 0).2.toBitVec",
    "reduceK": "def reduceK (v : BitVec 128) : K := ⟨K.reduce (.ofBitVec (v.extractLsb' 64 64))"
    " (.ofBitVec (v.setWidth 64))⟩",
    "unreducedE": "def unreducedE (k : Fin 3) (x y : E) : BitVec 128 := match k with"
    " | 0 => clmulK x.c0 y.c0 ^^^ clmulK x.c1 y.c2 ^^^ clmulK x.c2 y.c1"
    " | 1 => clmulK x.c0 y.c1 ^^^ clmulK x.c1 y.c0 ^^^ clmulK x.c1 y.c2 ^^^ clmulK x.c2 y.c1 ^^^ clmulK x.c2 y.c2"
    " | 2 => clmulK x.c0 y.c2 ^^^ clmulK x.c1 y.c1 ^^^ clmulK x.c2 y.c0 ^^^ clmulK x.c2 y.c2",
    "Powers": "def Powers (m : Mem 64) (base : BitVec 64) : Prop := ∀ w < Code.powers.length,"
    " Mem.loadInt m (base + BitVec.ofNat 64 (8 * w)) 8 = some (Code.powers.getD w 0 : Int)",
}
HELPERS = {
    "xmm": "def xmm (s : MachineData) (r : RegMm) : BitVec 128 := s.zmms.get (.xmm r)",
    "ymm": "def ymm (s : MachineData) (r : RegMm) : BitVec 256 := s.zmms.get (.ymm r)",
    "zmm": "def zmm (s : MachineData) (r : RegMm) : BitVec 512 := s.zmms.get (.zmm r)",
    "plane": "def plane (f : Fin 8 → K) : BitVec 512 := bits (f 7) ++ bits (f 6) ++ bits (f 5) ++ bits (f 4)"
    " ++ bits (f 3) ++ bits (f 2) ++ bits (f 1) ++ bits (f 0)",
    "mul8": "def mul8 {α : Type} [Mul α] (x y : Fin 8 → α) (i : Fin 8) : α := x i * y i",
    "spill8": "def spill8 : BitVec 512 := spill ++ spill ++ spill ++ spill",
    "zip8": "def zip8 {α β γ : Type} (f : α → β → γ) (x : Fin 8 → α) (y : Fin 8 → β) (i : Fin 8) : γ := f (x i) (y i)",
    "evens": "def evens (f : Fin 8 → BitVec 128) : BitVec 512 := f 6 ++ f 4 ++ f 2 ++ f 0",
    "odds": "def odds (f : Fin 8 → BitVec 128) : BitVec 512 := f 7 ++ f 5 ++ f 3 ++ f 1",
    "blockSum": "def blockSum (v : BitVec 512) : BitVec 128 := v.extractLsb' 384 128 ^^^ v.extractLsb' 256 128"
    " ^^^ v.extractLsb' 128 128 ^^^ v.extractLsb' 0 128",
    "reduce8": "def reduce8 (e o : BitVec 512) (i : Fin 8) : K := reduceK ((if i.val % 2 = 0 then e else o).extractLsb'"
    " (128 * (i.val / 2)) 128)",
    "spill": "def spill : BitVec 128 := 0x{hex}#128",
    "Keeps": "def Keeps (writes : List RegMm) (s s' : MachineData) : Prop := s'.regs = s.regs ∧ s'.status = s.status"
    " ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧ ∀ r ∉ writes, s'.zmms.get512 r = s.zmms.get512 r",
    "KeepsGprs": "def KeepsGprs (gprs : List Reg64) (writes : List RegMm) (s s' : MachineData) : Prop :="
    " (∀ r ∉ gprs, s'.regs.get64 r = s.regs.get64 r) ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧"
    " ∀ r ∉ writes, s'.zmms.get512 r = s.zmms.get512 r",
    "Runs": "def Runs [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :="
    " code.wp Q (fun _ _ => False) s",
    "lows": "def lows (v : BitVec 512) : BitVec 256 := v.extractLsb' 384 64 ++ v.extractLsb' 256 64"
    " ++ v.extractLsb' 128 64 ++ v.extractLsb' 0 64",
    "quad": "def quad (f : Fin 4 → K) : BitVec 256 := bits (f 3) ++ bits (f 2) ++ bits (f 1) ++ bits (f 0)",
    "blocks4": "def blocks4 (f : Fin 4 → BitVec 128) : BitVec 512 := f 3 ++ f 2 ++ f 1 ++ f 0",
    "mul4": "def mul4 {α : Type} [Mul α] (x y : Fin 4 → α) (i : Fin 4) : α := x i * y i",
    "zip4": "def zip4 {α β γ : Type} (f : α → β → γ) (x : Fin 4 → α) (y : Fin 4 → β) (i : Fin 4) : γ := f (x i) (y i)",
    "pair01": "def pair01 (e : E) : BitVec 128 := pair e.c0 e.c1",
    "evens4": "def evens4 (f : Fin 4 → BitVec 128) : BitVec 256 := f 2 ++ f 0",
    "odds4": "def odds4 (f : Fin 4 → BitVec 128) : BitVec 256 := f 3 ++ f 1",
    "blockSum2": "def blockSum2 (v : BitVec 256) : BitVec 128 := v.extractLsb' 128 128 ^^^ v.extractLsb' 0 128",
    "reduce4": "def reduce4 (e o : BitVec 256) (i : Fin 4) : K := reduceK ((if i.val % 2 = 0 then e else o).extractLsb'"
    " (128 * (i.val / 2)) 128)",
    "lows2": "def lows2 (v : BitVec 256) : BitVec 128 := v.extractLsb' 128 64 ++ v.extractLsb' 0 64",
    "spill4": "def spill4 : BitVec 256 := spill ++ spill",
    "relabel": "def relabel (ρ : Label → Label) : Directive → Directive | .label l => .label (ρ l)"
    " | .instr (.regular a w (.jcc cc l)) => .instr (.regular a w (.jcc cc (ρ l))) | d => d",
    "RunsHere": "def RunsHere [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :="
    " ∀ (ρ : Label → Label) k, (code.map (relabel ρ)).IsInfixAt Host.prog k →"
    " (∀ i l, code[i]? = some (.label l) → label (ρ l) = Host.addrOf (k + i)) →"
    " Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + code.length) ∧ Q st.data) ⟨s, Host.addrOf k⟩",
    "Holds": "def Holds (m : Mem 64) (a : BitVec 64) (v : BitVec 512) : Prop := Mem.loadInt m a 64 = some (v.toNat : Int)",
    "weightRow": "def weightRow (w : Fin 8 → E) : Fin 3 → BitVec 512 | 0 => evens fun i => pair (w i).c0 (w i).c1"
    " | 1 => odds fun i => pair (w i).c0 (w i).c1 | 2 => plane fun i => (w i).c2",
    "blockDot": "def blockDot (f : E → K) (w : Fin 8 → E) (k : Fin 8 → K) : BitVec 128 := clmulK (f (w 0)) (k 0)"
    " ^^^ clmulK (f (w 1)) (k 1) ^^^ clmulK (f (w 2)) (k 2) ^^^ clmulK (f (w 3)) (k 3) ^^^ clmulK (f (w 4)) (k 4)"
    " ^^^ clmulK (f (w 5)) (k 5) ^^^ clmulK (f (w 6)) (k 6) ^^^ clmulK (f (w 7)) (k 7)",
    "dotBase": "def dotBase (f : E → K) (w : Nat → Fin 8 → E) (k : Nat → Fin 8 → K) : Nat → BitVec 128 | 0 => 0"
    " | n + 1 => dotBase f w k n ^^^ blockDot f (w n) (k n)",
}
ARM_HELPERS = {
    "vreg": "def vreg (s : MachineData) (r : VReg) : BitVec 128 := s.vregs.get r",
    "modulus": "def modulus : BitVec 128 := 0x1B#64 ++ 0x1B#64",
    "Keeps": "def Keeps (writes : List VReg) (s s' : MachineData) : Prop := s'.regs = s.regs ∧ s'.status = s.status"
    " ∧ s'.dmem = s.dmem ∧ ∀ r ∉ writes, s'.vregs.get r = s.vregs.get r",
    "KeepsGprs": "def KeepsGprs (gprs : List XReg) (writes : List VReg) (s s' : MachineData) : Prop :="
    " (∀ r ∉ gprs, s'.regs.getXReg r = s.regs.getXReg r) ∧ s'.regs.SP = s.regs.SP ∧ s'.status = s.status ∧"
    " s'.dmem = s.dmem ∧"
    " ∀ r ∉ writes, s'.vregs.get r = s.vregs.get r",
    "Runs": "def Runs [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :="
    " ∀ k, code.IsInfixAt Host.prog k → Eventually (step1 Host.exe)"
    " (fun st => st.pc = Host.addrOf (k + code.length) ∧ Q st.data) ⟨s, Host.addrOf k⟩",
}


def statement_lines(namespace: str, helpers: dict[str, str], regs: str, gprs: str = "") -> tuple[str, ...]:
    """The column-0 lines a statement may hold, comments stripped: `regs` and `gprs` the types of its write lists."""
    return (
        rf"def \w+ \(code : Program\) \(gprs : List {gprs}\) \(writes : List {regs}\) : Prop :=",
        rf"abbrev \w+ : List {gprs} := \[.*",
        r"module",
        r"public import [\w.]+",
        r"@\[expose\] public section",
        rf"(namespace|end) {re.escape(namespace)}",
        r"open [\w. ]+",
        r"def (" + "|".join(helpers) + ") .*",
        rf"def \w+ \(code : Program\) \(writes : List {regs}\) : Prop :=",
        rf"abbrev \w+ : List {regs} := \[.*",
        r"structure Theorems : Prop where",
    )


COMMON_LINES = statement_lines("FieldAsm.Statement", COMMON_HELPERS, "RegMm", "Reg64")[2:8]
# What a contract may not hold: it is `∀ .., hypotheses → Runs code s fun s' ↦ .. ∧ Keeps writes s s'`.
CONTRACT_WORDS = r"∨|¬|↔|∃|\bFalse\b|\bTrue\b|\bif\b|\bmatch\b|\bhave\b|\bshow\b|\bby\b|\bfun\b|∀|λ"


def code_lines(namespace: str, ingest: str) -> tuple[str, ...]:
    """The lines a `Code` module may hold."""
    return (
        r"module",
        r"(public|meta) import [\w.]+",
        r"@\[expose\] public section",
        rf"(namespace|end) {re.escape(namespace)}",
        r"end",
        rf'def \w+ : Program := {ingest} "\w+"',
        r"def \w+ : Program := \w+( \+\+ \w+)+",
        r"def \w+ : Program :=",
        r"\w+( \+\+ \w+)*( \+\+)?",
    )


CODE_LINES = code_lines("FieldAsm.Code.X64", "field_x64")


def strip_lean(text: str) -> str:
    """`text` without its comments, which nest, and with its strings kept."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        elif text[i] == '"':
            j = text.index('"', i + 1) + 1 if '"' in text[i + 1 :] else len(text)
            out.append(text[i:j])
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


# Words that rebind a name or change how the files parse, anywhere outside comments and strings.
LEAN_WORDS = (
    r"\b(notation|infixl?|infixr|prefix|postfix|macro|macro_rules|syntax|elab|local|scoped|set_option|attribute"
    r"|instance|let|in|export)\b"
)


def lean_form(text: str, allowed: tuple[str, ...], helpers: dict[str, str], code: bool = False) -> list[str]:
    """The column-0 lines of `text` outside `allowed`, the words of `LEAN_WORDS`, the helpers that differ from
    `helpers`, and the names declared twice; with `code`, every line, not only those at column 0."""
    bare = re.sub(r'"[^"]*"', '""', text)
    hits = [f"`{w}`, which can rebind a name" for w in sorted(set(re.findall(LEAN_WORDS, bare)))]
    hits += [f"a line outside the form the scan reads: `{line}`" for line in re.findall(r"^\S.*", text, re.M)
            if not any(re.fullmatch(a, line.rstrip()) for a in allowed)]
    if code:
        hits += [f"a line outside the form the scan reads: `{line.strip()}`" for line in text.split("\n")
                 if line.strip() and not any(re.fullmatch(a, line.strip()) for a in allowed)]
    if helpers:
        for block in re.findall(r"^(def (?:" + "|".join(helpers) + r") .*?)(?=\n\S|\Z)", text, re.S | re.M):
            name = block.split()[1]
            pattern = re.escape(helpers[name]).replace(re.escape("{hex}"), "[0-9a-f]+")
            if not re.fullmatch(pattern, " ".join(block.split())):
                hits.append(f"helper `{name}` is not exactly `{helpers[name]}`")
    names = re.findall(r"^(?:def|abbrev) (\w+)", text, re.M)
    hits += [f"`{n}` is declared twice" for n in sorted({n for n in names if names.count(n) > 1})]
    return hits


# What each architecture's Lean files look like to the scan.
LEAN_ARCH = {
    False: {
        "code": CODE, "namespace": "FieldAsm.Statement.X64", "code_ns": "X64", "ingest": "field_x64",
        "regs": "RegMm", "helpers": HELPERS, "item": r"\.mm(\d+)", "name": r"\bmm\d+",
        "read": r"\b([xyz]mm) s \.mm(\d+)", "result": r"\b([xyz]mm) s' \.mm(\d+)",
        "spills": ((r"\bxmm s \.mm(\d+) = spill\b", "xmm"), (r"\bymm s \.mm(\d+) = spill4\b", "ymm"),
                   (r"\bzmm s \.mm(\d+) = spill8\b", "zmm")),
        "forms": "`xmm s .mmN`, `ymm s .mmN` or `zmm s .mmN`", "list": "[.mmN, ...]",
        "gprs": "Reg64", "gpr": r"\.(r[a-z0-9]+)", "table": r"\bPowers s\.dmem \(s\.regs\.get64 \.(r[a-z0-9]+)\)",
    },
    True: {
        "code": CODE_ARM, "namespace": "FieldAsm.Statement.Arm", "code_ns": "Arm", "ingest": "field_arm",
        "regs": "VReg", "helpers": ARM_HELPERS, "item": r"\.V(\d+)", "name": r"\bV\d+",
        "read": r"\b(vreg) s \.V(\d+)", "result": r"\b(vreg) s' \.V(\d+)",
        "spills": ((r"\bvreg s \.V(\d+) = modulus\b", "v"),),
        "forms": "`vreg s .VN`", "list": "[.VN, ...]",
        "gprs": "XReg", "gpr": r"\.(X\d+)", "table": r"\bPowers s\.dmem \(s\.regs\.getXReg \.(X\d+)\)\.toBitVec",
    },
}
# The width a Lean register read stands for in the Rust.
WIDTH = {"xmm": "xmm", "ymm": "ymm", "zmm": "zmm", "vreg": "v"}


def lean_contracts(code: str, statement: str, arm: bool = False) -> tuple[Contracts, list[str], str | None]:
    """Each fragment's contract, input, spill and written registers; the form's breaks; the spill table."""
    a = LEAN_ARCH[arm]
    code, statement = strip_lean(code), strip_lean(statement)
    lines = statement_lines(a["namespace"], a["helpers"], a["regs"], a["gprs"])
    hits = lean_form(statement, lines, a["helpers"])
    hits += [f"{a['code']}: {h}" for h in lean_form(code, code_lines(f"FieldAsm.Code.{a['code_ns']}", a["ingest"]), {}, True)]
    fragments = re.findall(a["ingest"] + r' "(\w+)"', code)
    hits += [f"{a['code']}: `{f}` has two programs" for f in sorted({f for f in fragments if fragments.count(f) > 1})]
    if re.findall(r"^namespace\s+(\S+)", statement, re.M) != [a["namespace"]]:
        hits.append(f"not exactly one namespace, `{a['namespace']}`")
    programs = {d: (f,) for d, f in re.findall(r"^def (\w+) : Program := " + a["ingest"] + r' "(\w+)"$', code, re.M)}
    for d, body in re.findall(r"^def (\w+) : Program :=\s+(\w+(?:\s+\+\+\s+\w+)+)\s*?$", code, re.M):
        parts = body.split()[::2]
        if any(p not in programs or len(programs[p]) != 1 for p in parts):
            hits.append(f"{a['code']}: `{d}` joins a name that is no `{a['ingest']}` program")
            continue
        programs[d] = sum((programs[p] for p in parts), ())
    if len(re.findall(r"^def \w+ : Program :=", code, re.M)) != len(programs):
        hits.append(f"{a['code']}: a program in another form than one `{a['ingest']}` or a join of them")
    contracts_in: dict[str, tuple[set[Reg], set[Reg], set[Reg], bool, set[str]]] = {}
    contract_re = (
        r"^def (\w+) \(code : Program\)( \(gprs : List " + a["gprs"] + r"\))? \(writes : List " + a["regs"]
        + r"\) : Prop :=(.*?)Runs(?:Here)? code(.*?)(?=\n\S|\Z)"
    )
    for name, has_gprs, body, post in re.findall(contract_re, statement, re.S | re.M):
        whole = re.search(r"^(def " + name + r" .*?)(?=\n\S|\Z)", statement, re.S | re.M)
        pinned = name in PINNED and whole is not None and " ".join(whole.group(1).split()) == PINNED[name]
        if name in PINNED and not pinned:
            hits.append(f"`{name}` is not exactly `{PINNED[name]}`")
        if pinned or name in PINNED:
            if name in contracts_in:
                hits.append(f"`{name}` is defined twice")
            outs = {(WIDTH[w], int(r)) for w, r in re.findall(a["result"], post)}
            contracts_in[name] = (set(), set(), outs, True, set())
            continue
        if "RunsHere" in body + post or re.search(r"\bRunsHere code\b", whole.group(1) if whole else ""):
            hits.append(f"`{name}` runs with `RunsHere` but is not pinned")
        head, _, hyps = body.partition(",")
        lead = re.fullmatch(
            r"\s*∀ \[Host\] (\(\w+( \w+)* : ((Fin [48] → )?[EK]|(Fin 4 → )?BitVec (128|256|512))\) )*\(s : MachineData\)", head
        )
        fun = re.fullmatch(r"\s*s fun s' ↦(.*)", post, re.S)
        if not lead or not fun or re.search(CONTRACT_WORDS, hyps + (fun.group(1) if fun else post)):
            hits.append(f"`{name}` is not `∀ [Host] (..) (s : MachineData), .. → Runs code s fun s' ↦ ..`")
        if len(re.findall(a["name"], body)) != len(re.findall(a["read"], body)):
            hits.append(f"`{name}` names a register outside the form {a['forms']}")
        frame = r"KeepsGprs gprs writes" if has_gprs else r"Keeps writes"
        if not re.search(rf"∧\s+{frame} s s'\s*\Z", post) or len(re.findall(a["name"], post)) != len(
            re.findall(a["result"], post)
        ) or re.search(r"\bregs\b|\bdmem\b|\bPowers\b", post):
            hits.append(f"`{name}`'s postcondition does not end with `{frame} s s'` or names another register")
        tables = set(re.findall(a["table"], body))
        if len(re.findall(r"\bregs\b|\bdmem\b|\bPowers\b", body)) != 3 * len(re.findall(a["table"], body)):
            hits.append(f"`{name}` reads memory or a general register other than by `{a['table']}`")
        if name in contracts_in:
            hits.append(f"`{name}` is defined twice")
        ins = {(WIDTH[w], int(r)) for w, r in re.findall(a["read"], body)}
        spills = {(w, int(r)) for pattern, w in a["spills"] for r in re.findall(pattern, body)}
        outs = {(WIDTH[w], int(r)) for w, r in re.findall(a["result"], post)}
        contracts_in[name] = (ins, spills, outs, bool(has_gprs), {t.lower() for t in tables})
    lists: dict[str, set[int]] = {}
    item = a["item"].replace("(", "").replace(")", "")
    for m in re.finditer(r"^abbrev (\w+) : List " + a["regs"] + r" := \[([^\]]*)\]", statement, re.M):
        rest = statement[m.end() :]
        tail = rest[: re.search(r"^\S", rest, re.M).start()] if re.search(r"^\S", rest, re.M) else rest
        if not re.fullmatch(rf"\s*{item}(\s*,\s*{item})*\s*", m.group(2)) or tail.strip():
            hits.append(f"`{m.group(1)}` is not one literal `{a['list']}` standing alone")
        if m.group(1) in lists:
            hits.append(f"`{m.group(1)}` is defined twice")
        lists[m.group(1)] = {int(r) for r in re.findall(a["item"], m.group(2))}
    if len(re.findall(r"List " + a["regs"] + r" :=", statement)) != len(lists):
        hits.append(f"a write list in another form than `abbrev NAME : List {a['regs']} := [...]`")
    gpr_lists: dict[str, set[str]] = {}
    gpr_item = a["gpr"].replace("(", "").replace(")", "")
    for m in re.finditer(r"^abbrev (\w+) : List " + a["gprs"] + r" := \[([^\]]*)\]", statement, re.M):
        rest = statement[m.end() :]
        tail = rest[: re.search(r"^\S", rest, re.M).start()] if re.search(r"^\S", rest, re.M) else rest
        if not re.fullmatch(rf"\s*{gpr_item}(\s*,\s*{gpr_item})*\s*", m.group(2)) or tail.strip():
            hits.append(f"`{m.group(1)}` is not one literal list of general registers standing alone")
        if m.group(1) in gpr_lists or m.group(1) in lists:
            hits.append(f"`{m.group(1)}` is defined twice")
        gpr_lists[m.group(1)] = {r.lower() for r in re.findall(a["gpr"], m.group(2))}
    if len(re.findall(r"List " + a["gprs"] + r" :=", statement)) != len(gpr_lists):
        hits.append(f"a write list in another form than `abbrev NAME : List {a['gprs']} := [...]`")
    theorems = re.search(r"^structure Theorems : Prop where\n(.*?)(?=^\S)", statement, re.S | re.M)
    body = theorems.group(1) if theorems else ""
    if not theorems:
        hits.append("no `structure Theorems : Prop where`")
    contracts: Contracts = {}
    prefix = f"Code.{a['code_ns']}"
    for line in body.split("\n"):
        if not line.strip():
            continue
        field = re.fullmatch(r"\s+\w+ : (\w+) " + re.escape(prefix) + r"\.(\w+)( \w+)? (\w+)\s*", line)
        if field is None:
            hits.append(f"a field of `Theorems` in another form than `f : Contract {prefix}.program writes`: `{line}`")
            continue
        contract, program, gprs, writes = field.groups()
        gprs = gprs and gprs.strip()
        fragment = programs.get(program)
        for name, table in ((contract, contracts_in), (writes, lists)) + (((gprs, gpr_lists),) if gprs else ()):
            if name not in table:
                hits.append(f"`Theorems` cites `{name}`, which the scan does not find in its form")
        if contract in contracts_in and contracts_in[contract][3] != bool(gprs):
            hits.append(f"`Theorems` gives `{contract}` a list of general registers it does not take, or the reverse")
        if fragment is None:
            hits.append(f"`Theorems` cites `{prefix}.{program}`, which is no `{a['ingest']}` program")
        elif fragment in contracts:
            hits.append(f"`Theorems` gives {shown(fragment)} two contracts")
        if fragment is None or contract not in contracts_in or writes not in lists or (gprs and gprs not in gpr_lists):
            continue
        ins, spills, outs, _, tables = contracts_in[contract]
        contracts[fragment] = (contract, ins, spills, lists[writes], outs, gpr_lists[gprs] if gprs else set(), tables)
    spill = re.search(r"^def spill : BitVec 128 := (0x[0-9a-f]+)#128$", statement, re.M)
    return contracts, hits, spill and spill.group(1)


def regs(rs: set[int] | set[Reg], prefix: str = "mm") -> str:
    return ", ".join(r if isinstance(r, str) else f"{prefix}{r}" if isinstance(r, int) else f"{r[0]}{r[1]}"
                     for r in sorted(rs)) or "none"


def shown(frag: tuple[str, ...]) -> str:
    """A fragment, or the fragments a program joins, as the hits name them."""
    return " then ".join(f"`{f}.s`" for f in frag)


def other_sources(repo: str) -> list[str]:
    """The breaks in `crates/field/src`'s other sources, subfolders included: a macro there can reach the three files."""
    hits = []
    src = os.path.join(repo, os.path.dirname(RUST))
    for rel in sorted(os.path.relpath(os.path.join(d, n), repo) for d, _, ns in os.walk(src) for n in ns):
        if rel in (RUST, RUST8, RUST4, RUST_ARM) or not rel.endswith(".rs"):
            continue
        text = re.sub(r'"[^"]*"', '""', strip_line_comments(read(repo, rel)))
        words = r"\b(?:macro_rules|asm|global_asm|naked_asm|include)!|#\[path\b|\bmacro_use\b|\bextern crate\b|/\*"
        for word in sorted(set(re.findall(words, text))):
            hits.append(f"{rel}: `{word}`, which the `asm!` files would see or which hides code")
    manifest = "crates/field/Cargo.toml"
    if re.search(r"^\s*core\s*[=.]|package\s*=\s*\"core\"", read(repo, manifest), re.M):
        hits.append(f"{manifest}: a dependency named `core`, which `::core` paths would reach")
    return hits


def bindings(
    blocks: list[tuple[str, tuple]], contracts: Contracts, statement: str, constant: str, prefix: str
) -> list[str]:
    """Each `asm!` of `blocks`, by file, against the contracts of `statement`: `constant` the value bound to a spill
    table or the modulus, `prefix` the register names."""
    hits, used = [], set()
    for rel, (fn, frags, reads, writes, spills, results, gprs, tables, memory, head) in blocks:
        for frag in sorted(frags):
            used.add(frag)
            if frag not in contracts:
                hits.append(f"{rel}: `{fn}` inlines {shown(frag)}, which `Theorems` gives no contract")
                continue
            contract, ins, spill_ins, outs, posts, gpr_outs, table_ins = contracts[frag]
            spec = MEMORY.get(frag[0]) if len(frag) == 1 else None
            if (memory or contract in PINNED or spec) and (
                spec is None or contract != spec[2] or memory != spec[1] or not re.fullmatch(spec[0], head)
            ):
                hits.append(
                    f"{rel}: `{fn}` reads slices for {shown(frag)} other than as its pinned head, arguments and "
                    f"contract, or with no such pin"
                )
            checks = (("written", writes, outs), ("read", reads, ins), (f"bound to {constant}", spills, spill_ins),
                      ("result", results, posts), ("written general registers", gprs, gpr_outs),
                      (f"bound to {TABLE}", tables, table_ins))
            for what, rust, lean in checks:
                if rust != lean:
                    hits.append(
                        f"{rel}: `{fn}` binds as {what} {regs(rust, prefix)} for {shown(frag)}, "
                        f"where `{contract}` has {regs(lean, prefix)}"
                    )
    for frag in sorted(set(contracts) - used):
        hits.append(f"{statement}: {shown(frag)} has a contract but no `asm!` inlines it")
    return hits


def scan(repo: str) -> list[str]:
    blocks, rust_form_hits, rust_spill = rust_bindings(read(repo, RUST))
    blocks8, rust8_form_hits, _ = rust_bindings(read(repo, RUST8), wide="x8")
    blocks4, rust4_form_hits, _ = rust_bindings(read(repo, RUST4), wide="x4")
    blocks_arm, arm_form_hits, _ = rust_bindings(read(repo, RUST_ARM), arm=True)
    contracts, lean_form_hits, lean_spill = lean_contracts(read(repo, CODE), read(repo, STATEMENT))
    contracts_arm, arm_lean_hits, _ = lean_contracts(read(repo, CODE_ARM), read(repo, STATEMENT_ARM), arm=True)
    hits = other_sources(repo) + [f"{RUST}: {hit}" for hit in rust_form_hits]
    hits += [f"{RUST8}: {hit}" for hit in rust8_form_hits]
    hits += [f"{RUST4}: {hit}" for hit in rust4_form_hits]
    hits += [f"{RUST_ARM}: {hit}" for hit in arm_form_hits]
    hits += [hit if hit.startswith(CODE) else f"{STATEMENT}: {hit}" for hit in lean_form_hits]
    hits += [hit if hit.startswith(CODE_ARM) else f"{STATEMENT_ARM}: {hit}" for hit in arm_lean_hits]
    hits += [f"{COMMON}: {hit}" for hit in lean_form(strip_lean(read(repo, COMMON)), COMMON_LINES, COMMON_HELPERS)]
    if re.findall(r"^namespace\s+(\S+)", strip_lean(read(repo, COMMON)), re.M) != ["FieldAsm.Statement"]:
        hits.append(f"{COMMON}: not exactly one namespace, `FieldAsm.Statement`")
    for rel, found in ((RUST, blocks), (RUST_ARM, blocks_arm)):
        if not found:
            hits.append(f"{rel}: no `asm!` found")
    hits += bindings(
        [(RUST, b) for b in blocks] + [(RUST8, b) for b in blocks8] + [(RUST4, b) for b in blocks4],
        contracts, STATEMENT, "spill()", "mm",
    )
    hits += bindings([(RUST_ARM, b) for b in blocks_arm], contracts_arm, STATEMENT_ARM, "modulus()", "v")
    lib = re.sub(r'"[^"]*"', '""', strip_line_comments(read(repo, LIB)))
    if len(re.findall(POWERS_DECL, lib, re.M)) != 1 or len(re.findall(r"\bPOWERS\s*:", lib)) != 1:
        hits.append(f"{LIB}: not exactly one `POWERS`, an immutable `static` `Table`")
    raw = " ".join(strip_line_comments(read(repo, LIB)).split())
    if re.search(r"\]\s*static POWERS\b", raw):
        hits.append(f"{LIB}: an attribute on `POWERS`, which can move or rename it")
    if raw.count(POWERS_FROM) != 1 or raw.count(TABLE_DECL) != 1 or len(re.findall(r"\bTable\b", raw)) != 3:
        hits.append(f"{LIB}: `POWERS` not exactly `POWERS_FROM`, or `Table` not `TABLE_DECL` and named only there")
    code = strip_lean(read(repo, POWERS_CODE))
    if code.count(POWERS_CODE_DEF) != 1 or len(re.findall(r"\bfield_words\b|^\s*def\b", code, re.M)) != 2:
        hits.append(f"{POWERS_CODE}: not exactly one `def`, `POWERS_CODE_DEF`")
    ingest = read(repo, INGEST_WORDS)
    if ingest.count(INGEST_WORDS_PATH) != 1 or ingest.count("readBinFile") != 1:
        hits.append(f"{INGEST_WORDS}: `field_words` does not read exactly `INGEST_WORDS_PATH`")
    if rust_spill is None or rust_spill != lean_spill:
        hits.append(f"{RUST}: `SPILL` is {rust_spill}, `{STATEMENT}`'s `spill` {lean_spill}")
    return hits + sorted(READ_HITS)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    hits = scan(sys.argv[1])
    for hit in hits:
        print(hit, file=sys.stderr)
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())
