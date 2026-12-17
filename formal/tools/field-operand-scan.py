#!/usr/bin/env python3
"""Check that each `asm!` of `crates/field/src/x86_64.rs` binds the registers its fragment's Lean contract names.

  python3 -I tools/field-operand-scan.py REPO_DIR

The scan reads the files in a narrow form and fails on anything outside it, rather than parse Rust or Lean.

In `x86_64.rs`, line comments stripped: no block comment, string escape, raw string, character literal or `mod`;
every string literal holds only letters, digits, `_`, `.` and `/`; `asm` is named only by `use core::arch::asm;`
and by `asm!(...)` calls; no `include!`, `global_asm!` or `naked_asm!`; every `cfg` is a `#[cfg(...)]` on a
`macro_rules!` named `*_fragment`, written with braces before the first `asm!`, that expands to exactly one
`include_str!` of a fragment; `pair` and `spill` are `PAIR` and `SPILL_FN`, `SPILL` is read only by `spill`,
and `spill` is named only by its definition and `spill()` operands.

Each `asm!` has for template exactly one fragment (`include_str!` or such a macro), for operands only `in`,
`inout` and `out` of a named `xmm` register, and ends with `OPTIONS`.

In the Lean files, comments stripped (they nest): every column-0 line matches `STATEMENT_LINES` or `CODE_LINES`,
so no notation, helper or continuation hides a name; no name is declared twice; every write list is one literal
`[.mmN, ...]`; every name `Theorems` cites is found; a contract names registers only as `xmm s .mmN` in its
hypotheses and `xmm s' .mmN` in its postcondition, which ends with `Keeps writes s s'`; no word of `LEAN_WORDS`
(a notation, a `let`, an option) rebinds a name; the helpers are exactly `HELPERS`; a contract is
`∀ [Host] (..) (s : MachineData), hypotheses → Runs code s fun s' ↦ .. ∧ Keeps writes s s'`, with none of
`CONTRACT_WORDS`; every line of `Code/X64.lean` matches `CODE_LINES`. The other sources of `crates/field/src`
hold no macro, `asm`, `include!` or `#[path]`, which would reach `x86_64.rs`.

For each `asm!` and each fragment it inlines, `Bridge/FieldAsm/Code/X64.lean` names the fragment's program and
`Theorems` its contract and write list. Fails, listing each hit, on a break of the form above and on:

* a register the `asm!` writes (`inout`, `out`) that is not in the write list, or one of the list it does not
  write: rustc would keep a live value in a register the fragment overwrites;
* a register the `asm!` reads (`in`, `inout`) that the contract does not take, or the reverse;
* a register the contract takes as `spill` that the `asm!` does not bind to `spill()`, or the reverse;
* a fragment with no contract or two, or a contract whose fragment no `asm!` inlines;
* a spill table `SPILL` that differs from the contract's `spill`.
"""

import os
import re
import sys

RUST = "crates/field/src/x86_64.rs"
CODE = "formal/Bridge/FieldAsm/Code/X64.lean"
STATEMENT = "formal/Bridge/FieldAsm/Statement/X64.lean"

OPTIONS = "options(att_syntax, pure, nomem, nostack, preserves_flags)"
FRAGMENT = re.compile(r'include_str!\("\.\./asm/x86_64/(\w+)\.s"\)')
PAIR = r"fn pair\(lo: u64, hi: u64\) -> __m128i \{\s*unsafe \{ _mm_set_epi64x\(hi as i64, lo as i64\) \}\s*\}"
SPILL_FN = r"fn spill\(\) -> __m128i \{\s*pair\(SPILL as u64, \(SPILL >> 64\) as u64\)\s*\}"
OPERAND = re.compile(r'(in|inout|out)\("xmm(\d+)"\)\s+(\S.*)', re.S)


def read(repo: str, rel: str) -> str:
    with open(os.path.join(repo, rel), encoding="utf-8") as f:
        return f.read()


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


def rust_form(raw: str, text: str) -> list[str]:
    """The breaks of `x86_64.rs`'s narrow form: `raw` the file, `text` without its line comments."""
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
    if len(re.findall(r"\bSPILL\s*:", text)) != 1 or len(re.findall(r"\bSPILL\b", text)) != 3:
        hits.append("not exactly one `SPILL`, read only by `spill`")
    for name, body in (("pair", PAIR), ("spill", SPILL_FN)):
        if len(re.findall(rf"\bfn {name}\b", text)) != 1 or not re.search(body, text):
            hits.append(f"`fn {name}` not exactly once, as `{body}`")
    if len(re.findall(r"\bspill\b", text)) != len(re.findall(r"\bspill\(\),", text)) + 1:
        hits.append("`spill` named other than by its definition and `spill()` operands")
    return hits


def rust_bindings(raw: str) -> tuple[list[tuple[str, set[str], set[int], set[int], set[int]]], list[str], str | None]:
    """Each `asm!`'s function, fragments, read, written and spill registers; the form's breaks; the spill table."""
    text = strip_line_comments(raw)
    hits = rust_form(raw, text)
    macros: dict[str, set[str]] = {}
    first_asm = min((m.start() for m in re.finditer(r"\basm!\(", text)), default=len(text))
    for m in re.finditer(r"\bmacro_rules!\s+(\w+)\s*\{", text):
        if not m.group(1).endswith("_fragment") or m.start() > first_asm:
            hits.append(f"macro `{m.group(1)}` is not named `*_fragment` or comes after an `asm!`")
        body = text[m.end() : balanced(text, m.end() - 1) - 1]
        arm = re.fullmatch(r"\s*\(\)\s*=>\s*\{\s*(.*?)\s*\};?\s*", body, re.S)
        frag = arm and FRAGMENT.fullmatch(arm.group(1))
        if frag:
            macros.setdefault(m.group(1), set()).add(frag.group(1))
        else:
            hits.append(f"macro `{m.group(1)}` does not expand to exactly one fragment of `asm/x86_64`")
    blocks = []
    for m in re.finditer(r"\basm!\(", text):
        fns = re.findall(r"\bfn\s+(\w+)", text[: m.start()])
        fn = fns[-1] if fns else "?"
        args = arguments(text[m.end() : balanced(text, m.end() - 1) - 1])
        template, operands = (args[0], args[1:]) if args else ("", [])
        frag = FRAGMENT.fullmatch(template)
        macro = re.fullmatch(r"(\w+)!\(\)", template)
        frags = {frag.group(1)} if frag else macros.get(macro.group(1), set()) if macro else set()
        if not frags:
            hits.append(f"`{fn}`'s `asm!` template is not one fragment of `asm/x86_64`: `{template}`")
        if operands[-1:] == [OPTIONS]:
            operands = operands[:-1]
        else:
            hits.append(f"`{fn}`'s `asm!` does not end with `{OPTIONS}`")
        reads, writes, spills = set(), set(), set()
        for op in operands:
            o = OPERAND.fullmatch(op)
            if o is None:
                hits.append(f"`{fn}`'s `asm!` has an operand that is not `in`, `inout` or `out` of a named xmm: `{op}`")
                continue
            kind, r, value = o.group(1), int(o.group(2)), o.group(3)
            if kind in ("in", "inout"):
                reads.add(r)
            if kind in ("inout", "out"):
                writes.add(r)
            if value == "spill()":
                spills.add(r)
        blocks.append((fn, frags, reads, writes, spills))
    spill = re.search(r"const SPILL: u128 = (0x[0-9a-f_]+);", text)
    return blocks, hits, spill and spill.group(1).replace("_", "")


Contracts = dict[str, tuple[str, set[int], set[int], set[int]]]

# The column-0 lines each Lean file may hold, comments stripped.
STATEMENT_LINES = (
    r"module",
    r"public import [\w.]+",
    r"@\[expose\] public section",
    r"(namespace|end) FieldAsm\.Statement\.X64",
    r"open [\w.]+",
    r"def (xmm|low|bits|pair|spill|Keeps|Runs) .*",
    r"def \w+ \(code : Program\) \(writes : List RegMm\) : Prop :=",
    r"abbrev \w+ : List RegMm := \[.*",
    r"structure Theorems : Prop where",
)
# The helpers' whole declarations, whitespace collapsed: the contracts read registers and frames through them.
HELPERS = {
    "xmm": "def xmm (s : MachineData) (r : RegMm) : BitVec 128 := s.zmms.get (.xmm r)",
    "low": "def low (v : BitVec 128) : BitVec 64 := v.setWidth 64",
    "bits": "def bits (a : K) : BitVec 64 := a.lane.toBitVec",
    "pair": "def pair (lo hi : K) : BitVec 128 := bits hi ++ bits lo",
    "spill": "def spill : BitVec 128 := 0x{hex}#128",
    "Keeps": "def Keeps (writes : List RegMm) (s s' : MachineData) : Prop := s'.regs = s.regs ∧ s'.status = s.status"
    " ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧ ∀ r ∉ writes, s'.zmms.get512 r = s.zmms.get512 r",
    "Runs": "def Runs [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :="
    " code.wp Q (fun _ _ => False) s",
}
# What a contract may not hold: it is `∀ .., hypotheses → Runs code s fun s' ↦ .. ∧ Keeps writes s s'`.
CONTRACT_WORDS = r"∨|¬|↔|∃|\bFalse\b|\bTrue\b|\bif\b|\bmatch\b|\bhave\b|\bshow\b|\bby\b|\bfun\b|∀|λ"
CODE_LINES = (
    r"module",
    r"(public|meta) import [\w.]+",
    r"@\[expose\] public section",
    r"(namespace|end) FieldAsm\.Code\.X64",
    r"end",
    r'def \w+ : Program := field_x64 "\w+"',
)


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


def lean_form(text: str, allowed: tuple[str, ...]) -> list[str]:
    """The column-0 lines of `text` outside `allowed`, the words of `LEAN_WORDS`, and the names declared twice."""
    bare = re.sub(r'"[^"]*"', '""', text)
    hits = [f"`{w}`, which can rebind a name" for w in sorted(set(re.findall(LEAN_WORDS, bare)))]
    hits += [f"a line outside the form the scan reads: `{line}`" for line in re.findall(r"^\S.*", text, re.M)
            if not any(re.fullmatch(a, line.rstrip()) for a in allowed)]
    if allowed is CODE_LINES:
        hits += [f"a line outside the form the scan reads: `{line.strip()}`" for line in text.split("\n")
                 if line.strip() and not any(re.fullmatch(a, line.strip()) for a in allowed)]
    for block in re.findall(r"^(def (?:xmm|low|bits|pair|spill|Keeps|Runs) .*?)(?=\n\S|\Z)", text, re.S | re.M):
        name = block.split()[1]
        pattern = re.escape(HELPERS[name]).replace(re.escape("{hex}"), "[0-9a-f]+")
        if not re.fullmatch(pattern, " ".join(block.split())):
            hits.append(f"helper `{name}` is not exactly `{HELPERS[name]}`")
    names = re.findall(r"^(?:def|abbrev) (\w+)", text, re.M)
    hits += [f"`{n}` is declared twice" for n in sorted({n for n in names if names.count(n) > 1})]
    return hits


def lean_contracts(code: str, statement: str) -> tuple[Contracts, list[str], str | None]:
    """Each fragment's contract, input, spill and written registers; the form's breaks; the spill table."""
    code, statement = strip_lean(code), strip_lean(statement)
    hits = lean_form(statement, STATEMENT_LINES) + [f"{CODE}: {h}" for h in lean_form(code, CODE_LINES)]
    fragments = re.findall(r'field_x64 "(\w+)"', code)
    hits += [f"{CODE}: `{f}` has two programs" for f in sorted({f for f in fragments if fragments.count(f) > 1})]
    if re.findall(r"^namespace\s+(\S+)", statement, re.M) != ["FieldAsm.Statement.X64"]:
        hits.append("not exactly one namespace, `FieldAsm.Statement.X64`")
    programs = {f: d for d, f in re.findall(r'^def (\w+) : Program := field_x64 "(\w+)"$', code, re.M)}
    contracts_in: dict[str, tuple[set[int], set[int]]] = {}
    contract_re = r"^def (\w+) \(code : Program\) \(writes : List RegMm\) : Prop :=(.*?)Runs code(.*?)(?=\n\S|\Z)"
    for name, body, post in re.findall(contract_re, statement, re.S | re.M):
        head, _, hyps = body.partition(",")
        lead = re.fullmatch(r"\s*∀ \[Host\] (\(\w+( \w+)* : [EK]\) )*\(s : MachineData\)", head)
        fun = re.fullmatch(r"\s*s fun s' ↦(.*)", post, re.S)
        if not lead or not fun or re.search(CONTRACT_WORDS, hyps + (fun.group(1) if fun else post)):
            hits.append(f"`{name}` is not `∀ [Host] (..) (s : MachineData), .. → Runs code s fun s' ↦ ..`")
        if len(re.findall(r"\bmm\d+", body)) != len(re.findall(r"xmm s \.mm\d+", body)):
            hits.append(f"`{name}` names a register outside the form `xmm s .mmN`")
        if not re.search(r"∧\s+Keeps writes s s'\s*\Z", post) or len(re.findall(r"\bmm\d+", post)) != len(
            re.findall(r"xmm s' \.mm\d+", post)
        ):
            hits.append(f"`{name}`'s postcondition does not end with `Keeps writes s s'` or names another register")
        if name in contracts_in:
            hits.append(f"`{name}` is defined twice")
        ins = {int(r) for r in re.findall(r"xmm s \.mm(\d+)", body)}
        contracts_in[name] = (ins, {int(r) for r in re.findall(r"xmm s \.mm(\d+) = spill\b", body)})
    lists: dict[str, set[int]] = {}
    for m in re.finditer(r"^abbrev (\w+) : List RegMm := \[([^\]]*)\]", statement, re.M):
        rest = statement[m.end() :]
        tail = rest[: re.search(r"^\S", rest, re.M).start()] if re.search(r"^\S", rest, re.M) else rest
        if not re.fullmatch(r"\s*\.mm\d+(\s*,\s*\.mm\d+)*\s*", m.group(2)) or tail.strip():
            hits.append(f"`{m.group(1)}` is not one literal `[.mmN, ...]` standing alone")
        if m.group(1) in lists:
            hits.append(f"`{m.group(1)}` is defined twice")
        lists[m.group(1)] = {int(r) for r in re.findall(r"\.mm(\d+)", m.group(2))}
    if len(re.findall(r"List RegMm :=", statement)) != len(lists):
        hits.append("a write list in another form than `abbrev NAME : List RegMm := [...]`")
    theorems = re.search(r"^structure Theorems : Prop where\n(.*?)(?=^\S)", statement, re.S | re.M)
    body = theorems.group(1) if theorems else ""
    if not theorems:
        hits.append("no `structure Theorems : Prop where`")
    contracts: Contracts = {}
    for line in body.split("\n"):
        if not line.strip():
            continue
        field = re.fullmatch(r"\s+\w+ : (\w+) Code\.X64\.(\w+) (\w+)\s*", line)
        if field is None:
            hits.append(f"a field of `Theorems` in another form than `f : Contract Code.X64.program writes`: `{line}`")
            continue
        contract, program, writes = field.groups()
        fragment = next((f for f, d in programs.items() if d == program), None)
        for name, table in ((contract, contracts_in), (writes, lists)):
            if name not in table:
                hits.append(f"`Theorems` cites `{name}`, which the scan does not find in its form")
        if fragment is None:
            hits.append(f"`Theorems` cites `Code.X64.{program}`, which is no `field_x64` program")
        elif fragment in contracts:
            hits.append(f"`Theorems` gives `{fragment}.s` two contracts")
        if fragment is None or contract not in contracts_in or writes not in lists:
            continue
        ins, spills = contracts_in[contract]
        contracts[fragment] = (contract, ins, spills, lists[writes])
    spill = re.search(r"^def spill : BitVec 128 := (0x[0-9a-f]+)#128$", statement, re.M)
    return contracts, hits, spill and spill.group(1)


def regs(rs: set[int]) -> str:
    return ", ".join(f"xmm{r}" for r in sorted(rs)) or "none"


def other_sources(repo: str) -> list[str]:
    """The breaks in `crates/field`'s other sources: a macro there scopes over `x86_64.rs`, which `mod` follows."""
    hits = []
    src = os.path.join(repo, os.path.dirname(RUST))
    for name in sorted(os.listdir(src)):
        rel = f"{os.path.dirname(RUST)}/{name}"
        if rel == RUST or not name.endswith(".rs"):
            continue
        text = re.sub(r'"[^"]*"', '""', strip_line_comments(read(repo, rel)))
        for word in sorted(set(re.findall(r"\b(?:macro_rules|asm|global_asm|naked_asm|include)!|#\[path\b|/\*", text))):
            hits.append(f"{rel}: `{word}`, which `x86_64.rs` would see or which hides code")
    return hits


def scan(repo: str) -> list[str]:
    blocks, rust_form_hits, rust_spill = rust_bindings(read(repo, RUST))
    contracts, lean_form_hits, lean_spill = lean_contracts(read(repo, CODE), read(repo, STATEMENT))
    hits = other_sources(repo) + [f"{RUST}: {hit}" for hit in rust_form_hits]
    hits += [hit if hit.startswith(CODE) else f"{STATEMENT}: {hit}" for hit in lean_form_hits]
    if not blocks:
        hits.append(f"{RUST}: no `asm!` found")
    used = set()
    for fn, frags, reads, writes, spills in blocks:
        for frag in sorted(frags):
            used.add(frag)
            if frag not in contracts:
                hits.append(f"{RUST}: `{fn}` inlines `{frag}.s`, which `Theorems` gives no contract")
                continue
            contract, ins, spill_ins, outs = contracts[frag]
            checks = (("written", writes, outs), ("read", reads, ins), ("bound to spill()", spills, spill_ins))
            for what, rust, lean in checks:
                if rust != lean:
                    hits.append(
                        f"{RUST}: `{fn}` binds as {what} {regs(rust)} for `{frag}.s`, "
                        f"where `{contract}` has {regs(lean)}"
                    )
    for frag in sorted(set(contracts) - used):
        hits.append(f"{STATEMENT}: `{frag}.s` has a contract but no `asm!` inlines it")
    if rust_spill is None or rust_spill != lean_spill:
        hits.append(f"{RUST}: `SPILL` is {rust_spill}, `{STATEMENT}`'s `spill` {lean_spill}")
    return hits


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
