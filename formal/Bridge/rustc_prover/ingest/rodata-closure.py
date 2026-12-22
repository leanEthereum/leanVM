#!/usr/bin/env python3
"""The read-only data each prover function reads, its closure over direct calls, and a check against the Lean tables.

Usage: rodata-closure.py ASM [--lean DIR] MODE
  MODE is one of
    --functions            each function with the labels it reads, as TSV (function, label, kind, align, mnemonics)
    --closure SYMBOL       the labels read in the closure of SYMBOL (a symbol, or a unique suffix or substring of one), as markdown
    --check CONFIG [--out FILE]
                           per contract of CONFIG (`rodata-contracts.json`): the labels read in its entry's closure that the
                           Lean table lists it states (`TablesAt`) lack, and the alignment mismatches against `tableAlign`

A function reads a label `.LCPI<n>_<k>` or `.Lanon.<hash>.<k>` by naming it `(%rip)`: a `load` when an instruction
takes it as a memory operand, a `lea` when it only takes its address (a table indexed afterwards, a panic string). The
alignment an instruction needs of the label: 32 for `vmovdqa`/`vmovaps`/`vmovapd` on a `ymm`, 16 on an `xmm` and for a
legacy SSE instruction with an `xmm` and a memory operand (not a scalar or unaligned move), 64 on a `zmm`, else 1. A
label's data is classed `const` (numbers, in a `.rodata*` section), `str` (`.ascii`/`.asciz`) or `reloc` (holds
relocations, `.data.rel.ro*`: panic locations, vtables); a `lea` of a `str` or a `reloc` label is address-taking for a panic
path and counted, not listed.

The closure follows `callq SYM` and `jmp SYM` to a function defined in the assembly. A call through the GOT
(`callq *SYM@GOTPCREL(%rip)`), an indirect call and a call to a symbol the assembly does not define stop there: the
runtime's. `--fnptr` also follows a function whose address a `lea` takes (a closure or a function pointer).

The Lean side: `def <name> ... : List (Label × List UInt8) := ...` in `Statement/**/*.lean` (a table list's labels are
its string literals, its label constants and the lists it names), and `tableAlign`'s two lists in `Statement/Tables.lean`.
"""

import argparse
import collections
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_LEAN = os.path.join(HERE, "..", "..", "ProverAsm", "Statement")

LABEL = re.compile(r"(\.L(?:CPI\d+_\d+|anon\.[0-9a-f]+\.\d+))(?:[+-]\d+)?\(%rip\)")
FUNC_REF = re.compile(r"(_R[A-Za-z0-9_$.]+)(?:[+-]\d+)?\(%rip\)")
VEC = re.compile(r"%([xyz])mm\d+")
ALIGNED_MOVES = {"vmovdqa", "vmovaps", "vmovapd", "vmovdqa32", "vmovdqa64", "vmovntdqa"}
# A legacy SSE mnemonic that takes a memory operand without needing 16-byte alignment.
UNALIGNED = re.compile(
    r"^(movdqu|movups|movupd|movq|movd|movss|movsd|movlps|movhps|movlpd|movhpd|lddqu|cvt.*|pinsr.*|pextr.*|"
    r"pmov[sz]x.*|ucomis[sd]|comis[sd]|.*[sp]?s[sd]|pbroadcast.*|movddup|insertps|extractps|roundss|roundsd)$")
ALIGN_NEEDS = {"x": 16, "y": 32, "z": 64}


def need(mnemonic: str, ops: str) -> int:
    """The alignment the instruction needs of its memory operand."""
    widths = [ALIGN_NEEDS[w] for w in VEC.findall(ops)]
    if not widths:
        return 1
    if mnemonic in ALIGNED_MOVES:
        return max(widths)
    if not mnemonic.startswith("v") and "x" in VEC.findall(ops) and not UNALIGNED.match(mnemonic):
        return 16
    return 1


class Asm:
    """The functions (their label reads and calls) and the data labels of one assembly file."""

    def __init__(self, path: str) -> None:
        # function -> {label -> [kinds set, need, mnemonics set]}
        self.reads: dict[str, dict[str, list]] = {}
        self.calls: dict[str, set[str]] = collections.defaultdict(set)  # direct calls and jumps, by name
        self.fnptrs: dict[str, set[str]] = collections.defaultdict(set)  # functions whose address a lea takes
        self.stops: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
        self.line: dict[str, int] = {}
        # data label -> dict(align, bytes, size, section, cls)
        self.data: dict[str, dict] = {}
        self._parse(path)

    def _parse(self, path: str) -> None:
        func = None
        section = ""
        align = 1  # the last `.p2align` of the section, with `off` the bytes emitted since it
        off = 0
        label = None
        with open(path, encoding="utf-8", errors="replace") as f:
            for n, raw in enumerate(f, 1):
                line = raw.rstrip("\n")
                if not line:
                    continue
                if line[0] == "\t":
                    parts = line[1:].split("\t", 1)
                    op = parts[0]
                    arg = parts[1] if len(parts) > 1 else ""
                    if op == ".section":
                        section = arg.split(",")[0].strip('"')
                        align, off = 1, 0
                        func = None if not section.startswith(".text") else func
                        label = None
                    elif op in (".text", ".data", ".bss"):
                        section = op
                        label = None
                    elif op in (".p2align", ".balign", ".align"):
                        v = int(arg.split(",")[0])
                        align = 1 << v if op == ".p2align" else v
                        off = 0
                    elif op == ".type":
                        sym, _, kind = arg.partition(",")
                        if kind.strip() == "@function":
                            func = sym.strip()
                            self.reads.setdefault(func, {})
                            self.line[func] = n
                    elif op == ".size" and label is not None and not arg.startswith(".Lfunc"):
                        sym, _, sz = arg.partition(",")
                        if sym.strip() == label and sz.strip().isdigit():
                            self.data[label]["size"] = int(sz)
                    elif label is not None and op.startswith("."):
                        before = len(self.data[label]["bytes"])
                        self._data_directive(label, op, arg)
                        off += len(self.data[label]["bytes"]) - before
                    elif func is not None and section.startswith(".text") and not op.startswith("."):
                        self._insn(func, op, arg)
                    continue
                if line[0] == "." and line.startswith((".LBB", ".Lfunc", ".Ltmp", ".Lcfi", ".Lexception")):
                    continue
                if line.endswith(":") and not line.startswith("#"):
                    name = line[:-1]
                    if name.startswith((".LCPI", ".Lanon.")):
                        label = name
                        # LLVM aligns the first constant of a run; the next ones sit after the bytes before them
                        eff = min(align, off & -off) if off else align
                        self.data[name] = dict(align=eff, bytes=bytearray(), unknown=False, size=None,
                                               section=section, cls="const", line=n)
                        if section.startswith(".data.rel.ro"):
                            self.data[name]["cls"] = "reloc"
                    else:
                        label = None

    def _data_directive(self, label: str, op: str, arg: str) -> None:
        d = self.data[label]
        b = d["bytes"]
        try:
            if op == ".zero":
                cnt, _, val = arg.partition(",")
                b.extend([int(val, 0) & 0xFF if val else 0] * int(cnt))
            elif op == ".byte":
                b.extend(int(v, 0) & 0xFF for v in arg.split(","))
            elif op in (".short", ".value", ".word", ".2byte", ".long", ".int", ".4byte", ".quad", ".8byte"):
                width = {".short": 2, ".value": 2, ".word": 2, ".2byte": 2, ".long": 4, ".int": 4, ".4byte": 4,
                         ".quad": 8, ".8byte": 8}[op]
                for v in arg.split(","):
                    b.extend((int(v.strip(), 0) & ((1 << 8 * width) - 1)).to_bytes(width, "little"))
            elif op in (".ascii", ".asciz", ".string"):
                d["cls"] = "str"
                s = bytes(arg.strip()[1:-1], "utf-8").decode("unicode_escape").encode("latin-1", "replace")
                b.extend(s + (b"\0" if op != ".ascii" else b""))
        except ValueError:
            d["unknown"] = True  # a symbol operand: a relocation
            d["cls"] = "reloc"

    def _insn(self, func: str, op: str, arg: str) -> None:
        if op in ("callq", "call", "jmp", "jmpq") or op.startswith("j"):
            target = arg.strip()
            if target.startswith("_R") and "@" not in target and not target.startswith("*"):
                if op in ("callq", "call", "jmp", "jmpq"):
                    self.calls[func].add(target)
            elif op in ("callq", "call", "jmpq", "jmp") and not target.startswith(".L"):
                self.stops[func][("got" if "@GOT" in target or "@PLT" in target else "indirect")
                                 if target.startswith("*") or "@" in target else "extern"] += 1
        for m in LABEL.finditer(arg):
            kind = "lea" if op.startswith("lea") else "load"
            r = self.reads[func].setdefault(m.group(1), [set(), 1, set()])
            r[0].add(kind)
            r[1] = max(r[1], need(op, arg))
            r[2].add(op)
        if op.startswith("lea"):
            m = FUNC_REF.search(arg)
            if m:
                self.fnptrs[func].add(m.group(1))

    def resolve(self, key: str) -> str:
        if key in self.reads:
            return key
        hits = [f for f in self.reads if f.endswith(key)] or [f for f in self.reads if key in f]
        if len(hits) != 1:
            raise SystemExit(f"{key!r}: {len(hits)} functions match" + "".join(f"\n  {h}" for h in hits[:5]))
        return hits[0]

    def closure(self, entry: str, fnptr: bool = False) -> list[str]:
        seen = {entry}
        todo = [entry]
        while todo:
            f = todo.pop()
            nxt = set(self.calls.get(f, ()))
            if fnptr:
                nxt |= self.fnptrs.get(f, set())
            for g in nxt:
                if g in self.reads and g not in seen:
                    seen.add(g)
                    todo.append(g)
        return sorted(seen, key=lambda s: self.line[s])

    def labels_of(self, funcs: list[str]) -> dict[str, dict]:
        """label -> kinds, the greatest alignment needed, a reader's function, mnemonics."""
        out: dict[str, dict] = {}
        for f in funcs:
            for lab, (kinds, nd, mns) in self.reads[f].items():
                o = out.setdefault(lab, dict(kinds=set(), need=1, mns=set(), readers=[]))
                o["kinds"] |= kinds
                o["need"] = max(o["need"], nd)
                o["mns"] |= mns
                o["readers"].append(f)
        return out


# Lean side ---------------------------------------------------------------------------------------------------

DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:abbrev|def)\s+(\w+)", re.M)
BLOCK_END = re.compile(r"^(?:/--|/-!|-/|def |abbrev |theorem |lemma |structure |inductive |instance |end\b|namespace |"
                       r"section\b|variable|open |@\[|#|set_option|attribute|macro|syntax|notation)", re.M)


class Lean:
    def __init__(self, root: str) -> None:
        self.consts: dict[str, str] = {}  # `def n : Label := "…"`
        self.lists: dict[str, dict] = {}  # name -> labels, other lists, file
        self.align: dict[int, set[str]] = {}
        self.src = ""
        files = []
        for dp, _, fs in os.walk(root):
            files += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
        for p in sorted(files):
            self._file(p, os.path.relpath(p, root))
        self._table_align(os.path.join(root, "Tables.lean"))

    @staticmethod
    def _strip(text: str) -> str:
        text = re.sub(r"/-.*?-/", lambda m: " " * 0, text, flags=re.S)
        return re.sub(r"--[^\n]*", "", text)

    def _file(self, path: str, rel: str) -> None:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        code = self._strip(text)
        for m in DEF.finditer(code):
            name = m.group(1)
            end = BLOCK_END.search(code, m.end())
            body = code[m.start():end.start() if end else len(code)]
            sig, _, rhs = body.partition(":=")
            if not rhs:
                continue
            sig_flat = " ".join(sig.split())
            if re.search(r":\s*Label\s*$", sig_flat):
                lit = re.search(r'"([^"]*)"', rhs)
                if lit:
                    self.consts[name] = lit.group(1)
            elif "List (Label × List UInt8)" in sig_flat and "(" not in sig_flat.split(name, 1)[1].split(":")[0]:
                self.lists[name] = dict(rhs=rhs, file=rel)

    def _table_align(self, path: str) -> None:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"def tableAlign.*?(?=\n\S)", text, re.S)
        for lst, n in re.findall(r"∈\s*\[([^\]]*)\]\s*then\s*(\d+)", m.group(0) if m else ""):
            self.align[int(n)] = set(re.findall(r'"([^"]*)"', lst))

    def table_align(self, label: str) -> int:
        return next((n for n, ls in self.align.items() if label in ls), 1)

    def labels(self, name: str, seen: set[str] | None = None) -> set[str]:
        seen = seen if seen is not None else set()
        if name in seen:
            return set()
        if name not in self.lists:
            raise SystemExit(f"Lean table list {name!r} not found")
        seen.add(name)
        rhs = self.lists[name]["rhs"]
        out = set(re.findall(r'"(\.L[^"]*)"', rhs))
        for w in re.findall(r"[\w.]+", rhs):
            w = w.split(".")[-1]
            if w in self.consts:
                out.add(self.consts[w])
            elif w in self.lists and w != name:
                out |= self.labels(w, seen)
        return out


# Reports -----------------------------------------------------------------------------------------------------

def hexbytes(d: dict, cap: int = 32) -> str:
    b = bytes(d["bytes"])
    s = b[:cap].hex()
    return ("<reloc> " if d["unknown"] else "") + s + ("…" if len(b) > cap else "")


def label_row(asm: Asm, lab: str, info: dict) -> str:
    d = asm.data.get(lab)
    meta = (f"align {d['align']}, {len(d['bytes'])}B `{hexbytes(d)}`, {d['cls']}" if d
            else "no data in the assembly")
    return f"`{lab}` {'+'.join(sorted(info['kinds']))}, needs {info['need']}, {meta}; `{' '.join(sorted(info['mns']))}`"


def mode_functions(asm: Asm) -> None:
    for f, labs in asm.reads.items():
        for lab, (kinds, nd, mns) in sorted(labs.items()):
            print(f"{f}\t{lab}\t{'+'.join(sorted(kinds))}\t{nd}\t{' '.join(sorted(mns))}\t"
                  f"{asm.data[lab]['align'] if lab in asm.data else '?'}\t{hexbytes(asm.data[lab]) if lab in asm.data else ''}")


def mode_closure(asm: Asm, key: str, fnptr: bool) -> None:
    entry = asm.resolve(key)
    fs = asm.closure(entry, fnptr)
    labs = asm.labels_of(fs)
    print(f"# Closure of `{entry}`\n\n{len(fs)} functions, {len(labs)} labels read.\n")
    for lab, info in sorted(labs.items()):
        print(f"- {label_row(asm, lab, info)}")


def check_one(asm: Asm, lean: Lean, c: dict, fnptr: bool) -> tuple[str, dict]:
    if "entry" in c:
        entry = asm.resolve(c["entry"])
    elif "entry_match" in c:
        entry = asm.resolve(c["entry_match"])
    else:
        entry = asm.resolve(lean.consts[c["entry_def"]])
    fs = asm.closure(entry, fnptr)
    labs = asm.labels_of(fs)
    stated: set[str] = set()
    for name in c["tables"]:
        stated |= lean.labels(name)
    missing, addr_only, mism, underalign = [], collections.Counter(), [], []
    for lab, info in sorted(labs.items(), key=lambda kv: asm.data.get(kv[0], {}).get("line", 0)):
        d = asm.data.get(lab)
        cls = d["cls"] if d else "?"
        if lab in stated:
            if info["need"] > lean.table_align(lab):
                mism.append((lab, info["need"], lean.table_align(lab)))
            if d and lean.table_align(lab) > d["align"]:
                underalign.append((lab, lean.table_align(lab), d["align"]))
            continue
        if info["kinds"] == {"lea"} and cls in ("str", "reloc"):
            addr_only[cls] += 1
            continue
        missing.append(lab)
    unread = sorted(stated - set(labs))
    rt_only = [lab for lab in missing if all(is_rt(f) for f in labs[lab]["readers"])]
    res = dict(rt_only=rt_only, entry=entry, funcs=len(fs), labels=len(labs), missing=missing, addr_only=addr_only, mism=mism,
               under=underalign, unread=unread, stops=sum((asm.stops[f] for f in fs), collections.Counter()))
    lines = [f"## {c['name']}", "", f"- entry `{entry}`; closure {len(fs)} functions, {len(labs)} labels read; "
             f"stops: {dict(res['stops'])}",
             f"- Lean lists: {', '.join(f'`{t}`' for t in c['tables']) or 'none'} ({len(stated)} labels)"]
    if c.get("note"):
        lines.append(f"- note: {c['note']}")
    lines.append(f"- **missing from the lists: {len(missing)}**, of which {len(rt_only)} read only by the standard library or "
                 f"the runtime; address-only `str`/`reloc` labels (not listed): "
                 f"{dict(addr_only)}")
    for lab in missing:
        lines.append(f"  - {label_row(asm, lab, labs[lab])}; read in `{short(labs[lab]['readers'][0])}`")
    lines.append(f"- **alignment mismatches (needed > tableAlign): {len(mism)}**")
    for lab, nd, ta in mism:
        lines.append(f"  - `{lab}` needs {nd}, `tableAlign` {ta}; {label_row(asm, lab, labs[lab])}")
    lines.append(f"- tableAlign above the assembly's `.p2align`: {len(under)}" if (under := underalign) else
                 "- tableAlign above the assembly's `.p2align`: 0")
    for lab, ta, pa in underalign:
        lines.append(f"  - `{lab}` `tableAlign` {ta}, `.p2align` {pa}")
    lines.append(f"- listed but not read in the closure: {len(unread)}" + (": " + ", ".join(f"`{u}`" for u in unread)
                                                                          if unread else ""))
    lines.append("")
    return "\n".join(lines), res


CRATE = re.compile(r"Cs[0-9A-Za-z]{1,12}_(\d+)")
OWN = ("x86v3clmul", "leanvm_prover_pin", "parallel", "isa", "verifier")


def crate(sym: str) -> str:
    """The crate that defines the function: the first crate name its mangled symbol holds."""
    for m in CRATE.finditer(sym):
        n = int(m.group(1))
        name = sym[m.end():m.end() + n]
        if name:
            return name
    return "?"


def is_rt(sym: str) -> bool:
    c = crate(sym)
    return not any(o in c for o in OWN)


def short(sym: str, n: int = 90) -> str:
    return sym if len(sym) <= n else sym[:n] + "…"


def mode_check(asm: Asm, lean: Lean, config: str, out: str | None, fnptr: bool) -> None:
    with open(config, encoding="utf-8") as f:
        contracts = json.load(f)["contracts"]
    parts = ["# Read-only data closure report", "",
             "Per contract: the labels its entry's closure reads that its Lean table lists lack, and the alignment "
             "mismatches against `tableAlign`.", "", "| contract | functions | labels read | missing | of them std/runtime only | align mismatches |",
             "|---|---|---|---|---|---|"]
    bodies = []
    for c in contracts:
        text, r = check_one(asm, lean, c, fnptr)
        parts.append(f"| {c['name']} | {r['funcs']} | {r['labels']} | {len(r['missing'])} | {len(r['rt_only'])} | {len(r['mism'])} |")
        bodies.append(text)
    report = "\n".join(parts + [""] + bodies)
    print(report)
    if out:
        with open(out, "w", encoding="utf-8") as f:
            f.write(report + "\n")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("asm")
    ap.add_argument("--lean", default=DEFAULT_LEAN)
    ap.add_argument("--fnptr", action="store_true")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--functions", action="store_true")
    g.add_argument("--closure")
    g.add_argument("--check")
    ap.add_argument("--out")
    a = ap.parse_args()
    asm = Asm(a.asm)
    if a.functions:
        mode_functions(asm)
    elif a.closure:
        mode_closure(asm, a.closure, a.fnptr)
    else:
        mode_check(asm, Lean(a.lean), a.check, a.out, a.fnptr)


if __name__ == "__main__":
    sys.exit(main())
