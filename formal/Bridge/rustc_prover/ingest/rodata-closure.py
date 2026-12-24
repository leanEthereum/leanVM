#!/usr/bin/env python3
"""The read-only data each prover function reads, its closure over direct calls, and a check against the Lean tables.

Usage: rodata-closure.py ASM [--lean DIR] MODE
  MODE is one of
    --functions            each function with the labels it reads, as TSV (function, label, kind, align, mnemonics)
    --closure SYMBOL       the labels read in the closure of SYMBOL (a symbol, or a unique suffix or substring of one), as markdown
    --check CONFIG [--out FILE] [--tables DUMP]
                           per contract of CONFIG (`rodata-contracts.json`): the labels read in its entry's closure that the
                           Lean table lists it states (`TablesAt`) lack, and the alignment mismatches against `tableAlign`

A function reads a label `.LCPI<n>_<k>`, `.Lanon.<hash>.<k>`, `.Lswitch.table.<fn>` or a named read-only object (a symbol `.type`d `@object` in a
`.rodata*` section, such as `gf2_64::FROBENIUS`) by naming it `(%rip)`: a `load` when an instruction
takes it as a memory operand, a `lea` when it only takes its address (a table indexed afterwards, a panic string). The
alignment an instruction needs of the label: 32 for `vmovdqa`/`vmovaps`/`vmovapd` on a `ymm`, 16 on an `xmm` and for a
legacy SSE instruction with an `xmm` and a memory operand (not a scalar or unaligned move), 64 on a `zmm`, else 1. A
label's data is classed `const` (numbers, in a `.rodata*` section), `str` (`.ascii`/`.asciz` of UTF-8 text: a message;
`.ascii` of other bytes, such as Keccak's round constants, is `data`, read data like `const`) or `reloc` (holds
relocations, `.data.rel.ro*`: panic locations, vtables). A label only `lea`d, of any class, is not listed but counted when
it is a panic's operand: on every path through its function from each `lea`, the register is overwritten before any use,
or the path reaches a call or jump to a stop entry (`stopEntries`) before any return or other call (a panic's format
template or argument). Any other label read is data and must be listed, or, a `str` or `reloc` label only `lea`d, be
among the config's `unstated` (a gap the report shows, the contracts' statements to close).

The closure follows `callq SYM` and `jmp SYM` to a function defined in the assembly, and stops (does not enter) at the
runtime's stop entries (`stopEntries`) and the symbols of the runtime's contracts (`Statement/Runtime/*.lean`). A call
through the GOT
(`callq *SYM@GOTPCREL(%rip)`), an indirect call and a call to a symbol the assembly does not define stop there: the
runtime's. `--fnptr` also follows a function whose address a `lea` takes (a closure or a function pointer).

The Lean side: `def <name> ... : List (Label × List UInt8) := ...` in `Statement/**/*.lean` (a table list's labels are
its string literals, its label constants and the lists it names), and `tableAlign`'s two lists in `Statement/Tables.lean`.

With `--tables DUMP` (the output of `lake exe dump-tables`, `Proofs/lean_prover_asm/cli/DumpTables.lean`: list, label,
`tableAlign`, byte count, bytes in hex, per line) the table lists and their alignments are the Lean values, and every
table the config names is compared byte for byte with the assembly's data under its label (`.byte`, `.short`, `.long`,
`.quad`, `.zero`, `.ascii`, up to the next label or section): a wrong size or byte makes the contract's precondition
false at the real call site. A table whose data is relocated (`.quad SYMBOL`) cannot be compared and is reported.

A config entry has `name`, an entry (`entry` a symbol, `entry_def` a Lean `Label` definition, or `entry_match` a unique
suffix or substring), `tables` (list names), and optionally `rcat` (the contract states the round constants, `RcAt`,
which stand for `keccakFTables`), `lines` (a fragment: only the entry's reads and calls at these assembly lines, a
`[first, last]` pair or a list of them for a fragment whose blocks are not contiguous, the closure of its callees
whole), `assumes` (callees, as `entry_match` keys, whose own contracts the contract's proof
takes as hypotheses: the closure stops at them, and their read-only data is their contracts'), `labels` (Lean `Label`
definitions the contract states other than in a list, such as a vtable's slot), `lean` (directories outside
`Statement/` holding the contract's definitions, relative to this script), `clean` (`--fail-on-missing` fails when it
has a missing label or an alignment mismatch) and `note`. The config's `unstated` groups (`class`, `note`, `labels`) are
the `str` and `reloc` labels the contracts read, address only and not as a panic's operand, and do not state yet:
`--fail-on-missing` also fails when one is no longer such a label of any contract.

The config's `jump_tables` entries (`label`, `note`, `targets`) are relative jump tables
(`.long .LBB<n>_<k>-.LJTI<n>_<m>`) a contract states as hypotheses: `--check` fails when the table's entries are not
`targets`, the `k` of each in order.

A contract that states a label's alignment itself (a `(addrOf l).toNat % 16 = 0` beside its bytes, outside `tableAlign`)
has it in the config's `stated_align` entries (`label`, `align`, `note`), one per label. A stated label's alignment is
then the larger of its `tableAlign` and its entry's, and like `tableAlign`'s it is checked against the assembly (the
label's section and the `.p2align`/`.balign` before it): `--fail-on-missing` fails on an entry whose alignment the
assembly does not give, and on an entry no contract both reads and states any more. The `lean` directories' `Label`
and list definitions join the Statement's.
The config's `jump_tables` entries (`label`, `note`, `targets`) are relative jump tables (`.long .LBB<n>_<k>-.LJTI<n>_<m>`) a
contract states as hypotheses: `--check` fails when the table's entries are not `targets`, the `k` of each in order.
"""

import argparse
import collections
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_LEAN = os.path.join(HERE, "..", "..", "ProverAsm", "Statement")

LABEL = re.compile(r"(\.L(?:CPI\d+_\d+|anon\.[0-9a-f]+\.\d+|switch\.table\.[A-Za-z0-9_$.]+?))(?:[+-]\d+)?\(%rip\)")
FUNC_REF = re.compile(r"(_R[A-Za-z0-9_$.]+)(?:[+-]\d+)?\(%rip\)")
VEC = re.compile(r"%([xyz])mm\d+")
ALIGNED_MOVES = {"vmovdqa", "vmovaps", "vmovapd", "vmovdqa32", "vmovdqa64", "vmovntdqa"}
# A legacy SSE mnemonic that takes a memory operand without needing 16-byte alignment.
UNALIGNED = re.compile(
    r"^(movdqu|movups|movupd|movq|movd|movss|movsd|movlps|movhps|movlpd|movhpd|lddqu|cvt.*|pinsr.*|pextr.*|"
    r"pmov[sz]x.*|ucomis[sd]|comis[sd]|.*[sp]?s[sd]|pbroadcast.*|movddup|insertps|extractps|roundss|roundsd)$")
ALIGN_NEEDS = {"x": 16, "y": 32, "z": 64}


# A 64-bit register's names, the names whose write sets all of it, the System V argument and caller-saved registers.
_GP = {"rax": ("eax", "ax", "al", "ah"), "rbx": ("ebx", "bx", "bl", "bh"), "rcx": ("ecx", "cx", "cl", "ch"),
       "rdx": ("edx", "dx", "dl", "dh"), "rsi": ("esi", "si", "sil"), "rdi": ("edi", "di", "dil"),
       "rbp": ("ebp", "bp", "bpl"), "rsp": ("esp", "sp", "spl")}
_GP.update({f"r{k}": (f"r{k}d", f"r{k}w", f"r{k}b") for k in range(8, 16)})
REG_NAMES = {r: (r,) + al for r, al in _GP.items()}
WRITE64 = {r: (r, al[0]) for r, al in _GP.items()}
ARG_REGS = {"rdi", "rsi", "rdx", "rcx", "r8", "r9"}
CALLER_SAVED = ARG_REGS | {"rax", "r10", "r11"}


def reg64(op: str) -> str | None:
    """The 64-bit register a register operand names, or `None`."""
    return next((r for r, ns in REG_NAMES.items() if op.lstrip("%") in ns), None) if op.startswith("%") else None


def split_ops(arg: str) -> list[str]:
    """An instruction's operands, split at the commas outside parentheses."""
    out, depth, cur = [], 0, ""
    for ch in arg:
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
            continue
        depth += ch == "("
        depth -= ch == ")"
        cur += ch
    return out + [cur] if cur.strip() else out


def is_text(bs: bytes) -> bool:
    """The bytes are UTF-8 text: printable, or tab, newline, carriage return."""
    try:
        t = bs.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return all(ch.isprintable() or ch in "\t\n\r" for ch in t)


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
        self.path = path
        # function -> {label -> [kinds set, need, mnemonics set]}
        self.reads: dict[str, dict[str, list]] = {}
        # direct calls and jumps: function -> callee -> lines
        self.calls: dict[str, dict[str, list[int]]] = collections.defaultdict(lambda: collections.defaultdict(list))
        # functions whose address a lea takes: function -> function -> lines
        self.fnptrs: dict[str, dict[str, list[int]]] = collections.defaultdict(lambda: collections.defaultdict(list))
        self.stops: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
        # each function's instructions (mnemonic, operands) and its local labels' positions among them
        self.code: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
        self.locals: dict[str, dict[str, int]] = collections.defaultdict(dict)
        # the `lea`s of each label: (function, label) -> [(position, destination register)]
        self.leas: dict[tuple[str, str], list[tuple[int, str | None]]] = collections.defaultdict(list)
        self.line: dict[str, int] = {}
        # data label -> dict(align, bytes, size, section, cls)
        self.data: dict[str, dict] = {}
        # symbols `.type`d `@object`, and the `_R…(%rip)` operands of each function, kept until the objects are known
        self.objects: set[str] = set()
        self.symrefs: dict[str, list] = collections.defaultdict(list)
        self._parse(path)
        for func, refs in self.symrefs.items():
            for sym, kind, nd, op, n in refs:
                if sym in self.data:
                    r = self.reads[func].setdefault(sym, [set(), 1, set(), []])
                    r[0].add(kind)
                    r[1] = max(r[1], nd)
                    r[2].add(op)
                    r[3].append(n)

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
                        elif kind.strip() == "@object":
                            self.objects.add(sym.strip())
                    elif op == ".size" and label is not None and not arg.startswith(".Lfunc"):
                        sym, _, sz = arg.partition(",")
                        if sym.strip() == label and sz.strip().isdigit():
                            self.data[label]["size"] = int(sz)
                    elif label is not None and op.startswith("."):
                        before = len(self.data[label]["bytes"])
                        self._data_directive(label, op, arg)
                        off += len(self.data[label]["bytes"]) - before
                    elif func is not None and section.startswith(".text") and not op.startswith("."):
                        self._insn(func, op, arg, n)
                    continue
                if func is not None and line.startswith(".LBB") and line.endswith(":"):
                    self.locals[func][line[:-1]] = len(self.code[func])
                    continue
                if line[0] == "." and line.startswith((".LBB", ".Lfunc", ".Ltmp", ".Lcfi", ".Lexception")):
                    continue
                if line.endswith(":") and not line.startswith("#"):
                    name = line[:-1]
                    if name.startswith((".LCPI", ".Lanon.", ".Lswitch.table.")) or (name in self.objects and section.startswith((".rodata", ".data.rel.ro"))):
                        label = name
                        # LLVM aligns the first constant of a run; the next ones sit after the bytes before them
                        eff = min(align, off & -off) if off else align
                        self.data[name] = dict(align=eff, bytes=bytearray(), unknown=False, size=None,
                                               section=section, cls="const", line=n,
                                               obj=not name.startswith(".L"))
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
                s = bytes(arg.strip()[1:-1], "utf-8").decode("unicode_escape").encode("latin-1", "replace")
                # a named object's bytes, and bytes that are not text, are data the compiler printed as a string
                if not d["obj"] and d["cls"] in ("const", "str"):
                    d["cls"] = "str" if is_text(s) and (d["cls"] == "str" or not b) else "data"
                b.extend(s + (b"\0" if op != ".ascii" else b""))
        except ValueError:
            d["unknown"] = True  # a symbol operand: a relocation
            d["cls"] = "reloc"

    def _insn(self, func: str, op: str, arg: str, n: int) -> None:
        pos = len(self.code[func])
        self.code[func].append((op, arg.strip()))
        if op in ("callq", "call", "jmp", "jmpq") or op.startswith("j"):
            target = arg.strip()
            if target.startswith("_R") and "@" not in target and not target.startswith("*"):
                if op in ("callq", "call", "jmp", "jmpq"):
                    self.calls[func][target].append(n)
            elif op in ("callq", "call", "jmpq", "jmp") and not target.startswith(".L"):
                self.stops[func][("got" if "@GOT" in target or "@PLT" in target else "indirect")
                                 if target.startswith("*") or "@" in target else "extern"] += 1
        for m in LABEL.finditer(arg):
            kind = "lea" if op.startswith("lea") else "load"
            if kind == "lea":
                self.leas[(func, m.group(1))].append((pos, reg64(arg.rsplit(",", 1)[-1].strip())))
            r = self.reads[func].setdefault(m.group(1), [set(), 1, set(), []])
            r[0].add(kind)
            r[1] = max(r[1], need(op, arg))
            r[2].add(op)
            r[3].append(n)
        for m in FUNC_REF.finditer(arg):
            self.symrefs[func].append((m.group(1), "lea" if op.startswith("lea") else "load", need(op, arg), op, n))
        if op.startswith("lea"):
            m = FUNC_REF.search(arg)
            if m:
                self.fnptrs[func][m.group(1)].append(n)

    def panic_operand(self, lab: str, readers: list[str], panics: frozenset[str]) -> bool:
        """Every `lea` of `lab` in `readers` is a panic's argument: on every path through its function the register
        it loads is overwritten before any use, or reaches (itself or the value it was used for) a call or jump to a
        stop entry before any return or other call."""
        sites = [(f, p, r) for f in readers for p, r in self.leas.get((f, lab), [])]
        return bool(sites) and len(sites) == sum(len(self.reads[f][lab][3]) for f in readers) and all(
            r is not None and self._dead_or_stop(f, p + 1, r, panics) for f, p, r in sites)

    def _dead_or_stop(self, f: str, start: int, r: str, panics: frozenset[str]) -> bool:
        """Every path from `start` reaches a stop entry, or overwrites `r` before any use; once `r` is used (its value
        escapes), only a stop entry ends the path well: a return, another call or a jump out fails."""
        code, locs, names = self.code[f], self.locals[f], REG_NAMES[r]
        todo, seen = [(start, False)], set()
        while todo:
            i, esc = todo.pop()
            while (i, esc) not in seen:
                seen.add((i, esc))
                if i >= len(code):
                    return False
                op, arg = code[i]
                if op in ("callq", "call", "jmp", "jmpq") and arg in panics:
                    break
                if op == "ud2":
                    break
                if op in ("ret", "retq"):
                    if esc or r == "rax":
                        return False
                    break
                if op in ("callq", "call"):
                    if esc or r in ARG_REGS:
                        return False
                    if r in CALLER_SAVED:
                        break
                    i += 1
                    continue
                if op.startswith("j"):
                    if arg not in locs:
                        return False  # a tail call or an indirect jump
                    if op in ("jmp", "jmpq"):
                        i = locs[arg]
                        continue
                    todo.append((locs[arg], esc))
                    i += 1
                    continue
                if not esc:
                    ops = [o.strip() for o in split_ops(arg)]
                    used = [o for o in ops if any(re.search(rf"%{n}\b", o) for n in names)]
                    if used:
                        if len(used) == 1 and used[0] == ops[-1] and used[0][1:] in WRITE64[r] and (
                                op.startswith(("mov", "lea")) or (op.startswith("xor") and ops[0] == ops[-1])):
                            break
                        esc = True
                i += 1
        return True

    def resolve(self, key: str) -> str:
        if key in self.reads:
            return key
        hits = [f for f in self.reads if f.endswith(key)] or [f for f in self.reads if key in f]
        if len(hits) != 1:
            raise SystemExit(f"{key!r}: {len(hits)} functions match" + "".join(f"\n  {h}" for h in hits[:5]))
        return hits[0]

    def closure(self, entry: str, fnptr: bool = False, stops: frozenset[str] = frozenset(),
                lines: list[tuple[int, int]] | None = None) -> tuple[list[str], set[str]]:
        """The functions reachable from `entry`, and the stop functions met (not entered). With `lines`, only the
        calls of `entry` inside those ranges of assembly lines count."""
        def inside(ls: list[int]) -> bool:
            return lines is None or any(a <= l <= b for l in ls for a, b in lines)

        seen = {entry}
        met: set[str] = set()
        todo = [entry]
        while todo:
            f = todo.pop()
            edges = dict(self.calls.get(f, {}))
            if fnptr:
                edges.update(self.fnptrs.get(f, {}))
            for g, ls in edges.items():
                if f == entry and not inside(ls):
                    continue
                if g in stops:
                    met.add(g)
                elif g in self.reads and g not in seen:
                    seen.add(g)
                    todo.append(g)
        return sorted(seen, key=lambda s: self.line[s]), met

    def labels_of(self, funcs: list[str], entry: str | None = None,
                  lines: list[tuple[int, int]] | None = None) -> dict[str, dict]:
        """label -> kinds, the greatest alignment needed, mnemonics, readers; `entry`'s reads only inside `lines`."""
        out: dict[str, dict] = {}
        for f in funcs:
            for lab, (kinds, nd, mns, ls) in self.reads[f].items():
                if f == entry and lines is not None and not any(a <= l <= b for l in ls for a, b in lines):
                    continue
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
    def __init__(self, root: str, extra: list[str] = ()) -> None:
        self.consts: dict[str, str] = {}  # `def n : Label := "…"`
        self.lists: dict[str, dict] = {}  # name -> labels, other lists, file
        self.align: dict[int, set[str]] = {}
        self.root = root
        self.dump: dict[str, list[tuple[str, int, bytes]]] = {}
        self._stops: frozenset[str] | None = None
        for r in [root, *extra]:
            files = []
            for dp, _, fs in os.walk(r):
                files += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
            if not files:
                raise SystemExit(f"no Lean files under {r}")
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

    def stop_entries(self) -> frozenset[str]:
        """`stopEntries` (`Runtime/Basic.lean`): the entries that do not return."""
        with open(os.path.join(self.root, "Runtime", "Basic.lean"), encoding="utf-8") as h:
            m = re.search(r"def stopEntries.*?\]", self._strip(h.read()), re.S)
        return frozenset(re.findall(r'"([^"]+)"', m.group(0))) if m else frozenset()

    def stops(self) -> frozenset[str]:
        """The functions the closure stops at: `stopEntries` (`Runtime/Basic.lean`) and the symbols of the runtime's
        contracts (`Runtime/*.lean`)."""
        if self._stops is None:
            found: set[str] = set()
            rt = os.path.join(self.root, "Runtime")
            for f in sorted(os.listdir(rt)):
                with open(os.path.join(rt, f), encoding="utf-8") as h:
                    code = self._strip(h.read())
                found |= set(re.findall(r'"(_R[A-Za-z0-9_]+)"', code))
                m = re.search(r"def stopEntries.*?\]", code, re.S)
                if m:
                    found |= set(re.findall(r'"([^"]+)"', m.group(0)))
            self._stops = frozenset(found)
        return self._stops

    def load_dump(self, path: str) -> None:
        with open(path, encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                name, label, align, size, hx = line.rstrip("\n").split("\t")
                data = bytes.fromhex(hx)
                if len(data) != int(size):
                    raise SystemExit(f"{path}: {name} {label}: {size} bytes but {len(data)} in hex")
                self.dump.setdefault(name, []).append((label, int(align), data))

    def table_align(self, label: str) -> int:
        for entries in self.dump.values():
            for lab, al, _ in entries:
                if lab == label:
                    return al
        return next((n for n, ls in self.align.items() if label in ls), 1)

    def labels(self, name: str, seen: set[str] | None = None) -> set[str]:
        if name in self.dump:
            return {lab for lab, _, _ in self.dump[name]}
        if self.dump:
            raise SystemExit(f"Lean table list {name!r} is not in the dump of dump-tables (add it to DumpTables.lean)")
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
        for lab, (kinds, nd, mns, _) in sorted(labs.items()):
            print(f"{f}\t{lab}\t{'+'.join(sorted(kinds))}\t{nd}\t{' '.join(sorted(mns))}\t"
                  f"{asm.data[lab]['align'] if lab in asm.data else '?'}\t{hexbytes(asm.data[lab]) if lab in asm.data else ''}")


def mode_closure(asm: Asm, lean: Lean, key: str, fnptr: bool) -> None:
    entry = asm.resolve(key)
    fs, met = asm.closure(entry, fnptr, lean.stops())
    labs = asm.labels_of(fs)
    print(f"# Closure of `{entry}`\n\n{len(fs)} functions, {len(labs)} labels read, {len(met)} stop functions met.\n")
    for lab, info in sorted(labs.items()):
        print(f"- {label_row(asm, lab, info)}")


def check_one(asm: Asm, lean: Lean, c: dict, fnptr: bool, unstated: set[str],
              stated_align: dict[str, int]) -> tuple[str, dict]:
    if "entry" in c:
        entry = asm.resolve(c["entry"])
    elif "entry_match" in c:
        entry = asm.resolve(c["entry_match"])
    else:
        entry = asm.resolve(lean.consts[c["entry_def"]])
    frag = None
    if "lines" in c:
        ls = c["lines"]
        frag = [tuple(r) for r in ls] if ls and isinstance(ls[0], list) else [tuple(ls)]
    assumed = frozenset(asm.resolve(a) for a in c.get("assumes", []))
    fs, met = asm.closure(entry, fnptr, lean.stops() | assumed, frag)
    labs = asm.labels_of(fs, entry, frag)
    panics = lean.stop_entries()
    stated: set[str] = lean.labels("keccakFTables") if c.get("rcat") else set()
    for name in c["tables"]:
        stated |= lean.labels(name)
    stated |= {lean.consts[name] for name in c.get("labels", [])}
    missing, addr_only, mism, underalign, gaps, aligned = [], collections.Counter(), [], [], [], []
    for lab, info in sorted(labs.items(), key=lambda kv: asm.data.get(kv[0], {}).get("line", 0)):
        d = asm.data.get(lab)
        cls = d["cls"] if d else "?"
        if lab in stated:
            al = max(lean.table_align(lab), stated_align.get(lab, 1))
            if lab in stated_align:
                aligned.append(lab)
            if info["need"] > al:
                mism.append((lab, info["need"], al))
            if d and al > d["align"]:
                underalign.append((lab, al, d["align"]))
            continue
        if info["kinds"] == {"lea"} and asm.panic_operand(lab, info["readers"], panics):
            addr_only[cls] += 1
            continue
        if info["kinds"] == {"lea"} and cls in ("str", "reloc") and lab in unstated:
            gaps.append(lab)
            continue
        missing.append(lab)
    unread = sorted(stated - set(labs))
    res = dict(met=len(met), entry=entry, funcs=len(fs), labels=len(labs), missing=missing, mism=mism,
               under=underalign, unread=unread, gaps=gaps, aligned=aligned, clean=bool(c.get("clean")))
    out = [f"## {c['name']}", "", f"- entry `{entry}`; closure {len(fs)} functions, {len(labs)} labels read; "
           f"{len(met)} stop functions met"]
    if frag:
        out.append("- fragment: the entry's reads and calls at assembly lines "
                   f"{', '.join(f'{a} to {b}' for a, b in frag)} only")
    if assumed:
        out.append(f"- callees whose own contracts it assumes (not entered): "
                   + ", ".join(f"`{short(a)}`" for a in sorted(assumed)))
    out.append(f"- Lean lists: {', '.join(f'`{t}`' for t in c['tables']) or 'none'}"
               f"{' and the round constants (`RcAt`)' if c.get('rcat') else ''}"
               f"{''.join(f', `{n}`' for n in c.get('labels', []))} ({len(stated)} labels)")
    if c.get("note"):
        out.append(f"- note: {c['note']}")
    out.append(f"- **missing from the lists: {len(missing)}**; panic operands (not listed): {dict(addr_only)}")
    for lab in missing:
        out.append(f"  - {label_row(asm, lab, labs[lab])}; read in `{short(labs[lab]['readers'][0])}`")
    out.append(f"- not stated yet (`unstated`): {len(gaps)}" + (": " + ", ".join(f"`{g}`" for g in gaps) if gaps else ""))
    if aligned:
        out.append(f"- alignment stated by the contract (`stated_align`): " + ", ".join(
            f"`{lab}` {stated_align[lab]}" for lab in aligned))
    out.append(f"- **alignment mismatches (needed > stated alignment): {len(mism)}**")
    for lab, nd, ta in mism:
        out.append(f"  - `{lab}` needs {nd}, stated {ta}; {label_row(asm, lab, labs[lab])}")
    out.append(f"- stated alignment above the assembly's `.p2align`: {len(underalign)}")
    for lab, ta, pa in underalign:
        out.append(f"  - `{lab}` stated {ta}, `.p2align` {pa}")
    out.append(f"- listed but not read in the closure: {len(unread)}"
               + (": " + ", ".join(f"`{u}`" for u in unread) if unread else ""))
    out.append("")
    return "\n".join(out), res


def short(sym: str, n: int = 90) -> str:
    return sym if len(sym) <= n else sym[:n] + "…"


def check_bytes(asm: Asm, lean: Lean, names: list[str]) -> tuple[list[str], list[str]]:
    """The lines of the byte comparison of the lists `names` with the assembly's data, and the mismatches among them."""
    lines, bad, seen = [], [], set()
    for name in names:
        for lab, _, want in lean.dump[name]:
            if (name, lab) in seen:
                continue
            seen.add((name, lab))
            d = asm.data.get(lab)
            if d is None:
                msg = f"`{name}` `{lab}`: no data under the label in the assembly"
            elif d["unknown"]:
                lines.append(f"- `{name}` `{lab}`: relocated data, not comparable")
                continue
            else:
                got = bytes(d["bytes"])
                if got == want:
                    lines.append(f"- `{name}` `{lab}`: {len(want)} bytes equal")
                    continue
                at = next((i for i in range(min(len(got), len(want))) if got[i] != want[i]), min(len(got), len(want)))
                msg = (f"`{name}` `{lab}`: Lean {len(want)} bytes `{want[:48].hex()}`, assembly {len(got)} bytes "
                       f"`{got[:48].hex()}`, first difference at byte {at}")
            lines.append(f"- **MISMATCH** {msg}")
            bad.append(msg)
    return lines, bad


def check_jump_tables(asm: Asm, tables: list[dict]) -> tuple[list[str], list[str]]:
    """Each jump table's entries in the assembly against the config's `targets`."""
    with open(asm.path, encoding="utf-8") as f:
        text = [ln.strip() for ln in f]
    lines, bad = [], []
    for t in tables:
        lab = t["label"]
        m = re.fullmatch(r"\.LJTI(\d+)_\d+", lab)
        if m is None or f"{lab}:" not in text:
            msg = f"`{lab}`: no jump table under the label in the assembly"
            lines.append(f"- **MISMATCH** {msg}")
            bad.append(msg)
            continue
        got = []
        for ln in text[text.index(f"{lab}:") + 1:]:
            e = re.fullmatch(r"\.long\s+\.LBB" + m.group(1) + r"_(\d+)-" + re.escape(lab), ln)
            if e is None:
                break
            got.append(int(e.group(1)))
        if got == t["targets"]:
            lines.append(f"- `{lab}`: {len(got)} targets equal")
        else:
            msg = f"`{lab}`: config targets {t['targets']}, assembly {got}"
            lines.append(f"- **MISMATCH** {msg}")
            bad.append(msg)
    return lines, bad


def mode_check(asm: Asm, lean: Lean, config: str, out: str | None, fnptr: bool, fail: bool) -> int:
    with open(config, encoding="utf-8") as f:
        cfg = json.load(f)
    contracts = cfg["contracts"]
    unstated = {lab for g in cfg.get("unstated", []) for lab in g["labels"]}
    seen_gaps: set[str] = set()
    stated_align: dict[str, int] = {}
    for e in cfg.get("stated_align", []):
        if e["label"] in stated_align:
            raise SystemExit(f"{config}: `stated_align` lists {e['label']} twice")
        stated_align[e["label"]] = int(e["align"])
    seen_aligned: set[str] = set()
    parts = ["# Read-only data closure report", "",
             "Per contract: the labels its entry's closure reads (stopping at the runtime's stop entries and contracts) "
             "that its Lean table lists lack, and the alignment mismatches against `tableAlign`. `clean` contracts "
             "are the ones `--fail-on-missing` guards.", "",
             "| contract | functions | labels read | stops met | missing | unstated | align mismatches | clean |",
             "|---|---|---|---|---|---|---|---|"]
    bodies, bad = [], []
    for c in contracts:
        text, r = check_one(asm, lean, c, fnptr, unstated, stated_align)
        seen_gaps |= set(r["gaps"])
        seen_aligned |= set(r["aligned"])
        parts.append(f"| {c['name']} | {r['funcs']} | {r['labels']} | {r['met']} | {len(r['missing'])} | "
                     f"{len(r['gaps'])} | {len(r['mism'])} | {'yes' if r['clean'] else ''} |")
        bodies.append(text)
        if r["clean"] and (r["missing"] or r["mism"]):
            bad.append(f"{c['name']}: {len(r['missing'])} missing ({', '.join(r['missing'][:6])}), "
                       f"{len(r['mism'])} alignment mismatches")
    stale = sorted(unstated - seen_gaps)
    if stale:
        bad.append(f"`unstated` labels no contract reads unstated, address only and not as a panic's operand "
                   f"(drop them): {', '.join(stale)}")
    stale_al = sorted(set(stated_align) - seen_aligned)
    if stale_al:
        bad.append(f"`stated_align` labels no contract both reads and states (drop them): {', '.join(stale_al)}")
    for lab, al in sorted(stated_align.items()):
        d = asm.data.get(lab)
        if d is None:
            bad.append(f"`stated_align` {lab}: no data under the label in the assembly")
        elif al > d["align"]:
            bad.append(f"`stated_align` {lab}: stated {al}, the assembly gives {d['align']} "
                       f"(section `{d['section']}`, line {d['line']})")
    jt_lines, jt_bad = check_jump_tables(asm, cfg.get("jump_tables", []))
    if jt_lines:
        bodies += ["## Jump tables against the assembly", ""] + jt_lines + [""]
    bad += jt_bad
    byte_bad: list[str] = []
    if lean.dump:
        names = sorted(lean.dump)  # every list the dump holds, the config's among them
        byte_lines, byte_bad = check_bytes(asm, lean, names)
        bodies += ["## Table bytes against the assembly's data", "",
                   f"{len(byte_bad)} mismatches in the lists {', '.join(f'`{n}`' for n in names)}.", ""] + byte_lines + [""]
    gap_lines = [f"## Not stated yet (`unstated`): {len(unstated)}", ""] + [
        f"- {g['class']} ({len(g['labels'])}), {g['note']}: {', '.join(f'`{lab}`' for lab in g['labels'])}"
        for g in cfg.get("unstated", [])] + [""]
    report = "\n".join(parts + [""] + bodies + gap_lines)
    print(report)
    if out:
        with open(out, "w", encoding="utf-8") as f:
            f.write(report + "\n")
    if fail and byte_bad:
        print("rodata-closure: a table's size or bytes differ from the assembly's:\n  " + "\n  ".join(byte_bad),
              file=sys.stderr)
    if fail and bad:
        print("rodata-closure: contracts expected clean are not:\n  " + "\n  ".join(bad), file=sys.stderr)
    return 1 if fail and (bad or byte_bad) else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("asm")
    ap.add_argument("--lean", default=DEFAULT_LEAN)
    ap.add_argument("--fnptr", action="store_true")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--functions", action="store_true")
    g.add_argument("--closure")
    g.add_argument("--check")
    ap.add_argument("--out")
    ap.add_argument("--tables", help="the output of `lake exe dump-tables`: the Lean lists, alignments and bytes")
    ap.add_argument("--fail-on-missing", action="store_true",
                    help="exit 1 when a contract marked clean in the config has a missing label or an alignment mismatch")
    a = ap.parse_args()
    asm = Asm(a.asm)
    if a.functions:
        mode_functions(asm)
    elif a.closure:
        mode_closure(asm, Lean(a.lean), a.closure, a.fnptr)
    else:
        with open(a.check, encoding="utf-8") as f:
            roots = sorted({r for c in json.load(f)["contracts"] for r in c.get("lean", [])})
        lean = Lean(a.lean, [os.path.join(HERE, r) for r in roots])
        if a.tables:
            lean.load_dump(a.tables)
        return mode_check(asm, lean, a.check, a.out, a.fnptr, a.fail_on_missing)
    return 0


if __name__ == "__main__":
    sys.exit(main())
