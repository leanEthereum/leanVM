#!/usr/bin/env python3
"""Carries the proofs' names from one ingest of the binary to the next, when the ingest's names change.

Usage:
  rename-ingest.py map OLD.s OLD_CODE NEW.s NEW_CODE OUT.json   match the two programs' names
  rename-ingest.py apply MAP.json FILE...                        rename in Lean files, in place

`OLD_CODE` and `NEW_CODE` are the `X86/Code` directories `lake exe ingest` wrote from `OLD.s` and `NEW.s`. Two
functions match when their symbols' demangled names without crate disambiguators and their instantiating crates agree
(the key the ingest names a function by); two data symbols likewise; a local data label (`.LCPI`, `.LJTI`, `.Lanon`,
`.Lswitch`) by its contents, the labels and symbols it names compared by their keys. `map` writes the renames and, per
function, whether its new `X86/Code/F/<Fn>.lean` is the old one renamed (`same`) or not (`changed`); `removed` and
`added` list the unmatched. `apply` rewrites `X86.Code.F.<Old>` (and `X86/Code/F/<Old>`), `X86.Code.Loc`, function
labels `.L<Old>_<b>`, symbols and data labels inside string literals.
"""

import hashlib
import json
import os
import re
import subprocess
import sys

DATA_DIRECTIVES = (".byte", ".short", ".value", ".word", ".long", ".quad", ".ascii", ".asciz", ".zero")
LTOKEN = re.compile(r"(?<![A-Za-z0-9_.])\.L[A-Za-z0-9_.$]*")
SYMTOKEN = re.compile(r"(?<![A-Za-z0-9_.$])_R[A-Za-z0-9_]+")


def demangle(names):
    names = list(names)
    out = subprocess.run(["c++filt"], input="\n".join(names) + "\n", capture_output=True, text=True, check=True)
    return dict(zip(names, out.stdout.split("\n")[: len(names)]))


def key_of(d):
    """The demangled name without crate disambiguators (`alloc[7f73...]`) or legacy hash, as `keyOf` in the ingest."""
    s = re.sub(r"(?<=[A-Za-z0-9_])\[[0-9a-f]{1,16}\]", "", d)
    return re.sub(r"::h[0-9a-f]{16}$", "", s)


def b62(c):
    if c.isdigit():
        return ord(c) - 48
    if "a" <= c <= "z":
        return ord(c) - 87
    if "A" <= c <= "Z":
        return ord(c) - 29
    return None


def crate_root_at(s, p):
    if p >= len(s) or s[p] != "C":
        return None
    i = p + 1
    if i < len(s) and s[i] == "s":
        i += 1
        while i < len(s) and b62(s[i]) is not None:
            i += 1
        if i >= len(s) or s[i] != "_":
            return None
        i += 1
    j = i
    while j < len(s) and s[j].isdigit():
        j += 1
    if j == i or int(s[i:j]) == 0:
        return None
    n = int(s[i:j])
    if j < len(s) and s[j] == "_":
        j += 1
    if j + n > len(s):
        return None
    return s[j:j + n], j + n


def inst_crate(sym):
    """A v0 symbol's instantiating crate, as `instCrate` in the ingest."""
    if len(sym) < 3:
        return ""
    if sym[-1] == "_":
        j = len(sym) - 1
        while j > 0 and sym[j - 1].isalnum() and sym[j - 1] != "B":
            j -= 1
        if j > 0 and sym[j - 1] == "B" and all(b62(c) is not None for c in sym[j:-1]):
            v = 0
            if j != len(sym) - 1:
                for c in sym[j:-1]:
                    v = 62 * v + b62(c)
                v += 1
            r = crate_root_at(sym, v + 2)
            if r:
                return r[0]
    for q in range(len(sym) - 1, -1, -1):
        r = crate_root_at(sym, q)
        if r and r[1] == len(sym):
            return r[0]
    return ""


class Asm:
    def __init__(self, path):
        self.lines = open(path).read().split("\n")
        self.fn_index = {}  # n -> symbol
        self.funcs = set()
        for i in range(len(self.lines) - 1):
            a, b = self.lines[i].strip(), self.lines[i + 1].strip()
            if a.endswith(":") and b.startswith(".Lfunc_begin") and b.endswith(":"):
                self.fn_index[int(b[len(".Lfunc_begin"):-1])] = a[:-1]
                self.funcs.add(a[:-1])
        self.data = {}  # label -> (writable, align, body)
        in_data = writable = False
        for i, raw in enumerate(self.lines):
            t = raw.strip().replace("\t", " ")
            w = t.split(" ")
            d = w[0] if w else ""
            if d == ".section":
                name = t[len(".section"):].strip().split(",")[0].strip()
                in_data = not (name.startswith(".text") or name.startswith(".debug") or name in (".note.GNU-stack", ".comment"))
                writable = name in (".data", ".bss") or name.startswith(".bss.") or (
                    name.startswith(".data.") and not name.startswith(".data.rel.ro"))
            elif d == ".text":
                in_data = False
            elif d in (".data", ".bss"):
                in_data = writable = True
            elif in_data and t.endswith(":") and " " not in t:
                body = []
                for x in self.lines[i + 1:]:
                    x = x.strip()
                    if not x:
                        continue
                    if x.replace("\t", " ").split(" ")[0] not in DATA_DIRECTIVES:
                        break
                    body.append(x.replace("\t", " "))
                align = 0
                for x in reversed(self.lines[:i]):
                    xs = x.strip().replace("\t", " ").split(" ")
                    if xs[0] == ".p2align":
                        align = max(align, int(xs[1].split(",")[0]))
                    elif xs[0] and xs[0] not in (".section", ".type", ".globl", ".size", ".prefalign", ".weak"):
                        break
                self.data[t[:-1]] = (writable, align, body)
        self.dem = demangle(sorted(s for s in list(self.funcs) + list(self.data) if s.startswith("_R")))
        self._canon = {}

    def key(self, sym):
        if sym.startswith("_R"):
            return key_of(self.dem.get(sym, sym)) + "@" + inst_crate(sym)
        return sym

    def local(self, t):
        """A function-local label's key, or None."""
        for pre in (".LBB", ".LCPI", ".LJTI"):
            m = re.fullmatch(re.escape(pre) + r"(\d+)_(\d+)", t)
            if m and int(m.group(1)) in self.fn_index:
                return f"{pre}[{self.key(self.fn_index[int(m.group(1))])}]{m.group(2)}"
        return None

    def canon(self, label, stack=()):
        if label in self._canon:
            return self._canon[label]
        if label in stack:
            return "?"
        w, a, body = self.data[label]

        def tok(m):
            t = m.group(0)
            loc = self.local(t)
            if loc:
                return loc
            if t in self.data:
                return "D" + self.canon(t, stack + (label,))
            return t

        lines = [SYMTOKEN.sub(lambda m: "S" + self.key(m.group(0)), LTOKEN.sub(tok, x)) for x in body]
        h = hashlib.sha256(f"{w}|{a}|{chr(10).join(lines)}".encode()).hexdigest()[:24]
        if not stack:
            self._canon[label] = h
        return h


def code_names(code):
    """Lean name -> symbol, from `X86/Code/F/*.lean`."""
    out = {}
    for f in os.listdir(os.path.join(code, "F")):
        if f.endswith(".lean"):
            m = re.search(r'^def sym : String := "([^"]*)"', open(os.path.join(code, "F", f)).read(), re.M)
            out[f[:-5]] = m.group(1)
    return out


def data_names(code):
    """Assembly label -> program label, from `X86/Code/Data.lean`'s docs (labels unrenamed when there is no pair)."""
    out = {}
    for m in re.finditer(r"/-- `([^`]*)` \(`([^`]*)` in the assembly\)\. -/", open(os.path.join(code, "Data.lean")).read()):
        out[m.group(2)] = m.group(1)
    return out


def build_map(old_s, old_code, new_s, new_code, out):
    old, new = Asm(old_s), Asm(new_s)
    on, nn = code_names(old_code), code_names(new_code)
    nkey = {}
    for name, sym in nn.items():
        nkey.setdefault(new.key(sym), []).append((name, sym))
    fns, removed, status = {}, [], {}
    syms = {}
    matched_new = set()
    for name, sym in sorted(on.items()):
        c = nkey.get(old.key(sym), [])
        if len(c) != 1:
            removed.append(name)
            continue
        fns[name] = c[0][0]
        syms[sym] = c[0][1]
        matched_new.add(c[0][0])
    # An unmatched function whose instantiating crate moved (its caller is now in another crate): by the demangled name
    # alone, when one unmatched function of each side has it.
    base = lambda a, sym: a.key(sym).rsplit("@", 1)[0]
    left = {}
    for name in set(nn) - matched_new:
        left.setdefault(base(new, nn[name]), []).append(name)
    olds = {}
    for name in removed:
        olds.setdefault(base(old, on[name]), []).append(name)
    for k, os_ in olds.items():
        if len(os_) == 1 and len(left.get(k, [])) == 1:
            fns[os_[0]] = left[k][0]
            syms[on[os_[0]]] = nn[left[k][0]]
            matched_new.add(left[k][0])
            removed.remove(os_[0])
    added = sorted(set(nn) - matched_new)
    # Data symbols (statics) by key.
    nds = {}
    for l in new.data:
        if l.startswith("_R"):
            nds.setdefault(new.key(l), []).append(l)
    for l in old.data:
        if l.startswith("_R") and len(nds.get(old.key(l), [])) == 1:
            syms[l] = nds[old.key(l)][0]
    # Local data labels by contents.
    nlab = data_names(new_code)
    by_canon = {}
    for l in new.data:
        if l.startswith(".L") and not l.startswith(".Lsec_end"):
            by_canon.setdefault(new.canon(l), []).append(l)
    labels, ambiguous = {}, []
    new_index = {sym: n for n, sym in new.fn_index.items()}
    for l in old.data:
        if not l.startswith(".L") or l.startswith(".Lsec_end"):
            continue
        # A constant pool or jump table: the matched function's of the same number.
        m = re.fullmatch(r"\.(LCPI|LJTI)(\d+)_(\d+)", l)
        if m and int(m.group(2)) in old.fn_index and old.fn_index[int(m.group(2))] in syms:
            nl = f".{m.group(1)}{new_index[syms[old.fn_index[int(m.group(2))]]]}_{m.group(3)}"
            if nl in new.data:
                labels[l] = nlab.get(nl, nl)
                continue
        c = by_canon.get(old.canon(l), [])
        if c:
            if len(c) > 1:
                ambiguous.append(l)
            labels[l] = nlab.get(c[0], c[0])
    # Each matched function's code: the old file renamed against the new one, the header's doc aside.
    rn = Renamer({"functions": fns, "symbols": syms, "labels": labels})
    for o, n in fns.items():
        a = open(os.path.join(old_code, "F", o + ".lean")).read()
        b = open(os.path.join(new_code, "F", n + ".lean")).read()
        strip = lambda s: re.sub(r"^`.*` \(`.*`\), written by `lake exe ingest`\.$", "", s, flags=re.M)
        status[o] = "same" if strip(rn.apply(a)) == strip(b) else "changed"
    json.dump({"functions": fns, "status": status, "removed": removed, "added": added, "symbols": syms,
               "labels": labels, "ambiguous": ambiguous}, open(out, "w"), indent=1, sort_keys=True)
    counts = {}
    for v in status.values():
        counts[v] = counts.get(v, 0) + 1
    print(f"functions: {counts}, removed {len(removed)}, added {len(added)}; symbols {len(syms)}; labels {len(labels)}"
          f" ({len(ambiguous)} ambiguous)")


# A string literal with a gap (`\\`, a newline and indentation), which can split a symbol over lines.
GAPPED = re.compile(r'"(?:[^"\\\n]|\\[^\n])*\\\n[ \t]*(?:[^"\\\n]|\\[^\n]|\\\n[ \t]*)*"')
GAP = re.compile(r'\\\n[ \t]*')


class Renamer:
    def __init__(self, m):
        self.fns = m["functions"]
        self.syms = m["symbols"]
        self.labels = m["labels"]
        alt = "|".join(sorted(map(re.escape, self.fns), key=len, reverse=True)) or "(?!x)x"
        self.mod = re.compile(r"(X86[./]Code[./](?:F|Loc)[./])(" + alt + r")(?![A-Za-z0-9_'])")
        self.blk = re.compile(r'(?<=["`\s])\.L(' + alt + r")_(\d+)(?![A-Za-z0-9_])")
        self.tok = re.compile(r'(?<![A-Za-z0-9_.])(\.L[A-Za-z0-9_.]+|_R[A-Za-z0-9_]+)')

    def gapped(self, lit):
        """A string literal with gaps renamed as one string, cut again at its pieces' lengths (the last takes the rest)."""
        pieces = GAP.split(lit)
        gaps = GAP.findall(lit)
        whole = "".join(pieces)
        new = self.apply(whole)
        if new == whole:
            return lit
        out, at = "", 0
        for k, (p, g) in enumerate(zip(pieces, gaps)):
            out += new[at:at + len(p)] + g
            at += len(p)
        return out + new[at:]

    def apply(self, text):
        text = GAPPED.sub(lambda m: self.gapped(m.group(0)), text)
        text = self.mod.sub(lambda m: m.group(1) + self.fns[m.group(2)], text)
        text = self.blk.sub(lambda m: f".L{self.fns[m.group(1)]}_{m.group(2)}", text)
        return self.tok.sub(lambda m: self.syms.get(m.group(1), self.labels.get(m.group(1), m.group(1))), text)


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == "map" and len(sys.argv) == 7:
        build_map(*sys.argv[2:])
    elif len(sys.argv) >= 3 and sys.argv[1] == "apply":
        rn = Renamer(json.load(open(sys.argv[2])))
        n = 0
        for f in sys.argv[3:]:
            a = open(f).read()
            b = rn.apply(a)
            if a != b:
                open(f, "w").write(b)
                n += 1
        print(f"{n} files renamed")
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
