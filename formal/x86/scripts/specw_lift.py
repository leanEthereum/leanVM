#!/usr/bin/env python3
"""Draft a pilot's theorems with confined steps (`SpecW`, `X86/Cfg/SpecW.lean`).

    specw_lift.py SRC.lean --names a,b,c --window 'Wt m' [--rename d,e]

prints the theorems `a`, `b`, `c` of SRC (each with its docstring), renamed `aW`, `bW`, `cW`, with:
- `Eventually (stepX)` (or `step1 Host.exe`) -> `Eventually (wstep (WINDOW))`;
- `Eventually.bind/.mono` -> `.bindW/.monoW`;
- `Sym.loop` over `wstep (WINDOW)`;
- `walk_then`/`walk_cases` -> `walk_thenW`/`walk_casesW`, a `(COV)` hole after the return argument (the leaves'
  write cover: `⟨written_box ..., ..., trivial⟩`, one per leaf);
- `walk_leaves` -> `walk_leavesW` (`X86/Cfg/SpecWTac.lean`), a `(COV)` hole after the environment's `WF`;
- `div_ok` -> `div_okW`, a `(COV)` hole for the state's writes; `run_reaches` -> `run_reachesW`, a `(COV)` hole;
- `rep_movsb_ok`/`rep_stosb_ok` -> `..._okW`, a `(WIN)` hole for the destination inside the window;
- `CallFrame.step`/`call_leaf` -> `CallFrame.stepW`/`call_leafW`, a `(WIN)` hole for the callee's window inside
  the caller's.
References to the names and to `--rename` (already lifted theorems) get the `W` suffix. A named argument
`(x := e)` does not count as a position.

`--spec NAME` also turns `Spec E A.Pre A.Post` into `SpecW E A.Pre A.NAME A.Post` (callee hypotheses) and
`Spec E Pre Post` into `SpecW E Pre NAME Post` (the statement). `--cov TEMPLATE` fills each walk's `(COV)` with
TEMPLATE, `{w}` the walk's name (e.g. `(allWithin_cov {w} {w}_w hcov)`), and `--walks SRC` prints, first, a
`{w}_w : allWithin (run ...) (LIM) = true` per walk the lifted theorems use, from SRC's `sym_walk`s (LIM by hand).
`--win EXPR` fills every `(WIN)`. `--local` (with `--walks`) re-runs each `sym_walk` the theorems use in the new
module as `{w}L` (a walk's states do not unfold in another module, so a `rfl` on them fails there), with copies of
SRC's `decide +kernel` theorems about it (`{w}_x` becomes `{w}L_x`, another name gets an `L`); the module then
needs `public meta import` of the code and of `X86.Sym`. Often `--local` is not needed: a leaf's write facts decided
in the pilot's module (`w_ww`, a `writesWithin` conjunct, `S.mem == []`) apply as they are (`written_box`,
`written_none`), and a walk with a leaf lacking one takes a fresh `allWithin` decision in the new module (`--walks`),
which needs no `meta import`. A filled `(COV)` or `(WIN)` starts a new line when its line passes 120 characters.

`--x R` lifts to `SpecWX R` (`X86/Cfg/SpecWX.lean`, the machine's step with external functions, `R` the oracle's
region, e.g. `Alloc.Reg`): `wstepX R (WINDOW)`, `.bindWX/.monoWX`, `walk_thenWX`/`walk_casesWX`, `call_leafWX`,
`CallFrame.stepWX`, `SpecWX R`.
"""
import argparse
import re

TOP = re.compile(r'^((theorem|def|abbrev|structure|end|section|variable|namespace|open|omit|lemma|instance)\b|/--|@\[)')
OPEN = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}
# Marks a filled hole, a place `wrap` may break a line.
MARK = '\x01'


def blocks(src):
    """Top-level declarations: (theorem name or None, text), each with its leading docstring and attributes."""
    out, cur, name = [], [], None
    for ln in src.split('\n'):
        if TOP.match(ln) and cur:
            lead = all(c.startswith(('/--', '@[')) or not TOP.match(c) for c in cur) and \
                cur[0].startswith(('/--', '@['))
            if not (lead and not ln.startswith('/--')):
                out.append((name, '\n'.join(cur)))
                cur, name = [], None
        m = re.match(r'^theorem\s+([^\s{(\[:]+)', ln)
        if m:
            name = m.group(1)
        cur.append(ln)
    if cur:
        out.append((name, '\n'.join(cur)))
    return out


def named_at(s, i):
    """Whether the argument at `i` is a named one, `(x := e)`."""
    return re.match(r'\(\s*[\w.]+\s*:=', s[i:]) is not None


def skip_arg(s, i):
    """Index past one positional argument starting at or after `i` (whitespace and named arguments skipped)."""
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s) or not named_at(s, i):
            break
        i = skip_one(s, i)
    return skip_one(s, i)


def skip_one(s, i):
    """Index past the argument at `i`."""
    if s[i] in OPEN:
        depth, j = 0, i
        stack = []
        while j < len(s):
            c = s[j]
            if c in OPEN:
                stack.append(OPEN[c])
            elif stack and c == stack[-1]:
                stack.pop()
                if not stack:
                    return j + 1
            j += 1
        return j
    j = i
    while j < len(s) and not s[j].isspace() and s[j] not in ')]}⟩,':
        j += 1
    return j


def insert_after(s, token, new, nargs, hole, cov=None):
    """`token` -> `new` outside comments, `hole` (or the `cov` template) after its `nargs` positional arguments."""
    parts = re.split(r'(/--.*?-/|--[^\n]*)', s, flags=re.S)
    if len(parts) > 1:
        return ''.join(insert_after(x, token, new, nargs, hole, cov) if k % 2 == 0 else x
                       for k, x in enumerate(parts))
    out, i = [], 0
    pat = re.compile(r'\b' + re.escape(token) + r'(?![\w.])')
    while True:
        m = pat.search(s, i)
        if not m:
            out.append(s[i:])
            return ''.join(out)
        out.append(s[i:m.start()] + new)
        j = m.end()
        starts = []
        for _ in range(nargs):
            k = j
            while s[k].isspace() or named_at(s, k):
                k = skip_one(s, k) if named_at(s, k) else k + 1
            starts.append(k)
            j = skip_arg(s, j)
        h = hole
        if cov and len(starts) > 1:
            w = s[starts[1]:skip_one(s, starts[1])]
            if re.fullmatch(r'[a-gi-zA-Z]\w*', w):
                h = MARK + cov.replace('{w}', w)
        out.append(s[m.end():j] + ' ' + h)
        i = j


def lift(text, names, window, spec=None, cov=None, win=None, x=None):
    parts = re.split(r'(/--.*?-/|--[^\n]*)', text, flags=re.S)
    for k in range(0, len(parts), 2):
        for n in names:
            parts[k] = re.sub(r'(?<![\w.`])' + re.escape(n) + r'(?![\w`])', n + 'W', parts[k])
    text = ''.join(parts)
    for src in ('Eventually (step1 Host.exe)', 'Eventually (stepX)', 'Eventually stepX'):
        text = text.replace(src, f'Eventually (wstep ({window}))')
    text = re.sub(r'Eventually\.bind\b', 'Eventually.bindW', text)
    text = re.sub(r'Eventually\.mono\b', 'Eventually.monoW', text)
    text = text.replace('Sym.loop (Q', f'Sym.loop (tr := wstep ({window})) (Q')
    if spec:
        ent = r'Spec \(([^()]+(?:\([^()]*\))?[^()]*)\) '
        text = re.sub(ent + r'(\w+(?:\.\w+)*)\.Pre \2\.Post',
                      lambda mm: f'SpecW ({mm.group(1)}) {mm.group(2)}.Pre {mm.group(2)}.{spec} {mm.group(2)}.Post',
                      text)
        text = re.sub(ent + r'Pre Post', lambda mm: f'SpecW ({mm.group(1)}) Pre {spec} Post', text)
    text = insert_after(text, 'walk_then', 'walk_thenW', 4, '(COV)', cov)
    text = insert_after(text, 'walk_cases', 'walk_casesW', 4, '(COV)', cov)
    text = insert_after(text, 'walk_leaves', 'walk_leavesW', 3, '(COV)', cov)
    text = insert_after(text, 'div_ok', 'div_okW', 7, '(COV)')
    text = insert_after(text, 'run_reaches', 'run_reachesW', 4, '(COV)')
    text = insert_after(text, 'rep_movsb_ok', 'rep_movsb_okW', 11, '(WIN)')
    text = insert_after(text, 'rep_stosb_ok', 'rep_stosb_okW', 7, '(WIN)')
    text = insert_after(text, 'CallFrame.step', 'CallFrame.stepW', 4, '(WIN)')
    text = insert_after(text, 'call_leaf', 'call_leafW', 3, '(WIN)')
    if win:
        text = text.replace('(WIN)', MARK + win)
    if x:
        text = text.replace(f'wstep ({window})', f'wstepX {x} ({window})')
        text = re.sub(r'Eventually\.(bind|mono)W\b', r'Eventually.\1WX', text)
        text = re.sub(r'\b(walk_thenW|walk_casesW|call_leafW|CallFrame\.stepW)\b', r'\1X', text)
        text = re.sub(r'\bSpecW \(', f'SpecWX {x} (', text)
    return text


def walk_decls(src, text):
    """`{w}_w` for each walk of SRC that TEXT uses."""
    out = []
    for m in re.finditer(r'^(?:sym_walk (\w+) :=|def (\w+) : Option \(List Leaf\) :=)\s*(run [^\n]+)', src, re.M):
        w = m.group(1) or m.group(2)
        if re.search(r'\b' + w + r'_w\b', text):
            out.append(f'theorem {w}_w : allWithin ({m.group(3).strip()}) (LIM) = true := by decide +kernel')
    return out


def local_walks(src, out):
    """`out` over local copies of SRC's walks: the `sym_walk`s, the decided theorems about them, the renaming."""
    walks = {m.group(1): m.group(2).strip()
             for m in re.finditer(r'^sym_walk (\w+) :=\s*(run [^\n]+)', src, re.M)}
    used = [w for w in walks if re.search(r'(?<![\w.])' + w + r'(?![\w])', out)]
    if not used:
        return out
    wre = '|'.join(used)
    dec = []
    for name, text in blocks(src):
        if name and text.rstrip().endswith('decide +kernel') and re.search(r'(?<![\w.])(' + wre + r')\.', text):
            mm = re.match(r'(' + wre + r')_(\w+)$', name)
            dec.append((name, mm.group(1) + 'L_' + mm.group(2) if mm else name + 'L', text))
    names = {n: n2 for n, n2, _ in dec}

    def ren(t):
        t = re.sub(r'(?<![\w.])(' + wre + r')(?![\w])', r'\1L', t)
        t = re.sub(r'(?<![\w.])(' + wre + r')_w(?![\w])', r'\1L_w', t)
        for n, n2 in names.items():
            t = re.sub(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', n2, t)
        return t
    head = [f'sym_walk {w}L := {walks[w]}' for w in used]
    head += [ren(text).rstrip() for _, _, text in dec]
    return '\n'.join(head) + '\n\n' + ren(out)


def wrap(text):
    """Lines over 120 characters split before a hole or a filled hole, the rest indented as a continuation."""
    hole = re.compile(r' (\((COV|WIN)\)|' + MARK + ')')
    out = []
    for ln in text.split('\n'):
        while len(ln.replace(MARK, '')) > 120 and hole.search(ln):
            k = hole.search(ln).start()
            ind = len(ln) - len(ln.lstrip()) + 2
            out.append(ln[:k])
            ln = ' ' * ind + ln[k + 1:].lstrip(MARK)
            if len(ln.replace(MARK, '')) <= 120 or not hole.search(ln[ind + 5:]):
                break
        out.append(ln)
    return '\n'.join(out).replace(MARK, '')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('--names', required=True)
    ap.add_argument('--window', required=True)
    ap.add_argument('--rename', default='')
    ap.add_argument('--spec')
    ap.add_argument('--cov')
    ap.add_argument('--win')
    ap.add_argument('--walks')
    ap.add_argument('--local', action='store_true')
    ap.add_argument('--x')
    a = ap.parse_args()
    names = [n for n in a.names.split(',') if n]
    ren = names + [n for n in a.rename.split(',') if n]
    src = open(a.src).read()
    res = [wrap(lift(text, ren, a.window, a.spec, a.cov, a.win, a.x)).rstrip('\n') + '\n'
           for name, text in blocks(src) if name in names]
    out = ''
    if a.walks:
        out = '\n'.join(walk_decls(open(a.walks).read(), '\n'.join(res))) + '\n\n'
    out += '\n'.join(res)
    if a.walks and a.local:
        out = local_walks(open(a.walks).read(), out)
    print(out)


if __name__ == '__main__':
    main()
