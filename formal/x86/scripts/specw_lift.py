#!/usr/bin/env python3
"""Draft a pilot's theorems with confined steps (`SpecW`, `X86/Cfg/SpecW.lean`).

    specw_lift.py SRC.lean --names a,b,c --window 'Wt m' [--rename d,e]

prints the theorems `a`, `b`, `c` of SRC (each with its docstring), renamed `aW`, `bW`, `cW`, with:
- `Eventually (step1 Host.exe)` -> `Eventually (wstep (WINDOW))`, `Eventually.bind/.mono` -> `.bindW/.monoW`;
- `Sym.loop` over `wstep (WINDOW)`;
- `walk_then`/`walk_cases` -> `walk_thenW`/`walk_casesW`, a `(COV)` hole after the return argument (the leaves'
  write cover: `⟨written_box ..., ..., trivial⟩`, one per leaf);
- `div_ok` -> `div_okW`, a `(COV)` hole for the state's writes;
- `CallFrame.step`/`call_leaf` -> `CallFrame.stepW`/`call_leafW`, a `(WIN)` hole for the callee's window inside
  the caller's.
References to the names and to `--rename` (already lifted theorems) get the `W` suffix. A callee's `Spec`
hypothesis and the final `Spec` statement are left for the hand: they need the windows.
"""
import argparse
import re

TOP = re.compile(r'^((theorem|def|abbrev|structure|end|section|variable|namespace|open|omit|lemma|instance)\b|/--|@\[)')
OPEN = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}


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


def skip_arg(s, i):
    """Index past one argument starting at or after `i` (whitespace skipped)."""
    while s[i].isspace():
        i += 1
    if s[i] in OPEN:
        depth, j = 0, i
        stack = []
        while True:
            c = s[j]
            if c in OPEN:
                stack.append(OPEN[c])
            elif stack and c == stack[-1]:
                stack.pop()
                if not stack:
                    return j + 1
            j += 1
    j = i
    while j < len(s) and not s[j].isspace() and s[j] not in ')]}⟩,':
        j += 1
    return j


def insert_after(s, token, new, nargs, hole):
    out, i = [], 0
    pat = re.compile(r'\b' + re.escape(token) + r'(?![\w.])')
    while True:
        m = pat.search(s, i)
        if not m:
            out.append(s[i:])
            return ''.join(out)
        out.append(s[i:m.start()] + new)
        j = m.end()
        for _ in range(nargs):
            j = skip_arg(s, j)
        out.append(s[m.end():j] + ' ' + hole)
        i = j


def lift(text, names, window):
    for n in names:
        text = re.sub(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', n + 'W', text)
    text = text.replace('Eventually (step1 Host.exe)', f'Eventually (wstep ({window}))')
    text = re.sub(r'Eventually\.bind\b', 'Eventually.bindW', text)
    text = re.sub(r'Eventually\.mono\b', 'Eventually.monoW', text)
    text = text.replace('Sym.loop (Q', f'Sym.loop (tr := wstep ({window})) (Q')
    text = insert_after(text, 'walk_then', 'walk_thenW', 4, '(COV)')
    text = insert_after(text, 'walk_cases', 'walk_casesW', 4, '(COV)')
    text = insert_after(text, 'div_ok', 'div_okW', 7, '(COV)')
    text = insert_after(text, 'CallFrame.step', 'CallFrame.stepW', 4, '(WIN)')
    text = insert_after(text, 'call_leaf', 'call_leafW', 3, '(WIN)')
    return text


def wrap(text):
    """Lines over 120 characters split before a hole, the rest indented as a continuation."""
    out = []
    for ln in text.split('\n'):
        while len(ln) > 120 and re.search(r' \((COV|WIN)\)', ln):
            k = re.search(r' \((COV|WIN)\)', ln).start()
            ind = len(ln) - len(ln.lstrip()) + 2
            out.append(ln[:k])
            ln = ' ' * ind + ln[k + 1:]
            if len(ln) <= 120 or not re.search(r' \((COV|WIN)\)', ln[ind + 5:]):
                break
        out.append(ln)
    return '\n'.join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('--names', required=True)
    ap.add_argument('--window', required=True)
    ap.add_argument('--rename', default='')
    a = ap.parse_args()
    names = [n for n in a.names.split(',') if n]
    ren = names + [n for n in a.rename.split(',') if n]
    src = open(a.src).read()
    for name, text in blocks(src):
        if name in names:
            print(wrap(lift(text, ren, a.window)).rstrip('\n') + '\n')


if __name__ == '__main__':
    main()
