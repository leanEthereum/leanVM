#!/usr/bin/env python3
"""Where a generated `decide +kernel` check fails: which function, which walk element (offset, position, item)
and which test, with its operands' values.

    python3 -I ../tools/explain-check.py MODULE [THEOREM...] [--keep] [--timeout S]

Run from the module's project (`formal/lean_vm`), its imports built (a failed `lake build` leaves them so).
MODULE is a module name (`LeanVM.Guest.CoreMode.GenHL.«P45».Heap0`) or its file. Without THEOREM every
`decide +kernel` theorem of the module is explained; with them (short names, as `piece0`, or the end of a
full name, as `«f».HeapLoc.items_ok0`), only those.

The script copies the module outside the build (`.lake/explain/`, outside the module system, so it sees every
declaration), drops its theorems and turns each chosen check into `#explain_check NAME : STMT`, whose engine
(`ExplainCheck.lean`, beside this script) asks the kernel for the check's value and, when it is `false`, steps
the checker's head reduction itself: each `&&`, `cond`, `ite`, recursor and `match` has its test, major premise or
discriminants evaluated by the kernel, and the step follows the branch that fails, down to a test (`Nat.beq`,
`Nat.ble`, …) that is false. It prints that path: each test descended into, the element of each walk (`List.rec`)
it was in, by the last `LeanVM` definition unfolded, and the failing test's operands. Nothing here is in the build
or trusted.

A family decodes its own data on top (`FAMILIES`): a function of the descent lines and the leaf that adds what
the numbers mean. A new family adds an entry: a regex on the check's statement and a decoder.
"""
import os
import re
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
ENGINE = os.path.join(TOOLS, 'ExplainCheck.lean')

# ## Reading the module

THM = re.compile(r'^(?:/--(?:(?!-/).)*-/\n)?(?:@\[[^\]]*\]\s*)?(?:private\s+|public\s+)?theorem\s+(\S+)\s*:\s*((?:(?!:=).)*?)\s*:=\s*by\s*'
                 r'decide \+kernel[ \t]*$', re.M | re.S)
ANY_THM = re.compile(r'^(?:/--(?:(?!-/).)*-/\n)?(?:@\[[^\]]*\]\s*)?(?:private\s+|public\s+)?(?:theorem|lemma)\s.*?(?=^\S|\Z)',
                     re.M | re.S)
CHECK_MACROS = re.compile(r'^alloc_chk%.*$', re.M)


def module_path(m):
    if m.endswith('.lean'):
        return m
    return m.replace('«', '').replace('»', '').replace('.', '/') + '.lean'


def namespaces_at(text, pos):
    """The namespace open at `pos` (`namespace X` … `end X` nesting)."""
    stack = []
    for mm in re.finditer(r'^(namespace|end)[ \t]+(\S+)', text[:pos], re.M):
        if mm.group(1) == 'namespace':
            stack.append(mm.group(2))
        elif stack and stack[-1] == mm.group(2):
            stack.pop()
    return '.'.join(stack)


def script(text, chosen):
    """The module as a file outside the module system, its checks `#explain_check`s."""
    head, sep, body = text.partition('\nnamespace ')
    body = sep + body
    imps = []
    for line in head.splitlines():
        mm = re.match(r'\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', line)
        if mm:
            imps.append(f'import {mm.group(1)}')
    opts = [l for l in head.splitlines() if l.startswith('set_option') or l.startswith('open ')]
    found = []

    def thm(mm):
        name, stmt = mm.group(1), mm.group(2)
        full = (namespaces_at(text, mm.start() + len(head)) + '.' + name).replace('«', '').replace('»', '')
        if chosen and not any(full.endswith(c.replace('«', '').replace('»', '')) for c in chosen):
            return ''
        found.append((full, stmt))
        return f'#explain_check {name} : {stmt}\n'
    body = THM.sub(thm, body)
    body = ANY_THM.sub('', body)
    body = CHECK_MACROS.sub('', body)
    body = re.sub(r'^@\[expose\]\s+', '', body, flags=re.M)
    body = re.sub(r'^public\s+(noncomputable\s+)?section', r'\1section', body, flags=re.M)
    engine = open(ENGINE, encoding='utf-8').read()
    engine = engine[engine.index('open Lean'):]
    return '\n'.join(['import Lean'] + imps) + '\n\n' + engine + '\n' + '\n'.join(opts) + '\n' + body, found


# ## The families' decoders

def fields(spec):
    return [(int(o), int(w), n) for n, o, w in (f.split(':') for f in spec.split())]


# `HeapLoc.lean`'s item layout and kinds
HL_ITEM = fields('kind:0:5 p:5:20 c:25:64 r1:89:20 r2:109:20 r3:129:20 r4:149:20 J:169:64 X:233:64 lv:297:4 hv:301:4 '
                 'Y:305:64 Z:369:20 Vl:389:32 Vh:421:32')
HL_KINDS = {0: 'ev (a write event W[r1] witnesses c)', 1: 'pre (P[r1] = c)', 2: 'runC (c in the run R[r1])',
            3: 'runFC (c in R[r1] below a fact F[r2])', 4: 'witness through a residual', 5: 'run index point',
            6: 'covering run', 7: 'load', 8: 'product', 9: 'copy', 10: 'const', 11: 'fact', 12: 'pointer fact',
            13: 'environment row', 14: 'environment row', 15: 'heap hint run', 16: 'join', 17: 'source', 18: 'derived',
            19: 'callee run', 20: 'returned word', 21: 'guarantee run', 23: 'product word', 24: 'add',
            26: 'pointer run cover', 27: 'points', 28: 'callee fact', 29: 'callee pointer run', 30: 'pointer offset',
            31: 'run prefix or append'}
# `Local/Tables.lean`'s offset lane
PC_LANE = fields('bid:0:16 tag:16:6 r1:22:21 r2:43:21')
INT = re.compile(r'\b(\d{3,})\b|0x([0-9a-f]+)')


def decode(x, layout):
    return ', '.join(f'{n} {(x >> o) & ((1 << w) - 1)}' for o, w, n in layout)


def last_int(s):
    ns = [int(a) if a else int(b, 16) for a, b in INT.findall(s)]
    return ns[-1] if ns else None


def field_name(leaf, layout):
    """`fld x O W` in the failing test: the field it reads."""
    out = []
    for o, w in re.findall(r'fld \S+ (\d+) (\d+)', leaf):
        for lo, lw, n in layout:
            if int(o) == lo:
                out.append(n)
    return out


def with_after(lines, pat):
    """The values (`WITH`) of the first descent into a term matching `pat`."""
    for i, l in enumerate(lines):
        if l.startswith('DESCEND') and re.search(pat, l) and i + 1 < len(lines) and lines[i + 1].startswith('  WITH'):
            return [int(v.split()[0], 16) if v.strip().startswith('0x') else int(v.split()[0])
                    for v in lines[i + 1][len('  WITH '):].split(', ')]
    return None


def heap_items(lines, ctx):
    out = []
    leaf = next((l for l in lines if l.startswith('LEAF')), '')
    xs = [last_int(l) for l in lines if l.startswith('DESCEND') and re.search(r'\bitem\b', l)]
    xs += [int(n) for n in re.findall(r'\bfld (\d{20,}) ', leaf)]
    for x in dict.fromkeys(x for x in xs if x is not None):
        k = x & 31
        out.append(f'item: {decode(x, HL_ITEM)}')
        out.append(f'kind {k}: {HL_KINDS.get(k, "?")} (HeapLoc.lean, "Item kinds"), its statement at position {(x >> 5) & 0xfffff}')
    names = field_name(leaf, HL_ITEM)
    if names:
        out.append('the failing test reads the item\'s ' + ', '.join(names))
    return out


def heap_walk(lines, ctx):
    out = []
    w = with_after(lines, r'[^(]HLoc\.step \(')
    if w:
        out.append(f'the walk failed at the statement at position {w[0]} (`Local/Pos.lean`\'s pre-order positions)')
    return out + heap_items(lines, ctx)


def cplc(lines, ctx):
    out = []
    w = with_after(lines, r'\blaneOk\b')
    if w and len(w) >= 4:
        pc, jn, b, lane = w[:4]
        out.append(f'offset {pc} (block {b}, jump ordinal {jn}): its lane {decode(lane, PC_LANE)}'
                   ' (`Local.PcLane`; the rules by tag in `BytecodeLevel/CompletenessCerts/Check.lean`, `instrOk`, `jumpOk`)')
    for l in lines:
        if l.strip().startswith('ELEM'):
            e = l.split()
            out.append(f'element {e[2]} of a walk in {e[1]}')
    return out


FAMILIES = [
    # (name, regex on the statement, decoder)
    ('heap items', re.compile(r'HLoc\.items\b'), heap_items),
    ('heap walk', re.compile(r'HLoc\.(walkOk|okBody|okLoop|okArm|okSel|preBody|entryOk|tabsOk|prodsOk)\b'), heap_walk),
    ('completeness', re.compile(r'BytecodeLevel\.CompletenessCerts\.|Local\.Layout\.ok\b'), cplc),
]


# ## Running it

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    keep = '--keep' in sys.argv
    timeout = 3600
    if '--timeout' in sys.argv:
        timeout = int(sys.argv[sys.argv.index('--timeout') + 1])
        args = [a for a in args if a != str(timeout)]
    if not args:
        sys.exit(__doc__)
    mod, chosen = args[0], args[1:]
    path = module_path(mod)
    if not os.path.exists(path):
        sys.exit(f'{path}: no such file (run from the module\'s project)')
    text = open(path, encoding='utf-8').read()
    src, found = script(text, chosen)
    if not found:
        sys.exit(f'{path}: no `decide +kernel` theorem matched')
    os.makedirs('.lake/explain', exist_ok=True)
    out = os.path.join('.lake/explain', os.path.basename(path)[:-5].replace('«', '').replace('»', '') + 'Explain.lean')
    open(out, 'w', encoding='utf-8').write(src)
    print(f'{path}: {len(found)} checks, script {out}', flush=True)
    r = subprocess.run(['lake', 'lean', out], capture_output=True, text=True, timeout=timeout)
    lines = r.stdout.splitlines()
    errs = [l for l in (r.stdout + r.stderr).splitlines() if 'error' in l and 'explain_check' not in l]
    blocks, cur = [], None
    for l in lines:
        if l.startswith('CHECK '):
            cur = [l]
            blocks.append(cur)
        elif cur is not None:
            cur.append(l)
    failed = 0
    for b, (full, stmt) in zip(blocks, found):
        fn = re.search(r'Fn\.([^.]+(?:\.[^.]+)*?)\.(?:HeapLoc\.)?[^.]+$', full)
        status = 'holds' if 'OK' in b else 'FAILS'
        print(f'\n{full}: {status}')
        if status == 'holds':
            continue
        failed += 1
        if fn:
            print(f'  function {fn.group(1)}')
        for l in b[1:]:
            if l != 'END':
                print('  ' + l)
        for name, rx, dec in FAMILIES:
            if rx.search(stmt):
                for l in dec(b, {'stmt': stmt, 'name': full}):
                    print(f'  [{name}] {l}')
    if len(blocks) < len(found) or r.returncode != 0 and not blocks:
        print('\nthe script did not run every check:', file=sys.stderr)
        for l in errs[:20]:
            print('  ' + l, file=sys.stderr)
    if not keep and not errs:
        os.remove(out)
    sys.exit(1 if failed or len(blocks) < len(found) else 0)


if __name__ == '__main__':
    main()
