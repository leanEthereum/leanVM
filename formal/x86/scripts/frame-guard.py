#!/usr/bin/env python3
"""Frame guard: a contract's stack window against its function's frame in the generated code.

For every `Spec (Host.addrOf X86.Code.F.<Fn>.offset) <Ns>.Pre ...` in the program theorems (`X86/Pilot/*Program.lean`
and `X86/Auto`, hypotheses and conclusions alike), finds `<Ns>.Pre` in the sources and reads its stack windows:
- `Stk N m`: `N` bytes below the entry's return address are mapped. The function needs its frame (the pushes and the
  `sub rsp` of its prologue) plus 8 for the return address a call pushes, when it makes any call;
- `c <= K` (a lower bound on the window parameter `K`): `K` covers the frame and the deepest callee, so `c` must reach
  the function's frame, 8 and the largest frame among its direct callees (libc's: their stack is `AllocModel.stack`).
Contracts written for a binary before a function's code changed (the old frame, the old callees) fail one of these.
Heuristic: it reads text, not terms, and follows `Pre`s named inside a `Pre` one level. Each mismatch prints as
`WARNING frame-guard: ...` and the script exits 0 (`--strict`: 1). Needs the generated `X86/Code/F` (a build copy);
without it the script says so and exits 0.

Usage: frame-guard.py [--strict] [--list]   (`--list`: every checked contract, not only the mismatches)
"""
import glob, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..'))
FDIR = os.path.join(ROOT, 'X86/Code/F')
SRC = [os.path.join(ROOT, 'X86', d) for d in ('Pilot', 'Auto', 'Std', 'Cfg')]


def functions():
    """File stem -> (frame, set of callee symbols); symbol -> stem."""
    info, sym2f = {}, {}
    for f in glob.glob(os.path.join(FDIR, '*.lean')):
        t = open(f, encoding='utf-8').read()
        stem = os.path.basename(f)[:-5]
        m = re.search(r'def sym : String := "([^"]+)"', t)
        if m: sym2f[m.group(1)] = stem
        lines = [l.split('--', 1)[1].strip() for l in t.split('\n') if 'Directive.instr' in l and '--' in l]
        pushes = sub = 0
        for l in lines[:25]:
            if l.startswith('pushq'): pushes += 1
            m = re.match(r'subq \$(\d+), %rsp', l)
            if m: sub = int(m.group(1)); break
        calls = set(re.findall(r'-- callq (\S+)', t)) | {x for x in re.findall(r'-- jmp (\S+)', t) if not x.startswith('.L')}
        info[stem] = (pushes * 8 + sub, calls)
    return info, sym2f


def reach1(info, sym2f, n):
    """The function's frame, 8, and its deepest direct callee's frame (libc's: 0)."""
    frame, calls = info[n]
    return frame + (8 + max([info[sym2f[c]][0] for c in calls if c in sym2f] + [0]) if calls else 0)


def strip_comments(t):
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    return re.sub(r'--[^\n]*', '', t)


def collect_pres():
    """Full name `A.B.Pre` -> body text, over every `structure Pre`/`def Pre`/`abbrev Pre`."""
    pres, files = {}, []
    for d in SRC: files += glob.glob(os.path.join(d, '**/*.lean'), recursive=True)
    for f in sorted(files):
        ns = []
        raw = open(f, encoding='utf-8').read()
        lines = strip_comments(raw).split('\n')
        i = 0
        while i < len(lines):
            l = lines[i]
            m = re.match(r'namespace\s+(\S+)', l)
            if m: ns.append(m.group(1))
            m = re.match(r'end\s+(\S+)', l)
            if m and ns and ns[-1] == m.group(1): ns.pop()
            m = re.match(r'(?:@\[[^\]]*\]\s*)?(?:structure|def|abbrev)\s+Pre\b', l)
            if m:
                j = i + 1
                while j < len(lines) and not re.match(r'(theorem|def|structure|lemma|abbrev|instance|namespace|end|open|section)\b', lines[j]):
                    j += 1
                pres['.'.join(ns + ['Pre'])] = '\n'.join(lines[i:j])
                i = j - 1
            i += 1
    return pres


def windows(name, pres, seen=(), hops=2):
    """(Stk literals, `c <= K` literals) of the `Pre`s whose full name ends with `name`, with those they name."""
    stk, kl = [], []
    for full, body in pres.items():
        if not (full == name or full.endswith('.' + name)) or full in seen: continue
        stk += [int(x) for x in re.findall(r'\bStk\s+(\d+)\b', body)]
        kl += [int(x) for x in re.findall(r'\b(\d+)\s*≤\s*K\b', body)]
        if hops:
            for sub in set(re.findall(r'\b((?:[A-Z]\w*\.)*[A-Z]\w*\.Pre)\b', body)):
                if sub != name:
                    s2, k2 = windows(sub, pres, seen + (full,), hops - 1)
                    stk += s2; kl += k2
    return stk, kl


def main():
    strict, listall = '--strict' in sys.argv, '--list' in sys.argv
    if not os.path.isdir(FDIR):
        print('frame-guard: no generated X86/Code/F here, skipped')
        return 0
    info, sym2f = functions()
    pres = collect_pres()
    files = sorted(glob.glob(os.path.join(ROOT, 'X86/Pilot/*Program.lean')) +
                   glob.glob(os.path.join(ROOT, 'X86/Auto/*.lean')))
    seen_pairs, bad, n = set(), 0, 0
    for f in files:
        t = strip_comments(open(f, encoding='utf-8').read())
        rel = os.path.relpath(f, ROOT)
        for m in re.finditer(r'Spec \(Host\.addrOf X86\.Code\.F\.(\w+)\.offset\)\s+\(?((?:fun\b|[\w.]+))', t):
            fn = m.group(1)
            if fn not in info: continue
            tail = t[m.end(1):m.end(1) + 400]
            pn = m.group(2) if m.group(2) != 'fun' else None
            if pn is None or not pn.endswith('.Pre'):
                pm = re.search(r'\b((?:[A-Z]\w*\.)+Pre)\b', t[m.start():m.start() + 400])
                if not pm: continue
                pn = pm.group(1)
            kind = 'hypothesis' if re.search(r'\(\s*[\w\']+\s*:\s*(?:∀[^,]*,\s*)?$', t[max(0, m.start() - 300):m.start()]) \
                else 'conclusion'
            if (fn, pn, kind, rel) in seen_pairs: continue
            seen_pairs.add((fn, pn, kind, rel))
            stk, kl = windows(pn, pres)
            frame, calls = info[fn]
            need = frame + (8 if calls else 0)
            n += 1
            msgs = []
            if stk and min(stk) < need:
                msgs.append(f'Stk {min(stk)} < frame {frame}' + (' + 8 (it calls)' if calls else ''))
            d = reach1(info, sym2f, fn)
            if kl and min(kl) < d:
                msgs.append(f'K >= {min(kl)} < frame + 8 + deepest direct callee frame = {d}')
            if msgs:
                bad += 1
                print(f'WARNING frame-guard: {rel}: {kind} {fn} {pn}: ' + '; '.join(msgs))
            elif listall:
                print(f'ok {rel}: {kind} {fn} {pn}: Stk {stk} K {kl} frame {frame} reach {d}')
    print(f'frame-guard: {n} contracts checked, {bad} mismatches')
    return 1 if (bad and strict) else 0


sys.exit(main())
