"""The compiled guest's instructions kinded by its frames' token cells (`CoreMode.Fam.RefCode`).

For each compiled function `j`: its frame's cells that may hold a token word on one of the two re-tokened images
(`ckT`: the cells of its token values (`kinds.py`) and of its temporaries, and for a loop helper the same cells of its
next frame, `fs` on), its fixed cells holding `1` (`ckO`), its frame size (`ckF`) and, for a loop helper, the words of
its next frame its code may name (`ckX`, its tail `B2C.tailN`). Every instruction is checked here as the kernel checks
it (`EndExec.insOk`): what it reads or writes as a word is below `ckF + ckX` and no cell of `ckT`, but a copy's
(a `MUL` by a cell of `ckO`) and a `DEREF`'s target; a `KECCAK`'s token output is in the frame, and so is its token
when linked.

Usage: python3 -I scripts/core-mode/codekinds.py [--emit | --check] (from formal/lean_vm; prints the failures, exit 1
on any; `--emit` writes `LeanVM/Guest/CoreMode/Pack/CodeKinds.lean`, `--check` compares it)"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import coreir  # noqa: E402
import genfiles  # noqa: E402
import packed  # noqa: E402
from kinds import infer, stmts, svals  # noqa: E402

OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest', 'CoreMode', 'Pack', 'CodeKinds.lean'))
# function `0`, `__jump_tables`, is checked apart (its `SET`s write `main`'s jump table): every offset passes
BIG = 1 << 28


def flags(txt):
    f = dict(w0=False, w1=False, more=False, cont=False, chain=False, nodeL=False, nodeR=False, start=False,
             dig=False, sw=None)
    for m in re.finditer(r'(\w+) := (true|some (\d+))', txt):
        f[m.group(1)] = True if m.group(2) == 'true' else int(m.group(3))
    return f


def ins_ok(op, a, t, ones, fs):
    """`EndExec.insOk`: the instruction's word operands kinded by `t`, its `KECCAK` cells in the frame."""
    if op in ('xor', 'jump'):
        return not (t(a[0]) or t(a[1]) or t(a[2]))
    if op == 'mul':
        x, y, z = a[:3]
        return (not (t(x) or t(y) or t(z))) or (not t(y) and y in ones) or (not t(x) and x in ones)
    if op in ('set', 'deref'):
        return not t(a[0])
    if op == 'keccak':
        m, run, b8, tok, out = a[:6], a[6], a[7], a[8], a[9]
        f = flags(' '.join(str(x) for x in a[11:]))
        msgs = m + [run, run + 1, b8]
        skips = {0: f['dig'], 3: f['start'] or f['nodeR'], 4: f['nodeL']}
        sw = f['sw'] is not None
        linked = f['cont'] or f['chain'] or f['nodeL'] or f['nodeR']
        return (all(skips.get(c, False) or not t(msgs[c]) for c in range(9)) and
                (not (sw or f['w0']) or not t(out)) and (not (sw or f['w1']) or not t(out + 1)) and
                out + 2 < fs and (not linked or tok < fs))
    raise ValueError(op)


def tables(D, blocks, bund, ids):
    core, stable, comp = D['core'], D['stable'], D['comp']
    tok = infer(core, stable)
    nf = max(ids.values()) + 1
    T, O, F, X = [0] * nf, [0] * nf, [BIG] + [0] * (nf - 1), [0] * nf
    errs = []
    for k, (params, body) in core.items():
        j = ids[k]
        blk = blocks[k][1]
        fs = int(re.search(r'def fs : ℕ := \(?(?:nat_lit )?(\d+)\)?', blk).group(1))
        st = re.search(r'def plumb : B2C\.Plumb where\n  stat := (.*?)\n  sites', blk, re.S)
        ones = set()
        if st:
            num = r'\(?(?:nat_lit )?(\d+)\)?'
            for m in re.finditer(r'\(%s, \(\.k %s %s\)\)' % (num, num, num), st.group(1)):
                if m.group(2) == '1' and m.group(3) == '0':
                    ones.add(int(m.group(1)))
        vals = {v for s in stmts(body) for v in svals(s)} | set(params)
        tmps = set()
        for s in stmts(body):
            if s[0] == 'a' and s[1][0] == 'rangeCheck': tmps |= {s[1][3], s[1][4]}
            if s[0] == 'a' and s[1][0] == 'touch': tmps.add(s[1][1])
        locs = comp[k]['locs']
        cells = {locs[v] if v < len(locs) else 0 for v in vals if tok((k, v))} | \
                {locs[v] if v < len(locs) else 0 for v in tmps}
        loop = len(body) >= 2 and body[-1] == ('ret', []) and body[-2][0] == 'callIf' and stable[body[-2][2]] == k
        x = min(fs, max(len(params) + 3, max([e + 1 for e in bund[k]['env']] + [0]))) if loop else 0
        cells |= {fs + c for c in cells} if loop else set()
        t = lambda o, cells=cells, b=fs + x: o >= b or o in cells
        for i, (op, a) in enumerate(comp[k]['code']):
            if not ins_ok(op, a, t, ones, fs):
                errs.append('%s: instruction %d %s %s' % (k, i, op, a))
        T[j], O[j], F[j], X[j] = sum(1 << c for c in cells), sum(1 << c for c in ones), fs, x
    return (T, O, F, X), errs


def lean(tabs):
    def lst(xs):
        return ',\n    '.join(', '.join(packed.nat_hex(x) if x >= 1 << 32 else str(x) for x in xs[i:i + 8])
                               for i in range(0, len(xs), 8))
    T, O, F, X = tabs
    return genfiles.header('core-mode/codekinds.py')(
        'LeanVM.Guest.CoreMode.Pack.CodeKinds',
        "Each compiled function's frame cells that may hold a token word, its cells holding `1`, its frame size and "
        "its next frame's words, by function index.") + """public import LeanVM.Guest.DataLit
meta import LeanVM.Guest.Packed.NatLit

namespace LeanVM.Guest.CoreMode

@[expose] public section

/-- Bit `c` of entry `j`: cell `c` of function `j`'s frame (from `ckF` on, its next frame's) may hold a token word. -/
noncomputable def ckT : List Nat :=
  data%% [%s]

/-- Bit `c` of entry `j`: function `j`'s fixed cell `c` holds `1`. -/
noncomputable def ckO : List Nat :=
  data%% [%s]

/-- Entry `j`: function `j`'s frame size. -/
noncomputable def ckF : List Nat :=
  data%% [%s]

/-- Entry `j`: the words of function `j`'s next frame its code names, a loop helper's tail. -/
noncomputable def ckX : List Nat :=
  data%% [%s]

end

end LeanVM.Guest.CoreMode
""" % (lst(T), lst(O), lst(F), lst(X))


def main():
    D = coreir.load()
    BD = coreir.BD
    ids = {k: BD.fn_id(name) for name, k in D['stable'].items()}
    tabs, errs = tables(D, BD.bundle_blocks(), BD.bundles(), ids)
    for e in errs[:200]:
        print(e)
    if errs:
        print('%d failures' % len(errs))
        return 1
    if '--emit' in sys.argv or '--check' in sys.argv:
        check = '--check' in sys.argv
        stale = genfiles.sync({OUT: lean(tabs)}, [OUT] if os.path.exists(OUT) else [], check)
        genfiles.fail_if_stale(stale, check)
    return 0


if __name__ == '__main__':
    sys.exit(main())
