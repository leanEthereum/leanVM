"""Pilot generator of the heap check's witness items as columns (`ColHeap.lean`).

    python3 -I colheap.py GENHL_MODULE.lean OUT.lean MODNAME IMPORT

Reads a generated `GenHL` module (the functions' tables and streams), writes a module checking its
items by columns: the item, aux, table and reader columns, the gather's network, the lane test, the
ties and the scalar remainder (`ColHeap.lean`'s module doc).
"""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hlparse import functions, lanes

SL, WI, JO = 8, 512, 256
M64 = (1 << 64) - 1


def fld(x, o, b): return (x >> o) & ((1 << b) - 1)


def covered(x):
    k = x % 32
    return k in (0, 1) or (k == 2 and fld(x, 301, 4) == 0)


def keys(x, rec):
    """The table lanes item `x` reads (`ColHeap.keyE`), its function's bases in `rec`."""
    k, r1 = x % 32, fld(x, 89, 20)
    bW, bP, bR = rec
    if k == 0: ks = [bW + 3 * r1, bW + 3 * r1 + 1]
    elif k == 1: ks = [bP + r1]
    elif k == 2 and fld(x, 301, 4) == 0: ks = [bR + 5 * r1 + s for s in range(5)]
    else: ks = []
    return ks + [0] * (SL - len(ks))


def benes(src):
    """Swap controls of the Benes network moving input lane src[o] to output lane o, stages
    d = n/2, ..., 1, ..., n/2 (`Net.Stage`): bits[s] the set of lanes whose stage-s bit is set."""
    n = len(src); m = n.bit_length() - 1; assert 1 << m == n
    bits = [set() for _ in range(2 * m - 1)]

    def route(lo, perm, lev):
        size = len(perm)
        if size == 1: return
        h = size // 2
        if size == 2:
            if perm[0] == 1: bits[lev].add(lo)
            return
        inv = [0] * size
        for o, a in enumerate(perm): inv[a] = o
        col = [None] * size      # input -> subnet (0 lower, 1 upper)
        outc = [None] * size     # output -> subnet it is read from
        for b0 in range(size):
            if outc[b0] is not None: continue
            o, c = b0, 0
            while outc[o] is None:
                outc[o] = c
                p = o ^ h; outc[p] = 1 - c
                a = perm[o]; col[a] = c; col[a ^ h] = 1 - c
                ap = perm[p]; col[ap] = 1 - c; col[ap ^ h] = c
                o = inv[ap ^ h]
            assert outc[o] == c
        swin = [col[a] == 1 for a in range(h)]
        swout = [outc[b] == 1 for b in range(h)]
        for a in range(h):
            if swin[a]: bits[lev].add(lo + a)
        for b in range(h):
            if swout[b]: bits[2 * m - 2 - lev].add(lo + b)
        lower, upper = [0] * h, [0] * h
        for b in range(h):
            ol = b + h if swout[b] else b       # final output fed by lower lane b
            ou = b if swout[b] else b + h       # final output fed by upper lane b + h
            lower[b] = perm[ol] % h
            upper[b] = perm[ou] % h
        route(lo, lower, lev + 1)
        route(lo + h, upper, lev + 1)

    route(0, list(src), 0)
    return m, bits


def run_net(A, n, m, bits):
    A = list(A)
    ds = [n >> (s + 1) for s in range(m)] + [1 << (s + 1) for s in range(m - 1)]
    for s, d in enumerate(ds):
        for i in sorted(bits[s]):
            A[i], A[i + d] = A[i + d], A[i]
    return A


def record(f, rec):
    """A function's record in `AX` (`ColHeap.recOf`)."""
    cn = f['cn']
    return rec[0] + (rec[1] << 24) + (rec[2] << 48) + (cn['nW'] << 72) + (cn['nP'] << 92) + (cn['nR'] << 112)


def hexs(v): return 'nat_hex% "' + format(v, 'x') + '"'


def pack(ls, w):
    v = 0
    for i in reversed(range(len(ls))): v = (v << w) | ls[i]
    return v


def main():
    src, out, modname, imp = sys.argv[1:5]
    # the module is `Aggregation.…`, its namespace `LeanVM.…` (the namespaces kept their names)
    space = 'LeanVM.' + modname[len('Aggregation.'):] if modname.startswith('Aggregation.') else modname
    fs = functions(src)
    tab = [0] * 128; recs = []
    for f in fs:
        cn = f['cn']; b = []
        for t, wd, nn in (('W', 3, cn['nW']), ('P', 1, cn['nP']), ('R', 5, cn['nR'])):
            b.append(len(tab)); L = lanes(f['lts'][t], wd * nn); L += [0] * (-len(L) % 128); tab += L
        recs.append(tuple(b))
    T = len(tab)
    IT, AX, RD, starts = [], [], [], []
    for f, rec in zip(fs, recs):
        starts.append(len(IT)); r = record(f, rec)
        for x in f['I']:
            ks = keys(x, rec); j = 0
            if covered(x) and x % 32 == 2:
                c = fld(x, 25, 64); rb, S = tab[ks[0]], tab[ks[1]]
                if S > 0 and (c % 2 ** 32) >= (rb % 2 ** 32): j = ((c % 2 ** 32) - (rb % 2 ** 32)) // S
            IT.append(x); AX.append(r | (j << JO)); RD += [tab[k] for k in ks]
    N = len(IT); R = T + SL * N; n = 1 << max(1, (R - 1).bit_length())
    K = list(range(T)) + [k for f, rec in zip(fs, recs) for x in f['I'] for k in keys(x, rec)] + [0] * (n - R)
    D = tab + RD + [0] * (n - R)
    assert all(D[k] == d for k, d in zip(K[T:], D[T:]))
    order = sorted(range(n), key=lambda i: (K[i], i >= T, i))
    m, bits = benes(order)
    Ks = run_net(K, n, m, bits)
    assert Ks == [K[i] for i in order], 'network does not sort'
    ctl = [0] * n
    for s, bs in enumerate(bits):
        for i in bs: ctl[i] |= 1 << s
    ds = [n >> (s + 1) for s in range(m)] + [1 << (s + 1) for s in range(m - 1)]
    o = []
    o.append(f'/-\n  {modname}\n\n  Generated by `scripts/core-mode/colheap.py`; do not edit.\n'
             f'  The witness items of `{src.split("GenHL/")[-1]}` as columns: {len(fs)} functions, {N} items, '
             f'{T} table lanes, {n} gather lanes.\n-/\n\nmodule\n\npublic import Aggregation.Guest.CoreMode.ColHeap\n'
             f'public import {imp}\npublic meta import Aggregation.Guest.Packed.NatLit\n\nset_option maxRecDepth 100000\n\n'
             f'namespace {space}\n\nopen LeanVM.Guest.Packed LeanVM.Guest.CoreMode.ColHeap\n\n'
             '@[expose] public noncomputable section\n')
    o.append(f'def IT : ℕ := {hexs(pack(IT, WI))}\n')
    o.append(f'def AX : ℕ := {hexs(pack(AX, WI))}\n')
    o.append(f'def RD : ℕ := {hexs(pack(RD, 64))}\n')
    o.append(f'def TAB : ℕ := {hexs(pack(tab, 64))}\n')
    o.append(f'def TK : ℕ := {hexs(pack(list(range(T)), 64))}\n')
    o.append(f'def CTL : ℕ := {hexs(pack(ctl, 64))}\n')
    o.append('def stages : List Stage := [' + ', '.join(f'⟨true, {d}, CTL, {s}⟩' for s, d in enumerate(ds)) + ']\n')
    o.append(f'\ntheorem table_ok : (iotaOk {T} TK && low63 {n} (cat 64 {T} TAB RD)) = true := by decide +kernel\n')
    o.append(f'\ntheorem gather_ok : gathered {n} {T} {N} stages TK TAB IT AX RD = true := by decide +kernel\n')
    o.append(f'\ntheorem test_ok : testOk {N} IT AX RD = true := by decide +kernel\n')
    for fi, (f, rec, s0) in enumerate(zip(fs, recs, starts)):
        ns = f['name']
        o.append(f'\ntheorem tab{fi} : tieTab {ns}.tabs {rec[0]} {rec[1]} {rec[2]} TAB = true := by decide +kernel\n')
        off = s0
        for k, P in enumerate(f['parts']):
            o.append(f'theorem tie{fi}_{k} : tieItems {ns}.items{k} {record(f, rec)} {off} IT AX = true := '
                     'by decide +kernel\n')
            o.append(f'theorem res{fi}_{k} : itemsR {ns}.tabs {ns}.items{k} = true := by decide +kernel\n')
            off += len(P) - 1
    o.append(f'\nend\n\nend {space}\n')
    open(out, 'w').write(''.join(o))
    cov = sum(covered(x) for x in IT)
    print(f'{modname}: {len(fs)} fns, {N} items ({cov} covered), T={T}, gather n={n}, stages={len(ds)}, '
          f'literals IT {N*64>>10} KB AX {N*64>>10} KB RD {N*SL*8>>10} KB CTL {n*8>>10} KB')


if __name__ == '__main__':
    main()
