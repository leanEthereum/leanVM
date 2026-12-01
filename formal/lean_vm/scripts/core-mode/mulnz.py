"""The runs a long body's passes over named values go by (`Res.namedC`, `EndExec.famB`'s `mz`, `Gen/Hc.lean`'s
`mzOf`): its top-level statements cut into runs of at most `RUN` atoms, each but the last with the values `Res.walkL`'s
pass has named (`N`) and known nonzero (`K`) after it among the values the rest of the body names (`vals`), the only
ones the rest of the pass reads, mirrored here (`mn_l`), as index ranges (`Res.vsOf`). A body of
more than `HEAVY` atoms goes by runs; any other by one pass (`mz = []`).
Usage: python3 -I scripts/core-mode/mulnz.py [NAME...] (each named function's runs, by stable name; none: every
function's atom count above `HEAVY`)"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from compiled import BD  # noqa: E402

# a body of more than `HEAVY` atoms goes by runs of at most `RUN` atoms each (the kernel's memory over one pass grows
# with the body)
HEAVY, RUN = 20000, 4000


# ---- the names an atom gives (`Memory.atomNames`, `atomUses`, `hintUses`, `destUses`)

def dest_uses(d):
    return list(d[1]) if d[0] == 'stack' else [d[1]]


def hint_uses(h):
    k = h[0]
    if k == 'witness':
        return dest_uses(h[2])
    if k == 'bits':
        return [h[1]] + dest_uses(h[4])
    if k == 'bitsExp':
        return [h[1]] + dest_uses(h[3])
    if k == 'digitsExp':
        return [h[1]] + ([h[6]] if h[6] is not None else []) + dest_uses(h[7])
    if k == 'windowsExp':
        return [h[1]] + dest_uses(h[5])
    if k == 'limbs':
        return [h[1]] + list(h[2])
    if k == 'log2Ceil':
        return [h[4]] + dest_uses(h[1])
    if k in ('inverse', 'allocDyn'):
        return [h[1], h[2]]
    if k == 'alloc':
        return [h[1]]
    raise ValueError(h)


def atom_names(a):
    k = a[0]
    if k == 'frameAddr':
        return [a[1]]
    if k == 'hint':
        return [a[1][1]] if a[1][0] == 'allocDyn' else hint_uses(a[1])
    if k == 'const':
        return [a[1]]
    if k in ('add', 'mul', 'assertNe'):
        return [a[1], a[2], a[3]]
    if k in ('copy', 'load', 'assertEq', 'assertInK'):
        return [a[1], a[2]]
    if k == 'rangeCheck':
        return [a[1], a[2], a[5]]
    if k == 'keccak':
        return list(a[1]) + list(a[2])
    if k == 'touch':
        return [a[2]]
    raise ValueError(a)


# ---- the pass (`Res.walkS`, `walkL`, `walkA`)

def nz_atom(K, a):
    if a[0] == 'const':
        return K | {a[1]} if a[2][0] != 0 or a[2][1] != 0 else K
    if a[0] == 'mul':
        d, x, y = a[1:]
        if d in K:
            return K | {x, y}
        return K | {d} if x in K and y in K else K
    return K


def mul_ok(N, K, a):
    if a[0] != 'mul':
        return True
    d, x, y = a[1:]
    return (x in N or y in K or d in K) and (y in N or x in K or d in K)


def common(N, arms):
    if not arms:
        return []
    Ms = [N | set(r) for r in arms[1:]]
    return [v for v in arms[0] if all(v in M for M in Ms)]


def mn_s(N, K, s):
    k = s[0]
    if k == 'a':
        return mul_ok(N, K, s[1]), nz_atom(K, s[1]), atom_names(s[1])
    if k == 'ite':
        Nc = N | {s[1]}
        bz, _, az = mn_l(Nc, K, s[2])
        bn, _, an = mn_l(Nc, K, s[3])
        return bz and bn, K, [s[1]] + common(Nc, [az, an])
    if k == 'match':
        rs = [mn_l(N, K, a) for a in s[2]]
        return all(r[0] for r in rs), K, common(N, [r[2] for r in rs])
    if k == 'call':
        return True, K, list(s[2]) + list(s[3])
    if k == 'callIf':
        return True, K, [s[1]] + list(s[3])
    if k == 'dispatch':
        return True, K, list(s[3]) + list(s[4])
    if k == 'ret':
        return True, K, []
    raise ValueError(s)


def mn_l(N, K, ss):
    ok, names = True, []
    for s in ss:
        b, K, a = mn_s(N, K, s)
        ok = ok and b
        N = N | set(a)
        names += a
    return ok, K, names


# ---- the runs

def vals(ss):
    """The values the statements `ss` name, at any depth: every value the pass reads after a run."""
    out = set()
    for s in ss:
        k = s[0]
        if k == 'a':
            out.update(atom_names(s[1]))
        elif k == 'ite':
            out.add(s[1])
            out |= vals(s[2]) | vals(s[3])
        elif k == 'match':
            for a in s[2]:
                out |= vals(a)
        else:
            out.update(mn_s(set(), set(), s)[2])
    return out


def atoms(ss):
    n = 0
    for s in ss:
        if s[0] == 'a':
            n += 1
        elif s[0] == 'ite':
            n += atoms(s[2]) + atoms(s[3])
        elif s[0] == 'match':
            n += sum(atoms(a) for a in s[2])
    return n


def ranges(xs):
    """Sorted indices as ranges `[lo, hi)`."""
    out = []
    for x in sorted(xs):
        if out and out[-1][1] == x:
            out[-1][1] = x + 1
        else:
            out.append([x, x + 1])
    return [tuple(r) for r in out]


def nz_of(name):
    """`EndExec.nzOf`: the registry's nonzero values of the function (`FnReg.nzs`) and an `mlNames` specialization's
    region (`.n 1`)."""
    import glob
    import fnrules
    import re
    out = []
    for p in sorted(glob.glob(os.path.join(fnrules.OWNDIR, '*', 'Data.lean'))):
        if re.search(r'^def nzs\b', open(p, encoding='utf-8').read(), re.M):
            out += [v for f, v in fnrules.lean_def(os.path.basename(os.path.dirname(p)), 'Data', 'nzs') if f == name]
    ml = os.path.join(fnrules.GUEST, 'B1', 'Digest', 'MonoDefs.lean')
    m = re.search(r'^def mlNames : List FnId :=\s*\[([^\]]*)\]', open(ml, encoding='utf-8').read(), re.M)
    if name in re.findall(r'fn_idx% «([^»]+)»', m.group(1)):
        out.append(1)
    return out


def runs(key):
    """The runs of the function of stable name `key`: `[(length, N ranges, K ranges)]`, the last run the rest (none
    listed); `[]` for a body of at most `HEAVY` atoms."""
    params, body, name = BD.core_fn(BD.core_texts()[key])
    if atoms(body) <= HEAVY:
        return []
    N, K = set(params), set(nz_of(name))
    out, i = [], 0
    while True:
        j, n = i, 0
        while j < len(body) and (j == i or n + atoms([body[j]]) <= RUN):
            n += atoms([body[j]])
            j += 1
        if j == len(body):
            ok, _, _ = mn_l(N, K, body[i:])
            assert ok, (key, 'the last run fails the check')
            return out
        ok, K, a = mn_l(N, K, body[i:j])
        assert ok, (key, i, j)
        # only the values the rest of the body reads matter to its pass
        U = vals(body[j:])
        N, K = (N | set(a)) & U, K & U
        out.append((j - i, ranges(N), ranges(K)))
        i = j


def lean(rs):
    """`runs` as the Lean literal of `mz`."""
    def vs(r):
        return 'Res.vsOf [%s]' % ', '.join('(%d, %d)' % p for p in r)
    return '[%s]' % ', '.join('(%d, %s, %s)' % (n, vs(Nr), vs(Kr)) for n, Nr, Kr in rs)


def main(argv):
    if argv:
        for key in argv:
            rs = runs(key)
            print(key, len(rs) + 1 if rs else 1, 'runs', [n for n, _, _ in rs])
        return
    for key, text in sorted(BD.core_texts().items()):
        n = atoms(BD.core_fn(text)[1])
        if n > HEAVY:
            print(key, n)


if __name__ == '__main__':
    main(sys.argv[1:])
