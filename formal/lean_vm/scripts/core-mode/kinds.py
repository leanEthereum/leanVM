"""The token values of the guest's core IR (`CoreMode.Fam.RefKinds`): each function's values holding a `KECCAK` token,
inferred over the whole program, and the typing the kernel checks (`Memory.Fn.tokOk`).

A token value: a `KECCAK`'s `more` output or linked token, or a value a copy, a call's argument or return, or a
`ret` joins to one (union-find over every function's values, its parameters and its return positions). The typing:
branch conditions, messages, value outputs, a non-linked token and every other atom's values name no token; a copy
keeps the kind; a call's arguments and returns have the callee's kinds; a path defines a token once (a `more` output,
a copy's destination, a token load that reads, a call's return) and uses it (a linked token, a copy's source, an
argument, a returned value, a token load that stores) only after its definition or as a parameter, at most once.

The module written: each function's token values as a bit set (`tokTable`, by function index) and each function's
signature (`sigVec`, lane `g` of 64 bits: its parameter count, its parameters' kinds from bit 8, its returned values'
kinds from bit 40; `Memory.sgN`, `sgP`, `sgR`), which a call's check reads for its callee.

Usage: python3 -I scripts/core-mode/kinds.py [--emit | --check] [--stats] (from formal/lean_vm; prints the failures,
exit 1 on any; `--emit` writes `LeanVM/Guest/CoreMode/Pack/Kinds.lean`, `--check` compares it)"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import coreir  # noqa: E402
import genfiles  # noqa: E402
import packed  # noqa: E402


def dest_uses(d):
    return list(d[1]) if d[0] == 'stack' else [d[1]]


def hint_uses(h):
    k = h[0]
    if k == 'witness': return dest_uses(h[2])
    if k == 'bits': return [h[1]] + dest_uses(h[4])
    if k == 'bitsExp': return [h[1]] + dest_uses(h[3])
    if k == 'digitsExp': return [h[1]] + ([h[6]] if h[6] is not None else []) + dest_uses(h[7])
    if k == 'windowsExp': return [h[1]] + dest_uses(h[5])
    if k == 'limbs': return [h[1]] + list(h[2])
    if k == 'log2Ceil': return [h[4]] + dest_uses(h[1])
    if k == 'inverse': return [h[1], h[2]]
    if k == 'alloc': return [h[1]]
    if k == 'allocDyn': return [h[1], h[2]]
    if k == 'keccakFree': return []
    raise ValueError(h)


def atom_vals(a):
    """Every value an atom names (`atomUses ++ atomTmps`)."""
    k = a[0]
    if k == 'const': return [a[1]]
    if k in ('add', 'mul'): return [a[1], a[2], a[3]]
    if k == 'copy': return [a[1], a[2]]
    if k == 'load': return [a[1], a[2]]
    if k == 'assertEq': return [a[1], a[2]]
    if k == 'assertNe': return [a[1], a[2], a[3]]
    if k == 'rangeCheck': return list(a[1:6])
    if k == 'assertInK': return [a[1], a[2]]
    if k == 'keccak': return list(a[1]) + [a[2]] + list(a[3])
    if k == 'frameAddr': return [a[1]] + list(a[2])
    if k == 'hint': return hint_uses(a[1])
    if k == 'touch': return [a[1], a[2]]
    raise ValueError(a)


class UF:
    def __init__(self): self.p = {}
    def find(self, x):
        p = self.p
        while p.setdefault(x, x) != x:
            p[x] = p[p[x]]; x = p[x]
        return x
    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b: self.p[a] = b


def stmts(body):
    for s in body:
        yield s
        if s[0] == 'ite':
            yield from stmts(s[2]); yield from stmts(s[3])
        elif s[0] == 'match':
            for arm in s[2]: yield from stmts(arm)


def infer(core, stable):
    """The token nodes: `(k, v)` a value of function `k`, `(k, 'r', i)` its `i`-th return."""
    uf, seeds = UF(), set()
    for k, (params, body) in core.items():
        for s in stmts(body):
            if s[0] == 'a':
                a = s[1]
                if a[0] == 'copy': uf.union((k, a[1]), (k, a[2]))
                elif a[0] == 'keccak':
                    fl = a[5]
                    if fl.more and len(a[3]) == 3: seeds.add((k, a[3][2]))
                    if fl.linked: seeds.add((k, a[2]))
            elif s[0] in ('call', 'callIf', 'dispatch'):
                gs = [s[1]] if s[0] == 'call' else [s[2]] if s[0] == 'callIf' else s[2]
                args = s[2] if s[0] == 'call' else s[3]
                rets = s[3] if s[0] == 'call' else [] if s[0] == 'callIf' else s[4]
                for g in gs:
                    g = stable[g]
                    for i, v in enumerate(args): uf.union((k, v), (g, core[g][0][i]))
                    for i, v in enumerate(rets): uf.union((k, v), (g, 'r', i))
            elif s[0] == 'ret':
                for i, v in enumerate(s[1]): uf.union((k, v), (k, 'r', i))
    roots = {uf.find(x) for x in seeds}
    return lambda x: uf.find(x) in roots


def check_fn(k, params, body, T, Tp, Tr, stable, err):
    """The typing of function `k`'s body under its token values `T`, its callees' parameter and return kinds `Tp`,
    `Tr`."""
    def no(vs, what):
        for v in vs:
            if v in T: err('%s: %s names token %d' % (k, what, v))

    def kinds(g, args, rets, what):
        ps = core_params[g]
        if len(args) != len(ps): err('%s: %s arguments of %s' % (k, what, g))
        for i, v in enumerate(args):
            if (v in T) != (i < len(ps) and ps[i] in Tp[g]): err('%s: %s argument %d kind' % (k, what, i))
        for i, v in enumerate(rets):
            if (v in T) != (i in Tr[g]): err('%s: %s return %d kind' % (k, what, i))

    def use(v, must, used, what):
        if v in T:
            if v not in must: err('%s: %s uses token %d before its definition' % (k, what, v))
            if v in used: err('%s: %s uses token %d twice' % (k, what, v))
            used.add(v)

    def define(v, may, must, what):
        if v in T:
            if v in may: err('%s: %s defines token %d twice' % (k, what, v))
            may.add(v); must.add(v)

    def block(ss, must, may, used):
        """must: defined on every path here; may: on some; used: used on some path. Returns the three after."""
        for s in ss:
            if s[0] == 'a':
                a = s[1]
                if a[0] == 'keccak':
                    msgs, tok, outs, imm, fl = a[1:]
                    no([m for c, m in enumerate(msgs) if not fl.skips(c)], 'keccak message')
                    sw = fl.sw is not None
                    no([v for v, w in zip(outs[:2], (sw or fl.w0, sw or fl.w1)) if w], 'keccak value output')
                    if fl.linked: use(tok, must, used, 'linked keccak')
                    if fl.more:
                        if len(outs) != 3 or outs[2] not in T: err('%s: keccak more output not a token' % k)
                        else: define(outs[2], may, must, 'keccak')
                    else: no(outs[2:], 'keccak token output without more')
                elif a[0] == 'copy':
                    d, src = a[1], a[2]
                    if (d in T) != (src in T): err('%s: copy kind' % k)
                    elif d in T:
                        use(src, must, used, 'copy'); define(d, may, must, 'copy')
                elif a[0] == 'load':
                    d, p = a[1], a[2]
                    no([p], 'load pointer')
                    if d in T:
                        if d in must:
                            use(d, must, used, 'token store'); stores.append((k, d))
                        else:
                            if d in may: err('%s: token load %d defined on some path' % (k, d))
                            loads.append((k, d)); define(d, may, must, 'load')
                else:
                    no(atom_vals(a), a[0])
            elif s[0] == 'ite':
                no([s[1]], 'ite condition')
                r = [block(arm, set(must), set(may), set(used)) for arm in (s[2], s[3])]
                must = set.intersection(*(x[0] for x in r)); may = set.union(*(x[1] for x in r))
                used = set.union(*(x[2] for x in r))
            elif s[0] == 'match':
                no([s[1]], 'match selector')
                r = [block(arm, set(must), set(may), set(used)) for arm in s[2]]
                if r:
                    must = set.intersection(*(x[0] for x in r)); may = set.union(*(x[1] for x in r))
                    used = set.union(*(x[2] for x in r))
            elif s[0] == 'call':
                g = stable[s[1]]
                kinds(g, s[2], s[3], 'call')
                for v in s[2]: use(v, must, used, 'call')
                for v in s[3]: define(v, may, must, 'call')
            elif s[0] == 'callIf':
                no([s[1]], 'callIf condition')
                g = stable[s[2]]
                kinds(g, s[3], [], 'callIf')
                for v in s[3]: use(v, must, used, 'callIf')
            elif s[0] == 'dispatch':
                no([s[1]], 'dispatch selector')
                for g in s[2]: kinds(stable[g], s[3], s[4], 'dispatch')
                for v in s[3]: use(v, must, used, 'dispatch')
                for v in s[4]: define(v, may, must, 'dispatch')
            elif s[0] == 'ret':
                for i, v in enumerate(s[1]):
                    if (v in T) != (i in Tr[k]): err('%s: ret %d kind' % (k, i))
                    use(v, must, used, 'ret')
        return must, may, used

    p0 = {v for v in params if v in T}
    if len(set(params)) != len(params): err('%s: parameters not distinct' % k)
    block(body, set(p0), set(p0), set())


core_params = {}
stores, loads = [], []
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest', 'CoreMode', 'Pack', 'Kinds.lean'))


def lean(tabs, sigs):
    """The generated module: each function's token values as bit sets, and its signature, by function index."""
    rows = ',\n    '.join(', '.join(packed.nat_hex(x) if x else '0' for x in tabs[i:i + 8])
                           for i in range(0, len(tabs), 8))
    return genfiles.header('core-mode/kinds.py')(
        'LeanVM.Guest.CoreMode.Pack.Kinds',
        "Each function's token values and signature (`Memory.TokTyped`, `Memory.Fn.tokOk`), by function index.") + \
        """public import LeanVM.Guest.DataLit
meta import LeanVM.Guest.Packed.NatLit

namespace LeanVM.Guest.CoreMode

@[expose] public section

/-- Bit `k` of entry `f`: value `V.n k` of function `f` holds a `KECCAK` token. -/
noncomputable def tokTable : List Nat :=
  data%% [%s]

/-- Lane `g` (64 bits): function `g`'s parameter count, its parameters' kinds from bit 8, its returned values' kinds
from bit 40. -/
noncomputable def sigVec : Nat := %s

end

end LeanVM.Guest.CoreMode
""" % (rows, packed.nat_hex(packed.pack(sigs, 64)))


def main():
    D = coreir.load()
    core, stable = D['core'], D['stable']
    core_params.update({k: p for k, (p, _) in core.items()})
    tok = infer(core, stable)
    T = {k: {v for s in stmts(b) for v in svals(s)} | set(core[k][0]) for k, (_, b) in core.items()}
    Ts = {k: {v for v in vs if tok((k, v))} for k, vs in T.items()}
    Tr = {k: {i for i in range(64) if tok((k, 'r', i))} for k in core}
    errs = []
    for k, (params, body) in core.items():
        check_fn(k, params, body, Ts[k], Ts, Tr, stable, errs.append)
    if '--stats' in sys.argv:
        n = sum(1 for k in core if Ts[k])
        print('functions with tokens: %d of %d; token values: %d' % (n, len(core), sum(len(v) for v in Ts.values())))
        print('token stores: %d in %d functions; token reads: %d in %d functions' % (
            len(stores), len({k for k, _ in stores}), len(loads), len({k for k, _ in loads})))
    for e in errs[:200]:
        print(e)
    if errs:
        print('%d failures' % len(errs))
        return 1
    if '--emit' in sys.argv or '--check' in sys.argv:
        check = '--check' in sys.argv
        ids = {stable_key: coreir.BD.fn_id(name) for name, stable_key in stable.items()}
        nf = max(ids.values()) + 1
        tabs, sigs = [0] * nf, [0] * nf
        for k, (params, _) in core.items():
            tabs[ids[k]] = sum(1 << v for v in Ts[k])
            pk = sum(1 << i for i, v in enumerate(params) if v in Ts[k])
            rk = sum(1 << i for i in Tr[k])
            if len(params) >= 1 << 8 or pk >= 1 << 32 or rk >= 1 << 24:
                raise SystemExit('kinds: %s: signature past its lane' % k)
            sigs[ids[k]] = len(params) | pk << 8 | rk << 40
        stale = genfiles.sync({OUT: lean(tabs, sigs)}, [OUT] if os.path.exists(OUT) else [], check)
        genfiles.fail_if_stale(stale, check)
    return 0


def svals(s):
    if s[0] == 'a': return atom_vals(s[1])
    if s[0] in ('ite', 'match', 'callIf', 'dispatch'): vs = [s[1]]
    else: vs = []
    if s[0] == 'call': vs += s[2] + s[3]
    if s[0] == 'callIf': vs += s[3]
    if s[0] == 'dispatch': vs += s[3] + s[4]
    if s[0] == 'ret': vs += s[1]
    return vs


if __name__ == '__main__':
    sys.exit(main())
