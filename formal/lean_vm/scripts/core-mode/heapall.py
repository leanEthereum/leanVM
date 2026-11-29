"""Every function's heap certificate at its callees' own heap signatures: what `CoreMode/HeapModed.lean`'s
`moded_of_certs` composes over the guest's tree (`CertOk`: each caller's view of a callee is that callee's own
signature, `agreeL`).

The certificates are first found as `callc.py` (bodies with calls, with residuals `callcres.py`, heap contracts
`callhc.py`), as `callcres.py`'s leaves for the bodies without calls the former leave (`leaves`), and as `loopcc.py`
(loop helpers), each at its contract (`sigc.py`) translated; each function's own heap signature (`own`) is then
fixed. Then every function with calls is inferred again with each callee's own signature as the caller's view
(`hcsig`), the same features tried. A leaf whose contract promises guarantees no path writes (a frame cell past a
frame run, which the core semantics does not write) keeps the others (`prune`).

`results()` returns `({key: dict(cert, cs, own, hcs, ...)}, {key: reason})` for every function of the guest."""
import os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import callc  # noqa: E402
from pmap import pmap  # noqa: E402

No = callc.No
GUARANTEES = ('post', 'postR', 'postP', 'postPR', 'postN', 'postRN')


def with_feats(feats, f):
    """`f()` with the inference's features `feats`."""
    saved = set(I.F)
    I.F.clear()
    I.F.update(feats)
    try:
        return f()
    finally:
        I.F.clear()
        I.F.update(saved)


def solver_res():
    """The solver's read witnesses and facts from the residual families (`callcres.extend`'s), set; their undoing."""
    import callcres
    EM = callc._em()
    base, EM.Solver.pt = callcres.cs_reads(EM)
    basef, EM.Solver.fact = callcres.sel_facts(EM)
    _, EM.Solver.fact = callcres.expq_facts(EM)
    _, EM.Solver.fact = callcres.fn_facts(EM)

    def undo():
        EM.Solver.pt, EM.Solver.fact = base, basef
    return undo


def feat_sets(k):
    """The feature sets `callcres.extend` tries, in its order."""
    import callcres
    F = callcres.FEATURES
    return ((F, {'ptr', 'pfr'}, F | {'armblock'}, F | {'dup'}, F | {'dup', 'nohs'}, F | {'retP', 'retM', 'callIfR'}) +
            callcres.VT_FEATS.get(k, ()))


def infer_fn(k, S, hcsig=None, drop=()):
    """`k`'s certificate by `callc.infer_one` at the feature sets in turn, residuals of families allowed."""
    import callcres
    err = None
    for feats in feat_sets(k):
        try:
            return with_feats(feats, lambda: callc.infer_one(
                k, S, allow=lambda k, res: callcres.res_ok(k, res, S), hcsig=hcsig, drop=drop))
        except No as e:
            err = err or e
    raise err


def infer_loop(k, S, hcsig=None):
    """A loop helper's certificate by `loopcc.infer_one`, then with reads at any index of a run (`idx`, `rules`)."""
    import loopcc
    try:
        return with_feats({'ptr', 'pfr'}, lambda: loopcc.infer_one(k, S, hcsig))
    except No:
        return with_feats({'ptr', 'pfr', 'idx', 'rules'}, lambda: loopcc.infer_one(k, S, hcsig))


def prune(k, S):
    """`k` without the own guarantees no path writes: each guarantee alone kept if the certificate then passes."""
    G = S[k]
    np, nr = len(I.CORE[k][0]), len(next(s[1] for s in I.CORE[k][1] if s[0] == 'ret'))
    callc.CORE_BODY['body'], callc.CORE_BODY['k'] = I.CORE[k][1], k
    own = callc.own_sig(G, np, nr, callc.gl_of(k))
    every = [(f, i) for f in GUARANTEES for i in range(len(getattr(own, f)))]
    keep = []
    for g in every:
        try:
            infer_fn(k, S, drop=frozenset(x for x in every if x != g))
            keep.append(g)
        except No:
            pass
    drop = frozenset(x for x in every if x not in keep)
    r = infer_fn(k, S, drop=drop)
    r['dropped'] = sorted(drop)
    return r


def leaf(k, S):
    try:
        return infer_fn(k, S), None
    except No as e:
        if not str(e).startswith('unwitnessed'):
            return None, e
    try:
        return prune(k, S), None
    except No as e:
        return None, e


def first(S):
    """The certificates at the contracts translated (`callc.results`, `leaf`, `loopcc.results`)."""
    import loopcc
    R, _ = callc.results()
    out, why = dict(R), {}
    rest = [k for k in sorted(I.CORE) if k not in R and k not in I.IS_LOOP]
    undo = solver_res()
    try:
        for k, (r, e) in zip(rest, pmap(lambda k: leaf(k, S), rest)):
            if r is None:
                why[k] = str(e)
            else:
                out[k] = r
    finally:
        undo()
    L, lwhy = loopcc.results()
    out.update(L)
    for k in I.IS_LOOP:
        if k not in L:
            why[k] = 'loop: not taken'
    return out, why


def second(S, R1):
    """Every function with calls again, its callees at their own signatures (`R1`'s)."""
    owns = {k: r['own'] for k, r in R1.items()}
    callers = [k for k in sorted(R1) if any(s[0] in ('call', 'callIf', 'dispatch') and
                                            not (s[0] == 'callIf' and I.callee(s[2]) == k)
                                            for s in I.stmts(I.CORE[k][1]))]

    def one(k):
        try:
            if k in I.IS_LOOP:
                r = infer_loop(k, S, owns)
            else:
                r = infer_fn(k, S, owns, drop=frozenset(R1[k].get('dropped', ())))
            if r['own'].key() != owns[k].key():
                raise No('own signature changed')
            return r, None
        except No as e:
            return None, e
    out, why = dict(R1), {}
    undo = solver_res()
    try:
        for k, (r, e) in zip(callers, pmap(one, callers)):
            if r is None:
                why[k] = str(e)
                del out[k]
            else:
                for f in ('hc', 'dropped'):
                    if f in R1[k]:
                        r[f] = R1[k][f]
                out[k] = r
    finally:
        undo()
    return out, why


def results():
    """`_results`, computed once while its inputs are unchanged (`memo.py`)."""
    import memo
    return memo.cached('heapall.results', _results)


def _results():
    import route
    S = route.sigs()
    I.F.clear()
    I.F.update({'ptr', 'pfr'})
    R1, why1 = first(S)
    R2, why2 = second(S, R1)
    why1.update(why2)
    return R2, why1


if __name__ == '__main__' and '--why' in sys.argv:
    R, why = results()
    print('heapall: %d of %d functions' % (len(R), len(I.CORE)))
    for k, e in sorted(why.items()):
        print(' ', k, e[:200])
    print(collections.Counter(e.split(':')[0] for e in why.values()))
