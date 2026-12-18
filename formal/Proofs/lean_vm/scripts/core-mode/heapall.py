"""Every function's heap certificate at its callees' own heap signatures: what `CoreMode/HeapModed.lean`'s
`moded_of_certs` composes over the guest's tree (`CertOk`: each caller's view of a callee is that callee's view,
`agreeL`: its own signature without the runs of its preconditions its semantic contract writes at its entry, `xpre`,
with the runs of its guarantees its contract writes at its return, `xpost`, `HeapModed.viewOf`, `sem.py`).

The certificates are first found as `callc.py` (bodies with calls, with residuals `callcres.py`, heap contracts
`callhc.py`), as `callcres.py`'s leaves for the bodies without calls the former leave (`leaves`), and as `loopcc.py`
(loop helpers), each at its contract (`sigc.py`) translated; each function's own heap signature (`own`) is then
fixed. Then every function with calls is inferred again with each callee's view (`view`) as the caller's
(`hcsig`), the same features tried. A leaf whose contract promises guarantees no path writes (a frame cell past a
frame run, which the core semantics does not write) keeps the others (`prune`).

`results()` returns `({key: dict(cert, cs, own, hcs, ...)}, {key: reason})` for every function of the guest; `--emit`
writes their Lean modules (`heapemit.py`), `--check` with it writes nothing and fails when a file differs.

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/heapall.py --why | --emit [--check]"""
import os, sys, copy, collections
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
    """The solver's read witnesses, facts and runs from the residual families (`callcres.hooked`), set; their
    undoing."""
    import callcres
    cm = callcres.hooked()
    cm.__enter__()
    return lambda: cm.__exit__(None, None, None)


def feat_sets(k):
    """The feature sets `callcres.extend` tries, in its order (`callcres.feature_sets`)."""
    import callcres
    return callcres.feature_sets(k, {'ptr', 'pfr'})


def infer_fn(k, S, hcsig=None, drop=(), extra=()):
    """`k`'s certificate by `callc.infer_one` at the feature sets in turn, residuals of families allowed (a loop
    helper's by `infer_loop`)."""
    import callcres
    if k in I.IS_LOOP:
        return infer_loop(k, S, hcsig, drop, extra)
    err = None
    for feats in feat_sets(k):
        try:
            return with_feats(feats, lambda: callc.infer_one(
                k, S, allow=callcres.res_ok, hcsig=hcsig, drop=drop, extra=extra))
        except No as e:
            err = err or e
    raise err


def infer_loop(k, S, hcsig=None, drop=(), extra=()):
    """A loop helper's certificate by `loopcc.infer_one`, then with reads at any index of a run (`idx`, `rules`), then
    under the feature sets of a body with calls (`feat_sets`, the families' facts set by the caller's
    `solver_res`); the first failure is the one reported."""
    import loopcc
    try:
        return with_feats({'ptr', 'pfr'}, lambda: loopcc.infer_one(k, S, hcsig, drop, extra))
    except No as e:
        err = e
    for feats in ({'ptr', 'pfr', 'idx', 'rules'},) + tuple(feat_sets(k)):
        try:
            return with_feats(feats, lambda: loopcc.infer_one(k, S, hcsig, drop, extra))
        except No:
            pass
    raise err


def own_of(k, S, extra=()):
    """`k`'s own heap signature before any guarantee is dropped, with the guarantees `extra`."""
    if k in I.IS_LOOP:
        import loopcc
        return loopcc.own_of(k, S, extra=extra)
    np, nr = len(I.CORE[k][0]), len(next(s[1] for s in I.CORE[k][1] if s[0] == 'ret'))
    callc.CORE_BODY['body'], callc.CORE_BODY['k'] = I.CORE[k][1], k
    own = callc.own_sig(S[k], np, nr, callc.gl_of(k))
    callc.add_guarantees(own, extra)
    return own


def xruns(c):
    """`c`'s runs exempt from its callers' view (`sem.py`, `HeapModed.SemD.xpre`, `xpost`), as the inference's runs:
    its preconditions' runs its semantic contract writes at its entry, its guarantees' runs it writes at its return."""
    import sem
    np, nr = len(I.CORE[c][0]), len(next((s[1] for s in I.CORE[c][1] if s[0] == 'ret'), []))
    return sem.xpre(c)[1], sem.xpost(c, np + nr)


def view(c, own):
    """**A caller's view of `c`** (`HeapModed.viewOf`): its own signature `own` without its exempt preconditions'
    runs, with its exempt guarantees' runs."""
    xs, xp = xruns(c)
    if not xs and not xp:
        return own
    v = own.clone()
    v.preR = [q for q in v.preR if q not in xs]
    v.postR = list(v.postR) + list(xp)
    return v


def views(owns):
    """The callers' views of the signatures `owns` (`view`)."""
    return {c: view(c, h) for c, h in owns.items()}


def view_sig(c, sig):
    """`view` on an emitted signature (`HeapModed.viewS`), the exempt runs as `HcSig.«c».xpre`, `xpost` state them."""
    xs, xp = xruns(c)
    if not xs and not xp:
        return sig
    EM = callc._em()
    np = len(I.CORE[c][0])
    xs = [EM.crun(x, np) for x in xs]
    v = copy.copy(sig)
    v.preR = [q for q in sig.preR if q not in xs]
    v.postR = list(sig.postR) + [EM.crun(x, np) for x in xp]
    return v


def view_key(c, R):
    """A caller's view of `c` in `R`, as its key (`callc.lcsigK`)."""
    return callc.lcsigK(view_sig(c, R[c]['cert'].sig))


def run_of(fld, x):
    """The run of a run guarantee (`postR`, `postRN`: the item; `postPR`: its run), else `None`."""
    return x if fld in ('postR', 'postRN') else x[0] if fld == 'postPR' else None


def with_hi(fld, x, h):
    """The run guarantee `x` up to the constant `h`."""
    r = run_of(fld, x)
    r2 = (r[0], r[1], r[2], I.num(h))
    return r2 if fld != 'postPR' else (r2, x[1])


def longest(ok, a, b):
    """The largest `m` in `[a, b]` with `ok(m)` (`ok` monotone, true below some point), or `None`."""
    best = None
    while a <= b:
        m = (a + b) // 2
        if ok(m):
            best, a = m, m + 1
        else:
            b = m - 1
    return best


def narrow(k, S, hcsig, drop, extra, fld, x):
    """The run guarantee `x` narrowed to what the certificate witnesses with `drop` left out and `extra` stated, or
    `None`: a pointer run's pointers with a prefix of the cells past them (`postPR`), else the run's longest prefix (a
    constant upper bound). The cells left out are past what the paths write (a frame run's end)."""
    def passes(e):
        try:
            infer_fn(k, S, hcsig, drop=drop, extra=list(extra) + [(fld, e)])
            return True
        except No:
            return False
    if fld == 'postPR' and len(x[1]) > 1 and list(x[1]) == list(range(len(x[1]))):
        n = longest(lambda m: passes((x[0], tuple(range(m)))), 1, len(x[1]) - 1)
        if n is not None:
            return (fld, (x[0], tuple(range(n))))
    r = run_of(fld, x)
    if r is None or r[2][0] or r[3][0]:
        return None
    h = longest(lambda m: passes(with_hi(fld, x, m)), r[2][1] + 1, r[3][1] - 1)
    return None if h is None else (fld, with_hi(fld, x, h))


def prune(k, S, hcsig=None, extra=()):
    """`k` without the own guarantees no path writes: each guarantee alone kept if the certificate then passes; a
    run guarantee not kept stated up to what the paths write (`narrow`)."""
    own = own_of(k, S, extra)
    every = [(f, x) for f in GUARANTEES for x in getattr(own, f, ())]
    keep = []
    for g in every:
        try:
            infer_fn(k, S, hcsig, drop=frozenset(x for x in every if x != g), extra=extra)
            keep.append(g)
        except No:
            pass
    drop = frozenset(x for x in every if x not in keep)
    ex = list(extra)
    for g in sorted(drop, key=repr):
        n = narrow(k, S, hcsig, drop, ex, *g)
        if n is not None and n not in ex:
            ex.append(n)
    r = infer_fn(k, S, hcsig, drop=drop, extra=ex)
    r['dropped'], r['extra'] = sorted(drop, key=repr), ex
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

    vw = views(owns)

    def one(k):
        try:
            if k in I.IS_LOOP:
                r = infer_loop(k, S, vw)
            else:
                r = infer_fn(k, S, vw, drop=frozenset(R1[k].get('dropped', ())))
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


VIEW = ('post', 'postR', 'postP', 'postPR', 'postQ', 'postV', 'retEq')


def callees(k):
    """The functions `k` calls, by stable name, but itself (a loop's tail)."""
    out = set()
    for s in I.stmts(I.CORE[k][1]):
        if s[0] == 'call':
            out.add(I.callee(s[1]))
        elif s[0] == 'callIf':
            out.add(I.callee(s[2]))
        elif s[0] == 'dispatch':
            out.update(I.callee(f) for f in s[2])
    out.discard(k)
    return out


PRE = ('pre', 'preR', 'preP', 'prePR')


def view_diff(c, S, own):
    """The guarantees a caller's view of `c` (its contract translated, `callc.callee_sig`) states and `own` lacks;
    the preconditions `own` states and the view does not."""
    np, nr = len(I.CORE[c][0]), len(next(s[1] for s in I.CORE[c][1] if s[0] == 'ret'))
    v = callc.callee_sig(S[c], np, nr, postq=True)
    ex = [(f, x) for f in VIEW for x in getattr(v, f, ()) if x not in getattr(own, f, ())]
    ex += [('retM', (j, m)) for j, m in sorted(v.retM.items()) if j not in own.retM]
    return ex, [(f, x) for f in PRE for x in getattr(own, f, ()) if x not in getattr(v, f, ())]


def extend(c, S, owns, rc):
    """`c` stating besides the guarantees of its callers' views it witnesses (`view_diff`, each alone kept if the
    certificate then passes, else a run narrowed to what the paths write), and without the preconditions the views
    do not state that it does not need; or `None` if nothing changes. What was tried and refused is kept in
    `rc['refused']`."""
    ex0, drop = list(rc.get('extra', ())), frozenset(rc.get('dropped', ()))
    refused = rc.setdefault('refused', set())
    gs, ps = view_diff(c, S, view(c, owns[c]))
    owns = views(owns)
    new = [e for e in gs if e not in ex0 and e not in refused]
    unpre = [p for p in ps if p not in drop and ('pre', p) not in refused]
    if not new and not unpre:
        return None
    kept = []
    for e in new:
        if e not in drop:
            try:
                infer_fn(c, S, owns, drop=drop, extra=ex0 + kept + [e])
                kept.append(e)
                continue
            except No:
                pass
        refused.add(e)
        n = narrow(c, S, owns, drop | {e}, ex0 + kept, *e)
        if n is not None and n not in ex0 + kept:
            kept.append(n)
    for p in unpre:
        try:
            infer_fn(c, S, owns, drop=drop | {p}, extra=ex0 + kept)
            drop = drop | {p}
        except No:
            refused.add(('pre', p))
    if not kept and drop == frozenset(rc.get('dropped', ())):
        return None
    r = infer_fn(c, S, owns, drop=drop, extra=ex0 + kept)
    r['extra'], r['dropped'], r['refused'] = ex0 + kept, sorted(drop, key=repr), refused
    return r


def below(ks):
    """The functions `ks` call, transitively, callees before their callers."""
    out, seen = [], set()

    def visit(k):
        stack = [(k, iter(sorted(callees(k))))]
        seen.add(k)
        while stack:
            f, it = stack[-1]
            c = next(it, None)
            if c is None:
                stack.pop()
                out.append(f)
            elif c not in seen:
                seen.add(c)
                stack.append((c, iter(sorted(callees(c)))))
    for k in sorted(ks):
        if k not in seen:
            visit(k)
    return [k for k in out if k not in ks]


def again(k, S, owns, rk):
    """`k` inferred again at the callees' signatures `owns`, its guarantees `rk`'s, pruned (`prune`) where its own
    guarantees are then unwitnessed: `(result, None)` or `(None, reason)`."""
    owns = views(owns)
    try:
        ex, drop = list(rk.get('extra', ())), frozenset(rk.get('dropped', ()))
        try:
            r = infer_fn(k, S, owns, drop=drop, extra=ex)
            r['extra'], r['dropped'] = ex, sorted(drop, key=repr)
        except No as e:
            if not str(e).startswith('unwitnessed'):
                raise
            r = prune(k, S, owns, extra=ex)
        r['refused'] = rk.get('refused', set())
        return r, None
    except No as e:
        return None, e


def callers_of():
    """`{c: the functions calling c}`."""
    out = collections.defaultdict(set)
    for k in I.CORE:
        for c in callees(k):
            out[c].add(k)
    return out


def third(S, R1, R2, why, rounds=8):
    """The functions round 2 left out again: the functions they call, callees first, stating the guarantees their
    callers' views had and they witness (`extend`); every caller of a changed signature inferred again, pruned
    (`prune`) where its own guarantees are then unwitnessed, until nothing changes."""
    R, fails = dict(R2), dict(why)
    recs = {k: dict(r) for k, r in R1.items()}
    recs.update(R2)
    owns = {k: r['own'] for k, r in R1.items()}
    callers = callers_of()
    undo = solver_res()
    try:
        for _ in range(rounds):
            changed = set()
            for c in below(set(fails)):
                if c in R:
                    r = extend(c, S, owns, recs[c])
                    if r is not None:
                        R[c] = recs[c] = r
                        owns[c] = r['own']
                        changed.add(c)
            todo = set(fails) | {k for c in changed for k in callers[c] if k not in changed}
            while todo:
                ks = sorted(todo)
                todo = set()
                for k, (r, e) in zip(ks, pmap(lambda k: again(k, S, owns, recs.get(k, {})), ks)):
                    if r is None:
                        fails[k] = str(e)
                        R.pop(k, None)
                        continue
                    fails.pop(k, None)
                    if 'hc' in recs.get(k, {}):
                        r['hc'] = recs[k]['hc']
                    R[k] = recs[k] = r
                    if k not in owns or r['own'].key() != owns[k].key():
                        owns[k] = r['own']
                        todo |= callers[k]
            if not changed or not fails:
                break
    finally:
        undo()
    return R, fails


def stale(k, R):
    """`k`'s view of some callee is not that callee's view (`view_key`)."""
    return any(I.callee(f) in R and callc.lcsigK(h) != view_key(I.callee(f), R) for f, h in R[k]['cs'].items())


def close(S, R, why, rounds=8):
    """Every caller whose view of a callee is not that callee's view (the callee changed after the caller's last
    inference) inferred again at the callees' views, their callers in turn where its own signature changes, until
    every view is its callee's (`CertOk`'s `agreeL`)."""
    R, fails = dict(R), dict(why)
    owns = {k: r['own'] for k, r in R.items()}
    callers = callers_of()
    undo = solver_res()
    try:
        todo = {k for k in R if stale(k, R)}
        for _ in range(rounds):
            if not todo:
                break
            ks = sorted(todo)
            todo = set()
            for k, (r, e) in zip(ks, pmap(lambda k: again(k, S, owns, R[k]), ks)):
                if r is None:
                    fails[k] = str(e)
                    R.pop(k)
                    continue
                if 'hc' in R[k]:
                    r['hc'] = R[k]['hc']
                if callc.self_sig(r) != callc.self_sig(R[k]):
                    todo |= callers[k] & R.keys()
                R[k] = r
                owns[k] = r['own']
            todo = {k for k in R if stale(k, R)}
        for k in sorted(todo):
            fails[k] = 'view: a callee\'s signature is not its view'
            R.pop(k)
    finally:
        undo()
    return R, fails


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
    R3, why3 = third(S, R1, R2, why2)
    R4, why4 = close(S, R3, why3)
    why1.update(why4)
    return R4, why1


if __name__ == '__main__' and '--why' in sys.argv:
    R, why = results()
    print('heapall: %d of %d functions' % (len(R), len(I.CORE)))
    for k, e in sorted(why.items()):
        print(' ', k, e[:200])
    print(collections.Counter(e.split(':')[0] for e in why.values()))
elif __name__ == '__main__' and '--emit' in sys.argv:
    R, why = results()
    if why:
        raise SystemExit('heapall: no certificate for %s' % ', '.join(sorted(why)))
    import heapemit
    heapemit.emit(R, '--check' in sys.argv)
