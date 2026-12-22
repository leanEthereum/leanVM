"""The semantic contracts' exemptions of the static signatures (`CFun.xpost`, `CFun.xpre`, `LeanVM/Guest/CoreMode/Assemble.lean`),
from the rule files, which name the functions:

* `SEM_XPOST` `{k: [mode run]}`: the runs of `k`'s contract's `postR` (`sigseed.run` literals) that its own heap
  signature does not give: its semantic contract does (`CoreMode.FnReg.sems`);
* `SEM_XPRE` `{k: (values, runs)}`: the runs of `k`'s own heap signature's `preR` over ghost slots, which its mode
  signature does not have, as `(cell, stride, lo, hi)` over the parameters and the ghosts `('g', j)`, ghost `j` the
  body value `values[j]` (`CoreMode.FnReg.vgLoops`); its semantic precondition gives them at entry. An entry may be a
  function of no argument returning it;
* `LK_LOOPS` `{k: L}`: `k` has a linked stream (`CoreMode.lkK`, `FnReg.lkLoops`): its own heap signature has one more
  ghost slot, after its own parameter words', and the run `[0, L)` at it (`CoreMode.lkRun`), which its mode signature
  does not have: its semantic contract's link gives it at entry (`SemC.lk`), so it is one of `CFun.xpre`."""
import compiled as C
import fnrules
import infer as I

_T = {}


def _table(name):
    if name not in _T:
        _T[name] = fnrules.table(name) or {}
    return _T[name]


def xpost_mode(k):
    """`k`'s exempt guarantee runs, as the mode signature's parsed runs."""
    return [C.parse(r) for r in _table('SEM_XPOST').get(I.callee(k), ())]


def xpost(k, n):
    """`CFun.xpost`: `k`'s exempt guarantee runs as heap runs over its `n` slots (parameters, then returned words)."""
    import callc
    return [callc.runX(r, n) for r in xpost_mode(k)]


def _ghosts(m):
    """A monomial with its ghost bases `('g', j)` the values `infer.GB + j`."""
    return I.mk(tuple((I.GB + b[1] if isinstance(b, tuple) else b, e) for b, e in m[0]), m[1])


def xpre(k):
    """`(values, runs)`: the body values `k`'s ghosts are, and `CFun.xpre`, its exempt precondition runs."""
    e = _table('SEM_XPRE').get(I.callee(k), ((), ()))
    vs, rs = e() if callable(e) else e
    return tuple(vs), [(_ghosts(q), S, _ghosts(lo), _ghosts(hi)) for q, S, lo, hi in rs]


# the ghost slot of a linked stream, by function, once its own signature is inferred (`lk_ghost`)
LK_SLOT = {}


def lk_len(k):
    """The length `L` of the run of `k`'s linked stream (`LK_LOOPS`), or None."""
    t = _table('LK_LOOPS')
    return t.get(I.callee(k), t.get(k))


def lk_run(j, L):
    """`CoreMode.lkRun`: a linked stream's run `[0, L)` over ghost `j`."""
    return (I.mk(((I.GB + j, 1),), 0), 1, I.num(0), I.num(L))


def lk_ghost(sig, k):
    """Adds `k`'s linked stream to its own heap signature `sig`, if it has one: one more ghost, after its own
    parameter words', and the run `[0, L)` at it (`CoreMode.lkGl`). False when its ghosts are of another kind."""
    L = lk_len(k)
    if L is None:
        return True
    if any(a[0] != 'gw' for a in sig.ghosts):
        return False
    LK_SLOT[k] = len(sig.ghosts)
    sig.preR = list(sig.preR) + [lk_run(len(sig.ghosts), L)]
    sig.ghosts = list(sig.ghosts) + [('lk',)]
    return True


def lk_value(k):
    """The value number of `k`'s linked stream's ghost; None before `k`'s own signature is inferred."""
    return I.GB + LK_SLOT[k] if k in LK_SLOT else None


def lk_res_run(k):
    """`k`'s linked stream's run as a residual states it, `[ghost]·[0, L)` over the ghost's value, for a rule file's
    `sub` hook, which states a read as a cell of it; None before `k`'s own signature is inferred."""
    v = lk_value(k)
    return None if v is None else ((((v, 1),), 0), 1, ('num', 0), ('num', lk_len(k)))


def lean(k, np, nr=0):
    """The last fields of `k`'s `CFun`: its semantic contracts' table, `xpost`, `xpre` (a linked stream's run last,
    over the ghost slot after the heap certificate's own parameter words')."""
    import emitc
    xs = [emitc.lrun(emitc.crun(r, np)) for r in xpre(k)[1]]
    if lk_len(k) is not None:
        xs.append('CoreMode.lkRun (core.params.length + hcert.sig.gw.length) %d' % lk_len(k))
    return 'CoreMode.FnReg.semOf, [%s], [%s]' % (
        ', '.join(emitc.lrun(emitc.crun(r)) for r in xpost(k, np + nr)), ', '.join(xs))
