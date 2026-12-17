"""The semantic contracts' exemptions of the static signatures (`CFun.xpost`, `CFun.xpre`, `LeanVM/Guest/CoreMode/Assemble.lean`),
from the rule files, which name the functions:

* `SEM_XPOST` `{k: [mode run]}`: the runs of `k`'s contract's `postR` (`sigseed.run` literals) that its own heap
  signature does not give: its semantic contract does (`CoreMode.FnReg.sems`);
* `SEM_XPRE` `{k: (values, runs)}`: the runs of `k`'s own heap signature's `preR` over ghost slots, which its mode
  signature does not have, as `(cell, stride, lo, hi)` over the parameters and the ghosts `('g', j)`, ghost `j` the
  body value `values[j]` (`CoreMode.FnReg.vgLoops`); its semantic precondition gives them at entry. An entry may be a
  function of no argument returning it."""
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


def lean(k, np, nr=0):
    """The last fields of `k`'s `CFun`: its semantic contracts' table, `xpost`, `xpre`."""
    import emitc
    return 'CoreMode.FnReg.semOf, [%s], [%s]' % (
        ', '.join(emitc.lrun(emitc.crun(r)) for r in xpost(k, np + nr)),
        ', '.join(emitc.lrun(emitc.crun(r, np)) for r in xpre(k)[1]))
