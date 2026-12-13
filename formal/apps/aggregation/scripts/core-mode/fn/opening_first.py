"""`opening_first`'s contracts (`sigc.py`): its specializations `opening_first__L{folds}_L{leaf_cells}_L{path_depth}`."""
from sigseed import cell, num, run, prun, sig
import fnrules
_Q = fnrules.rule('opening_queries')
reads, win, n_win = _Q.reads, _Q.win, _Q.n_win


# `opening_first(cap, flags, coefs, queries, links, tabs, n_last, zeros)`: what a path reads and `links·g^0`, the
# path's run stored at `links·g^1`, its windows written.
def _contract(folds, path_depth):
    pre, preR, preP = reads(folds, path_depth, 4, 5, 7, 8)
    own = run(cell(1, [(6, 1)]), num(0), num(1), 1, 0)
    return sig(range(10), None, [], pre=pre + [cell(0, [(6, 1)])], preR=preR, preP=preP, post=[cell(1, [(6, 1)])],
               postR=[own],
               postP=[prun(own, range(win(path_depth), win(path_depth) + n_win(path_depth)))])


CONTRACTS = {k: _contract(f, d) for k, (f, _, d) in fnrules.shapes('opening_first').items()}

# its path's reads through `prev`, by the loops' hooks (`fn/opening_queries.py`: `sub`, `ghost`, `fam`, `fact`)
for _k, (_, _, _d) in fnrules.shapes('opening_first').items():
    _Q._DEPTHS[_k] = _d
SEM_XPRE = {_k: (lambda _k=_k: _Q.xpre(_k)) for _k in fnrules.shapes('opening_first')}
FA_STORES = set(fnrules.shapes('opening_first'))


# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): the level's last query's exponent, carried down from its callers
# (its `expCarry`, `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('opening_first', 'Data', 'expFacts')


def arg_bound_mono(k, x):
    """Its exponent bound of the parameter `x` (`EXP_FACTS`): where the parameter times a power of `g` bounds a
    callee's run."""
    return next((b for f, p, o, b in EXP_FACTS if f == k and p == x and o is None), None)
