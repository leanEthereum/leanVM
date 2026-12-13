"""`level_repeats`' contracts (`sigc.py`), the repeats' count runtime (`repeats_g`)."""
from sigseed import cell, num, ex, run, lt, sig
import fnrules
Q_FOLD = fnrules.guest_const('Q_FOLD')


def _positions(o, n):
    """The level's positions `queries·g^j` at frame cell `o`, `j` up to `n_last`'s exponent (frame cell `n`)."""
    return run(cell(0, [(o, 1)]), num(0), ex(n, 1), 1, 0)


# every query's fold, written at its return
_FOLDS = run(cell(Q_FOLD, [(2, 1)]), num(0), ex(4, 1), 1, 0)

CONTRACTS = {
    # `level_repeats(queries, repeats_g, n_last)`: the positions read, the folds written at return
    'level_repeats': sig(range(5), None, [], preR=[_positions(2, 4)], postR=[_FOLDS]),
    # its loop (`xd, repeats_g, n_last, queries`)
    'level_repeats_loop0': sig(range(6), 6, [], preR=[_positions(5, 4)], term=[lt(ex(2), ex(3))]),
}

# The folds are its semantic contract's (`CoreMode/Fn/level_repeats/`): the opened queries' are written before it,
# each repeat's by its iteration, which no static signature says. So its heap signature does not give its contract's
# fold run (`CFun.xpost`, `sem.py`), and its loop reads the opener's fold, `queries·pair[1]·g^Q_FOLD`, in a run of that
# one cell at a ghost, `pair[1]` (`CFun.xpre`).
SEM_XPOST = {'level_repeats': [_FOLDS]}
_QUERIES = fnrules.val('level_repeats_loop0', 'queries')
# its ghost's body value, `pair[1]`, as its Lean data says (`CoreMode.FnReg.vgLoops`)
(_OPENER,), = (vs for k, vs in fnrules.lean_def('level_repeats', 'Data', 'vgLoops') if k == 'level_repeats_loop0')


SEM_XPRE = {'level_repeats_loop0': ((_OPENER,), [((((_QUERIES, 1), (('g', 0), 1)), Q_FOLD), 1, ((), 0), ((), 1))])}


def sub(k, c):
    """Its loop's read of the opener's fold: a cell of the ghost's run (`CoreMode.vgSub`), or None."""
    if k != 'level_repeats_loop0' or c != (((_QUERIES, 1), (_OPENER, 1)), Q_FOLD):
        return None
    import infer
    return ('sub', c, ((((_QUERIES, 1), (infer.GB, 1)), Q_FOLD), 1, ('num', 0), ('num', 1)))


def ghost(k, r):
    return r[0] == 'sub' and sub(k, r[1]) == r

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent facts (`Res.expFacts`, `ExpOk`): the level's last query's exponent, carried down from its callers
# (its `expCarry`, `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('level_repeats', 'Data', 'expFacts')


def arg_bound_mono(k, x):
    """Its exponent bound of the parameter `x` (`EXP_FACTS`): where the parameter times a power of `g` bounds a
    callee's run."""
    return next((b for f, p, o, b in EXP_FACTS if f == k and p == x and o is None), None)
