"""`lean_pcs_pack`'s contracts (`sigc.py`): the function and its loop over the cells."""
import fnrules
from sigseed import cell, ex, lt, num, run, sig

CONTRACTS = {
    # `lean_pcs_pack(lanes, cells, n_g)`: the `log(n_g)` cells written at `cells`. The two lanes a cell read at `lanes` are
    # its semantic contract's (`CoreMode/Fam/HashSemDefs.lean`): its caller holds them as strands of another stride.
    'lean_pcs_pack': sig(range(5), None, [], postR=[run(cell(0, [(3, 1)]), num(0), ex(4), 1, 0)]),
    # its loop (`i, n_g, cells, lanes`): each iteration's two lanes read, its cell written.
    'lean_pcs_pack_loop0': sig(range(6), 6, [],
                          preR=[run(cell(d, [(5, 1)]), ex(2), ex(3), 2, 0) for d in range(2)],
                          term=[lt(ex(2), ex(3))],
                          postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 0)]),
}


def _xpre():
    """The two lanes a cell read at `lanes`, runs exempt at entry, over no ghost."""
    lanes, _, n_g = fnrules.I.CORE[fnrules.I.callee('lean_pcs_pack')][0]
    return (), [((((lanes, 1),), d), 2, ((), 0), (((n_g, 1),), 0)) for d in range(2)]


SEM_XPRE = {'lean_pcs_pack': _xpre}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []

# its exponent fact (`Res.expFacts`, `ExpOk`): the number of cells, carried down from its caller (its `expCarry`,
# `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('lean_pcs_pack', 'Data', 'expFacts')
