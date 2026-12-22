"""`pcs_pack`'s contracts (`sigc.py`): the function and its loop over the cells."""
from sigseed import cell, ex, lt, num, run, sig

CONTRACTS = {
    # `pcs_pack(lanes, cells, n_g)`: two lanes a cell read at `lanes`, the `log(n_g)` cells written at `cells`.
    'pcs_pack': sig(range(5), None, [],
                    preR=[run(cell(d, [(2, 1)]), num(0), ex(4), 2, 0) for d in range(2)],
                    postR=[run(cell(0, [(3, 1)]), num(0), ex(4), 1, 0)]),
    # its loop (`i, n_g, cells, lanes`): each iteration's two lanes read, its cell written.
    'pcs_pack_loop0': sig(range(6), 6, [],
                          preR=[run(cell(d, [(5, 1)]), ex(2), ex(3), 2, 0) for d in range(2)],
                          term=[lt(ex(2), ex(3))],
                          postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 0)]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
