"""`lean_pcs_cap`'s contracts (`sigc.py`): `lean_pcs_cap(cap, flags, nodes_g)` and its loop over the nodes above the cap's
leaves."""
from sigseed import cell, num, ex, run, lt, sig


def _reads(cap, flags, lo, hi):
    """What the nodes `lo <= x < hi` read: node `x`'s flag at cell `x` of `flags`, its two children's six cells at
    cell `6 x` of `cap` and its own three at cell `3 x`, in the order `lean_pcs_cap_node` reads them."""
    return ([run(cell(0, [(flags, 1)]), lo, hi, 1, 0)] + [run(cell(j, [(cap, 1)]), lo, hi, 6, 0) for j in (0, 3, 4, 5)]
            + [run(cell(j, [(cap, 1)]), lo, hi, 3, 0) for j in range(3)]
            + [run(cell(j, [(cap, 1)]), lo, hi, 6, 0) for j in (1, 2)])


CONTRACTS = {
    # the nodes `1 <= x < e(nodes_g)`
    'lean_pcs_cap': sig(3, 0, preR=_reads(3, 4, num(1), ex(5))),
    # its loop (`xn, nodes_g, flags, cap`): the nodes from the counter's
    'lean_pcs_cap_loop0': sig(4, 0, preR=_reads(6, 5, ex(3), ex(4)), term=[lt(ex(3), ex(4))]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
