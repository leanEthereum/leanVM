"""`lean_pcs_cap_hints`' contracts (`sigc.py`), one per depth: its specializations `lean_pcs_cap_hints__L{depth}`."""
import fnrules
from sigseed import cell, num, run, sig


def _hints(depth):
    """`lean_pcs_cap_hints()` at `depth`: it returns `cap`, the pointer `leaves` to the cap's leaves and the pointer
    `reached` to their flags, into two buffers of its own that it hints and has `lean_pcs_cap` check. Written at return: cell
    `0` of `cap` and the nodes' cells from `3`, hinted as one run; past `leaves`, the `3 · 2^depth` cells of the cap's
    leaves; past `reached`, their `2^depth` flags."""
    leaves = 2 ** depth
    return sig(range(2), None, [2, 3, 4],
               post=[cell(0, [(2, 1)])] + [cell(j, [(2, 1)]) for j in range(3, 6 * leaves)]
               + [cell(j, [(3, 1)]) for j in range(3 * leaves)] + [cell(j, [(4, 1)]) for j in range(leaves)],
               postR=[run(cell(3, [(2, 1)]), num(0), num(6 * leaves - 3), 1, 0),
                      run(cell(0, [(3, 1)]), num(0), num(3 * leaves), 1, 0),
                      run(cell(0, [(4, 1)]), num(0), num(leaves), 1, 0)])


CONTRACTS = {k: _hints(depth) for k, (depth,) in fnrules.shapes('lean_pcs_cap_hints').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
