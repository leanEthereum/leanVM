"""`lean_pcs_residual_slow`'s contracts (`sigc.py`): its specializations `lean_pcs_residual_slow__L{mu}_L{yr}`, the query counts
runtime (`batches_g`, `rest_g`, cells 6, 7), which it passes to `level_residual_slow`."""
from sigseed import sig, cell, num, ex, run
import fnrules

B = fnrules.guest_const('RES_BATCH')

# `lean_pcs_residual_slow(queries, pts, lam, zero, batches_g, rest_g)`: `level_residual_slow`'s reads, the level's `mu`
# challenges `pts·g^t` and the positions `[0, RES_BATCH b + r)`: the batches' strands up to `batches_g`'s exponent, the
# rest's from `queries·batches_g^RES_BATCH`.
CONTRACTS = {k: sig(range(8), None, [8],
                    pre=[cell(t, [(3, 1)]) for t in range(mu)],
                    preR=[run(cell(0, [(2, 1)]), num(0), ex(6), B, d) for d in range(B)] +
                    [run(cell(0, [(2, 1), (6, B)]), num(0), ex(7), 1, 0)])
             for k, (mu, _) in fnrules.shapes('lean_pcs_residual_slow').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
