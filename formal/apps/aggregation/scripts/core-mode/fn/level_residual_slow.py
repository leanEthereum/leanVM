"""`level_residual_slow`'s contracts (`sigc.py`): its specializations `level_residual_slow__L{prefix}_L{yr}_L{vanish}`,
the query count runtime (`batches_g`, `rest_g`, cells 7, 8)."""
from sigseed import sig, cell, num, ex, run
import fnrules

# `level_residual_slow(positions, fold_cs, tail_cs, lam, zero, batches_g, rest_g)`: at `zero ≠ 0` its sum's reads, the
# challenges `fold_cs·g^t`, `t < prefix`, `tail_cs·g^j`, `j < yr`, and the positions `[0, RES_BATCH b + r)`: the
# batches' strands up to `batches_g`'s exponent, the rest's from `positions·batches_g^8`.
CONTRACTS = {k: sig(range(9), None, [9],
                    pre=[cell(t, [(3, 1)]) for t in range(p)] + [cell(j, [(4, 1)]) for j in range(y)],
                    preR=[run(cell(0, [(2, 1)]), num(0), ex(7), 8, d) for d in range(8)] +
                    [run(cell(0, [(2, 1), (7, 8)]), num(0), ex(8), 1, 0)])
             for k, (p, y, _) in fnrules.shapes('level_residual_slow').items()}

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
