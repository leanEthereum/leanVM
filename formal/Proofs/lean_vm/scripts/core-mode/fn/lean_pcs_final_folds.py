"""`lean_pcs_final_folds`' contracts (`sigc.py`): its specializations `lean_pcs_final_folds__L{yr}`, the final polynomial scaled
and `final_folds` at `yr` variables, and its return."""
import fnrules
from sigseed import cell, num, ex, run, sig
Q_FOLD = fnrules.guest_const('Q_FOLD')


# `lean_pcs_final_folds(queries, msg, n_g)` over `yr` variables: the final polynomial's `2^yr` words `msg·g^j` and every
# query's position and fold read, the query count runtime (`n_g`, cell 4); its return in frame cell `5`.
def _contract(yr):
    return sig(range(5), None, [5], pre=[cell(j, [(3, 1)]) for j in range(2 ** yr)],
               preR=[run(cell(k, [(2, 1)]), num(0), ex(4), 1, 0) for k in (0, Q_FOLD)])


CONTRACTS = {k: _contract(*s) for k, s in fnrules.shapes('lean_pcs_final_folds').items()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
