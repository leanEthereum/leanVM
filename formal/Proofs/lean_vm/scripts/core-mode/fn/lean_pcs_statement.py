"""`lean_pcs_statement`'s rules: its contract (`sigc.py`) and its read of the last lane, its own family's residual."""
import fnrules
from sigseed import cell, ex, num, run, sig

# the lanes of a claim's hash
LANES = 5

# `lean_pcs_statement(hl, out, ksel, tabs)`, `k = log(ksel) + 1` claims: the `LANES k` lanes read at `hl`, a strand a
# lane of a claim's hash, and the count byte `tabs[g^k]` of the byte table; the three cells of the statement's hash
# written at `out`.
CONTRACTS = {'lean_pcs_statement': sig(range(6), None, [],
                                  preR=[run(cell(d, [(2, 1)]), num(0), ex(4, 1), LANES, 0) for d in range(LANES)]
                                  + [run(cell(0, [(5, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)],
                                  post=[cell(j, [(3, 1)]) for j in range(3)])}


def _lane(k):
    """Its read of the last lane, at `hl·ksel^5·g^4`, is the cell of index `e(ksel)` of the last strand of the lanes at
    `hl`, whose run is `[0, e(ksel) + 1)`: the residual `g^0 < ksel·g`, the run not empty
    (`CoreMode.Own.lean_pcs_statement.laneLt`); None for another function."""
    if fnrules.I.callee(k) != 'lean_pcs_statement':
        return None
    ksel = fnrules.I.CORE['lean_pcs_statement'][0][2]
    return ('lt', ('num', 0), ('mono', (((ksel, 1),), 1)))


def fam(k, r):
    """Its own family (`CoreMode.Own.lean_pcs_statement.fams`): the last lane's strand not empty, under any branch
    conditions or none."""
    return _lane(k) is not None and (r[2] if r[0] == 'under' else r) == _lane(k)


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
