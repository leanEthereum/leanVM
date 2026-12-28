"""`lean_pcs_statement`'s rules: its contract (`sigc.py`) and its read of the last lane, its own family's residual."""
import fnrules
from sigseed import cell, ex, num, run, sig

# the lanes of a claim's hash
LANES = 5

# `lean_pcs_statement(hl, slot, ksel)`, `k = log(ksel) + 1` claims: the `LANES k` lanes read at `hl`, a strand a lane of a
# claim's hash, the three cells of the statement's hash written at `slot`.
CONTRACTS = {'lean_pcs_statement': sig(range(5), None, [],
                                  preR=[run(cell(d, [(2, 1)]), num(0), ex(4, 1), LANES, 0) for d in range(LANES)],
                                  post=[cell(j, [(3, 1)]) for j in range(3)])}


def _lane(k):
    """Its read of the last lane, at `hl·lane_g`, as a cell of the last strand: the residual `sub cell run` over its
    values `hl`, `lane_g` and `ksel` (`CoreMode.Own.lean_pcs_statement.laneSub`); None for another function."""
    if fnrules.I.callee(k) != 'lean_pcs_statement':
        return None
    hl, _, ksel = fnrules.I.CORE['lean_pcs_statement'][0]
    lane = fnrules.val('lean_pcs_statement', 'lane_g')
    return ('sub', (tuple(sorted(((hl, 1), (lane, 1)))), 0),
            ((((hl, 1),), LANES - 1), LANES, ('num', 0), ('mono', (((ksel, 1),), 1))))


def sub(k, cl):
    """The read of the last lane: a cell of the last strand, stated under the site's path."""
    r = _lane(k)
    return ('under', None, r) if r is not None and cl == r[1] else None


def fam(k, r):
    """Its own family (`CoreMode.Own.lean_pcs_statement.fams`): the read of the last lane in the last strand, under any
    branch conditions or none."""
    return _lane(k) is not None and (r[2] if r[0] == 'under' else r) == _lane(k)


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
