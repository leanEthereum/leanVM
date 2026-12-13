"""`certify_placement`'s rules."""

# range-checked point indices (`rcpts`), its buffers through its hinted order (`perm`)
FEATURES = {'certify_placement': [{'rcpts', 'perm'}]}

from fnrules import val, lean_def

# its ranks' group values (`CoreMode.cpRanks`, `Functions.Tables.cpRB`), as its Lean data says, and its `group_base`
CP_RANKS = lean_def('certify_placement', 'Fam', 'cpRanks')
CP_BASE = val('certify_placement', 'group_base')


def fam(k, r):
    """`CoreMode.cpPerm`: its cell `[group_base]·g^j`, `j < 11`, one of `[group_base]·[v]` over its ranks' groups."""
    return k == 'certify_placement' and r[0] == 'subP' and r[1][0] == ((CP_BASE, 1),) and r[1][1] < len(CP_RANKS) and \
        tuple(r[2]) == tuple((((CP_BASE, 1), (v, 1)), 0) for v in CP_RANKS)

from sigseed import sig, cell, num, run
from fnrules import guest_const

# `kappa_base`'s cells (`N_TABLES + 2`), its kappas' powers `g_squares[kappa]` (`.hp 2 i`), the rank keys at
# `RANK_KEYS_AT`, the powers' run `[0, SIZE_BITS)` and the rank keys', the columns' offsets (`N_COMMITTED_COLS`)
_NK, _SB, _RK = guest_const('N_TABLES') + 2, guest_const('SIZE_BITS'), guest_const('RANK_KEYS_AT')
_NC = guest_const('N_COMMITTED_COLS')


def _sq(k, i):
    """The cell `g_squares·kappa_base[i]·g^k`."""
    return '⟨0, %d, [((.fr 3), 1), ((.hp 2 %d), 1)]⟩' % (k, i)


# `certify_placement(kappa_base, g_squares)`: its `N_TABLES + 2` kappas and the cells of `g_squares` its groups read;
# it returns `g^(Σ 2^kappa)` and the columns' offsets buffer
_POST = [_sq(6, 7), _sq(19, 0), _sq(_RK, 1), _sq(_RK + 6, 7), _sq(_RK + 19, 0)]
_SQR = [run(cell(0, [(3, 1)]), num(0), num(_SB), 1, 0), run(cell(0, [(3, 1)]), num(0), num(_SB), 1, _RK)]
CONTRACTS = {'certify_placement': sig(
    range(4), None, [4, 5],
    pre=[cell(i, [(2, 1)]) for i in range(_NK)] + _POST + [_sq(16, 0), _sq(_RK + 16, 0), _sq(0, 1)] +
    [_sq(k, i) for i in range(2, _NK) for k in (0, _RK)],
    preR=_SQR, post=_POST,
    postR=[run(cell(0, [(2, 1)]), num(0), num(_NK), 1, 0)] + _SQR + [run(cell(0, [(5, 1)]), num(0), num(_NC), 1, 0)])}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
