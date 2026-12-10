"""`verify_bus_gkr`'s rules."""
import fnrules
from sigseed import sig, cell, num, ex, run, stream

# a loop's runs where it is not entered (`join`), point runs (`ptsrun`), range-checked point indices (`rcpts`), a run
# made up of pieces in scope (`chain`)
FEATURES = {'verify_bus_gkr': [{'join', 'ptsrun', 'rcpts', 'chain'}]}

# the point triangle's loop, whose run preconditions may be over its counter (`infer.py`)
CTR_PRE = {'verify_bus_gkr_loop0'}

# its point copy: `zeta[x] = row[x]` from `x` below `bound`
CONTRACTS = {'verify_bus_gkr_loop0': sig(
    range(6), 6, [],
    preR=[run(cell(0, [(5, 1)]), ex(2), ex(3), 1, 0)], term=['(%s, %s)' % (ex(2), ex(3))],
    postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 0)])}

# `verify_bus_gkr(fs0, cursor, g_bus_mu, zeta, tabs, stream)`: the root-most layer's words at the cursor (two roots,
# then at most twelve children), the point of `log g_bus_mu` coordinates at `zeta` and the three leaf values returned
CONTRACTS['verify_bus_gkr'] = sig(
    range(8), None, [8, 9, 10],
    pre=[cell(k, [(3, 1)]) for k in range(14)], preR=[stream(7)],
    post=[cell(k, [(10, 1)]) for k in range(3)],
    postR=[run(cell(0, [(3, 1)]), num(0), num(14), 1, 0), run(cell(0, [(5, 1)]), num(0), ex(4), 1, 0), stream(7)])


# ---- its counts (`scripts/count`)

# counted within a ratio of these words (`verify_sub`'s `vsCountT`) and its ratios checked (`Count/RatioV`): order,
# Lean name
RATIO_WORDS = {'verify_bus_gkr': 39767}
RATIOV = {'verify_bus_gkr': (0, 'Vbg')}

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 0) (`sigc.SPONGE`)
SPONGE = {k: (0, 0) for k in fnrules.names('verify_bus_gkr')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/Count/Fn/verify_bus_gkr.lean',
    'LeanVM/Guest/Count/VbgMax.lean',
    'LeanVM/Guest/B1/Gkr/**',
    'LeanVM/Guest/B1/Sumcheck/Gkr.lean',
]
