"""`claim_list_chain`'s rules: its contract, the claims' cells it writes, `[0, n)` (`n_g = g^n`); its count by its tree's
shape (`claim_list_digest`'s)."""
from sigseed import cell, num, ex, run, sig

# its byte table `byte_bits` (cell 7) read at a hinted byte's exponent below 256 (`claim_tails`)
CONTRACTS = {'claim_list_chain': sig(range(8), None, [8, 9], preR=[run(cell(0, [(7, 1)]), num(0), num(256), 1, 0)],
                                     postR=[run(cell(0, [(2, 1)]), num(0), ex(3), 6, d) for d in range(6)])}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family (`claim_list_digest`'s); its frame weight in `MvCountData`
COUNT_SHAPE = {'claim_list_chain': 'V'}
COUNT_OM = {'claim_list_chain': ('MvCountData', 3)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
