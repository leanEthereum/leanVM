"""`pcs_open`'s contracts (`sigc.py`): `pcs_open(nsel, crec, point, oodp, tabs)` and its two loops, over the levels
(`pcs_open_loop0`) and over the glued claims (`pcs_open_loop1`).

Drafted by the inference (`sigdraft.py`) at its callees' contracts, as literals: the claim record's ten cells read at
`crec`, the window tables' runs at `tabs`; the level loop reads the shape's rows at `levels·xl^PCS_LS` and the chain
record at `chain·xl^PCS_LV`, and writes the next record; the glued loop reads both and the running pair at `acc·xl^2`,
and writes the next pair. What a contract cannot state is left to the shape record's family (`CoreMode/Fn/pcs_shape/`):
the level count against the size, and the reads through the shape and the chain records in `pcs_open` itself."""
import fnrules

CONTRACTS = {
    'pcs_open':
        '[0, 1, 2, 3, 4, 5, 6], none, [⟨0, 7, [((.fr 3), 1)]⟩, ⟨0, 8, [((.fr 3), 1)]⟩, ⟨0, 9, [((.fr 3), 1)]⟩, ⟨0, 6, [((.fr 3), 1)]⟩, ⟨0, 5, [((.fr 3), 1)]⟩, ⟨0, 0, [((.fr 3), 1)]⟩, ⟨0, 1, [((.fr 3), 1)]⟩, ⟨0, 2, [((.fr 3), 1)]⟩, ⟨0, 3, [((.fr 3), 1)]⟩, ⟨0, 4, [((.fr 3), 1)]⟩], [⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 4), 1, 0⟩, ⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 64), 1, 0⟩, ⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 2), 1, 0⟩, ⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 8), 1, 0⟩, ⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 16), 1, 0⟩, ⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 32), 1, 0⟩, ⟨⟨0, 0, [((.fr 6), 1)]⟩, (.num 0), (.num 128), 1, 0⟩], [], [], [], [], [], [], [], [], [], [], []',
    'pcs_open_loop0':
        '[0, 1, 2, 3, 4, 5, 6, 7], (some 8), [⟨0, 0, [((.fr 2), 10), ((.fr 4), 1)]⟩, ⟨0, 1, [((.fr 2), 10), ((.fr 4), 1)]⟩, ⟨0, 2, [((.fr 2), 10), ((.fr 4), 1)]⟩, ⟨0, 3, [((.fr 2), 10), ((.fr 4), 1)]⟩, ⟨0, 4, [((.fr 2), 10), ((.fr 4), 1)]⟩], [⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 4), 1, 0⟩, ⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 64), 1, 0⟩, ⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 2), 1, 0⟩, ⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 8), 1, 0⟩, ⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 16), 1, 0⟩, ⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 32), 1, 0⟩, ⟨⟨0, 0, [((.fr 7), 1)]⟩, (.num 0), (.num 128), 1, 0⟩, ⟨⟨0, 4, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 3, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 8, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 5, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 7, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 6, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩], [((.ex (.fr 2) 0), (.ex (.fr 3) 0))], [], [], [], [⟨⟨0, 5, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 6, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 7, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 8, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 9, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 10, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 11, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 12, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 13, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 14, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩], [], [], [(⟨⟨0, 10, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])], [], [], []',
    'pcs_open_loop1':
        '[0, 1, 2, 3, 4, 5, 6, 7, 8], (some 9), [⟨0, 0, [((.fr 2), 2), ((.fr 8), 1)]⟩, ⟨0, 1, [((.fr 2), 2), ((.fr 8), 1)]⟩], [⟨⟨0, 5, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 6, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 7, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 8, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 9, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 8, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 9, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 1, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩, ⟨⟨0, 2, [((.fr 5), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 10, 0⟩], [((.ex (.fr 2) 0), (.ex (.fr 3) 0))], [], [], [], [⟨⟨0, 2, [((.fr 8), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 2, 0⟩, ⟨⟨0, 3, [((.fr 8), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 2, 0⟩], [], [], [], [], [], []',
}

# The levels' loop passes the opening's stream on to its level without a parameter that reaches it: a linked stream
# (`sem.py`), the run `[0, PCS_STREAM_CAP)` at the word the contract's link names (`CoreMode.Own.pcs_shape.sems`).
LK_LOOPS = {'pcs_open_loop0': fnrules.guest_const('PCS_STREAM_CAP')}


def arg_bound(k, x):
    """The exponent bound, plus one, of the level count less one (`final[0]`), where it bounds a loop's runs: below
    `PCS_MAX_LEVELS` at every size, a residual of the rows family (`fn/pcs_shape.py`'s `fam`)."""
    if fnrules.I.callee(k) == 'pcs_open' and x == fnrules.val('pcs_open', 'final[0]'):
        return fnrules.guest_const('PCS_MAX_LEVELS')
    return None

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
