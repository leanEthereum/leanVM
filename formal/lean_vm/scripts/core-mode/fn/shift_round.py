"""`shift_round`'s rules: its contract (`CONTRACTS`), the stream words its round reads (its semantic contract's)."""
from sigseed import sig, cell
import fnrules

# a round record's words: a sumcheck round's (`ROUND_SLOTS`), then the eq, below and successor products
SLOTS = fnrules.guest_const('SHIFT_SLOTS')

# `shift_round(rd, chi_k, rho, xk, tabs)`: the record at `rd` read; the next record (`rd·g^SLOTS`) and the challenge
# `rho·xk` written
CONTRACTS = {'shift_round': sig(
    range(7), None, [],
    pre=[cell(k, [(2, 1)]) for k in range(SLOTS)],
    post=[cell(SLOTS + k, [(2, 1)]) for k in range(SLOTS)] + [cell(0, [(4, 1), (5, 1)])])}

# Its round reads the two stream words at its record's cursor, `rd[ROUND_CURSOR]`, a word of the stream no static
# signature names: its semantic contract's (`CoreMode/Fn/shift_round/`), runs of one cell at a ghost, the cursor
# (`CFun.xpre`).
# its ghost's body value, the cursor, as its Lean data says (`CoreMode.FnReg.vgLoops`)
(_CUR,), = (vs for k, vs in fnrules.lean_def('shift_round', 'Data', 'vgLoops') if k == 'shift_round')

SEM_XPRE = {'shift_round': ((_CUR,), [((((('g', 0), 1),), o), 1, ((), 0), ((), 1)) for o in range(2)])}


def sub(k, c):
    """Its round's read of a stream word at the cursor: a cell of the ghost's run (`CoreMode.vgSub`), or None."""
    if k != 'shift_round' or tuple(c[0]) != ((_CUR, 1),) or c[1] not in (0, 1):
        return None
    import infer
    return ('sub', c, ((((infer.GB, 1),), c[1]), 1, ('num', 0), ('num', 1)))


def ghost(k, r):
    return r[0] == 'sub' and sub(k, r[1]) == r

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
