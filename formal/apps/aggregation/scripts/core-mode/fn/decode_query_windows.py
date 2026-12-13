"""`decode_query_windows`' contracts (`sigc.py`): its specializations `decode_query_windows__L{depth}_L{cap_depth}`."""
import fnrules
from sigseed import cell, num, run, prun, sig

QW, BITS, Q_WINS = (fnrules.guest_const(c) for c in ('QW', 'FIELD_BITS', 'Q_WINS'))


def per_word(depth):
    """The query positions a squeezed word holds."""
    return BITS // depth


def n_win(depth, cap):
    """A position's windows: its path's, `QW` bits each, then the cap leaf's index."""
    return (depth - cap) // QW + 1


def widths(depth, cap):
    """The widths of the windows it reads back through `tabs`, as its body cuts the word: each position's path
    windows and cap window, a window that crosses a limb in its two parts, then the bits above the last position."""
    ws = set()
    for j in range(per_word(depth)):
        cut = 64 - j * depth % 64
        for i in range(n_win(depth, cap)):
            off, width = (depth - cap, cap) if i + 1 == n_win(depth, cap) else (QW * i, QW)
            ws |= {width} if off + width <= cut or off >= cut else {cut - off, width - (cut - off)}
    top = per_word(depth) * depth
    return sorted(ws | {min(7, BITS - top - 7 * i) for i in range((BITS - top + 6) // 7)})


def tab_runs(depth, cap, o):
    """The window tables it reads, `tabs` (frame cell `o`) up to each width's bound."""
    return [run(cell(0, [(o, 1)]), num(0), num(2 ** w), 1, 0) for w in widths(depth, cap)]


def records(depth, cap, o, lo, hi, S, ds):
    """What it leaves in the query records at frame cell `o`, over the runs `(lo, hi, S, d)`, `d ∈ ds`: the positions,
    the windows' pointers, and each pointer's windows."""
    wins = [run(cell(Q_WINS, [(o, 1)]), lo, hi, S, d) for d in ds]
    return [run(cell(0, [(o, 1)]), lo, hi, S, d) for d in ds] + wins, \
        [prun(r, range(n_win(depth, cap))) for r in wins]


# `decode_query_windows(squeezed_word, queries, tabs)`: the window tables read, the word's positions and their
# windows' pointers written at `queries`, each pointer's windows in its frame.
def _contract(depth, cap):
    postR, postP = records(depth, cap, 3, num(0), num(per_word(depth)), 1, [0])
    return sig(range(5), None, [], preR=tab_runs(depth, cap, 4), postR=postR, postP=postP)


CONTRACTS = {k: _contract(*s) for k, s in fnrules.shapes('decode_query_windows').items()}

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
