"""`level_queries`' contracts (`sigc.py`): its specializations
`level_queries__L{n_queries}_L{base}_L{folds}_L{leaf_cells}_L{depth}_L{cap_depth}_L{mu}_L{n_hs}_L{hs_bits}_L{final}`."""
from sigseed import cell, num, run, prun, sig
import fnrules
n_win = fnrules.rule('opening_queries').n_win
Q_WINS, Q_FOLD = fnrules.guest_const('Q_WINS'), fnrules.guest_const('Q_FOLD')
SPLIT_TAB, SPLIT_TAB_LEN = fnrules.guest_const('SPLIT_TAB'), fnrules.guest_const('SPLIT_TAB_LEN')


# `level_queries(lam, coefs, hs, queries, zeros, tabs)`: the rounds' challenges, at the final level the final
# polynomial's coefficients, the queries' positions and their windows read; every query's fold written, the root and
# `lam^n_queries` returned.
def _contract(n, folds, path_depth, n_hs, final):
    q = lambda k: run(cell(k, [(5, 1)]), num(0), num(n), 1, 0)
    return sig(range(8), None, [8, 9, 10],
               pre=[cell(j, [(3, 1)]) for j in range(2 * folds)] + [cell(j, [(4, 1)]) for j in range(n_hs * final)],
               preR=[q(0), q(Q_WINS), run(cell(SPLIT_TAB, [(7, 1)]), num(0), num(SPLIT_TAB_LEN), 1, 0)],
               preP=[prun(q(Q_WINS), range(n_win(path_depth)))], postR=[q(Q_FOLD)],
               retV=['(10, %s)' % cell(0, [(2, n)])])


CONTRACTS = {k: _contract(n, folds, depth - cap, n_hs, final)
             for k, (n, _, folds, _, depth, cap, _, n_hs, _, final) in fnrules.shapes('level_queries').items()}


# ---- its counts (`scripts/count`): its loops' counts are hinted, so no static certificate bounds its trees

def _words(fs, L, f):
    """A bound of `Functions.lqNB BytecodeLevel.fs` at the specialization of compiler name `f` (`Place/LqWords.lean`): its placed
    words at every count of distinct positions and of zero lanes, `opening_queries` on `q / (1 + base)` iterations and
    `level_repeats` on `q - 1` repeats; a loop's last call's tail frame counted as its frame (`BytecodeLevel.tailFs f <= BytecodeLevel.fs
    f`). `fs`: the frame sizes by compiler name; `L`: a stable name's compiler name."""
    import re
    q, base, folds, leaf, d, cd, mu, nhs, hbits, fin = map(int, re.findall(r'_L(\d+)', f[len('level_queries_'):]))
    N = q // (1 + base)
    loop = lambda n, k: fs(L(n)) + k * fs(L(n + '_loop0')) + fs(L(n + '_loop0'))
    rows = lambda n: max(fs(L('%s__L%d_L%d' % (n, folds, z))) for z in range(fnrules.guest_const('ZERO_LANES_CAP')))
    first = (fs(L('opening_first__L%d_L%d_L%d' % (folds, leaf, d - cd))) + rows('level0_row') + N * rows('level0_rows')
             if base == 1 else 0)
    ff = loop('final_folds__L%d_L%d_L%d' % (mu, nhs, hbits), q) if fin == 1 else 0
    return fs(f) + 6 * 2 ** cd + fs(L('verify_merkle_cap__L%d' % cd)) + \
        loop('opening_queries__L%d_L%d_L%d_L%d' % (base, folds, leaf, d - cd), N) + \
        (2 * N + 2 if base == 1 else N + 2) + first + loop('level_repeats', q - 1) + ff


def count_os_words(fs, L, f):
    """Its words' bound as a callee of an opening arm (`vsos.py`, `Count.wSBos`), or None for another function."""
    return _words(fs, L, f) if f in CONTRACTS else None


# counted within a ratio of those words, every specialization in one subtree (`Count/RatioV*`, `krLq*`)
RATIOV = {k: (4, 'Lq') for k in CONTRACTS}
RATIO_WORDS = {k: (lambda C, n: _words(C.fs, __import__('core').L, n)) for k in CONTRACTS}

# its own Lean files beside its Functions proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
