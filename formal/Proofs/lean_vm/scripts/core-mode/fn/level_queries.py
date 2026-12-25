"""`level_queries`' contracts (`sigc.py`): its specializations
`level_queries__L{n_queries}_L{base}_L{folds}_L{leaf_cells}_L{depth}_L{cap_depth}_L{mu}_L{final}`."""
from sigseed import cell, num, run, prun, sig
import fnrules
n_win = fnrules.rule('opening_queries').n_win
Q_WINS, Q_FOLD = fnrules.guest_const('Q_WINS'), fnrules.guest_const('Q_FOLD')
EQW_0 = fnrules.guest_const('EQW_0')
SPLIT_TAB, SPLIT_TAB_LEN = fnrules.guest_const('SPLIT_TAB'), fnrules.guest_const('SPLIT_TAB_LEN')


# `level_queries(lam, alphas, hs, queries, zeros, tabs)`: the level's challenges, at the final level the final
# polynomial's `2^mu` coefficients, the queries' positions and their windows read; every query's fold written, the root
# and `lam^n_queries` returned.
def _contract(n, folds, path_depth, n_hs, final):
    q = lambda k: run(cell(k, [(5, 1)]), num(0), num(n), 1, 0)
    return sig(range(8), None, [8, 9, 10],
               pre=[cell(j, [(3, 1)]) for j in range(folds)] + [cell(j, [(4, 1)]) for j in range(n_hs * final)],
               preR=[q(0), q(Q_WINS), run(cell(SPLIT_TAB, [(7, 1)]), num(0), num(SPLIT_TAB_LEN), 1, 0)],
               preP=[prun(q(Q_WINS), range(n_win(path_depth)))], postR=[q(Q_FOLD)],
               retV=['(10, %s)' % cell(0, [(2, n)])])


CONTRACTS = {k: _contract(n, folds, depth - cap, 2 ** mu, final)
             for k, (n, _, folds, _, depth, cap, mu, final) in fnrules.shapes('level_queries').items()}


# ---- its counts (`scripts/count`): its words, bounded per specialization

def _words(fs, L, f):
    """A bound of `B1.lqNB Deployed.fs` at the specialization of compiler name `f` (`Place/LqWords.lean`): its placed
    words at every count of zero lanes, its row weights (`EQW_0`, or the eq table's
    `2^(folds + 1) - 2`), `opening_queries` on `q / (1 + base)`
    iterations after `q % 2` paths alone at level 0; a loop's last call's tail frame counted as its frame
    (`Deployed.tailFs f <= Deployed.fs f`). `fs`: the frame sizes by compiler name; `L`: a stable name's compiler name."""
    import re
    q, base, folds, leaf, d, cd, mu, fin = map(int, re.findall(r'_L(\d+)', f[len('level_queries_'):]))
    N = q // (1 + base)
    loop = lambda n, k: fs(L(n)) + k * fs(L(n + '_loop0')) + fs(L(n + '_loop0'))
    rows = lambda n: max(fs(L('%s__L%d_L%d' % (n, folds, z))) for z in range(fnrules.guest_const('ZERO_LANES_CAP')))
    first = ((q % 2) * (fs(L('opening_first__L%d_L%d_L%d' % (folds, leaf, d - cd))) + rows('level0_row'))
             + N * rows('level0_rows') if base == 1 else 0)
    ff = loop('final_folds__L%d' % mu, q) if fin == 1 else 0
    return fs(f) + (EQW_0 if base == 1 else 2 ** (folds + 1) - 2) + 6 * 2 ** cd + fs(L('verify_merkle_cap__L%d' % cd)) + \
        loop('opening_queries__L%d_L%d_L%d_L%d' % (base, folds, leaf, d - cd), N) + \
        (2 * N + 2 if base == 1 else N + 2) + first + ff


def count_os_words(fs, L, f):
    """Its words' bound as a callee of an opening arm (`vsos.py`, `Count.wSBos`), or None for another function."""
    return _words(fs, L, f) if f in CONTRACTS else None


# counted within a ratio of those words, every specialization in one subtree (`Count/RatioV*`, `krLq*`)
RATIOV = {k: (4, 'Lq') for k in CONTRACTS}
RATIO_WORDS = {k: (lambda C, n: _words(C.fs, __import__('core').L, n)) for k in CONTRACTS}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
