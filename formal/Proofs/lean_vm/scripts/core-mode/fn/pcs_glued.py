"""`pcs_glued`'s contract (`sigc.py`), and the runs it reads at counts loaded from the level's records, which its
semantic precondition gives (`CoreMode/Fn/pcs_glued/`, `CoreMode/Fam/PcsGluedDefs.lean`'s `gluedEntry`)."""
from sigseed import sig, cell
import fnrules

_LV = [fnrules.guest_const(k) for k in ('LV_QUERIES', 'LV_LAM', 'LV_LAM_INV', 'LV_SCALE', 'LV_OOD')]
_LS = [fnrules.guest_const(k) for k in ('LS_MUSEL', 'LS_MU', 'LS_QB', 'LS_QR')]
B, Q_FOLD = fnrules.guest_const('RES_BATCH'), fnrules.guest_const('Q_FOLD')

# `pcs_glued(lv, ls, pts, pts1, acc)`: the level's glued part read through `lv`, its counts through `ls`, the running
# weight and claim at `acc`'s cells `0`, `1`, the new ones written at `2`, `3`.
CONTRACTS = {'pcs_glued': sig(range(7), None, [],
                              pre=[cell(k, [(2, 1)]) for k in _LV] + [cell(k, [(3, 1)]) for k in _LS] +
                              [cell(k, [(6, 1)]) for k in (0, 1)],
                              post=[cell(k, [(6, 1)]) for k in (2, 3)])}

# ---- the runs read at loaded counts, through loaded pointers

_LOADS = {}


def loads(k):
    """The words `pcs_glued` loads from the level's records, `(queries, ood, mu_g, qb, qr)`: the queries' and the
    out-of-domain point's pointers through `lv`, the three counts through `ls`."""
    name = fnrules.I.callee(k)
    if name not in _LOADS:
        params, body = fnrules.I.CORE[name][:2]
        at = {(s[1][2], s[1][3]): s[1][1] for s in fnrules.I.stmts(body) if s[0] == 'a' and s[1][0] == 'load'}
        lv, ls = params[0], params[1]
        g = fnrules.guest_const
        _LOADS[name] = (at[lv, g('LV_QUERIES')], at[lv, g('LV_OOD')], at[ls, g('LS_MU')], at[ls, g('LS_QB')],
                        at[ls, g('LS_QR')])
    return _LOADS[name]


def _xpre(k):
    """`SEM_XPRE`'s entry: the ghosts `queries, ood, mu_g, qb, qr`, and over them the runs its callees read: the
    queries' positions and folds, the batches' strands below `qb`'s exponent and the rest's from `queries·qb^RES_BATCH`
    below `qr`'s; below `mu_g`'s exponent, the out-of-domain point and the coordinates at `pts` and `pts1`."""
    params = fnrules.I.CORE[fnrules.I.callee(k)][0]
    g = lambda j: ('g', j)
    zero, word = ((), 0), lambda b: (((b, 1),), 0)
    runs = [((((g(0), 1),), o + d), B, zero, word(g(3))) for o in (0, Q_FOLD) for d in range(B)]
    runs += [((((g(0), 1), (g(3), B)), o), 1, zero, word(g(4))) for o in (0, Q_FOLD)]
    runs += [((((b, 1),), 0), 1, zero, word(g(2))) for b in (g(1), params[2], params[3])]
    return loads(k), runs


# Off until the rows of `CoreMode/Fam/PcsGluedLoop.lean` are registered and the solver matches a callee's run over the
# loaded words with the own run over their ghosts (`ghost` below; `CoreMode.vgSub` takes one cell today, not a run).
SEMANTIC = False
SEM_XPRE = {'pcs_glued': (lambda: _xpre('pcs_glued'))} if SEMANTIC else {}


def ghost(k, r):
    """`CoreMode.vgSub`: a callee's run over the loaded words is the own run over their ghosts, the same run."""
    I = fnrules.I
    if not SEMANTIC or I.callee(k) != 'pcs_glued':
        return False
    if r[0] == 'under':
        r = r[2]
    if r[0] != 'subR':
        return False
    at = {I.GB + j: v for j, v in enumerate(loads(k))}
    mono = lambda m: I.mk(tuple((at.get(b, b), e) for b, e in m[0]), m[1])
    idx = lambda i: i if i[0] == 'num' else ('val', at.get(i[1], i[1])) if i[0] == 'val' else ('mono', mono(i[1]))
    (q, S, lo, hi), (Q, S2, lo2, hi2) = r[1], r[2]
    return S == S2 and I.mk(*q) == mono(Q) and lo == idx(lo2) and hi == idx(hi2)


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
