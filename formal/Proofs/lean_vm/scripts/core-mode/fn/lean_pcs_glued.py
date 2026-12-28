"""`lean_pcs_glued`'s contract (`sigc.py`), and the runs it reads at counts loaded from the level's records, which its
semantic precondition gives (`CoreMode/Fn/lean_pcs_glued/`, `CoreMode/Fam/LeanPcsGluedDefs.lean`'s `gluedEntry`)."""
from sigseed import sig, cell
import fnrules

# what it reads of the level's record and of its shape row
LV = [fnrules.guest_const(k) for k in ('LV_QUERIES', 'LV_LAM', 'LV_LAM_INV', 'LV_SCALE', 'LV_OOD')]
LS = [fnrules.guest_const(k) for k in ('LS_MUSEL', 'LS_MU', 'LS_QB', 'LS_QR')]
B, Q_FOLD = fnrules.guest_const('RES_BATCH'), fnrules.guest_const('Q_FOLD')

# `lean_pcs_glued(lv, ls, pts, pts1, acc)`: the level's glued part read through `lv`, its counts through `ls`, the running
# weight and claim at `acc`'s cells `0`, `1`, the new ones written at `2`, `3`.
CONTRACTS = {'lean_pcs_glued': sig(range(7), None, [],
                              pre=[cell(k, [(2, 1)]) for k in LV] + [cell(k, [(3, 1)]) for k in LS] +
                              [cell(k, [(6, 1)]) for k in (0, 1)],
                              post=[cell(k, [(6, 1)]) for k in (2, 3)])}

# ---- the runs read at loaded counts, through loaded pointers

_LOADS = {}


def loads(k):
    """The words `lean_pcs_glued` loads from the level's records, `(queries, ood, mu_g, qb, qr)`: the queries' and the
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


SEM_XPRE = {'lean_pcs_glued': (lambda: _xpre('lean_pcs_glued'))}


def _unghost(k, r):
    """`CoreMode.vgRn`: a residual `sub` or `subR`, alone or `under` conditions, with each ghost named by the loaded
    word it is; `None` for another kind."""
    I = fnrules.I
    at = {I.GB + j: v for j, v in enumerate(loads(k))}
    mono = lambda m: I.mk(tuple((at.get(b, b), e) for b, e in m[0]), m[1])
    idx = lambda i: i if i[0] == 'num' else ('val', at.get(i[1], i[1])) if i[0] == 'val' else ('mono', mono(i[1]))
    rn = lambda R: (mono(R[0]), R[1], idx(R[2]), idx(R[3]))
    if r[0] == 'under':
        u = _unghost(k, r[2])
        return None if u is None else ('under', r[1], u)
    if r[0] == 'subR':
        return ('subR', rn(r[1]), rn(r[2]))
    if r[0] == 'sub':
        return ('sub', mono(r[1]), rn(r[2]))
    return None


def ghost(k, r):
    """`CoreMode.vgSub`: a callee's run over the loaded words is the own run over their ghosts, the same run; or a
    cell or a run inside an own run over the ghosts, where the residual over the loaded words is one of the function's
    ghost-free families (the level's row: `fn/lean_pcs_shape.py`'s `fam`)."""
    I = fnrules.I
    if I.callee(k) != 'lean_pcs_glued':
        return False
    u = _unghost(k, r)
    if u is None:
        return False
    b = u[2] if u[0] == 'under' else u
    if b[0] == 'subR' and (I.mk(*b[1][0]), b[1][1], b[1][2], b[1][3]) == (I.mk(*b[2][0]), b[2][1], b[2][2], b[2][3]):
        return True
    return fnrules.some('fam', k, u)


def sub(k, c):
    """A cell at `pts`, at `pts1` or at the out-of-domain point: one of the own run below `mu_g`'s exponent, the
    residual stated under the site's path (the arm of `musel` bounds the cell's index)."""
    I = fnrules.I
    if I.callee(k) != 'lean_pcs_glued':
        return None
    params = I.CORE['lean_pcs_glued'][0]
    bs, off = c
    if tuple(bs) not in [((b, 1),) for b in (I.GB + 1, params[2], params[3])]:
        return None
    return ('under', None, ('sub', c, ((tuple(bs), 0), 1, ('num', 0), ('val', I.GB + 2))))


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
