"""`gkr_layer`'s rules: its specializations `gkr_layer__L{par}_L{odd}` and their loops."""
from sigseed import sig, cell, num, ex, run, prun, stream
import fnrules
from fnrules import valf, lean_def


# a layer record's words (`LAYER_SLOTS`)
LS = fnrules.guest_const('LAYER_SLOTS')
# a layer record's and a round record's sponge slot (a pointer to the sponge)
LFS, RFS = fnrules.guest_const('LAYER_FS'), fnrules.guest_const('ROUND_FS')
# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
_SP = range(8, fnrules.guest_const('KECCAK_STATE'))


# `x_m`'s exponent below `4` (`Res.expFacts`, `EndExec.GlQ`), as its Lean data says
EXP_FACTS = lean_def('gkr_layer', 'Data', 'expFacts')

# its loop reads the proof stream past its cursor (`CoreMode.stLoops`), as its Lean data says
ST_LOOPS = {e[0]: e[1:] for e in lean_def('gkr_layer', 'Data', 'stLoops')}

# its cursors and the words read past each (`CoreMode.glCurs`, `EndExec.gl_cursS`), in its stream
GL_CURS = {k: dict(v) for k, v in lean_def('gkr_layer', 'Fam', 'glCurs')}
GL_STREAM = valf('gkr_layer', 'stream')
# a round record's words, consecutive, its cursor the second (`ROUND_SLOTS`)
SLOTS = fnrules.guest_const('ROUND_SLOTS')


def sub(k, c):
    """`CoreMode.glQC`: a read `c` words past one of its cursors, one of its stream's `[stream]·[0, 8192)`."""
    import infer as I
    cs = GL_CURS.get(I.callee(k))
    if cs and len(c[0]) == 1 and c[0][0][1] == 1 and c[1] < cs.get(c[0][0][0], 0):
        return ('sub', c, ((((GL_STREAM, 1),), 0), 1, ('num', 0), ('num', 8192)))
    return None


def fam(k, r):
    """`CoreMode.glQC`: a read past its cursors (`sub`), under branch conditions."""
    if r[0] == 'under':
        return fam(k, r[2])
    return r[0] == 'sub' and sub(k, r[1]) == r


# The radix-four layers (`gkr_layer(layers, rounds, gkr_pts, x_m, x_j, start_g, g_bus_mu, tabs, stream, par, odd)`,
# layer `j = 4m + par` at `x_m = g^m`, `x_j = g^j`). Its record `layers·x_j^(2 LS)·start_g^LS`, the next one `2 LS` words on;
# its point in row `j + 1` of `gkr_pts` (`gkr_pts·x_j^40·g^40`), its cells `[0, 2 par)`, then `8` a step of the loop,
# `m` steps, then the last `2 - odd`; it writes row `j + 2` alike, from `2 par + 2`. Each record's sponge slot has the
# sponge's cells past it.
REC, ROW0 = LS, 40


def _layer(p, o):
    rec = [(2, 1), (6, 2 * LS), (7, LS)]
    row = [(4, 1), (6, 40)]
    tail = [(4, 1), (5, 8), (6, 40)]
    fs, fs1 = (run(cell(r + LFS, rec), num(0), num(1), 1, 0) for r in (0, 2 * REC))
    return sig(
        range(11), None, [],
        pre=[cell(k, rec) for k in range(REC)] + [cell(ROW0 + c, row) for c in range(2 * p)] +
        [cell(ROW0 + 2 * p + q, tail) for q in range(2 - o)],
        preR=[run(cell(ROW0, row), num(0), ex(5), 8, 2 * p + q) for q in range(8)] + [stream(10), fs],
        post=[cell(2 * REC + k, rec) for k in range(REC)] + [cell(2 * ROW0 + c, row) for c in range(2 * p + 2)] +
        [cell(2 * ROW0 + 2 * p + 2 + q, tail) for q in range(2)],
        postR=[run(cell(2 * ROW0, row), num(0), ex(5), 8, 2 * p + 2 + q) for q in range(8)],
        preP=[prun(fs, _SP)], postP=[prun(fs1, _SP)])


# `gkr_layer`'s loop (`y, x_m, head, qrow, nqrow, tabs`): `8` rounds from the record `head·y^SLOTS` (`SLOTS` words, its
# cursor the second), the point `qrow·y^8`, the record `head·y^SLOTS·g^SLOTS` and the cells `nqrow·y^8·g^q` written; the stream
# is its caller's cell `2 + stream` (`CoreMode.stLoops`). Each record's sponge slot has the sponge's cells past it.
def _layer_loop():
    rd = [(2, SLOTS), (4, 1)]
    fs = run(cell(RFS, rd), num(0), num(1), 1, 0)
    fs1 = run(cell(0, [(4, 1)]), ex(2), ex(3), SLOTS, SLOTS + RFS)
    return sig(
        range(8), 8, [],
        pre=[cell(f, rd) for f in range(SLOTS)],
        preR=[run(cell(0, [(5, 1)]), ex(2), ex(3), 8, q) for q in range(8)] +
        ['⟨⟨0, 0, [((.hp 1 %d), 1)]⟩, (.num 0), (.num 8192), 1, 0⟩' % (2 + GL_STREAM), fs],
        term=['(%s, %s)' % (ex(2), ex(3))],
        postL=[run(cell(0, [(4, 1)]), ex(2), ex(3), SLOTS, SLOTS + f) for f in range(SLOTS)] +
        [run(cell(0, [(6, 1)]), ex(2), ex(3), 8, q) for q in range(8)],
        preP=[prun(fs, _SP)], postLP=[prun(fs1, _SP)])



CONTRACTS = {}
for _o in range(2):
    for _p in range(4):
        CONTRACTS['gkr_layer__L%d_L%d' % (_p, _o)] = _layer(_p, _o)
        CONTRACTS['gkr_layer__L%d_L%d_loop0' % (_p, _o)] = _layer_loop()

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
