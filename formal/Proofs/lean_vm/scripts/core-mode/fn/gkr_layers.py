"""`gkr_layers`' rules: its specializations `gkr_layers__L{odd}` and their loops."""
from sigseed import sig, cell, num, ex, run, prun, stream
import fnrules
from fnrules import lean_def


# its own guarantees over its dispatch's selector (`armsub`), without reads at any index of a run (`idx`) or residual
# rules (`rules`): their residuals (`e(n_four^48) < 1`) take its last record's cells for its first's
FEATURES = {'gkr_layers__L%d' % o: [{'join', 'armsub', '-idx', '-rules'}] for o in range(2)}

# `n_four`'s and `rem_g`'s exponents below `4` (`Res.expFacts`, `EndExec.GlsQ`), as its Lean data says
EXP_FACTS = lean_def('gkr_layers', 'Data', 'expFacts')

# a layer record's words (`LAYER_SLOTS`), its sponge slot (a pointer to the sponge)
LS, LFS = fnrules.guest_const('LAYER_SLOTS'), fnrules.guest_const('LAYER_FS')
REC, ROW0 = LS, 40
# the sponge's cells a permutation keeps, past a pointer to it (`sigc.SPONGE_CELLS`)
_SP = range(8, fnrules.guest_const('KECCAK_STATE'))


# `gkr_layers(layers, rounds, gkr_pts, n_four, rem_g, start_g, stream, odd)`: layers `0 .. 4n + r`
# (`n_four = g^n`, `rem_g = g^r`): from the record of layer `0` and row `1`, to the record of layer `L = 4n + r` and
# row `L + 1` (its cells `[0, 2r)`, `8` a step for `n` steps, the last two), over the selector `rem_g` (`abx`). Each
# record's sponge slot has the sponge's cells past it.
def _layers(o):
    row = [(4, 1), (5, 160), (6, 40)]
    fs = run(cell(LFS, [(2, 1), (7, LS)]), num(0), num(1), 1, 0)
    fs1 = run(cell(LFS, [(2, 1), (5, 8 * LS), (6, 2 * LS), (7, LS)]), num(0), num(1), 1, 0)
    return sig(
        range(9), None, [9],
        pre=[cell(k, [(2, 1), (7, LS)]) for k in range(REC)] + [cell(ROW0 + q, [(4, 1)]) for q in range(2)],
        preR=[stream(8), fs],
        post=[cell(k, [(2, 1), (5, 8 * LS), (6, 2 * LS), (7, LS)]) for k in range(REC)] +
        [cell(ROW0 + q, [(4, 1), (5, 168), (6, 42)]) for q in range(2)],
        postR=[run(cell(ROW0, row), num(0), ex(6), 2, d) for d in range(2)] +
        [run(cell(ROW0, [(4, 1), (5, 160), (6, 42)]), num(0), ex(5), 8, q) for q in range(8)],
        preP=[prun(fs, _SP)], postP=[prun(fs1, _SP)])


# `gkr_layers`' loop (`x_m, n_four, layers, rounds, gkr_pts, start_g, stream`): layers `4m .. 4m + 3`,
# each record's sponge slot with the sponge's cells past it.
def _layers_loop(o):
    fs = run(cell(LFS, [(2, 8 * LS), (4, 1), (7, LS)]), num(0), num(1), 1, 0)
    return sig(
        range(9), 9, [],
        pre=[cell(k, [(2, 8 * LS), (4, 1), (7, LS)]) for k in range(REC)] +
        [cell(ROW0 + q, [(2, 168), (6, 1)]) for q in range(2 - o)],
        preR=[run(cell(ROW0, [(2, 160), (6, 1)]), num(0), ex(2), 8, q) for q in range(8)] + [stream(8), fs],
        term=['(%s, %s)' % (ex(2), ex(3))],
        post=[cell(k, [(3, 8 * LS), (4, 1), (7, LS)]) for k in range(REC)] +
        [cell(ROW0 + q, [(3, 168), (6, 1)]) for q in range(2)],
        postR=[run(cell(ROW0, [(3, 160), (6, 1)]), num(0), ex(3), 8, q) for q in range(8)],
        postL=[run(cell(0, [(4, 1), (7, LS)]), ex(2), ex(3), 8 * LS, 2 * LS * t + k) for t in range(1, 5)
               for k in range(REC)] +
        [run(cell(0, [(6, 1)]), ex(2), ex(3), 168, 208 + q) for q in range(2)],
        preP=[prun(fs, _SP)],
        postLP=[prun(run(cell(0, [(4, 1), (7, LS)]), ex(2), ex(3), 8 * LS, 2 * LS * t + LFS), _SP) for t in range(1, 5)])



CONTRACTS = {}
for _o in range(2):
    CONTRACTS['gkr_layers__L%d' % _o] = _layers(_o)
    CONTRACTS['gkr_layers__L%d_loop0' % _o] = _layers_loop(_o)

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
