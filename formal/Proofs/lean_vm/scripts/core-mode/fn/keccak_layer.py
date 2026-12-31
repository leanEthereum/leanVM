"""`keccak_layer`'s rules: its loops' and its own reads of the proof stream."""
from sigseed import sig, cell, num, ex, run, prun
import fnrules
from fnrules import val, valf, lean_def

CAPE = 2 ** 62

# its eight-round loop and its remainder loop read the stream past their cursors (`CoreMode.stLoops`), as its Lean data
# says
ST_LOOPS = {e[0]: e[1:] for e in lean_def('keccak_layer', 'Data', 'stLoops')}

# `keccak_layer__L{first}`'s last record's cursor (`CoreMode.layCur`), its stream, its pack rounds' words
LAY_CUR = {'keccak_layer__L0': val('keccak_layer__L0', 'cursor@2'), 'keccak_layer__L1': val('keccak_layer__L1', 'cursor@2')}
STREAM, PACK = valf('keccak_layer', 'stream'), (valf('keccak_layer', 'step_g'), valf('keccak_layer', 'rem_g'))


def sub(k, c):
    """`CoreMode.laySt`: a read `c` words past its last record's cursor, `c < 36`, one of its stream's
    `[stream]·[0, 4096)`."""
    if k in LAY_CUR and c[0] == ((LAY_CUR[k], 1),) and c[1] < 36:
        return ('sub', c, ((((STREAM, 1),), 0), 1, ('num', 0), ('num', 4096)))
    return None


def fam(k, r):
    """`CoreMode.layQC` (`EndExec.LayQ`): a read past its last record's cursor (`sub`), its pack rounds' words
    `e(step_g), e(rem_g) < 32`, under branch conditions."""
    if k not in LAY_CUR:
        return False
    if r[0] == 'under':
        return fam(k, r[2])
    if r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'num':
        return r[1][1] in PACK and 32 <= r[2][1] < CAPE
    return r[0] == 'sub' and sub(k, r[1]) == r

# A pack round record's words (`KR_SLOTS`, a pointer to the sponge, the cursor, the claim), `KR_CAP` cells apart.
KR_SLOTS, KR_CAP = fnrules.guest_const('KR_SLOTS'), fnrules.guest_const('KR_CAP')
# the record's sponge slot, and the sponge's cells a permutation keeps past its pointer (`sigc.SPONGE_CELLS`)
KR_FS, _SP = fnrules.guest_const('KR_FS'), range(8, fnrules.guest_const('KECCAK_STATE'))


# a pack loop's parameters: its counter, its bound, the records, the previous point, the point
LOOP_PARAMS = 5


def _loop(bound, rounds, prev, point, step):
    """Its pack loop over the frame cells of its parameters `bound`, `rounds`, `prev`, `point` (its counter `x` the
    parameter `0`, `loopcc.py`): the record `rounds·x` read, the next one `rounds·x·g` written; the previous point
    `prev·x^step·g^q` read and the point `point·x^step·g^q` written, `q < step`; the stream its caller's
    parameter `stream` (`CoreMode.stLoops`), cell `2 + stream`. The record's sponge pointer has the sponge's cells past
    it, at entry and in the records written."""
    x, b = ex(2), ex(bound)
    fs = run(cell(KR_CAP * KR_FS, [(2, 1), (rounds, 1)]), num(0), num(1), 1, 0)
    fs1 = run(cell(0, [(rounds, 1)]), x, b, 1, KR_CAP * KR_FS + 1)
    return sig(
        range(2 + LOOP_PARAMS), 2 + LOOP_PARAMS, [],
        pre=[cell(KR_CAP * s, [(2, 1), (rounds, 1)]) for s in range(KR_SLOTS)],
        preR=[run(cell(0, [(prev, 1)]), x, b, step, q) for q in range(step)] +
        ['⟨⟨0, 0, [((.hp 1 %d), 1)]⟩, (.num 0), (.num 4096), 1, 0⟩' % (2 + STREAM), fs],
        term=['(%s, %s)' % (x, b)],
        postL=[run(cell(0, [(rounds, 1)]), x, b, 1, KR_CAP * s + 1) for s in range(KR_SLOTS)] +
        [run(cell(0, [(point, 1)]), x, b, step, q) for q in range(step)],
        preP=[prun(fs, _SP)], postLP=[prun(fs1, _SP)])


CONTRACTS = {}
for _f in range(2):
    CONTRACTS['keccak_layer__L%d_loop0' % _f] = _loop(
        2 + valf('keccak_layer', '_loop0', 'bound'), 2 + valf('keccak_layer', '_loop0', 'rounds'),
        2 + valf('keccak_layer', '_loop0', 'prev_point'), 2 + valf('keccak_layer', '_loop0', 'point'), 8)
    CONTRACTS['keccak_layer__L%d_loop1' % _f] = _loop(
        2 + valf('keccak_layer', '_loop1', 'bound'), 2 + valf('keccak_layer', '_loop1', 'rem_rounds'),
        2 + valf('keccak_layer', '_loop1', 'rem_prev'), 2 + valf('keccak_layer', '_loop1', 'rem_point'), 1)


# `keccak_layer__L1`'s contract, the first layer's (`keccak_layer(fs0, p0, p1, cursor, y_g, step_g, rem_g, claim, out, iota,
# stream)`): its cursor's first `48` words, the claim's cells, its lanes pointer's `KECCAK_OUT_WORDS` words (the
# first claim's word weights), its point's runs (`8` a step of its pack loop, then its remainder's); it writes the out
# claim's cells, point and pointers.
OUT_WORDS = fnrules.guest_const('KECCAK_OUT_WORDS')


def _hp(k, q, d, bs=()):
    """The cell `[cell d past frame cell q's word]·Π bs·g^k`."""
    return '⟨0, %d, [%s]⟩' % (k, ', '.join(['((.fr %d), %d)' % b for b in bs] + ['((.hp %d %d), 1)' % (q, d)]))


def _layer1():
    point = [run(_hp(0, 9, 2), num(0), ex(7), 8, q) for q in range(8)]
    out_point = [run(_hp(0, 10, 2), num(0), ex(7), 8, q) for q in range(8)]
    tab = [run(cell(0, [(12, 1)]), num(0), num(4096), 1, 0)]
    return sig(
        range(13), None, [13, 14],
        pre=[cell(k, [(5, 1)]) for k in range(48)] + [cell(k, [(9, 1)]) for k in list(range(4)) + list(range(6, 22))] +
        [_hp(k, 9, 3) for k in range(OUT_WORDS)],
        preR=[run(_hp(0, 9, 2, [(7, 8)]), num(0), ex(8), 1, 0)] + tab + point,
        post=[cell(k, [(9, 1)]) for k in range(4)] + [_hp(k, 10, 5) for k in range(7)],
        postR=[run(cell(0, [(5, 1)]), num(0), num(48), 1, 0), run(_hp(0, 9, 2, [(7, 8)]), num(0), ex(8), 1, 0),
               run(_hp(0, 10, 2, [(7, 8)]), num(0), ex(8), 1, 0), run(cell(0, [(9, 1)]), num(6), num(22), 1, 0),
               run(cell(0, [(10, 1)]), num(0), num(22), 1, 0)] + tab + point +
        [run(_hp(0, 9, 3), num(0), num(25), 1, 0)] + out_point +
        [run(_hp(0, 10, 3), num(0), num(25), 1, 0), run(_hp(0, 10, 4), num(0), num(11), 1, 0)],
        postP=[prun(run(cell(0, [(10, 1)]), num(3), num(6), 1, 0), range(7))])


CONTRACTS['keccak_layer__L1'] = _layer1()

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 0) (`sigc.SPONGE`)
SPONGE = {k: (0, 0) for k in fnrules.names('keccak_layer')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
