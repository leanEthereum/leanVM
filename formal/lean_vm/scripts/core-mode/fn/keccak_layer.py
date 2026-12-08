"""`keccak_layer`'s rules: its loops' and its own reads of the proof stream."""
from fnrules import val, valf, lean_def
from sigseed import sig, cell, num, ex, run, stream

CAPE = 2 ** 62

# its eight-round loop and its remainder loop read the stream past their cursors (`CoreMode.stLoops`), as its Lean data
# says
ST_LOOPS = {e[0]: e[1:] for e in lean_def('keccak_layer', 'Data', 'stLoops')}

# `keccak_layer__L{first}`'s last record's cursor (`CoreMode.layCur`), its stream, its pack rounds' words
LAY_CUR = {'keccak_layer__L0': val('keccak_layer__L0', 'cursor@2'), 'keccak_layer__L1': val('keccak_layer__L1', 'cursor@2')}
STREAM, PACK = valf('keccak_layer', 'stream'), (valf('keccak_layer', 'step_g'), valf('keccak_layer', 'rem_g'))


def sub(k, c):
    """`CoreMode.laySt`: a read `c` words past its last record's cursor, `c < 36`, one of its stream's
    `[stream]·[0, 8192)`."""
    if k in LAY_CUR and c[0] == ((LAY_CUR[k], 1),) and c[1] < 36:
        return ('sub', c, ((((STREAM, 1),), 0), 1, ('num', 0), ('num', 8192)))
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

# ---- its contracts (`sigc.py`), given by hand

def _hcell(k, c, o):
    """The heap cell `[[c]·g^o]·g^k`: word `k` of the buffer whose pointer is word `o` of the parameter cell `c`."""
    return '⟨0, %d, [((.hp %d %d), 1)]⟩' % (k, c, o)


def _hrun(c, o, lo, hi, S, d):
    return run('⟨0, 0, [((.hp %d %d), 1)]⟩' % (c, o), lo, hi, S, d)


# `keccak_layer(fs0..fs4, cursor, y_g, step_g, rem_g, claim, out, iota, tabs, stream, first)`: parameter `i` is frame
# cell `2 + i`. It reads `48` stream words at the cursor (the product and the nonce), the claim record's fields (its
# value, `κ`, its point, its word or lane table, a later claim's local point, its sixteen instance weights; not its
# flips, which its caller reads), the table at `KC_LANES` (the first claim's `34` words, a later one's `25` lanes) and a
# later claim's local point; its pack rounds read the claim's point `8` at a time; it writes the next record at `out`.
CUR, SG, RG, CLAIM, OUT, TABS = 7, 9, 10, 11, 12, 14
# its `stream` parameter's cell
C_STREAM = 2 + STREAM


def _layer(first):
    fields = [0, 1, 2, 3] + ([] if first else [4]) + list(range(6, 22))
    lanes = 34 if first else 25
    pre = []
    for k in range(48):
        pre.append(cell(k, [(CUR, 1)]))
        if k in fields:
            pre.append(cell(k, [(CLAIM, 1)]))
        if k < lanes:
            pre.append(_hcell(k, CLAIM, 3))
        if not first and k < 6:
            pre.append(_hcell(k, CLAIM, 4))
    point = '⟨0, 0, [((.fr %d), 8), ((.hp %d 2), 1)]⟩'
    pointR = [run(point % (SG, CLAIM), num(0), ex(RG), 1, 0)]
    tabs = [run(cell(0, [(TABS, 1)]), num(0), num(64), 1, 0), run(cell(0, [(TABS, 1)]), num(0), num(2048), 1, 0),
            stream(C_STREAM)]
    packs = [_hrun(CLAIM, 2, num(0), ex(SG), 8, d) for d in range(8)]
    post = []
    for k in range(7):
        if k < (4 if first else 5):
            post.append(cell(k, [(CLAIM, 1)]))
        if not first and k < 6:
            post.append(_hcell(k, CLAIM, 4))
        post.append(_hcell(k, OUT, 5))
    postR = [run(cell(0, [(CUR, 1)]), num(0), num(48), 1, 0)] + pointR + \
        [run(point % (SG, OUT), num(0), ex(RG), 1, 0),
         run(cell(0, [(CLAIM, 1)]), num(6), num(22), 1, 0), run(cell(0, [(OUT, 1)]), num(0), num(22), 1, 0)] + \
        tabs + packs + [_hrun(CLAIM, 3, num(0), num(lanes), 1, 0)] + \
        [_hrun(OUT, 2, num(0), ex(SG), 8, d) for d in range(8)] + \
        [_hrun(OUT, 3, num(0), num(25), 1, 0), _hrun(OUT, 4, num(0), num(11), 1, 0)]
    return sig(range(16), None, range(16, 22), pre=pre, preR=pointR + tabs + packs, post=post, postR=postR,
               postP=['(%s, [0, 1, 2, 3, 4, 5, 6])' % run(cell(0, [(OUT, 1)]), num(3), num(6), 1, 0)])


CONTRACTS = {'keccak_layer__L%d' % f: _layer(f) for f in range(2)}


# `keccak_layer`'s pack rounds' loops (`_loop0` eight rounds an iteration, `_loop1` one): iteration `x = g^i`, `i < N`
# (cells `2`, `3`), it reads the round record at cell `4`'s word times `x` (fields `KR_CAP = 11` apart) and the claim's
# point at cell `5`'s, writes the next record and the challenges (its loop's runs, `postL`), and reads the proof stream
# through its caller's `stream` cell (`ST_LOOPS`).
def _loop(stride):
    xs = (ex(2), ex(3))
    pre = [cell(11 * f, [(2, 1), (4, 1)]) for f in range(7)]
    preR = [run(cell(0, [(5, 1)]), *xs, stride, d) for d in range(stride)] + \
        [run('⟨0, 0, [((.hp 1 %d), 1)]⟩' % C_STREAM, num(0), num(8192), 1, 0)]
    postL = [run(cell(0, [(4, 1)]), *xs, 1, 11 * f + 1) for f in range(7)] + \
        [run(cell(0, [(6 if stride > 1 else 7, 1)]), *xs, stride, d) for d in range(stride)]
    return sig(range(8), 8, (), pre=pre, preR=preR, term=['(%s, %s)' % xs], postL=postL)


CONTRACTS.update({'keccak_layer__L%d_loop%d' % (f, l): _loop(8 if l == 0 else 1) for f in range(2) for l in range(2)})

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
