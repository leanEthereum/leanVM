# The internal boundaries of the guest's `main` that track W states between its parts (wave E2): `X72`
# (`Main/P2Head.lean`, label 72, the public input read), `X136` (`Main/P2Defs.lean`, label 136, the stream read),
# `X384` (`Main/P3Defs.lean`, label 384, a phase's paths read) and `X400` (`Main/Parts.lean`, label 400, every phase
# read). As `contracts/main_cuts.py`, whose helpers and entry
# (`main-entry`: the input, the decoder's trajectory, `MainC`'s precondition) they share: at every visit of its label
# in a `main` call, each predicate checks every field of the Lean structure under the field's name, against the run
# and the trajectory. The structures' parameters (`bc`, `pi`, `st`, `h`, `acc`, `nph`, the blocks) are the
# trajectory's state at the reader's position, the only witnesses the Lean continuation can be applied at.
#
# Conjuncts: `hd` (`Hd`: `fr`, `bytecode`, `pub`) by `main_cuts.hd`, whose `fr` checks `pre`, `len`, `sp`, `saved`,
# `input`, `alloc` (`image` holds by the run's allocator; `frame` is capture's write-set check of the `MainC` call;
# `static` and `code` hold on every emulated run, which refuses a store to either). The rest under their Lean names:
# `reader` each conjunct of its `∃ pos`, `stream` (`StreamAt`: `s8`, `s9`, `BufPre`), `idx`, `phase`, `outer` (`BufPre`
# of `PhaseAtH`), `paths` (`BufPre` of `PathAtH`), `bound`, `heap` (`HeapM`: `perm`, `heap`, `nodup`, `budget`).
#
# `MUT`: `mb-X72` (`s2` one more word), `mb-X136` (`s8` one more scalar), `mb-X384` (`s11` one more path), `mb-X400`
# (`s11` one more phase): each makes its boundary reject an honest visit.
#
# P3's boundaries (`Main/P3TDefs.lean`): `X236` (label 236, a path's leaf read; the trajectory's `sibCount` state past
# the leaf) and `X354` (label 354, a path read; the `path` state whose last opening is the path). `pq` is
# `main_cuts.pq`, the rest under their Lean names. `mb-X236` (`s2` one more leaf word), `mb-X354` (`s9` one more
# sibling).
#
# P5's boundaries (`Main/P5S.lean`, `Main/P5P.lean`, `Main/P5B.lean`), labels 427 to 563: `Y427`, `Y438`, `Y448`
# (the summary and the stream freed), `X454`, `X452`, `Q467`, `X469`, `X480`, `X492` (the openings), `X506`, `X526`,
# `B524`, `R537`, `X539`, `X563` (the bytecode). Their heaps are a sub-multiset of the blocks in use (`Subperm`), so
# `heap_sub` checks the blocks they name are live, each as often as named, and the shadow's holes; `fy`, `fz`, `fb`,
# `fv` the shared structures (`Fy` and `Fv` without `s1`, which 448 never sets on the way to 506 and 563 with no
# phase). Each needs `walk`'s twin for the verdict (`fuzz_main_bounds.py` runs each input once first for it). Their
# mutations (`mb-NAME`) perturb one index or count each.
#
# Standard library only.
import collections
from llff import align_size
from contracts.common import MUT, INPUT, ALLOC
from contracts.walk import M64
from contracts import main_cuts as MC

MUTATIONS = {
    'mb-X72': 'X72 with s2 expected one word more: the boundary must reject it',
    'mb-X136': 'X136 with s8 expected one scalar more: the boundary must reject it',
    'mb-X384': 'X384 with s11 expected one path more: the boundary must reject it',
    'mb-X400': 'X400 with s11 expected one phase more: the boundary must reject it',
    'mb-X236': 'X236 with s2 expected one leaf word more: the boundary must reject it',
    'mb-X354': 'X354 with s9 expected one sibling more: the boundary must reject it',
}
P5 = ['Y427', 'Y438', 'Y448', 'X454', 'X452', 'Q467', 'X469', 'X480', 'X492', 'X506', 'X526', 'B524', 'R537',
      'X539', 'X563']
MUTATIONS.update({'mb-' + n: '%s with one index or count perturbed: the boundary must reject it' % n for n in P5})


def bump(name):
    return 1 if name in MUT else 0


def x72(chk):
    cap, x = chk.cap, chk.cap.x
    ws = MC.CUR['words']
    bbs = []
    MC.hd(chk, bbs)
    pos = MC.pos_of(x[9])
    s = None if pos is None else MC.state_at(pos + 4, 'streamCount')
    hs = [t for _, t in MC.CUR['traj'] if t[0] == 'streamCount']
    chk.f('reader.ptr', pos is not None, 's1 %#x not an input word' % x[9])
    chk.f('reader.left', pos is not None and x[18] == (len(ws) - pos + bump('mb-X72')) & M64, 's2 %d' % x[18])
    chk.f('reader.room', pos is not None and pos + 5 <= len(ws), 'pos %s, %d words' % (pos, len(ws)))
    chk.f('reader.tracks', s is not None and hs and s is hs[0], 'no streamCount state at pos + 4')
    bc = s[1] if s is not None else []
    MC.heap_m(chk, bbs, MC.new_spent(len(bc)))


def x136(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bst = [], []
    MC.hd(chk, bbs)
    s, pos = MC.rd(chk, 'reader', 'phaseCount', x[23], x[18])
    if s is None:
        return
    bc, pi, st = s[1]
    sc = [t for _, t in MC.CUR['traj'] if t[0] == 'streamCount']
    chk.f('reader.head', bool(sc) and list(bc) == list(sc[0][1]) and list(pi) == list(sc[0][2]),
          'the head is not Hd\'s')
    chk.run('stream', lambda: MC.buf_pre(cap, x[22], 16, len(st), len(st), MC.stream_elem(cap, st), bst) or (
        None if x[24] == len(st) + bump('mb-X136') and x[25] == x[24] else 's8 or s9'))
    MC.heap_m(chk, bbs + bst, MC.new_spent(len(bc)) + MC.vec_bytes(len(st), 16))


def x400(chk):
    cap, x = chk.cap, chk.cap.x
    ws = MC.CUR['words']
    bbs, bst, bop = [], [], []
    MC.hd(chk, bbs)
    pos = len(ws) - x[26] if x[26] <= len(ws) else None
    s = None if pos is None else MC.state_at(pos, 'phase')
    chk.f('reader.left', pos is not None, 's10 %d, %d words' % (x[26], len(ws)))
    chk.f('reader.tracks', s is not None and s[2] == 0, 'pos %s, state %s' % (pos, None if s is None else s[:1]))
    if s is None or s[2] != 0:
        return
    h, _, acc = s[1:]
    chk.f('reader.head', h == MC.CUR['head'], 'the head is not Hd\'s')
    st = h[2]
    nph = len(acc)
    chk.run('stream', lambda: MC.buf_pre(cap, x[22], 16, len(st), len(st), MC.stream_elem(cap, st), bst) or (
        None if x[24] == len(st) and x[25] == x[24] else 's8 or s9'))
    chk.f('idx', x[21] == nph and x[27] == nph + bump('mb-X400'), 's5 %d s11 %d, nph %d' % (x[21], x[27], nph))
    chk.run('outer', lambda: MC.buf_pre(cap, x[8], 24, nph, nph, MC.outer_elem(cap, acc, bop), bop))
    MC.heap_m(chk, bbs + bst + bop, MC.phases_spent(h, nph, acc))


def x384(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bst, bop, bpa = [], [], [], []
    MC.hd(chk, bbs)
    s, pos = MC.rd(chk, 'reader', 'phase', x[23], x[26], lambda s, pos: len(s[3]) >= 1)
    if s is None or not s[3]:
        return
    h, left, acc1 = s[1:]
    acc, ph = acc1[:-1], acc1[-1]
    chk.f('reader.head', h == MC.CUR['head'], 'the head is not Hd\'s')
    st = h[2]
    nph = left + len(acc1)
    chk.run('stream', lambda: (None if x[24] == len(st) and x[25] == x[24] else 's8 or s9') or
            MC.buf_pre(cap, MC.g(cap, 0x30), 16, len(st), len(st), MC.stream_elem(cap, st), bst))
    chk.f('phase', len(acc) < nph and MC.g(cap, 0x20) == len(acc) and x[21] == nph and MC.g(cap, 0x50) == nph and
          x[19] == 1, '0x20 %d s5 %d 0x50 %d s3 %d, |acc| %d nph %d' % (MC.g(cap, 0x20), x[21], MC.g(cap, 0x50),
                                                                       x[19], len(acc), nph))
    chk.run('outer', lambda: MC.buf_pre(cap, x[8], 24, nph, len(acc), MC.outer_elem(cap, acc, bop), bop))
    chk.run('paths', lambda: (None if MC.g(cap, 0x18) == len(ph) and x[27] == len(ph) + bump('mb-X384') else
                              '0x18 %d s11 %d, |ph| %d' % (MC.g(cap, 0x18), x[27], len(ph))) or
            MC.buf_pre(cap, MC.g(cap, 0x48), 56, len(ph), len(ph), lambda a, k: MC.path_at(cap, a, ph[k], bpa), bpa))
    chk.f('bound', MC.g(cap, 0x28) == MC.BOUND, '0x28')
    if not ph:
        chk.f('paths.empty', MC.g(cap, 0x48) == 8, 'an empty phase with 0x48 %#x' % MC.g(cap, 0x48))
    MC.heap_m(chk, bbs + bst + bop + bpa, MC.phases_spent(h, nph, acc1))


def leaf_buf(chk, cap, x, leaf, bl):
    chk.run('lf', lambda: MC.buf_pre(cap, x[29], 8, len(leaf), len(leaf),
                                     lambda a, k: None if MC.pk(cap, a) == leaf[k] else 'word', bl))


def x236(chk):
    cap, x = chk.cap, chk.cap.x
    ws = MC.CUR['words']
    pos = MC.pos_of(x[19])
    l = x[18] - bump('mb-X236')
    s = None if pos is None or l < 0 else MC.state_at(pos + l, 'sibCount')
    chk.f('reader', s is not None and pos + l <= len(ws) and (x[9] + 16) & M64 == x[19] and
          x[22] == len(ws) - pos + 2 and x[13] == len(ws) - pos, 'pos %s, s2 %d, s1 s6 a3' % (pos, x[18]))
    if s is None:
        return
    q, idx, leaf = s[1:]
    own = []
    nph, npa = MC.pq(chk, q, own)
    chk.f('ix', MC.g(cap, 0x40) == len(q['pacc']) and q['paths'] + 1 + len(q['pacc']) == npa and x[23] == idx and
          x[18] == len(leaf) + bump('mb-X236') and x[26] == 8 * len(leaf), '0x40 s7 s2 s10')
    bl = []
    leaf_buf(chk, cap, x, leaf, bl)
    chk.f('npaReg', x[27] == npa, 's11 %d, npa %d' % (x[27], npa))
    MC.heap_m(chk, own + bl, MC.paths_spent(q['head'], nph, npa, q) + MC.vec_bytes(len(leaf), 8))


def x354(chk):
    cap, x = chk.cap, chk.cap.x
    s, pos = MC.rd(chk, 'reader', 'path', x[23], x[26], lambda s, pos: len(s[1]['pacc']) >= 1)
    if s is None or not s[1]['pacc']:
        return
    q = dict(s[1], pacc=s[1]['pacc'][:-1])
    idx, leaf, path = s[1]['pacc'][-1]
    own = []
    nph, npa = MC.pq(chk, q, own)
    chk.f('ix', MC.g(cap, 0x40) == len(q['pacc']) and q['paths'] + 1 + len(q['pacc']) == npa and
          MC.g(cap, 0x38) == idx, '0x40 0x38')
    bl = []
    chk.f('lf.len', x[18] == len(leaf), 's2 %d, |leaf| %d' % (x[18], len(leaf)))
    leaf_buf(chk, cap, x, leaf, bl)
    bsb = []
    chk.run('sibs', lambda: (None if x[25] == len(path) + bump('mb-X354') and x[11] == x[25] else 's9 or a1') or (
        (None if x[10] == 1 else 'a0 %#x with no sibling' % x[10]) if not path else MC.buf_pre(
            cap, x[10], 32, len(path), len(path),
            lambda a, k: None if [MC.pk(cap, a + 8 * i) for i in range(4)] == list(path[k]) else 'digest', bsb)))
    chk.f('npaReg', x[27] == npa, 's11 %d, npa %d' % (x[27], npa))
    MC.heap_m(chk, own + bl + bsb, MC.paths_spent(q['head'], nph, npa, q) + MC.vec_bytes(len(leaf), 8) +
              MC.vec_bytes(len(path), 32))


# ---- P5 ----
def heap_sub(chk, own, field='heap'):
    """`∃ τ, HeapPre … ∧ own.Subperm live`."""
    cap = chk.cap
    live = collections.Counter((a, sz) for a, (sz, q) in cap.live.items())
    miss = list((collections.Counter(own) - live).elements())
    chk.f(field, not miss and cap.mem_holes() == cap.holes, 'own not live %s' % miss[:3])


def fy(chk, own, p='fz.'):
    MC.dec_fields(chk, own, p + 'dec.')
    R = MC.twin()
    chk.f(p + 'noFail', R is not None and not R['fail'], 'walkFail or no twin')
    MC.verdict(chk, p + 'verdict', chk.cap.x[19])


def fz(chk, own):
    fy(chk, own)
    chk.f('fz.list', chk.cap.x[9] == ALLOC + 8, 's1')


def fv(chk, p='fb.'):
    """`Fv`: `Fb` without `s1`; returns the outer buffer's block `o`."""
    cap, x = chk.cap, chk.cap.x
    MC.fr(chk, p + 'fr')
    chk.f(p + 'dec', CUR_dec() is not None and MC.CUR['new'] is not None, 'decodeInput or newRust none')
    R = MC.twin()
    chk.f(p + 'noFail', R is not None and not R['fail'], 'walkFail or no twin')
    MC.verdict(chk, p + 'verdict', x[19])
    nb = len(MC.CUR['new'][2]) if MC.CUR['new'] is not None else 0
    chk.f(p + 'header', MC.g(cap, 0x58) == nb and MC.g(cap, 0x60) == x[8] and MC.g(cap, 0x68) == nb and x[21] == nb,
          '0x58 0x60 0x68 s5')
    return (x[8], align_size(24 * nb))


def fb(chk):
    o = fv(chk)
    chk.f('fb.list', chk.cap.x[9] == ALLOC + 8, 's1')
    return o


def CUR_dec():
    return MC.CUR.get('dec')


def phases():
    return CUR_dec()[3] if CUR_dec() is not None else []


def outer_buf(cap, x, nph, own, need=True):
    """`∃ c, s11 = c ∧ nph ≤ c ∧ BufH s0 (24 c) bo` (`need`: with `nph ≤ c`)."""
    c = x[27]
    if not (not need or nph <= c) or c >= 1 << 59:
        return 's11 %d, %d phases' % (c, nph)
    own += MC.buf_h(x[8], 24 * c)
    return None


def phases_from(cap, x8, phs, k0, own):
    """The phases from `k0` at `s0 + 24 (k0 + j)`, each `PhaseAtH`."""
    for j, ph in enumerate(phs[k0:]):
        r = MC.phase_at(cap, x8 + 24 * (k0 + j), ph, own)
        if r:
            return 'phase %d: %s' % (k0 + j, r)
    return None


def phase_hd(cap, x, k, i0, bp, paths):
    """`PhaseHd k i0`: the header at `s7 = s0 + 24 k`, `s2` its paths' buffer, `s9` the end, the paths from `i0`."""
    phs = phases()
    if k >= len(phs):
        return 'k %d, %d phases' % (k, len(phs))
    ph = phs[k]
    if x[23] != (x[8] + 24 * k) & M64 or x[18] != MC.pk(cap, x[23] + 8):
        return 's7 or s2'
    if MC.pk(cap, x[23] + 16) != len(ph):
        return 'the phase\'s length word'
    c = MC.pk(cap, x[23])
    if not len(ph) <= c < 1 << 59:
        return 'capacity %d' % c
    bp += MC.buf_h(x[18], 56 * c)
    if x[25] != (x[18] + 56 * len(ph) + 0x20) & M64:
        return 's9'
    if i0 > len(ph):
        return 'i0 %d, |phase| %d' % (i0, len(ph))
    for j, o in enumerate(ph[i0:]):
        r = MC.path_at(cap, x[18] + 56 * (i0 + j), o, paths)
        if r:
            return 'path %d: %s' % (i0 + j, r)
    return None


def p5_idx(chk, k, lt):
    x = chk.cap.x
    nph = len(phases())
    chk.f('idx', x[22] == k and x[21] == nph and (not lt or k < nph), 's6 %d s5 %d, %d phases' % (x[22], x[21], nph))


def y_common(chk, own, name):
    """`fy`, `outer` (`OuterAt` from `0`, `s5`) of `Y427`, `Y438`, `Y448`."""
    cap, x = chk.cap, chk.cap.x
    bbs = []
    fy(chk, bbs)
    phs = phases()
    lat = []
    chk.run('outer', lambda: outer_buf(cap, x, len(phs), own) or phases_from(cap, x[8], phs, 0, lat) or (
        None if x[21] == len(phs) + bump('mb-' + name) else 's5 %d' % x[21]))
    return bbs, lat


def y448(chk):
    bo = []
    bbs, lat = y_common(chk, bo, 'Y448')
    heap_sub(chk, bbs + bo + lat)


def y438(chk):
    cap, x = chk.cap, chk.cap.x
    bo = []
    bbs, lat = y_common(chk, bo, 'Y438')
    bst = MC.buf_h(x[22], 16 * x[25])
    heap_sub(chk, bbs + bst + bo + lat)


def y427(chk):
    cap, x = chk.cap, chk.cap.x
    bo = []
    bbs, lat = y_common(chk, bo, 'Y427')
    bst = MC.buf_h(x[22], 16 * x[25])
    b2 = MC.buf_h(MC.g(cap, 0x108), 16 * MC.g(cap, 0x100))
    heap_sub(chk, bbs + b2 + bst + bo + lat)


def x454(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bo, lat = [], [], []
    fz(chk, bbs)
    phs = phases()
    k = x[22] - bump('mb-X454')
    p5_idx(chk, k, True)
    chk.run('outer', lambda: outer_buf(cap, x, len(phs), bo) or phases_from(cap, x[8], phs, k, lat))
    heap_sub(chk, bbs + bo + lat)


def x452(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bo, lat = [], [], []
    fz(chk, bbs)
    phs = phases()
    k = x[22] - bump('mb-X452')
    p5_idx(chk, k, True)
    chk.run('outer', lambda: outer_buf(cap, x, len(phs), bo) or phases_from(cap, x[8], phs, k + 1, lat))
    heap_sub(chk, bbs + bo + lat)


def path_i(x):
    return ((x[24] - x[18] - 0x20) & M64) // 56


def q_like(chk, name, di, extra):
    cap, x = chk.cap, chk.cap.x
    bbs, bo, lat, bp, paths, bsib = [], [], [], [], [], []
    fz(chk, bbs)
    phs = phases()
    k = x[22]
    p5_idx(chk, k, True)
    chk.run('outer', lambda: outer_buf(cap, x, len(phs), bo) or phases_from(cap, x[8], phs, k + 1, lat))
    i = path_i(x)

    def f():
        r = phase_hd(cap, x, k, i + di, bp, paths)
        if r:
            return r
        if x[24] != (x[18] + 56 * (i + bump('mb-' + name)) + 0x20) & M64:
            return 's8'
        return extra(cap, x, i, bsib)
    chk.run('phase', f)
    heap_sub(chk, bbs + bo + bp + bsib + paths + lat)


def q467(chk):
    q_like(chk, 'Q467', 1, lambda cap, x, i, own: None)


def x469(chk):
    q_like(chk, 'X469', 0, lambda cap, x, i, own: None)


def x480(chk):
    def sib(cap, x, i, own):
        own += MC.buf_h(MC.pk(cap, x[18] + 56 * i + 32), 32 * MC.pk(cap, x[18] + 56 * i + 24))
    q_like(chk, 'X480', 1, sib)


def x492(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bo, lat, bp = [], [], [], []
    fz(chk, bbs)
    phs = phases()
    k = x[22]
    p5_idx(chk, k, True)
    chk.run('outer', lambda: outer_buf(cap, x, len(phs), bo) or phases_from(cap, x[8], phs, k + 1, lat))

    def f():
        if x[23] != (x[8] + 24 * (k + bump('mb-X492'))) & M64:
            return 's7'
        c = MC.pk(cap, x[23])
        if c >= 1 << 59:
            return 'capacity %d' % c
        bp.extend(MC.buf_h(x[18], 56 * c))
    chk.run('phase', f)
    heap_sub(chk, bbs + bo + bp + lat)


def x506(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bo = [], []
    fy(chk, bbs)
    chk.run('outer', lambda: outer_buf(cap, x, 0, bo, need=False))
    if 'mb-X506' in MUT:
        bo = [(a, sz + 8) for a, sz in bo] or [(x[8], 8)]
    heap_sub(chk, bbs + bo)


def blocks_from(cap, x8, k0, own):
    blocks = MC.CUR['new'][2]
    for j, ms in enumerate(blocks[k0:]):
        r = MC.block_at(cap, x8 + 24 * (k0 + j), ms, own)
        if r:
            return 'block %d: %s' % (k0 + j, r)
    return None


def b_idx(chk, k):
    nb = len(MC.CUR['new'][2]) if MC.CUR['new'] is not None else 0
    chk.f('idx', k < nb and chk.cap.x[22] == k, 's6 %d, %d blocks' % (chk.cap.x[22], nb))


def x526(chk):
    cap, x = chk.cap, chk.cap.x
    o = fb(chk)
    k = x[22] + bump('mb-X526')
    b_idx(chk, k)
    lat = []
    chk.run('blocks', lambda: blocks_from(cap, x[8], k, lat))
    heap_sub(chk, [o] + lat)


def b524(chk):
    cap, x = chk.cap, chk.cap.x
    o = fb(chk)
    k = x[22] + bump('mb-B524')
    b_idx(chk, k)
    lat = []
    chk.run('blocks', lambda: blocks_from(cap, x[8], k + 1, lat))
    heap_sub(chk, [o] + lat)


def r_like(chk, name, dj):
    """`R537` (`dj = 1`: members after `j`) and `X539` (`dj = 0`: from `j`)."""
    cap, x = chk.cap, chk.cap.x
    o = fb(chk)
    blocks = MC.CUR['new'][2] if MC.CUR['new'] is not None else []
    k = x[22]
    b_idx(chk, k)
    chk.f('idx.hdr', x[23] == (x[8] + 24 * k) & M64 and x[18] == MC.pk(cap, x[23] + 8), 's7 s2')
    lat = []
    chk.run('blocks', lambda: blocks_from(cap, x[8], k + 1, lat))
    ms = blocks[k] if k < len(blocks) else []
    j = ((x[24] - x[18] - 0x10) & M64) // 32 + bump('mb-' + name)
    rb = (x[18], align_size(32 * len(ms)))
    mems = []

    def f():
        if not j + dj <= len(ms) or MC.pk(cap, x[23]) != len(ms):
            return 'j %d, |ms| %d, the header\'s capacity' % (j, len(ms))
        if x[24] != (x[18] + 32 * j + 0x10) & M64 or x[25] != (x[18] + 32 * len(ms) + 0x10) & M64:
            return 's8 or s9'
        for i in range(j + dj, len(ms)):
            cnt = MC.pk(cap, x[18] + 32 * i + 8)
            if cnt:
                mems.append((MC.pk(cap, x[18] + 32 * i + 0x10), align_size(2 * cnt)))
    chk.run('block', f)
    heap_sub(chk, [o, rb] + mems + lat)


def r537(chk):
    r_like(chk, 'R537', 1)


def x539(chk):
    r_like(chk, 'X539', 0)


def x563(chk):
    cap = chk.cap
    o = fv(chk)
    if 'mb-X563' in MUT:
        o = (o[0] + 8, o[1])
    heap_sub(chk, [o])


TABLE = [('X72', 72, x72), ('X136', 136, x136), ('X384', 384, x384), ('X400', 400, x400),
         ('X236', 236, x236), ('X354', 354, x354),
         ('Y427', 427, y427), ('Y438', 438, y438), ('Y448', 448, y448), ('X454', 454, x454), ('X452', 452, x452),
         ('Q467', 467, q467), ('X469', 469, x469), ('X480', 480, x480), ('X492', 492, x492), ('X506', 506, x506),
         ('X526', 526, x526), ('B524', 524, b524), ('R537', 537, r537), ('X539', 539, x539), ('X563', 563, x563)]
CUTS = {'mainb-' + n: ('Main', MC.L(lab), MC.wrap(n, fn)) for n, lab, fn in TABLE}
ALL_CUTS = ['main-entry'] + list(CUTS)
