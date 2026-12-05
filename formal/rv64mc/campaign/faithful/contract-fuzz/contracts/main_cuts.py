# The cut predicates of the guest's `main` (`Rv64mcFaithful/ProofF/Main/Cut.lean`), wave E2's twin. As
# `contracts/walk_cuts.py`: `CUTS` maps each cut's name to `(module, pc, predicate)`; at every visit of its label in a
# `main` call whose `MainC` precondition held, the predicate checks every field of the Lean structure under the
# field's name (a nested structure's as `hd.bytecode`, `pq.paths`), against the run, the decoder's trajectory and
# `walk`'s twin (`contracts/walk.py`, from the input's first run: `fuzz_walk_cuts.py`).
#
# The decoder (`Model/Extra/MainDecode.lean`'s `step`): `trajectory(words)` runs it from `.count` and records every
# state with the words it has read; a cut's `Rd s pos ptr left` is checked with `pos` from the reader's pointer and
# `s` the trajectory's state at `pos` of the cut's kind, its parameters then compared with the registers (`Tracks` holds
# for every state on the trajectory: one `step` keeps `finish ((cont s).run rest)`). `fr.frame` (`FrameW`) is
# capture's write-set check of the `MainC` call; `fr.pre` is `MainC`'s `pre`; `fr.static` and `fr.code` hold on every
# run of the emulator, which never writes the code or the static data (the executor refuses such a store).
#
# `MUT` (`MUTATIONS`): one mutation per cut, a field's expected value perturbed. Standard library only.
import collections, hashlib
from llff import align_size
import bcmodel
from contracts.common import MUT, BOT, TOP, ALLOC, INPUT, bound_cut
from contracts import vbb_read as RD
from contracts.walk import M64, decode
from contracts import walk_cuts as WC

BASE = 0x8002b7ec
FRAME = 0x1a0
ERRW = M64
BOUND = 0x0249249249249249
STATS, SAMPLES, VISITS = WC.STATS, WC.SAMPLES, WC.VISITS   # shared tallies, keyed by the cut's name
CUR = {}
# A loop cut's visits checked in one call: the first `EVERY`, then each power of two and each `STRIDE`-th (a visit
# reads the bytecode and every element built so far, so checking all of a long stream's would be quadratic).
EVERY, STRIDE = 64, 97
MUTATIONS = {'mc-%s' % n: 'cut %s with one field\'s expected value perturbed: the cut must reject it' % n
             for n in ('M1', 'M2', 'M3P', 'M3Q', 'M3L', 'M3S', 'M4', 'M5P', 'M5Q', 'M5B', 'M5R', 'M5V')}
MUTATIONS['mc-M3L-left'] = 'M3L\'s leaf bound with the leaf one word longer than the words left: it must fail'
MUTATIONS['mc-M3S-left'] = 'M3S\'s siblings bound with one sibling more than the words left hold: it must fail'
MUTATIONS['mc-M3L-off1'] = 'M3L\'s leaf bound as l + 1 <= left: it fails exactly where the bound is tight'
MUTATIONS['mc-M3S-off1'] = 'M3S\'s siblings bound as 4 (hrem + 1) <= left: it fails exactly where the bound is tight'
MUTATIONS['mc-budget'] = 'HeapM\'s spent at 30 percent: the budget must fail where the top is above it'


def L(n):
    return BASE + 4 * n


def mut(cut):
    return ('mc-' + cut) in MUT


# ---- the decoder's trajectory (`MainDecode.step`) ----
def trajectory(words):
    """Every state `step` passes through from `.count`, as `(pos, state)`; the last is `('abort',)` or `('done', v)`."""
    out, pos, s = [], 0, ('count',)
    n = len(words)

    def w(k):
        return words[pos + k]
    for _ in range(4 * n + 64):
        out.append((pos, s))
        k, r = s[0], n - pos
        if k == 'count':
            if r < 1:
                s = ('abort',)
            else:
                s, pos = ('code', w(0)), pos + 1
        elif k == 'code':
            s, pos = (('pub', words[pos:pos + s[1]]), pos + s[1]) if s[1] <= r else (('abort',), pos)
        elif k == 'pub':
            s, pos = (('streamCount', s[1], words[pos:pos + 4]), pos + 4) if r >= 4 else (('abort',), pos)
        elif k == 'streamCount':
            s, pos = (('stream', s[1], s[2], w(0), []), pos + 1) if r >= 1 else (('abort',), pos)
        elif k == 'stream':
            bc, pi, m, acc = s[1:]
            if m == 0:
                s = ('phaseCount', (bc, pi, acc))
            elif r >= 2:
                s, pos = ('stream', bc, pi, m - 1, acc + [(w(0), w(1))]), pos + 2
            else:
                s = ('abort',)
        elif k == 'phaseCount':
            s, pos = (('phase', s[1], w(0), []), pos + 1) if r >= 1 else (('abort',), pos)
        elif k == 'phase':
            h, m, acc = s[1:]
            if m == 0:
                s = ('done', (h, acc))
            elif r >= 1:
                s, pos = ('path', dict(head=h, phases=m - 1, acc=acc, paths=w(0), pacc=[])), pos + 1
            else:
                s = ('abort',)
        elif k == 'path':
            q = s[1]
            if q['paths'] == 0:
                s = ('phase', q['head'], q['phases'], q['acc'] + [q['pacc']])
            elif r >= 2:
                s, pos = ('leaf', dict(q, paths=q['paths'] - 1), w(0), w(1)), pos + 2
            else:
                s = ('abort',)
        elif k == 'leaf':
            q, idx, l = s[1:]
            s, pos = (('sibCount', q, idx, words[pos:pos + l]), pos + l) if l <= r else (('abort',), pos)
        elif k == 'sibCount':
            s, pos = (('sib', s[1], s[2], s[3], w(0), []), pos + 1) if r >= 1 else (('abort',), pos)
        elif k == 'sib':
            q, idx, leaf, h, sacc = s[1:]
            if h == 0:
                s = ('path', dict(q, pacc=q['pacc'] + [(idx, leaf, sacc)]))
            elif r >= 4:
                s, pos = ('sib', q, idx, leaf, h - 1, sacc + [words[pos:pos + 4]]), pos + 4
            else:
                s = ('abort',)
        else:
            break
    return out


def state_at(pos, kind):
    return CUR['tix'].get((pos, kind))


def pos_of(ptr):
    d = (ptr - INPUT) & M64
    return d // 8 if d % 8 == 0 and d // 8 <= len(CUR['words']) else None


# ---- reading ----
def sl(o):
    return (CUR['R0'][2] - FRAME + o) & M64


def pk(cap, a):
    return cap.peek(a & M64)


def g(cap, o):
    return pk(cap, sl(o))


buf_h = WC.buf_h
Chk = WC.Chk


def vec_bytes(n, size):
    return 0 if n == 0 else align_size(size * n)


def path_bytes(l, h):
    return vec_bytes(l, 8) + vec_bytes(h, 32)


def phase_bytes(ph):
    return vec_bytes(len(ph), 56) + sum(path_bytes(len(leaf), len(sib)) for _, leaf, sib in ph)


def new_spent(nb):
    k = (nb // 16).bit_length() - 1 if nb >= 16 else 0
    return bcmodel.outer_bound(k) + bcmodel.new_bound(k) + 16 * bcmodel.block_len(k) + 2144


def phases_spent(h, nph, acc):
    return new_spent(len(h[0])) + vec_bytes(len(h[2]), 16) + vec_bytes(nph, 24) + sum(phase_bytes(p) for p in acc)


def paths_spent(h, nph, npa, q):
    return phases_spent(h, nph, q['acc']) + vec_bytes(npa, 56) + sum(path_bytes(len(l), len(s)) for _, l, s in
                                                                      q['pacc'])


def buf_pre(cap, ptr, sz, c, n, elem, own):
    """`BufPre sz ElemAt ptr c xs`: `n = |xs| <= c`, the bounds, `BufH`, `c = 0 -> ptr = 8`, each element (`elem(a, k)`
    returns None or the failure and appends its blocks)."""
    if n > c or ptr + sz * c >= 1 << 64:
        return 'BufPre: |xs| %d, capacity %d' % (n, c)
    if c == 0 and ptr != 8:
        return 'BufPre: capacity 0 with ptr %#x' % ptr
    own += buf_h(ptr, sz * c)
    for k in range(n):
        r = elem(ptr + sz * k, k)
        if r:
            return 'element %d: %s' % (k, r)
    return None


def kvec(cap, a, ws, own):
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if n != len(ws) or n > c:
        return 'KVecAtH header (%d, %d), want %d' % (c, n, len(ws))
    own += buf_h(p, 8 * c)
    return None if [pk(cap, p + 8 * k) for k in range(n)] == list(ws) else 'KVecAtH words'


def path_at(cap, a, o, own):
    """`PathAtH`: the leaf's `KVecAtH` at +0, the siblings' `Vec<Digest>` at +24, `leaf_index` at +48."""
    idx, leaf, sib = o
    r = kvec(cap, a, leaf, own)
    if r:
        return r
    c, p, n = pk(cap, a + 24), pk(cap, a + 32), pk(cap, a + 40)
    sw = [sib[4 * k:4 * k + 4] for k in range(len(sib) // 4)] if sib and not isinstance(sib[0], list) else sib
    if n != len(sw) or n > c:
        return 'siblings header (%d, %d), want %d' % (c, n, len(sw))
    own += buf_h(p, 32 * c)
    if [[pk(cap, p + 32 * k + 8 * i) for i in range(4)] for k in range(n)] != [list(d) for d in sw]:
        return 'siblings'
    return None if pk(cap, a + 48) == idx else 'leaf_index'


def phase_at(cap, a, ph, own):
    """`PhaseAtH`: a `Vec<MerklePath>`."""
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if n != len(ph) or n > c:
        return 'PhaseAtH header (%d, %d), want %d' % (c, n, len(ph))
    own += buf_h(p, 56 * c)
    for k, o in enumerate(ph):
        r = path_at(cap, p + 56 * k, o, own)
        if r:
            return 'path %d: %s' % (k, r)
    return None


def block_at(cap, a, ms, own):
    """`BlockAtH`: capacity and length `|ms|`, the members' buffer, each member's word and positions."""
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if c != len(ms) or n != len(ms):
        return 'block header (%d, %d), want %d' % (c, n, len(ms))
    own += buf_h(p, 32 * len(ms))
    for j, (w, pos) in enumerate(ms):
        m = p + 32 * j
        mw, pc, pp, pl = pk(cap, m), pk(cap, m + 8), pk(cap, m + 16), pk(cap, m + 24)
        got = [(pk(cap, (pp + 2 * i) // 8 * 8) >> (8 * ((pp + 2 * i) % 8))) & 0xffff for i in range(min(pl, 1 << 16))]
        if mw != w or pl != len(pos) or got != list(pos):
            return 'member %d' % j
        own += buf_h(pp, 2 * pc)
    return None


def bytecode_at(cap, a, b, own):
    """`BytecodeAtH`: `len`, the IV, the outer vector's capacity and length, the blocks (`vbb_read.bytecode`)."""
    ln, iv, blocks = b
    (rl, rb), bufs = RD.bytecode(cap, a)
    own += bufs
    if rl != ln or bytes(cap.get_bytes(a + 24 + 8, 32)) != iv:
        return 'len or fiat_shamir_iv'
    if pk(cap, a) != len(blocks) or pk(cap, a + 16) != len(blocks):
        return 'the outer vector\'s capacity or length'
    if [[(w, list(q)) for w, q in m] for m in rb] != [[(w, list(q)) for w, q in m] for m in blocks]:
        return 'blocks'
    return None


def heap_m(chk, own, spent, field='heap'):
    """`HeapM own spent`."""
    cap = chk.cap
    live = sorted((a, s) for a, (s, q) in cap.live.items())
    own = sorted(own)
    chk.f(field + '.perm', live == own, 'live not in own %s, own not live %s' % (
        [b for b in live if b not in own][:3], [b for b in own if b not in live][:3]))
    chk.f(field + '.heap', all(BOT <= a and a + s <= TOP and a % 8 == 0 for a, s in own), 'outside the heap')
    chk.f(field + '.nodup', len(set(own)) == len(own), 'duplicates')
    if spent is not None:
        if 'mc-budget' in MUT:
            spent = spent * 3 // 10
        ok = cap.hi <= BOT + spent and cap.mem_holes() == cap.holes
        if spent:
            k = 'budget %s' % chk.cut
            WC.RATIOS[k] = max(WC.RATIOS.get(k, 0.0), (cap.hi - BOT) / spent)
        chk.f(field + '.budget', ok, 'top - bottom %d, spent %d' % (cap.hi - BOT, spent))
        if cap.bound is not None:   # `--bound`: the stated top, against the previous cut's plus the calls' charges
            r = bound_cut(cap, BOT + spent)
            chk.f(field + '.bound', r is None, r or '')


def heap_pre(chk, own, field='heap'):
    """`∃ τ, HeapPre … ∧ live.Perm own ∧ own.Nodup`."""
    cap = chk.cap
    live = sorted((a, s) for a, (s, q) in cap.live.items())
    own = sorted(own)
    chk.f(field, live == own and len(set(own)) == len(own) and cap.mem_holes() == cap.holes,
          'live not in own %s, own not live %s' % ([b for b in live if b not in own][:3],
                                                  [b for b in own if b not in live][:3]))


# ---- the common structures ----
def fr(chk, field='fr'):
    cap, R0 = chk.cap, CUR['R0']
    chk.f(field + '.pre', CUR['pre_ok'], 'MainC refused at the entry')
    chk.f(field + '.len', len(CUR['words']) < 1 << 24, 'words')
    chk.f(field + '.image', True)
    chk.f(field + '.sp', cap.x[2] == (R0[2] - FRAME) & M64, 'sp')
    saved = [(0x198, 1), (0x190, 8), (0x188, 9)] + [(0x180 - 8 * k, 18 + k) for k in range(10)]
    bad = [r for o, r in saved if g(cap, o) != R0[r]]
    chk.f(field + '.saved', not bad, 'x%s' % bad[:3])
    ws = CUR['words']
    chk.f(field + '.input', all(pk(cap, INPUT + 8 * i) == w for i, w in enumerate(ws)), 'an input word changed')
    chk.f(field + '.alloc', cap.x[20] == ALLOC, 's4 %#x' % cap.x[20])


def hd(chk, own, p='hd.'):
    cap = chk.cap
    fr(chk, p + 'fr')
    new, pi = CUR['hnew'], CUR['hpi']
    chk.run(p + 'bytecode', lambda: 'newRust none' if new is None else bytecode_at(cap, sl(0x58), new, own))
    chk.f(p + 'pub', pi is not None and [g(cap, 0x98 + 8 * k) for k in range(4)] == list(pi), 'the digest at 0x98')


def rd(chk, field, kind, ptr, left, extra=None):
    """`Rd words s pos ptr left`, `s` the trajectory's state of `kind` at `pos`; returns `(s, pos)`."""
    pos = pos_of(ptr)
    s = None if pos is None else state_at(pos, kind)
    ok = s is not None and left == len(CUR['words']) - pos
    chk.f(field, ok and (extra is None or extra(s, pos)), 'pos %s, state %s, left %d' % (
        pos, None if s is None else s[0], left))
    return s, pos


def stream_elem(cap, st):
    return lambda a, k: None if (pk(cap, a), pk(cap, a + 8)) == tuple(st[k]) else 'limbs'


# ---- the cuts ----
def m1(chk):
    cap, x = chk.cap, chk.cap.x
    ws = CUR['words']
    fr(chk)
    n = ws[0] if ws else None
    st = state_at(1, 'code')
    chk.f('count', n is not None and x[8] == n + (1 if mut('M1') else 0) and n <= len(ws) - 1 and
          x[9] == INPUT + 8 and x[18] == len(ws) - 1 and st is not None and st[1] == n, 's0 s1 s2')
    new = bcmodel.new_rust(ws[1:1 + n]) if n is not None else None
    if new is None:
        chk.f('result.none', g(cap, 0xe8) == ERRW, 'slot word')
        heap_m(chk, [], 0, 'result.none.heap')
    else:
        own = []
        chk.run('result.some', lambda: bytecode_at(cap, sl(0xe8), new, own))
        heap_m(chk, own, new_spent(n), 'result.some.heap')


def m2(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bst = [], []
    hd(chk, bbs)
    s, pos = rd(chk, 'reader', 'stream', x[23], x[18])
    if s is None:
        return
    bc, pi, k, acc = s[1:]
    chk.f('count', x[24] == len(acc) + k and x[25] == x[24] and 0 < k and x[12] == k and x[11] == 1,
          's8 %d s9 %d a2 %d, |acc| %d k %d' % (x[24], x[25], x[12], len(acc), k))
    chk.run('buf', lambda: buf_pre(cap, x[22], 16, len(acc) + k, len(acc), stream_elem(cap, acc), bst) or (
        None if x[10] == (x[22] + 16 * len(acc) + 8 + (16 if mut('M2') else 0)) & M64 else 'a0'))
    heap_m(chk, bbs + bst, new_spent(len(bc)) + vec_bytes(len(acc) + k, 16))


def head(chk):
    return CUR['head']


def outer_elem(cap, acc, own):
    return lambda a, k: phase_at(cap, a, acc[k], own)


def m3p(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, bst, bop = [], [], []
    hd(chk, bbs)
    s, pos = rd(chk, 'reader', 'phase', x[23], x[26])
    if s is None:
        return
    h, left, acc = s[1:]
    st = h[2]
    chk.run('stream', lambda: (None if x[24] == len(st) and x[25] == x[24] else 's8 or s9') or
            buf_pre(cap, x[22], 16, len(st), len(st), stream_elem(cap, st), bst))
    nph = left + len(acc)
    chk.f('idx', len(acc) < nph and x[12] == len(acc) and x[21] == nph and x[27] == nph and g(cap, 0x50) == x[27]
          and x[19] == 1, 'a2 %d s5 %d s11 %d s3 %d, |acc| %d nph %d' % (x[12], x[21], x[27], x[19], len(acc), nph))
    chk.run('outer', lambda: buf_pre(cap, x[8], 24, nph, len(acc), outer_elem(cap, acc, bop), bop))
    chk.f('bound', x[9] == BOUND + (1 if mut('M3P') else 0), 's1 %#x' % x[9])
    heap_m(chk, bbs + bst + bop, phases_spent(h, nph, acc))


def pq(chk, q, own):
    """`Pq`: returns `(nph, npa)`."""
    cap, x = chk.cap, chk.cap.x
    bbs = []
    hd(chk, bbs, 'pq.hd.')
    own += bbs
    h = q['head']
    chk.f('pq.head', h == head(chk), 'q.head')
    st = h[2]
    bst = []
    chk.run('pq.stream', lambda: (None if x[24] == len(st) and g(cap, 0x10) == len(st) else 's8 or 0x10') or
            buf_pre(cap, g(cap, 0x30), 16, len(st), len(st), stream_elem(cap, st), bst))
    own += bst
    acc = q['acc']
    nph = q['phases'] + 1 + len(acc)
    chk.f('pq.phase', len(acc) < nph and g(cap, 0x20) == len(acc) and x[21] == nph and g(cap, 0x50) == nph,
          '0x20 %d s5 %d 0x50 %d, |acc| %d nph %d' % (g(cap, 0x20), x[21], g(cap, 0x50), len(acc), nph))
    bop = []
    chk.run('pq.outer', lambda: buf_pre(cap, x[8], 24, nph, len(acc), outer_elem(cap, acc, bop), bop))
    own += bop
    npa = g(cap, 0x18)
    bpa = []
    chk.run('pq.paths', lambda: (None if len(q['pacc']) < npa else '|pacc| %d, npa %d' % (len(q['pacc']), npa)) or
            buf_pre(cap, g(cap, 0x48), 56, npa, len(q['pacc']),
                    lambda a, k: path_at(cap, a, q['pacc'][k], bpa), bpa))
    own += bpa
    chk.f('pq.bound', g(cap, 0x28) == BOUND, '0x28')
    return nph, npa


def m3q(chk):
    cap, x = chk.cap, chk.cap.x
    s, pos = rd(chk, 'reader', 'path', x[9], x[22])
    if s is None:
        return
    q = s[1]
    own = []
    nph, npa = pq(chk, q, own)
    chk.f('idx', x[10] == len(q['pacc']) and x[27] == npa + (1 if mut('M3Q') else 0) and x[19] == 1 and
          q['paths'] + len(q['pacc']) == npa, 'a0 %d s11 %d s3 %d' % (x[10], x[27], x[19]))
    heap_m(chk, own, paths_spent(q['head'], nph, npa, q))


def m3l(chk):
    cap, x = chk.cap, chk.cap.x
    pos = pos_of(x[19])
    s = None if pos is None else state_at(pos, 'leaf')
    chk.f('reader', s is not None and (x[9] + 16) & M64 == x[19] and x[22] == len(CUR['words']) - pos + 2,
          'pos %s, s1 + 16 = s3, s6' % pos)
    if s is None:
        return
    q, idx, l = s[1:]
    left = len(CUR['words']) - pos
    chk.f('reader.bound', (left + 1 if mut('M3L-left') else l + 1 if mut('M3L-off1') else l) <= left,
          'l %d, words left %d' % (l, left))
    own = []
    nph, npa = pq(chk, q, own)
    chk.f('ix', g(cap, 0x40) == len(q['pacc']) and q['paths'] + 1 + len(q['pacc']) == npa and x[23] == idx and
          x[18] == l and x[26] == 8 * l, '0x40 s7 s2 s10')
    chk.f('npaReg', x[27] == npa, 's11 %d, npa %d' % (x[27], npa))
    w = ((x[11] - x[19]) & M64) // 8
    bl = buf_h(x[29], 8 * l)
    ok = (w < l and x[10] == (x[29] + 8 * l) & M64 and x[12] == (x[29] + 8 * w + (8 if mut('M3L') else 0)) & M64 and
          all(pk(cap, x[29] + 8 * j) == pk(cap, x[19] + 8 * j) for j in range(min(w, l))))
    chk.f('lf', ok, 'w %d l %d' % (w, l))
    heap_m(chk, own + bl, paths_spent(q['head'], nph, npa, q) + vec_bytes(l, 8))


def m3s(chk):
    cap, x = chk.cap, chk.cap.x
    pos = pos_of(x[23])
    s = None if pos is None else state_at(pos, 'sib')
    chk.f('reader', s is not None and x[26] == len(CUR['words']) - pos and
          x[13] == (x[23] + 32 * s[4]) & M64, 'pos %s, a3, s10' % pos)
    if s is None:
        return
    q, idx, leaf, hrem, sacc = s[1:]
    left = len(CUR['words']) - pos
    chk.f('reader.bound', 4 * (left // 4 + 1 if mut('M3S-left') else hrem + 1 if mut('M3S-off1') else hrem) <= left,
          'siblings left %d, words left %d' % (hrem, left))
    own = []
    nph, npa = pq(chk, q, own)
    chk.f('ix', g(cap, 0x40) == len(q['pacc']) and q['paths'] + 1 + len(q['pacc']) == npa and
          g(cap, 0x38) == idx and g(cap, 0x8) == 8 * len(leaf), '0x40 0x38 0x8')
    chk.f('npaReg', x[27] == npa, 's11 %d, npa %d' % (x[27], npa))
    bl = []
    chk.run('lf', lambda: (None if x[18] == len(leaf) else 's2') or buf_pre(
        cap, x[29], 8, len(leaf), len(leaf), lambda a, k: None if pk(cap, a) == leaf[k] else 'word', bl))
    hs = hrem + len(sacc)
    bsb = []
    chk.run('sibs', lambda: (None if len(sacc) < hs and x[25] == hs and x[11] == x[25] else 's9 or a1') or buf_pre(
        cap, x[10], 32, hs, len(sacc), lambda a, k: None if [pk(cap, a + 8 * i) for i in range(4)] == list(sacc[k])
        else 'digest', bsb) or (None if x[12] == (x[10] + 32 * len(sacc) + 16 + (8 if mut('M3S') else 0)) & M64
                                else 'a2'))
    heap_m(chk, own + bl + bsb, paths_spent(q['head'], nph, npa, q) + vec_bytes(len(leaf), 8) + vec_bytes(hs, 32))


def dec_fields(chk, own, p='dec.'):
    cap = chk.cap
    fr(chk, p + 'fr')
    chk.f(p + 'dec', CUR['dec'] is not None, 'decodeInput none')
    new = CUR['new']
    chk.run(p + 'bytecode', lambda: 'newRust none' if new is None else bytecode_at(cap, sl(0x58), new, own))
    chk.f(p + 'pub', [g(cap, 0x98 + 8 * k) for k in range(4)] == list(CUR['pi']), 'the digest at 0x98')


def proof_at(cap, q, own):
    """`ProofAtH`: the stream's `EVecAtH` at +0, the openings' `Vec<Vec<MerklePath>>` at +24."""
    _, _, st, phases = CUR['dec']
    r = WC.evec(cap, q, [tuple(v) for v in st], own)
    if r:
        return 'stream: ' + r
    c, p, n = pk(cap, q + 24), pk(cap, q + 32), pk(cap, q + 40)
    if n != len(phases) or n > c:
        return 'openings header'
    own += buf_h(p, 24 * c)
    for k, ph in enumerate(phases):
        r = phase_at(cap, p + 24 * k, ph, own)
        if r:
            return 'phase %d: %s' % (k, r)
    return None


def twin():
    return CUR.get('R')


def m4(chk):
    cap, x = chk.cap, chk.cap.x
    bbs, pbs = [], []
    dec_fields(chk, bbs)
    regs = (x[25], x[22], x[24], x[27], x[8], x[21])
    chk.run('proof', lambda: proof_at(cap, sl(0xb8), pbs) or (
        None if regs == tuple(g(cap, 0xb8 + 8 * k) for k in range(6)) else 's9 s6 s8 s11 s0 s5'))
    R = twin()
    chk.f('noFail', R is not None and not R['fail'], 'walkFail or no twin')
    if R is None:
        return
    if R['outcome'] == 'ok' and not mut('M4'):
        s = R['summary']
        bS = []

        def f():
            a = sl(0xe8)
            if pk(cap, a) == ERRW:
                return 'Err niche'
            rc, rp, rn = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
            if rn != len(s['rows']) or rn > rc or [pk(cap, rp + 8 * k) for k in range(rn)] != s['rows']:
                return 'table_rows'
            bS.extend(buf_h(rp, 8 * rc))
            r = WC.evec(cap, a + 24, [tuple(z) for z in s['bpoint']], bS)
            if r:
                return r
            if (pk(cap, a + 48), pk(cap, a + 56), pk(cap, a + 64), pk(cap, a + 72)) != (s['lm'], s['rate']) + \
                    tuple(s['ks']):
                return 'log_memory, log_inv_rate or keccak_scalars'
        chk.run('result.some', f)
        heap_pre(chk, bS + bbs + pbs, 'result.some.heap')
    else:
        chk.f('result.none', g(cap, 0xe8) == ERRW, 'slot word %x' % g(cap, 0xe8))
        heap_pre(chk, bbs + pbs, 'result.none.heap')


def verdict(chk, field, w, zero=False):
    R = twin()
    rej = R is not None and R['outcome'] != 'ok'
    chk.f(field, R is not None and rej == (w == (0 if zero else ERRW)), 'twin %s, word %x' % (
        None if R is None else R['outcome'], w))


def fz(chk, own, cut):
    x = chk.cap.x
    dec_fields(chk, own, 'fz.dec.')
    R = twin()
    chk.f('fz.noFail', R is not None and not R['fail'], 'walkFail')
    verdict(chk, 'fz.verdict', x[19])
    chk.f('fz.list', x[9] == ALLOC + 8 + (8 if mut(cut) else 0), 's1')


def later_phases(cap, base, phases, k, own):
    for j, ph in enumerate(phases[k + 1:]):
        r = phase_at(cap, base + 24 * (k + 1 + j), ph, own)
        if r:
            return 'phase %d: %s' % (k + 1 + j, r)
    return None


def m5p(chk):
    cap, x = chk.cap, chk.cap.x
    bbs = []
    fz(chk, bbs, 'M5P')
    phases = CUR['dec'][3]
    k = x[22]
    chk.f('idx', k < len(phases) and x[21] == len(phases), 's6 %d s5 %d' % (k, x[21]))
    bo, lat = [], []
    chk.run('outer', lambda: (None if len(phases) <= x[27] < 1 << 59 else 's11 %d' % x[27]) or
            later_phases(cap, x[8], phases, k, lat))
    bo = buf_h(x[8], 24 * x[27]) if x[27] < 1 << 59 else []
    heap_pre(chk, bbs + bo + lat)


def m5q(chk):
    cap, x = chk.cap, chk.cap.x
    bbs = []
    fz(chk, bbs, 'M5Q')
    phases = CUR['dec'][3]
    k = x[22]
    chk.f('idx', x[21] == len(phases) and x[23] == (x[8] + 24 * k) & M64 and x[18] == pk(cap, x[23] + 8),
          's6 %d s5 %d s7 s2' % (k, x[21]))
    lat = []
    chk.run('outer', lambda: (None if len(phases) <= x[27] < 1 << 59 else 's11 %d' % x[27]) or
            later_phases(cap, x[8], phases, k, lat))
    bo = buf_h(x[8], 24 * x[27]) if x[27] < 1 << 59 else []
    ph = phases[k] if k < len(phases) else []
    i = ((x[24] - x[18] - 0x20) & M64) // 56
    bp, paths = [], []

    def f():
        if not i < len(ph):
            return 'i %d, |phase| %d' % (i, len(ph))
        if pk(cap, x[23] + 16) != len(ph):
            return 'the phase\'s length word'
        c = pk(cap, x[23])
        if not len(ph) <= c < 1 << 59:
            return 'capacity %d' % c
        bp.extend(buf_h(x[18], 56 * c))
        if x[24] != (x[18] + 56 * i + 0x20) & M64 or x[25] != (x[18] + 56 * len(ph) + 0x20 +
                                                               (8 if mut('M5Q') else 0)) & M64:
            return 's8 or s9'
        for j, o in enumerate(ph[i + 1:]):
            r = path_at(cap, x[18] + 56 * (i + 1 + j), o, paths)
            if r:
                return 'path %d: %s' % (i + 1 + j, r)
    chk.run('phase', f)
    heap_pre(chk, bbs + bo + bp + paths + lat)


def fb(chk, cut):
    cap, x = chk.cap, chk.cap.x
    fr(chk, 'fb.fr')
    chk.f('fb.dec', CUR['dec'] is not None and CUR['new'] is not None, 'decodeInput or newRust none')
    R = twin()
    chk.f('fb.noFail', R is not None and not R['fail'], 'walkFail')
    verdict(chk, 'fb.verdict', x[19])
    chk.f('fb.list', x[9] == ALLOC + 8, 's1')
    nb = len(CUR['new'][2]) + (1 if mut(cut) else 0)
    chk.f('fb.header', g(cap, 0x58) == nb and g(cap, 0x60) == x[8] and g(cap, 0x68) == nb and x[21] == nb,
          '0x58 0x60 0x68 s5')
    return (x[8], align_size(24 * len(CUR['new'][2])))


def later_blocks(cap, x, k, own):
    blocks = CUR['new'][2]
    for j, ms in enumerate(blocks[k + 1:]):
        r = block_at(cap, x[8] + 24 * (k + 1 + j), ms, own)
        if r:
            return 'block %d: %s' % (k + 1 + j, r)
    return None


def m5b(chk):
    cap, x = chk.cap, chk.cap.x
    o = fb(chk, 'M5B')
    k = x[22]
    chk.f('idx', k < len(CUR['new'][2]), 's6 %d' % k)
    lat = []
    chk.run('blocks', lambda: later_blocks(cap, x, k, lat))
    heap_pre(chk, [o] + lat)


def m5r(chk):
    cap, x = chk.cap, chk.cap.x
    o = fb(chk, 'M5R')
    blocks = CUR['new'][2]
    k = x[22]
    chk.f('idx', k < len(blocks) and x[23] == (x[8] + 24 * k) & M64 and x[18] == pk(cap, x[23] + 8), 's6 s7 s2')
    lat = []
    chk.run('blocks', lambda: later_blocks(cap, x, k, lat))
    ms = blocks[k] if k < len(blocks) else []
    j = ((x[24] - x[18] - 0x10) & M64) // 32
    r = (x[18], align_size(32 * len(ms)))
    mems = []

    def f():
        if not j < len(ms) or pk(cap, x[23]) != len(ms):
            return 'j %d, |ms| %d, the header\'s capacity' % (j, len(ms))
        if x[24] != (x[18] + 32 * j + 0x10) & M64 or x[25] != (x[18] + 32 * len(ms) + 0x10) & M64:
            return 's8 or s9'
        for i in range(len(ms) - j - 1):
            cnt = pk(cap, x[18] + 32 * (j + 1 + i) + 8)
            if cnt:
                mems.append((pk(cap, x[18] + 32 * (j + 1 + i) + 0x10), align_size(2 * cnt)))
    chk.run('block', f)
    heap_pre(chk, [o, r] + mems + lat)


def m5v(chk):
    cap, x = chk.cap, chk.cap.x
    fr(chk)
    chk.f('dec', CUR['dec'] is not None and CUR['new'] is not None, 'decodeInput or newRust none')
    R = twin()
    chk.f('noFail', R is not None and not R['fail'], 'walkFail')
    verdict(chk, 'verdict', (x[19] + (1 if mut('M5V') else 0)) & M64, zero=True)
    chk.f('heap', cap.mem_holes() == cap.holes, 'memory holes differ from the shadow')


# ---- the entry and the table ----
def entry(cap):
    CUR.clear()
    f = cap.stack[-1]
    mc = None
    for cc in f.cons or []:
        if cc.con.name == 'MainC':
            mc = cc
    n = cap.x[10]
    words = [cap.peek(INPUT + 8 * k) for k in range(min(n, 1 << 24))]
    CUR.update(R0=list(cap.x), words=words, pre_ok=mc is not None and mc.pre_fail is None,
               traj=trajectory(words), off=False, seen=collections.Counter())
    CUR['tix'] = {}
    for p, s in CUR['traj']:
        CUR['tix'].setdefault((p, s[0]), s)
    dec = decode(words)
    CUR['dec'] = dec
    CUR['new'] = bcmodel.new_rust(dec[0]) if dec is not None else None
    CUR['pi'] = dec[1] if dec is not None else None
    hs = [s for _, s in CUR['traj'] if s[0] == 'phaseCount']
    sc = [s for _, s in CUR['traj'] if s[0] == 'streamCount']
    CUR['head'] = hs[0][1] if hs else None
    CUR['hpi'] = sc[0][2] if sc else None
    CUR['hnew'] = bcmodel.new_rust(sc[0][1]) if sc else None
    WC.CUR['label'] = WC.LABEL[0]
    key = hashlib.sha1(b''.join(w.to_bytes(8, 'little') for w in words)).hexdigest()
    hit = WC.RCACHE.get(key)
    CUR['R'] = hit[1] if hit is not None else None
    return None


def wrap(name, body):
    def pred(cap):
        if CUR.get('off', True):
            return None
        CUR['seen'][name] += 1
        n = CUR['seen'][name]
        if n > EVERY and n & (n - 1) and n % STRIDE:
            return None
        VISITS[name] += 1
        chk = Chk(name, cap)
        try:
            body(chk)
        except Exception as ex:
            import traceback
            chk.f('(twin)', False, 'exception %r at %s' % (ex, traceback.format_exc().splitlines()[-3].strip()))
        return chk.first
    return pred


TABLE = [('M1', 38, m1), ('M2', 123, m2), ('M3P', 173, m3p), ('M3Q', 202, m3q), ('M3L', 228, m3l),
         ('M3S', 286, m3s), ('M4', 414, m4), ('M5P', 452, m5p), ('M5Q', 467, m5q), ('M5B', 524, m5b),
         ('M5R', 537, m5r), ('M5V', 577, m5v)]
CUTS = {'main-entry': ('Main', L(0), entry)}
CUTS.update({'main-' + n: ('Main', L(lab), wrap(n, fn)) for n, lab, fn in TABLE})
ALL_CUTS = ['main-entry'] + ['main-' + n for n, _, _ in TABLE]
