# The cut predicates of `verifier::walk` (`Rv64mcFaithful/ProofF/Walk/Cut.lean`), wave E1's twin. `CUTS` maps each
# cut's name to `(module, pc, predicate)`; at every visit of its label in a `walk` call whose `WalkPre` held, the
# predicate checks every field of the Lean structure, under the field's name (a nested structure's fields as
# `hd.root`, `md.evs`, `e.heap`), against the real run: registers, frame words, buffers with their capacity, pointer
# and length words, the Model's values (`contracts/walk.py`'s twin, run first on the same input: `fuzz_walk_cuts.py`
# runs each input twice and puts the first run's twin in `RCACHE`), the transcript, and `HeapAt` (the live set the
# entry's and the blocks the cut names, fresh, distinct, the allocator in memory as the shadow heap, the budget
# `tau + walkOwnP <= tau0 + spentTo j + oc` with the cut's `j` and `oc`). Every field is checked on every visit;
# `STATS` counts `(cut, field, ok)`, `SAMPLES` keeps the first failing visit of each field, and the predicate returns
# the first failing field (capture counts it as a cut failure).
#
# Fields checked elsewhere: `fr.pre` is `WalkC`'s `pre` (the cut runs only where it held), `fr.frame` (`FrameW`)
# capture's write-set check of the `WalkC` call; `fr.static` and `fr.code` hold on every run of the emulator,
# which never writes the code or the static data (the executor refuses such a store); the Model's run equalities
# (`RunA` to `RunR`, `model`) hold by the twin's construction where the twin reached the step (`model` checks that
# it did, and the steps' `noFail`s against the twin's `walkFail` disjuncts).
#
# `MUT` (`MUTATIONS`): one mutation per cut, each a field's expected value perturbed, which the cut must reject.
# Standard library only.
import collections, hashlib
from llff import align_size
import bcmodel
from contracts.common import MUT, BOT, TOP, ALLOC, bound_cut
from contracts import t2, whir2
from contracts import vbb_read as RD
from contracts import build_layout as BL
from contracts.walk import (WALK, M64, GLOBAL_BASES, COLUMN_CLAIM, STACK_CLAIM, E_BYTES, QKECCAK, le_words,
                            tr_diff, input_words, stream_of, table_claims_b, table_claims_cap, reserve_b, pushes_b,
                            alloc_p, cap_to)

BASE = 0x800077e4
FRAME = 0x620
TA = 0xf8
ERR = M64
STATS = collections.Counter()   # (cut, field, ok) -> visits
SAMPLES = {}                    # (cut, field) -> the first failing visit's message
VISITS = collections.Counter()  # cut -> visits
SKIPS = collections.Counter()   # join -> visits on a run whose twin is `ok` (a join is a hand-over of the Err path)
RCACHE = {}                     # sha1 of the input's words -> (ent, R), the twin of the input's first run
CUR = {}                        # the `walk` call in flight: entry registers, live set, top, twin, loop counters
MUTATIONS = {'wc-%s' % n: 'cut %s with one field\'s expected value perturbed: the cut must reject it' % n
             for n in ('C1', 'C2', 'C3', 'C4', 'C5', 'C6', 'C7', 'CT', 'C8', 'C8x', 'C9', 'C10', 'COk', 'E522',
                       'E511', 'E501', 'E498', 'E488', 'E477', 'E479', 'E437', 'E1053', 'E1068', 'E1079')}


def L(n):
    return BASE + 4 * n


def mut(cut):
    return ('wc-' + cut) in MUT


class Chk:
    """One visit: each field's verdict, in order."""

    def __init__(self, cut, cap):
        self.cut, self.cap, self.first = cut, cap, None
        self.own = []

    def f(self, field, ok, why=''):
        ok = bool(ok)
        STATS[(self.cut, field, ok)] += 1
        if not ok:
            if (self.cut, field) not in SAMPLES:
                SAMPLES[(self.cut, field)] = '%s [%s]' % (why, CUR.get('label', '?'))
            if self.first is None:
                self.first = '%s.%s: %s' % (self.cut, field, why)
        return ok

    def run(self, field, fn):
        """A field whose check may fail to read memory: a read error is the field's failure."""
        try:
            r = fn()
        except Exception as ex:  # a corrupt header, a missing value
            return self.f(field, False, 'unreadable: %s' % ex)
        if r is True or r is None:
            return self.f(field, True)
        return self.f(field, False, str(r))


# ---- reading the run ----
def sl(o):
    return (CUR['R0'][2] - FRAME + o) & M64


def pk(cap, a):
    return cap.peek(a & M64)


def g(cap, o):
    return pk(cap, sl(o))


def buf_h(ptr, n):
    """`BufH ptr n`: no block for `n = 0`, else the block at `ptr` of `alignSize n`."""
    return [] if n == 0 else [(ptr, align_size(n))]


def limbs_eq(a, b):
    return tuple(a) == tuple(b)


def elist(cap, ptr, es):
    """`EListAtH`: the bound and each element's limbs."""
    if ptr + 16 * len(es) >= 1 << 64:
        return 'EListAtH: bound'
    for k, v in enumerate(es):
        if (pk(cap, ptr + 16 * k), pk(cap, ptr + 16 * k + 8)) != tuple(v):
            return 'EListAtH: element %d' % k
    return None


def evec(cap, a, es=None, own=None, limit=1 << 22):
    """`EVecAtH` at `a` of `es` (any where `es` is None); appends its block to `own`; None or the failure."""
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if n > c or n > limit or p + 16 * c >= 1 << 64:
        return 'EVecAtH %#x: header (%d, %d)' % (a, c, n)
    if own is not None:
        own += buf_h(p, 16 * c)
    if es is not None:
        if n != len(es):
            return 'EVecAtH %#x: length %d, want %d' % (a, n, len(es))
        r = elist(cap, p, es)
        if r:
            return 'EVecAtH %#x: %s' % (a, r)
    return None


def evec_val(cap, a, limit=1 << 22):
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if n > c or n > limit:
        raise ValueError('EVecAtH %#x header' % a)
    return [(pk(cap, p + 16 * k), pk(cap, p + 16 * k + 8)) for k in range(n)]


def claim_at(cap, a, cl, own):
    """`ColumnClaimAtH`: the point's `EVecAtH` at +0, the column at +24, the value at +32."""
    col, pt, v = cl
    r = evec(cap, a, [tuple(x) for x in pt], own)
    if r:
        return 'claim point: ' + r
    if pk(cap, a + 24) != col:
        return 'claim column %d, want %d' % (pk(cap, a + 24), col)
    if (pk(cap, a + 32), pk(cap, a + 40)) != tuple(v):
        return 'claim value'
    return None


def claims_at(cap, a, cs, own, cap_want=None):
    """`ColumnClaimsAtH` at `a` of `cs` (any where None): returns None or the failure; the capacity checked against
    `cap_want` separately by the caller."""
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if n > c or n > 1 << 16 or p + 48 * c >= 1 << 64:
        return 'ColumnClaimsAtH: header (%d, %d)' % (c, n)
    own += buf_h(p, 48 * c)
    first = None
    for k in range(n):
        if cs is None or k >= len(cs):
            r = evec(cap, p + 48 * k, None, own)
        else:
            r = claim_at(cap, p + 48 * k, cs[k], own)
        if r and first is None:
            first = 'claim %d: %s' % (k, r)
    if cs is not None and n != len(cs):
        return 'ColumnClaimsAtH: length %d, want %d' % (n, len(cs))
    return first


def claim_buf(cap, p, c, cs, own):
    """`ClaimBuf`: the buffer of capacity `c` at `p` holding `cs` first (no header)."""
    if len(cs) > c or p + 48 * c >= 1 << 64:
        return 'ClaimBuf: |cs| %d, capacity %d' % (len(cs), c)
    own += buf_h(p, 48 * c)
    first = None
    for k, cl in enumerate(cs):
        r = claim_at(cap, p + 48 * k, cl, own)
        if r and first is None:
            first = 'claim %d: %s' % (k, r)
    return first


def rows_at(cap, a, rows, own):
    """`RowsAtH`: a `Vec<(Vec<E>, Vec<E>)>`, each row's point at +0 and values at +24 (any where `rows` is None)."""
    c, p, n = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
    if n > c or n > 64 or p + 48 * c >= 1 << 64:
        return 'RowsAtH: header (%d, %d)' % (c, n)
    own += buf_h(p, 48 * c)
    first = None
    for k in range(n):
        pt, vs = (None, None) if rows is None or k >= len(rows) else rows[k]
        for off, es in ((0, pt), (24, vs)):
            r = evec(cap, p + 48 * k + off, None if es is None else [tuple(x) for x in es], own)
            if r and first is None:
                first = 'row %d: %s' % (k, r)
    if rows is not None and n != len(rows):
        return 'RowsAtH: length %d, want %d' % (n, len(rows))
    return first


def layout_at(cap, a, L, own):
    """`LayoutAtH` at `a` of the layout `L` (the twin's, any where None), borrowing the bytecode at `a1`."""
    got, bs = BL.read_layout(cap, a)
    if got['bc'] != CUR['R0'][11]:
        return 'LayoutAtH: bytecode word'
    if L is not None:
        for k in ('words', 'tables', 'push', 'pull', 'count', 'heights'):
            if got[k] != L[k]:
                return 'LayoutAtH: %s' % k
        if list(got['pls']) != list(L['pls']):
            return 'LayoutAtH: placements'
    own += bs
    return None


def bus_at(cap, a, bus, own):
    """`BusResultAtH` at `a` (claims, `bytecode_point` +24, `point` +48, `forms` +72, `totals` +96)."""
    (cl, bp, pt, fs, tot), bs = RD.bus_result(cap, a)
    if bus is not None:
        if [(c, [tuple(x) for x in p], tuple(v)) for c, p, v in cl] != \
                [(c, [tuple(x) for x in p], tuple(v)) for c, p, v in bus['claims']]:
            return 'BusResultAtH: claims'
        for name, got, want in (('bytecode_point', bp, bus['bpoint']), ('point', pt, bus['point']),
                                ('totals', tot, bus['totals'])):
            if [tuple(x) for x in got] != [tuple(x) for x in want]:
                return 'BusResultAtH: %s' % name
        if fs != bus['forms']:
            return 'BusResultAtH: forms'
    own += bs
    return None


def bus_rest(cap, bus, own):
    """`BusRest`: `bytecode_point` at 0x298, the bus point at 0x2b0, the forms at 0x2c8, the totals at 0x2e0."""
    first = None
    for o, k in ((0x298, 'bpoint'), (0x2b0, 'point'), (0x2e0, 'totals')):
        r = evec(cap, sl(o), None if bus is None else [tuple(x) for x in bus[k]], own)
        if r and first is None:
            first = 'BusRest %s: %s' % (k, r)
    fs, bs = RD.form_vecs(cap, sl(0x2c8))
    own += bs
    if bus is not None and fs != bus['forms'] and first is None:
        first = 'BusRest: forms'
    return first


def tr_at(cap, t):
    """`Tr`: `TranscriptAtH` at `tA` of the Model's state `t`, the proof where it was."""
    got = t2.read_transcript(cap, sl(TA))
    d = tr_diff(got, t)
    if d:
        return 'TranscriptAtH: %s' % d
    if got['proof'] != CUR['R0'][13]:
        return 'proofAddr'
    if stream_of(cap, got['proof']) != CUR['ent']['stream']:
        return 'ProofAtH: the stream changed'
    return None


def heap(chk, own, j, oc, field='heap'):
    """`HeapAt own j oc` (`j` None: the joins' `∃ j oc`)."""
    cap, R = chk.cap, CUR['R']
    live0 = CUR['live0']
    new = sorted((a, s) for a, (s, q) in cap.live.items() if live0.get(a) != (s, q))
    gone = [a for a, v in live0.items() if cap.live.get(a) != v]
    own = sorted(own)
    chk.f(field + '.perm', new == own and not gone,
          'live new %s, own %s, entry blocks gone %d' % (
              [b for b in new if b not in own][:3], [b for b in own if b not in new][:3], len(gone)))
    chk.f(field + '.fresh', all(a not in live0 and BOT <= a and a + s <= TOP and a % 8 == 0 for a, s in own),
          'an own block in the entry set or outside the heap')
    chk.f(field + '.nodup', len(set(own)) == len(own), 'own has duplicates')
    own_p = R['costs'][0][0]
    if j is None:
        j, oc = len(R['costs']), own_p
    spent = sum(d for _, d in R['costs'][:j])
    if mut(chk.cut) and chk.cut in ('E522',):
        oc -= 1 << 30
    ok = cap.hi + own_p <= CUR['tau0'] + spent + oc and cap.mem_holes() == cap.holes
    slack = CUR['tau0'] + spent + oc - own_p
    if slack > CUR['tau0']:
        r = (cap.hi - CUR['tau0']) / (slack - CUR['tau0'])
        k = 'budget %s' % chk.cut
        RATIOS[k] = max(RATIOS.get(k, 0.0), r)
    chk.f(field + '.budget', ok, 'tau - tau0 = %d, spentTo %d %d + oc %d - walkOwnP %d' % (
        cap.hi - CUR['tau0'], j, spent, oc, own_p))
    chk.f(field + '.charged', oc <= own_p, 'oc %d above walkOwnP %d' % (oc, own_p))
    if cap.bound is not None:   # `--bound`: the stated top, against the previous cut's plus the calls' charges
        r = bound_cut(cap, CUR['tau0'] + spent + oc - own_p)
        chk.f(field + '.bound', r is None, r or '')


RATIOS = {}


# ---- the Model's derived values (`Cut.lean`'s defs) ----
def V():
    return CUR['R']['stages']['V']


def pw(k):
    return le_words(CUR['ent']['pi'])[k]


def rows_of(ann):
    return [v[0] for v in ann[1:7]]


def ann_checks(ann):
    return len(ann) == 8 and all(v[1] == 0 for v in ann) and 1 <= ann[7][0] <= 4


def table_claims(evs):
    return [(GLOBAL_BASES[i] + j, list(p), v) for i, (p, vs) in enumerate(evs[:6]) for j, v in enumerate(vs)]


def cap_t(bus, evs):
    return table_claims_cap(evs, 4, len(bus['claims']))


def len_t(bus, evs):
    return len(bus['claims']) + sum(len(vs) for _, vs in evs)


def oc_tables(bus, evs, t, j):
    o = align_size(48) + table_claims_b(evs[:t], 4, len(bus['claims']))
    if j:
        pt, vs = evs[t] if t < len(evs) else ([], [])
        o += reserve_b(COLUMN_CLAIM, cap_t(bus, evs[:t]), len_t(bus, evs[:t]), len(vs)) + j * alloc_p(16 * len(pt))
    return o


def oc_pub(bus, evs, v, k, p):
    return (oc_tables(bus, evs, len(evs), 0) + alloc_p(16 * v) + k * alloc_p(16 * v) +
            pushes_b(COLUMN_CLAIM, p, cap_t(bus, evs), len_t(bus, evs)))


def k_claims(ko):
    return [] if ko['outputs'] is None else [(QKECCAK, list(ko['outputs'][0]), ko['outputs'][1])]


def n_stack():
    return len(V()['scs']) - 1


def oc_open():
    v = V()
    return (oc_pub(v['bus'], v['evs'], v['m0p'][0], 2, 2 + len(k_claims(v['ko']))) + align_size(STACK_CLAIM) +
            pushes_b(STACK_CLAIM, 1, cap_to(1, n_stack()), n_stack()))


def cap_in(t):
    v = V()
    bus, evs = v['bus'], v['evs']
    c, n = cap_t(bus, evs[:t]), len_t(bus, evs[:t])
    a = len(evs[t][1]) if t < len(evs) else 0
    return c if n + a <= c else max(2 * c, n + a, 4)


def row_claims(t, j):
    pt, vs = V()['evs'][t]
    return [(GLOBAL_BASES[t] + col, list(pt), val) for col, val in list(enumerate(vs))[:j]]


def xi_powers():
    return V()['xp']


# ---- the common structures ----
def fr(chk, field='fr'):
    """`Fr`: `pre` (the call's `WalkPre`, by construction), `sp`, `frame` (capture's), `saved`, `bytecode`."""
    cap, R0 = chk.cap, CUR['R0']
    chk.f(field + '.pre', CUR['pre_ok'], 'WalkPre refused at the entry')
    chk.f(field + '.sp', cap.x[2] == (R0[2] - FRAME) & M64, 'sp %#x' % cap.x[2])
    saved = [(0x618, 1), (0x610, 8), (0x608, 9)] + [(0x600 - 8 * k, 18 + k) for k in range(10)]
    bad = [r for o, r in saved if g(cap, o) != R0[r]]
    chk.f(field + '.saved', not bad, 'x%s' % bad[:3])

    def bc():
        (ln, blks), _ = RD.bytecode(cap, R0[11])
        new = CUR['new']
        if ln != new[0] or bytes(cap.get_bytes(R0[11] + 32, 32)) != new[1]:
            return 'len or iv'
        if [[(w, list(p)) for w, p in b] for b in blks] != [[(w, list(p)) for w, p in b] for b in new[2]]:
            return 'blocks'
    chk.run(field + '.bytecode', bc)


def ann_buf(chk, field, ptr, cpw, own):
    chk.f(field, cpw == 8, 'capacity word %d' % cpw)
    own += buf_h(ptr, 16 * 8)


def halves_buf(chk, field, ptr, cpw, own):
    chk.f(field, cpw == 4, 'capacity word %d' % cpw)
    own += buf_h(ptr, 16 * 4)


def rows_buf(chk, field, ptr, rows, own):
    cap = chk.cap
    chk.f(field, len(rows) == 6 and [pk(cap, ptr + 8 * k) for k in range(6)] == rows, 'rows at %#x' % ptr)
    own += buf_h(ptr, 48)


def pub_words(chk, field='words'):
    cap = chk.cap
    got = [g(cap, o) for o in (0xc8, 0xd0, 0xd8, 0xe0)]
    want = [pw(3), pw(2), pw(1), pw(0)]
    chk.f(field, got == want, 'got %s, want words 3, 2, 1, 0' % ['%x' % w for w in got])


def ood_at(chk, field, own):
    cap = chk.cap
    z, v = V()['ood']

    def f():
        if g(cap, 0xa0) != len(z) or g(cap, 0x70) != len(z):
            return 'capacity or length word'
        if len(z) >= 1 << 32:
            return 'length bound'
        r = elist(cap, g(cap, 0x98), z)
        if r:
            return r
        if (g(cap, 0x80), g(cap, 0x78)) != tuple(v):
            return 'the value\'s limbs at 0x80, 0x78'
    chk.run(field, f)
    own += buf_h(g(cap, 0x98), 16 * len(z))


def lay_at(chk, field, own, L='model'):
    L = CUR['R']['stages'].get('built') if L == 'model' else L
    chk.run(field, lambda: layout_at(chk.cap, sl(0x4f0), L, own))


def model_reached(chk, field, keys, fails=()):
    v = V()
    miss = [k for k in keys if k not in v]
    chk.f(field, not miss, 'the twin has no %s' % miss)
    if fails:
        bad = [d for d in fails if CUR['R']['fails'][d]]
        chk.f(field + '.noFail', not bad, 'walkFail disjuncts %s' % bad)


def hd(chk, own):
    """`Hd` (C3 to C5)."""
    cap, v = chk.cap, V()
    fr(chk, 'hd.fr')
    chk.f('hd.slot', cap.x[23] == CUR['R0'][10], 's7')
    chk.f('hd.alloc8', g(cap, 0xf0) == CUR['alloc'] + 8, '0xf0')
    ann_buf(chk, 'hd.ann', cap.x[26], cap.x[27], own)
    rows_buf(chk, 'hd.rows', g(cap, 0x88), rows_of(v['ann']), own)
    chk.f('hd.rate', g(cap, 0x90) == v['ann'][7][0], '0x90')
    chk.f('hd.halvesCap', g(cap, 0xa8) == 4, '0xa8 %d' % g(cap, 0xa8))
    chk.f('hd.root', bytes(cap.get_bytes(sl(0x260), 32)) == v['root'], 'the root at 0x260')
    ob = []
    ood_at(chk, 'hd.ood', ob)
    bb = []
    chk.run('hd.bus', lambda: bus_at(cap, sl(0x280), v['bus'], bb) or (
        None if g(cap, 0x280) == 4 else 'claims capacity %d' % g(cap, 0x280)))
    lb = []
    lay_at(chk, 'hd.layout', lb)
    pub_words(chk, 'hd.words')
    return ob, bb, lb


def root_at(chk, field='root'):
    """The root's copy at `0x260` (`DigestAtH`), its own field from `C6` to `C9` (`verify_stacked_opening` overwrites
    it)."""
    rt, v = bytes(chk.cap.get_bytes(sl(0x260), 32)), V()
    chk.f(field, rt == v['root'], 'the root at 0x260 %s, want %s' % (rt.hex()[:16], v['root'].hex()[:16]))


def md(chk):
    """`Md` (C6 to C10): returns the blocks of `Bk.toM` but the OOD point's, by name."""
    cap, v = chk.cap, V()
    B = {}
    fr(chk, 'md.fr')
    chk.f('md.slot', g(cap, 0xb0) == CUR['R0'][10], '0xb0')
    chk.f('md.alloc', g(cap, 0xe8) == CUR['alloc'] and g(cap, 0xf0) == CUR['alloc'] + 8, '0xe8, 0xf0')
    chk.f('md.ptrs', g(cap, 0x40) == g(cap, 0x2e8) and g(cap, 0x60) == g(cap, 0x2b8) and g(cap, 0x68) == g(cap, 0x300),
          '0x40, 0x60, 0x68')
    B['bA'] = []
    ann_buf(chk, 'md.ann', g(cap, 0x50), g(cap, 0x48), B['bA'])
    B['bR'] = []
    rows_buf(chk, 'md.rows', g(cap, 0x88), rows_of(v['ann']), B['bR'])
    chk.f('md.rate', g(cap, 0x90) == v['ann'][7][0], '0x90')
    B['bH'] = []
    halves_buf(chk, 'md.halves', g(cap, 0x58), g(cap, 0xa8), B['bH'])
    B['bB'] = []
    chk.run('md.busRest', lambda: bus_rest(cap, v['bus'], B['bB']))
    B['bX'] = []
    chk.run('md.xi', lambda: evec(cap, sl(0x2f8), xi_powers(), B['bX']))
    B['bE'] = []

    def evs():
        r = rows_at(cap, sl(0x310), v['evs'], B['bE'])
        if r:
            return r
        n = len(v['evs'])
        if g(cap, 0x30) != g(cap, 0x318) or g(cap, 0x38) != n or g(cap, 0xb8) != (g(cap, 0x318) + 48 * n) & M64:
            return '0x30, 0x38 or 0xb8'
    chk.run('md.evs', evs)
    B['bL'] = []
    lay_at(chk, 'md.layout', B['bL'])
    pub_words(chk, 'md.words')
    return B


def to_m(B, bO):
    return B['bA'] + B['bR'] + B['bL'] + B['bH'] + bO + B['bB'] + B['bX'] + B['bE']


def bases(chk):
    cap = chk.cap
    chk.f('bases', [g(cap, 0x438 + 8 * j) for j in range(6)] == GLOBAL_BASES, '0x438')


def pub_pt(chk, field, own):
    cap, v = chk.cap, V()
    n = v['m0p'][0]
    pp = [tuple(v['pc'])] + [(0, 0)] * (n - 1)
    chk.run(field, lambda: evec(cap, sl(0x340), pp, own) or (
        None if g(cap, 0x340) == n and g(cap, 0xc0) == g(cap, 0x348) else 'capacity or 0xc0'))


# ---- the cuts ----
def c1(chk):
    cap, x, R0 = chk.cap, chk.cap.x, CUR['R0']
    fr(chk)
    chk.f('bcReg', x[18] == R0[11], 's2')
    chk.f('slot', x[23] == R0[10], 's7')
    w = (x[24], x[22], x[20], x[19])
    want = (pw(3), pw(2), pw(1), pw(0))
    if mut('C1'):
        want = (pw(0), pw(1), pw(2), pw(3))
    chk.f('words', w == want, 's8 s6 s4 s3 %s' % ['%x' % a for a in w])
    chk.f('noFail', not CUR['R']['fails']['ns8'], 'nextScalarsFail 8')
    v = V()
    own = []
    if 'ann' in v:
        chk.run('result.some', lambda: evec(cap, sl(0x418), v['ann'], own) or (
            None if g(cap, 0x418) == 8 else 'capacity word %d' % g(cap, 0x418)) or tr_at(cap, v['t1']))
        heap(chk, own, 2, 0, 'result.some.heap')
    else:
        chk.f('result.none', g(cap, 0x418) == ERR, 'slot word %x' % g(cap, 0x418))
        heap(chk, [], 2, 0, 'result.none.heap')


def c2(chk):
    cap, x, R0, v = chk.cap, chk.cap.x, CUR['R0'], V()
    fr(chk)
    chk.f('model', 'ann' in v and ann_checks(v['ann']), 'the announced scalars')
    chk.f('noFail', not CUR['R']['fails']['ns8'], 'nextScalarsFail 8')
    chk.f('slot', x[23] == R0[10], 's7')
    chk.f('rate', x[19] == v['ann'][7][0], 's3')
    chk.f('alloc', x[25] == CUR['alloc'] and x[20] == CUR['alloc'] + 8, 's9, s4')
    bA, bR = [], []
    ann_buf(chk, 'ann', x[26], x[27], bA)
    rows = rows_of(v['ann'])
    if mut('C2'):
        rows = rows[1:] + rows[:1]
    rows_buf(chk, 'rows', x[24], rows, bR)
    pub_words(chk)
    chk.run('transcript', lambda: tr_at(cap, v['t1']))
    L = CUR['R']['stages'].get('built')
    if L is not None:
        bL = []
        chk.run('result.some', lambda: (None if g(cap, 0x418) != ERR else 'Err tag') or
                layout_at(cap, sl(0x418), L, bL))
        heap(chk, bA + bR + bL, 3, align_size(48), 'result.some.heap')
    else:
        chk.f('result.none', g(cap, 0x418) == ERR, 'slot word')
        heap(chk, bA + bR, 3, align_size(48), 'result.none.heap')


def c3(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    own = []
    bO, bB, bL = hd(chk, own)
    model_reached(chk, 'model', ('ann', 'root', 'ood', 'bus'), ('ns8', 'ns2', 'readOod', 'vbb'))
    chk.f('nC', x[10] == v['nC'] if 'nC' in v else x[10] == nc_of(), 'a0 %d' % x[10])
    chk.f('alloc', x[25] == CUR['alloc'], 's9')
    bH = []
    halves_buf(chk, 'halves', x[21], 4 if not mut('C3') else 5, bH)
    chk.run('transcript', lambda: tr_at(cap, v['t4']))
    heap(chk, own[:1] + own[1:] + bL + bH + bO + bB, 6, align_size(48))


def nc_of():
    from contracts.bus_b2 import N_CONSTRAINTS
    L = CUR['R']['stages']['built']
    return sum(N_CONSTRAINTS[tb[0]] if tb[0] < 6 else 0 for tb in L['tables'])


def c4(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    own = []
    bO, bB, bL = hd(chk, own)
    model_reached(chk, 'model', ('ann', 'root', 'ood', 'bus'), ('ns8', 'ns2', 'readOod', 'vbb'))
    chk.f('grindF', not CUR['R']['fails']['tsGrind'], 'grindFail')
    n = nc_of()
    chk.f('nC', x[22] == n and x[24] == n + 3, 's6 %d, s8 %d' % (x[22], x[24]))
    chk.f('alloc', x[25] == CUR['alloc'], 's9')
    bH = []
    halves_buf(chk, 'halves', x[21], x[8], bH)
    heap(chk, own + bL + bH + bO + bB, 6, align_size(48))
    ok_tag = M64 if not mut('C4') else 0
    if 'tg' in v:
        chk.run('result.some', lambda: (None if x[10] == ok_tag else 'a0 %x' % x[10]) or tr_at(cap, v['tg']))
    else:
        chk.f('result.none', x[10] != ok_tag, 'a0 the Ok tag')


def c5(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    own = []
    bO, bB, bL = hd(chk, own)
    model_reached(chk, 'model', ('ann', 'root', 'ood', 'bus', 'tg', 'xi', 'target'),
                  ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot'))
    chk.f('tsF', not CUR['R']['fails']['tsSumcheck'], 'TableSumcheckFail')
    chk.f('alloc', g(cap, 0xe8) == CUR['alloc'], '0xe8')
    bH = []
    halves_buf(chk, 'halves', x[21], x[8], bH)
    chk.f('totP', x[18] == g(cap, 0x2e8) and g(cap, 0x60) == g(cap, 0x2b8), 's2 = [0x2e8], [0x60] = [0x2b8]')
    bX = []
    chk.run('xi', lambda: evec(cap, sl(0x2f8), xi_powers(), bX) or (
        None if x[19] == g(cap, 0x300) and g(cap, 0x68) == g(cap, 0x300) else 's3 or 0x68'))
    base = own + bL + bH + bO + bB + bX
    if 'evs' in v:
        bE = []
        n = len(CUR['R']['stages']['built']['tables']) + (1 if mut('C5') else 0)
        chk.run('result.some', lambda: rows_at(cap, sl(0x418), v['evs'], bE) or (
            None if g(cap, 0x418) == n else 'capacity word %d, tables %d' % (g(cap, 0x418), n)) or
            tr_at(cap, v['t5']))
        heap(chk, base + bE, 8, align_size(48), 'result.some.heap')
    else:
        chk.f('result.none', g(cap, 0x418) == ERR, 'slot word')
        heap(chk, base, 8, align_size(48), 'result.none.heap')


def c6(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    t = CUR['t'] = CUR.get('c6', 0)
    CUR['c6'] = t + 1
    CUR['j'] = 0
    B = md(chk)
    root_at(chk)
    model_reached(chk, 'model', ('evs', 't5'), ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck'))
    chk.f('idx', t < 6 and x[16] == t and x[21] == (g(cap, 0x318) + 48 * t) & M64,
          't %d, a6 %d, s5 %#x' % (t, x[16], x[21]))
    chk.f('slotReg', x[23] == CUR['R0'][10], 's7')
    bases(chk)
    bO = []
    ood_at(chk, 'ood', bO)
    bus, evs = v['bus'], v['evs']
    bC = []
    want_cap = cap_t(bus, evs[:t]) + (1 if mut('C6') else 0)
    chk.run('claims', lambda: claims_at(cap, sl(0x328), bus['claims'] + table_claims(evs[:t]), bC) or (
        None if g(cap, 0x328) == want_cap else 'capacity %d, want %d' % (g(cap, 0x328), want_cap)))
    chk.run('transcript', lambda: tr_at(cap, v['t5']))
    heap(chk, to_m(B, bO) + bC, 8, oc_tables(bus, evs, t, 0))


def c7(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    t, j = CUR.get('t', 0), CUR.get('j', 0)
    CUR['j'] = j + 1
    B = md(chk)
    root_at(chk)
    model_reached(chk, 'model', ('evs', 't5'), ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck'))
    bus, evs = v['bus'], v['evs']
    pt, vs = evs[t] if t < len(evs) else ([], [])
    chk.f('idx', t < 6 and g(cap, 0xc0) == t and x[21] == (g(cap, 0x318) + 48 * t) & M64 and j < len(vs),
          't %d j %d, 0xc0 %d' % (t, j, g(cap, 0xc0)))
    bases(chk)
    bO = []
    ood_at(chk, 'ood', bO)
    bC = []
    ci = cap_in(t)
    chk.run('claims', lambda: claim_buf(cap, g(cap, 0x330), ci, bus['claims'] + table_claims(evs[:t]) +
                                        row_claims(t, j), bC) or (
        None if g(cap, 0x328) == ci else 'capacity word %d, capIn %d' % (g(cap, 0x328), ci)))
    n = len_t(bus, evs[:t]) + j
    val = tuple(vs[j]) if j < len(vs) else (0, 0)
    rg = dict(s8=x[24] == n, s3=x[19] == (g(cap, 0x330) + 48 * n + 24) & M64,
              s2=x[18] == GLOBAL_BASES[t] + j + (1 if mut('C7') else 0), s9=x[25] == len(vs) - j,
              s1=x[9] == (pk(cap, x[21] + 0x20) + 16 * j + 8) & M64, s4s7=(x[20], x[23]) == val)
    chk.f('rg', all(rg.values()), 'failing %s' % [k for k, ok in rg.items() if not ok])
    bN = buf_h(x[22], 16 * len(pt))
    chk.run('clone', lambda: (None if x[27] == len(pt) else 's11 %d' % x[27]) or elist(cap, x[22], pt) or (
        None if pt or x[22] == 8 else 's6 not 8 for an empty point'))
    chk.run('transcript', lambda: tr_at(cap, v['t5']))
    heap(chk, to_m(B, bO) + bC + bN, 8, oc_tables(bus, evs, t, j + 1))


def ct(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    B = md(chk)
    root_at(chk)
    model_reached(chk, 'model', ('evs', 't5'), ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck'))
    bO = []
    ood_at(chk, 'ood', bO)
    bus, evs = v['bus'], v['evs']
    bC = []
    want_cap = cap_t(bus, evs) + (1 if mut('CT') else 0)
    chk.run('claims', lambda: claims_at(cap, sl(0x328), bus['claims'] + table_claims(evs), bC) or (
        None if g(cap, 0x328) == want_cap else 'capacity %d, want %d' % (g(cap, 0x328), want_cap)))
    chk.f('slotReg', x[23] == CUR['R0'][10], 's7')
    chk.run('transcript', lambda: tr_at(cap, v['t5']))
    heap(chk, to_m(B, bO) + bC, 8, oc_tables(bus, evs, len(evs), 0))


def c8(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    n = CUR.get('c8', 0)
    CUR['c8'] = n + 1
    B = md(chk)
    root_at(chk)
    model_reached(chk, 'model', ('evs', 'pc', 'm0p', 'pcs', 't6'),
                  ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck', 'public'))
    chk.f('idx', n < 2, 'visit %d' % n)
    chk.f('slotReg', x[23] == CUR['R0'][10], 's7')
    bO = []
    ood_at(chk, 'ood', bO)
    bP = []
    pub_pt(chk, 'point.pubPt', bP)
    pc = tuple(v['pc'])
    regs = dict(s4=x[20] == g(cap, 0x348), s10=x[26] == v['m0p'][0], s8s11=(x[24], x[27]) == pc,
                s5=x[21] == g(cap, 0x58))
    chk.f('point.regs', all(regs.values()), 'failing %s' % [k for k, ok in regs.items() if not ok])
    zw = [g(cap, 0x418 + 8 * k) for k in range(10)]
    zwant = [n + 1, 2, 0, 1, n + 1, 2, pw(0), pw(2), pw(1), pw(3)]
    if mut('C8'):
        zwant[6], zwant[7] = zwant[7], zwant[6]
    chk.f('zip', zw == zwant, 'at 0x418..0x460 %s' % ['%x' % w for w in zw])
    it = [g(cap, 0x358 + 8 * k) for k in range(4)]
    chk.f('item', it == [1, n, pw(n), pw(n + 2)], 'at 0x358..0x370 %s' % ['%x' % w for w in it])
    bus, evs = v['bus'], v['evs']
    bQ = []
    want_cap = cap_to(cap_t(bus, evs), len_t(bus, evs) + n)
    chk.run('claims', lambda: claims_at(cap, sl(0x328), bus['claims'] + table_claims(evs) + v['pcs'][:n], bQ) or (
        None if g(cap, 0x328) == want_cap else 'capacity %d, want %d' % (g(cap, 0x328), want_cap)))
    chk.run('transcript', lambda: tr_at(cap, v['t6']))
    heap(chk, to_m(B, bO) + bQ + bP, 8, oc_pub(bus, evs, v['m0p'][0], n, n))


def c8x(chk):
    cap, v = chk.cap, V()
    B = md(chk)
    root_at(chk)
    model_reached(chk, 'model', ('evs', 'pc', 'm0p', 'pcs', 't6'),
                  ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck', 'public'))
    bO = []
    ood_at(chk, 'ood', bO)
    bP = []
    pub_pt(chk, 'point', bP)
    bus, evs = v['bus'], v['evs']
    bC = []
    want_cap = cap_to(cap_t(bus, evs), len_t(bus, evs) + 2) + (1 if mut('C8x') else 0)
    chk.run('claims', lambda: claims_at(cap, sl(0x328), bus['claims'] + table_claims(evs) + v['pcs'], bC) or (
        None if g(cap, 0x328) == want_cap else 'capacity %d, want %d' % (g(cap, 0x328), want_cap)))
    chk.run('transcript', lambda: tr_at(cap, v['t6']))
    chk.f('halvesReg', cap.x[21] == g(cap, 0x58), 's5 %#x, 0x58 %#x' % (cap.x[21], g(cap, 0x58)))
    heap(chk, to_m(B, bO) + bC + bP, 8, oc_pub(bus, evs, v['m0p'][0], 2, 2))


def slices(chk, field, x, ko, own, elems=True):
    cap = chk.cap
    sv = ko['inputs'][1]
    c = x[19]

    def f():
        if not (len(sv) <= c < 1 << 60):
            return 's3 %d, |slices| %d' % (c, len(sv))
        if elems:
            return elist(cap, x[22], sv)
    chk.run(field, f)
    own += buf_h(x[22], 16 * c) if c < 1 << 60 else []


def c9(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    B = md(chk)
    root_at(chk)
    model_reached(chk, 'model', ('ko', 'kS', 'kE', 't7'),
                  ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck', 'public', 'evalsShort',
                   'keccakRow', 'vk'))
    chk.f('ringF', not CUR['R']['fails']['ring'], 'grindFail 13')
    bO = []
    ood_at(chk, 'ood', bO)
    bP = []
    pub_pt(chk, 'point', bP)
    bus, evs, ko = v['bus'], v['evs'], v['ko']
    claims = bus['claims'] + table_claims(evs) + v['pcs'] + k_claims(ko)
    bC = []
    want_cap = cap_to(cap_t(bus, evs), len_t(bus, evs) + 2 + len(k_claims(ko)))
    chk.run('claims', lambda: claims_at(cap, sl(0x328), claims, bC) or (
        None if g(cap, 0x328) == want_cap else 'capacity %d, want %d' % (g(cap, 0x328), want_cap)))
    bK = []
    slices(chk, 'slices', x, ko, bK)
    kS = v['kS'] + (1 if mut('C9') else 0)
    chk.f('pos', x[23] == kS and x[24] == v['kE'], 's7 %d s8 %d, want %d %d' % (x[23], x[24], v['kS'], v['kE']))
    chk.f('rg', x[25] == CUR['alloc'] and x[26] == g(cap, 0x50) and x[27] == g(cap, 0x48), 's9 s10 s11')
    oc = oc_pub(bus, evs, v['m0p'][0], 2, 2 + len(k_claims(ko)))
    base = to_m(B, bO) + bC + bP + bK
    if 'rs' in v:
        rt, rw = v['rs']
        bW = []

        def f():
            if g(cap, 0x418 + 16) == ERR:
                return 'Err tag'
            if (g(cap, 0x418), g(cap, 0x420)) != tuple(rt):
                return 'the target'
            for o, es in ((0x428, rw[0]), (0x440, rw[1])):
                r = evec(cap, sl(o), [tuple(a) for a in es], bW)
                if r:
                    return 'RingWeightOwnsH: ' + r
            return tr_at(cap, v['t8'])
        chk.run('result.some', f)
        heap(chk, base + bW, 10, oc, 'result.some.heap')
    else:
        chk.f('result.none', g(cap, 0x418 + 16) == ERR, 'tag word')
        heap(chk, base, 10, oc, 'result.none.heap')


def c10(chk):
    cap, x, v = chk.cap, chk.cap.x, V()
    B = md(chk)
    model_reached(chk, 'model', ('rs', 't8', 'q'),
                  ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck', 'public', 'evalsShort',
                   'keccakRow', 'vk', 'ring'))
    chk.f('extF', not CUR['R']['fails']['extend'], 'ExtendClaimsFail')
    bP = []
    pub_pt(chk, 'point', bP)
    bC = []
    chk.run('claims', lambda: claims_at(cap, sl(0x328), v['claims'], bC))
    bK = []
    slices(chk, 'slices', x, v['ko'], bK, elems=False)
    ns = n_stack()
    want_cap = cap_to(cap_to(1, ns), ns + 1) + (1 if mut('C10') else 0)
    bS = []

    def stk():
        c, p, n = g(cap, 0x358), g(cap, 0x360), g(cap, 0x368)
        if n != len(v['scs']) or n > c or p + 80 * c >= 1 << 64:
            return 'header (%d, %d), want length %d' % (c, n, len(v['scs']))
        cs, bs = whir2.read_claims(cap, p, n)
        if cs != v['scs']:
            return 'the stack claims differ from stackClaimsOf'
        bS.extend(buf_h(p, 80 * c) + bs)
        if c != want_cap:
            return 'capacity %d, want %d' % (c, want_cap)
    chk.run('stk', stk)
    chk.f('pos', x[23] == v['kS'] and x[24] == v['kE'] and x[9] == M64, 's7 %d s8 %d s1 %x' % (x[23], x[24], x[9]))
    heap(chk, B['bA'] + B['bR'] + B['bL'] + B['bH'] + B['bB'] + B['bX'] + B['bE'] + bC + bP + bK + bS, 12, oc_open())
    if v.get('vso') == 'ok':
        chk.run('result.some', lambda: (None if x[10] == M64 else 'a0 %x' % x[10]) or tr_at(cap, v['t9']))
    else:
        chk.f('result.none', x[10] != M64 and not CUR['R']['fails']['vso'], 'a0 the Ok tag, or vsoFail')


def cok(chk):
    cap, R = chk.cap, CUR['R']
    fr(chk)
    a = CUR['R0'][10]
    s = R['summary']
    bS = []

    def model():
        if R['outcome'] != 'ok' or s is None:
            return 'verifyExecutionRust none'
        if R['fail']:
            return 'walkFail'
        if pk(cap, a) == ERR:
            return 'Err tag'
        rc, rp, rn = pk(cap, a), pk(cap, a + 8), pk(cap, a + 16)
        if rn != len(s['rows']) or rn > rc or [pk(cap, rp + 8 * k) for k in range(rn)] != s['rows']:
            return 'table_rows'
        bS.extend(buf_h(rp, 8 * rc))
        r = evec(cap, a + 24, [tuple(z) for z in s['bpoint']], bS)
        if r:
            return 'bytecode_point: ' + r
        lm = s['lm'] + (1 if mut('COk') else 0)
        if (pk(cap, a + 48), pk(cap, a + 56), pk(cap, a + 64), pk(cap, a + 72)) != (lm, s['rate']) + tuple(s['ks']):
            return 'log_memory, log_inv_rate or keccak_scalars'
    chk.run('model', model)
    chk.f('alloc', g(cap, 0xe8) == CUR['alloc'] and g(cap, 0xf0) == CUR['alloc'] + 8, '0xe8, 0xf0')
    bX, bT, bF, bQ, bH, bL, bA = [], [], [], [], [], [], []
    chk.run('xi', lambda: evec(cap, sl(0x2f8), None, bX) or (None if g(cap, 0x68) == g(cap, 0x300) else '0x68'))
    chk.run('totals', lambda: evec(cap, sl(0x2e0), None, bT) or (None if g(cap, 0x40) == g(cap, 0x2e8) else '0x40'))

    def forms():
        _, bs = RD.form_vecs(cap, sl(0x2c8))
        bF.extend(bs)
    chk.run('forms', forms)
    chk.run('busPt', lambda: evec(cap, sl(0x2b0), None, bQ) or (None if g(cap, 0x60) == g(cap, 0x2b8) else '0x60'))
    halves_buf(chk, 'halves', g(cap, 0x58), g(cap, 0xa8), bH)
    chk.run('layout', lambda: layout_at(cap, sl(0x4f0), None, bL))
    ann_buf(chk, 'ann', g(cap, 0x50), g(cap, 0x48), bA)
    heap(chk, bS + bX + bT + bF + bQ + bH + bL + bA, None, None)


# ---- the `Err` ladder's joins ----
def err_fin(chk, field='fin'):
    cap, R = chk.cap, CUR['R']
    fr(chk, field + '.fr')
    want = ERR - (1 if mut(chk.cut) and chk.cut == 'E511' else 0)
    chk.f(field + '.tag', pk(cap, CUR['R0'][10]) == want, 'slot word %x' % pk(cap, CUR['R0'][10]))
    chk.f(field + '.model', R['outcome'] == 'none' and not R['fail'], 'twin %s %s, walkFail %s' % (
        R['outcome'], R['err'], R['fail']))


def e522(chk):
    err_fin(chk)
    heap(chk, [], None, None)


def e511(chk):
    x = chk.cap.x
    err_fin(chk)
    bA = []
    ann_buf(chk, 'ann', x[26], x[27], bA)
    heap(chk, bA, None, None)


def e501(chk):
    x = chk.cap.x
    err_fin(chk)
    bA = []
    ann_buf(chk, 'ann', x[26], x[27], bA)
    bR = buf_h(x[24], 48)
    chk.f('rows', True)
    chk.f('alloc', x[25] == CUR['alloc'] and x[20] == CUR['alloc'] + 8 + (8 if mut('E501') else 0), 's9, s4')
    heap(chk, bA + bR, None, None)


def ladder(chk, upto, prefix=''):
    """`E498`'s, `E488`'s and `Eo`'s fields (`upto`), under `prefix`: returns the blocks named."""
    cap, x = chk.cap, chk.cap.x
    p = prefix
    err_fin(chk, p + 'fin')
    bA = []
    ann_buf(chk, p + 'ann', x[26], x[27], bA)
    bR = buf_h(x[24], 48) if upto != 'Eo' else []    # `Eo` names no `table_rows`: `E477` (`s8`), `E437` (`0x88`)
    if upto != 'Eo':
        chk.f(p + 'rows', True)
    bL = []
    lay_at(chk, p + 'layout', bL, None)
    own = bA + bR + bL
    if upto in ('E488', 'Eo'):
        bH = []
        halves_buf(chk, p + 'halves', x[21], x[8], bH)
        own += bH
    d = 8 if mut(chk.cut) and chk.cut == 'E498' else 0
    chk.f(p + 'alloc', x[25] == CUR['alloc'] + d and x[20] == CUR['alloc'] + 8, 's9 %#x, s4 %#x' % (x[25], x[20]))
    if upto == 'Eo':
        c = g(cap, 0xa0)
        chk.f(p + 'ood', c < 1 << 60, 'capacity %d' % c)
        own += buf_h(g(cap, 0x98), 16 * c) if c < 1 << 60 else []
    return own


def e498(chk):
    heap(chk, ladder(chk, 'E498'), None, None)


def e488(chk):
    if mut('E488'):
        chk.cap.x[8] += 1
        try:
            own = ladder(chk, 'E488')
        finally:
            chk.cap.x[8] -= 1
    else:
        own = ladder(chk, 'E488')
    heap(chk, own, None, None)


def e477(chk):
    own = ladder(chk, 'Eo', 'e.') + buf_h(chk.cap.x[24], 48)
    chk.f('rows', True)
    if mut('E477'):
        own = own[:-1]
    heap(chk, own, None, None)


def e479(chk):
    cap, x = chk.cap, chk.cap.x
    own = ladder(chk, 'Eo', 'e.e.') + buf_h(x[24], 48)
    chk.f('e.rows', True)
    heap(chk, own, None, None, 'e.heap')
    chk.f('cap', x[13] == g(cap, 0xa0) + (1 if mut('E479') else 0) and x[13] != 0, 'a3 %d' % x[13])


def e437(chk):
    cap = chk.cap
    own = ladder(chk, 'Eo', 'e.') + buf_h(g(cap, 0x88), 48)
    chk.f('rows', True)
    bB = []
    chk.run('bus', lambda: bus_at(cap, sl(0x280 + (8 if mut('E437') else 0)), None, bB))
    heap(chk, own + bB, None, None)


def late(chk):
    cap = chk.cap
    B = {}
    err_fin(chk, 'late.fin')
    chk.f('late.alloc', g(cap, 0xe8) == CUR['alloc'] and g(cap, 0xf0) == CUR['alloc'] + 8, '0xe8, 0xf0')
    chk.f('late.ptrs', g(cap, 0x40) == g(cap, 0x2e8) and g(cap, 0x60) == g(cap, 0x2b8) and
          g(cap, 0x68) == g(cap, 0x300), '0x40, 0x60, 0x68')
    B['bA'] = []
    ann_buf(chk, 'late.ann', g(cap, 0x50), g(cap, 0x48), B['bA'])
    B['bR'] = buf_h(g(cap, 0x88), 48)
    chk.f('late.rows', True)
    B['bH'] = []
    halves_buf(chk, 'late.halves', g(cap, 0x58), g(cap, 0xa8), B['bH'])
    B['bL'] = []
    lay_at(chk, 'late.layout', B['bL'], None)
    B['bB'] = []
    chk.run('late.busRest', lambda: bus_rest(cap, None, B['bB']))
    B['bX'] = []
    chk.run('late.xi', lambda: evec(cap, sl(0x2f8), None, B['bX']))
    B['bE'] = []
    chk.run('late.evs', lambda: rows_at(cap, sl(0x310), None, B['bE']))
    B['bC'] = []
    chk.run('late.claims', lambda: claims_at(cap, sl(0x328), None, B['bC']))
    return B


def ood_or(chk, field):
    cap, x = chk.cap, chk.cap.x
    c = g(cap, 0xa0)
    if x[18] == 1:
        chk.f(field, c < 1 << 60, 'capacity %d' % c)
        return buf_h(g(cap, 0x98), 16 * c) if c < 1 << 60 else []
    chk.f(field, x[18] == 0, 's2 %d' % x[18])
    return []


def point_any(chk, field):
    cap = chk.cap
    c = g(cap, 0x340)
    chk.f(field, c < 1 << 60, 'capacity %d' % c)
    return buf_h(g(cap, 0xc0), 16 * c) if c < 1 << 60 else []


def late_regs(chk):
    cap, x = chk.cap, chk.cap.x
    rg = dict(s4=x[20] == CUR['alloc'] + 8, s9=x[25] == CUR['alloc'], s5=x[21] == g(cap, 0x58),
              s8=x[24] == g(cap, 0x88), s10=x[26] == g(cap, 0x50), s11=x[27] == g(cap, 0x48),
              s0=x[8] == sl(0x2c8) + (8 if mut(chk.cut) and chk.cut == 'E1068' else 0))
    chk.f('rg', all(rg.values()), 'failing %s' % [k for k, ok in rg.items() if not ok])


def e1079(chk):
    B = late(chk)
    late_regs(chk)
    bO = ood_or(chk, 'ood')
    if mut('E1079'):
        bO = []
    heap(chk, to_m(B, bO) + B['bC'], None, None)


def e1068(chk):
    B = late(chk)
    late_regs(chk)
    bO = ood_or(chk, 'ood')
    bP = point_any(chk, 'point')
    heap(chk, to_m(B, bO) + B['bC'] + bP, None, None)


def e1053(chk):
    cap, x = chk.cap, chk.cap.x
    B = late(chk)
    c = g(cap, 0xa0)
    chk.f('ood', c < 1 << 60, 'capacity %d' % c)
    bO = buf_h(g(cap, 0x98), 16 * c) if c < 1 << 60 else []
    bP = point_any(chk, 'point')
    sc = x[19]
    chk.f('slices', sc < 1 << 60, 's3 %d' % sc)
    bK = buf_h(x[22], 16 * sc) if sc < 1 << 60 else []
    chk.f('alloc', x[25] == CUR['alloc'] + (8 if mut('E1053') else 0), 's9')
    chk.f('annRegs', x[26] == g(cap, 0x50) and x[27] == g(cap, 0x48), 's10, s11')
    heap(chk, to_m(B, bO) + B['bC'] + bP + bK, None, None)


# ---- the entry and the table ----
def entry(cap):
    """Label 0: the call's entry state, and the first run's twin."""
    CUR.clear()
    f = cap.stack[-1]
    wc = None
    for cc in f.cons or []:
        if cc.con.name == 'WalkC':
            wc = cc
    words = input_words(cap)
    key = hashlib.sha1(b''.join(w.to_bytes(8, 'little') for w in words)).hexdigest() if words else None
    hit = RCACHE.get(key)
    CUR.update(R0=list(cap.x), live0=dict(cap.live), tau0=cap.hi, pre_ok=wc is not None and wc.pre_fail is None,
               alloc=ALLOC, label=LABEL[0])
    if hit is None or not CUR['pre_ok']:
        CUR['off'] = True
        return None
    CUR['ent'], CUR['R'] = hit
    CUR['off'] = False
    from contracts.walk import decode
    dec = decode(words)
    CUR['new'] = bcmodel.new_rust(dec[0])
    return None


LABEL = ['?']   # the input's label, set by the driver


def wrap(name, body):
    def pred(cap):
        if CUR.get('off', True):
            return None
        if name.startswith('E') and CUR['R']['outcome'] == 'ok':
            SKIPS[name] += 1    # the Ok path through the epilogue is inside `COk`'s part, not the join's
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


TABLE = [('C1', 151, c1), ('C2', 215, c2), ('C3', 301, c3), ('C4', 432, c4), ('C5', 586, c5), ('C6', 639, c6),
         ('C7', 662, c7), ('CT', 709, ct), ('C8', 756, c8), ('C8x', 840, c8x), ('C9', 908, c9), ('C10', 998, c10),
         ('COk', 1197, cok), ('E522', 522, e522), ('E511', 511, e511), ('E501', 501, e501), ('E498', 498, e498),
         ('E488', 488, e488), ('E477', 477, e477), ('E479', 479, e479), ('E437', 437, e437),
         ('E1053', 1053, e1053), ('E1068', 1068, e1068), ('E1079', 1079, e1079)]
CUTS = {'walk-entry': (WALK, L(0), entry)}
CUTS.update({'walk-' + n: (WALK, L(lab), wrap(n, fn)) for n, lab, fn in TABLE})
ALL_CUTS = ['walk-entry'] + ['walk-' + n for n, _, _ in TABLE]
