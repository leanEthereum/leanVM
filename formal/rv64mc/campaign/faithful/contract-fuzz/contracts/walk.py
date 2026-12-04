# Track E's `WalkC` (`Rv64mcFaithful/ProofF/Walk/Defs.lean`, `Walk/Stages.lean`, `Walk/Budget.lean`,
# `Walk/Obligations/*.lean`): `verifier::walk(slot, &Bytecode, &[u8; 32], &Proof, checked)` against a Python twin of
# `Model.walkBodyRust` run from `walkT0`, stage by stage as `Stages.lean` names them (`stA` to `stE`).
#
# The twin chains the existing ports of the callees' Models from the transcript `walkT0` builds (`SpongeRust.new` of
# the bytecode's IV and the public input): `next_scalars` (`t2b`), `read_ood` (`whir2.ReadOodC`'s), the bus
# (`vbb_model.run`), the table phase's grind, sample, powers, `dot` and `table_sumcheck`'s transcript part (`sumcheck`
# and the rows' `next_scalars`, `t2b`), the public input's claims, `verify_keccak` (`k3.vk_ref`), `ring_switch`
# (`t3rs.ring_switch_ref`), the stack claims (`onStackRust`, `field_f3b.stack_point`), `verify_stacked_opening`
# (`whir2.vso_ref`) and `finish`. Two values come from the image, each checked by its own contract: the layout
# `build_layout` returns (`BuildLayoutC`, against the Model through Lean) and `table_sumcheck`'s terminal verdict
# (`termsRust = claim`; `TableSumcheckC` checks its rows' structure, the twin checks its rows' values). At every direct
# callee's entry the image's transcript (and the callee's arguments) must be the twin's (`chain`): the run's
# intermediate states are the Model's.
#
# From the twin: the post's side (`Model.verifyExecutionRust`'s `some` or `none`), the `Summary`, `walkFail` (every
# disjunct, in program order, `fails`), `walkCosts` and `walkP` (`seqP`), and the obligations' twins
# (`Walk/Obligations`, `Walk/Budget.lean`'s owed propositions) on every stage reached. `pre` checks every conjunct of
# `WalkPre`; `post` `WalkPost` by case; the capture checks the heap post (`bufs`, drift `walkD`, peak `walkP`); `stop`
# is the exact `a0 = 2 ∧ (¬ Room τ walkP ∨ walkFail)`.
#
# `MUT` (`MUTATIONS`): the negative controls. `--mutate walk-inject` runs, at every return of `walk`, the twin again on
# constructed Model states (a ground challenge before a stage, a layout or an evaluation edited), one per reachable
# disjunct of `walkFail`, and fails where `walkFail` does not hold or names another disjunct (check c).
# Standard library only.
import copy, collections
from llff import align_size
import bcmodel
from f1model import emul, eadd, ONE, ZERO
from contracts.common import Contract, BOT, TOP, INPUT, MUT, room, stop_abort, MIN_SIZE
from contracts import t2, t2b, k3, t3rs, whir2, vbb_model as VM, vbb_read as RD
from contracts import build_layout as BL
from contracts.bus_b2 import TABLE_WIDTHS, N_CONSTRAINTS
from contracts.bus_b2_cuts import vbb_p
from contracts.field_f3b import stack_point

M64 = (1 << 64) - 1
WALK = 'Verifier.Walk'
SLOT, BYTECODE, DIGEST, PROOF, TRANSCRIPT = 80, 64, 32, 48, 360
ERR_TAG, ERR_VARIANTS = M64, 31
KECCAK_OUT, STATE_LANES, OP_KECCAK, QKECCAK = 40, 25, 5, 4
GLOBAL_BASES = [5, 18, 31, 38, 52, 66]          # `globalColumnBasesRust`
COLUMN_CLAIM, STACK_CLAIM, E_BYTES, OPTION_E, VEC_E_VEC_E = 48, 80, 16, 24, 48
BUILD_LAYOUT_P = 1 << 22                        # `buildLayoutP`
VERIFY_BOUND = 64 * 2 ** 20                     # `verifyBound`
# `Walk/Budget.lean`'s allowances
ALLOW = dict(own=2 ** 19, small=2 ** 12, vbb=14000000, ts=14000000, vk=12000000, ring=2 ** 20, extend=2000000,
             vso=2 ** 24)
MUTATIONS = {
    'walk-post-swap': 'the post read on the other side of verifyExecutionRust: every call fails the post',
    'walk-errtag-off1': 'the Err tag expected one lower (2^64 - 2): every Err return fails',
    'walk-summary-off8': 'SummaryAtH\'s log_memory read 8 bytes further (at log_inv_rate): Ok returns fail',
    'walk-P-novso': 'walkP without its last entry (verify_stacked_opening): the peak check',
    'walk-D-low': 'walkD 64 bytes: the drift check (the summary\'s buffers end above it)',
    'walk-fail-drop-public': 'walkFail without publicFail: the constructed state of check c (walk-inject) fails',
    'walk-fail-drop-ring': 'walkFail without grindFail 13: the constructed state of check c (walk-inject) fails',
    'walk-inject': 'not a mutation: the constructed walkFail states of check c, at every return of walk',
    'main-flip': 'MainPostC\'s verdict read flipped: every return of main fails',
    'main-iff-oneway': 'MainPostC\'s iff weakened to a0 = 0 -> MainAcc: fuzz_walk.py\'s reject although MainAcc',
    'main-stop-nobound': 'WalkStopAt without verifyBound < walkP: fuzz_walk.py\'s bound case',
    'main-stop-nofail': 'WalkStopAt without walkFail: fuzz_walk.py\'s walkFail case',
}
STATS = collections.Counter()   # per process: sides, Err codes, obligations, ratios (read by the driver)
RATIOS = {}                     # name -> max observed / bound
CEX = []                        # obligation counterexamples
LAST = []                       # every twin computed in this process, `(ent, R)` (read by `fuzz_walk_cuts.py`)


def alloc_p(n):
    return 0 if n == 0 else align_size(n)


def collect_p(n):
    return t2.collect_p(n)


def sumcheck_p(count, rounds):
    """`sumcheckP` (`Shared/Contracts/Sumcheck.lean`)."""
    return 0 if rounds == 0 else alloc_p(16 * rounds) + collect_p(count - 1) + align_size(32) + alloc_p(16 * count)


def cap_to(c, n):
    while n > c:
        c = max(2 * c, 4)
    return c


def grows_p(sz, c, n):
    t = 0
    while n > c:
        c = max(2 * c, 4)
        t += align_size(sz * c)
    return t


def seq_p(cs):
    """`seqP`: each call's peak above the top it starts at, its drift live under the later calls."""
    p = 0
    for pk, d in reversed(cs):
        p = max(pk, d + p)
    return p


def reserve_b(sz, cap, ln, add):
    return 0 if ln + add <= cap else align_size(sz * max(2 * cap, ln + add, 4))


def pushes_b(sz, n, cap, ln):
    t = 0
    for _ in range(n):
        if ln < cap:
            ln += 1
        else:
            t += align_size(sz * max(2 * cap, 4))
            cap = max(2 * cap, 4)
            ln += 1
    return t


def table_claims_b(evs, cap, ln):
    t = 0
    for pt, vs in evs:
        t += reserve_b(COLUMN_CLAIM, cap, ln, len(vs)) + len(vs) * alloc_p(E_BYTES * len(pt))
        cap = cap if ln + len(vs) <= cap else max(2 * cap, ln + len(vs), 4)
        ln += len(vs)
    return t


def table_claims_cap(evs, cap, ln):
    for _, vs in evs:
        cap = cap if ln + len(vs) <= cap else max(2 * cap, ln + len(vs), 4)
        ln += len(vs)
    return cap


def claims_b(bus_claims, evs):
    """`claimsB`."""
    n1 = len(bus_claims) + sum(len(vs) for _, vs in evs)
    return (table_claims_b(evs, 4, len(bus_claims)) +
            pushes_b(COLUMN_CLAIM, 3, table_claims_cap(evs, 4, len(bus_claims)), n1))


def max_height(hs):
    return max(hs, default=0)


def table_sumcheck_p(ops, heights, forms):
    """`tableSumcheckP`."""
    n = max_height(heights)
    return (alloc_p(OPTION_E * n) + sumcheck_p(4, n) + alloc_p(E_BYTES * n) + alloc_p(E_BYTES * len(ops)) +
            alloc_p(VEC_E_VEC_E * len(ops)) +
            sum(alloc_p(E_BYTES * h) + collect_p(TABLE_WIDTHS[o] if o < 6 else 0) for o, h in zip(ops, heights)) +
            sum((align_size(2 * E_BYTES) if o == 4 else 0) + alloc_p(E_BYTES * len(f)) for o, f in zip(ops, forms)))


def ring_switch_d():
    return align_size(E_BYTES * 16) + align_size(E_BYTES * 64)


def extend_p(pls, stack_log, claims, cap, ln):
    """`extendP l claims cap len`."""
    on = [c for c in claims if c[0] < len(pls) and pls[c[0]] is not None]
    cost = sum(alloc_p(16 * max(stack_log - pls[c[0]][0], 0)) + alloc_p(16 * (len(c[1]) + max(stack_log - pls[c[0]][0], 0)))
               for c in on)
    return grows_p(STACK_CLAIM, cap, ln + len(on)) + cost


def grind_fail(bits, t):
    """`grindFail bits t`: a nonzero grind, a nonce left, a ground challenge waiting."""
    return bits != 0 and t['off'] < t['len'] and t['sponge']['ground'] is not None


def powers_m(b, n):
    out, acc = [], ONE
    for _ in range(n):
        out.append(acc)
        acc = emul(acc, b)
    return out


def dot_r(xs, ys):
    if len(xs) != len(ys):
        return None
    acc = ZERO
    for x, y in zip(xs, ys):
        acc = eadd(acc, emul(x, y))
    return acc


def le_words(bs):
    return [int.from_bytes(bytes(bs[8 * i:8 * i + 8]), 'little') for i in range(4)]


def sponge_new(iv, pi):
    """`SpongeRust.new iv pi`."""
    lanes = [0] * 25
    lanes[0:4] = le_words(iv)
    lanes[4:8] = le_words(pi)
    return {'state': bcmodel.keccak_f(lanes), 'pending': [(0, 0, 0)] * 4, 'n': 0, 'ground': None}


def to_T(t, stream):
    T = VM.T()
    s = t['sponge']
    T.state, T.n, T.ground = list(s['state']), s['n'], s['ground']
    T.pending = [((p[0], p[1]), p[2]) for p in s['pending']]
    T.stream, T.off, T.checked = stream, t['off'], bool(t['checked'] & 1)
    return T


def from_key(t, key):
    st, pend, n, g, off, ch = key
    t = dict(t)
    t['sponge'] = {'state': list(st), 'pending': [(v[0], v[1], tag) for v, tag in pend] + [(0, 0, 0)] * (4 - n),
                   'n': n, 'ground': g}
    t['off'] = off
    return t


def tr_diff(got, want):
    """`TranscriptAtH`'s value: the sponge (lanes, waiting values, count, ground), the cursors, `checked`."""
    for k in ('proof', 'off', 'opening'):
        if got[k] != want[k]:
            return k
    if (got['checked'] & 1) != (want['checked'] & 1):
        return 'checked'
    a, b = got['sponge'], want['sponge']
    if a['state'] != b['state'] or a['n'] != b['n'] or a['ground'] != b['ground']:
        return 'sponge'
    if [tuple(p) for p in a['pending'][:a['n']]] != [tuple(p) for p in b['pending'][:b['n']]]:
        return 'sponge pending'
    return None


def vk_on(e, t, ls, depth, inst, output):
    """`k3.vk_ref` from the transcript value `t` (it reads the transcript through `read_transcript`)."""
    orig = k3.read_transcript
    k3.read_transcript = lambda _e, _a: t
    try:
        return k3.vk_ref(e, 0, ls, depth, inst, output)
    finally:
        k3.read_transcript = orig


def terms_fail(ops, rows, forms, fps):
    """`termsFail`: a `JUMP` row too short for its constraints, a form reading past its row, a form count off."""
    for (o, row), fs in zip(zip(ops, rows), forms):
        if o == 4 and len(row[1]) <= 13:
            return True
        if any(len(row[1]) <= i for f in fs for m, _ in f for i in m):
            return True
        if len(fps) != len(fs):
            return True
    return False


# ---- decoding the input (`decodeInput`), for `WalkPre`'s `BytecodeAtH`, `DigestAtH`, `ProofAtH` ----
def decode(words):
    i = [0]

    def take(n):
        if n > len(words) - i[0]:
            raise ValueError
        i[0] += n
        return words[i[0] - n:i[0]]
    try:
        nb, = take(1)
        bc = take(nb)
        pi = take(4)
        ns, = take(1)
        st = take(2 * ns)
        phases = []
        nph, = take(1)
        for _ in range(nph):
            paths = []
            npa, = take(1)
            for _ in range(npa):
                idx, = take(1)
                nl, = take(1)
                leaf = take(nl)
                h, = take(1)
                sib = take(4 * h)
                paths.append((idx, leaf, sib))
            phases.append(paths)
    except ValueError:
        return None
    if i[0] != len(words):
        return None
    return bc, pi, [(st[2 * k], st[2 * k + 1]) for k in range(ns)], phases


def input_words(cap):
    """The words `main` was loaded with (its frame's `a0`, the words at `INPUT`)."""
    for f in cap.stack:
        if cap.mods[f.fi] == 'Main':
            n = f.regs[10]
            return [cap.peek(INPUT + 8 * k) for k in range(min(n, 1 << 24))]
    return None


def stream_of(e, q):
    cap, ptr, ln = e.peek(q), e.peek(q + 8), e.peek(q + 16)
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(min(ln, 1 << 22))]


# ---- the twin ----
class NoneM(Exception):
    """The Model's `none` at a stage (the Rust's `Err`, or a panic: `fails` says which)."""


class Incomplete(Exception):
    """A value the twin takes from the image was not produced (the run stopped first)."""


class Chain:
    """The image's direct calls of `walk`, in order, per module: `(regs, transcript at entry, extra)`."""

    def __init__(self, recs):
        self.q = collections.defaultdict(collections.deque)
        for r in recs:
            self.q[r['mod']].append(r)
        self.bad = []
        self.n = 0

    def take(self, mod, t=None, what=''):
        if not self.q[mod]:
            return None
        r = self.q[mod].popleft()
        if t is not None and r.get('t') is not None:
            self.n += 1
            d = tr_diff(r['t'], t)
            if d:
                self.bad.append('%s%s: transcript %s differs' % (mod.split('.')[-1], what, d))
        return r


NS, BLM, ROOD, VBB, GRIND, SAMPLE, POWERS, DOT, TS, MLEK, VK, RS, EXT, VSO = (
    'Verifier.Transcript.Transcript.NextScalars', 'Verifier.Layout.BuildLayout', 'Verifier.ReadOod',
    'Verifier.Bus.VerifyBusBalance', 'Verifier.Transcript.Transcript.GrindCheck',
    'Verifier.Transcript.Transcript.Sample', 'Verifier.Field.Powers', 'Verifier.Multilinear.Dot',
    'Verifier.Bus.TableSumcheck', 'Verifier.Multilinear.MultilinearEvalK', 'Verifier.Keccak.VerifyKeccak',
    'Verifier.RingSwitch.RingSwitch', 'Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45',
    'Verifier.VerifyStackedOpening')
OWN_ALLOCS = ('LinkedListAllocator.Hole.HoleList.AllocateFirstFit', 'Alloc.Boxed.BoxNewUninit',
              'Alloc.RawVec.RawVecColumnClaim.GrowOne', 'Alloc.RawVec.RawVecGluedClaim.GrowOne',
              'Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal',
              'Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal', 'Alloc.Vec.VecE.AsClone.Clone')
# the transcript's register at each callee's entry (`table_sumcheck`'s is its fourth stack word)
TR_REG = {NS: 11, ROOD: 11, VBB: 12, GRIND: 10, SAMPLE: 10, VK: 11, RS: 14, VSO: 10}
DISJUNCTS = ('ns8', 'ns2', 'readOod', 'vbb', 'tsGrind', 'tsDot', 'tsSumcheck', 'public', 'evalsShort', 'keccakRow',
             'vk', 'ring', 'extend', 'vso')


def twin(e, ent, recs, inject=None):
    """`Model.walkBodyRust bc pi` from `walkT0`, then `finish`: a record with `outcome` `ok`, `none` or `incomplete`,
    the `Summary`, `fails` (each `walkFail` disjunct), `costs` (`walkCosts`), `P` (`walkP`), the stages and `chain`
    (where the image's state at a callee's entry is not the twin's)."""
    inj = inject or {}
    ch = Chain(recs)
    R = dict(fails={d: False for d in DISJUNCTS}, outcome=None, err=None, chain=ch.bad, stages={}, summary=None)
    S = R['stages']
    MV = S['V'] = {}   # the Model's values and transcripts in program order (`Walk/Cut.lean`'s `V`), for the cuts
    stream = ent['stream']
    t = {'proof': ent['q'], 'cap': ent['scap'], 'ptr': ent['sptr'], 'len': len(stream), 'off': 0, 'opening': 0,
         'checked': 1, 'sponge': sponge_new(ent['iv'], ent['pi'])}

    def ground(name, t):
        if inj.get('ground') == name:
            t['sponge']['ground'] = (0x1234, 0x5678)

    def ns(t, n, key, what):
        try:
            return t2b.next_scalars(e, t, n)
        except t2b.Err:
            raise NoneM(what + ': StreamExhausted')
        except t2.Panic:
            R['fails'][key] = True
            raise NoneM(what + ': panic')

    try:
        # step 1 (`announcedRust`)
        ground('ns8', t)
        ch.take(NS, t, '(8)')
        ann = ns(t, 8, 'ns8', 'announced')
        MV['ann'], MV['t1'] = list(ann), copy.deepcopy(t)
        if not all(v[1] == 0 for v in ann):
            raise NoneM('AnnouncedHighLimb')
        lm, rows, rate = ann[0][0], [v[0] for v in ann[1:7]], ann[7][0]
        if not 1 <= rate <= 4:
            raise NoneM('PcsInverseRate')
        r = ch.take(BLM)
        if r is None or 'layout' not in r:
            if BL.model_none(ent['len'], lm, rows):
                raise NoneM('build_layout guards')
            raise Incomplete('build_layout did not return')
        if (r['regs'][12], r['rows']) != (lm, rows):
            ch.bad.append('build_layout arguments differ')
        if r['layout'] is None:
            raise NoneM('build_layout Err')
        L = copy.deepcopy(r['layout'])
        if inj.get('m0zero') and L['pls'] and L['pls'][0] is not None:
            L['pls'][0] = (0, L['pls'][0][1])
        if inj.get('pls_trunc'):
            L['pls'] = L['pls'][:inj['pls_trunc']]
        lw = L['words']
        stack_log, ls, depth = lw[2], lw[3], lw[4]
        ops = [tb[0] for tb in L['tables']]
        S['built'] = L
        if not 16 <= stack_log <= 30:
            raise NoneM('CommittedSize (stack_log)')
        S['A'] = dict(lm=lm, rows=rows, rate=rate)
        # step 2: the root and the OOD sample
        ground('ns2', t)
        ch.take(NS, t, '(2)')
        halves = ns(t, 2, 'ns2', 'root')
        root = whir2.halves_digest(halves[0], halves[1])
        MV['root'], MV['t2'] = root, copy.deepcopy(t)
        ground('readOod', t)
        ch.take(ROOD, t)
        try:
            k = t2b.grind_ref(e, t, 15)
            if k == 'err':
                raise NoneM('read_ood grind')
            z = [t2.sample(t['sponge']) for _ in range(stack_log)]
            k, v = t2.next_scalar_ref(e, t)
            if k == 'err':
                raise NoneM('read_ood value')
            t['off'] += 1
        except t2.Panic:
            R['fails']['readOod'] = True
            raise NoneM('read_ood panic')
        ood = (z, v)
        MV['ood'], MV['t3'] = ood, copy.deepcopy(t)
        # step 3: the bus
        ground('vbb', t)
        r = ch.take(VBB, t)
        if r is None or 'lo' not in r:
            raise Incomplete('verify_bus_balance not entered')
        lo, bcv = r['lo'], r['bc']
        S['lo'], S['bcv'] = lo, bcv
        V = VM.run(lo, bcv, to_T(t, stream))
        if V.fail is not None:
            if V.fail[0] == 'panic':
                R['fails']['vbb'] = True
            raise NoneM('verify_bus_balance %s %s' % V.fail)
        t = from_key(t, V.t_out)
        bus = dict(claims=[(c, list(pt), v) for c, pt, v in V.claims], bpoint=list(V.bpoint), point=list(V.point),
                   forms=V.forms, totals=list(V.totals))
        if inj.get('totals_short'):
            bus['totals'] = bus['totals'][:2]
        S['B'] = dict(bus=bus)
        MV['bus'], MV['t4'] = bus, copy.deepcopy(t)
        # step 4: the table phase
        nC = sum(N_CONSTRAINTS[o] if o < 6 else 0 for o in ops)
        bits = t2b.grinding_bits(nC + 3 - 1)
        ground('tsGrind', t)
        r = ch.take(GRIND, t)
        if r is not None and r['regs'][11] != bits:
            ch.bad.append('grind_check bits %d, twin %d' % (r['regs'][11], bits))
        if grind_fail(bits, t):
            R['fails']['tsGrind'] = True
            raise NoneM('table grind panic')
        if t2b.grind_ref(e, t, bits) == 'err':
            raise NoneM('table grind')
        MV['tg'] = copy.deepcopy(t)
        ch.take(SAMPLE, t, '(xi)')
        xi = t2.sample(t['sponge'])
        xp = powers_m(xi, nC + 3)
        fps = xp[nC:]
        target = dot_r(fps, bus['totals'])
        MV['xi'], MV['tx'], MV['xp'], MV['nC'], MV['target'] = xi, copy.deepcopy(t), xp, nC, target
        if target is None:
            R['fails']['tsDot'] = True
            raise NoneM('dot panic')
        heights = L['heights']
        n = max_height(heights)
        ground('tsSumcheck', t)
        r = ch.take(TS, t)
        k, pt, claim = t2b.sumcheck_ref(e, t, target, 4, [None] * n)
        if k == 'panic':
            R['fails']['tsSumcheck'] = True
            raise NoneM('table sumcheck panic')
        if k == 'err':
            raise NoneM('table sumcheck')
        point = list(reversed(pt))
        evs = []
        for o, h in zip(ops, heights):
            vals = ns(t, TABLE_WIDTHS[o] if o < 6 else 0, 'tsSumcheck', 'table row')
            evs.append((point[:h], vals))
        forms = bus['forms']
        if inj.get('forms_bad'):
            forms = copy.deepcopy(forms)
            forms[0][0] = forms[0][0] + [([1 << 20], ONE)]
        if terms_fail(ops, evs, forms, fps):
            R['fails']['tsSumcheck'] = True
            raise NoneM('table terms panic')
        if r is None or 'ts_err' not in r:
            raise Incomplete('table_sumcheck did not return')
        if r['ts_err']:
            raise NoneM('table terminal (image Err)')
        if r['rows'] != evs:
            ch.bad.append('table_sumcheck rows differ from the twin\'s')
        if inj.get('evs_short'):
            evs = evs[:5]
        if inj.get('row_short') and len(evs) > OP_KECCAK:
            evs[OP_KECCAK] = (evs[OP_KECCAK][0], evs[OP_KECCAK][1][:KECCAK_OUT + 10])
        S['C'] = dict(evs=evs)
        MV['evs'], MV['t5'] = evs, copy.deepcopy(t)
        # step 5: the public input
        ch.take(SAMPLE, t, '(public)')
        chal = t2.sample(t['sponge'])
        pls = L['pls']
        m0 = pls[0] if pls else None
        if m0 is None:
            raise NoneM('CommittedSize (MEMORY_0)')
        if m0[0] == 0:
            R['fails']['public'] = True
            raise NoneM('public_point[0] panic')
        pp = [chal] + [ZERO] * (m0[0] - 1)
        w = le_words(ent['pi'])
        low = eadd((w[0], 0), emul(eadd((w[0], 0), (w[2], 0)), chal))
        high = eadd((w[1], 0), emul(eadd((w[1], 0), (w[3], 0)), chal))
        pcs = [(0, pp, low), (1, pp, high)]
        MV['pc'], MV['m0p'], MV['pcs'], MV['t6'] = chal, m0, pcs, copy.deepcopy(t)
        # step 6: KECCAK
        if len(evs) <= OP_KECCAK:
            R['fails']['evalsShort'] = True
            raise NoneM('evaluations[OP_KECCAK] panic')
        kpt, kvals = evs[OP_KECCAK]
        if len(kvals) < KECCAK_OUT + STATE_LANES:
            R['fails']['keccakRow'] = True
            raise NoneM('values[KECCAK_OUT..] panic')
        kstart = t['off']
        ground('vk', t)
        r = ch.take(VK, t)
        if r is not None and (r['regs'][12], r['regs'][13]) != (ls, depth):
            ch.bad.append('verify_keccak shape differs')
        outv, ko, t = vk_on(e, t, ls, depth, list(kpt), kvals[KECCAK_OUT:KECCAK_OUT + STATE_LANES])
        if outv == 'panic':
            R['fails']['vk'] = True
            raise NoneM('verify_keccak panic')
        if outv == 'err':
            raise NoneM('verify_keccak')
        kend = t['off']
        S['D'] = dict(ko=ko, pcs=pcs)
        MV['ko'], MV['kS'], MV['kE'], MV['t7'] = ko, kstart, kend, copy.deepcopy(t)
        # step 7: the ring switch and the stacked opening
        ground('ring', t)
        r = ch.take(RS, t)
        rpt, slices = ko['inputs']
        if grind_fail(13, t):
            R['fails']['ring'] = True
            raise NoneM('ring_switch grind panic')
        k, rm = t3rs.ring_switch_ref(e, t, list(slices))
        if k == 'panic':
            R['fails']['ring'] = True
            raise NoneM('ring_switch panic')
        if k == 'err':
            raise NoneM('ring_switch')
        rt, rw = rm['target'], (list(rpt), list(rm['coefs']))
        S['D']['ring'] = (rt, rw)
        MV['rs'], MV['t8'] = (rt, rw), copy.deepcopy(t)
        q = pls[QKECCAK] if QKECCAK < len(pls) else None
        if q is None:
            raise NoneM('CommittedSize (QKECCAK)')
        claims = bus['claims'] + [(GLOBAL_BASES[i] + j, list(p), v) for i, (p, vs) in enumerate(evs[:6])
                                  for j, v in enumerate(vs)] + pcs
        if ko['outputs'] is not None:
            claims.append((QKECCAK, list(ko['outputs'][0]), ko['outputs'][1]))
        cs = [(('placed', q, rw), rt)]
        for col, p, v in claims:
            if col < len(pls) and pls[col] is not None:
                cs.append((('eq', stack_point(pls[col][0], pls[col][1], p, stack_log)), v))
        cs.append((('eq', list(ood[0])), ood[1]))
        S['E'] = dict(claims=claims, cs=cs, rate=rate, stack_log=stack_log)
        MV['q'], MV['claims'], MV['scs'] = q, claims, cs
        if any(c[0] >= len(pls) for c in claims):
            R['fails']['extend'] = True
        ground('vso', t)
        r = ch.take(VSO, t)
        if r is not None:
            if (r['regs'][12], r['regs'][13]) != (stack_log, rate):
                ch.bad.append('verify_stacked_opening stack_log or rate differs')
            if r.get('cs') != cs:
                ch.bad.append('verify_stacked_opening claims differ from the twin\'s stack claims')
            if r.get('root') != root:
                ch.bad.append('verify_stacked_opening root differs')
        rec = whir2.vso_ref(e, t, root, stack_log, rate, cs)
        if rec['outcome'] == 'panic':
            R['fails']['vso'] = True
        if R['fails']['extend']:
            raise NoneM('extend panic')
        MV['vso'] = rec['outcome']
        if rec['outcome'] != 'ok':
            raise NoneM('verify_stacked_opening %s' % rec['outcome'])
        t = rec['tN']
        MV['t9'] = copy.deepcopy(t)
        if not (t['off'] == len(stream) and t['opening'] == ent['phases']):
            raise NoneM('finish')
        R['summary'] = dict(lm=L['words'][0], rows=rows, rate=rate, bpoint=bus['bpoint'], ks=(kstart, kend))
        R['outcome'] = 'ok'
    except NoneM as x:
        R['outcome'], R['err'] = 'none', str(x)
    except Incomplete as x:
        R['outcome'], R['err'] = 'incomplete', str(x)
    R['fail'] = any(R['fails'][d] for d in DISJUNCTS if not ('walk-fail-drop-' + d) in MUT)
    R['anchors'] = ch.n
    R['unused'] = sum(len(v) for k, v in ch.q.items() if k in TR_REG or k in (TS, BLM))
    R['costs'] = costs(ent, S)
    cs = R['costs'][:-1] if 'walk-P-novso' in MUT else R['costs']
    R['P'] = seq_p(cs)
    return R


def costs(ent, S):
    """`walkCosts`: each entry charged where the run reaches the stage before it."""
    L = S.get('built') if 'A' in S else None
    own = align_size(48) + align_size(STACK_CLAIM)
    if L is not None:
        m0 = L['pls'][0] if L['pls'] else None
        own += 3 * alloc_p(E_BYTES * (m0[0] if m0 else 0))
    if 'C' in S:
        own += claims_b(S['B']['bus']['claims'], S['C']['evs'])
    if 'E' in S:   # the OOD claim's push at the stack claims' length `|cs| - 1` (`walkOwnP`'s fourth term)
        n = len(S['E']['cs']) - 1
        own += pushes_b(STACK_CLAIM, 1, cap_to(1, n), n)
    ops = [tb[0] for tb in L['tables']] if L is not None else []
    stack_log = L['words'][2] if L is not None else 0
    ns2 = collect_p(2) if L is not None else 0
    ood = alloc_p(E_BYTES * stack_log) if L is not None else 0
    vbb = vbb_p(S['lo'], S['bcv']) if L is not None and 'lo' in S else 0
    nC = sum(N_CONSTRAINTS[o] if o < 6 else 0 for o in ops)
    pw = alloc_p(E_BYTES * (nC + 3)) if 'B' in S else 0
    ts = table_sumcheck_p(ops, L['heights'], S['B']['bus']['forms']) if 'B' in S else 0
    vk = k3.vk_p(L['words'][3]) if 'C' in S else 0
    rsp = t3rs.rs_p(len(S['D']['ko']['inputs'][1])) if 'D' in S else 0
    rsd = ring_switch_d() if 'D' in S else 0
    ext = extend_p(L['pls'], stack_log, S['E']['claims'], 1, 1) if 'E' in S else 0
    vso = whir2.vso_p(stack_log, S['E']['rate'], S['E']['cs']) if 'E' in S else 0
    if L is not None and 'lo' not in S:
        vbb = None   # the bus was not entered: its charge is unknown to the twin (reported, never on the corpus)
    return [(own, own), (collect_p(8), collect_p(8)), (BUILD_LAYOUT_P, BUILD_LAYOUT_P), (ns2, ns2), (ood, ood),
            (vbb or 0, vbb or 0), (pw, pw), (ts, ts), (vk, vk), (rsp, rsd), (ext, ext), (vso, 0)]


def obligations(R, ent):
    """The obligations' twins on the stages the run reached: a list of `(name, holds)`."""
    S = R['stages']
    out = []
    L = S.get('built')
    if L is not None:
        sl = L['words'][2]
        out.append(('PlacementsFitObligation', all(p is None or p[0] <= sl for p in L['pls'])))
        out.append(('Memory0VarsObligation', not L['pls'] or L['pls'][0] is None or L['pls'][0][0] > 0))
        out.append(('keccak_depth', L['words'][4] == 12))
        out.append(('VkPLe', k3.vk_p(L['words'][3]) <= ALLOW['vk']))
        if 'lo' in S:
            out.append(('VbbPLe', vbb_p(S['lo'], S['bcv']) <= ALLOW['vbb']))
    if 'B' in S:
        hs, bus = L['heights'], S['B']['bus']
        out.append(('TsShapeObligation', len(hs) <= len(L['tables']) and max_height(hs) <= len(bus['point']) and
                    OPTION_E * max_height(hs) <= 2 ** 63 - 1))
        out.append(('TsPLe', table_sumcheck_p([tb[0] for tb in L['tables']], hs, bus['forms']) <= ALLOW['ts']))
    if 'C' in S:
        evs = S['C']['evs']
        out.append(('EvalsShapeObligation', len(evs) > OP_KECCAK and len(evs[OP_KECCAK][1]) >= KECCAK_OUT + 25))
    if 'D' in S:
        out.append(('RingPLe', t3rs.rs_p(len(S['D']['ko']['inputs'][1])) <= ALLOW['ring']))
    if 'E' in S:
        E = S['E']
        pls, sl = L['pls'], E['stack_log']
        out.append(('ExtendColumnsObligation', not any(c[0] >= len(pls) for c in E['claims'])))
        ok = (len(E['claims']) <= 160 and
              all(len(c[1]) <= sl for c in E['claims'] if c[0] < len(pls) and pls[c[0]] is not None) and
              16 <= sl <= 30 and 1 <= E['rate'] <= 4 and len(E['cs']) <= 163 and stack_fits(sl, E['cs']))
        out.append(('WalkShapes', ok))
        out.append(('VsoPLe', whir2.vso_p(sl, E['rate'], E['cs']) <= ALLOW['vso']))
        out.append(('extendP_le', extend_p(pls, sl, E['claims'], 1, 1) <= ALLOW['extend']))
    out.append(('WalkOwnPLe', R['costs'][0][0] <= ALLOW['own']))
    # Its hypothesis `words.length < 2 ^ 24` holds at every capture: `MainC`'s pre bounds the whole input by it.
    out.append(('WalkNoFailObligation', not R['fail']))
    out.append(('walkP_le', R['P'] <= VERIFY_BOUND))
    return out


def stack_fits(n, cs):
    for w, _ in cs:
        if w[0] == 'eq' and len(w[1]) != n:
            return False
        if w[0] == 'ring':
            return False
        if w[0] == 'placed' and not (w[1][0] <= n and len(w[2][0]) <= n and len(w[2][1]) <= 64):
            return False
    return True


# ---- the contract ----
def on_caller_stack(sp, a, n):
    return sp <= a and a + n <= 0xc0000000 and a % 8 == 0


def apart(a, n, b, m):
    return a + n <= b or b + m <= a


def evec_at(e, a):
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    if ln > cap or ln > 1 << 20:
        return None
    return cap, ptr, [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)]


class WalkC(Contract):
    """`WalkC`: `ContractXTH` owning nothing, peak and drift `walkP`, stop `¬ Room ∨ walkFail`."""
    name = 'WalkC'
    modules = (WALK,)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        x, sp, e, cap = c.regs, c.sp, c.emu, c.cap
        c.frame = cap.stack[-1]
        if x[14] != 1:
            return 'checked %d' % x[14]
        for k, n in ((10, SLOT), (11, BYTECODE), (12, DIGEST), (13, PROOF)):
            if not on_caller_stack(sp, x[k], n):
                return 'OnCallerStack a%d' % (k - 10)
        for k, n in ((11, BYTECODE), (12, DIGEST), (13, PROOF)):
            if not apart(x[10], SLOT, x[k], n):
                return 'the slot meets a%d' % (k - 10)
        words = input_words(cap)
        dec = decode(words) if words is not None else None
        if dec is None:
            return 'the input does not decode'
        bcw, piw, stream, phases = dec
        try:
            (ln, blks), bbs = RD.bytecode(e, x[11])
        except Exception as ex:
            return 'BytecodeAtH unreadable: %s' % ex
        new = bcmodel.new_rust(bcw)
        if new is None or ln != new[0] or bytes(e.get_bytes(x[11] + 32, 32)) != new[1]:
            return 'BytecodeAtH: len or fiat_shamir_iv not Bytecode::new\'s'
        if [[(w, list(p)) for w, p in b] for b in blks] != [[(w, list(p)) for w, p in b] for b in new[2]]:
            return 'BytecodeAtH: blocks not Bytecode::new\'s'
        pi = b''.join(w.to_bytes(8, 'little') for w in piw)
        if bytes(e.get_bytes(x[12], 32)) != pi:
            return 'DigestAtH'
        q = x[13]
        if stream_of(e, q) != stream:
            return 'ProofAtH: the stream'
        ocap, optr, oln = e.peek(q + 24), e.peek(q + 32), e.peek(q + 40)
        if oln != len(phases):
            return 'ProofAtH: the phases'
        for i, ph in enumerate(phases):
            pp, pl = e.peek(optr + 24 * i + 8), e.peek(optr + 24 * i + 16)
            if pl != len(ph):
                return 'ProofAtH: phase %d paths' % i
            for j, (idx, leaf, sib) in enumerate(ph):
                p = pp + 56 * j
                if e.peek(p + 16) != len(leaf) or e.peek(p) < len(leaf) or \
                        [e.peek(e.peek(p + 8) + 8 * k) for k in range(len(leaf))] != leaf:
                    return 'ProofAtH: phase %d path %d leaf' % (i, j)
                if e.peek(p + 40) != len(sib) // 4 or e.peek(p + 48) != idx:
                    return 'ProofAtH: phase %d path %d siblings or index' % (i, j)
        pbs = t2.proof_blocks(e, q)
        allb = bbs + pbs
        if len(set(allb)) != len(allb):
            return 'bbs ++ pbs not Nodup'
        for b, z in allb:
            if cap.live.get(b, (None,))[0] != z or b % 8 or not (BOT <= b and b + z <= TOP):
                return 'a block of bbs ++ pbs not in use or not in the heap'
        return None

    def snap(self, c):
        x, e = c.regs, c.emu
        q = x[13]
        stream = stream_of(e, q)
        ent = dict(q=q, scap=e.peek(q), sptr=e.peek(q + 8), stream=stream, phases=e.peek(q + 40),
                   iv=list(e.get_bytes(x[11] + 32, 32)), pi=list(e.get_bytes(x[12], 32)), len=e.peek(x[11] + 24))
        c.cap.walk_call = c
        return dict(ent=ent, recs=[], R=None, peaks=[])

    def result(self, c):
        """The twin, computed once (at the return or at the stop)."""
        d = c.data
        if d['R'] is None:
            d['R'] = twin(c.emu, d['ent'], d['recs'])
            self.account(c, d['R'])
            LAST.append((d['ent'], d['R']))
        return d['R']

    def account(self, c, R):
        STATS['calls'] += 1
        STATS['side ' + R['outcome']] += 1
        STATS['chain: transcripts compared at callee entries'] += R['anchors']
        if R['outcome'] == 'ok':
            STATS['chain: image calls the twin did not consume (ok side)'] += R['unused']
        if R['outcome'] == 'none':
            STATS['none at ' + R['err'].split(':')[0].split(' (')[0]] += 1
        for name, ok in obligations(R, c.data['ent']):
            STATS['obligation %s %s' % (name, 'held' if ok else 'FAILED')] += 1
            if not ok and len(CEX) < 20:
                CEX.append('%s fails: outcome %s %s' % (name, R['outcome'], R['err']))
        S = R['stages']
        bound = dict(own=R['costs'][0][0])
        if 'built' in S and 'lo' in S:
            bound['vbb'] = R['costs'][5][0]
        if 'B' in S:
            bound['ts'] = R['costs'][7][0]
        if 'C' in S:
            bound['vk'] = R['costs'][8][0]
        if 'D' in S:
            bound['ring'] = R['costs'][9][0]
        if 'E' in S:
            bound['extend'], bound['vso'] = R['costs'][10][0], R['costs'][11][0]
        for k, v in bound.items():
            ratio('entry %s / allowance' % k, v, ALLOW[k])
        ratio('walkP / verifyBound', R['P'], VERIFY_BOUND)
        # the callees' observed peaks against their allowances and against their entries of `walkCosts`
        group = {NS: 'small', ROOD: 'small', POWERS: 'small', BLM: 'buildLayout', VBB: 'vbb', TS: 'ts', VK: 'vk',
                 RS: 'ring', EXT: 'extend', VSO: 'vso'}
        entry = {ROOD: 4, VBB: 5, POWERS: 6, TS: 7, VK: 8, RS: 9, EXT: 10, VSO: 11, BLM: 2}
        own = 0
        nsk = 0
        for mod, pk in c.data['peaks']:
            if mod in OWN_ALLOCS:
                own += pk
                continue
            g = group.get(mod)
            if g is None:
                continue
            ratio('observed %s peak / allowance' % mod.split('.')[-1],
                  pk, BUILD_LAYOUT_P if g == 'buildLayout' else ALLOW[g])
            k = entry.get(mod)
            if mod == NS:
                k, nsk = (1 if nsk == 0 else 3), nsk + 1
            if k is not None and R['costs'][k][0]:
                ratio('observed %s peak / its walkCosts entry' % mod.split('.')[-1], pk, R['costs'][k][0])
        ratio('observed own allocations / ownAllow', own, ALLOW['own'])
        ratio('observed own allocations / walkOwnP', own, R['costs'][0][0])

    def charged(self, c, R):
        """The bound-carrying check: `walk`'s direct calls in program order, each charged what its contract (or
        `walkCosts`' entry for it) charges, its own allocations together first (their bytes, as `walkOwnP` charges
        them): `(seqP, the drifts' sum)`, against `walkP` and `walkD`."""
        ent = {VBB: 5, TS: 7, VK: 8, RS: 9, EXT: 10, VSO: 11}
        own, seq = 0, []
        for rec in c.data['recs']:
            m, x = rec['mod'], rec['regs']
            if m in OWN_ALLOCS:
                own += rec.get('bytes', 0)
            elif m == NS:
                seq.append((collect_p(x[12]), collect_p(x[12])))
            elif m == BLM:
                seq.append((BUILD_LAYOUT_P, BUILD_LAYOUT_P))
            elif m == ROOD:
                seq.append((alloc_p(E_BYTES * x[12]),) * 2)
            elif m == POWERS:
                seq.append((alloc_p(E_BYTES * x[13]),) * 2)
            elif m in ent:
                seq.append(R['costs'][ent[m]])
        seq = [(own, own)] + seq
        return seq_p(seq), sum(d for _, d in seq), own

    def post(self, c, r):
        R = self.result(c)
        e, a = c.emu, c.regs[10]
        cp, cd, own = self.charged(c, R)
        ratio('charged seqP / walkP', cp, self.P(c))
        ratio('charged drift / walkD', cd, self.D(c))
        if cp > self.P(c):
            return 'bound: the calls charged in program order need %d, above walkP %d' % (cp, self.P(c))
        if cd > self.D(c):
            return 'bound: the charged drifts sum to %d, above walkD %d' % (cd, self.D(c))
        if R['chain']:
            return 'chain: ' + '; '.join(R['chain'][:3])
        if R['outcome'] == 'incomplete':
            return 'twin incomplete: %s' % R['err']
        if R['fail']:
            return 'returned where walkFail holds (%s)' % ','.join(k for k, v in R['fails'].items() if v)
        some = R['outcome'] == 'ok'
        if 'walk-post-swap' in MUT:
            some = not some
        tag = e.peek(a)
        if not some:
            want = ERR_TAG - 1 if 'walk-errtag-off1' in MUT else ERR_TAG
            if tag != want:
                return 'not Err where verifyExecutionRust is none (%s)' % R['err']
            STATS['Err code %d' % e.peek(a + 8)] += 1  # counted only: WalkPost states the tag alone
            return None
        s = R['summary']
        if s is None:
            return 'Ok where verifyExecutionRust is none (%s)' % R['err']
        if tag == ERR_TAG:
            return 'Err where verifyExecutionRust is some'
        rcap, rptr, rln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
        if rln != len(s['rows']) or rln > rcap or [e.peek(rptr + 8 * k) for k in range(rln)] != s['rows']:
            return 'SummaryAtH: table_rows'
        v = evec_at(e, a + 24)
        if v is None or v[2] != s['bpoint']:
            return 'SummaryAtH: bytecode_point'
        lm_off = 56 if 'walk-summary-off8' in MUT else 48
        if (e.peek(a + lm_off), e.peek(a + 56)) != (s['lm'], s['rate']):
            return 'SummaryAtH: log_memory or log_inv_rate'
        if (e.peek(a + 64), e.peek(a + 72)) != s['ks']:
            return 'SummaryAtH: keccak_scalars'
        bs = self.bufs(c, r)
        if len(set(bs)) != len(bs) or any(b % 8 or not (BOT <= b and b + z <= TOP) for b, z in bs):
            return 'bufs not Nodup or not in the heap'
        return None

    def bufs(self, c, r):
        R = self.result(c)
        e, a = c.emu, c.regs[10]
        if R['outcome'] != 'ok' or e.peek(a) == ERR_TAG:
            return []
        out = []
        if e.peek(a):
            out.append((e.peek(a + 8), align_size(8 * e.peek(a))))
        if e.peek(a + 24):
            out.append((e.peek(a + 32), align_size(16 * e.peek(a + 24))))
        return out

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + SLOT

    def P(self, c):
        R = self.result(c)
        if c.data.get('peak_seen') is None:
            c.data['peak_seen'] = True
            ratio('walk peak above tau / walkP', c.frame.peak - c.tau, R['P'])
        return R['P']

    def D(self, c):
        return 64 if 'walk-D-low' in MUT else self.P(c)

    def stop(self, c, x, mem):
        R = self.result(c)
        STATS['stops'] += 1
        r = stop_abort(c, x)
        if r is not None:
            return r
        if R['outcome'] == 'incomplete':
            return 'twin incomplete at the stop: %s' % R['err']
        if not room(c.tau, R['P']) or R['fail']:
            return None
        return 'stops with Room at walkP %d and no walkFail' % R['P']

    def site(self, c):
        if c.data is None:
            return None
        R = self.result(c)
        s = R['outcome'] + ('' if R['outcome'] == 'ok' else ' at ' + R['err'].split(':')[0])
        if 'walk-inject' in MUT and R['outcome'] == 'ok':
            s += '; ' + inject_report(c)
        return s


def ratio(name, v, b):
    if b:
        RATIOS[name] = max(RATIOS.get(name, 0.0), v / b)


# ---- check c: `walkFail`'s disjuncts on constructed Model states ----
INJECT = [('ns8', dict(ground='ns8')), ('ns2', dict(ground='ns2')), ('readOod', dict(ground='readOod')),
          ('vbb', dict(ground='vbb')), ('tsDot', dict(totals_short=True)), ('tsSumcheck', dict(ground='tsSumcheck')),
          ('tsSumcheck', dict(forms_bad=True)), ('public', dict(m0zero=True)), ('evalsShort', dict(evs_short=True)),
          ('keccakRow', dict(row_short=True)), ('ring', dict(ground='ring')), ('extend', dict(pls_trunc=5))]


def inject_report(c):
    """Each constructed state: `walkFail` must hold, by the intended disjunct. A failure is recorded in `CEX`."""
    out = []
    d = c.data
    for want, inj in INJECT:
        R = twin(c.emu, d['ent'], [r for r in d['recs']], inject=inj)
        got = [k for k, v in R['fails'].items() if v]
        ok = R['fail'] and want in got
        STATS['inject %s %s' % (want, 'walkFail' if ok else 'MISSED')] += 1
        if not ok:
            CEX.append('inject %s (%s): walkFail %s, disjuncts %s, outcome %s %s' % (
                want, inj, R['fail'], got, R['outcome'], R['err']))
        out.append('%s:%s' % (want, 'ok' if ok else 'MISSED'))
    return ' '.join(out)


# ---- the recording probe: `walk`'s direct callees ----
class WalkProbe(Contract):
    """Records each direct callee of a `walk` call in flight: its entry registers, the transcript at entry, and what
    the twin takes from the image (the layout, `table_sumcheck`'s rows and verdict, the bus's inputs, the stacked
    opening's claims and root); and its peak, for the bound mode. Checks nothing itself (any write, any stop)."""
    name = 'WalkProbe'
    modules = (NS, BLM, ROOD, VBB, GRIND, SAMPLE, POWERS, DOT, TS, MLEK, VK, RS, EXT, VSO) + OWN_ALLOCS
    shape = 'probe'
    stops = True

    def pre(self, c):
        cap = c.cap
        st = cap.stack
        c.frame = st[-1]
        c.wc = None
        if len(st) >= 2 and cap.mods[st[-2].fi] == WALK and st[-2].cons:
            for w in st[-2].cons:
                if isinstance(w.con, WalkC) and w.data is not None:
                    c.wc = w
        if c.wc is None:
            return None
        e, x = c.emu, c.regs
        mod = cap.mods[st[-1].fi]
        rec = dict(mod=mod, regs=list(x))
        if mod in TR_REG:
            rec['t'] = t2.read_transcript(e, x[TR_REG[mod]])
        elif mod == TS:
            rec['t'] = t2.read_transcript(e, e.peek(c.sp + 24))
        if mod == BLM:
            rec['rows'] = [e.peek(x[13] + 8 * k) for k in range(x[14])]
        if mod == VBB:
            try:
                rec['lo'], _ = RD.layout(e, x[11])
                rec['bc'], _ = RD.bytecode(e, rec['lo']['bytecode'])
            except Exception:
                pass
        if mod == VSO:
            rec['cs'], _ = whir2.read_claims(e, x[14], x[15])
            rec['root'] = whir2.root_bytes(e, x[11])
        c.rec = rec
        c.wc.data['recs'].append(rec)
        return None

    def post(self, c, r):
        if c.wc is None:
            return None
        e, rec, x = c.emu, c.rec, c.regs
        mod = rec['mod']
        if mod == BLM:
            if e.peek(x[10]) == BL.ERR_TAG:
                rec['layout'] = None
            else:
                rec['layout'], _ = BL.read_layout(e, x[10])
                rec['layout']['pls'] = list(rec['layout']['pls'])
        if mod == TS:
            if e.peek(x[10]) == M64:
                rec['ts_err'] = True
            else:
                rec['ts_err'] = False
                cap_, ptr, ln = e.peek(x[10]), e.peek(x[10] + 8), e.peek(x[10] + 16)
                rows = []
                for k in range(min(ln, 64)):
                    p, v = evec_at(e, ptr + 48 * k), evec_at(e, ptr + 48 * k + 24)
                    rows.append((p and p[2], v and v[2]))
                rec['rows'] = rows
        c.wc.data['peaks'].append((mod, c.frame.peak - c.tau))
        if mod in OWN_ALLOCS:
            rec['bytes'] = sum(z for _, z in c.cap.new_live(c.frame))
        return None

    def stop(self, c, x, mem):
        return None

    def out(self, c, a):
        return True

    def P(self, c):
        return 1 << 62


CONTRACTS = {'walk': [WalkC(), WalkProbe()]}
