# Wave B2's `verify_bus_balance` (`Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/`): the contract `VerifyBusBalanceC`
# (`Defs.lean`) and the cut predicates of its 42 parts (`Cut.lean`), each the Python twin of its Lean statement,
# conjunct by conjunct, under the Lean field's name and in its order (`check`). The Model is `vbb_model.py`'s port of
# `verifyBusBalanceRust`, run once per call from the transcript, layout and bytecode read at the entry (`vbb_read.py`),
# recording every intermediate state a cut names.
#
# `MUT` (deliberate mutations, one per predicate family): `vbb-post-off` (the contract's post compares the totals
# against a perturbed Model), `vbb-stop-loose` (the stop asks no Model panic), and `cut-<family>` (that family's
# twin expects a perturbed Model value or slot; `CUT_MUTATIONS` lists them).
import collections
from llff import align_size
from contracts.common import Contract, MUT, STACKLIM, STACKTOP, BOT, TOP, ALLOC, ALLOC_SIZE, stop_exact, in_window, \
    dst_ok, read_ok, apart
from contracts import vbb_model as VM, vbb_read as RD
from contracts.bus_b2 import caps, eq_kernel_p, alloc_p

MOD = 'Verifier.Bus.VerifyBusBalance'
ENTRY = 0x80019220
ERR = (1 << 64) - 1
M64 = (1 << 64) - 1


def lab(n):
    return ENTRY + 4 * n


# ---- the peak (`vbbP`) ----
def collect_p(n):
    return sum(align_size(16 * c) for c in caps(n))


def sumcheck_p(count, rounds):
    return 0 if rounds == 0 else alloc_p(16 * rounds) + collect_p(count - 1) + align_size(32) + alloc_p(16 * count)


def eq_above_p(d):
    return 0 if d == 0 else align_size(16 * d)


def bus_layout_p(n, k):
    return alloc_p(8 * n) + (0 if n == 0 else align_size(8 * n)) + alloc_p(16 * n) + alloc_p(16 * (n - k))


def from_elem_forms_p(n, k):
    return 0 if n == 0 else align_size(24 * n) + (n - 1) * (0 if k == 0 else align_size(24 * k))


def evaluate_p(bc, n):
    if not (n < 64 and bc[0] == 1 << n):
        return 0
    lo = min(n, 14)
    return eq_kernel_p(lo) + eq_kernel_p(n - lo)


def grows_p(sz, c, n):
    """L's `growsP`: `grow_one`'s chain from capacity `c` until it holds `n`, each step `max (2 c) 4`."""
    total = 0
    while n > c:
        c = max(2 * c, 4)
        total += align_size(sz * c)
    return total


def cap_to(c, n):
    while n > c:
        c = max(2 * c, 4)
    return c


def add_scaled_p(f, g, cap):
    """L's `addScaledP f g cap`: the regrowths to `|f| + |g|` terms, and a clone per monomial of `g`."""
    return grows_p(40, cap, len(f) + len(g)) + sum(alloc_p(8 * len(m)) for m, _ in g)


def block_build_p(b):
    cost, f, cap = align_size(40), [([], VM.ZERO)], 1
    for co in b['coords']:
        cost += add_scaled_p(f, co, cap)
        f = VM.add_scaled(f, co, VM.ZERO)
        cap = cap_to(cap, len(f))
    return cost, f, cap


def block_step(side, fc, b):
    forms, caps = fc
    o = b['owner']
    row = forms[o] if o < len(forms) else []
    f = row[side] if side < len(row) else []
    crow = caps[o] if o < len(caps) else []
    k = crow[side] if side < len(crow) else 0
    f2 = VM.add_scaled(f, block_build_p(b)[1], VM.ZERO)
    forms = [r if i != o else [x if j != side else f2 for j, x in enumerate(r)] for i, r in enumerate(forms)]
    caps = [r if i != o else [x if j != side else cap_to(k, len(f2)) for j, x in enumerate(r)]
            for i, r in enumerate(caps)]
    return forms, caps


def blocks_p(side, fc, blocks):
    total = 0
    for b in blocks:
        cost, bf, _ = block_build_p(b)
        o = b['owner']
        forms, caps = fc
        row = forms[o] if o < len(forms) else []
        crow = caps[o] if o < len(caps) else []
        total += cost + add_scaled_p(row[side] if side < len(row) else [], bf, crow[side] if side < len(crow) else 0)
        fc = block_step(side, fc, b)
    return total


def side_p(side, nf, depth, fc, blocks):
    return ((0 if nf == 0 else alloc_p(16 * nf) + eq_above_p(depth)) +
            (0 if not blocks else alloc_p(16 * len(blocks)) + eq_above_p(depth)) +
            alloc_p(16 * nf) + blocks_p(side, fc, blocks) + align_size(64))


def layer_p(layer, plen):
    step = 1 if layer % 2 == 1 else 2
    return (alloc_p(24 * plen) + sumcheck_p(2 ** step + 1, plen) + align_size(96) + 3 * collect_p(2 ** step) +
            align_size(48) + alloc_p(16 * step) + align_size(64) + 3 * alloc_p(16 * 2 ** step) +
            alloc_p(16 * (step + plen)))


def gkr_p(layer, plen):
    total = 0
    while layer > 0:
        step = 1 if layer % 2 == 1 else 2
        total += layer_p(layer, plen)
        layer, plen = layer - step, plen + step
    return total


def vbb_p(lo, bc):
    lm, lb = lo['log_memory'], lo['log_bytecode']
    d = VM.bus_layout([0, lm, lb], lo['push'])['depth']
    f0 = ([[[] for _ in range(3)] for _ in lo['tables']], [[0] * 3 for _ in lo['tables']])
    f1 = f0
    for b in lo['push']:
        f1 = block_step(0, f1, b)
    f2 = f1
    for b in lo['pull']:
        f2 = block_step(1, f2, b)
    return (bus_layout_p(3 + len(lo['push']), 3) + bus_layout_p(3 + len(lo['pull']), 3) +
            bus_layout_p(len(lo['count']), 0) + align_size(256) + align_size(48) + gkr_p(d, 0) + collect_p(2) +
            2 * alloc_p(16 * lm) + align_size(96) + align_size(192) + alloc_p(16 * lm) + alloc_p(16 * lb) +
            sumcheck_p(3, 4) + alloc_p(16 * (lb + 4)) + eq_kernel_p(4) + evaluate_p(bc, lb + 4) + 2 * align_size(48) +
            align_size(72) + from_elem_forms_p(len(lo['tables']), 3) + side_p(0, 3, d, f0, lo['push']) +
            side_p(1, 3, d, f1, lo['pull']) + side_p(2, 0, d, f2, lo['count']))


# ---- the call's state, per frame: the entry's reads and the Model's record ----
class St:
    pass


CALLS = {}      # (sp, seq0) of a live `verify_bus_balance` frame -> St


def live_set(cap):
    return {(p, s) for p, (s, _) in cap.live.items()}


def in_live(cap, a, n, live=None):
    for p, s in (live if live is not None else live_set(cap)):
        if p <= a and a + n <= p + s:
            return True
    return False


def off_free(cap, a, n, live=None):
    """`OffFree env live a n`."""
    if n == 0:
        return True
    if (a + n <= BOT or TOP <= a) and (a + n <= ALLOC or ALLOC + ALLOC_SIZE <= a):
        return True
    return in_live(cap, a, n, live)


def kept(cap, sp, a, n, live):
    """`KeptH env live [] sp a n`: no byte in the callee's stack, the static, or a free heap byte."""
    if n == 0:
        return True
    if STACKLIM <= a < sp or (a < sp and a + n > STACKLIM):
        return False
    if a < ALLOC + ALLOC_SIZE and ALLOC < a + n:
        return False
    if a < TOP and BOT < a + n:
        return in_live(cap, a, n, live)
    return True


def read_at(cap, sp, a, n, live):
    """`ReadAtH live sp a n`."""
    return a % 8 == 0 and ((sp <= a and a + n <= STACKTOP) or in_live(cap, a, n, live))


def state_of(cap, f):
    """The call's state, computed at its first cut or at its contract's `snap`."""
    k = (f.sp, f.seq0)
    s = CALLS.get(k)
    if s is None:
        s = St()
        e = cap
        x = f.regs
        s.sp0, s.sp, s.res, s.la, s.ta = x[2], x[2] - 0x5d0, x[10], x[11], x[12]
        s.regs0 = list(x)
        s.live0 = live_set(cap)
        s.ok_read = True
        try:
            s.lo, s.bl = RD.layout(e, s.la)
            s.bc, s.bbs = RD.bytecode(e, s.lo['bytecode'])
            s.t, s.q, s.bs = RD.transcript(e, s.ta)
        except Exception as ex:     # an unreadable input: the Pre twin reports it
            s.ok_read = False
            s.err = str(ex)
        if s.ok_read:
            s.R = VM.run(s.lo, s.bc, s.t)
            s.P = vbb_p(s.lo, s.bc)
        s.bad_writes = []
        s.reached = collections.Counter()
        CALLS[k] = s
    return s


def frame_write_ok(s, a):
    """The function body's write set `VW` (`Cut.lean`): its stack below the callee-saved area, the allocator's static,
    the heap outside the entry's blocks, the slot and the transcript."""
    if STACKLIM <= a < s.sp + 0x568:
        return True
    if ALLOC <= a < ALLOC + ALLOC_SIZE:
        return True
    if BOT <= a < TOP and not any(p <= a < p + z for p, z in s.live0):
        return True
    return s.res <= a < s.res + 120 or s.ta <= a < s.ta + 360


def install_write_log(capture):
    """Record every tracked write while a `verify_bus_balance` call is in flight (`Cap.on_write` wrapped, not
    edited): a write outside `VW` fails every later cut's `frame` conjunct."""
    orig = capture.Cap.on_write

    def on_write(self, a):
        orig(self, a)
        for f in self.stack:
            if self.mods[f.fi] == MOD:
                s = CALLS.get((f.sp, f.seq0))
                if s is not None and not frame_write_ok(s, a) and len(s.bad_writes) < 8:
                    s.bad_writes.append(a)
    capture.Cap.on_write = on_write


# ---- the contract ----
def pre_fields(cap, s, x, live):
    """`VerifyBusBalancePre`'s conjuncts, in order; each `(name, ok)`."""
    sp, res, la, ta = x[2], x[10], x[11], x[12]
    out = [('own', True)]
    if not s.ok_read:
        return out + [('reads', False)]
    q = s.q
    trans = (ta % 8 == 0 and ta + 360 < 1 << 64 and s.t.off <= len(s.t.stream) and s.t.n <= 4 and q % 8 == 0 and
             (q + 48 <= ta or ta + 360 <= q) and all(b in live for b in s.bs) and
             all(BOT <= p and p % 8 == 0 for p, _ in s.bs) and len(set(s.bs)) == len(s.bs) and
             dst_ok(sp, ta, 360) and read_ok(sp, q, 48) and
             all(apart(p, z, ta, 360) for p, z in s.bs) and off_free(cap, ta, 360, live) and
             off_free(cap, q, 48, live) and dst_ok(sp, res, 120) and res % 8 == 0 and off_free(cap, res, 120, live) and
             apart(res, 120, ta, 360) and apart(res, 120, q, 48) and all(apart(p, z, res, 120) for p, z in s.bs))
    out.append(('transc_slot', trans))
    bcA = s.lo['bytecode']
    out.append(('layout', s.lo['log_memory'] < 1 << 64 and len(set(s.bl)) == len(s.bl)))
    out.append(('layout_read', read_at(cap, sp, la, 192, live)))
    out.append(('layout_kept', kept(cap, sp, la, 192, live)))
    out.append(('layout_blocks', all(b in live and b[0] % 8 == 0 for b in s.bl)))
    d = VM.bus_layout([0, s.lo['log_memory'], s.lo['log_bytecode']], s.lo['push'])['depth']
    out.append(('lm_le_depth', s.lo['log_memory'] <= d))
    out.append(('lb_le_depth', s.lo['log_bytecode'] <= d))
    out.append(('blocks_le_depth', all(b['log_rows'] <= d for b in s.lo['push'] + s.lo['pull'] + s.lo['count'])))
    out.append(('bytecode', len(set(s.bbs)) == len(s.bbs)))
    out.append(('bytecode_read', read_at(cap, sp, bcA, 64, live)))
    out.append(('bytecode_kept', kept(cap, sp, bcA, 64, live)))
    out.append(('bytecode_blocks', all(b in live and b[0] % 8 == 0 for b in s.bbs)))
    out.append(('apart_layout_slot', apart(la, 192, res, 120)))
    out.append(('apart_layout_transcript', apart(la, 192, ta, 360)))
    out.append(('apart_bytecode_slot', apart(bcA, 64, res, 120)))
    out.append(('apart_bytecode_transcript', apart(bcA, 64, ta, 360)))
    out.append(('apart_blocks', all(apart(p, z, res, 120) and apart(p, z, ta, 360) for p, z in s.bl + s.bbs)))
    return out


def model_value(s):
    """`(verifyBusBalanceRust l bc).run t`: None where it fails, else the result as `bus_result` reads one."""
    R = s.R
    if R.fail is not None:
        return None
    tot = R.totals
    if 'vbb-post-off' in MUT:
        tot = [(tot[0][0] ^ 1, tot[0][1])] + tot[1:]
    return ([(c, pt, v) for c, pt, v in R.claims], R.bpoint, R.point, R.forms, tot)


class VerifyBusBalanceC(Contract):
    """`verify_bus_balance` (`VerifyBusBalanceC`), exact stop: `a0 = 2` only without `Room` at `vbbP` or where
    `VerifyBusBalanceFail` (the Model's run reaches a panic)."""
    name = 'VerifyBusBalanceC'
    modules = (MOD,)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        s = state_of(c.cap, c.cap.stack[-1])
        live = live_set(c.cap)
        bad = [n for n, ok in pre_fields(c.cap, s, c.regs, live) if not ok]
        return None if not bad else ', '.join(bad)

    def snap(self, c):
        return state_of(c.cap, c.cap.stack[-1])

    def post(self, c, r):
        s = c.data
        if s.R.fail is not None and s.R.fail[0] == 'panic':
            return 'returned where the Model panics (%s)' % s.R.fail[1]
        want = model_value(s)
        e = c.emu
        if want is None:
            return None if e.peek(s.res) == ERR else 'Ok where the Model fails (%s)' % s.R.fail[1]
        if e.peek(s.res) == ERR:
            return 'Err where the Model succeeds'
        got, bs = RD.bus_result(e, s.res)
        if got != want:
            names = ['claims', 'bytecode_point', 'point', 'forms', 'totals']
            return 'BusResult differs: %s' % ','.join(n for n, g, w in zip(names, got, want) if g != w)
        t, q, _ = RD.transcript(e, s.ta)
        if t.key() != s.R.t_out or q != s.q:
            return 'transcript differs from the Model'
        if len(set(bs)) != len(bs):
            return 'result blocks repeat'
        return None

    def out(self, c, a):
        s = c.data
        return s is not None and (s.res <= a < s.res + 120 or s.ta <= a < s.ta + 360)

    def P(self, c):
        return c.data.P if c.data is not None and c.data.ok_read else 0

    D = P

    def bufs(self, c, r):
        s = c.data
        if c.emu.peek(s.res) == ERR:
            return []
        return RD.bus_result(c.emu, s.res)[1]

    def stop(self, c, x, mem):
        s = c.data
        fail = s.R.fail is not None and s.R.fail[0] == 'panic' and 'vbb-stop-loose' not in MUT
        return stop_exact(c, x, self.P(c), fail)

    def site(self, c):
        s = c.data
        if s is None or not s.ok_read:
            return None
        return 'depth %d, P %d, %s' % (s.R.pushL['depth'], s.P, 'ok' if s.R.fail is None else '%s %s' % s.R.fail)


ALL = {'vbb': [VerifyBusBalanceC()]}

# ---- the cut predicates (`Cut.lean`), each `(name, ok)` per Lean field, in the structure's order ----
def cut_mut(fam):
    return 'cut-' + fam in MUT


def e_at(cap, a, e):
    """`EAtH`: an `E`'s two limbs at `a`."""
    return a % 8 == 0 and (cap.peek(a), cap.peek(a + 8)) == tuple(e)


def es_at(cap, a, es):
    return all(e_at(cap, a + 16 * k, e) for k, e in enumerate(es))


def buf_live(cap, ptr, n, cap_):
    """The buffer of a `Vec<E>` of capacity `cap_` in use (none where `cap_ = 0`)."""
    return cap_ == 0 or ((ptr, align_size(16 * cap_)) in live_set(cap) and n <= cap_)


def evec_at(cap, a, es):
    """`EVecAtH`: the header at `a`, the elements, the buffer in use."""
    c, ptr, n = cap.peek(a), cap.peek(a + 8), cap.peek(a + 16)
    return n == len(es) and buf_live(cap, ptr, n, c) and es_at(cap, ptr, es)


def fr_fields(cap, s):
    """`Fr`: the frame (`sp`, the write set `VW` since the entry)."""
    x = cap.x
    return [('sp', x[2] == s.sp), ('frame', not s.bad_writes)]


def tr_at(cap, s, a, key):
    t, q, bs = RD.transcript(cap, a)
    return t.key() == key and q == s.q and bs == s.bs


def ctx(cap):
    f = cap.stack[-1]
    s = state_of(cap, f)
    return s


def check(fam, s, fields):
    """The family's fields, in `Cut.lean`'s order (`GkrSlots` flattened). Each `model` field is checked by the cut's
    early return: the Model reaches the cut's stage (the `i`-th head for `GInv`), else the cut fails."""
    bad = [n for n, ok in fields if not ok]
    s.reached[fam] += 1
    return None if not bad else '%s: %s' % (fam, ','.join(bad))


def depth_of(s):
    return s.R.pushL['depth']


def cut_grd(cap):
    """`Grd` (label 71): after the bus grind."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_grind is None:
        return 'Grd reached where the Model fails before it'
    x = cap.x
    d = depth_of(s) + (1 if cut_mut('grd') else 0)
    return check('Grd', s, fr_fields(cap, s) + [
        ('ta', x[9] == s.ta), ('res', x[25] == s.res), ('la', x[27] == s.la),
        ('lm', x[23] == s.lo['log_memory']), ('lb', x[8] == s.lo['log_bytecode']),
        ('depth', cap.peek(s.sp + 0x158) == d),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_grind)), ('model', True)])


def weights_fields(cap, s):
    w = s.R.weights
    return [('weights', evec_at(cap, s.sp + 0x2c0, w) and cap.peek(s.sp + 0x2c0) == 16)]


def cut_wts(cap):
    """`Wts` (label 534): after the sixteen weights and `beta`."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_beta is None:
        return 'Wts reached where the Model fails before it'
    x = cap.x
    beta = s.R.beta if not cut_mut('wts') else (s.R.beta[0] ^ 1, s.R.beta[1])
    return check('Wts', s, fr_fields(cap, s) + [
        ('ta', x[9] == s.ta), ('res', x[25] == s.res), ('la', x[27] == s.la),
        ('lm', cap.peek(s.sp + 0x130) == s.lo['log_memory']), ('lb', cap.peek(s.sp + 0x128) == s.lo['log_bytecode']),
        ('depth', cap.peek(s.sp + 0x158) == depth_of(s)),
        ('beta', (x[14], x[15]) == tuple(beta))] + weights_fields(cap, s) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_beta)), ('model', True)])


def gkr_slots(cap, s):
    """What every GKR cut keeps in the frame: the transcript's address, `beta`, `count`, the depth's bounds."""
    p = cap.peek
    return [('ta', p(s.sp + 0x160) == s.ta), ('res', cap.x[25] == s.res), ('la', cap.x[27] == s.la),
            ('lm', p(s.sp + 0x130) == s.lo['log_memory']), ('lb', p(s.sp + 0x128) == s.lo['log_bytecode']),
            ('beta', (p(s.sp + 0xf8), p(s.sp + 0x100)) == tuple(s.R.beta))] + weights_fields(cap, s)


def cut_gkr0(cap):
    """`Gkr0` (label 619): after `shared` and `count`, before the loop."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_count is None:
        return 'Gkr0 reached where the Model fails before it'
    x = cap.x
    cnt = s.R.count if not cut_mut('gkr0') else (s.R.count[0] ^ 1, s.R.count[1])
    return check('Gkr0', s, fr_fields(cap, s) + gkr_slots(cap, s) + [
        ('depth', cap.peek(s.sp + 0x158) == depth_of(s)),
        ('shared', (x[8], x[9]) == tuple(s.R.shared)), ('count', (x[15], x[16]) == tuple(cnt)),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_count)), ('model', True)])


def cut_ginv(cap):
    """`GInv` (label 686): the GKR loop's head with `layer > 0`, the Model's `i`-th head."""
    s = ctx(cap)
    i = s.reached['GInv']
    if not s.ok_read or i >= len(s.R.layers):
        return 'GInv reached past the Model\'s layers'
    lay = s.R.layers[i]
    x, p = cap.x, cap.peek
    L = lay['L'] + (1 if cut_mut('ginv') else 0)
    pp, pc = p(s.sp + 0x120), p(s.sp + 0xc0)
    return check('GInv', s, fr_fields(cap, s) + gkr_slots(cap, s) + [
        ('count', (p(s.sp + 0xf0), p(s.sp + 0xe8)) == tuple(s.R.count)),
        ('layer', x[12] == L), ('values_len', x[11] == 3 and len(lay['values']) == 3),
        ('values', buf_live(cap, x[13], 3, x[10]) and es_at(cap, x[13], lay['values'])),
        ('point_len', x[8] == len(lay['point'])),
        ('point', buf_live(cap, pp, len(lay['point']), pc) and es_at(cap, pp, lay['point'])),
        ('transcript', tr_at(cap, s, s.ta, lay['t0'])), ('model', True)])


def cut_gkr_out(cap):
    """`GkrOut` (label 2071): the loop done, the Model's `verifyGkrRust` value."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_gkr is None:
        return 'GkrOut reached where the Model fails before it'
    x, p = cap.x, cap.peek
    pt = s.R.point
    pp, pc = p(s.sp + 0x120), p(s.sp + 0xc0)
    tv = s.R.tv if not cut_mut('gkrout') else s.R.tv[::-1]
    return check('GkrOut', s, fr_fields(cap, s) + gkr_slots(cap, s) + [
        ('count', (p(s.sp + 0xf0), p(s.sp + 0xe8)) == tuple(s.R.count)),
        ('point_len', x[8] == len(pt)), ('point', buf_live(cap, pp, len(pt), pc) and es_at(cap, pp, pt)),
        ('values_len', x[11] == 3 and len(tv) == 3),
        ('values', buf_live(cap, x[23], 3, x[18]) and es_at(cap, x[23], tv)),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_gkr)), ('model', True)])


def cut_ml_call(cap):
    """`MlCall` (labels 1857, 1903): a `multilinear_eval` call's result slot on this frame, apart from its inputs."""
    s = ctx(cap)
    x = cap.x
    slot = s.sp + 0x3c0 + (8 if cut_mut('mlcall') else 0)

    def apart(a, n):
        return n == 0 or x[10] + 24 <= a or a + 16 * n <= x[10]
    # `mle`, `pt` are the slices the registers name: `lens` holds by their choice, and an empty one is `[]`
    return check('MlCall', s, fr_fields(cap, s) + [
        ('slot', x[10] == slot), ('lens', True), ('apart_mle', apart(x[11], x[12])),
        ('apart_pt', apart(x[13], x[14]))])


CUT_MUTATIONS = ['cut-grd', 'cut-wts', 'cut-gkr0', 'cut-ginv', 'cut-gkrout', 'cut-mlcall']
CUTS = {'vbb-grd': (MOD, lab(71), cut_grd), 'vbb-wts': (MOD, lab(534), cut_wts),
        'vbb-gkr0': (MOD, lab(619), cut_gkr0), 'vbb-ginv': (MOD, lab(686), cut_ginv),
        'vbb-gkr-out': (MOD, lab(2071), cut_gkr_out), 'vbb-ml-call-a': (MOD, lab(1857), cut_ml_call),
        'vbb-ml-call-b': (MOD, lab(1903), cut_ml_call)}


def install(capture):
    """Hook the capture: the write log, and a fresh call table per input."""
    install_write_log(capture)
    orig = capture.Cap.load_input

    def load_input(self, words):
        CALLS.clear()
        orig(self, words)
    capture.Cap.load_input = load_input
