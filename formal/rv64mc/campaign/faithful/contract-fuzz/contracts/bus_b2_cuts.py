# Wave B2's `verify_bus_balance` (`Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/`): the contract `VerifyBusBalanceC`
# (`Defs.lean`) and the cut predicates of its 42 parts (`Cut.lean`), each the Python twin of its Lean statement,
# conjunct by conjunct, under the Lean field's name and in its order (`check`). The Model is `vbb_model.py`'s port of
# `verifyBusBalanceRust`, run once per call from the transcript, layout and bytecode read at the entry (`vbb_read.py`),
# recording every intermediate state a cut names.
#
# `MUT` (deliberate mutations, one per predicate family): `vbb-post-off` (the contract's post compares the totals
# against a perturbed Model), `vbb-stop-loose` (the stop asks no Model panic; caught by `fuzz_b2_cuts.py`'s `ground`
# state), `vbb-pre-tight` (the `Pre` twin asks the layout at an address no call passes), `vbb-errword` (the `Err`
# arm asks a payload past `VerifierError`'s variants), and `cut-<family>` (that
# family's twin expects a perturbed Model value or slot; `CUT_MUTATIONS` lists them).
import collections
from llff import align_size
from contracts.common import Contract, MUT, STACKLIM, STACKTOP, BOT, TOP, ALLOC, ALLOC_SIZE, stop_exact, in_window, \
    dst_ok, read_ok, apart, STATIC
from contracts import vbb_model as VM, vbb_read as RD
from contracts.bus_b2 import caps, eq_kernel_p, alloc_p

MOD = 'Verifier.Bus.VerifyBusBalance'
ENTRY = 0x80019220
ERR = (1 << 64) - 1
ERR_VARIANTS = 31  # `ErrWordOk`'s bound, `Shared/Repr/Result.lean`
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


def as_form_p(side, fc, b, rest):
    """`asFormP`: block `b`'s `add_scaled` into its owner's form, then the rest of the side's blocks."""
    forms, caps = fc
    o = b['owner']
    row = forms[o] if o < len(forms) else []
    crow = caps[o] if o < len(caps) else []
    return add_scaled_p(row[side] if side < len(row) else [], block_build_p(b)[1],
                        crow[side] if side < len(crow) else 0) + blocks_p(side, block_step(side, fc, b), rest)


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


def layer_parts(layer, plen):
    """`layerParts`: `layerP`'s summands in the order the layer allocates."""
    step = 1 if layer % 2 == 1 else 2
    return ([alloc_p(24 * plen), sumcheck_p(2 ** step + 1, plen), collect_p(2 ** step), align_size(96)] +
            [collect_p(2 ** step)] * 2 +
            [align_size(48), alloc_p(16 * step), align_size(64)] + [alloc_p(16 * 2 ** step)] * 3 +
            [alloc_p(16 * (step + plen))])


def layer_p(layer, plen):
    return sum(layer_parts(layer, plen))


def gkr_p(layer, plen):
    total = 0
    while layer > 0:
        step = 1 if layer % 2 == 1 else 2
        total += layer_p(layer, plen)
        layer, plen = layer - step, plen + step
    return total


def vbb_parts(lo, bc):
    """`vbbParts`: `vbbP`'s terms in the order the code spends them."""
    lm, lb = lo['log_memory'], lo['log_bytecode']
    d = VM.bus_layout([0, lm, lb], lo['push'])['depth']
    f0 = ([[[] for _ in range(3)] for _ in lo['tables']], [[0] * 3 for _ in lo['tables']])
    f1 = f0
    for b in lo['push']:
        f1 = block_step(0, f1, b)
    f2 = f1
    for b in lo['pull']:
        f2 = block_step(1, f2, b)
    return [layouts_p(lo), align_size(256), align_size(48), gkr_p(d, 0), collect_p(2), 2 * alloc_p(16 * lm),
            align_size(96), align_size(192), alloc_p(16 * lm), alloc_p(16 * lb), sumcheck_p(3, 4),
            alloc_p(16 * (lb + 4)), eq_kernel_p(4), evaluate_p(bc, lb + 4), 2 * align_size(48), align_size(72),
            from_elem_forms_p(len(lo['tables']), 3), side_p(0, 3, d, f0, lo['push']), side_p(1, 3, d, f1, lo['pull']),
            side_p(2, 0, d, f2, lo['count'])]


def vbb_p(lo, bc):
    return sum(vbb_parts(lo, bc))


def spent_to(s, k):
    """`spentTo l bc k`: the first `k` parts."""
    return sum(s.parts[:k])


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
        s.tau0 = f.tau
        s.q0 = cap.peek(s.ta + 328)
        s.la_words = [cap.peek(s.la + o) for o in (0x20, 0x28, 0x38, 0x40, 0x50, 0x58)]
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
            s.parts = vbb_parts(s.lo, s.bc)
            s.P = sum(s.parts)
        s.bad_writes = []
        s.reached = collections.Counter()
        CALLS[k] = s
    return s


def frame_write_ok(s, a):
    """The function body's write set `VW` (`Cut.lean`): its stack below the callee-saved area, the allocator's static,
    the heap outside the entry's blocks, the slot and the transcript."""
    if STACKLIM <= a < s.sp0:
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
    out.append(('layout_read', read_at(cap, sp, la, 192, live) and ('vbb-pre-tight' not in MUT or la % 16 == 8)))
    out.append(('layout_kept', kept(cap, sp, la, 192, live)))
    out.append(('layout_blocks', all(b in live and b[0] % 8 == 0 for b in s.bl)))
    d = VM.bus_layout([0, s.lo['log_memory'], s.lo['log_bytecode']], s.lo['push'])['depth']
    out.append(('lm_le_depth', s.lo['log_memory'] <= d))
    out.append(('lb_le_depth', s.lo['log_bytecode'] <= d))
    out.append(('blocks_le_depth', all(b['log_rows'] <= d for b in s.lo['push'] + s.lo['pull'] + s.lo['count'])))
    out.append(('depth_pos', 0 < d))
    out.append(('bytecode', len(set(s.bbs)) == len(s.bbs)))
    # `bc.len < 2 ^ 64`: the twin's `len` is the header word, so this holds of every state it builds; the Lean
    # conjunct is what excludes `evaluate_len_cex`'s bytecode (`Bus/Obligations/NewLen.lean`).
    out.append(('bytecode_len', cap.peek(bcA + 24) < 1 << 64))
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
            if e.peek(s.res) != ERR:
                return 'Ok where the Model fails (%s)' % s.R.fail[1]
            ok = e.peek(s.res + 8) < ERR_VARIANTS
            return None if ok != ('vbb-errword' in MUT) else 'Err payload %d' % e.peek(s.res + 8)
        if e.peek(s.res) == ERR:
            return 'Err where the Model succeeds'
        got, bs = RD.bus_result(e, s.res)
        if got != want:
            names = ['claims', 'bytecode_point', 'point', 'forms', 'totals']
            return 'BusResult differs: %s' % ','.join(n for n, g, w in zip(names, got, want) if g != w)
        if e.peek(s.res) != 4:
            return 'claims capacity %d, want 4' % e.peek(s.res)
        t, q, sb = RD.transcript(e, s.ta)
        if t.key() != s.R.t_out or q != s.q or sb != s.bs:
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
    return (cap_ == 0 and n == 0) or ((ptr, align_size(16 * cap_)) in live_set(cap) and n <= cap_ and ptr % 8 == 0)


def evec_at(cap, a, es):
    """`EVecAtH`: the header at `a`, the elements, the buffer in use."""
    c, ptr, n = cap.peek(a), cap.peek(a + 8), cap.peek(a + 16)
    return n == len(es) and buf_live(cap, ptr, n, c) and es_at(cap, ptr, es)


SAVED = (1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27)


def fr_fields(cap, s):
    """`Fr`: the stack pointer, the write set `VW` since the entry, the callee-saved area, the proof's address. A
    write below the entry's `sp` is inside `VW`, so the capture's untracked window (below the top frame's `sp`)
    hides none that `frame` could fail on."""
    x = cap.x
    saved = all(cap.peek(s.sp + 0x5c8 - 8 * k) == s.regs0[r] for k, r in enumerate(SAVED))
    if cut_mut('saved'):
        saved = saved and cap.peek(s.sp + 0x5c8) == s.regs0[8]
    return [('sp', x[2] == s.sp), ('frame', not s.bad_writes), ('saved', saved),
            ('proof', cap.peek(s.ta + 328) == s.q0)]


def fre_fields(cap, s):
    """`FrE`, the `Err` cuts' frame: `Fr` but the proof's address, which a callee's `Err` post does not keep
    (`cut-errfr` expects the stack pointer one word off, failing every `Err` cut reached)."""
    f = fr_fields(cap, s)[:3]
    if cut_mut('errfr'):
        f[0] = ('sp', cap.x[2] == s.sp + 8)
    return f


def vbuf(sz, ptr, cap_):
    return [] if cap_ == 0 else [(ptr, align_size(sz * cap_))]


def ebuf(ptr, cap_):
    return vbuf(16, ptr, cap_)


def perm_ok(cap, s, own):
    """`live.Perm (own ++ live0)`."""
    return len(set(own)) == len(own) and not (set(own) & s.live0) and live_set(cap) == set(own) | s.live0


def allocator_ok(cap):
    """`∃ τ, HeapPre env.alloc live [] τ m`: the allocator's static holds the live blocks' bytes and the window."""
    p = cap.peek
    return p(ALLOC) == sum(sz for sz, _ in cap.live.values()) and p(ALLOC + 24) == BOT and p(ALLOC + 32) == TOP


def heap_fields(cap, s, own, spent):
    """`HeapAt`: the live set the entry's and `own`, the allocator, the top within `spent` of the entry's."""
    return [('heap', perm_ok(cap, s, own) and allocator_ok(cap) and cap.hi <= s.tau0 + spent)]


def layout_at_h(cap, a, fl, blocks):
    """`BusLayoutAtH`: the placements, the depth, the two capacities; its blocks."""
    L = VM.bus_layout(fl, blocks)
    p = cap.peek
    fw, tb, d = layout_at(cap, a)
    ok = (fw == [tuple(x) for x in L['framework']] and tb == [tuple(x) for x in L['tables']] and d == L['depth'] and
          p(a) == len(fl) + len(blocks) and p(a + 24) == len(blocks) and p(a + 16) <= p(a) and p(a + 40) <= p(a + 24))
    return ok, vbuf(16, p(a + 8), p(a)) + vbuf(16, p(a + 32), p(a + 24))


def layouts_fields(cap, s):
    lo = s.lo
    fl = [0, lo['log_memory'] + (1 if cut_mut('layouts') else 0), lo['log_bytecode']]
    bl = []
    ok = True
    for off, fl_, blocks in ((0x218, fl, lo['push']), (0x250, fl, lo['pull']), (0x288, [], lo['count'])):
        o, b = layout_at_h(cap, s.sp + off, fl_, blocks)
        ok, bl = ok and o, bl + b
    return [('layouts', ok)], bl


def layouts_p(lo):
    return (bus_layout_p(3 + len(lo['push']), 3) + bus_layout_p(3 + len(lo['pull']), 3) +
            bus_layout_p(len(lo['count']), 0))


def layout_regs(cap, s):
    x, w, lo = cap.x, s.la_words, s.lo
    return [('words', (x[21], x[19], x[20], x[18], x[24], x[22]) ==
             (w[0], len(lo['push']), w[2], len(lo['pull']), w[4], len(lo['count'])))]


def tr_at(cap, s, a, key):
    t, q, bs = RD.transcript(cap, a)
    return t.key() == key and q == s.q and bs == s.bs


def ctx(cap):
    f = cap.stack[-1]
    s = state_of(cap, f)
    return s


def check(fam, s, fields):
    """The family's fields, in `Cut.lean`'s order (`Fr`, `GkrSlots`, `LSlots`, `LHeap`, `ErrCommon` flattened).
    Each `model` field is checked by the cut's early return: the Model reaches the cut's stage (the `i`-th head for
    `GInv`), else the cut fails."""
    bad = [n for n, ok in fields if not ok]
    s.reached[fam] += 1
    return None if not bad else '%s: %s' % (fam, ','.join(bad))


def depth_of(s):
    return s.R.pushL['depth']


def weights_fields(cap, s):
    w = s.R.weights
    return [('weights', evec_at(cap, s.sp + 0x2c0, w) and cap.peek(s.sp + 0x2c0) == 16 and
             cap.peek(s.sp + 0x2c8) % 8 == 0)]


def weights_buf(cap, s):
    return ebuf(cap.peek(s.sp + 0x2c8), cap.peek(s.sp + 0x2c0))


def cut_grd(cap):
    """`Grd` (label 71): after the bus grind."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_grind is None:
        return 'Grd reached where the Model fails before it'
    x = cap.x
    d = depth_of(s) + (1 if cut_mut('grd') else 0)
    lay, bl = layouts_fields(cap, s)
    return check('Grd', s, fr_fields(cap, s) + [
        ('ta', x[9] == s.ta), ('res', x[25] == s.res), ('la', x[27] == s.la),
        ('lm', x[23] == s.lo['log_memory']), ('lb', x[8] == s.lo['log_bytecode']), ('alloc', x[26] == ALLOC)] +
        layout_regs(cap, s) + [('depth', cap.peek(s.sp + 0x158) == d)] + lay +
        heap_fields(cap, s, bl, layouts_p(s.lo)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_grind)), ('model', True)])


def cut_wts(cap):
    """`Wts` (label 534): after the sixteen weights and `beta`."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_beta is None:
        return 'Wts reached where the Model fails before it'
    x, p = cap.x, cap.peek
    beta = s.R.beta if not cut_mut('wts') else (s.R.beta[0] ^ 1, s.R.beta[1])
    lay, bl = layouts_fields(cap, s)
    return check('Wts', s, fr_fields(cap, s) + [
        ('ta', x[9] == s.ta), ('res', x[25] == s.res), ('la', x[27] == s.la),
        ('lm', p(s.sp + 0x130) == s.lo['log_memory']), ('lb', p(s.sp + 0x128) == s.lo['log_bytecode']),
        ('alloc', x[26] == ALLOC and p(s.sp + 0x150) == ALLOC + 8)] + layout_regs(cap, s) + [
        ('depth', p(s.sp + 0x158) == depth_of(s)),
        ('beta', (x[14], x[15]) == tuple(beta))] + weights_fields(cap, s) + lay +
        heap_fields(cap, s, bl + weights_buf(cap, s), layouts_p(s.lo) + align_size(256)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_beta)), ('model', True)])


def gkr_slots(cap, s):
    """`GkrSlots`: what every GKR cut keeps; its layouts' blocks."""
    p, x, w, lo = cap.peek, cap.x, s.la_words, s.lo
    lay, bl = layouts_fields(cap, s)
    return [('ta', p(s.sp + 0x160) == s.ta), ('res', x[25] == s.res), ('la', x[27] == s.la),
            ('lm', p(s.sp + 0x130) == lo['log_memory']), ('lb', p(s.sp + 0x128) == lo['log_bytecode']),
            ('beta', (p(s.sp + 0xf8), p(s.sp + 0x100)) == tuple(s.R.beta))] + weights_fields(cap, s) + lay + [
            ('alloc', x[26] == ALLOC and p(s.sp + 0x150) == ALLOC + 8),
            ('push', (x[21], x[19]) == (w[0], len(lo['push']))),
            ('lens', (p(s.sp + 0x108), p(s.sp + 0xd0)) == (len(lo['pull']), len(lo['count'])))], bl


def cut_gkr0(cap):
    """`Gkr0` (label 619): after `shared` and `count`, before the loop."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_count is None:
        return 'Gkr0 reached where the Model fails before it'
    x, p, w = cap.x, cap.peek, s.la_words
    cnt = s.R.count if not cut_mut('gkr0') else (s.R.count[0] ^ 1, s.R.count[1])
    sl, bl = gkr_slots(cap, s)
    return check('Gkr0', s, fr_fields(cap, s) + sl + [
        ('ptrs', (x[20], x[24]) == (w[2], w[4])), ('depth', p(s.sp + 0x158) == depth_of(s)),
        ('shared', (x[8], x[9]) == tuple(s.R.shared)),
        ('count', (x[15], x[16]) == tuple(cnt) and (p(s.sp + 0xf0), p(s.sp + 0xe8)) == tuple(cnt))] +
        heap_fields(cap, s, bl + weights_buf(cap, s), layouts_p(s.lo) + align_size(256)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_count)), ('model', True)])


GKR_CONSTS = {0x48: 0x11111111, 0x50: 0x22222222, 0x58: 0x44444444, 0x60: 0xffffffffaaaaaaab, 0x168: 0x55555555,
              0x170: 0x33333333, 0x178: 0x0f0f0f0f, 0x1d0: 0xff000000, 0x1d8: 0xff00, 0xd8: 0x0555555555555555}


def cut_ginv(cap):
    """`GInv` (label 686): the GKR loop's head with `layer > 0`, the Model's `i`-th head."""
    s = ctx(cap)
    i = s.reached['GInv']
    if not s.ok_read or i >= len(s.R.layers):
        return 'GInv reached past the Model\'s layers'
    lay = s.R.layers[i]
    x, p, w = cap.x, cap.peek, s.la_words
    L = lay['L'] + (1 if cut_mut('ginv') else 0)
    pp, pc = p(s.sp + 0x120), p(s.sp + 0xc0)
    sl, bl = gkr_slots(cap, s)
    d = depth_of(s)
    total = layouts_p(s.lo) + align_size(256) + align_size(48) + gkr_p(d, 0)
    return check('GInv', s, fr_fields(cap, s) + sl + [
        ('consts', all(p(s.sp + o) == v for o, v in GKR_CONSTS.items())),
        ('ptrs', (p(s.sp + 0x98), p(s.sp + 0x90)) == (w[2], w[4])), ('tr', x[9] == s.ta),
        ('count', (p(s.sp + 0xf0), p(s.sp + 0xe8)) == tuple(s.R.count)),
        ('layer', x[12] == L), ('values_len', x[11] == 3 and len(lay['values']) == 3),
        ('values', buf_live(cap, x[13], 3, x[10]) and es_at(cap, x[13], lay['values'])),
        ('point_len', x[8] == len(lay['point'])),
        ('point', buf_live(cap, pp, len(lay['point']), pc) and es_at(cap, pp, lay['point'])),
        ('point_cap', pc == len(lay['point']) + (1 if cut_mut('ptcap') else 0))] +
        [('perm', perm_ok(cap, s, bl + weights_buf(cap, s) + ebuf(x[13], x[10]) + ebuf(pp, pc))),
         ('allocator', allocator_ok(cap)), ('budget', cap.hi + gkr_p(lay['L'], len(lay['point'])) <= s.tau0 + total),
         ('transcript', tr_at(cap, s, s.ta, lay['t0'])), ('model', True)])


def cut_gkr_out(cap):
    """`GkrOut` (label 2071): the loop done, the Model's `verifyGkrRust` value."""
    s = ctx(cap)
    if not s.ok_read or s.R.t_gkr is None:
        return 'GkrOut reached where the Model fails before it'
    x, p, w = cap.x, cap.peek, s.la_words
    pt = s.R.point
    pp, pc = p(s.sp + 0x120), p(s.sp + 0xc0)
    tv = s.R.tv if not cut_mut('gkrout') else s.R.tv[::-1]
    sl, bl = gkr_slots(cap, s)
    spent = layouts_p(s.lo) + align_size(256) + align_size(48) + gkr_p(depth_of(s), 0)
    return check('GkrOut', s, fr_fields(cap, s) + sl + [
        ('ptrs', (x[20], x[24]) == (w[2], w[4])), ('tr', x[9] == s.ta),
        ('count', (p(s.sp + 0xf0), p(s.sp + 0xe8)) == tuple(s.R.count)),
        ('point_len', x[8] == len(pt)), ('point', buf_live(cap, pp, len(pt), pc) and es_at(cap, pp, pt)),
        ('point_cap', pc == len(pt) + (1 if cut_mut('ptcap') else 0)), ('values_len', x[11] == 3 and len(tv) == 3),
        ('values', buf_live(cap, x[23], 3, x[18]) and es_at(cap, x[23], tv))] +
        heap_fields(cap, s, bl + weights_buf(cap, s) + ebuf(x[23], x[18]) + ebuf(pp, pc), spent) + [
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
        ('slot', x[10] == slot), ('lens', True), ('mle_len', x[14] < 64 and x[12] == 1 << x[14]),
        ('apart_mle', apart(x[11], x[12])),
        ('apart_pt', apart(x[13], x[14]))])


# ---- the front's interior (review round 2, R2-2) ----
SMP_K = {269: 0, 284: 1, 380: 7, 476: 13}


def cut_smp(L):
    def cut(cap):
        """`Smp k` (labels 269, 284, 380, 476: `k = 0, 1, 7, 13`): the weights' buffer at `x8`, its first `k` samples
        written, the ground challenge empty (`duplex` next)."""
        s = ctx(cap)
        k = SMP_K[L]
        if not s.ok_read or s.R.t_smp is None or len(s.R.t_smp) <= k:
            return 'Smp reached where the Model fails before it'
        x, p = cap.x, cap.peek
        ws = s.R.weights[:k]
        lay, bl = layouts_fields(cap, s)
        kk = k + (1 if cut_mut('smp') else 0)
        return check('Smp', s, fr_fields(cap, s) + [
            ('ta', x[9] == s.ta), ('res', x[25] == s.res), ('la', x[27] == s.la),
            ('lm', p(s.sp + 0x130) == s.lo['log_memory']), ('lb', p(s.sp + 0x128) == s.lo['log_bytecode']),
            ('alloc', x[26] == ALLOC and p(s.sp + 0x150) == ALLOC + 8)] + layout_regs(cap, s) + [
            ('depth', p(s.sp + 0x158) == depth_of(s)), ('one', k != 0 or x[23] == 1),
            ('buf', x[8] % 8 == 0), ('weights', es_at(cap, x[8], s.R.weights[:kk]) and len(ws) == k)] + lay +
            heap_fields(cap, s, bl + ebuf(x[8], 16), layouts_p(s.lo) + align_size(256)) + [
            ('transcript', tr_at(cap, s, s.ta, s.R.t_smp[k])), ('empty', p(s.ta) == 0), ('model', True)])
    return cut


def layer_of(s, name):
    i = s.reached['GInv'] - 1
    if not s.ok_read or i < 0 or i >= len(s.R.layers):
        return None, '%s reached outside the Model\'s layers' % name
    return s.R.layers[i], None


def opt_es_at(cap, a, es):
    """`OptEAtH` of `some e` for each `e`, 24 bytes apart."""
    return all(cap.peek(a + 24 * k) == 1 and e_at(cap, a + 24 * k + 8, e) for k, e in enumerate(es))


def layer_fields(cap, s, lay, head, eqp):
    """`LSlots`: what the layer's parts keep: the GKR's frame words (`head` says where `res`, `la`, the allocator
    and the push words are), the constants, the pull and count pointers, `count`, the layer, its values, point and
    equalities (at `eqp`), the combiner's low limb."""
    p, x, sp, w, lo = cap.peek, cap.x, s.sp, s.la_words, s.lo
    lay_f, bl = layouts_fields(cap, s)
    get = lambda loc: x[loc] if isinstance(loc, int) else p(sp + int(loc[1:], 16))
    plen = len(lay['point'])
    f = [('ta', p(sp + 0x160) == s.ta), ('res', get(head[0]) == s.res), ('la', get(head[1]) == s.la),
         ('lm', p(sp + 0x130) == lo['log_memory']), ('lb', p(sp + 0x128) == lo['log_bytecode']),
         ('beta', (p(sp + 0xf8), p(sp + 0x100)) == tuple(s.R.beta))] + weights_fields(cap, s) + lay_f + [
        ('alloc', get(head[2]) == ALLOC and p(sp + 0x150) == ALLOC + 8),
        ('push', (get(head[3]), get(head[4])) == (w[0], len(lo['push']))),
        ('lens', (p(sp + 0x108), p(sp + 0xd0)) == (len(lo['pull']), len(lo['count']))),
        ('consts', all(p(sp + o) == v for o, v in GKR_CONSTS.items())),
        ('ptrs', (p(sp + 0x98), p(sp + 0x90)) == (w[2], w[4])),
        ('count', (p(sp + 0xf0), p(sp + 0xe8)) == tuple(s.R.count)),
        ('layer', p(sp + 0x158) == lay['L'] and p(sp + 0x78) == lay['L'] % 2),
        ('values', buf_live(cap, p(sp + 0xb0), 3, p(sp + 0xb8)) and es_at(cap, p(sp + 0xb0), lay['values'])),
        ('point', buf_live(cap, p(sp + 0x120), plen, p(sp + 0xc0)) and es_at(cap, p(sp + 0x120), lay['point'])),
        ('eqs', p(sp + 0x80) == plen and p(sp + 0x88) == plen and eqp % 8 == 0 and
         (plen == 0 or vbuf(24, eqp, plen)[0] in live_set(cap)) and opt_es_at(cap, eqp, lay['point'])),
        ('comb_lo', p(sp + 0xa0) == lay['combiner'][0])]
    own = bl + weights_buf(cap, s) + ebuf(p(sp + 0xb0), p(sp + 0xb8)) + ebuf(p(sp + 0x120), p(sp + 0xc0)) + \
        vbuf(24, eqp, plen)
    return f, own


def layer_heap(cap, s, lay, own, k):
    """`LHeap`: the live set the entry's and `own`; the top within `GInv`'s raised by the layer's first `k` parts."""
    total = layouts_p(s.lo) + align_size(256) + align_size(48) + gkr_p(depth_of(s), 0)
    L, plen = lay['L'], len(lay['point'])
    return [('perm', perm_ok(cap, s, own)), ('allocator', allocator_ok(cap)),
            ('budget', cap.hi + gkr_p(L, plen) <= s.tau0 + total + sum(layer_parts(L, plen)[:k]))]


REG_HEAD = (25, 27, 26, 21, 19)


def cut_sc(cap):
    """`Sc` (label 766): after the layer's combiner and sumcheck; its result at `sp + 0x3c0` (`x`, capacity `plen`,
    and the claim), the equalities at `x18`, the combiner's high limb in `x22`."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Sc')
    if r or lay.get('t_sc') is None:
        return r or 'Sc reached where the Model fails before it'
    x, p, sp = cap.x, cap.peek, s.sp
    plen = len(lay['point'])
    f, own = layer_fields(cap, s, lay, REG_HEAD, x[18])
    xs = lay['x'] if not cut_mut('lsc') else lay['x'][1:]
    return check('Sc', s, fr_fields(cap, s) + f + [
        ('tr', x[8] == s.ta), ('comb_hi', x[22] == lay['combiner'][1]),
        ('x', p(sp + 0x3c0) == plen and p(sp + 0x3d0) == len(xs) == plen and
         buf_live(cap, p(sp + 0x3c8), plen, plen) and es_at(cap, p(sp + 0x3c8), xs) and x[16] == p(sp + 0x3c8) and
         p(sp + 0xa8) == plen),
        ('claim', (p(sp + 0x3d8), p(sp + 0x3e0)) == tuple(lay['claim'])),
        ('held', x[23] == 1 << lay['step'] and x[24] == M64)] +
        layer_heap(cap, s, lay, own + ebuf(p(sp + 0x3c8), plen), 2) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_sc'])), ('model', True)])


def x_fields(cap, s, lay):
    p, sp = cap.peek, s.sp
    plen = len(lay['point'])
    return [('x', p(sp + 0xa8) == plen and buf_live(cap, p(sp + 0xe0), plen, plen) and
             es_at(cap, p(sp + 0xe0), lay['x']))]


def cut_ch1(cap):
    """`Ch1` (label 851): the first child pulled (`sp + 0x3c0`, its pointer also at `sp + 0x148`, `2^step` scalars,
    the collected capacity),
    the claim at `sp + 0x28`, `x20`, the combiner's high limb at `sp + 0x30`."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Ch1')
    if r or lay.get('t_child0') is None:
        return r or 'Ch1 reached where the Model fails before it'
    x, p, sp = cap.x, cap.peek, s.sp
    n = 1 << lay['step']
    f, own = layer_fields(cap, s, lay, (25, 27, 26, 21, '@0x38'), p(sp + 0x40))
    ch = lay['children'][0] if not cut_mut('ch') else lay['children'][0][1:]
    return check('Ch1', s, fr_fields(cap, s) + f + x_fields(cap, s, lay) + [
        ('comb_hi', p(sp + 0x30) == lay['combiner'][1]), ('claim', (p(sp + 0x28), x[20]) == tuple(lay['claim'])),
        ('child', p(sp + 0x3c0) == caps(n)[-1] and p(sp + 0x3d0) == n and p(sp + 0x3c8) == p(sp + 0x148) and
         len(ch) == n and buf_live(cap, p(sp + 0x148), n, caps(n)[-1]) and es_at(cap, p(sp + 0x148), ch)),
        ('n', x[24] == n and p(sp + 0xc8) == 1),
        ('held', x[8] == 1 and x[9] == n and x[18] == caps(n)[-1] and x[19] == 0 and x[22] == M64 and
         x[23] == lay['combiner'][0])] +
        layer_heap(cap, s, lay, own + ebuf(p(sp + 0xe0), len(lay['point'])) + ebuf(p(sp + 0x148), caps(n)[-1]), 3) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_child0'])), ('model', True)])


def children_fields(cap, s, lay):
    """The children `Vec<Vec<E>>` at `sp + 0x148` (capacity `sp + 0x70`, three), each `2^step` scalars."""
    p, sp = cap.peek, s.sp
    n = 1 << lay['step']
    cp = p(sp + 0x148)
    ok = p(sp + 0xc8) == 3 and p(sp + 0x70) >= 3 and cp % 8 == 0
    bufs = vbuf(24, cp, p(sp + 0x70))
    for c, ch in enumerate(lay['children']):
        a = cp + 24 * c
        ok = ok and p(a + 16) == n == len(ch) and buf_live(cap, p(a + 8), n, p(a)) and es_at(cap, p(a + 8), ch)
        bufs += ebuf(p(a + 8), p(a))
    if cut_mut('chk'):
        ok = ok and p(sp + 0xc8) == 4
    return [('children', ok)], bufs


def cut_chk(cap):
    """`Chk` (label 937): the three children pulled."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Chk')
    if r or lay.get('t_child2') is None:
        return r or 'Chk reached where the Model fails before it'
    x, p, sp = cap.x, cap.peek, s.sp
    f, own = layer_fields(cap, s, lay, REG_HEAD, p(sp + 0x40))
    cf, cb = children_fields(cap, s, lay)
    return check('Chk', s, fr_fields(cap, s) + f + x_fields(cap, s, lay) + [
        ('comb_hi', p(sp + 0x30) == lay['combiner'][1]), ('claim', (p(sp + 0x28), x[20]) == tuple(lay['claim']))] +
        cf + [('held', x[22] == 3 and x[23] == lay['combiner'][0] and x[24] == M64)] +
        layer_heap(cap, s, lay, own + ebuf(p(sp + 0xe0), len(lay['point'])) + cb, 6) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_child2'])), ('model', True)])


MEM_HEAD = ('@0x10', '@0x8', '@0x68', '@0x18', '@0x38')


def prods_common(cap, s, lay, name):
    p, sp, x = cap.peek, s.sp, cap.x
    f, own = layer_fields(cap, s, lay, MEM_HEAD, p(sp + 0x40))
    cf, cb = children_fields(cap, s, lay)
    return f + x_fields(cap, s, lay) + [
        ('comb_hi', p(sp + 0x30) == lay['combiner'][1]),
        ('claim', (p(sp + 0x28), p(sp + 0x20)) == tuple(lay['claim']))] + cf, \
        own + ebuf(p(sp + 0xe0), len(lay['point'])) + cb


# The carry-less product's masks, each in a register and a frame slot.
PROD_MASKS = ((23, 0x1e0, 0x1111111111111111), (22, 0x1e8, 0x2222222222222222), (19, 0x1f8, 0x4444444444444444),
              (8, 0x1f0, 0x8888888888888888))


def cut_prod(cap):
    """`Prod c k` (label 1013): the checked products' loop, child `c`, value `k`: the products so far at
    `sp + 0x110` (capacity three), the accumulator in `x5`, `x28`."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Prod')
    if r or lay.get('products') is None:
        return r or 'Prod reached where the Model does not check'
    n = 1 << lay['step']
    if not hasattr(s, 'prod_seen'):
        s.prod_seen = collections.Counter()
    i = s.reached['GInv'] - 1
    h = s.prod_seen[i]
    s.prod_seen[i] += 1
    c, k = divmod(h, n)
    if c >= 3:
        return 'Prod reached past the children'
    x, p, sp = cap.x, cap.peek, s.sp
    acc = VM.ONE
    for v in lay['children'][c][:k]:
        acc = VM.emul(acc, v)
    acc = mstep('prod', acc)
    a = p(sp + 0x148) + 24 * c
    f, own = prods_common(cap, s, lay, 'Prod')
    return check('Prod', s, fr_fields(cap, s) + f + [
        ('products', p(sp + 0x118) == 3 and p(sp + 0x110) % 8 == 0 and es_at(cap, p(sp + 0x110), lay['products'][:c])),
        ('acc', (x[5], x[28]) == tuple(acc)),
        ('cursor', x[12] == p(a + 8) + 16 * (k + cut_mut('cursor')) + 8 and p(sp + 0x180) == p(a + 8) + 16 * n + 8 and
         p(sp + 0x140) == c and p(sp + 0x138) == 16 * c),
        ('masks', all(x[r] == v and p(sp + o) == v for r, o, v in PROD_MASKS) and x[20] == p(sp + 0x1d0) and
         x[25] == p(sp + 0x1d8) and x[21] == 0xff0000)] +
        layer_heap(cap, s, lay, own + ebuf(p(sp + 0x110), 3), 7) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_child2'])), ('model', True)])


def cut_prods(cap):
    """`Prods` (label 1778): the three products at `x18` (`x9 = 3`, also at `sp + 0x110`)."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Prods')
    if r or lay.get('products') is None:
        return r or 'Prods reached where the Model does not check'
    x, p, sp = cap.x, cap.peek, s.sp
    pr = lay['products'] if not cut_mut('prods') else lay['products'][::-1]
    f, own = prods_common(cap, s, lay, 'Prods')
    return check('Prods', s, fr_fields(cap, s) + f + [
        ('products', x[9] == 3 and x[18] == p(sp + 0x110) and buf_live(cap, x[18], 3, 3) and es_at(cap, x[18], pr))] +
        layer_heap(cap, s, lay, own + ebuf(x[18], 3), 7) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_child2'])), ('model', True)])


def cut_ys(cap):
    """`Ys` (label 1843): `y` at `x9` (`step` of them, `16 step` bytes at `sp + 0x1f0`, `step` at `sp + 0x1f8`)."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Ys')
    if r or lay.get('t_y') is None:
        return r or 'Ys reached where the Model fails before it'
    x, p, sp = cap.x, cap.peek, s.sp
    st = lay['step']
    y = lay['y'] if not cut_mut('ys') else lay['y'][1:]
    f, own = layer_fields(cap, s, lay, REG_HEAD, p(sp + 0x40))
    cf, cb = children_fields(cap, s, lay)
    return check('Ys', s, fr_fields(cap, s) + f + x_fields(cap, s, lay) + cf + [
        ('y', p(sp + 0x1f8) == st and p(sp + 0x1f0) == 16 * st and len(y) == st and buf_live(cap, x[9], st, st) and
         es_at(cap, x[9], y)), ('n', x[22] == 3)] +
        layer_heap(cap, s, lay, own + ebuf(p(sp + 0xe0), len(lay['point'])) + cb + ebuf(x[9], st), 8) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_y'])), ('model', True)])


def cut_vals(cap):
    """`Vals` (label 1946): the new values at `x10` (`x13 = 3`, capacity `x18`), `y` at `x9`."""
    s = ctx(cap)
    lay, r = layer_of(s, 'Vals')
    if r or lay.get('values_out') is None:
        return r or 'Vals reached where the Model fails before it'
    x, p, sp = cap.x, cap.peek, s.sp
    st = lay['step']
    vs = lay['values_out'] if not cut_mut('vals') else lay['values_out'][::-1]
    f, own = layer_fields(cap, s, lay, (25, 27, 26, 21, 24), p(sp + 0x40))
    cf, cb = children_fields(cap, s, lay)
    return check('Vals', s, fr_fields(cap, s) + f + x_fields(cap, s, lay) + cf + [
        ('y', p(sp + 0x1f8) == st and buf_live(cap, x[9], st, st) and es_at(cap, x[9], lay['y'])),
        ('vals', x[13] == 3 and buf_live(cap, x[10], 3, x[18]) and es_at(cap, x[10], vs)),
        ('held', x[8] == p(sp + 0x120) and x[12] == p(sp + 0xe0) and p(sp + 0x1e8) == 72 and
         p(sp + 0x1f0) == 16 * st)] +
        layer_heap(cap, s, lay, own + ebuf(p(sp + 0xe0), len(lay['point'])) + cb + ebuf(x[9], st) +
                   ebuf(x[10], x[18]), 12) + [
        ('transcript', tr_at(cap, s, s.ta, lay['t_y'])), ('model', True)])


# ---- the front's `Err` exits ----
def err_common(cap, s):
    """`ErrCommon`: the frame (`FrE`), the Model's failure without a panic, the allocator (`x26`), the layouts; their
    blocks."""
    x = cap.x
    lay, bl = layouts_fields(cap, s)
    model = s.R.fail is not None and s.R.fail[0] == 'err'
    return fre_fields(cap, s) + [('model', model), ('alloc', x[26] == ALLOC)] + lay, bl


def err_word(w):
    """`ErrWordOk`'s bound on a payload's discriminant `w` (`cut-errword` asks the opposite)."""
    return (w < ERR_VARIANTS) != cut_mut('errword')


def err_gate(cap, name):
    s = ctx(cap)
    if not s.ok_read or s.R.fail is None:
        return s, '%s reached where the Model does not fail' % name
    return s, None


def cut_err_out(cap):
    """`ErrOut` (label 186): an `Err` before the weights (the bus grind's); the tag word in `x11`, the payload's
    discriminant in `x10` (`ErrWordOk`'s bound); the layouts left."""
    s, r = err_gate(cap, 'ErrOut')
    if r:
        return r
    f, bl = err_common(cap, s)
    return check('ErrOut', s, f + [('res', cap.x[25] == s.res),
                                   ('tag', cap.x[11] == ERR ^ (1 if cut_mut('err') else 0)),
                                   ('word', err_word(cap.x[10]))] +
                 heap_fields(cap, s, bl, s.P))


def cut_err_g(cap):
    """`ErrG` (label 2078): the GKR's `Err`, its payload in `x16`, `x15`; `ALLOC + 8` at `sp + 0x150`; the layouts
    and the weights left."""
    s, r = err_gate(cap, 'ErrG')
    if r:
        return r
    f, bl = err_common(cap, s)
    return check('ErrG', s, f + [('res', cap.x[25] == s.res), ('word', err_word(cap.x[16])),
                                 ('alloc8', cap.peek(s.sp + 0x150) == ALLOC + 8)] +
                 weights_fields(cap, s) + heap_fields(cap, s, bl + weights_buf(cap, s), s.P))


def cut_err_g2(cap):
    """`ErrG2` (label 2083): an `Err` written to the slot (every `Err` after the weights passes here); `x10` the
    allocator's `ALLOC + 8`; the layouts and the weights left."""
    s, r = err_gate(cap, 'ErrG2')
    if r:
        return r
    f, bl = err_common(cap, s)
    return check('ErrG2', s, f + [('written', cap.peek(s.res) == ERR), ('word', err_word(cap.peek(s.res + 8))),
                                  ('a0', cap.x[10] == ALLOC + 8)] +
                 weights_fields(cap, s) + heap_fields(cap, s, bl + weights_buf(cap, s), s.P))


def child_bufs(cap, ptr, n):
    out = []
    for k in range(n):
        out += ebuf(cap.peek(ptr + 24 * k + 8), cap.peek(ptr + 24 * k))
    return out


def layer_err_rest(cap, s, L):
    """`layerErrRest L`: the GKR layer's blocks left at its `Err` exit `L`, as the frees after `L` release them."""
    p, x, sp = cap.peek, cap.x, s.sp

    def tail(eqp):
        return vbuf(24, eqp, p(sp + 0x80)) + ebuf(p(sp + 0x120), p(sp + 0xc0)) + ebuf(p(sp + 0xb0), p(sp + 0xb8))

    def at2603():
        return ebuf(p(sp + 0xe0), p(sp + 0xa8)) + tail(p(sp + 0x40))
    if L == 2355:
        return tail(x[18])
    if L == 2603:
        return at2603()
    if L == 2482:
        return child_bufs(cap, p(sp + 0x148), x[18] + 1) + vbuf(24, p(sp + 0x148), x[11]) + at2603()
    return (ebuf(x[18], x[9]) + child_bufs(cap, p(sp + 0x148), x[22]) + vbuf(24, p(sp + 0x148), p(sp + 0x70)) +
            at2603())


STREAM_EXHAUSTED = 2   # `VerifierError::StreamExhausted`'s tag, `NextScalarsC`'s `Err` word 1


def cut_err_l(L):
    def cut(cap):
        """`ErrL` (labels 2355, 2461, 2482, 2603): a GKR layer's `Err` (the sumcheck's, `GkrLayer`, a child's
        `next_scalars`, the first child's); `ALLOC + 8` at `sp + 0x150`, the first child's buffer in `x14` at 2603
        and 2482, the error word `StreamExhausted` in `x19` at 2482; the layouts, the weights and the layer's blocks
        left; at 2482 and 2461 the children within their capacity (`kids`)."""
        s, r = err_gate(cap, 'ErrL')
        if r:
            return r
        f, bl = err_common(cap, s)
        rest = layer_err_rest(cap, s, L)
        if cut_mut('errl'):
            rest = rest[1:]
        x14 = L not in (2603, 2482) or cap.x[14] == cap.peek(s.sp + 0xe0)
        code = STREAM_EXHAUSTED + cut_mut('stream')
        stream = L != 2482 or cap.x[19] == code
        word = (L != 2355 or err_word(cap.x[16])) and (L != 2603 or err_word(cap.peek(s.sp + 0x148)))
        # `kids`: the children the free loop at 2492 (2573) reads, within the children's capacity; `cut-kids` takes
        # that count to be the capacity plus one
        kcap = {2482: cap.x[11], 2461: cap.peek(s.sp + 0x70)}.get(L)
        kn = {2482: cap.x[18] + 1, 2461: cap.x[22]}.get(L)
        if kcap is not None and cut_mut('kids'):
            kn = kcap + 1
        kids = kcap is None or kn <= kcap
        return check('ErrL', s, f + [('res', cap.x[25] == s.res), ('alloc8', cap.peek(s.sp + 0x150) == ALLOC + 8),
                                     ('x14', x14), ('stream', stream), ('word', word)] + weights_fields(cap, s) +
                     heap_fields(cap, s, bl + weights_buf(cap, s) + rest, s.P) + [('kids', kids)])
    return cut


# ---- after the GKR (`Cut.lean`'s second half) ----
from contracts import bus_b1 as B1, bus_b2 as B2


class SiteCall:
    """A callee's view of a call site: the caller's registers (the callee's entry ones but `ra`), its `sp`."""

    def __init__(self, cap):
        self.cap = self.emu = cap
        self.regs, self.sp, self.tau, self.data = list(cap.x), cap.x[2], cap.hi, None

    def region(self, p, n):
        return self.cap.region(p, n, self.sp)


def callee_pre(cap, con):
    """The callee's `Pre` twin at this call site, and its `snap` (the arguments it reads), or None."""
    c = SiteCall(cap)
    if con.pre(c) is not None:
        return False, None
    return True, con.snap(c)


def norm_form(f):
    return [(list(m), tuple(c)) for m, c in f]


def norm_forms(fss):
    return [[norm_form(f) for f in row] for row in fss]


def mstep(fam, v):
    """`v` perturbed under the family's mutation (an `E`'s low limb flipped)."""
    return (v[0] ^ 1, v[1]) if cut_mut(fam) else tuple(v)


def blocks_live(cap, bs):
    lv = live_set(cap)
    return all(b in lv for b in bs)


def kept_fields(cap, s, values_cap):
    """`Kept`: what the post-GKR cuts keep until the result's copy: the weights, the point (`Vec` at `0x2d8`, capacity
    its length), the tree values (`0x140`, three, capacity `values_cap`)."""
    p, R = cap.peek, s.R
    pt = R.point
    return weights_fields(cap, s) + [
        ('point', evec_at(cap, s.sp + 0x2d8, pt) and p(s.sp + 0x2d8) == len(pt)),
        ('values', buf_live(cap, p(s.sp + 0x140), 3, values_cap) and es_at(cap, p(s.sp + 0x140), R.tv))]


def head_fields(cap, s, late=False):
    """`Hd`: the transcript's, the slot's and the layout's addresses, the allocator's static, the two logs and
    `beta`, as the parts from label 2121 to 2747 keep them: `res` in `x25` and `la` in `x27` before label 2338, at
    `sp + 0x10` and in `x21` after it."""
    p, x = cap.peek, cap.x
    res = p(s.sp + 0x10) if late else x[25]
    la = x[21] if late else x[27]
    return [('ta', p(s.sp + 0x160) == s.ta), ('res', res == s.res), ('la', la == s.la),
            ('alloc', x[26] == ALLOC and p(s.sp + 0x150) == ALLOC + 8),
            ('lm', p(s.sp + 0x130) == s.lo['log_memory']), ('lb', p(s.sp + 0x128) == s.lo['log_bytecode']),
            ('beta', (p(s.sp + 0xf8), p(s.sp + 0x100)) == tuple(s.R.beta))]


def memory_fields(cap, s):
    return [('memory', evec_at(cap, s.sp + 0x2f0, s.R.memory) and cap.peek(s.sp + 0x2f0) == B2.caps(2)[-1])]


def claims_fields(cap, s, want=None):
    got, bs = RD.claims(cap, s.sp + 0x308)
    want = [(c, list(pt), tuple(v)) for c, pt, v in (s.R.claims if want is None else want)]
    got = [(c, list(pt), tuple(v)) for c, pt, v in got]
    return [('claims', got == want and cap.peek(s.sp + 0x308) == 4 and blocks_live(cap, bs))]


def fin_fields(cap, s):
    """`mf` (`x23`, `sp + 0x1e8`) and `bf` (`sp + 0x1f0`) as labels 2293 to 2716 keep them."""
    p = cap.peek
    return [('mf', (cap.x[23], p(s.sp + 0x1e8)) == tuple(s.R.memory_final)),
            ('bf', (p(s.sp + 0x1f0), p(s.sp + 0x1f8)) == tuple(s.R.bytecode_final))]


def share_fields(cap, s):
    p, R = cap.peek, s.R
    return [('mi', (p(s.sp + 0x320), p(s.sp + 0x328)) == tuple(R.mi)),
            ('bi', (p(s.sp + 0x330), p(s.sp + 0x338)) == tuple(R.bi)),
            ('share', (p(s.sp + 0x340), p(s.sp + 0x348)) == tuple(R.share))]


def slot_point_fields(cap, s):
    p = cap.peek
    return [('slot_point', p(s.sp + 0xb0) == 4 and buf_live(cap, p(s.sp + 0xb8), 4, 4) and
             es_at(cap, p(s.sp + 0xb8), s.R.slot_point))]


def bpoint_fields(cap, s):
    bp = s.R.bpoint
    return [('bpoint', evec_at(cap, s.sp + 0x350, bp) and cap.peek(s.sp + 0x350) == len(bp))]


def rget(rec, k):
    """A `Rec` field, set as a key or as an attribute."""
    return vars(rec)[k] if k in vars(rec) else rec.get(k)


def rhas(rec, k):
    return k in vars(rec) or k in rec


def need(s, key, name):
    if not s.ok_read or rget(s.R, key) is None:
        return '%s reached where the Model fails before it' % name
    return None



def evbuf(cap, a):
    """The buffer of the `Vec<E>` whose header is at `a`."""
    return ebuf(cap.peek(a + 8), cap.peek(a))


POST_STAGES = ['mem', 'fin', 'cl', 'bs', 'bp']


def post_own(cap, s, stage, vals):
    """`postOwn`: the blocks a post-GKR cut names, in the order the parts allocate them: the layouts', the
    weights', the point's (`sp + 0x2d8`), the tree values' (`vals`: pointer, capacity), then from `fin` on `memory`'s
    (`sp + 0x2f0`), from `cl` on the claims' (`sp + 0x308`), from `bs` on the sumcheck point's (`sp + 0xb0`), from
    `bp` on `bytecode_point`'s (`sp + 0x350`)."""
    sp = s.sp
    _, bl = layouts_fields(cap, s)
    own = bl + weights_buf(cap, s) + evbuf(cap, sp + 0x2d8) + ebuf(*vals)
    n = POST_STAGES.index(stage)
    if n >= 1:
        own += evbuf(cap, sp + 0x2f0)
    if n >= 2:
        own += RD.claims(cap, sp + 0x308)[1]
    if n >= 3:
        own += ebuf(cap.peek(sp + 0xb8), cap.peek(sp + 0xb0))
    if n >= 4:
        own += evbuf(cap, sp + 0x350)
    return own


def side_own(cap, s, k0, totals=True):
    """`sideOwn`: `post_own`'s `bp` blocks, the records' fingerprints of the sides from `k0` on, the forms', the
    totals'."""
    sp, p = s.sp, cap.peek
    own = post_own(cap, s, 'bp', (p(sp + 0x140), p(sp + 0xc0)))
    for k in range(k0, 3):
        own += evbuf(cap, sp + 0x3d0 + 80 * k)
    own += RD.form_vecs(cap, sp + 0x3a8)[1]
    if totals:
        own += evbuf(cap, sp + 0x390)
    return own


def vals_c(cap, s):
    """The tree values' pointer and capacity from label 2293 on (`sp + 0x140`, `sp + 0xc0`)."""
    return cap.peek(s.sp + 0x140), cap.peek(s.sp + 0xc0)


def loop_own(cap, s, k):
    """`loopOwn`: `side_own` from side `k` on, and the block loop's three buffers: the framework selectors
    (`sp + 0xf8`, capacity `sp + 0x4d8`), the table selectors (`sp + 0x178`, capacity `sp + 0x4f0`), the shifted
    fingerprints (`sp + 0xd0`, capacity `sp + 0x508`)."""
    p, sp = cap.peek, s.sp
    return side_own(cap, s, k) + ebuf(p(sp + 0xf8), p(sp + 0x4d8)) + ebuf(p(sp + 0x178), p(sp + 0x4f0)) + \
        ebuf(p(sp + 0xd0), p(sp + 0x508))


def blocks_in(s, pP, pL, qP, qL, cP, cL):
    """`BlocksIn`: the push, pull and count blocks' pointers and lengths (the side records' words)."""
    w, lo = s.la_words, s.lo
    return ('blocks', (pP, pL, qP, qL, cP, cL) ==
            (w[0], len(lo['push']), w[2], len(lo['pull']), w[4], len(lo['count'])))


def late_fields(cap, s):
    """The words `Bs`, `Bp`, `Chkd` keep for the side records: the blocks (push at `sp + 0x18`) and `|values|`."""
    p, sp = cap.peek, s.sp
    return [blocks_in(s, p(sp + 0x18), p(sp + 0x38), p(sp + 0x98), p(sp + 0x108), p(sp + 0x90), cap.x[22]),
            ('values_len', p(sp + 0xf0) == 3)]


# -- `¬ VerifyBusBalanceFail`'s pieces (`FailSplit.lean`), as the cuts from `Fin` on carry them --
def eval_fail(s):
    """`tb.checked = true ∧ EvaluateFail bc (V.bpoint l)`: the transcript's `checked` after `bytecode_value`, and
    `Bytecode::evaluate`'s panic at `bytecode_point` (`evaluate_ref`'s `'panic'`)."""
    return bool(s.R.t_bv[-1]) and B2.evaluate_ref(s.bc[0], s.bc[1], s.R.bpoint)[0] == 'panic'


def early_fields(s, n):
    """The early checks' negations, each its field: `Fin` the point's two slices, `Cl` to `Bp` also `memory`'s
    length, `Chkd` also `Bytecode::evaluate`'s panic."""
    R, lo = s.R, s.lo
    f = [('pt_mem', not len(R.point) < lo['log_memory']), ('pt_bc', not len(R.point) < lo['log_bytecode'])]
    if n >= 3:
        # `cut-nofail`: the twin takes `memory` to be shorter than two (each `mem_len`, `early`, `no_fail`)
        f.append(('mem_len', not len(R.memory) < (2 + len(R.memory) if cut_mut('nofail') else 2)))
    if n >= 4:
        f.append(('eval', not eval_fail(s)))
    return f


def early_fail(s):
    """`EarlyFail` at the Model's values."""
    return not all(ok for _, ok in early_fields(s, 4))


def block_fail(s, k, forms, b):
    """`BlockFail tables point forms k sw beta b`: `forms[owner]`, `forms[owner][side]`, `side_weights[slot]`,
    `tables[owner]`, `point[..log_rows]`, `Form::evaluate`'s column, `forms` the side's at its start."""
    return not all(ok for _, ok in blk_fields(s, k, forms, b, 6))


def blk_fields(s, k, forms, b, n):
    """Block `b`'s checks taken so far, each its field: the first `n` of `BlockFail`'s disjuncts, negated."""
    lo = s.lo
    _, _, _, sw, beta = side_args(s, k)
    o = b['owner']
    row = forms[o] if o < len(forms) else []
    pad = lo['tables'][o] if o < len(lo['tables']) else []
    bf = VM.block_form(b['coords'], sw, beta)
    f = [('blk_owner', not len(forms) <= o), ('blk_side', not len(row) <= k),
         # `cut-sidesok`: the twin takes every block to have more coordinates than side weights (each `blk_coords`,
         # `blocks_ok` after a block, `sides_ok` after a side, `no_fail`)
         ('blk_coords', not len(sw) < len(b['coords']) + (len(sw) + 1 if cut_mut('sidesok') else 0)),
         ('blk_table', not len(lo['tables']) <= o),
         ('blk_rows', not len(s.R.point) < b['log_rows']),
         ('blk_eval', not any(i >= len(pad) for m, _ in bf for i in m))]
    return f[:n]


def side_fail(s, k):
    """`SideFailAt` at side `k`: its head's (`known`'s `dot`; `eq_eval`'s lengths always agree), a block's among the
    first `|tables placements|`, or `tree_values[side]`."""
    S = s.R.sides[k]
    blocks, sl = side_args(s, k)[:2]
    return (S.known is None or any(block_fail(s, k, S.forms0, b) for b in blocks[:len(sl['tables'])]) or
            len(s.R.tv) <= k)


def side_nf(s, k, forms, j, b=None, n=0):
    """The side and block cuts' fields: `early`, `sides_ok` (the sides before `k`), `blocks_ok` (side `k`'s first
    `j` blocks from its forms `forms`), and block `b`'s first `n` checks."""
    blocks = side_args(s, k)[0]
    f = [('early', not early_fail(s)), ('sides_ok', not any(side_fail(s, i) for i in range(k)))]
    if j is not None:
        f.append(('blocks_ok', not any(block_fail(s, k, forms, bb) for bb in blocks[:j])))
    return f + (blk_fields(s, k, forms, b, n) if n else [])


def ok_fail_fields(cap, s):
    """`OkOut`'s `claims_cap` (the result's claims capacity, `4`; `cut-claimscap` expects `3`) and `no_fail` (by
    `vbbFail_split`: no early panic and no side's)."""
    want = 3 if cut_mut('claimscap') else 4
    return [('claims_cap', cap.peek(s.res + 0) == want),
            ('no_fail', not (early_fail(s) or any(side_fail(s, i) for i in range(3))))]


def cut_mem(cap):
    """`Mem` (label 2121): the GKR done and `count != 0` checked; the values at `x23` (capacity `x18`)."""
    s = ctx(cap)
    r = need(s, 't_gkr', 'Mem')
    if r or s.R.fail == ('err', 'BusCountZero'):
        return r or 'Mem reached where count is zero'
    x, p = cap.x, cap.peek
    pt = s.R.point
    return check('Mem', s, fr_fields(cap, s) + head_fields(cap, s) + weights_fields(cap, s) + [
        ('point', evec_at(cap, s.sp + 0x2d8, pt) and p(s.sp + 0x2d8) == len(pt)),
        ('point_len', x[12] == len(pt)),
        ('values', x[11] == 3 and buf_live(cap, x[23], 3, x[18]) and es_at(cap, x[23], s.R.tv)),
        ('count', (p(s.sp + 0xf0), p(s.sp + 0xe8)) == mstep('mem', s.R.count)), ('tr', x[9] == s.ta),
        blocks_in(s, x[21], x[19], x[20], p(s.sp + 0x108), x[24], x[22]),
        ('count_len', p(s.sp + 0xd0) == len(s.lo['count'])), ('point_ptr', p(s.sp + 0x120) == p(s.sp + 0x2e0))] +
        layouts_fields(cap, s)[0] +
        heap_fields(cap, s, post_own(cap, s, 'mem', (x[23], x[18])), spent_to(s, 4)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_gkr)), ('model', True)])


def cut_fin(cap):
    """`Fin` (label 2208): after `memory`, `memory_final` (`x23`, `x8`), `bytecode_final` (`x12`, `x11`)."""
    s = ctx(cap)
    r = need(s, 't_bf', 'Fin')
    if r:
        return r
    x = cap.x
    return check('Fin', s, fr_fields(cap, s) + head_fields(cap, s) + kept_fields(cap, s, x[18]) +
                 memory_fields(cap, s) + [
        ('mf', (x[23], x[8]) == mstep('fin', s.R.memory_final)), ('bf', (x[12], x[11]) == tuple(s.R.bytecode_final)),
        blocks_in(s, x[21], x[19], x[20], cap.peek(s.sp + 0x108), x[24], x[22]),
        ('values_len', cap.peek(s.sp + 0xf0) == 3), ('point_ptr', cap.peek(s.sp + 0x120) == cap.peek(s.sp + 0x2e0))] +
        layouts_fields(cap, s)[0] +
        heap_fields(cap, s, post_own(cap, s, 'fin', (cap.peek(s.sp + 0x140), x[18])), spent_to(s, 5)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bf)), ('model', True)] + early_fields(s, 2))


def cut_trymap_call(cap):
    """`TryMapCall` (label 2228): `[0, 1].try_map(closure 1)`, its result at `sp + 0x3c0`, the captures at
    `sp + 0x520`; `TryMapPre` of the memory point and `memory`."""
    s = ctx(cap)
    r = need(s, 't_bf', 'TryMapCall')
    if r:
        return r
    x, p, sp = cap.x, cap.peek, s.sp
    lm = s.lo['log_memory'] + (1 if cut_mut('trymap') else 0)
    ok, data = callee_pre(cap, B1.TryMapC())
    return check('TryMapCall', s, fr_fields(cap, s) + [
        ('slot', x[10] == sp + 0x3c0), ('cols', x[11] == 0 and x[12] == 1), ('caps', x[13] == sp + 0x520),
        ('cap_low', p(x[13] + 8) == p(sp + 0x2e0) and p(x[13] + 16) == lm), ('cap_mem', p(x[13] + 24) == sp + 0x2f0),
        ('pre', ok and data == ([tuple(e) for e in s.R.point[:lm]], [tuple(e) for e in s.R.memory])),
        ('model', True)])


def cut_claim_call(col):
    def cut(cap):
        """`ClaimCall` (labels 2241, 2273): closure 0 for column 2 (`memory_final`) or 3 (`bytecode_final`)."""
        s = ctx(cap)
        r = need(s, 't_bf', 'ClaimCall')
        if r:
            return r
        x, p, sp = cap.x, cap.peek, s.sp
        n = s.lo['log_memory'] if col == 2 else s.lo['log_bytecode']
        v = s.R.memory_final if col == 2 else s.R.bytecode_final
        ok, data = callee_pre(cap, B1.ClaimC())
        return check('ClaimCall', s, fr_fields(cap, s) + [
            ('slot', x[10] == sp + 0x3c0), ('column', x[11] == col),
            ('low', x[12] == p(sp + 0x2e0) and x[13] == n), ('value', (x[14], x[15]) == mstep('claim', v)),
            ('pre', ok and data == [tuple(e) for e in s.R.point[:n]]), ('model', True)])
    return cut


def cut_cl(cap):
    """`Cl` (label 2293): the four claims at `sp + 0x308`."""
    s = ctx(cap)
    r = need(s, 't_bf', 'Cl')
    if r:
        return r
    want = s.R.claims[::-1] if cut_mut('cl') else s.R.claims
    x, p, sp = cap.x, cap.peek, s.sp
    return check('Cl', s, fr_fields(cap, s) + head_fields(cap, s) + kept_fields(cap, s, cap.peek(s.sp + 0xc0)) +
                 memory_fields(cap, s) + claims_fields(cap, s, want) + fin_fields(cap, s) + [
        ('point_ptr', x[8] == p(sp + 0x2e0)), ('lb', x[24] == s.lo['log_bytecode']),
        blocks_in(s, x[21], p(sp + 0x38), p(sp + 0x98), p(sp + 0x108), p(sp + 0x90), x[22]),
        ('values_len', p(sp + 0xf0) == 3)] +
                 layouts_fields(cap, s)[0] +
        heap_fields(cap, s, post_own(cap, s, 'cl', vals_c(cap, s)), spent_to(s, 10)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bf)), ('model', True)] + early_fields(s, 3))


def opt_none_at(cap, a, n):
    return all(cap.peek(a + 24 * k) == 0 for k in range(n))


def transc_slot(cap, s, sp, ta, slot, n, live):
    """`TranscSlotPre env live bs sp ta slot n t m` but the transcript's value (the cut's `transcript` field)."""
    q = cap.peek(ta + 328)
    return (ta % 8 == 0 and q == s.q and q % 8 == 0 and (q + 48 <= ta or ta + 360 <= q) and
            all(b in live for b in s.bs) and dst_ok(sp, ta, 360) and read_ok(sp, q, 48) and
            all(apart(p, z, ta, 360) for p, z in s.bs) and off_free(cap, ta, 360, live) and
            off_free(cap, q, 48, live) and dst_ok(sp, slot, n) and slot % 8 == 0 and off_free(cap, slot, n, live) and
            apart(slot, n, ta, 360) and apart(slot, n, q, 48) and all(apart(p, z, slot, n) for p, z in s.bs))


def cut_sc_call(cap):
    """`ScCall` (label 2328): `sumcheck(bytecode_share, 3, [None; 4])`, its result at `sp + 0x3c0`."""
    s = ctx(cap)
    r = need(s, 't_share', 'ScCall')
    if r:
        return r
    x, sp = cap.x, s.sp
    return check('ScCall', s, fr_fields(cap, s) + share_fields(cap, s) + [
        ('slot', x[10] == sp + 0x3c0), ('ta', x[11] == s.ta),
        ('claim', (x[12], x[13]) == mstep('sc', s.R.share)), ('count', x[14] == 3), ('eqs_len', x[16] == 4),
        ('pre', transc_slot(cap, s, x[2], x[11], x[10], 40, live_set(cap)) and x[15] % 8 == 0 and
         not (BOT <= x[15] < TOP) and opt_none_at(cap, x[15], 4)),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_share)), ('model', True)])


def cut_bs(cap):
    """`Bs` (label 2403): after the bytecode sumcheck (its point at `sp + 0xb8`, capacity `sp + 0xb0`; its claim at
    `x19`, `x18`) and `bytecode_value` (`x27`, `x25`)."""
    s = ctx(cap)
    r = need(s, 't_bv', 'Bs')
    if r:
        return r
    x, p = cap.x, cap.peek
    return check('Bs', s, fr_fields(cap, s) + head_fields(cap, s, True) + kept_fields(cap, s, p(s.sp + 0xc0)) +
                 memory_fields(cap, s) + claims_fields(cap, s) + fin_fields(cap, s) + share_fields(cap, s) +
                 slot_point_fields(cap, s) + [
        ('sc_claim', (x[19], x[18]) == mstep('bs', s.R.sc_claim)), ('bv', (x[27], x[25]) == tuple(s.R.bvalue)),
        ('point_ptr', x[8] == p(s.sp + 0x2e0)), ('slot_len', x[9] == 4), ('tr', x[20] == s.ta)] + late_fields(cap, s) +
        layouts_fields(cap, s)[0] +
        heap_fields(cap, s, post_own(cap, s, 'bs', vals_c(cap, s)), spent_to(s, 11)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + early_fields(s, 3))


def cut_bp(cap):
    """`Bp` (label 2415): `bytecode_point` at `sp + 0x350`, capacity its length."""
    s = ctx(cap)
    r = need(s, 't_bv', 'Bp')
    if r:
        return r
    x, p = cap.x, cap.peek
    R = s.R
    bp = R.bpoint if not cut_mut('bp') else R.bpoint[1:]
    return check('Bp', s, fr_fields(cap, s) + head_fields(cap, s, True) + kept_fields(cap, s, p(s.sp + 0xc0)) +
                 memory_fields(cap, s) + claims_fields(cap, s) + fin_fields(cap, s) + share_fields(cap, s) +
                 slot_point_fields(cap, s) + [
        ('bpoint', evec_at(cap, s.sp + 0x350, bp) and p(s.sp + 0x350) == len(bp)),
        ('sc_claim', (x[19], x[18]) == tuple(R.sc_claim)), ('bv', (x[27], x[25]) == tuple(R.bvalue)),
        ('slot_len', x[9] == 4), ('tr', x[20] == s.ta), ('mf_lo', x[24] == x[23])] + late_fields(cap, s) +
        layouts_fields(cap, s)[0] +
        heap_fields(cap, s, post_own(cap, s, 'bp', vals_c(cap, s)), spent_to(s, 12)) + [
        ('transcript', tr_at(cap, s, s.ta, R.t_bv)), ('model', True)] + early_fields(s, 3))


def cut_eval_call(cap):
    """`EvalCall` (label 2452): `Bytecode::evaluate(bytecode, &bytecode_point)`, its result at `sp + 0x3c0`."""
    s = ctx(cap)
    r = need(s, 't_bv', 'EvalCall')
    if r:
        return r
    x, p = cap.x, cap.peek
    bp = s.R.bpoint
    ok, data = callee_pre(cap, B2.EvaluateC())
    n = len(bp) + (1 if cut_mut('eval') else 0)
    return check('EvalCall', s, fr_fields(cap, s) + [
        ('slot', x[10] == s.sp + 0x3c0), ('bc_addr', x[11] == s.lo['bytecode']),
        ('pt', x[12] == p(s.sp + 0x358) and x[13] == n),
        ('pre', ok and data is not None and data[0] == s.bc[0] and data[2] == [tuple(e) for e in bp]),
        ('model', True)])


def chk_passed(s):
    return s.ok_read and rhas(s.R, 'fp_push')


def cut_chkd(cap):
    """`Chkd` (label 2668): the bytecode checks passed (or skipped unchecked)."""
    s = ctx(cap)
    if not chk_passed(s):
        return 'Chkd reached where the Model fails before it'
    x, p = cap.x, cap.peek
    R = s.R
    return check('Chkd', s, fr_fields(cap, s) + head_fields(cap, s, True) + kept_fields(cap, s, p(s.sp + 0xc0)) +
                 memory_fields(cap, s) + claims_fields(cap, s) + fin_fields(cap, s) + share_fields(cap, s) +
                 slot_point_fields(cap, s) + bpoint_fields(cap, s) + [('mf_lo', x[24] == x[23])] +
                 late_fields(cap, s) +
                 layouts_fields(cap, s)[0] +
        heap_fields(cap, s, post_own(cap, s, 'bp', vals_c(cap, s)), spent_to(s, 14)) + [
        ('transcript', tr_at(cap, s, s.ta, R.t_bv)), ('model', True)] + early_fields(s, 4))


def cut_fw_call(side):
    def cut(cap):
        """`FwCall` (labels 2698, 2716): closure 2 (`frameworkRust`) for the push side (`pc = 1`, counts `1`) and the
        pull side (`pc = gpow(2^lb - 1)`, `memory_final`, `bytecode_final`); captures at `sp + 0x368`."""
        s = ctx(cap)
        if not chk_passed(s):
            return 'FwCall reached where the Model fails before it'
        x, p, sp, R = cap.x, cap.peek, s.sp, s.R
        if side == 0:
            args = (VM.gpow(0), VM.ONE, VM.ONE)
        else:
            args = (VM.gpow(((1 << (s.lo['log_bytecode'] % 64)) - 1) & M64), R.memory_final, R.bytecode_final)
        args = [tuple(a) for a in args]
        if cut_mut('fw'):
            args = args[::-1]
        ok, data = callee_pre(cap, B2.FrameworkC())
        want = ([tuple(e) for e in R.weights], [tuple(e) for e in R.memory], [tuple(R.mi), tuple(R.bi), tuple(R.share)])
        return check('FwCall', s, fr_fields(cap, s) + [
            ('slot', x[10] == sp + (0x3c0 if side == 0 else 0x520)), ('caps', x[11] == sp + 0x368),
            ('cap_words', [p(sp + 0x368 + 8 * k) for k in range(5)] ==
             [sp + 0x2c0, sp + 0x320, sp + 0x2f0, sp + 0x330, sp + 0x340]),
            ('args', [(x[12], x[13]), (x[14], x[15]), (x[16], x[17])] == args),
            ('pre', ok and data is not None and (data[0], data[1], [tuple(e) for e in data[2]]) == want),
            ('model', True)])
    return cut


def cut_forms_call(cap):
    """`FormsCall` (label 2747): `vec![row; tables.len()]` into `sp + 0x3a8`, the row (three empty forms, consumed)
    at `sp + 0x508`."""
    s = ctx(cap)
    if not chk_passed(s):
        return 'FormsCall reached where the Model fails before it'
    x, p, sp = cap.x, cap.peek, s.sp
    ok, data = callee_pre(cap, B2.FromElemFormsC())
    n = len(s.lo['tables']) + (1 if cut_mut('forms') else 0)
    return check('FormsCall', s, fr_fields(cap, s) + [
        ('slots', x[10] == sp + 0x3a8 and x[11] == sp + 0x508), ('n', x[12] == n),
        ('pre', ok and data is not None and data[1] == 3 and all(c == 0 for c in data[3])), ('model', True)])


# -- the sides --
def side_args(s, k):
    """Side `k`'s blocks, layout, fingerprints, weights and `beta` (`sideArgs`)."""
    R, lo = s.R, s.lo
    if k == 0:
        return lo['push'], R.pushL, R.fp_push, R.weights, R.beta
    if k == 1:
        return lo['pull'], R.pullL, R.fp_pull, R.weights, R.beta
    return lo['count'], R.countL, [], [VM.ONE], VM.ZERO


def fc_side(s, k):
    """The forms and their terms' capacities at side `k`'s start (`fcAt`)."""
    lo = s.lo
    fc = ([[[] for _ in range(3)] for _ in lo['tables']], [[0] * 3 for _ in lo['tables']])
    for side in range(k):
        for b in side_args(s, side)[0]:
            fc = block_step(side, fc, b)
    return fc


def caps_at(cap, a):
    """The terms' capacities of the `Vec<Vec<Form>>` at `a`."""
    p = cap.peek
    ptr, ln = p(a + 8), p(a + 16)
    out = []
    for i in range(ln):
        rp, rl = p(ptr + 24 * i + 8), p(ptr + 24 * i + 16)
        out.append([p(rp + 24 * j) for j in range(rl)])
    return out


def forms_fields(cap, s, forms, caps):
    got, bs = RD.form_vecs(cap, s.sp + 0x3a8)
    return [('forms', norm_forms(got) == norm_forms(forms) and blocks_live(cap, bs) and
             cap.peek(s.sp + 0x3a8) == len(s.lo['tables'])),
            ('caps', caps_at(cap, s.sp + 0x3a8) == caps)]


def totals_fields(cap, s, k):
    tot = [S.total for S in s.R.sides[:k]]
    return [('totals', evec_at(cap, s.sp + 0x390, tot) and cap.peek(s.sp + 0x390) == (0 if k == 0 else 4))]


def side_fields(cap, s):
    """`Sd`: what the side loop keeps: the slot's and the layout's addresses, the allocator's static (`x26`, `x27`),
    the tables' pointer and length."""
    p, x = cap.peek, cap.x
    return [('res', p(s.sp + 0x10) == s.res), ('alloc', x[26] == ALLOC and x[27] == ALLOC + 8),
            ('tables', p(s.sp + 0x128) == p(s.la + 8) and p(s.sp + 0x130) == len(s.lo['tables'])),
            ('alloc_slots', p(s.sp + 0x68) == ALLOC and p(s.sp + 0x150) == ALLOC + 8)]


def rest_fields(cap, s):
    """What the side loop keeps of the parts before it (`Kept`, the memory, claims, sumcheck point,
    `bytecode_point`)."""
    return (kept_fields(cap, s, cap.peek(s.sp + 0xc0)) + memory_fields(cap, s) + claims_fields(cap, s) +
            slot_point_fields(cap, s) + bpoint_fields(cap, s) + [('values_len', cap.peek(s.sp + 0xf0) == 3)])


def layout_at(cap, a):
    p = cap.peek

    def pls(v):
        ptr, ln = p(v + 8), p(v + 16)
        return [(p(ptr + 16 * k), p(ptr + 16 * k + 8)) for k in range(ln)]
    return pls(a), pls(a + 24), p(a + 48)


def records_fields(cap, s, k0):
    """`Recs`: the sides' iterator's end at `sp + 0x3c8` (3; its start is the side, in `x24`) and each side
    `k >= k0`'s record at
    `sp + 0x3d0 + 80 k`: its fingerprints' `Vec`, its blocks, its layout, its weights, its `beta`."""
    p, sp = cap.peek, s.sp
    ok = p(sp + 0x3c8) == 3
    for k in range(k0, 3):
        r = sp + 0x3d0 + 80 * k
        blocks, L, fps, sw, beta = side_args(s, k)
        lo_off = (24, 48, 72)[k]
        ok = ok and evec_at(cap, r, fps) and (p(r) == len(fps))
        ok = ok and p(r + 24) == p(s.la + lo_off + 8) and p(r + 32) == len(blocks)
        ok = ok and p(r + 40) == sp + 0x218 + 56 * k
        ok = ok and p(r + 56) == len(sw) and es_at(cap, p(r + 48), sw)
        ok = ok and (p(r + 64), p(r + 72)) == tuple(beta)
        wl = wloc_ok(cap, s, k, p(r + 48))
        ok = ok and wl
    return [('records', ok)] + layouts_fields(cap, s)[0]


def wloc_ok(cap, s, k, a):
    """`wloc` / `sw_loc`: sides `0`, `1`'s weights at the buffer `Rest` owns (`sp + 0x2c8`; `cut-wloc` takes it 16
    bytes on), side `2`'s in static data below the allocator's static (`cut-wloc2` asks the heap instead), its 16
    bytes in a window and 8-aligned (`cut-wloc3` asks them outside every window, `cut-wloc4` misaligned)."""
    if k < 2:
        return a == cap.peek(s.sp + 0x2c8) + (16 if cut_mut('wloc') else 0)
    win = in_window(a, 16) != cut_mut('wloc3')
    al = (a % 8 == 0) != cut_mut('wloc4')
    if cut_mut('wloc2'):
        return BOT <= a < TOP and win and al
    return STATIC <= a < ALLOC and win and al


def cut_sinv(cap):
    """`SInv` (label 2797): the side loop's head at side `k` (`x24`), the Model's sides before it done."""
    s = ctx(cap)
    k = s.reached['SInv']
    if not chk_passed(s) or s.R.fp_push is None or s.R.fp_pull is None or len(s.R.sides) < k or \
            (k > 0 and rget(s.R.sides[k - 1], 'total') is None):
        return 'SInv reached where the Model fails before it'
    s.cur_side, s.cur_j = k, 0
    forms = s.R.sides[k].forms0 if k < len(s.R.sides) else s.R.forms
    fc = fc_side(s, k)
    return check('SInv', s, fr_fields(cap, s) + side_fields(cap, s) + [
        ('side', cap.x[24] == k + (1 if cut_mut('sinv') else 0))] + records_fields(cap, s, k) +
        rest_fields(cap, s) + forms_fields(cap, s, forms, fc[1]) + totals_fields(cap, s, k) +
        heap_fields(cap, s, side_own(cap, s, k), spent_to(s, 17 + k)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, k, None, None))


def cut_skip(cap):
    """Label 3320 on B32's skip edge from 2869 (`n = min(|tsel|, |blocks|) = 0`, no `LoopAt`): what B37's path to
    `E::sum` at 3339 and on to `SInv (k + 1)` reads there, `BOut`'s fields but the total and the slots the block loop
    writes after 2869: the frame, `Sd`, `side`, `n = 0` in `x22`; the selectors as 3319 to 3336 read them (`fsel`'s
    length at `sp + 0xe8`, its elements at `sp + 0xf8`; `tsel`'s length in `x11`, its elements at `sp + 0x178`), each
    within its capacity (`sp + 0x4d8`, `sp + 0x4f0`, `SelectorsPost`); `known` (3351), `16 k` at `sp + 0x170` (3343),
    record `k`'s buffer at `sp + 0xd8`, `sp + 0xe0`; the records from `k + 1`, `Rest`, the forms, the totals, the heap
    (`loop_own`: the selectors' and shifted buffers, freed after the sum), the transcript, `early`, `sides_ok`.
    Checked where the Model's `n` is `0`, which only the skip edge reaches (`SKIP_HITS` counts those); `cut-skip`
    expects `n = 1`, `cut-skipcap` one more than each selector's length within its capacity."""
    s = ctx(cap)
    k = getattr(s, 'cur_side', None)
    if k is None or k >= len(s.R.sides):
        return 'Skip reached past the Model\'s sides'
    S, p, sp, x = s.R.sides[k], cap.peek, s.sp, cap.x
    n = min(len(S.tsel), len(side_args(s, k)[0]))
    if n > 0:       # 3319's fall-through after the block loop (`BOut`), not the skip edge
        return None
    SKIP_HITS[0] += 1
    m = 1 if cut_mut('skipcap') else 0
    sel = [('n', x[22] == (1 if cut_mut('skip') else 0)),
           ('fsel', p(sp + 0xe8) == len(S.fsel) and (not S.fsel or es_at(cap, p(sp + 0xf8), S.fsel))),
           ('tsel', x[11] == len(S.tsel) and (not S.tsel or es_at(cap, p(sp + 0x178), S.tsel))),
           ('fsel_cap', len(S.fsel) + m <= p(sp + 0x4d8)), ('tsel_cap', len(S.tsel) + m <= p(sp + 0x4f0)),
           ('known', (p(sp + 0x108), p(sp + 0x100)) == tuple(S.known)), ('k16', p(sp + 0x170) == 16 * k),
           ('fp', p(sp + 0xd8) == p(sp + 0x3d0 + 80 * k + 8) and p(sp + 0xe0) == p(sp + 0x3d0 + 80 * k))]
    fc = fc_side(s, k)
    return check('Skip', s, fr_fields(cap, s) + side_fields(cap, s) + [('side', x[24] == k)] + sel +
                 records_fields(cap, s, k + 1) + rest_fields(cap, s) + forms_fields(cap, s, S.forms0, fc[1]) +
                 totals_fields(cap, s, k) +
                 heap_fields(cap, s, loop_own(cap, s, k), spent_to(s, 18 + k) - align_size(64)) +
                 [('transcript', tr_at(cap, s, s.ta, s.R.t_bv))] + side_nf(s, k, None, None))


SKIP_HITS = [0]


def cut_sel_call(tables):
    def cut(cap):
        """`SelCall` (labels 2829, 2840): closure 3 over side `k`'s framework or table placements, into
        `sp + 0x4d8` or `sp + 0x4f0`; the iterator at `sp + 0x520` (the placements, `&point` at `sp + 0x2d8`)."""
        s = ctx(cap)
        k = getattr(s, 'cur_side', None)
        if k is None or k >= len(s.R.sides):
            return 'SelCall reached past the Model\'s sides'
        x, p, sp = cap.x, cap.peek, s.sp
        L = side_args(s, k)[1]
        pls = [tuple(a) for a in L['tables' if tables else 'framework']]
        if cut_mut('sel'):
            pls = pls[1:]
        ok, data = callee_pre(cap, B2.SelectorsC())
        return check('SelCall', s, fr_fields(cap, s) + [
            ('slot', x[10] == sp + (0x4f0 if tables else 0x4d8)), ('iter', x[11] == sp + 0x520),
            ('point_ref', p(sp + 0x530) == sp + 0x2d8),
            ('pre', ok and data is not None and data[0] == pls and data[1] == [tuple(e) for e in s.R.point]),
            ('model', True)])
    return cut


def cut_sh_call(cap):
    """`ShCall` (label 2851): closure 5, `beta + f` over side `k`'s fingerprints, into `sp + 0x508`; the iterator at
    `sp + 0x520` (`&beta` at `sp + 0x4c8`)."""
    s = ctx(cap)
    k = getattr(s, 'cur_side', None)
    if k is None or k >= len(s.R.sides):
        return 'ShCall reached past the Model\'s sides'
    x, p, sp = cap.x, cap.peek, s.sp
    _, _, fps, _, beta = side_args(s, k)
    ok, data = callee_pre(cap, B1.ShiftedC())
    beta = mstep('sh', beta)
    return check('ShCall', s, fr_fields(cap, s) + [
        ('slot', x[10] == sp + 0x508), ('iter', x[11] == sp + 0x520), ('beta_ref', p(sp + 0x530) == sp + 0x4c8),
        ('pre', ok and data is not None and [tuple(e) for e in data[0]] == [tuple(e) for e in fps] and
         tuple(data[1]) == beta), ('model', True)])


def loop_fields(cap, s, k, S):
    """`Lp`: what the block loop keeps of side `k`: the selectors (`sp + 0xf8`, `sp + 0x178`) within their capacities
    (`sp + 0x4d8`, `sp + 0x4f0`; `cut-selcap` asks one more), `known`, `beta`, the weights, the side's words."""
    p, sp = cap.peek, s.sp
    blocks, _, _, sw, beta = side_args(s, k)
    return [('fsel', p(sp + 0xe8) == len(S.fsel) and (not S.fsel or es_at(cap, p(sp + 0xf8), S.fsel))),
            ('tsel', p(sp + 0xc8) == len(S.tsel) and (not S.tsel or es_at(cap, p(sp + 0x178), S.tsel))),
            ('fsel_cap', len(S.fsel) + cut_mut('selcap') <= p(sp + 0x4d8)),
            ('tsel_cap', len(S.tsel) + cut_mut('selcap') <= p(sp + 0x4f0)),
            ('known', (p(sp + 0x108), p(sp + 0x100)) == tuple(S.known)),
            ('sbeta', (p(sp + 0x4c8), p(sp + 0x4d0)) == tuple(beta)),
            ('sw_loc', wloc_ok(cap, s, k, p(sp + 0x118) - 8)),
            ('sw', p(sp + 0x120) == len(sw) and es_at(cap, p(sp + 0x118) - 8, sw)),
            ('words', p(sp + 0x148) == k and p(sp + 0x138) == min(len(S.tsel), len(blocks)) and
             p(sp + 0x158) == p(sp + 0x3b0) and p(sp + 0x160) == len(s.lo['tables']) and
             p(sp + 0x168) == p(s.la + (24, 48, 72)[k] + 8) and p(sp + 0x170) == 16 * k),
            ('fp', p(sp + 0xd8) == p(sp + 0x3d0 + 80 * k + 8) and p(sp + 0xe0) == p(sp + 0x3d0 + 80 * k)),
            ('sw_end', p(sp + 0x110) == p(sp + 0x120) + 1)]


def cut_binv(cap):
    """`BInv` (label 2930): the block loop's head at block `j` (`x23`) of side `k` (`x24`), `n` blocks (`x22`), the
    partial total at `x13`, `x25`."""
    s = ctx(cap)
    k, j = getattr(s, 'cur_side', None), getattr(s, 'cur_j', 0)
    if k is None or k >= len(s.R.sides) or j >= len(rget(s.R.sides[k], 'blocks') or []):
        return 'BInv reached past the Model\'s blocks'
    S = s.R.sides[k]
    B = S.blocks[j]
    s.cur_j, s.cur_k = j + 1, 0
    s.cur_block = (k, j)
    x = cap.x
    blocks = side_args(s, k)[0]
    fc = fc_side(s, k)
    for b in blocks[:j]:
        fc = block_step(k, fc, b)
    budget = cap.hi + blocks_p(k, fc, blocks[j:]) + align_size(64) <= s.tau0 + spent_to(s, 18 + k)
    n = min(len(S.tsel), len(blocks))
    return check('BInv', s, fr_fields(cap, s) + side_fields(cap, s) + [
        ('side', x[24] == k), ('blk', x[23] == j + (1 if cut_mut('binv') else 0)), ('n', x[22] == n),
        ('part', (x[13], x[25]) == tuple(B.pr0))] + loop_fields(cap, s, k, S) + records_fields(cap, s, k + 1) +
        rest_fields(cap, s) + forms_fields(cap, s, B.forms0, fc[1]) + totals_fields(cap, s, k) + [
        ('perm', perm_ok(cap, s, loop_own(cap, s, k))), ('allocator', allocator_ok(cap)), ('budget', budget),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, k, S.forms0, j))


def partial_form(b, sw, beta, k):
    f = [([], tuple(beta))]
    for slot, co in enumerate(b['coords'][:k]):
        f = VM.add_scaled(f, co, sw[slot] if slot < len(sw) else VM.ZERO)
    return f


def partial_cap(b, k):
    c, f = 1, [([], VM.ZERO)]
    for co in b['coords'][:k]:
        f = VM.add_scaled(f, co, VM.ZERO)
        c = cap_to(c, len(f))
    return c


def add_scaled_pre(cap, own):
    """`AddScaledPre f g live own` but the values (the cut's `self`, `other` fields): both headers (`HdrH`), `self`'s
    blocks exactly `own`, distinct; `other`'s in use, not owned, apart from `self`'s header."""
    x, live = cap.x, live_set(cap)

    def hdr(a):
        return a % 8 == 0 and ((x[2] <= a and a + 24 <= STACKTOP) or
                               any(p <= a and a + 24 <= p + z and (p, z) not in own for p, z in live))
    _, gbs = RD.form(cap, x[11])
    return (hdr(x[10]) and len(set(own)) == len(own) and hdr(x[11]) and
            all(b in live and b not in own and (x[10] + 24 <= b[0] or b[0] + b[1] <= x[10]) for b in gbs))


def cut_as_coord(cap):
    """`AsCoord` (label 3003): `add_scaled(coordinate, side_weights[slot])` into the block's form at `sp + 0x520`,
    its `slot`-th coordinate; the form so far, its capacity `capTo`'s chain from `1`."""
    s = ctx(cap)
    kj = getattr(s, 'cur_block', None)
    if kj is None:
        return 'AsCoord reached outside a block'
    k, j = kj
    b = side_args(s, k)[0][j]
    sl = s.cur_k
    s.cur_k += 1
    if sl >= len(b['coords']):
        return 'AsCoord reached past the block\'s coordinates'
    _, _, _, sw, beta = side_args(s, k)
    x, p = cap.x, cap.peek
    f, fbs = RD.form(cap, x[10])
    g, _ = RD.form(cap, x[11])
    w = sw[sl] if sl < len(sw) else VM.ZERO
    return check('AsCoord', s, fr_fields(cap, s) + [
        ('self', x[10] == s.sp + 0x520 and norm_form(f) == norm_form(partial_form(b, sw, beta, sl)) and
         p(x[10]) == partial_cap(b, sl)),
        ('other', norm_form(g) == norm_form(b['coords'][sl])),
        ('weight', (x[12], x[13]) == mstep('as', w)), ('pre', add_scaled_pre(cap, fbs))])


# The two calls' return bases (`L.s108.hi`, `L.s119.hi`, `GenF/Link/Verifier/Bus.lean`).
S108_HI, S119_HI = 0x8000b138, 0x8000c4f4



def cut_x1_as(cap):
    """The positive control of `cut-x1`: at 3015, after the `set x1`, `x1` holds `L.s108.hi`."""
    return None if cap.x[1] == S108_HI else 'x1 at 3015: %#x' % cap.x[1]


def cut_x1_ev(cap):
    """The positive control of `cut-x1`: at 3254, after the `set x1`, `x1` holds `L.s119.hi`."""
    return None if cap.x[1] == S119_HI else 'x1 at 3254: %#x' % cap.x[1]


def cut_as_form(cap):
    """`AsForm` (label 3014, before the call's `set x1`): `forms[owner][side].add_scaled(&block_form, selector)`; the
    block's form at `sp + 0x520`, the target's capacity the chain's. `cut-x1` asks `x1` to hold the call's return base
    already (`L.s108.hi`), which it does only after 3014."""
    if cut_mut('x1') and cap.x[1] != S108_HI:
        return 'AsForm: x1'
    s = ctx(cap)
    kj = getattr(s, 'cur_block', None)
    if kj is None:
        return 'AsForm reached outside a block'
    k, j = kj
    S = s.R.sides[k]
    B = S.blocks[j]
    blocks, _, _, sw, beta = side_args(s, k)
    b = blocks[j]
    bform = VM.block_form(b['coords'], sw, beta)  # `blockFormRust`, `getD` past the weights
    o = b['owner']
    x, p = cap.x, cap.peek
    fc = fc_side(s, k)
    for bb in blocks[:j]:
        fc = block_step(k, fc, bb)
    row = p(p(s.sp + 0x3b0) + 24 * o + 8)
    f, fbs = RD.form(cap, x[10])
    g, _ = RD.form(cap, x[11])
    fb, bfb = RD.form(cap, s.sp + 0x520)
    n = min(len(S.tsel), len(blocks))
    budget = cap.hi + as_form_p(k, fc, b, blocks[j + 1:]) + align_size(64) <= s.tau0 + spent_to(s, 18 + k)
    return check('AsForm', s, fr_fields(cap, s) + [
        ('self', x[10] == row + 24 * k and norm_form(f) == norm_form(B.forms0[o][k]) and p(x[10]) == fc[1][o][k]),
        ('other', x[11] == s.sp + 0x520 and norm_form(g) == norm_form(bform) and
         p(x[11]) == partial_cap(b, len(b['coords']))),
        ('weight', (x[12], x[13]) == tuple(B.sel)), ('pre', add_scaled_pre(cap, fbs))] + side_fields(cap, s) + [
        ('block', j < len(blocks)), ('bptr', x[8] == (p(s.sp + 0x168) + 48 * j) & M64),
        ('blk', x[23] == j and j < n), ('part', (p(s.sp + 0x198), x[25]) == mstep('asf', B.pr0)),
        ('sel', (p(s.sp + 0x1a8), p(s.sp + 0x1a0)) == tuple(B.sel)), ('form', norm_form(fb) == norm_form(bform))] +
        loop_fields(cap, s, k, S) + records_fields(cap, s, k + 1) + rest_fields(cap, s) +
        forms_fields(cap, s, B.forms0, fc[1]) + totals_fields(cap, s, k) + [
        ('perm', perm_ok(cap, s, loop_own(cap, s, k) + bfb)), ('allocator', allocator_ok(cap)), ('budget', budget),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, k, S.forms0, j, b, 3))


def pad_low(pt, n):
    low = VM.ONE
    for kk, r in enumerate(pt):
        bb = VM.bit_e(n, kk)
        low = VM.eadd(VM.emul(VM.eadd(VM.ONE, bb), r), VM.emul(VM.eadd(VM.eadd(VM.ONE, bb), r), low))
    return low


def cut_pw(cap):
    """`Pw` (label 3156, where the loop's exit and its skip at `log_rows = 0` meet), in side `k`'s block `j`: the
    block loop's state with the forms past the block's `add_scaled`, the block's words in the frame (`j`, the partial
    total, the selector, the block's form at `sp + 0x520`), `padding_weight`'s low part as `x21` and `x21 xor x22`,
    the owner at `x13` and `x10 = 16 * owner`, `rows` and `log_rows` at `x12`, `x11`."""
    s = ctx(cap)
    kj = getattr(s, 'cur_block', None)
    if kj is None:
        return 'Pw reached outside a block'
    k, j = kj
    S = s.R.sides[k]
    B = S.blocks[j]
    blocks = side_args(s, k)[0]
    b = blocks[j]
    x, p, sp = cap.x, cap.peek, s.sp
    fc = fc_side(s, k)
    for bb in blocks[:j + 1]:
        fc = block_step(k, fc, bb)
    fj = B.forms_after
    n = min(len(S.tsel), len(blocks))
    fb, fbs = RD.form(cap, sp + 0x520)
    budget = cap.hi + blocks_p(k, fc, blocks[j + 1:]) + align_size(64) <= s.tau0 + spent_to(s, 18 + k)
    low = pad_low(s.R.point[:b['log_rows']], b['rows'])
    return check('Pw', s, fr_fields(cap, s) + side_fields(cap, s) + [
        ('block', j < len(blocks)), ('low', (x[21], x[21] ^ x[22]) == mstep('pw', low)),
        ('owner', x[13] == b['owner'] and x[10] == 16 * b['owner']),
        ('rows', x[12] == b['rows'] and x[11] == b['log_rows']), ('blk', p(sp + 0x190) == j and j < n),
        ('part', (p(sp + 0x198), p(sp + 0x188)) == tuple(B.pr0)),
        ('sel', (p(sp + 0x1a8), p(sp + 0x1a0)) == tuple(B.sel)),
        ('form', norm_form(fb) == norm_form(B.bf) and p(sp + 0x520) == partial_cap(b, len(b['coords'])))] +
        loop_fields(cap, s, k, S) + records_fields(cap, s, k + 1) + rest_fields(cap, s) +
        forms_fields(cap, s, fj, fc[1]) + totals_fields(cap, s, k) + [
        ('perm', perm_ok(cap, s, loop_own(cap, s, k) + fbs)), ('allocator', allocator_ok(cap)), ('budget', budget),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, k, S.forms0, j, b, 5))


def cut_ev_call(cap):
    """`EvCall` (label 3253, before the call's `set x1`): `block_form.evaluate(&tables[owner].padding)`, the form at
    `sp + 0x520`. `cut-x1` asks `x1` to hold `L.s119.hi` already."""
    if cut_mut('x1') and cap.x[1] != S119_HI:
        return 'EvCall: x1'
    s = ctx(cap)
    kj = getattr(s, 'cur_block', None)
    if kj is None:
        return 'EvCall reached outside a block'
    k, j = kj
    S = s.R.sides[k]
    B = S.blocks[j]
    blocks = side_args(s, k)[0]
    b = blocks[j]
    o = b['owner']
    x, p, sp = cap.x, cap.peek, s.sp
    tp = p(s.la + 8) + 80 * o
    pad = s.lo['tables'][o]
    ok, data = callee_pre(cap, B1.FormEvalC())
    ln = len(pad) + (1 if cut_mut('ev') else 0)
    fc = fc_side(s, k)
    for bb in blocks[:j + 1]:
        fc = block_step(k, fc, bb)
    fj = B.forms_after
    n = min(len(S.tsel), len(blocks))
    fb, bfb = RD.form(cap, sp + 0x520)
    budget = cap.hi + blocks_p(k, fc, blocks[j + 1:]) + align_size(64) <= s.tau0 + spent_to(s, 18 + k)
    w = VM.emul(tuple(B.sel), VM.padding_weight(s.R.point[:b['log_rows']], b['rows']))
    return check('EvCall', s, fr_fields(cap, s) + [
        ('self', x[10] == sp + 0x520), ('cols', x[11] == p(tp + 8) and x[12] == ln and x[19] == tp),
        ('pre', ok and data is not None and norm_form(data[0]) == norm_form(B.bf) and
         [tuple(e) for e in data[1]] == [tuple(e) for e in pad])] + side_fields(cap, s) + [
        ('block', j < len(blocks)), ('weight', (x[9], x[20]) == mstep('evw', w)),
        ('blk', p(sp + 0x190) == j and j < n), ('part', (p(sp + 0x198), p(sp + 0x188)) == tuple(B.pr0)),
        ('form', norm_form(fb) == norm_form(B.bf))] +
        loop_fields(cap, s, k, S) + records_fields(cap, s, k + 1) + rest_fields(cap, s) +
        forms_fields(cap, s, fj, fc[1]) + totals_fields(cap, s, k) + [
        ('perm', perm_ok(cap, s, loop_own(cap, s, k) + bfb)), ('allocator', allocator_ok(cap)), ('budget', budget),
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, k, S.forms0, j, b, 5))


def cut_bout(cap):
    """`BOut` (label 3313): side `k`'s block loop done, `n` blocks (`x23`), its total at `x13`, `x25`."""
    s = ctx(cap)
    k = getattr(s, 'cur_side', None)
    if k is None or k >= len(s.R.sides) or rget(s.R.sides[k], 'pr') is None:
        return 'BOut reached where the Model fails before it'
    S = s.R.sides[k]
    blocks = side_args(s, k)[0]
    fc = fc_side(s, k)
    for b in blocks:
        fc = block_step(k, fc, b)
    x = cap.x
    n = min(len(S.tsel), len(blocks))
    return check('BOut', s, fr_fields(cap, s) + side_fields(cap, s) + [
        ('side', x[24] == k), ('n', x[23] == n), ('part', (x[13], x[25]) == mstep('bout', S.pr))] +
        loop_fields(cap, s, k, S) + records_fields(cap, s, k + 1) + rest_fields(cap, s) +
        forms_fields(cap, s, S.forms1, fc[1]) +
        totals_fields(cap, s, k) + heap_fields(cap, s, loop_own(cap, s, k), spent_to(s, 18 + k) - align_size(64)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, k, S.forms0, n))


def cut_sout(cap):
    """`SOut` (label 3395): the three sides done; the totals at `sp + 0x390`."""
    s = ctx(cap)
    if not s.ok_read or s.R.fail is not None:
        return 'SOut reached where the Model fails'
    fc = fc_side(s, 3)
    x = cap.x
    tot = s.R.totals if not cut_mut('sout') else s.R.totals[::-1]
    return check('SOut', s, fr_fields(cap, s) + side_fields(cap, s) + [('side', x[24] == 3)] + rest_fields(cap, s) +
                 forms_fields(cap, s, s.R.forms, fc[1]) + [
        ('totals', evec_at(cap, s.sp + 0x390, tot) and cap.peek(s.sp + 0x390) == 4)] + layouts_fields(cap, s)[0] + [
        ('iter_end', cap.peek(s.sp + 0x3c8) == 3 + (1 if cut_mut('iter') else 0))] +
        heap_fields(cap, s, side_own(cap, s, 3), spent_to(s, 20)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_bv)), ('model', True)] + side_nf(s, 3, None, None))


def cut_ok_out(cap):
    """`OkOut` (label 3448): the `BusResult` copied to the slot, the sumcheck point freed; what is left to free (the
    memory, the tree values, the weights, the layouts) still in use."""
    s = ctx(cap)
    if not s.ok_read or s.R.fail is not None:
        return 'OkOut reached where the Model fails'
    want = model_value(s)
    if cut_mut('ok'):
        want = want[:4] + (want[4][::-1],)
    got, bs = RD.bus_result(cap, s.res)
    p = cap.peek
    lv = live_set(cap)
    _, bl = layouts_fields(cap, s)
    own = bl + weights_buf(cap, s) + ebuf(*vals_c(cap, s)) + evbuf(cap, s.sp + 0x2f0) + bs
    return check('OkOut', s, fr_fields(cap, s) + [
        ('res', p(s.sp + 0x10) == s.res),
        ('alloc', cap.x[26] == ALLOC and cap.x[27] == ALLOC + 8 and p(s.sp + 0x150) == ALLOC + 8),
        ('result', got == want and all(b in lv for b in bs) and len(set(bs)) == len(bs)),
        ('rest', evec_at(cap, s.sp + 0x2f0, s.R.memory) and buf_live(cap, p(s.sp + 0x140), 3, p(s.sp + 0xc0)) and
         weights_fields(cap, s)[0][1])] + layouts_fields(cap, s)[0] + heap_fields(cap, s, own, spent_to(s, 20)) + [
        ('transcript', tr_at(cap, s, s.ta, s.R.t_out)), ('model', True)] + ok_fail_fields(cap, s))


CUT_MUTATIONS = ['cut-ptcap', 'cut-claimscap', 'cut-selcap', 'cut-kids', 'cut-skip', 'cut-skipcap', 'cut-wloc',
                 'cut-wloc2', 'cut-wloc3', 'cut-wloc4', 'cut-x1', 'cut-nofail', 'cut-sidesok', 'cut-grd', 'cut-wts',
                 'cut-gkr0', 'cut-ginv', 'cut-gkrout', 'cut-mlcall', 'cut-mem', 'cut-fin', 'cut-trymap', 'cut-claim',
                 'cut-cl', 'cut-sc', 'cut-bs', 'cut-bp', 'cut-eval', 'cut-chkd', 'cut-fw', 'cut-forms', 'cut-sinv',
                 'cut-sel', 'cut-sh', 'cut-binv', 'cut-as', 'cut-pw', 'cut-ev', 'cut-bout', 'cut-sout', 'cut-ok',
                 'cut-saved', 'cut-err', 'cut-errl', 'cut-smp', 'cut-lsc', 'cut-ch', 'cut-chk', 'cut-prod', 'cut-prods',
                 'cut-ys', 'cut-vals', 'cut-cursor', 'cut-stream', 'cut-asf', 'cut-evw', 'cut-iter', 'cut-layouts',
                 'cut-errword', 'cut-errfr']
CUTS = {'vbb-grd': (MOD, lab(71), cut_grd), 'vbb-wts': (MOD, lab(534), cut_wts),
        'vbb-smp-a': (MOD, lab(269), cut_smp(269)), 'vbb-smp-b': (MOD, lab(380), cut_smp(380)),
        'vbb-smp-c': (MOD, lab(476), cut_smp(476)), 'vbb-smp-1': (MOD, lab(284), cut_smp(284)),
        'vbb-sc': (MOD, lab(766), cut_sc),
        'vbb-ch1': (MOD, lab(851), cut_ch1), 'vbb-chk': (MOD, lab(937), cut_chk),
        'vbb-prod': (MOD, lab(1013), cut_prod), 'vbb-prods': (MOD, lab(1778), cut_prods),
        'vbb-ys': (MOD, lab(1843), cut_ys), 'vbb-vals': (MOD, lab(1946), cut_vals),
        'vbb-gkr0': (MOD, lab(619), cut_gkr0), 'vbb-ginv': (MOD, lab(686), cut_ginv),
        'vbb-gkr-out': (MOD, lab(2071), cut_gkr_out), 'vbb-ml-call-a': (MOD, lab(1857), cut_ml_call),
        'vbb-ml-call-b': (MOD, lab(1903), cut_ml_call),
        'vbb-err-out': (MOD, lab(186), cut_err_out), 'vbb-err-g': (MOD, lab(2078), cut_err_g),
        'vbb-err-g2': (MOD, lab(2083), cut_err_g2), 'vbb-err-l-a': (MOD, lab(2355), cut_err_l(2355)),
        'vbb-err-l-b': (MOD, lab(2461), cut_err_l(2461)), 'vbb-err-l-c': (MOD, lab(2482), cut_err_l(2482)),
        'vbb-err-l-d': (MOD, lab(2603), cut_err_l(2603)),
        'vbb-mem': (MOD, lab(2121), cut_mem), 'vbb-fin': (MOD, lab(2208), cut_fin),
        'vbb-trymap-call': (MOD, lab(2228), cut_trymap_call), 'vbb-claim-call-a': (MOD, lab(2241), cut_claim_call(2)),
        'vbb-claim-call-b': (MOD, lab(2273), cut_claim_call(3)), 'vbb-cl': (MOD, lab(2293), cut_cl),
        'vbb-sc-call': (MOD, lab(2328), cut_sc_call), 'vbb-bs': (MOD, lab(2403), cut_bs),
        'vbb-bp': (MOD, lab(2415), cut_bp), 'vbb-eval-call': (MOD, lab(2452), cut_eval_call),
        'vbb-chkd': (MOD, lab(2668), cut_chkd), 'vbb-fw-call-a': (MOD, lab(2698), cut_fw_call(0)),
        'vbb-fw-call-b': (MOD, lab(2716), cut_fw_call(1)), 'vbb-forms-call': (MOD, lab(2747), cut_forms_call),
        'vbb-sinv': (MOD, lab(2797), cut_sinv), 'vbb-skip': (MOD, lab(3320), cut_skip),
        'vbb-sel-call-a': (MOD, lab(2829), cut_sel_call(False)),
        'vbb-sel-call-b': (MOD, lab(2840), cut_sel_call(True)), 'vbb-sh-call': (MOD, lab(2851), cut_sh_call),
        'vbb-binv': (MOD, lab(2930), cut_binv), 'vbb-as-coord': (MOD, lab(3003), cut_as_coord),
        'vbb-x1-as': (MOD, lab(3015), cut_x1_as), 'vbb-x1-ev': (MOD, lab(3254), cut_x1_ev),
        'vbb-as-form': (MOD, lab(3014), cut_as_form), 'vbb-pw': (MOD, lab(3156), cut_pw),
        'vbb-ev-call': (MOD, lab(3253), cut_ev_call), 'vbb-bout': (MOD, lab(3313), cut_bout),
        'vbb-sout': (MOD, lab(3395), cut_sout), 'vbb-ok-out': (MOD, lab(3448), cut_ok_out)}


def install(capture):
    """Hook the capture: the write log, and a fresh call table per input."""
    install_write_log(capture)
    orig = capture.Cap.load_input

    def load_input(self, words):
        CALLS.clear()
        orig(self, words)
    capture.Cap.load_input = load_input
