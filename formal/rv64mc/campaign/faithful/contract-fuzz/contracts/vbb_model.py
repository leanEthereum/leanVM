# A port of `Rv64mc/Model/Bus.lean`'s `verifyBusBalanceRust` and the transcript steps it runs
# (`Model/Transcript.lean`, `Model/Sponge.lean`), definition by definition, recording every intermediate state the
# cut predicates of `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/Cut.lean` name. `run(layout, bc, t)` returns a
# record `R`: `R.fail` is None, or `(kind, step)` with `kind` `'err'` (the Model fails where the Rust returns `Err`)
# or `'panic'` (the Model fails, or reads with `getD`, where the Rust panics: `VerifyBusBalanceFail`). Standard
# library only.
from f1model import emul, eadd, epow, esquare, poly_eval, index_mle, ONE, ZERO, GEN
from bcmodel import keccak_f
from contracts.bus_b2 import eq_kernel, evaluate_ref, stack_offsets

M64 = (1 << 64) - 1
SEP_BYTECODE = (4, 0)


class Fail(Exception):
    def __init__(self, kind, step):
        super().__init__(kind, step)
        self.kind, self.step = kind, step


# ---- the sponge and the transcript (`Model/Sponge.lean`, `Model/Transcript.lean`) ----
class T:
    """`TState`: the sponge (`state`, `pending`, `n`, `ground`), the stream, its offset, `checked`."""
    __slots__ = ('state', 'pending', 'n', 'ground', 'stream', 'off', 'checked')

    def copy(self):
        t = T()
        t.state, t.pending, t.n, t.ground = list(self.state), list(self.pending), self.n, self.ground
        t.stream, t.off, t.checked = self.stream, self.off, self.checked
        return t

    def key(self):
        """What `TranscriptAtH` pins of the transcript in memory (the proof stays put)."""
        return (tuple(self.state), tuple(self.pending[:self.n]), self.n, self.ground, self.off, self.checked)


def duplex(t):
    lanes = list(t.state)
    for i in range(16):
        lanes[i] = 0
    for i in range(t.n):
        v, tag = t.pending[i]
        lanes[4 * i:4 * i + 4] = [v[0], v[1], 0, tag]
    t.state, t.n = keccak_f(lanes), 0


def absorb(t, v, tag, step):
    if t.ground is not None:
        raise Fail('panic', step + ': absorb with a ground challenge')
    if t.n == 4:
        duplex(t)
    t.pending[t.n] = (v, tag)
    t.n += 1


def sample(t):
    if t.ground is not None:
        c, t.ground = t.ground, None
        return c
    duplex(t)
    return (t.state[0], t.state[1])


def samples(t, n):
    return [sample(t) for _ in range(n)]


def next_scalar(t, step):
    if t.off >= len(t.stream):
        raise Fail('err', step + ': stream exhausted')
    x = t.stream[t.off]
    absorb(t, x, 1, step)
    t.off += 1
    return x


def next_scalars(t, n, step):
    return [next_scalar(t, step) for _ in range(n)]


def grinding_bits(num):
    log = 0 if num <= 1 else (num - 1).bit_length()
    return max(0, log - 3)


def grind_check(t, bits, step):
    if bits == 0:
        return
    if t.off >= len(t.stream):
        raise Fail('err', step + ': grind nonce missing')
    absorb(t, t.stream[t.off], 4, step)
    duplex(t)
    t.ground = (t.state[0], t.state[1])
    pow_ = t.state[2]
    mask = ((1 << bits) - 1) if bits < 64 else M64
    if t.checked and pow_ & mask:
        raise Fail('err', step + ': grind')
    t.off += 1


def esum(xs):
    r = ZERO
    for x in xs:
        r = eadd(r, x)
    return r


def sumcheck(t, claim, count, eqs, step):
    point = []
    for e in eqs:
        if e is None:
            c = next_scalar(t, step)
            tail = next_scalars(t, (count - 2) & M64, step)
            poly = [c, eadd(claim, esum(tail))] + tail
            grind_check(t, grinding_bits(count - 1), step)
        else:
            tail = next_scalars(t, (count - 1) & M64, step)
            poly = [eadd(claim, emul(e, esum(tail)))] + tail
            grind_check(t, grinding_bits(count), step)
        ch = sample(t)
        point.append(ch)
        claim = poly_eval(poly, ch)
    return point, claim


# ---- multilinear helpers (`Model/Multilinear.lean`) ----
def multilinear_eval(mle, pt):
    if not (len(pt) < 64 and len(mle) == 1 << len(pt)):
        return None
    cur = list(mle)
    for r in pt:
        h = len(cur) // 2
        cur = [eadd(cur[2 * i], emul(r, eadd(cur[2 * i], cur[2 * i + 1]))) for i in range(h)]
    return cur[0]


def dot(xs, ys):
    if len(xs) != len(ys):
        return None
    r = ZERO
    for x, y in zip(xs, ys):
        r = eadd(r, emul(x, y))
    return r


def eq_above(pl, pt):
    v, idx = pl
    sel = idx >> (v % 64)
    n = max(0, len(pt) - v)
    acc = ONE
    for b, y in zip(range(n), pt[v:]):
        x = ((sel >> b) & 1 if b < 64 else 0, 0)
        acc = emul(acc, eadd(eadd(ONE, x), y))
    return acc


def bit_e(n, k):
    return ((n >> k) & 1 if k < 64 else 0, 0)


def padding_weight(pt, n):
    low = ONE
    for k, r in enumerate(pt):
        b = bit_e(n, k)
        low = eadd(emul(eadd(ONE, b), r), emul(eadd(eadd(ONE, b), r), low))
    return emul(eadd(ONE, bit_e(n, len(pt))), low)


def gpow(i):
    return epow(GEN, i & M64)


# ---- forms (`Model/Layout.lean`): a form is a list of `(monomial, coefficient)` ----
def add_term(terms, mono, c):
    idx = 0
    while idx < len(terms) and terms[idx][0] < mono:
        idx += 1
    if idx < len(terms) and terms[idx][0] == mono:
        return terms[:idx] + [(mono, eadd(terms[idx][1], c))] + terms[idx + 1:]
    return terms[:idx] + [(mono, c)] + terms[idx:]


def add_scaled(f, other, w):
    for m, c in other:
        f = add_term(f, m, emul(w, c))
    return f


def form_eval(f, col):
    s = ZERO
    for m, c in f:
        v = c
        for i in m:
            v = emul(v, col[i] if i < len(col) else ZERO)
        s = eadd(s, v)
    return s


def block_form(coords, sw, beta):
    f = [([], beta)]
    for slot, co in enumerate(coords):
        f = add_scaled(f, co, sw[slot] if slot < len(sw) else ZERO)
    return f


def bus_layout(fl, blocks):
    sizes = fl + [b['log_rows'] for b in blocks]
    offs, depth = stack_offsets(sizes)
    pls = list(zip(sizes, offs))
    return dict(depth=depth, framework=pls[:len(fl)], tables=pls[len(fl):])


def framework(ws, mem, mi, bi, bsh, pc, mc, bcnt):
    a = dot(ws[:3], [ONE, pc, gpow(0)])
    b = dot(ws[:5], [GEN, mi, mc, mem[0] if mem else ZERO, mem[1] if len(mem) > 1 else ZERO])
    c = dot(ws[:3], [SEP_BYTECODE, bi, bcnt])
    if a is None or b is None or c is None:
        return None
    return [a, b, eadd(c, bsh)]


# ---- `verifyBusBalanceRust` ----
class Rec(dict):
    __getattr__ = dict.get


def gkr_step(t, L, values, point, lay):
    step = 1 if L % 2 == 1 else 2
    lay.update(L=L, values=values, point=point, step=step, t0=t.key())
    grind_check(t, grinding_bits(3 - 1), 'gkr grind')
    comb = sample(t)
    claim = poly_eval(values, comb)
    lay.update(combiner=comb, claim0=claim, t_comb=t.key())
    x, claim = sumcheck(t, claim, (1 << step) + 1, list(point), 'gkr sumcheck')
    lay.update(x=x, claim=claim, t_sc=t.key())
    children = []
    lay['children'] = children
    for k in range(3):
        children.append(next_scalars(t, 1 << step, 'gkr children'))
        lay['t_child%d' % k] = t.key()
    if t.checked:
        prods = []
        for ch in children:
            acc = ONE
            for v in ch:
                acc = emul(acc, v)
            prods.append(acc)
        lay['products'] = prods
        if claim != poly_eval(prods, comb):
            raise Fail('err', 'GkrLayer')
    last = L == step
    grind_check(t, grinding_bits(step << (1 if last else 0)), 'gkr y grind')
    y = samples(t, step)
    lay.update(y=y, t_y=t.key())
    vals = []
    for ch in children:
        v = multilinear_eval(ch, y)
        if v is None:
            raise Fail('err', 'multilinear_eval')
        vals.append(v)
    lay['values_out'] = vals
    return vals, y + x


def side(R, tables, point, tv, forms, s, blocks, sl, fps, sw, beta):
    S = Rec(side=s, forms0=forms)
    R.sides.append(S)
    fsel = [eq_above(p, point) for p in sl['framework']]
    tsel = [eq_above(p, point) for p in sl['tables']]
    shifted = [eadd(beta, f) for f in fps]
    known = dot(fsel, shifted)
    S.update(fsel=fsel, tsel=tsel, shifted=shifted, known=known)
    if known is None:
        raise Fail('panic', 'dot(framework_selectors, shifted)')
    acc, pr = forms, ZERO
    S.blocks = []
    for sel, b in zip(tsel, blocks):
        B = Rec(forms0=acc, pr0=pr, sel=sel, block=b)
        S.blocks.append(B)
        o = b['owner']
        if len(b['coords']) > len(sw):
            raise Fail('panic', 'side_weights[slot]')
        if o >= len(acc):
            raise Fail('panic', 'forms[owner]')
        if o >= len(tables):
            raise Fail('panic', 'tables[owner]')
        bf = block_form(b['coords'], sw, beta)
        B.bf = bf
        acc = [row if i != o else [f if j != s else add_scaled(f, bf, sel) for j, f in enumerate(row)]
               for i, row in enumerate(acc)]
        B.forms_after = acc
        if b['log_rows'] > len(point):
            raise Fail('panic', 'point[..log_rows]')
        w = padding_weight(point[:b['log_rows']], b['rows'])
        pad = tables[o]
        if any(i >= len(pad) for m, _ in bf for i in m):
            raise Fail('panic', 'Form::evaluate column')
        ev = form_eval(bf, pad)
        B.update(weight=w, ev=ev, forms1=acc)
        pr = eadd(pr, emul(emul(sel, w), eadd(ev, ONE)))
        B.pr1 = pr
    ones = eadd(esum(fsel + tsel), ONE)
    if s >= len(tv):
        raise Fail('panic', 'tree_values[side]')
    total = eadd(eadd(eadd(tv[s], known), ones), pr)
    S.update(ones=ones, total=total, forms1=acc, pr=pr)
    return acc, total


def run(layout, bc, t):
    """`layout`: dict log_memory, log_bytecode, tables (each its padding, a list of E), push, pull, count (each a
    list of blocks: coords (forms), log_rows, rows, owner); `bc`: (len, blocks) as `bus_b2.bytecode_at`; `t`: `T`."""
    R = Rec(fail=None, t_in=t.key(), layers=[], sides=[])
    t = t.copy()
    try:
        _run(R, layout, bc, t)
    except Fail as e:
        R.fail = (e.kind, e.step)
    R.t_out = t.key()
    return R


def _run(R, lo, bc, t):
    lm, lb = lo['log_memory'], lo['log_bytecode']
    fl = [0, lm, lb]
    pushL, pullL, countL = bus_layout(fl, lo['push']), bus_layout(fl, lo['pull']), bus_layout([], lo['count'])
    R.update(pushL=pushL, pullL=pullL, countL=countL)
    if not pushL['depth'] < 64:
        raise Fail('err', 'AnnouncedTableSizes')
    d = pushL['depth']
    R.bits = grinding_bits(1 << d)
    grind_check(t, R.bits, 'bus grind')
    R.t_grind = t.key()
    R.weights = []
    R.t_smp = [t.key()]
    for k in range(16):
        R.weights.append(sample(t))
        R.t_smp.append(t.key())
    R.beta = sample(t)
    R.t_beta = t.key()
    R.shared = next_scalar(t, 'shared')
    R.t_shared = t.key()
    R.count = next_scalar(t, 'count')
    R.t_count = t.key()
    values, point, L = [R.shared, R.shared, R.count], [], d
    while L > 0:
        lay = Rec()
        R.layers.append(lay)
        values, point = gkr_step(t, L, values, point, lay)
        L -= 1 if L % 2 == 1 else 2
    R.update(point=point, tv=values, t_gkr=t.key())
    if t.checked and R.count == ZERO:
        raise Fail('err', 'BusCountZero')
    if lm > len(point) or lb > len(point):
        raise Fail('panic', 'point[..log_memory]')
    ml, bl = point[:lm], point[:lb]
    R.memory = next_scalars(t, 2, 'memory')
    R.t_memory = t.key()
    R.memory_final = next_scalar(t, 'memory_final')
    R.t_mf = t.key()
    R.bytecode_final = next_scalar(t, 'bytecode_final')
    R.t_bf = t.key()
    R.claims = [(0, ml, R.memory[0]), (1, ml, R.memory[1]), (2, ml, R.memory_final), (3, bl, R.bytecode_final)]
    R.mi, R.bi = index_mle(ml), index_mle(bl)
    R.share = next_scalar(t, 'bytecode_share')
    R.t_share = t.key()
    R.slot_point, R.sc_claim = sumcheck(t, R.share, 3, [None] * 4, 'bytecode sumcheck')
    R.t_bsc = t.key()
    R.bvalue = next_scalar(t, 'bytecode_value')
    R.t_bv = t.key()
    R.bpoint = bl + R.slot_point
    if t.checked:
        dd = dot(eq_kernel(R.slot_point), R.weights)
        if dd is None:
            raise Fail('panic', 'dot(eq_kernel, weights)')
        if R.sc_claim != emul(dd, R.bvalue):
            raise Fail('err', 'BytecodeShare')
        kind, v = evaluate_ref(bc[0], bc[1], R.bpoint)
        if kind == 'panic':
            raise Fail('panic', 'Bytecode::evaluate')
        if kind == 'err':
            raise Fail('err', 'Bytecode::evaluate')
        if v != R.bvalue:
            raise Fail('err', 'BytecodeValue')
    R.fp_push = framework(R.weights, R.memory, R.mi, R.bi, R.share, gpow(0), ONE, ONE)
    R.fp_pull = framework(R.weights, R.memory, R.mi, R.bi, R.share, gpow(((1 << (lb % 64)) - 1) & M64),
                          R.memory_final, R.bytecode_final)
    if R.fp_push is None or R.fp_pull is None:
        raise Fail('panic', 'framework')
    tables = lo['tables']
    forms = [[[] for _ in range(3)] for _ in tables]
    R.forms0 = forms
    f1, t0 = side(R, tables, point, values, forms, 0, lo['push'], pushL, R.fp_push, R.weights, R.beta)
    f2, t1 = side(R, tables, point, values, f1, 1, lo['pull'], pullL, R.fp_pull, R.weights, R.beta)
    f3, t2 = side(R, tables, point, values, f2, 2, lo['count'], countL, [], [ONE], ZERO)
    R.forms, R.totals = f3, [t0, t1, t2]
