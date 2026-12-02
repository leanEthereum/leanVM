# Fuzz the image's `<verifier::bytecode::Bytecode>::new` (whole function, from its entry) and its callee
# `verifier::hash::keccak_hash` against the proposed contracts (`scratchpad/runP1/C-map.md`, section 4), and check that
# `alloc::raw_vec::capacity_overflow` and `core::panicking::panic_bounds_check` reach `halt`.
#
#   python3 -I bytecode_new.py HERE ELF MODE N SEED [KMAX [KMIN [STYLE]]]
#
# Modes: `new` (valid and invalid inputs, `k` up to KMAX, default 11, mostly small; uniform in [KMIN, KMAX] if KMIN
# is given), `keccak`, `aborts`, `memcpy_gen` (`memcpy` at `Bytecode::new`'s call sites: data, input and stack
# sources, unaligned and stack destinations).
#
# `new`, per case: a random canonical heap (blocks in use and holes, `rand_canon`'s shape), the words in the input
# region (`0x10000000`) or in a block in use, the result slot in the caller's frame, random registers. Checked:
#  * the result against `bcmodel.new_rust` (the Model's `newRust`): `Err(BytecodeShape)` (tag word `2^64 - 1`, then
#    `30`) exactly where it is `none`, else `blocks` (every block's members, every position vector), `len`, the IV;
#  * every allocator call (`allocate_first_fit`, `deallocate`) against a shadow `llff` model step by step, and the
#    whole sequence of calls against `bcmodel.new_full_t` (the IV preimage, then `Heap.Classes.newT`'s trace);
#  * the heap on return: the hole list is exactly the complement of the entry's blocks in use and the result's buffers
#    (the outer vector, each nonempty block's members, each position vector), `used` their sum;
#  * the bounds: the peak top (after every allocation) and the end of every new block at most
#    `tau + outerBound k + newBound k`; the slack is reported per `k`;
#  * the stop: none where `Room tau (outerBound k + newBound k + 16 blockLen k + 2144)` holds; otherwise `ABORT`
#    exactly where the model's trace fails;
#  * the frame: every doubleword written is in the stack below the entry `sp`, the result's 64 bytes, the allocator's
#    static, or the heap outside the entry's blocks in use; the ABI's registers restored.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
KMAX = int(sys.argv[6]) if len(sys.argv) > 6 else 11
KMIN = int(sys.argv[7]) if len(sys.argv) > 7 else None
STYLE = sys.argv[8] if len(sys.argv) > 8 else None
sys.path.insert(0, HERE)
import emu, emu_fast, llff, bcmodel as bm
from llff import align_size

BOT, TOP = 0x20000000, 0x78000000
ALLOC = 0xa0002008; SELF = ALLOC + 8
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
INPUT = 0x10000000
F_NEW = 0x8000ca30; F_AFF = 0x80000c3c; F_DEALLOC = 0x800009a4; F_KECCAK = 0x8001ca64
F_CAPOVF = 0x8000009c; F_PBC = 0x80000500; F_HALT = 0x8002b77c
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats = {}
slack = {}
BLK = [0, 0]  # the most nonzero words and groups of a block returned
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', MODE, *a, flush=True); stats['FAIL'] = stats.get('FAIL', 0) + 1

# ---- the allocator in memory ----
def put_holes(hs):
    E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in hs:
        E.poke(nxt, a); E.poke(a, s); nxt = a + 8
        for o in range(16, min(s, 128), 8): E.poke(a + o, rng.getrandbits(64))
    E.poke(nxt, 0)
def get_holes():
    hs = []; p = E.peek(SELF + 8)
    while p:
        hs.append((p, E.peek(p))); p = E.peek(p + 8)
        if len(hs) > 100000: return None
    return hs
def complement(live):
    """The canonical hole list of a heap whose blocks in use are `live`."""
    hs = []; a = BOT
    for b, s in sorted(live):
        if b > a: hs.append((a, b - a))
        a = b + s
    if a < TOP: hs.append((a, TOP - a))
    return hs

def rand_heap(words_bytes, tight, need):
    """A canonical tiling from `BOT`: small blocks in use and holes (never two holes adjacent), the words' block
    (in use) if `words_bytes`, then a hole to `TOP`, or (tight) a block in use to `TOP - gap` with a hole of `gap`
    after."""
    live = []; holes = []; a = BOT; lasthole = False; wb = None
    items = rng.randrange(0, 12)
    wpos = rng.randrange(0, items + 1) if words_bytes else -1
    for i in range(items + 1):
        if i == wpos:
            s = align_size(words_bytes); wb = (a, s); live.append(wb); a += s; lasthole = False
        if i == items: break
        s = 8 * rng.randrange(2, 12) if rng.random() < 0.8 else 8 * rng.randrange(2, 8192)
        if rng.random() < 0.4 and not lasthole: holes.append((a, s)); lasthole = True
        else: live.append((a, s)); lasthole = False
        a += s
    if not tight:
        if lasthole: b, _ = holes.pop(); holes.append((b, TOP - b))
        else: holes.append((a, TOP - a))
    else:
        gap = rng.choice([0, 16, 24]) if rng.random() < 0.2 else \
            8 * max(2, int(2 ** rng.uniform(4, max(5, (need // 8).bit_length() + 1))))
        if gap and lasthole: gap = max(gap, 16)
        live.append((a, TOP - gap - a))
        if gap: holes.append((TOP - gap, gap))
    return holes, live, wb

# ---- bytecodes ----
def rand_word(pool):
    k = rng.random()
    if k < 0.3: return rng.choice(pool)
    if k < 0.45: return rng.getrandbits(64)
    if k < 0.55: return rng.choice([1, 2, 0xff, 0x100, 1 << 63, 2 ** 64 - 1, 1 << 56, 0xff << 56])
    if k < 0.7: return rng.getrandbits(8) << (8 * rng.randrange(8))
    if k < 0.85: return 0
    return rng.randrange(1, 64)
def rand_valid(k):
    n = 2 ** k; w = [0] * (16 * n)
    style = STYLE or rng.choice(['mixed', 'keccak', 'nokeccak', 'zeros', 'distinct', 'repeat', 'bytes'])
    pool = [rng.getrandbits(64) for _ in range(rng.choice([1, 2, 3, 16]))]
    for pc in range(n):
        if style == 'keccak': op = 5
        elif style == 'nokeccak': op = rng.choice([0, 1, 2, 4])
        else: op = rng.randrange(6)
        w[3 * n + pc] = 1 << op
        free = range(4, 12) if op == 5 else range(4, 7)
        for s in free:
            if style == 'zeros': v = 0
            elif style == 'distinct': v = rng.getrandbits(64) | 1
            elif style == 'repeat': v = rng.choice(pool)
            elif style == 'bytes': v = rng.getrandbits(8) << (8 * rng.randrange(8))
            else: v = rand_word(pool)
            w[s * n + pc] = v
        if op == 3:
            w[7 * n + pc], w[8 * n + pc] = rng.choice([(0, 0), (1, 0), (0, 1)])
        if op == 5:
            w[12 * n + pc] = rng.randrange(2); w[13 * n + pc] = rng.randrange(2)
            w[14 * n + pc], w[15 * n + pc] = rng.choice([(0, 0), (1, 0), (1, 1)])
    return w, style
def rand_invalid(k):
    c = rng.random()
    if c < 0.35:
        ln = rng.choice([0, 1, 15, 17, 31, 48, 80, 96, 16 * 3, 16 * 5, 16 * 6, 16 * 7, 16 * 12, 33, 255, 1000])
        return [rand_word([5]) for _ in range(ln)], 'len'
    w, _ = rand_valid(k); n = 2 ** k; pc = rng.randrange(n)
    t = rng.randrange(8)
    if t == 0: w[rng.randrange(3) * n + pc] = rng.getrandbits(64) | 1
    elif t == 1: w[3 * n + pc] = rng.choice([0, 3, 64, 128, 1 << 63, 2 ** 64 - 1, 6])
    elif t == 2:
        w[3 * n + pc] = 8; w[7 * n + pc], w[8 * n + pc] = rng.choice([(1, 1), (2, 0), (0, 2)])
    elif t == 3:
        w[3 * n + pc] = rng.choice([1, 2, 4, 16, 8]); w[rng.randrange(9, 16) * n + pc] = rng.getrandbits(64) | 1
    elif t == 4:
        w[3 * n + pc] = 32; w[rng.choice([12, 13]) * n + pc] = rng.choice([2, 3, 2 ** 64 - 1])
    elif t == 5:
        w[3 * n + pc] = 32; w[14 * n + pc], w[15 * n + pc] = rng.choice([(0, 1), (2, 0), (1, 2)])
    elif t == 6:
        w[3 * n + pc] = rng.choice([1, 2, 4, 16]); w[rng.choice([7, 8]) * n + pc] = rng.getrandbits(64) | 1
    else:
        w[3 * n + pc] = 8; w[rng.randrange(9, 16) * n + pc] = 1
    return w, 'slot%d' % t

# ---- hooks: a shadow allocator checked at every call ----
class Shadow:
    def __init__(self, holes):
        self.tr = bm.Tr(list(holes), BOT, TOP); self.pend = []; self.bad = None; self.calls = 0
def on_aff(e):
    s = SH; res, slf, al, size = e.x[10], e.x[11], e.x[12], e.x[13]
    if slf != SELF: s.bad = s.bad or 'aff self %x' % slf
    before = list(s.tr.holes)
    r = s.tr.alloc(size, al)
    s.pend.append((e.x[1], e.x[2], 'a', res, r, before)); s.calls += 1
def on_dealloc(e):
    s = SH; slf, ptr, al, size = e.x[10], e.x[11], e.x[12], e.x[13]
    if slf != SELF: s.bad = s.bad or 'dealloc self %x' % slf
    ok = s.tr.free(ptr, align_size(size))
    s.pend.append((e.x[1], e.x[2], 'f', ptr, ok, None)); s.calls += 1
def on_ret(e):
    s = SH
    if not s.pend or s.pend[-1][0] != e.pc_now or s.pend[-1][1] != e.x[2]: return
    _, _, kind, a, r, before = s.pend.pop()
    got = get_holes()
    if kind == 'a':
        if r is None:
            if E.peek(a + 8) != 0 or got != before: s.bad = s.bad or 'aff none mismatch'
        elif E.peek(a) != r[0] or E.peek(a + 16) != r[1] or got != s.tr.holes:
            s.bad = s.bad or 'aff some mismatch'
    elif got != s.tr.holes:
        s.bad = s.bad or 'dealloc mismatch'
SH = None
RET_SITES = set()
def install_hooks():
    E.hooks = {F_AFF: on_aff, F_DEALLOC: on_dealloc}
    # every return address of a call to the two (read off the disassembly's call sites: `jalr ra` after `auipc ra`)
    for pc in RET_SITES:
        E.hooks[pc] = ret_hook(pc)
def ret_hook(pc):
    def h(e):
        e.pc_now = pc; on_ret(e)
    return h
def find_ret_sites():
    # scan the code for `jalr ra, off(ra)` whose target is F_AFF or F_DEALLOC (after an `auipc ra`)
    for pc in range(0x80000000, 0x80030000, 4):
        w = sum(E.base.get(pc + k, 0) << (8 * k) for k in range(4))
        if w & 0x7f == 0x17 and (w >> 7) & 31 == 1:
            w2 = sum(E.base.get(pc + 4 + k, 0) << (8 * k) for k in range(4))
            if w2 & 0x7f == 0x67 and (w2 >> 7) & 31 == 1 and (w2 >> 15) & 31 == 1:
                t = (pc + emu.sx(w & 0xfffff000, 32) + emu.sx(w2 >> 20, 12)) & ~1
                if t in (F_AFF, F_DEALLOC): RET_SITES.add(pc + 8)
        if w & 0x7f == 0x6f and (w >> 7) & 31 == 1:
            imm = emu.sx(((w >> 31) << 20) | (((w >> 12) & 255) << 12) | (((w >> 20) & 1) << 11) |
                         (((w >> 21) & 1023) << 1), 21)
            if pc + imm in (F_AFF, F_DEALLOC): RET_SITES.add(pc + 4)

def go(pc, args, limit):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.steps = 0
    try:
        r = E.run(pc, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)

def read_result(res):
    cap_, ptr, ln, L = E.peek(res), E.peek(res + 8), E.peek(res + 16), E.peek(res + 24)
    iv = E.get_bytes(res + 32, 32)
    blocks = []; bufs = []
    for b in range(ln):
        c, p, d = E.peek(ptr + 24 * b), E.peek(ptr + 24 * b + 8), E.peek(ptr + 24 * b + 16)
        if d > 1 << 20: return None
        ms = []
        for j in range(d):
            q = p + 32 * j
            wv, pc_, pp, pl = E.peek(q), E.peek(q + 8), E.peek(q + 16), E.peek(q + 24)
            if pl > 1 << 20: return None
            pos = [E.load(pp + 2 * i, 2) for i in range(pl)]
            ms.append((wv, pos, pc_, pp))
        blocks.append((c, p, d, ms))
    return cap_, ptr, ln, L, iv, blocks

def t_new():
    global SH
    E.reset()
    valid = rng.random() < 0.8
    k = rng.choice(list(range(0, min(KMAX, 7) + 1)) * 6 + list(range(0, KMAX + 1)))
    if k >= 9 and rng.random() < 0.5: k = rng.randrange(0, 7)
    if KMIN is not None: k = rng.randrange(KMIN, KMAX + 1)
    words, style = rand_valid(k) if valid else rand_invalid(k)
    model = bm.new_rust(words)
    kk = (len(words) // 16).bit_length() - 1 if model else 0
    D = bm.outer_bound(kk) + bm.new_bound(kk) if model else 0
    P = D + bm.room_extra(kk) if model else 0
    in_heap = rng.random() < 0.5 and len(words) > 0
    tight = model is not None and rng.random() < 0.15
    holes, live, wb = rand_heap(8 * len(words) if in_heap else 0, tight, P)
    put_holes(holes)
    used = sum(s for _, s in live); E.poke(ALLOC, used)
    for a, s in live:
        for o in range(0, min(s, 64), 8): E.poke(a + o, rng.getrandbits(64))
    base = wb[0] if in_heap else INPUT + 8 * rng.randrange(0, 64)
    if not words and rng.random() < 0.5: base = rng.getrandbits(64) & ~7
    E.put_bytes(base, b''.join(w.to_bytes(8, 'little') for w in words))
    if in_heap:
        for o in range(8 * len(words), wb[1], 8): E.poke(base + o, rng.getrandbits(64))
    res = SP + 8 * rng.randrange(0, 16)
    tau = bm.hi(holes, TOP)
    room = tau + P + 16 <= TOP
    # the model's trace from the entry heap
    mtr = bm.Tr(list(holes), BOT, TOP)
    mnew = bm.new_full_t(mtr, words) if model else []
    SH = Shadow(holes)
    install_hooks()
    t0 = time.time()
    r = go(F_NEW, [res, base, len(words)], 400_000_000)
    dt = time.time() - t0
    tag = 'k=%d %s %s %s' % (kk if model else -1, 'valid' if model else 'invalid', style,
                             'heap' if in_heap else 'input')
    if SH.bad: fail(tag, 'shadow', SH.bad); return
    if r.startswith('fault') or r == 'abi': fail(tag, 'run', r); return
    if [e for e in SH.tr.ev] != mtr.ev[:len(SH.tr.ev)] or (r == 'ret' and SH.tr.ev != mtr.ev):
        fail(tag, 'trace differs from the model', len(SH.tr.ev), len(mtr.ev)); return
    if r != 'ret':
        if r != 'halt2': fail(tag, 'stop', r); return
        if room: fail(tag, 'abort under Room'); return
        if mnew is not None: fail(tag, 'abort where the model succeeds'); return
        bump('abort (no Room, model none)'); return
    if model and mnew is None: fail(tag, 'returned where the model fails'); return
    # frame
    for a in E.written:
        if not (STACKLIM <= a < SP or res <= a < res + 64 or ALLOC <= a < ALLOC + 48 or
                (BOT <= a < TOP and not any(b <= a < b + s for b, s in live))):
            fail(tag, 'frame', hex(a)); return
    if model is None:
        if E.peek(res) != 2 ** 64 - 1 or E.peek(res + 8) != 30: fail(tag, 'err result'); return
        if get_holes() != holes or E.peek(ALLOC) != used or SH.calls: fail(tag, 'err heap'); return
        bump('err'); return
    rr = read_result(res)
    if rr is None: fail(tag, 'result unreadable'); return
    cap_, ptr, ln, L, iv, blocks = rr
    mlen, miv, mblocks = model
    if L != mlen or iv != miv or ln != len(mblocks) or cap_ != ln: fail(tag, 'header', L, mlen, ln, cap_); return
    newb = [(ptr, align_size(24 * ln))]
    for (c, p, d, ms), mb in zip(blocks, mblocks):
        if d != len(mb) or c != d or (d == 0 and p != 8): fail(tag, 'block vec', c, d, len(mb)); return
        if d: newb.append((p, align_size(32 * d)))
        for (wv, pos, pc_, pp), (mw, mpos) in zip(ms, mb):
            if wv != mw or pos != mpos or pc_ < len(pos): fail(tag, 'member'); return
            if pc_ != (1 if len(pos) == 1 else bm.cap(len(pos))): fail(tag, 'position cap', pc_, len(pos)); return
            newb.append((pp, align_size(2 * pc_)))
    if sorted(newb) != sorted(mnew): fail(tag, 'new blocks differ from the model'); return
    got = get_holes()
    if got != complement(live + newb) or got != SH.tr.holes: fail(tag, 'final heap'); return
    if E.peek(ALLOC) != used + sum(s for _, s in newb): fail(tag, 'used'); return
    peak = SH.tr.peak
    tight_bound = tau + bm.outer_bound(kk) + sum(bm.block_d(b) for b in bm.chunks(16384, words)) + \
        bm.zero_peak(bm.block_len(kk))
    if peak > tau + D or any(b + s > tau + D for b, s in newb): fail(tag, 'bound', peak - tau, D); return
    if peak > tight_bound: fail(tag, 'per-input bound', peak - tau, tight_bound - tau); return
    sl = slack.setdefault(kk, [0, 10 ** 18, 0, 0.0])
    sl[0] += 1; sl[1] = min(sl[1], tau + D - peak); sl[2] = max(sl[2], peak - tau); sl[3] = max(sl[3], dt)
    bump('ok %s' % ('room' if room else 'tight'))
    for b in bm.chunks(16384, words):
        m_ = sum(1 for w in b if w); d_ = len(bm.group_by_word(b))
        if m_ == 0: bump('block with m=0')
        BLK[0] = max(BLK[0], m_); BLK[1] = max(BLK[1], d_)

def t_keccak():
    E.reset()
    holes, live, _ = rand_heap(0, False, 0); put_holes(holes); E.poke(ALLOC, sum(s for _, s in live))
    n = rng.choice([0, 1, 8, 9, 135, 136, 137, 271, 272, 273, 1000, rng.randrange(0, 5000)])
    data = bytes(rng.getrandbits(8) for _ in range(n))
    src = rng.choice([INPUT, BOT + 8 * rng.randrange(0, 4096), SP + 0x1000]) + rng.randrange(0, 8)
    out = SP + 8 * rng.randrange(0, 16)
    if out < src + n and src < out + 32: return
    E.put_bytes(src, data)
    holes = get_holes()  # the data may overwrite a header: compare with what memory holds now
    r = go(F_KECCAK, [out, src, n], 50_000_000)
    if r != 'ret': fail('keccak run', r, n); return
    if E.get_bytes(out, 32) != bm.keccak256(data): fail('keccak digest', n); return
    for a in E.written:
        if not (STACKLIM <= a < SP or out <= a < out + 32): fail('keccak frame', hex(a)); return
    if get_holes() != holes: fail('keccak heap'); return
    bump('ok')

TAG_ADDR = 0xa0000fc0  # `TAG` in the image's data (`auipc a1` at label 263 of `Bytecode::new`)
def t_memcpy_gen():
    # `memcpy` at `Bytecode::new`'s call sites: the source in the data (`TAG`), the input region, the stack or the heap;
    # the destination unaligned (`preimage + 9`) or on the caller's stack (the IV into the result). Checked: the
    # bytes copied, every other byte kept, every doubleword written on the stack below `sp` or overlapping the
    # destination's bytes (from `dst` rounded down to 8).
    E.reset()
    n = rng.choice([0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 100, 255, 256, 1000, 8 * rng.randrange(1, 600)])
    dst = rng.choice([BOT + 8 * rng.randrange(0, 4096) + rng.randrange(0, 16), SP + 8 * rng.randrange(0, 64)
                      + rng.randrange(0, 8)])
    kind = rng.choice(['tag', 'input', 'stack', 'heap'])
    if kind == 'tag': src = TAG_ADDR; n = min(n, 9)
    elif kind == 'input': src = INPUT + rng.randrange(0, 4096)
    elif kind == 'stack': src = SP + 0x2000 + rng.randrange(0, 512)
    else: src = BOT + 0x100000 + rng.randrange(0, 4096)
    if dst < src + n and src < dst + n: return
    if kind != 'tag': E.put_bytes(src, bytes(rng.getrandbits(8) for _ in range(n)))
    lo, hi_ = dst - 24, dst + n + 24
    E.put_bytes(lo, bytes(rng.getrandbits(8) for _ in range(hi_ - lo)))
    before = E.get_bytes(lo, hi_ - lo); srcb = E.get_bytes(src, n)
    r = go(0x8002c790, [dst, src, n], 10_000_000)
    if r != 'ret': fail('memcpy_gen run', r, n); return
    after = E.get_bytes(lo, hi_ - lo)
    for i in range(hi_ - lo):
        a = lo + i
        want = srcb[a - dst] if dst <= a < dst + n else before[i]
        if after[i] != want and not STACKLIM <= a < SP: fail('memcpy_gen bytes', kind, n, hex(dst), a - dst); return
    if E.get_bytes(src, n) != srcb: fail('memcpy_gen source', kind, n); return
    for a in E.written:
        if not (STACKLIM <= a < SP or (dst & ~7) <= a < dst + n):
            fail('memcpy_gen frame', kind, n, hex(a - dst)); return
    bump('ok %s %s' % (kind, 'aligned' if dst % 8 == 0 else 'unaligned'))

def t_aborts():
    E.reset()
    pc = rng.choice([F_CAPOVF, F_PBC, F_HALT])
    r = go(pc, [rng.getrandbits(64) for _ in range(4)], 100000)
    if r != 'halt2': fail('abort', hex(pc), r); return
    for a in E.written:
        if not STACKLIM <= a < SP: fail('abort frame', hex(pc), hex(a)); return
    bump('halt2 %x' % pc)

find_ret_sites()
t0 = time.time()
for _ in range(N):
    if MODE == 'new': t_new()
    elif MODE == 'keccak': t_keccak()
    elif MODE == 'aborts': t_aborts()
    elif MODE == 'memcpy_gen': t_memcpy_gen()
print(MODE, N, 'seed', SEED, 'kmax', KMAX, sorted(stats.items()), '%.0fs' % (time.time() - t0))
if MODE == 'new': print('  largest block returned: m=%d nonzero words, d=%d groups' % tuple(BLK))
for k in sorted(slack):
    n_, mn, mx, dt = slack[k]
    print('  k=%d cases=%d bound=%d max-peak-above-tau=%d min-slack=%d (%.1f%% of the bound) max-run=%.1fs' % (
        k, n_, bm.outer_bound(k) + bm.new_bound(k), mx, mn, 100.0 * mn / (bm.outer_bound(k) + bm.new_bound(k)), dt))
