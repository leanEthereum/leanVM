# Ports, for `bytecode_new.py`, definition by definition: Keccak-256 with Ethereum's padding (`hash.rs`'s
# `keccak_hash`), `Rv64mc/Model/Bytecode.lean`'s `newRust` and its parts, `Rv64mc/Heap/Budget.lean`'s bounds, and the
# allocation traces of `Rv64mc/Heap/BlockMembers{,/Run}.lean` (`membersOps`, `run`) and `Classes.lean` (`newT`).
# Standard library only.
import llff
from llff import align_size

M64 = (1 << 64) - 1

# ---- Keccak-256 (rate 136, padding 0x01 ... 0x80) ----
RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
PI = [i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25)]
def rotl(v, r): return ((v << r) | (v >> (64 - r))) & M64 if r else v
def keccak_f(a):
    for rc in RC:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x + 4) % 5] ^ rotl(c[(x + 1) % 5], 1) for x in range(5)]
        a = [a[i] ^ d[i % 5] for i in range(25)]
        b = [0] * 25
        for i in range(25): b[PI[i]] = rotl(a[i], RHO[i])
        a = [b[i] ^ (~b[5 * (i // 5) + (i % 5 + 1) % 5] & M64 & b[5 * (i // 5) + (i % 5 + 2) % 5]) for i in range(25)]
        a[0] ^= rc
    return a
def keccak256(data):
    st = [0] * 25
    nb = len(data) // 136
    for j in range(nb):
        blk = data[136 * j:136 * j + 136]
        st = [st[i] ^ int.from_bytes(blk[8 * i:8 * i + 8], 'little') if i < 17 else st[i] for i in range(25)]
        st = keccak_f(st)
    tail = bytearray(136); t = data[136 * nb:]
    tail[:len(t)] = t; tail[len(t)] ^= 0x01; tail[135] ^= 0x80
    st = [st[i] ^ int.from_bytes(tail[8 * i:8 * i + 8], 'little') if i < 17 else st[i] for i in range(25)]
    st = keccak_f(st)
    return b''.join(st[i].to_bytes(8, 'little') for i in range(4))
assert keccak256(b'').hex() == 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470'
assert keccak256(b'abc').hex() == '4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45'
assert keccak256(bytes(136)).hex() == '3a5912a7c5faa06ee4fe906253e339467a9ce87d533c65be3c15cb231cdb25f9'

# ---- Model/Bytecode.lean ----
TAG = b'leanvm-v1'
def fiat_shamir_iv(words):
    return keccak256(TAG + b''.join(w.to_bytes(8, 'little') for w in words))
def slot(words, n, pc, s):
    i = s * n + pc
    return words[i] if i < len(words) else 0
def instruction_ok(words, n, pc):
    sl = lambda s: slot(words, n, pc, s)
    zero_from = lambda f: all(sl(s) == 0 for s in range(f, 16))
    if not all(sl(s) == 0 for s in range(3)): return False
    op = next((o for o in range(6) if sl(3) == 1 << o), None)
    if op == 3: return (sl(7), sl(8)) in ((0, 0), (1, 0), (0, 1)) and zero_from(9)
    if op == 5: return sl(12) <= 1 and sl(13) <= 1 and (sl(14), sl(15)) in ((0, 0), (1, 0), (1, 1))
    if op is not None: return zero_from(7)
    return False
def valid_encoding(words):
    n = len(words) >> 4
    return n != 0 and n & (n - 1) == 0 and len(words) == n << 4 and n <= 2 ** 30 and \
        all(instruction_ok(words, n, pc) for pc in range(n))
def counting_sort(items, keys, key):
    counts = [0] * (keys + 1)
    for it in items:
        k = key(it) + 1
        if k < len(counts): counts[k] = counts[k] + 1  # `List.set` past the end does nothing
    starts = counts
    for k in range(1, keys + 1):
        starts[k] = starts[k] + starts[k - 1]
    out = list(items); st = list(starts)
    for it in items:
        k = key(it)
        p = st[k] if k < len(st) else 0
        if p < len(out): out[p] = it
        if k < len(st): st[k] = p + 1
    return out
def byte_key(b, pair): return (pair[0] >> (8 * b % 64)) & 0xff
def group_step(ms, pair):
    if ms and ms[-1][0] == pair[0]:
        return ms[:-1] + [(ms[-1][0], ms[-1][1] + [pair[1]])]
    return ms + [(pair[0], [pair[1]])]
def group_by_word(block):
    pairs = [(w, i & 0xffff) for i, w in enumerate(block) if w != 0]
    for b in range(8):
        pairs = counting_sort(pairs, 256, lambda p, b=b: byte_key(b, p))
    ms = []
    for p in pairs:
        if ms and ms[-1][0] == p[0]: ms[-1] = (ms[-1][0], ms[-1][1] + [p[1]])
        else: ms.append((p[0], [p[1]]))
    return ms
def block_members(block):
    members = group_by_word(block)
    order = counting_sort(list(range(len(members))), len(block) + 1,
                          lambda i: len(members[i][1]) if i < len(members) else 0)
    acc = []; ms = list(members)
    for idx in order:
        m = ms[idx] if idx < len(ms) else (0, [])
        acc.append(m)
        if idx < len(ms): ms[idx] = (m[0], [])
    return acc
def chunks(size, l):
    return [l[i:i + size] for i in range(0, len(l), size)] if size else []
def new_rust(words):
    if not valid_encoding(words): return None
    return (len(words), fiat_shamir_iv(words), [block_members(b) for b in chunks(1 << 14, words)])

# ---- Heap/Budget.lean ----
def np2(x):
    c = 1
    for _ in range(31):
        if c < x: c *= 2
        else: break
    return c
def cap(x): return max(4, np2(x))
def block_bound(m, d, L):
    if m == 0: return 0
    return (32 * cap(m) - 64) + max(3 * (16 * m) + 2072, 32832) + (64 * cap(d) - 128) + min(16 * m, 8 * m + 24 * d) + \
        2 * align_size(8 * d) + 8 * (L + 2) + 32 * d
def slot_dmax(s, w):
    return 0 if s < 3 else min(6, w) if s == 3 else w if s < 12 else min(1, w)
def overlap(n, s, lo, L): return max(0, min(lo + L, (s + 1) * n) - max(lo, s * n))
def block_at(n, lo, L):
    ss = [s for s in range(16) if s * n < lo + L and lo < (s + 1) * n]
    m = sum(overlap(n, s, lo, L) for s in ss if s >= 3)
    d = sum(slot_dmax(s, overlap(n, s, lo, L)) for s in ss)
    return block_bound(m, min(m, d), L)
def block_len(k): return min(16384, 16 * 2 ** k)
def n_blocks(k): return 16 * 2 ** k // block_len(k)
def zero_peak(L): return max(2056, 8 * (L + 2))
def new_bound(k):
    return sum(block_at(2 ** k, b * block_len(k), block_len(k)) for b in range(n_blocks(k))) + zero_peak(block_len(k))
def outer_bound(k): return align_size(24 * n_blocks(k))
def preimage(k): return align_size(9 + 8 * (16 * 2 ** k))
def room_extra(k): return 16 * block_len(k) + 2144  # newT_spec's room beyond the bound
def block_d(b):
    return block_bound(sum(1 for w in b if w != 0), len(group_by_word(b)), len(b))

# ---- Heap/BlockMembers{,/Run}.lean: the trace language ----
# ops: ('alloc', k, size, align) | ('grow', k, size, align) | ('free', k) | ('sort', k, S)
def new_cap(c): return max(4, 2 * c)
def push_ops(k, esz, al, ln, c, n):
    out = []
    for _ in range(n):
        if ln == c:
            out.append(('grow', k, esz * new_cap(c), al)); c = new_cap(c)
        ln += 1
    return out
K_PAIRS, K_STARTS, K_MEMBERS, K_ORDER, K_SORTED, K_RESULT = 0, 1, 2, 3, 4, 5
def k_pos(i): return 6 + i
def group_ops(i, cm, cs):
    out = []
    for c in cs:
        out.append(('alloc', k_pos(i), 2, 2))
        if i == cm:
            out.append(('grow', K_MEMBERS, 32 * new_cap(cm), 8)); cm2 = new_cap(cm)
        else:
            cm2 = cm
        out += push_ops(k_pos(i), 2, 2, 1, 1, c - 1)
        i += 1; cm = cm2
    return out
def alloc_v(k, n, al): return [] if n == 0 else [('alloc', k, n, al)]
def members_ops(cs, L):
    m = sum(cs); d = len(cs)
    return push_ops(K_PAIRS, 16, 8, 0, 0, m) + [('sort', K_PAIRS, 16 * m)] + group_ops(0, 0, cs) + \
        [('free', K_PAIRS)] + alloc_v(K_ORDER, 8 * d, 8) + [('alloc', K_STARTS, 8 * (L + 2), 8)] + \
        alloc_v(K_SORTED, 8 * d, 8) + [('free', K_STARTS)] + alloc_v(K_RESULT, 32 * d, 8) + \
        [('free', K_SORTED), ('free', K_ORDER), ('free', K_MEMBERS)]
def counts(block): return [len(g[1]) for g in group_by_word(block)]

class Tr:
    """A model run: hole list, the events it makes (('a', size, align, addr) / ('f', addr, size)), the peak top."""
    def __init__(self, holes, bottom, top):
        self.holes = holes; self.bot = bottom; self.top = top; self.ev = []; self.peak = hi(holes, top)
    def alloc(self, size, al):
        r = llff.allocate(self.holes, size, al)
        if r is None: return None
        self.holes = r[2]; self.ev.append(('a', align_size(size), al, r[0])); self.peak = max(self.peak, self.hi())
        return (r[0], r[1])
    def free(self, addr, size):
        l = llff.deallocate(self.holes, self.bot, self.top, addr, size)
        if l is None: return False
        self.holes = l; self.ev.append(('f', addr, size)); return True
    def hi(self): return hi(self.holes, self.top)
def hi(holes, top):
    return holes[-1][0] if holes and holes[-1][0] + holes[-1][1] == top else top

def run_ops(tr, ops):
    """`run`: returns the final keys (k -> (addr, size)), or None where an operation fails."""
    env = {}
    for o in ops:
        if o[0] == 'alloc':
            r = tr.alloc(o[2], o[3])
            if r is None: return None
            env[o[1]] = r
        elif o[0] == 'grow':
            r = tr.alloc(o[2], o[3])
            if r is None: return None
            if o[1] in env and not tr.free(*env[o[1]]): return None
            env[o[1]] = r
        elif o[0] == 'free':
            if o[1] in env and not tr.free(*env[o[1]]): return None
            env.pop(o[1], None)
        else:
            S = o[2]
            for _ in range(8):
                q = tr.alloc(2056, 8)
                if q is None: return None
                if o[1] in env:
                    p = tr.alloc(S, 8)
                    if p is None: return None
                    if not tr.free(*q) or not tr.free(*env[o[1]]): return None
                    env[o[1]] = p
                elif not tr.free(*q): return None
    return env

def new_full_t(tr, words):
    """`Bytecode::new`'s whole trace on a valid input: the IV preimage allocated and freed, then `newT` (the outer
    vector, then `blockMembersT` of each block). Returns the new blocks left in use, or None where a step fails."""
    r = tr.alloc(9 + 8 * len(words), 1)
    if r is None or not tr.free(*r): return None
    bs = chunks(16384, words)
    o = tr.alloc(24 * len(bs), 8)
    if o is None: return None
    new = [o]
    for b in bs:
        env = run_ops(tr, members_ops(counts(b), len(b)))
        if env is None: return None
        new += [v for k, v in env.items()]
    return new
