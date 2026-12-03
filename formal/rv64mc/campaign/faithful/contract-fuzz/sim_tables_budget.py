# Charge model of verifier::layout::tables(): actual allocations vs a pessimistic "every push regrows" charge, and
# (wave L2, review m1) the charge the composition proof owes: every allocation `tables` makes itself, the frozen L1
# callees' peaks (`colP`, `prodP`, `addScaledP` with the capacity left unknown, so one regrowth per call as `asP`),
# and the L2 and L3 contracts' peaks (`contracts/flushes.py`'s ports of `Flushes/Defs.lean`) at each call's arguments,
# none of the callees' own allocations counted twice. Run with `python3 -I sim_tables_budget.py`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contracts import flushes as FP
A = [0]; W = [0]; CNT = {}
PT = [0]; DEPTH = [0]; PCALLS = {}   # the proof's charge, the depth inside an L2 or L3 call, the calls charged
def al(n): return (max(n, 16) + 7) & ~7
def alloc(n, who='x'):
    if n == 0: return
    A[0] += al(n); W[0] += al(n); CNT[who] = CNT.get(who, 0) + al(n)
    if DEPTH[0] == 0: PT[0] += al(n)
def shp(f):  # a sim `Form` as the ports' shape: its terms' monomials
    return tuple((m, None) for m in f.items)
def lcall(name, p):
    """Enter an L2 or L3 function: at `tables`' level charge its contract's peak `p` (a thunk) once."""
    if DEPTH[0] == 0:
        v = p(); PT[0] += v; k = PCALLS.setdefault(name, [0, 0]); k[0] += 1; k[1] += v
    DEPTH[0] += 1
def lret(): DEPTH[0] -= 1
class V:  # Vec with element size sz
    def __init__(s, sz, items=(), cap=None, who='vec'):
        s.sz, s.items, s.who = sz, list(items), who
        s.cap = len(s.items) if cap is None else cap
        alloc(sz * s.cap, who)
    def push(s, x):
        n = len(s.items)
        worst = al(s.sz * max(2 * n, 4))
        if n == s.cap:
            s.cap = max(2 * s.cap, 4); a = al(s.sz * s.cap)
            A[0] += a; CNT[s.who + '-grow'] = CNT.get(s.who + '-grow', 0) + a
        W[0] += worst
        s.items.append(x)
# a Form is a V(40) of (mono tuple, coef-id); monomial alloc 8*len
def term(mono):
    alloc(8 * len(mono), 'mono'); return V(40, [tuple(mono)], who='terms')
def constant(): return term(())
def col(i, e=0): return term((i,))
def prod(a, b, e=0): return term((min(a, b), max(a, b), ) if True else ())
def default(): return V(40, [], who='terms')
def add(acc, f):  # acc + f (add_scaled then drop f)
    if DEPTH[0] == 0:  # `addScaledP` with the capacity unknown: one regrowth from `cap = len`, every clone
        v = al(40 * max(2 * len(acc.items), 4)) + sum(al(8 * len(m)) for m in f.items if m)
        PT[0] += v; k = PCALLS.setdefault('add_scaled', [0, 0]); k[0] += 1; k[1] += v
    DEPTH[0] += 1
    for m in f.items:
        if m in acc.items: continue
        alloc(8 * len(m), 'mono-clone'); acc.push(m); acc.items.sort()
    DEPTH[0] -= 1
    return acc
def fsum(fs):
    acc = default()
    for f in fs: acc = add(acc, f)
    return acc
def clone(f):
    alloc(40 * len(f.items), 'clone-terms')
    for m in f.items: alloc(8 * len(m), 'clone-mono')
    g = V(40, [], who='terms'); g.items = list(f.items); g.cap = len(f.items); return g
def concat(parts):
    fl = [f for p in parts for f in p]
    alloc(24 * len(fl), 'concat-buf')
    return [clone(f) for f in fl]
class Flushes:
    def __init__(s): s.push = V(24, [], who='pair'); s.pull = V(24, [], who='pair')
    def pair(s, a, b): s.push.push(a); s.pull.push(b)
    def lens(s): return len(s.push.items), len(s.pull.items)
    def state_derived(s, pc, fp, npc, nfp):
        lcall('state_derived', lambda: FP.state_derived_p(*s.lens()))
        alloc(72, 'vec3'); a = [constant(), npc, nfp]
        alloc(72, 'vec3'); b = [constant(), col(pc), col(fp)]
        s.pair(a, b); lret()
    def state_step(s, pc, fp): s.state_derived(pc, fp, col(pc, 1), col(fp))
    def counted(s, prefix, counter, count, suffix):
        lcall('counted', lambda: FP.counted_p(*s.lens(), [shp(f) for f in prefix], shp(counter),
                                              [shp(f) for f in suffix]))
        a = concat([prefix, [counter], suffix])
        b = concat([prefix, [col(count)], suffix])
        s.pair(a, b); lret()
    def bytecode(s, pc, count, opcode, operands):
        lcall('bytecode', lambda: FP.bytecode_p(*s.lens(), [shp(f) for f in operands]))
        alloc(24, 'vec1'); head = [constant()]
        suffix = concat([head, operands])
        s.counted([constant(), col(pc)], col(count, 1), count, suffix); lret()
    def memory(s, address, count, values, inline=False):
        if not inline:
            lcall('memory', lambda: FP.memory_p(*s.lens(), shp(address), [shp(f) for f in values]))
        s.counted([constant(), address], col(count, 1), count, values)
        if not inline: lret()
    def memory_if(s, flag, address, count, values):
        counter = add(add(col(count), prod(flag, count, 1)), prod(flag, count))
        s.counted([constant(), address], counter, count, values)
    def memory_cols(s, address, count, columns):
        lcall('memory_cols', lambda: FP.memory_cols_p(*s.lens(), shp(address), columns))
        values = [col(columns[l]) if l < len(columns) else constant() for l in range(2)]
        s.memory(address, count, values); lret()
def opvec(fs): alloc(24 * len(fs), 'operands'); return fs
def flushes_arith(mul):
    lcall('flushes_arith', lambda: FP.flushes_arith_p(mul))
    f = flushes_arith_body(mul); lret(); return f
def flushes_arith_body(mul):
    PC, FP_, OA, OB, OC, VA, VB, CA, CB, CC, CBC = 0, 1, 2, 3, 4, [5, 6], [7, 8], 9, 10, 11, 12
    f = Flushes(); f.state_step(PC, FP_)
    f.bytecode(PC, CBC, 0, opvec([col(OA), col(OB), col(OC), constant(), constant()]))
    f.memory_cols(prod(FP_, OA), CA, VA); f.memory_cols(prod(FP_, OB), CB, VB)
    T = [[(0, 0, 0), (1, 1, 0)], [(0, 1, 0), (1, 0, 0), (1, 1, 1)]]
    if mul: res = [fsum(prod(VA[j], VB[k], e) for j, k, e in lane) for lane in T]
    else: res = [add(col(VA[i]), col(VB[i])) for i in range(2)]
    f.memory(prod(FP_, OC), CC, res); return f
def flushes_set():
    f = Flushes(); f.state_step(0, 1)
    f.bytecode(0, 6, 2, opvec([col(2), col(3), col(4), constant(), constant()]))
    f.memory_cols(prod(1, 2), 5, [3, 4]); return f
def flushes_deref():
    PC, FP, O1, O2, O3, FPC, FFP, PTR, V3 = 0, 1, 2, 3, 4, 5, 6, 7, [8, 9]
    gated = lambda l: [col(l), prod(FPC, l), prod(FFP, l)]
    store = [fsum(gated(V3[0]) + [prod(FPC, PC, 2), prod(FFP, FP)]), fsum(gated(V3[1]))]
    f = Flushes(); f.state_step(PC, FP)
    f.bytecode(PC, 13, 3, opvec([col(O1), col(O2), col(O3), col(FPC), col(FFP)]))
    f.memory_cols(prod(FP, O1), 10, [PTR]); f.memory(prod(PTR, O2), 11, store)
    f.memory_cols(prod(FP, O3), 12, V3); return f
def flushes_jump():
    PC, FP, B = 0, 1, 9
    f = Flushes()
    f.state_derived(PC, FP, add(add(prod(B, 6), prod(B, PC, 1)), col(PC, 1)), add(add(prod(B, 7), prod(B, FP)), col(FP)))
    f.bytecode(PC, 13, 4, opvec([col(2), col(3), col(4), constant(), constant()]))
    for o, c, v in ((2, 10, 5), (3, 11, 6), (4, 12, 7)): f.memory_cols(prod(FP, o), c, [v])
    return f
def cell_lanes(odd):
    r = []
    for c in range(13):
        if c >= 9 or (odd and c >= 1): r.append((2 * c - 1, 2 * c))
        elif odd: r.append((None, 0))
        elif c == 8: r.append((16, None))
        else: r.append((2 * c, 2 * c + 1))
    return r
def layout_limb(e, o, flag, missing):
    a = e if e is not None else missing; b = o if o is not None else missing
    lcall('closure3', lambda: FP.closure3_p(a, b))
    if a == b:
        r = constant() if a is None else col(a); lret(); return r
    fs = []
    if a is not None: fs += [col(a), prod(flag, a)]
    if b is not None: fs += [prod(flag, b)]
    r = fsum(fs); lret(); return r
def flushes_keccak():
    f = Flushes(); f.state_step(0, 1)
    f.bytecode(0, 500, 5, opvec([col(10 + i) for i in range(12)]))
    even, odd = cell_lanes(False), cell_lanes(True)
    for side, lanes, flag, missing in ((0, 1000, 30, 31), (1, 2000, 32, None)):
        ln = lambda l: None if l is None else lanes + l
        for c in range(13):
            vals = [layout_limb(ln(even[c][k]), ln(odd[c][k]), flag, missing) for k in range(2)]
            count = 3000 + 13 * side + c
            if side == 0 or c == 0: f.memory(prod(1, 40 + c), count, vals, inline=True)
            else: f.memory_if(33 if c == 1 else 34, prod(1, 44), count, vals)
    return f
def table(w): alloc(16 * w, 'padding')
fk = flushes_keccak(); ka, kw = A[0], W[0]; table(92)
alloc(480, 'result')
flushes_arith(False); table(13); flushes_arith(True); table(13)
flushes_set(); table(7); flushes_deref(); table(14); flushes_jump(); table(14)
print('keccak flushes: actual', ka, 'pessimistic', kw)
print('total actual', A[0], '(measured 97168)   pessimistic', W[0], '  2^18 =', 1 << 18, ' ratio', (1 << 18) / W[0])
for k, v in sorted(CNT.items(), key=lambda t: -t[1]): print('  %-14s %d' % (k, v))
print('m1: the proof\'s charge with the frozen peaks at each call: %d   2^18 = %d   %s' % (
    PT[0], 1 << 18, 'fits' if PT[0] <= 1 << 18 else 'DOES NOT FIT'))
for k, (n, v) in sorted(PCALLS.items()): print('  %-14s %3d calls  %d' % (k, n, v))
