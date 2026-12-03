# Allocation-order check of `verify_bus_balance`'s budgets (`Cut.lean`): a cut that charges the first `k` parts of a
# list (`layerParts` from the GKR's head) is re-establishable from the cut before it only if every path from the head
# to the cut allocates exactly those `k` parts. The fuzz cannot see an over-charge (the twins compare the budget with
# the actual top), so this walks the template instead: from a head, every path to the next cuts, with the registers
# and frame slots that hold constants or `sp + c` tracked (a branch on two known values goes one way), and at each
# cut compares the multiset of the parts the path allocated with the cut's prefix. Callees write the frame only
# through their pointer arguments (each `sp + c` argument's result, the size of `vbb_liveness`' `OUT`, `OK_OUT`).
# Edges that a callee's post excludes are listed in `DEAD_EDGES` with the reason. Usage: `vbb_allocs.py`; exit
# status 1 if a path's parts differ from its cut's prefix, a cut is unreached, or a walk does not converge.
import re, sys, collections
import vbb_liveness as V

# The callees that allocate one part each, by kind; `doReserveAndHandleGlobal` grows a `Vec` (no part: it must be
# dead); the others allocate nothing that outlives them.
KIND = {'sumcheck': 'sc', 'nextScalars': 'collect', 'multilinearEvalE': 'ml', 'sliceVecE_AsConcatE_Concat': 'concat',
        'doReserveAndHandleGlobal': 'GROW'}
RUST_ALLOC = {722: 'eq', 854: 'vec', 974: 'prod', 1817: 'y', 1879: 'vals'}
NO_ALLOC = {'duplex', 'polyEval', 'deallocate'}
# `layerParts`' kinds, in its order.
LAYER = ['eq', 'sc', 'collect', 'vec', 'collect', 'collect', 'prod', 'y', 'vals', 'ml', 'ml', 'ml', 'concat']
# The layer's cuts (label: `layerSpent`'s `k`); 686 is the next layer's head, after all 13.
LAYER_CUTS = {766: 2, 851: 3, 937: 6, 1013: 7, 1778: 7, 1843: 8, 1946: 12, 686: 13}
# The `Err` exits and the out-of-scope tail: a path stops there.
EXITS = {2095, 2355, 2461, 2482, 2540, 2551, 2603, 2071}
# `NextScalarsC'`: word 0 of the result is `collectCap n` (`<= 4`) on `Ok` and the `Err` niche `2^64 - 1` on `Err`,
# never `2^64 - 2`, so the arms that test it against `2^64 - 2` fall through to the `Ok` side.
NS = "`NextScalarsC'`: word 0 is `collectCap n` or `2^64 - 1`, never `2^64 - 2`"
NSE = "`NextScalarsC'`: word 1 on `Err` is `StreamExhausted` (`2`), not `2^64 - 1` (review R3-3)"
ML = '`MlCall`: `|mle| = 2 ^ |y|`, so `multilinear_eval` returns `Ok` (its `Err` exits 2540, 2551 are dead)'
DEAD_EDGES = {(785, 786): NS, (797, 798): NS, (810, 811): NS, (882, 883): NS, (829, 831): NSE, (921, 923): NSE,
              (1863, 1864): ML, (1908, 1932): ML}
M64 = (1 << 64) - 1
WIDEN = 64
BASE = {'x0': 0, 'x2': ('sp', 0)}
# The constants a cut's fields state, which its walk starts from (`Ch1.held`, `Ys.n`).
FACTS = {851: {'x8': 1, 'x19': 0, 'x22': M64}, 1843: {'x22': 3}}
# `layerP`'s parts are `in allocation order` up to `over`: a path that skips a part its target charges (the unchecked
# product, `Chk` to `Ys`) over-charges the target, which only weakens what the target asks.


def val(env, op):
    if re.fullmatch(r'0x[0-9a-f]+|\d+', op):
        return int(op, 0)
    return env.get(op)


def expr(env, e):
    m = re.fullmatch(r'\((add|shl|and) (\S+) (\S+)\)', e)
    if not m:
        return None
    a, b = val(env, m[2]), val(env, m[3])
    if a is None or b is None:
        return None
    if m[1] == 'add':
        if isinstance(a, tuple) and isinstance(b, int):
            return ('sp', (a[1] + b) & M64)
        if isinstance(a, int) and isinstance(b, int):
            return (a + b) & M64
        return None
    if isinstance(a, tuple) or isinstance(b, tuple):
        return None
    return (a << b) & M64 if m[1] == 'shl' else a & b


def cond(op, a, b):
    if op in ('eq', 'ne'):
        return (a == b) == (op == 'eq')
    if isinstance(a, tuple) or isinstance(b, tuple):
        return None
    return {'ltu': a < b, 'geu': a >= b, 'lt': a < b, 'ge': a >= b}.get(op)


def succ(ins, i, regs, slots):
    """The successors of `i` with their states, and the part `i` allocates (or `None`)."""
    s = ins[i]
    regs, slots = dict(regs), dict(slots)
    m = re.fullmatch(r'Lopn \(set (x\d+) (.*)\)', s)
    if m:
        regs[m[1]] = None if m[2].startswith('L.') else expr(regs, m[2])
        return [(i + 1, regs, slots)], None
    m = re.fullmatch(r'Lopn \(load (x\d+) \w+ \w+ \(add (x\d+) (\S+)\)\)', s)
    if m:
        regs[m[1]] = slots.get(int(m[3], 16)) if m[2] == 'x2' and m[3].startswith('0x') else None
        return [(i + 1, regs, slots)], None
    m = re.fullmatch(r'Lopn \(store (\w+) \(add (x\d+) (\S+)\) (\S+)\)', s)
    if m:
        if m[2] == 'x2':
            off = int(m[3], 16)
            slots[off] = val(regs, m[4]) if m[1] == 'd' else None
            if m[1] != 'd':
                slots.pop(off & ~7, None)
        return [(i + 1, regs, slots)], None
    m = re.fullmatch(r'Lcond \(cmp "(\w+)" (\S+) (\S+)\) (\d+)', s)
    if m:
        a, b = val(regs, m[2]), val(regs, m[3])
        c = None if a is None or b is None else cond(m[1], a, b)
        out = []
        if c is not True and (i, i + 1) not in DEAD_EDGES:
            out.append((i + 1, regs, slots))
        if c is not False and (i, int(m[4])) not in DEAD_EDGES:
            out.append((int(m[4]), regs, slots))
        return out, None
    m = re.fullmatch(r'Lgoto (\d+)', s)
    if m:
        return [(int(m[1]), regs, slots)], None
    m = re.fullmatch(r'Lcall -> (\S+)', s)
    if m:
        f = m[1]
        if f in V.STOP:
            return [], None
        part = RUST_ALLOC.get(i) if f == 'rustAlloc' else KIND.get(f)
        if part is None and f not in NO_ALLOC and f != 'rustAlloc':
            raise ValueError('unknown callee %s at %d' % (f, i))
        if f == 'rustAlloc' and part is None:
            raise ValueError('unclassified allocation at %d' % i)
        size = V.OUT.get(f) or V.OK_OUT.get(f) or 48
        for r in sorted(V.call_args(i) or set(range(10, 18))):
            v = regs.get('x%d' % r)
            if isinstance(v, tuple):
                for o in range(v[1], v[1] + size, 8):
                    slots.pop(o, None)
        for r in V.CALLER:
            regs[r] = None
        return [(i + 1, regs, slots)], part
    raise ValueError(s)


def walk(ins, head, cuts, regs0):
    """Every path from `head` to the first cut it meets (or an exit): per cut, the multisets of parts reached."""
    seen, out, todo, unconv = collections.Counter(), collections.defaultdict(set), [], []
    todo.append((head, regs0, {}, (), True))
    states, joins = set(), {}
    while todo:
        i, regs, slots, parts, first = todo.pop()
        if not first and i in cuts:
            out[i].add(tuple(sorted(parts)))
            continue
        if i in EXITS:
            continue
        key = (i, tuple(sorted(regs.items())), tuple(sorted(slots.items())), parts)
        if key in states:
            continue
        states.add(key)
        seen[i, parts] += 1
        if seen[i, parts] > WIDEN:
            # a loop that allocates nothing and runs a count the walk does not know: keep what every visit agrees on
            j = joins.get((i, parts))
            if j is not None:
                regs = {k: v for k, v in regs.items() if j[0].get(k, regs.get(k)) == v and k in j[0]}
                slots = {k: v for k, v in slots.items() if k in j[1] and j[1][k] == v}
                if (regs, slots) == j:
                    continue
            joins[i, parts] = (regs, slots)
        if seen[i, parts] > 50 * WIDEN or len(parts) > 20:
            unconv.append(i)
            continue
        nxt, part = succ(ins, i, regs, slots)
        if part is not None:
            parts = parts + (part,)
        for j, r, s in nxt:
            todo.append((j, r, s, parts, False))
    return out, unconv


def main():
    ins = V.listing()
    bad = 0
    print('allocation sites in program order (label: part):')
    for i, s in enumerate(ins):
        m = re.fullmatch(r'Lcall -> (\S+)', s)
        if m and 686 <= i < 2071 and (m[1] in KIND or m[1] == 'rustAlloc'):
            print('    %d: %s (%s)' % (i, RUST_ALLOC.get(i) if m[1] == 'rustAlloc' else KIND[m[1]], m[1]))
    print('dead edges:')
    for (a, b), why in sorted(DEAD_EDGES.items()):
        print('    %d -> %d: %s' % (a, b, why))
    # From the head and from each cut, to the next cuts: the parts between, added to the cut's prefix.
    for start in sorted(LAYER_CUTS):
        out, unconv = walk(ins, start, set(LAYER_CUTS), dict(BASE, **FACTS.get(start, {})))
        k0 = 0 if start == 686 else LAYER_CUTS[start]
        for c in sorted(out):
            want = LAYER[k0:LAYER_CUTS[c]] if c != 686 else LAYER[k0:]
            for got in sorted(out[c]):
                extra = collections.Counter(got) - collections.Counter(want)
                tag = 'ok' if sorted(got) == sorted(want) else 'over' if not extra else 'BAD'
                bad += tag == 'BAD'
                print('%-4s %4d -> %4d: parts %s; prefix %d to %d: %s' % (
                    tag, start, c, ' '.join(got) or '-', k0, LAYER_CUTS[c] if c != 686 else 13,
                    ' '.join(want) or '-'))
        for i in sorted(set(unconv)):
            bad += 1
            print('UNCONVERGED from %d at %d' % (start, i))
    reached = {c for s in LAYER_CUTS for c in walk(ins, s, set(LAYER_CUTS), dict(BASE, **FACTS.get(s, {})))[0]}
    for c in sorted(set(LAYER_CUTS) - reached):
        bad += 1
        print('UNREACHED %d' % c)
    print('(`over`: the path skips a part its target charges, which only weakens the target: the equalities at 719 '
          'when the point is empty, the products on the unchecked path 939)')
    print('summary: %d layer cuts, %d problems' % (len(LAYER_CUTS), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
