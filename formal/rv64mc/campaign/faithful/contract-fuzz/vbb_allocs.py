# Allocation-order check of `verify_bus_balance`'s budgets (`Cut.lean`): a cut that charges the first `k` parts of a
# list (`layerParts` from the GKR's head) is re-establishable from the cut before it only if every path from the head
# to the cut allocates exactly those `k` parts. The fuzz cannot see an over-charge (the twins compare the budget with
# the actual top), so this walks the template instead: from a head, every path to the next cuts, with the registers
# and frame slots that hold constants or `sp + c` tracked (a branch on two known values goes one way), and at each
# cut compares the multiset of the parts the path allocated with the cut's prefix. Callees write the frame only
# through their pointer arguments (each `sp + c` argument's result, the size of `vbb_liveness`' `OUT`, `OK_OUT`).
# Edges that a callee's post excludes are listed in `DEAD_EDGES` with the conjuncts that exclude them, and the frame
# facts a callee's post gives in `AFTER`. After the GKR the same against `spentTo`; the loops' budgets depend on the
# data, so there each edge's kinds are checked against the parts its target charges beyond its source. Usage:
# `vbb_allocs.py`; exit status 1 if a path's parts differ from its cut's prefix (or allowed kinds), a cut is
# unreached, or a walk does not converge.
import re, sys, collections
import vbb_liveness as V

# The callees that allocate one part each, by kind; `doReserveAndHandleGlobal` grows a `Vec` (no part: it must be
# dead); the others allocate nothing that outlives them.
KIND = {'sumcheck': 'sc', 'nextScalars': 'collect', 'multilinearEvalE': 'ml', 'sliceVecE_AsConcatE_Concat': 'concat',
        'doReserveAndHandleGlobal': 'GROW', 'tryMapNeverShortCircuitCH2be087e3': 'mempts', '«from»': 'claims2',
        'rawVecColumnClaim_GrowOne': 'claims4', 'sliceRefSliceE_AsConcatE_Concat': 'bpoint', 'eqKernel': 'eqk',
        'bytecode_Evaluate': 'eval', 'closure2': 'fp', 'form_AsSpecFromElem_FromElemGlobal': 'row',
        'vecForm_AsSpecFromElem_FromElemGlobal': 'rows', 'asSpecFromIterNestedEMapHe708b3b5_FromIter': 'shifted',
        'allocateFirstFit': 'bform', 'rawVecE_GrowOne': 'totals'}
# Sites whose kind is the site's, not the callee's.
SITE = {722: 'eq', 854: 'vec', 974: 'prod', 1817: 'y', 1879: 'vals', 2133: 'memory', 2241: 'pt_lm', 2273: 'pt_lb',
        2328: 'bsc', 2829: 'fsel', 2840: 'tsel', 3003: 'bas', 3015: 'fas'}
RUST_ALLOC = SITE
NO_ALLOC = {'duplex', 'polyEval', 'deallocate', 'nextScalar', 'indexMle', 'dropGlueVecColumnClaim', 'dot', 'mul',
            'pow', 'clmul', 'sumChainIntoIterEIntoIterE', 'dropGlueEnumerateIntoIteHf1b15719', 'memcpy',
            'dropGlueBusLayout', 'form_Evaluate'}
# `layerParts`' kinds, in its order.
LAYER = ['eq', 'sc', 'collect', 'vec', 'collect', 'collect', 'prod', 'y', 'vals', 'ml', 'ml', 'ml', 'concat']
# After the GKR: `vbbParts`' kinds from index 4 (a part may be several calls), its cuts (label: `spentTo`'s `k`,
# `gkrTop` at 2071 being the first 4), and its exits (the `Err` cuts, the epilogue).
POST = [['memory'], ['mempts'], ['claims2'], ['claims4'], ['pt_lm'], ['pt_lb'], ['bsc'], ['bpoint'], ['eqk'],
        ['eval'], ['fp', 'fp'], ['row'], ['rows']]
POST_CUTS = {2071: 4, 2121: 4, 2208: 5, 2293: 10, 2403: 11, 2415: 12, 2668: 14}
# The loops' cuts, whose budgets are data-dependent (`sideP`, `blocksP`): per edge, the kinds a path may allocate,
# each part of the budget the target charges beyond the source's (`SInv k` to `BInv 0`: the selectors and `shifted`;
# `BInv j` to `Pw j`: the block's form and both `add_scaled`; `BOut k` to `SInv (k+1)`: `totals`' growth, which `BOut`
# leaves out of its budget).
LOOP_CUTS = {2797, 2930, 3156, 3313, 3395, 3448}
SIDE = {'fsel', 'tsel', 'shifted', 'totals'}
LOOP_EDGES = {(2797, 2930): {'fsel', 'tsel', 'shifted'}, (2797, 2797): SIDE, (2797, 3395): SIDE,
              (2930, 3156): {'bform', 'bas', 'fas'}, (2930, 3313): set(), (3156, 2930): set(), (3156, 3313): set(),
              (3313, 2797): {'totals'}, (3313, 3395): {'totals'}, (3395, 3448): set()}
# `add_scaled(coordinate, ..)` runs once per coordinate (a count the walk does not know): one entry stands for all.
STAR = {'bas'}
POST_EXITS = {2078, 2355, 2461, 2482, 2540, 2551, 2603, 3492, 3538, 3564, 254}
# The layer's cuts (label: `layerSpent`'s `k`); 686 is the next layer's head, after all 13.
LAYER_CUTS = {766: 2, 851: 3, 937: 6, 1013: 7, 1778: 7, 1843: 8, 1946: 12, 686: 13}
# The `Err` exits and the out-of-scope tail: a path stops there.
EXITS = {2095, 2355, 2461, 2482, 2540, 2551, 2603, 2071}
# Each excluded edge with the contract conjuncts that exclude it (contract, post or pre field, conjunct).
NS = ("`NextScalarsC'` post, `some` arm: `m'.getMem (regs .x10 + Vec.cap) = collectCap n` (word 0, `Vec.cap = 0`, "
      "at most 4); `none` arm: `ResultVecEAt m' (regs .x10) none []` (word 0 `ResultVecE.Err.tag = 2^64 - 1`): "
      "never `2^64 - 2`")
NSE = ("`NextScalarsC'` post, `none` arm: "
       "`m'.getMem (regs .x10 + ResultVecE.Err.f0) = VerifierError.StreamExhausted.tag` (word 1 is `2`, not "
       "`2^64 - 1`; review R3-3)")
ML = ("`MlCall.mle_len`: `mle.length = 2 ^ pt.length`, with F4's `MultilinearEvalEC` (not on this branch), whose "
      "`Err` arm needs `|evals| != 2^|point|`: `multilinear_eval` returns `Ok`")
DEAD_EDGES = {(785, 786): NS, (797, 798): NS, (810, 811): NS, (882, 883): NS, (829, 831): NSE, (921, 923): NSE,
              (1863, 1864): ML, (1908, 1932): ML}
M64 = (1 << 64) - 1
GE4 = 'cap >= 4'
# What a callee's post states of the frame after it returns (slot: value).
AFTER = {2232: {0x308: 2, 0x318: 2}, 2474: {0x308: GE4}, 2479: {0x308: GE4}}
AFTER_WHY = {2232: ('`ClaimsFromPost`: `ColumnClaimsAtH m\' (regs .x10) [c0, c1] (bf :: ..)` (length 2 at '
                    '`sp + 0x318`); '
                    'capacity 2 at `sp + 0x308` only through `BufH` (`bf.size = alignSize (48 cap)`) and '
                    '`ClaimsFromC`\'s drift `alignSize 96`, not a conjunct of its own'),
             2474: '`GrowOneSpecT`: the new capacity `max (2 * hdrCap regs m) 4` (at least 4 at `sp + 0x308`)',
             2479: '`GrowOneSpecT`: as 2474'}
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
    if GE4 in (a, b):
        o = b if a == GE4 else a
        return None if not isinstance(o, int) or o >= 4 else op == 'ne' if op in ('eq', 'ne') else None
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
        part = SITE.get(i) or KIND.get(f)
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
        slots.update(AFTER.get(i, {}))
        return [(i + 1, regs, slots)], part
    raise ValueError(s)


def walk(ins, head, cuts, regs0, exits=None):
    """Every path from `head` to the first cut it meets (or an exit): per cut, the multisets of parts reached."""
    seen, out, todo, unconv = collections.Counter(), collections.defaultdict(set), [], []
    todo.append((head, regs0, {}, (), True))
    states, joins = set(), {}
    while todo:
        i, regs, slots, parts, first = todo.pop()
        if not first and i in cuts:
            out[i].add(tuple(sorted(parts)))
            continue
        if i in (EXITS if exits is None else exits) or ins[i].startswith('Lret'):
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
        if part is not None and not (part in STAR and part in parts):
            parts = parts + (part,)
        for j, r, s in nxt:
            todo.append((j, r, s, parts, False))
    return out, unconv


def post(ins):
    """The walks after the GKR: from each cut to the next, the parts against `spentTo`'s, or the loops' kinds."""
    bad = 0
    print('after the GKR (frame facts from callee posts):')
    for i, why in sorted(AFTER_WHY.items()):
        print('    after %d: %s' % (i, why))
    cuts = set(POST_CUTS) | LOOP_CUTS
    reached = set()
    for start in sorted(cuts - {3448}):
        out, unconv = walk(ins, start, cuts, dict(BASE), POST_EXITS)
        for c in sorted(out):
            reached.add(c)
            for got in sorted(out[c]):
                if c in POST_CUTS or start in POST_CUTS:
                    k1 = POST_CUTS.get(c, 17)
                    want = sorted(sum(POST[POST_CUTS[start] - 4:k1 - 4], []))
                    extra = collections.Counter(got) - collections.Counter(want)
                    tag = 'ok' if sorted(got) == want else 'over' if not extra else 'BAD'
                    print('%-4s %4d -> %4d: parts %s; prefix %d to %d: %s' % (
                        tag, start, c, ' '.join(got) or '-', POST_CUTS[start], k1, ' '.join(want) or '-'))
                else:
                    allow = LOOP_EDGES.get((start, c))
                    cnt = collections.Counter(got)
                    once = {'fsel', 'tsel', 'shifted', 'bform', 'fas', 'totals'}
                    ok = allow is not None and set(got) <= allow and all(cnt[k] <= 1 for k in once)
                    tag = 'ok' if ok else 'BAD'
                    print('%-4s %4d -> %4d: parts %s; allowed %s' % (
                        tag, start, c, ' '.join(got) or '-',
                        'none (no such edge)' if allow is None else ' '.join(sorted(allow)) or '-'))
                bad += tag == 'BAD'
        for i in sorted(set(unconv)):
            bad += 1
            print('UNCONVERGED from %d at %d' % (start, i))
    for c in sorted(cuts - reached - {2071}):
        bad += 1
        print('UNREACHED %d' % c)
    return bad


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
    bad += post(ins)
    print('(`over`: the path skips a part its target charges, which only weakens the target: the equalities at 719 '
          'when the point is empty, the products on the unchecked path 939, `eq_kernel` and `evaluate` when the '
          'bytecode check is skipped)')
    print('summary: %d layer cuts, %d cuts after the GKR, %d problems' % (
        len(LAYER_CUTS), len(set(POST_CUTS) | LOOP_CUTS), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
