# Liveness check of `verify_bus_balance`'s cut twins (`contracts/bus_b2_cuts.py`): for every cut label it computes,
# from the template, the registers live there and the frame slots loaded before their next store, then runs the
# constructed states of `fuzz_b2_cuts.py` with every twin wrapped: on its first visits each live register and slot
# is perturbed in turn and the twin rerun, and a word whose change no field notices is reported, unless `DEAD` lists
# it with the reason it needs no field. A call reads the frame objects its frame-pointer arguments reach (`ARG`,
# `OBJ`). The twins mirror `Cut.lean` field for field, so this is a check of the Lean statements too.
# It refines `liveness.py`'s conservative rules (callees' arities, results written on every return, slots no path
# has written yet, an auxiliary call-site cut needing only the callee's arguments) and prints, per cut, every word
# those rules would call live that a refinement dropped, under the rule's name, for review.
# Usage: `vbb_liveness.py [--only P,..] [--save-reads F] WORDS` or `vbb_liveness.py --reads F` (the pinned words a
# previous run saved); exit status 1 if anything is uncovered.
import os, re, sys, json, struct, signal, functools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fuzz_b2_cuts as FZ
BC, capture = FZ.BC, FZ.capture

TMPL = os.path.join(capture.ROOT, 'Rv64mc/GenF/Tmpl/Verifier/Bus/VerifyBusBalance.lean')
FRAME = 0x568   # the callee-saved area from here up is `Saved`'s

# A call clobbers the caller-saved registers; these callees do not return.
STOP = {'halt', 'panicBoundsCheck', 'panicFmt', 'sliceIndexFail', 'capacityOverflow'}
CALLER = {'x%d' % i for i in (1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31)}
SAVED = {'x%d' % i for i in (2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27)}


def listing():
    """The template's instructions, label by label, in `ann.py`'s compact form."""
    src = open(TMPL).read()
    body = src[src.index('def c0'):]
    out = []
    for l in (l.strip() for l in body.splitlines() if 'LinstrR.' in l):
        if l.startswith('LinstrR.Llabel'):
            continue
        x = l.rstrip(',').rstrip(']')
        for a, b in [('LinstrR.', ''), ('Expr.', ''), ('BinOp.', ''), ('Reg.', ''), ('Op.', ''), ('LOperand.', ''),
                     ('(Width.b8)', 'd'), ('(Width.b4)', 'w'), ('(Width.b2)', 'h'), ('(Width.b1)', 'b'),
                     ('0x000000000000', '0x'), ('LabelKind.internal', '')]:
            x = x.replace(a, b)
        x = re.sub(r'\(Target\.indirect.*\[L\.([A-Za-z0-9_«»]+)\.idx\]\)', r'-> \1', x)
        x = re.sub(r'\(L\.base \+ 0x[0-9a-f]+#64\) ', '', x)
        x = re.sub(r'#64', '', x)
        x = re.sub(r'\(reg \((x\d+)\)\)', r'\1', x)
        x = re.sub(r'\(imm ([^)]+)\)', r'\1', x)
        x = re.sub(r'\(bin \((\w+)\) ([^()]+?) ([^()]+?)\)', r'(\1 \2 \3)', x)
        x = re.sub(r'\((x\d+)\)', r'\1', x)
        out.append(x)
    return out


def regs(e):
    return set(re.findall(r'\bx\d+\b', e)) - {'x0'}


def step(s, i):
    """Uses, definitions and successors of instruction `i`; frame slots as `m<off>`."""
    m = re.match(r'Lopn \(load (x\d+) \w+ \w+ \(add (x\d+) (\S+)\)\)', s)
    if m:
        u = {m[2]} | ({'m%#x' % int(m[3], 16)} if m[2] == 'x2' and m[3].startswith('0x') else set())
        return u - {'x0'}, {m[1]}, [i + 1]
    m = re.match(r'Lopn \(store \w+ \(add (x\d+) (\S+)\) (\S+)\)', s)
    if m:
        d = {'m%#x' % int(m[2], 16)} if m[1] == 'x2' and m[2].startswith('0x') else set()
        return regs(m[1] + ' ' + m[3]), d, [i + 1]
    m = re.match(r'Lopn \(set (x\d+) (.*)\)$', s)
    if m:
        return regs(m[2]), {m[1]}, [i + 1]
    m = re.match(r'Lcond \(cmp "\w+" (\S+) (\S+)\) (\d+)', s)
    if m:
        return regs(m[1] + ' ' + m[2]), set(), [i + 1, int(m[3])]
    m = re.match(r'Lgoto (\d+)', s)
    if m:
        return set(), set(), [int(m[1])]
    if s.startswith('Lret'):
        return SAVED | {'x1', 'x10', 'x11'}, set(), []
    m = re.match(r'Lcall -> (\S+)', s)
    if m:
        u = {'x%d' % (10 + j) for j in range(8)} | {'x2'}
        return u, set(CALLER), ([] if m[1] in STOP else [i + 1])
    raise ValueError(s)


# Callees that write the result `a0` points at before reading it, and the bytes their contracts' posts state on
# every normal return (a size from offset 0): a call with `a0 = sp + c` kills those slots (`out-kill`). The total
# ones state them on every return (`TryMapC`, `ClaimC`, `FrameworkC`, `BusLayoutC`, `EqKernelC`, the constructors).
OUT = {'tryMapNeverShortCircuitCH2be087e3': 96, 'closure0': 48, 'closure2': 24, 'busLayout': 56, 'eqKernel': 24,
       'asSpecFromIterNestedEMapH0a73a2e7_FromIter': 24, 'asSpecFromIterNestedEMapHe708b3b5_FromIter': 24,
       'sliceRefSliceE_AsConcatE_Concat': 24, 'sliceVecE_AsConcatE_Concat': 24,
       'vecForm_AsSpecFromElem_FromElemGlobal': 24, 'form_AsSpecFromElem_FromElemGlobal': 24, '«from»': 24}
# The fallible ones state only the tag word on `Err` (`NextScalarC`, `SumcheckC`, `MultilinearEvalEC`,
# `Bytecode::evaluate`; `NextScalarsC'` also word 1, `StreamExhausted`; `allocate_first_fit` the pointer word, `0` on
# failure), so their whole result is killed only on the success path (`ok-kill`). What the failure path reads of the
# other words (`ERR_READS`, checked by `err_reads`) flows only into the `Err` payload at `res + 8`, `res + 16`, which
# `VerifyBusBalancePost` leaves unstated, out in `a0`, `a1`, or into a dead exit; a stale word there is harmless.
OK_OUT = {'sumcheck': 40, 'nextScalar': 24, 'nextScalars': 24, 'multilinearEvalE': 24, 'bytecode_Evaluate': 24,
          'allocateFirstFit': 24}
ERR_READS = {
    'res': 'stored to the `Err` payload at `res + 8`, `res + 16` (`res` in `x25`, or at `sp + 0x10`, where the cuts '
           'from `Prod` on keep it), which `VerifyBusBalancePost` leaves unstated',
    'returned': 'in `a0`, `a1` at the return, which `VerifyBusBalancePost` does not state',
    'dead': 'the failure path of a call that cannot fail (`multilinear_eval`, `MlCall`)',
}


def out_slots(ins, i, ok=True):
    """The frame slots the call at `i` writes before reading: its result, where `a0 = sp + c` was set in the
    straight-line instructions just before it (no branch target and no other write of `x10` in between)."""
    m = re.match(r'Lcall -> (\S+)', ins[i])
    size = OUT.get(m[1]) if m else None
    if ok and m and size is None:
        size = OK_OUT.get(m[1])
    if size is None:
        return set()
    for j in range(i - 1, max(i - 16, -1), -1):
        if j + 1 in targets(ins) or not ins[j].startswith('Lopn'):
            break
        mm = re.match(r'Lopn \(set x10 \(add x2 (0x[0-9a-f]+)\)\)$', ins[j])
        if mm:
            c = int(mm[1], 16)
            return {'m%#x' % o for o in range(c, c + size, 8)}
        if 'x10' in step(ins[j], j)[1]:
            break
    return set()


@functools.lru_cache(maxsize=None)
def _targets(n):
    return frozenset(int(t) for s in listing() for t in re.findall(r'^L(?:cond .* |goto )(\d+)$', s))


def targets(ins):
    """The listing's branch targets."""
    return _targets(len(ins))


def err_reads():
    """Follows each fallible call's failure path with the result words it does not state there tainted (through
    registers and frame spills) and returns the uses of a tainted value outside `ERR_READS`' sinks: a store through
    `x25` (`res`), a test at a listed label. Empty when the `ok-kill` rule is sound."""
    ins = listing()
    bad, sinks = [], []
    for i, s in enumerate(ins):
        m = re.match(r'Lcall -> (\S+)', s)
        if not m or m[1] not in OK_OUT:
            continue
        c = next(int(mm[1], 16) for j in range(i - 1, i - 17, -1)
                 for mm in [re.match(r'Lopn \(set x10 \(add x2 (0x[0-9a-f]+)\)\)$', ins[j])] if mm)
        stated = {c + 8} if m[1] == 'allocateFirstFit' else {c, c + 8} if m[1] == 'nextScalars' else {c}
        taint = frozenset('m%#x' % o for o in range(c, c + OK_OUT[m[1]], 8) if o not in stated)
        # the success test: the first branch after the call; its failure side, by the stated word's value
        k = i + 1
        while not ins[k].startswith('Lcond'):
            k += 1
        if i in DEAD_FAIL:
            sinks.append((i, i, 'dead'))
            continue
        work, seen = [(i + 1, taint, frozenset({'x25'}), frozenset(), k)], set()
        while work:
            j, T, R, K, test = work.pop()
            if (j, T, R) in seen or not T:
                continue
            seen.add((j, T, R))
            x = ins[j]
            u, d, succ = step(x, j)
            mm = re.match(r'Lopn \(load (x\d+) \w+ \w+ \(add (x\d+) (\S+)\)\)', x)
            ms = re.match(r'Lopn \(store \w+ \(add (x\d+) (\S+)\) (\S+)\)', x)
            mset = re.match(r'Lopn \(set (x\d+) (.*)\)$', x)
            if mm:
                slot = 'm%#x' % int(mm[3], 16) if mm[2] == 'x2' else None
                if mm[2] in T:
                    bad.append((i, j, 'tainted address'))
                T = T | {mm[1]} if slot in T else T - {mm[1]}
                R = R | {mm[1]} if slot == 'm0x10' else R - {mm[1]}
                K = K - {mm[1]}
            elif ms:
                val, base = ms[3], ms[1]
                if base in T:
                    bad.append((i, j, 'tainted address'))
                if val in T:
                    if base == 'x2':
                        T = T | {'m%#x' % int(ms[2], 16)}
                    elif base in R:
                        sinks.append((i, j, 'res'))
                    else:
                        bad.append((i, j, 'stored through ' + base))
                elif base == 'x2':
                    T = T - {'m%#x' % int(ms[2], 16)}
            elif mset:
                T = T | {mset[1]} if regs(mset[2]) & T else T - {mset[1]}
                # `res` plus a small constant, an immediate or a register just set to one, stays `res`'s
                mr = re.fullmatch(r'\(add (x\d+) (\S+)\)', mset[2])
                small = mr and (mr[2].startswith('0x') and int(mr[2], 16) < 120 or mr[2] in K)
                R = R | {mset[1]} if small and mr[1] in R else R - {mset[1]}
                mk = re.fullmatch(r'\(add 0x0000 (0x[0-9a-f]+)\)', mset[2])
                K = K | {mset[1]} if mk and int(mk[1], 16) < 120 else K - {mset[1]}
            elif x.startswith('Lcond'):
                if regs(x) & T:
                    (sinks if j in ERR_READS else bad).append((i, j, 'test'))
                if j in R33:
                    succ = [R33[j]]
                if j == test:
                    # the failure side: the stated word's test, taken where the callee failed
                    succ = [ERR_SIDE[i]]
            elif x.startswith('Lcall'):
                if set_args(ins, j) & T:
                    bad.append((i, j, 'call argument'))
                T, R, K = T - CALLER, R - CALLER, K - CALLER
            elif x.startswith('Lret'):
                if u & T:
                    sinks.append((i, j, 'returned'))
            for n in succ:
                if n < len(ins):
                    work.append((n, frozenset(T), frozenset(R), frozenset(K), test))
    return bad, sinks


# R3-3: `NextScalarsC'`'s `Err` post states word 1, `StreamExhausted` (`2`), so its tests against `2^64 - 1` at 829
# and 921 take the `Err` exit.
R33 = {829: 830, 921: 922}
# `multilinear_eval`'s calls never fail (`MlCall`: `2 ^ |y|` evaluations), so their failure paths are dead.
DEAD_FAIL = {1857, 1903}

# Each fallible call's failure side of its first test (read from the listing: the tag against the `Err` niche or
# `1`, the pointer against `0`).
ERR_SIDE = {79: 82, 628: 631, 758: 765, 775: 816, 790: 827, 802: 827, 876: 916, 1857: 1864, 1903: 1932, 2133: 2197,
            2187: 2192, 2309: 2314, 2328: 2357, 2344: 2349, 2452: 2457, 2960: 3562}


@functools.lru_cache(maxsize=None)
def map_text():
    return open(MAP).read()


def set_args(ins, i):
    """The argument registers the call at `i` passes: the map's call table (section 7) lists each site's `a0`.."""
    row = re.search(r'^\| %d \| B\d+ \| `[^`]+` \| [^|]* \| ([^|]*) \|' % i, map_text(), re.M)
    return {'x%d' % (10 + int(k)) for k in re.findall(r'\ba(\d)=', row[1])}


# A callee reads, through an argument holding `sp + c`, the bytes `ARG` declares for its argument `aK`, else those
# `OBJ` declares for the object at `sp + c`, else `ESC`; and through every `sp + c'` stored in those bytes, likewise
# (`liveness.py`'s `--arg`, `--obj`, `--frame`, `62ba749f6a`). A result the callee writes before reading (`OUT`,
# `OK_OUT`, its `a0`) is not read.
ARG = {('busLayout', 1): 8, ('doReserveAndHandleGlobal', 0): 24, ('sliceVecE_AsConcatE_Concat', 1): 48,
       ('tryMapNeverShortCircuitCH2be087e3', 3): 32, ('«from»', 1): 96, ('dropGlueVecColumnClaim', 0): 24,
       ('sliceRefSliceE_AsConcatE_Concat', 1): 32, ('rawVecColumnClaim_GrowOne', 0): 24, ('closure2', 1): 40,
       ('form_AsSpecFromElem_FromElemGlobal', 1): 24, ('vecForm_AsSpecFromElem_FromElemGlobal', 1): 24,
       ('asSpecFromIterNestedEMapH0a73a2e7_FromIter', 1): 24, ('asSpecFromIterNestedEMapHe708b3b5_FromIter', 1): 24,
       ('addScaled', 0): 24, ('addScaled', 1): 24, ('form_Evaluate', 0): 24, ('sumChainIntoIterEIntoIterE', 0): 64,
       ('rawVecE_GrowOne', 0): 24, ('dropGlueEnumerateIntoIteHf1b15719', 0): 256, ('memcpy', 1): 120,
       ('dropGlueBusLayout', 0): 56}
# Objects a pointer stored in an argument's bytes reaches: `Vec` headers, `E`s, the layouts.
# `sp + 0x567` is word 0 of `try_map`'s captures (2228), which its inlined closure 1 never loads (it reads the
# captures' words 1 to 3 only): size 0.
# Per call site, the bytes its argument `aK` reaches, where the callee's own `ARG` row is an over-count there: at 3400
# the records iterator is empty (`SOut`'s `iter_end`, 3, and the store of 3 to `alive.start` at 3396), so
# `drop<Enumerate<IntoIter<Side, 3>>>` reads `alive.start` and `alive.end` only.
SITE = {(3400, 0): 16}
OBJ = {0x2d8: 24, 0x4c8: 16, 0x218: 56, 0x250: 56, 0x288: 56, 0x2c0: 24, 0x2f0: 24, 0x320: 16, 0x330: 16, 0x340: 16,
       0x567: 0}


def frames():
    """Before each instruction, the registers and frame slots that hold `sp + c` on every path (`{name: c}`)."""
    ins = listing()
    st = [None] * len(ins)
    st[0] = {}
    work = [0]
    while work:
        i = work.pop()
        e = dict(st[i])
        x = ins[i]
        m = re.match(r'Lopn \(set (x\d+) (.*)\)$', x)
        ml = re.match(r'Lopn \(load (x\d+) d \w+ \(add x2 (0x[0-9a-f]+)\)\)', x)
        ms = re.match(r'Lopn \(store (\w+) \(add x2 (0x[0-9a-f]+)\) (\S+)\)', x)
        if m:
            ma = re.fullmatch(r'\(add (x\d+) (0x[0-9a-f]+)\)', m[2])
            v = (0 if ma[1] == 'x2' else e.get(ma[1])) if ma else None
            if m[1] == 'x2':
                pass
            elif v is not None:
                e[m[1]] = (v + int(ma[2], 16)) & ((1 << 64) - 1)
            else:
                e.pop(m[1], None)
        elif ml:
            v = e.get('m%#x' % int(ml[2], 16))
            if v is None:
                e.pop(ml[1], None)
            else:
                e[ml[1]] = v
        elif x.startswith('Lopn (load'):
            e.pop(re.match(r'Lopn \(load (x\d+)', x)[1], None)
        elif ms:
            k = 'm%#x' % (int(ms[2], 16) & ~7)
            if ms[1] == 'd' and ms[3] in e:
                e[k] = e[ms[3]]
            else:
                e.pop(k, None)
        elif x.startswith('Lcall'):
            for r in CALLER:
                e.pop(r, None)
        for j in step(x, i)[2]:
            if j >= len(ins):
                continue
            old = st[j]
            new = e if old is None else {k: v for k, v in old.items() if e.get(k) == v}
            if new != old:
                st[j] = new
                work.append(j)
    return st


UNDECLARED = set()


@functools.lru_cache(maxsize=None)
def frame_reads():
    """Per call, the frame slots the callee reads through its frame-pointer arguments."""
    ins = listing()
    st = frames()
    out = {}
    for i, x in enumerate(ins):
        m = re.match(r'Lcall -> (\S+)', x)
        if not m or m[1] in STOP or st[i] is None:
            continue
        f, e, rd, todo = m[1], st[i], set(), []
        for r in sorted(set_args(ins, i)):
            k = int(r[1:]) - 10
            if r not in e or (k == 0 and (f in OUT or f in OK_OUT)):
                continue
            todo.append((e[r], SITE.get((i, k), ARG.get((f, k)))))
        seen = set()
        while todo:
            c, n = todo.pop()
            if c >= FRAME or c in seen:
                continue
            seen.add(c)
            if n is None and c not in OBJ:
                UNDECLARED.add((i, f, c))
            n = n if n is not None else OBJ.get(c, ESC)
            if n == 0:
                continue
            for o in range(c - c % 8, min(c + n, FRAME), 8):
                rd.add('m%#x' % o)
                if 'm%#x' % o in e:
                    todo.append((e['m%#x' % o], None))
        out[i] = rd
    return out


def liveness(arity=True, out=2, faint=True):
    """Live registers and slots before each instruction. Without `arity` a call reads all of `a0`..`a7`; with `out`
    `0` a call kills no slot, `1` only a total callee's result, `2` also a fallible one's on success; without `faint`
    a load of a slot into a register dead after it still reads the slot (`liveness.py`'s conservative rules)."""
    ins = listing()
    info = [step(s, i) for i, s in enumerate(ins)]
    if out:
        info = [(u, d | out_slots(ins, i, out == 2), succ) for i, (u, d, succ) in enumerate(info)]
    for i, s in enumerate(ins):
        m = re.match(r'Lcall -> (\S+)', s)
        if m and arity:
            info[i] = (set_args(ins, i) | {'x2'}, info[i][1], info[i][2])
        if m:
            info[i] = (info[i][0] | frame_reads().get(i, set()), info[i][1], info[i][2])
        if s.startswith('Lret') and arity:
            # `verify_bus_balance` returns nothing in `a0`, `a1`: its result is in the slot
            info[i] = (SAVED | {'x1'}, set(), [])
    live = [set() for _ in ins]
    changed = True
    while changed:
        changed = False
        for i in range(len(ins) - 1, -1, -1):
            u, d, succ = info[i]
            o = set().union(*(live[j] for j in succ if j < len(ins)))
            if faint and ins[i].startswith('Lopn (load') and not (d & o):
                u = {x for x in u if not x.startswith('m')}
            new = u | (o - d)
            if new != live[i]:
                live[i], changed = new, True
    return live


ESC = 96   # a callee given `sp + c` may write the slots from `c` up to `c + ESC`


def written():
    """The frame slots some path from the entry may have written before each instruction: a store through `sp`, or
    a call after `sp + c` escaped into a register (the callee may write from `c` up to `c + ESC`)."""
    ins = listing()
    info = [step(s, i) for i, s in enumerate(ins)]
    wr = [None] * len(ins)
    wr[0] = (frozenset(), frozenset())
    work = [0]
    while work:
        i = work.pop()
        w, e = wr[i]
        s = ins[i]
        m = re.match(r'Lopn \(set (x\d+) \(add x2 (0x[0-9a-f]+)\)\)$', s)
        if m and m[1] != 'x2':
            e = e | {int(m[2], 16)}
        w = w | {d for d in info[i][1] if d.startswith('m')}
        if s.startswith('Lcall'):
            w = w | {'m%#x' % o for c in e for o in range(c - c % 8, c + ESC, 8)}
        for j in info[i][2]:
            if j >= len(ins):
                continue
            old = wr[j]
            new = (w, e) if old is None else (old[0] | w, old[1] | e)
            if new != old:
                wr[j] = new
                work.append(j)
    return wr


def live_at(live, label, wr=None):
    L = live[label]
    if wr is not None and wr[label] is not None:
        L = {x for x in L if not x.startswith('m') or x in wr[label][0]}
    rs = {int(x[1:]) for x in L if x.startswith('x')} - {0, 2}
    ms = {int(x[1:], 16) for x in L if x.startswith('m') and int(x[1:], 16) < FRAME}
    return rs, ms


MAP = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'maps', 'verify_bus_balance.md')


def part_starts():
    """The parts' first labels (the map's section 5). A call-site cut that is none of them is auxiliary: it only
    discharges the callee's `Pre` inside a part, so it needs only the callee's arguments; at a boundary (a part's
    first label, or a call that ends its part, the next part starting after it) the whole live set applies."""
    return {int(m[1]) for m in re.finditer(r'^\| B\d+ \| (\d+) to \d+ \|', map_text(), re.M)}


def call_args(label):
    """At a call site (the cut's label is the call), the registers the callee reads."""
    ins = listing()
    m = re.match(r'Lcall -> (\S+)', ins[label])
    if not m:
        return None
    return {int(r[1:]) for r in set_args(ins, label)}


# Live words a twin need not read, per cut name (or `*` for all): register numbers and frame offsets, each with why.
PAYLOAD = 'the `Err` payload, stored at `res + 8` or `res + 16` (`VerifyBusBalancePost` states only the tag)'
# `MlCall` is auxiliary (no part starts at it or right after it): it states the callee's slot conditions for the
# slices `x11`, `x13` name, whatever they hold (`mle`, `pt` are its parameters, tied only by length), so a changed
# pointer names other slices and the cut still holds. Part B21 proves the call from its own cuts, `Ys` and `Vals`,
# which pin the children's buffers and `y` (`x9`).
ML = 'auxiliary call-site cut over the slices it names; their contents are pinned by `Ys`, `Vals` (part B21)'
DEAD = {
    '*': {'x1': 'the return address is stored at entry (`Saved`); a call writes it before any read'},
    'vbb-err-out': {'x10': PAYLOAD + ', at 187'},
    'vbb-ml-call-a': {'x11': ML, 'x13': ML},
    'vbb-ml-call-b': {'x11': ML, 'x13': ML},
    'vbb-err-g': {'x15': PAYLOAD + ', at 2081', 'x16': PAYLOAD + ', at 2080'},
    'vbb-err-l-a': {'x16': PAYLOAD + ' (through `x9` from 2622)', '0x88': PAYLOAD + ' (loaded at 2661)'},
    'vbb-err-l-b': {'0x158': 'the layer, `GkrLayer`\'s field: ' + PAYLOAD + ' (through `x9`, `sp + 0x88`)'},
    'vbb-err-l-c': {'x9': PAYLOAD + ' (through `sp + 0x88`)'},
    'vbb-err-l-d': {'x9': PAYLOAD + ' (through `sp + 0x88`)',
                    '0x148': 'the error word (`StreamExhausted` or `GkrLayer`\'s): ' + PAYLOAD + ' (at 2616, 2619)'},
}


class RecX(list):
    def __init__(self, base, log):
        super().__init__(base)
        self.log = log

    def __getitem__(self, i):
        self.log.add(i)
        return list.__getitem__(self, i)


READS = collections.defaultdict(lambda: (set(), set()))
HITS = collections.Counter()
# A live word counts as covered only when the twin pins it: changing it (each of `DELTAS`, xored in) makes some
# field fail, on one of the cut's first `PIN_VISITS` visits in some constructed state where it held. A word the twin
# reads only to compute something whose verdict it drops (an owned block list, a helper's other result) is not
# pinned.
LIVEW = {}
PINNED = collections.defaultdict(lambda: (set(), set()))
# A live word that held `8` at every visit where it was perturbed is an empty buffer's dangling pointer (Rust's
# `NonNull::dangling()` for an 8-aligned element, as every buffer here is; no frame or heap address is 8), which no
# predicate constrains (WFcommon section 3, "never constrain an empty buffer's pointer"): it is reported under
# `empty-ptr`, not as missing. `TRIED` and `NOT8` record, per cut, the words perturbed and those seen other than 8.
TRIED = collections.defaultdict(set)
NOT8 = collections.defaultdict(set)
PIN_VISITS = 30   # per constructed state (patch), then every `PIN_EVERY`th visit, `PIN_VISITS` more in all
PIN_EVERY = 37
PATCH_HITS = collections.Counter()
SPREAD = collections.Counter()
DELTAS = (1, 8)
# A rerun on a perturbed word that walks memory past `RERUN_S` seconds (a corrupted header read as a huge length)
# counts as noticed: the representation the field states cannot hold of such a length. Each is printed.
RERUN_S = 10
SLOW = []


class Slow(Exception):
    pass


def _alarm(*_):
    raise Slow()


def snapshot():
    return dict(BC.CALLS), {k: (dict(v.__dict__), collections.Counter(getattr(v, 'reached', {})))
                            for k, v in BC.CALLS.items()}


def restore(snap):
    calls, st = snap
    BC.CALLS.clear()
    BC.CALLS.update(calls)
    for k, (d, r) in st.items():
        v = calls[k]
        v.__dict__.clear()
        v.__dict__.update(d)
        if 'reached' in d:
            v.reached = collections.Counter(r)


def wrap(name, fn):
    def rec(cap):
        rx, rm = READS[name]
        sp = cap.x[2]
        s0 = snapshot()
        orig_x, orig_peek = cap.x, cap.peek
        cap.x = RecX(orig_x, rx)

        def peek(a):
            if sp <= a < sp + FRAME:
                rm.add(a - sp)
            return orig_peek(a)
        cap.peek = peek
        try:
            v0 = fn(cap)
        finally:
            cap.x = orig_x
            del cap.peek
        k = PATCH_HITS[name]
        if v0 is None:
            PATCH_HITS[name] += 1
        if v0 is not None or name not in LIVEW:
            pass
        elif k < PIN_VISITS or k % PIN_EVERY == 0 and SPREAD[name] < PIN_VISITS:
            SPREAD[name] += k >= PIN_VISITS
            s1 = snapshot()
            pr, pm = PINNED[name]
            rs, ms = LIVEW[name]
            for kind, w in [('r', r) for r in sorted(rs - pr)] + [('m', o) for o in sorted(ms - pm)]:
                old = cap.x[w] if kind == 'r' else cap.peek(sp + w)
                TRIED[name].add((kind, w))
                if old != 8:
                    NOT8[name].add((kind, w))
                for dl in DELTAS:
                    restore(s0)
                    if kind == 'r':
                        old = cap.x[w]
                        cap.x[w] = old ^ dl
                    else:
                        old = cap.peek(sp + w)
                        cap.put_bytes(sp + w, struct.pack('<Q', old ^ dl))
                    signal.signal(signal.SIGALRM, _alarm)
                    signal.setitimer(signal.ITIMER_REAL, RERUN_S)
                    try:
                        v = fn(cap)
                    except Slow:
                        v = 'slow'
                        SLOW.append((name, kind, w, dl))
                    except Exception as ex:
                        v = 'raised %r' % ex
                    finally:
                        signal.setitimer(signal.ITIMER_REAL, 0)
                        if kind == 'r':
                            cap.x[w] = old
                        else:
                            cap.put_bytes(sp + w, struct.pack('<Q', old))
                    if v is not None:
                        (pr if kind == 'r' else pm).add(w)
                        break
            restore(s1)
            print('pinned %s visit %d: %d of %d words' % (name, HITS[name] + 1, len(pr) + len(pm), len(rs) + len(ms)),
                  file=sys.stderr, flush=True)
        HITS[name] += 1
        return v0
    return rec


def main():
    a = sys.argv[1:]
    only = cached = save = None
    while a and a[0].startswith('--'):
        if a[0] == '--only':
            only = a[1].split(',')
        elif a[0] == '--reads':
            cached = a[1]
        elif a[0] == '--save-reads':
            save = a[1]
        a = a[2:]
    words = None
    if not cached:
        d = open(a[0], 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
    labels = {}
    ins = listing()
    assert ins[0] == 'Lopn (set x2 (add x2 0xfffffffffffffa30))' and FRAME <= 0x5d0, 'the frame is sp .. sp + 0x5d0'
    starts = part_starts()
    live, wr = liveness(), written()
    for n, (mod, lab, fn) in list(BC.CUTS.items()):
        labels[n] = L = (lab - BC.ENTRY) // 4
        rs, ms = live_at(live, L, wr)
        args = call_args(L)
        if args is not None and not (L in starts or L + 1 in starts):
            rs, ms = rs & args, set()
        LIVEW[n] = (rs, ms)
        capture.CUTS[n] = BC.CUTS[n] = (mod, lab, wrap(n, fn))
    if cached:
        for n, (rx, rm, h, tr, n8) in json.load(open(cached)).items():
            TRIED[n], NOT8[n] = {tuple(x) for x in tr}, {tuple(x) for x in n8}
            PINNED[n] = (set(rx), set(rm))
            HITS[n] = h
    else:
        for p in [p for p in FZ.PATCHES if only is None or p in only]:
            PATCH_HITS.clear()
            SPREAD.clear()
            FZ.run((p, words, []))
    if save:
        json.dump({n: (sorted(PINNED[n][0]), sorted(PINNED[n][1]), HITS[n], sorted(TRIED[n]), sorted(NOT8[n]))
                   for n in BC.CUTS}, open(save, 'w'))
    cons, ar = liveness(False, 0, False), liveness(True, 0, False)
    to, ou = liveness(True, 1, False), liveness(True, 2, False)
    bad = 0
    for n in sorted(BC.CUTS, key=lambda n: labels[n]):
        L = labels[n]
        rs, ms = live_at(live, L, wr)
        # what `liveness.py`'s conservative rules would call live and these drop, by rule
        c_r, c_m = live_at(cons, L)
        a_r, a_m = live_at(ar, L)
        t_r, t_m = live_at(to, L)
        u_r, u_m = live_at(ou, L)
        o_r, o_m = live_at(live, L)
        drops = [('arity', ['x%d' % r for r in sorted(c_r - a_r)] + ['%#x' % o for o in sorted(c_m - a_m)]),
                 ('out-kill', ['%#x' % o for o in sorted(a_m - t_m)]),
                 ('ok-kill', ['%#x' % o for o in sorted(t_m - u_m)]),
                 ('dead-load', ['x%d' % r for r in sorted(u_r - o_r)] + ['%#x' % o for o in sorted(u_m - o_m)]),
                 ('unwritten', ['%#x' % o for o in sorted(o_m - ms)])]
        args = call_args(L)
        kind = '' if args is None else 'boundary' if L in starts or L + 1 in starts else 'auxiliary'
        if kind == 'auxiliary':
            drops.append(('call-cut', ['x%d' % r for r in sorted(rs - args)] + ['%#x' % o for o in sorted(ms)]))
            rs, ms = rs & args, set()
        rx, rm = PINNED[n]
        dead = dict(DEAD['*'], **DEAD.get(n, {}))
        miss_r = sorted(r for r in rs if r not in rx and 'x%d' % r not in dead)
        miss_m = sorted(o for o in ms if o not in rm and '%#x' % o not in dead)
        empty = [('r', r) for r in miss_r] + [('m', o) for o in miss_m]
        empty = [(k, w) for k, w in empty if (k, w) in TRIED[n] and (k, w) not in NOT8[n]]
        if empty:
            drops.append(('empty-ptr', ['x%d' % w if k == 'r' else '%#x' % w for k, w in empty]))
            miss_r = [r for r in miss_r if ('r', r) not in empty]
            miss_m = [o for o in miss_m if ('m', o) not in empty]
        used = sorted(k for k in dead if (k.startswith('x') and int(k[1:]) in rs and int(k[1:]) not in rx) or
                      (k.startswith('0x') and int(k, 16) in ms and int(k, 16) not in rm))
        if not HITS[n]:
            status = 'UNREACHED'
        else:
            status = 'ok' if not (miss_r or miss_m) else 'MISSING'
        bad += status != 'ok'
        print('%-18s L%-5d %-9s %-9s missing regs %s; slots %s' % (
            n, L, status, kind or 'interior', ' '.join('x%d' % r for r in miss_r) or '-',
            ' '.join('%#x' % o for o in miss_m) or '-'))
        for k in used:
            print('    dead on purpose %s: %s' % (k, dead[k]))
        for rule, ws in drops:
            if ws:
                print('    dropped (%s): %s' % (rule, ' '.join(ws)))
    eb, es = err_reads()
    print('ok-kill: the fallible calls\' failure paths read their unstated result words only into:')
    for k, why in ERR_READS.items():
        sites = sorted({i for i, j, w in es if (w == 'test' and j == k) or w == k})
        print('    %s (calls %s): %s' % ('test at %d' % k if isinstance(k, int) else k, ' '.join(map(str, sites)), why))
    for i, j, w in eb:
        print('    UNJUSTIFIED: the call at %d, its failure path at %d: %s' % (i, j, w))
    for n, kind, w, dl in SLOW:
        print('    slow: %s, %s %s ^ %d: the rerun walked memory past %ds, counted as noticed' % (
            n, 'register' if kind == 'r' else 'slot', w if kind == 'r' else '%#x' % w, dl, RERUN_S))
    for i, f, c in sorted(UNDECLARED):
        print('    UNDECLARED: the call at %d (%s) reads through `sp + %#x`, no size declared (`ARG`, `OBJ`)' % (
            i, f, c))
    print('summary: %d cuts, %d not ok; %d unjustified failure-path reads; %d undeclared frame reads' % (
        len(BC.CUTS), bad, len(eb), len(UNDECLARED)))
    sys.exit(1 if bad or eb or UNDECLARED else 0)


if __name__ == '__main__':
    main()
