# Liveness over a generated template (`Rv64mc/GenF/Tmpl/...`), for WFcommon rule 17: at each cut label, the registers
# live there and the frame slots loaded before their next store, which the cut must state (or the map must list as dead
# on purpose).
#
#   python3 -I liveness.py TEMPLATE.lean [LABEL ...]      the live sets at the given labels (default: every label)
#   python3 -I liveness.py TEMPLATE.lean --cuts CUT.lean [OPTIONS] LABEL:Pred ...
#       also what each cut `Pred` (a def of CUT.lean, through the defs it names) does not mention: `r .xN`,
#       `getMem (X.at_ 0xOFF)`, or the words a structural predicate at `X.at_ 0xOFF` covers (SPAN); exits 1 on a gap. OPTIONS:
#       --dead MAP        lines `L[,L..] W[,W..] reason`, W a register `xN` or a slot `0xOFF`: dead on purpose
#       --decided L:taken,L:fall,..   branches the precondition decides (the other arm is not followed)
#       --exact-args      a call's arguments are only the argument registers written in its block (back to the
#                         nearest branch or goto target)
#       --sret f:bytes,.. a call to `f` with `a0 = sp + c` writes `c .. c + bytes` first (the contract's `SlotOut`)
#       --saved LO:HI     the spill slots, which the cut's frame predicate states
#
# Registers: `x0` is never live. A call uses `a0`..`a7` (conservatively: the callee's arity is not in the listing) and
# the link register's base, and kills the caller-saved registers (`ra`, `t0`..`t6`, `a0`..`a7`); a return uses `ra`,
# `sp`, `s0`..`s11` (the callee-saved values the caller expects back) and `a0`, `a1`. Frame slots: loads and stores
# through `sp` plus a constant, the offset normalised to the entry `sp` (`sp` moves only by constants); a slot whose
# address escapes into a register (`rd := sp + c`) is reported as escaped, and slots within 96 bytes after an escaped
# address are marked `*`: a callee given that address may write them first (an `sret` slot, an out-buffer), in which
# case they are live here only by this tool's conservatism; check each `*` against the callee's `Out`. Likewise the
# `a0`..`a7` a call uses are all reported live before it; the cut needs only the callee's actual arguments.
import re, sys

ESC = 96   # bytes from an escaped address within which a slot is marked `*` (a callee may write it)
NORET = ('halt', 'panicFmt', 'panicBoundsCheck', 'sliceIndexFail', 'panic')  # calls with no successor
EXACT_ARGS = False  # `--exact-args` (below)
SRET = {}  # `--sret f:bytes,...` (below)
DECIDED = {}  # `--decided L:taken,L:fall`: branches the precondition decides (the other arm is not followed)

CALLER = ['x1', 'x5', 'x6', 'x7'] + ['x%d' % k for k in range(10, 18)] + ['x%d' % k for k in range(28, 32)]
ARGS = ['x%d' % k for k in range(10, 18)]
RET = ['x1', 'x2', 'x8', 'x9'] + ['x%d' % k for k in range(18, 28)] + ['x10', 'x11']
NAMES = {'x1': 'ra', 'x2': 'sp', 'x8': 's0', 'x9': 's1'}
NAMES.update({'x%d' % k: 'a%d' % (k - 10) for k in range(10, 18)})
NAMES.update({'x%d' % k: 's%d' % (k - 16) for k in range(18, 28)})
NAMES.update({'x5': 't0', 'x6': 't1', 'x7': 't2'})
NAMES.update({'x%d' % k: 't%d' % (k - 25) for k in range(28, 32)})


def regs_of(s):
    return set(re.findall(r'Reg\.(x\d+)', s)) - {'x0'}


def sp_off(s):
    """The constant `c` of an address expression `sp + c`, or None."""
    m = re.fullmatch(r'\s*\(?Expr\.bin \(BinOp\.add\) \(Expr\.reg \(Reg\.x2\)\) \(Expr\.imm (0x[0-9a-f]+)#64\)\)?\s*', s)
    if not m:
        return None
    v = int(m.group(1), 16)
    return v - (1 << 64) if v >> 63 else v


def groups(s):
    """The top-level parenthesised groups of `s`, without their parentheses."""
    out, depth, start = [], 0, None
    for k, ch in enumerate(s):
        if ch == '(':
            if depth == 0:
                start = k + 1
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0:
                out.append(s[start:k])
    return out


def parse(path):
    """The listing as a list of (kind, data), labels mapped to positions."""
    ins, lab = [], {}
    for line in open(path):
        t = line.strip().rstrip(',').rstrip(']')
        m = re.match(r'LinstrR\.Llabel \(LabelKind\.\w+\) (\d+)', t)
        if m:
            lab[int(m.group(1))] = len(ins)
            ins.append(('label', int(m.group(1))))
            continue
        if t.startswith('LinstrR.Lopn ('):
            op = groups(t[len('LinstrR.Lopn '):])[0]
            g = groups(op)
            if op.startswith('Op.set'):
                ins.append(('set', regs_of(g[0]).pop(), '(' + g[1] + ')'))
            elif op.startswith('Op.load'):
                ins.append(('load', regs_of(g[0]).pop(), '(' + g[2] + ')', g[1].split('.')[1]))
            elif op.startswith('Op.store'):
                ins.append(('store', '(' + g[1] + ')', '(' + g[2] + ')', g[0].split('.')[1]))
            else:
                raise SystemExit('unknown op: ' + op[:80])
        elif t.startswith('LinstrR.Lcond'):
            m = re.match(r'LinstrR\.Lcond (.*) (\d+)$', t)
            ins.append(('cond', m.group(1), int(m.group(2))))
        elif t.startswith('LinstrR.Lgoto'):
            ins.append(('goto', int(t.split()[1])))
        elif t.startswith('LinstrR.Lcall'):
            ins.append(('call', t))
        elif t.startswith('LinstrR.Lret'):
            ins.append(('ret',))
    return ins, lab


def width(w):
    return {'b1': 1, 'b2': 2, 'b4': 4, 'b8': 8}.get(w, 8)


def analyse(ins, lab, arity=None, callmem=None, noreturn=()):
    """`arity`, if given, maps a callee's `Link` name to the argument registers it reads (it overrides
    `--exact-args`); `callmem` maps a call's position to the frame bytes it writes before any read (`kill`) and reads
    (`gen`), each a list of (offset from the call's `sp`, width): a callee's out-slot and the frame values it reads
    through a pointer; a call to a callee named in `noreturn`, as in `NORET`, has no successor (`whir2_live.py`)."""
    n = len(ins)
    # sp's offset from entry at each position (straight-line moves by constants)
    succ = []
    for k, x in enumerate(ins):
        if x[0] == 'goto':
            succ.append([lab[x[1]]])
        elif x[0] == 'cond':
            lk = next(l for l, j in lab.items() if j == k - 1) if k and ins[k - 1][0] == 'label' else None
            arm = DECIDED.get(lk)
            succ.append([lab[x[2]]] if arm == 'taken' else [k + 1] if arm == 'fall' or k + 1 >= n
                        else [k + 1, lab[x[2]]])
        elif x[0] == 'ret' or x[0] == 'call' and any('L.%s.idx' % f in x[1] for f in NORET + tuple(noreturn)):
            succ.append([])
        else:
            succ.append([k + 1] if k + 1 < n else [])
    # sp's offset from entry, along control flow (an early return's epilogue does not shift the code after it)
    delta, esc, todo = [None] * n, set(), [0]
    delta[0] = 0
    while todo:
        k = todo.pop()
        x, d = ins[k], delta[k]
        if x[0] == 'set' and x[1] == 'x2':
            d += sp_off(x[2]) or 0
        elif x[0] == 'set' and sp_off(x[2]) is not None:
            esc.add(d + sp_off(x[2]))
        for j in succ[k]:
            if delta[j] is None:
                delta[j] = d
                todo.append(j)
            elif delta[j] != d:
                raise SystemExit('sp offset differs at position %d: %d and %d' % (j, delta[j], d))
    delta = [0 if v is None else v for v in delta]
    # A call's arguments: with `--exact-args`, the argument registers written in its block before it (the
    # callee's arity is not in the listing; a register set further back counts as unused); else all of `a0`..`a7`.
    targets = {lab[x[1]] for x in ins if x[0] == 'goto'} | {lab[x[2]] for x in ins if x[0] == 'cond'}
    args = [set(ARGS)] * n
    if EXACT_ARGS:
        for k, x in enumerate(ins):
            if x[0] == 'call':
                got, j = set(), k - 1
                while j >= 0 and ins[j][0] in ('set', 'load', 'store', 'label') and not (
                        ins[j][0] == 'label' and j in targets and j != k - 1):
                    if ins[j][0] in ('set', 'load') and ins[j][1] in ARGS:
                        got.add(ins[j][1])
                    j -= 1
                args[k] = got
    # A call writes its result slot first (`--sret callee:bytes`, the callee contract's `SlotOut`), when `a0` is
    # set to `sp + c` in its block.
    sret = [None] * n
    for k, x in enumerate(ins):
        if x[0] == 'call':
            m = re.search(r'\[L\.«?(\w+)»?\.idx\]', x[1])
            j = k - 1
            while j >= 0 and ins[j][0] in ('set', 'load', 'store', 'label') and not (
                    ins[j][0] in ('set', 'load') and ins[j][1] == 'x10'):
                j -= 1
            if m and m.group(1) in SRET and j >= 0 and ins[j][0] == 'set' and sp_off(ins[j][2]) is not None:
                sret[k] = (sp_off(ins[j][2]), SRET[m.group(1)])
    live = [(set(), set()) for _ in range(n + 1)]
    changed = True
    while changed:
        changed = False
        for k in range(n - 1, -1, -1):
            r, s = set(), set()
            for j in succ[k]:
                r |= live[j][0]
                s |= live[j][1]
            x = ins[k]
            if x[0] == 'set':
                r.discard(x[1])
                r |= regs_of(x[2])
            elif x[0] == 'load':
                r.discard(x[1])
                r |= regs_of(x[2])
                c = sp_off(x[2])
                if c is not None:
                    s.add((delta[k] + c, width(x[3])))
            elif x[0] == 'store':
                c = sp_off(x[1])
                if c is not None:
                    s = {(o, w) for o, w in s if not (delta[k] + c <= o and o + w <= delta[k] + c + width(x[3]))}
                r |= regs_of(x[1]) | regs_of(x[2])
            elif x[0] == 'cond':
                r |= regs_of(x[1])
            elif x[0] == 'call':
                if sret[k] is not None:
                    c, wd = sret[k]
                    s = {(o, w) for o, w in s if not (delta[k] + c <= o and o + w <= delta[k] + c + wd)}
                r -= set(CALLER)
                m = re.search(r'\[L\.«?(\w+?)»?\.idx\]', x[1])
                used = set(arity[m.group(1)]) if arity and m and m.group(1) in arity else args[k]
                r |= used | regs_of(x[1].split('Target.')[1])
                if callmem and k in callmem:
                    kill, gen = callmem[k]
                    for c, w in kill:
                        s = {(o, ww) for o, ww in s if not (delta[k] + c <= o and o + ww <= delta[k] + c + w)}
                    s |= {(delta[k] + c + j, 8) for c, w in gen for j in range(0, w, 8)}
            elif x[0] == 'ret':
                r = set(RET)
            if (r, s) != live[k]:
                live[k] = (r, s)
                changed = True
    return live, delta, esc


SPAN = {'EVecAtH': 3, 'EAtH': 2, 'KeccakClaimAtH': 11, 'OptVecAt': 3, 'VecAt': 3}  # words at `X.at_ off`
SAVED = set()  # `--saved LO:HI`: the callee-saved spill slots, which the cut's frame predicate (`Fr`) states


def lean_defs(path):
    out, cur = {}, None
    for line in open(path):
        m = re.match(r'(?:def|abbrev) (\w+)', line)
        if m or re.match(r'(?:theorem|lemma|structure|namespace|end |/-)', line):
            cur = m.group(1) if m else None
            if cur:
                out[cur] = ''
        if cur:
            out[cur] += line
    return out


def mentions(name, ds, seen):
    if name in seen or name not in ds:
        return set(), set()
    seen.add(name)
    body = ds[name]
    rs = {'x' + x for x in re.findall(r'\br \.x(\d+)', body)}
    ss = {int(x, 16) for x in re.findall(r'getMem \(X\.at_ (0x[0-9a-f]+)\)', body)}
    for pred, a in re.findall(r'\b(\w+) M \(X\.at_ (0x[0-9a-f]+)\)', body):
        ss |= {int(a, 16) + 8 * k for k in range(SPAN.get(pred, 1))}
    for ident in set(re.findall(r'\b([A-Z]\w*)\b', body)) - {name}:
        a, b = mentions(ident, ds, seen)
        rs |= a
        ss |= b
    return rs, ss


def cuts(path, args):
    lean, dead, i = None, {}, 0
    while i < len(args):
        if args[i] == '--cuts':
            lean = lean_defs(args[i + 1])
        elif args[i] == '--dead':
            for line in open(args[i + 1]):
                for l, w in re.findall(r'^(\d+(?:,\d+)*) ((?:x\d+|0x[0-9a-f]+)(?:,(?:x\d+|0x[0-9a-f]+))*) ', line):
                    for l1 in l.split(','):
                        dead.setdefault(int(l1), set()).update(w.split(','))
        elif args[i] == '--exact-args':
            global EXACT_ARGS
            EXACT_ARGS, i = True, i - 1
        elif args[i] == '--saved':
            lo, hi = (int(v, 0) for v in args[i + 1].split(':'))
            SAVED.update(range(lo, hi, 8))
        elif args[i] == '--sret':
            SRET.update({f: int(b, 0) for f, b in (kv.split(':') for kv in args[i + 1].split(','))})
        elif args[i] == '--decided':
            DECIDED.update({int(k): v for k, v in (kv.split(':') for kv in args[i + 1].split(','))})
        else:
            break
        i += 2
    ins, lab = parse(path)
    live, delta, esc = analyse(ins, lab)
    gaps = 0
    for a in args[i:]:
        l, name = a.split(':')
        k = lab[int(l)]
        r, s = live[k]
        rm, sm = mentions(name, lean, set())
        d = dead.get(int(l), set())
        miss = [x for x in sorted(r - rm - {'x2'}, key=lambda x: int(x[1:])) if x not in d]
        miss += ['0x%x' % (o - delta[k]) for o, w in sorted(s)
                 if o - delta[k] not in sm and o - delta[k] not in SAVED and '0x%x' % (o - delta[k]) not in d]
        gaps += len(miss)
        print('label %s %s: regs %s; slots %s; not in the cut: %s' % (
            l, name, ' '.join(sorted(r, key=lambda x: int(x[1:]))),
            ' '.join('0x%x' % (o - delta[k]) for o, w in sorted(s)), ' '.join(miss) or 'none'))
    print('gaps: %d' % gaps)
    sys.exit(1 if gaps else 0)


def main():
    if '--cuts' in sys.argv:
        return cuts(sys.argv[1], sys.argv[2:])
    path, want = sys.argv[1], [int(a) for a in sys.argv[2:]]
    ins, lab = parse(path)
    live, delta, esc = analyse(ins, lab)
    key = lambda r: int(r[1:])
    print('liveness of %s (%d instructions, %d labels); escaped frame slots (entry-sp offsets): %s' % (
        path, sum(1 for x in ins if x[0] != 'label'), len(lab), sorted(esc) or '-'))
    for l in want or sorted(lab):
        k = lab[l]
        r, s = live[k]
        print('label %d: regs %s; frame slots (sp + off, bytes) %s' % (
            l, ' '.join('%s/%s' % (x, NAMES.get(x, x)) for x in sorted(r, key=key)) or '-',
            ' '.join('sp+%d:%d%s' % (o - delta[k], w, '*' if any(e <= o < e + ESC for e in esc) else '')
                     for o, w in sorted(s)) or '-'))


if __name__ == '__main__':
    main()
