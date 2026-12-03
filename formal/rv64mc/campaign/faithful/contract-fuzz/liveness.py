# Liveness over a generated template (`Rv64mc/GenF/Tmpl/...`), for WFcommon rule 17: at each cut label, the registers
# live there and the frame slots loaded before their next store, which the cut must state (or the map must list as dead
# on purpose).
#
#   python3 -I liveness.py [OPTION ...] TEMPLATE.lean [LABEL ...]   the live sets at the given labels (default: every
#   label); the options (below: --frame, --index, --obj, --arg, --out, --calls, --arity) may come from a file, one
#   function's per file (`$(cat F.args)`)
#
# Registers: `x0` is never live. A call uses `a0`..`a7` (conservatively: the callee's arity is not in the listing) and
# the link register's base, and kills the caller-saved registers (`ra`, `t0`..`t6`, `a0`..`a7`); a return uses `ra`,
# `sp`, `s0`..`s11` (the callee-saved values the caller expects back) and `a0`, `a1`. Frame slots: loads and stores
# through `sp` plus a constant, the offset normalised to the entry `sp` (`sp` moves only by constants); a slot whose
# address escapes into a register (`rd := sp + c`) is reported as escaped, and slots within 96 bytes after an escaped
# address are marked `*`: a callee given that address may write them first (an `sret` slot, an out-buffer), in which
# case they are live here only by this tool's conservatism; check each `*` against the callee's `Out`. Likewise the
# `a0`..`a7` a call uses are all reported live before it; the cut needs only the callee's actual arguments.
#
# Frame pointers (`--frame`): a forward pass tracks the registers and frame slots that hold `sp + c` (set by
# `rd := r + imm` from such a register, stored to and reloaded from a frame slot), so a load or store through one is a
# frame access like one through `sp`. An address that adds an unknown index to a frame pointer reads every slot of the
# window `--index C:BYTES` declares for its base `sp + C` (the `sp` at the access) and writes none; an undeclared one
# stops the run. A call reads, through each argument holding a frame pointer `sp + C`, the bytes `--arg NAME:K:BYTES`
# declares for callee `NAME`'s `aK`, else those `--obj C:BYTES` declares for the object at `sp + C`, else `ESC`; and
# through each frame pointer stored in those bytes the same way, transitively. `--out NAME:K:BYTES` declares that `NAME`
# writes `BYTES` at `aK` before it reads any (an `sret` or out-buffer, as the callee's `Out` says): those slots are
# killed, not read. `--calls` lists each call with its frame-pointer arguments (the escapes to check). `--arity NAME:N`
# declares that `NAME` reads only `a0`..`a(N-1)` (with or without `--frame`).
import re, sys

ESC = 96   # bytes from an escaped address within which a slot is marked `*` (a callee may write it)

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
        t = line.strip().rstrip(',').rstrip(']')   # a chunk of the listing ends with `]`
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


def expr(s):
    """An `Expr` as a tree: ('reg', r), ('imm', v or None), (binop, a, b)."""
    s = s.strip()
    while s.startswith('(') and groups(s) == [s[1:-1]]:
        s = s[1:-1].strip()
    if s.startswith('Expr.reg'):
        return ('reg', regs_of(s).pop() if regs_of(s) else 'x0')
    if s.startswith('Expr.imm'):
        m = re.match(r'Expr\.imm (0x[0-9a-f]+)#64', s)
        return ('imm', int(m.group(1), 16) if m else None)
    if s.startswith('Expr.bin'):
        g = groups(s)
        return (g[0].split('.')[1], expr(g[1]), expr(g[2]))
    return ('?',)


def ev(e, env):
    """The value of `e`: ('fp', c) for `sp + c` (entry-sp offset), ('fpx', c) for `sp + c` plus an unknown index,
    ('c', v) a constant, or None."""
    M = (1 << 64) - 1
    if e[0] == 'reg':
        return ('c', 0) if e[1] == 'x0' else env.get(e[1])
    if e[0] == 'imm':
        return None if e[1] is None else ('c', e[1])
    if len(e) != 3:
        return None
    a, b = ev(e[1], env), ev(e[2], env)
    if e[0] == 'add':
        if a and b and a[0] == 'c' and b[0] == 'c':
            return ('c', (a[1] + b[1]) & M)
        for x, y in ((a, b), (b, a)):
            if x and x[0] in ('fp', 'fpx'):
                if y and y[0] == 'c' and x[0] == 'fp':
                    v = (x[1] + y[1]) & M
                    return ('fp', v - (1 << 64) if v >> 63 else v)
                return ('fpx', x[1])
        return None
    if a and b and a[0] == 'c' and b[0] == 'c':
        f = {'shl': lambda u, v: u << (v & 63), 'sub': lambda u, v: u - v, 'and': lambda u, v: u & v,
             'or': lambda u, v: u | v, 'xor': lambda u, v: u ^ v, 'mul': lambda u, v: u * v,
             'lshr': lambda u, v: u >> (v & 63)}.get(e[0])
        return ('c', f(a[1], b[1]) & M) if f else None
    return None


def meet(u, v):
    """Two values joined at a merge: equal ones kept, two frame pointers an indexed one from the lower base."""
    if u == v:
        return u
    if u and v and u[0] in ('fp', 'fpx') and v[0] in ('fp', 'fpx'):
        return ('fpx', min(u[1], v[1]))
    return None


def frames(ins, lab, delta, succ):
    """Per position, the registers and frame slots (entry-sp offsets) known to hold a frame pointer or a constant."""
    n = len(ins)
    preds = [[] for _ in range(n)]
    for k in range(n):
        for j in succ[k]:
            preds[j].append(k)
    IN = [None] * n
    IN[0] = ({'x2': ('fp', 0)}, {})
    work = [0]
    while work:
        k = work.pop()
        R, S = dict(IN[k][0]), dict(IN[k][1])
        x = ins[k]
        if x[0] == 'set':
            v = ev(expr(x[2]), R)
            R.pop(x[1], None)
            if v is not None:
                R[x[1]] = v
        elif x[0] == 'load':
            a = ev(expr(x[2]), R)
            R.pop(x[1], None)
            if a and a[0] == 'fp' and width(x[3]) == 8 and a[1] in S:
                R[x[1]] = S[a[1]]
        elif x[0] == 'store':
            a = ev(expr(x[1]), R)
            v = ev(expr(x[2]), R)
            if a and a[0] == 'fp':
                for o in [o for o in S if a[1] - 7 <= o < a[1] + width(x[3])]:
                    del S[o]
                if v is not None and v[0] == 'fp' and width(x[3]) == 8:
                    S[a[1]] = v
            elif a and a[0] == 'fpx':
                S = {}
        elif x[0] == 'call':
            for r in CALLER:
                R.pop(r, None)
            for a in ARGS:
                v = IN[k][0].get(a)
                if v and v[0] == 'fp':   # the callee may overwrite what its frame-pointer argument points at
                    S = {o: w for o, w in S.items() if not v[1] <= o < v[1] + ESC}
                elif v and v[0] == 'fpx':
                    S = {}
        for j in succ[k]:
            if IN[j] is None:
                IN[j] = (R, S)
                work.append(j)
            else:
                R2 = {r: w for r, v in IN[j][0].items() if (w := meet(v, R.get(r))) is not None}
                S2 = {o: w for o, v in IN[j][1].items() if (w := meet(v, S.get(o))) is not None}
                if (R2, S2) != IN[j]:
                    IN[j] = (R2, S2)
                    work.append(j)
    return [x if x is not None else ({}, {}) for x in IN]


def callee(x):
    m = re.search(r'\[L\.(\w+)\.idx\]', x[1])
    return m.group(1) if m else '?'


def call_reads(k, x, env, opts, d):
    """The frame slots (offset, 8) call `x` reads and those it writes first, through its frame-pointer arguments."""
    R, S = env
    name, reads, outs, seen = callee(x), set(), set(), set()
    todo = []
    for i, a in enumerate(ARGS):
        v = R.get(a)
        if v and v[0] in ('fp', 'fpx'):
            if v[0] == 'fpx':
                raise SystemExit('label %s: call %s gets an indexed frame pointer in a%d' % (k, name, i))
            if (name, i) in opts['out']:
                outs |= {(v[1] + 8 * j, 8) for j in range(opts['out'][(name, i)] // 8)}
            else:
                todo.append((v[1], opts['arg'].get((name, i), opts['obj'].get(v[1] - d, ESC))))
    while todo:
        c, b = todo.pop()
        for o in range(c, c + b, 8):
            if o in seen:
                continue
            seen.add(o)
            reads.add((o, 8))
            if o in S:
                todo.append((S[o][1], opts['obj'].get(S[o][1] - d, ESC)))
    return reads, outs - reads


def analyse(ins, lab, opts=None):
    n = len(ins)
    # sp's offset from entry at each position (straight-line moves by constants)
    delta, d, esc = [0] * n, 0, set()
    for k, x in enumerate(ins):
        delta[k] = d
        if x[0] == 'set' and x[1] == 'x2':
            c = sp_off(x[2])
            d += c if c is not None else 0
        elif x[0] == 'set' and x[1] != 'x2' and sp_off(x[2]) is not None:
            esc.add(delta[k] + sp_off(x[2]))
    succ = []
    for k, x in enumerate(ins):
        if x[0] == 'goto':
            succ.append([lab[x[1]]])
        elif x[0] == 'cond':
            succ.append([k + 1, lab[x[2]]] if k + 1 < n else [lab[x[2]]])
        elif x[0] == 'ret':
            succ.append([])
        else:
            succ.append([k + 1] if k + 1 < n else [])
    arity = (opts or {}).get('arity', {})
    env = frames(ins, lab, delta, succ) if opts and opts.get('frame') else None
    for k in range(n if env else 0):   # sp's offset per path (the straight-line one is wrong past an early epilogue)
        v = env[k][0].get('x2')
        if v and v[0] == 'fp':
            delta[k] = v[1]
    if env:
        esc = {delta[k] + sp_off(x[2]) for k, x in enumerate(ins)
               if x[0] == 'set' and x[1] != 'x2' and sp_off(x[2]) is not None}
    calls = []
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
                a = frame_addr(x[2], k, delta, env, opts)
                if a is not None and a[0] == 'fp':
                    s.add((a[1], width(x[3])))
                elif a is not None:
                    s |= a[1]
            elif x[0] == 'store':
                a = frame_addr(x[1], k, delta, env, opts)
                if a is not None and a[0] == 'fp':
                    c = a[1]
                    s = {(o, w) for o, w in s if not (c <= o and o + w <= c + width(x[3]))}
                r |= regs_of(x[1]) | regs_of(x[2])
            elif x[0] == 'cond':
                r |= regs_of(x[1])
            elif x[0] == 'call':
                r -= set(CALLER)
                r |= set(ARGS[:arity.get(callee(x), 8)]) | regs_of(x[1].split('Target.')[1])
                if env:
                    rd, wr = call_reads(lab_of(ins, k), x, env[k], opts, delta[k])
                    s = {(o, w) for o, w in s if (o, 8) not in wr} | rd
            elif x[0] == 'ret':
                r = set(RET)
            if (r, s) != live[k]:
                live[k] = (r, s)
                changed = True
    return live, delta, esc, env


def lab_of(ins, k):
    while k >= 0 and ins[k][0] != 'label':
        k -= 1
    return ins[k][1] if k >= 0 else '?'


def frame_addr(e, k, delta, env, opts):
    """('fp', c) for a frame slot at entry-sp offset `c`, ('fpx', slots) for an indexed frame access, or None."""
    if not env:
        c = sp_off(e)
        return None if c is None else ('fp', delta[k] + c)
    a = ev(expr(e), env[k][0])
    if a is None or a[0] == 'c':
        return None
    if a[0] == 'fp':
        return a
    if a[1] - delta[k] not in opts['index']:
        raise SystemExit('label %s: indexed frame access from sp%+#x; declare it with --index' % (
            lab_of(INS, k), a[1] - delta[k]))
    return ('fpx', {(o, 8) for o in range(a[1], a[1] + opts['index'][a[1] - delta[k]], 8)})


def main():
    global INS
    args, frame, list_calls = sys.argv[1:], False, False
    opts = {'out': {}, 'arg': {}, 'index': {}, 'obj': {}, 'arity': {}}
    rest = []
    while args:
        a = args.pop(0)
        if a == '--frame':
            frame = True
        elif a == '--calls':
            list_calls = True
        elif a in ('--out', '--arg'):
            name, kk, b = args.pop(0).split(':')
            opts[a[2:]][(name, int(kk))] = int(b, 0)
        elif a == '--arity':
            name, kk = args.pop(0).split(':')
            opts['arity'][name] = int(kk)
        elif a in ('--index', '--obj'):
            c, b = args.pop(0).split(':')
            opts[a[2:]][int(c, 0)] = int(b, 0)
        else:
            rest.append(a)
    path, want = rest[0], [int(a) for a in rest[1:]]
    ins, lab = parse(path)
    INS = ins
    opts['frame'] = frame
    live, delta, esc, env = analyse(ins, lab, opts)
    if list_calls and env:
        for k, x in enumerate(ins):
            if x[0] == 'call':
                fa = ['a%d=sp%+d%s' % (i, env[k][0][a][1] - delta[k], '+i' if env[k][0][a][0] == 'fpx' else '')
                      for i, a in enumerate(ARGS) if (env[k][0].get(a) or ('',))[0] in ('fp', 'fpx')]
                if fa:
                    print('call at label %s to %s: %s' % (lab_of(ins, k), callee(x), ' '.join(fa)))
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
