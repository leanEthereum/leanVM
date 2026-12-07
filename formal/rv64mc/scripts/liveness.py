# Liveness over a generated template (`Rv64mc/Gen/Tmpl/...`), for the cut check of `notes/how-to-prove-a-function.md`:
# at each cut label, the registers live there and the frame slots loaded before their next store, which the cut must
# state (or a `--dead` file must list as dead on purpose).
#
#   python3 -I liveness.py [OPTION ...] TEMPLATE.lean [LABEL ...]   the live sets at the given labels (default: every
#   label); the options (below: --frame, --index, --obj, --arg, --out, --calls, --arity) may come from a file, one
#   function's per file (`$(cat F.args)`)
#   python3 -I liveness.py TEMPLATE.lean --cuts CUT.lean [OPTION ...] LABEL:Pred ...
#       also what each cut `Pred` (a def of CUT.lean, through the defs it names) does not mention: `r .xN`,
#       `getMem (X.at_ 0xOFF)`, or the words a structural predicate at `X.at_ 0xOFF` covers (SPAN); an address
#       equation is not a mention of the content. Exits 1 on a gap. Options of this mode:
#       --dead MAP        lines `L[,L..] W[,W..] reason`, W a register `xN` or a slot `0xOFF`: dead on purpose
#       --saved LO:HI     the spill slots, which the cut's frame predicate states
#       --reg R,..        the register files' names (`R .xN`; default `r`)
#       --span NAME:N     a structural predicate NAME covers N words from its address (repeatable, adds to SPAN);
#                         NAME:OFF+N,OFF+N,.. covers N words from each byte offset OFF instead
#       --span-index NAME:BASE:STRIDE:WORDS:COUNT   NAME at `B + BitVec.ofNat 64 (BASE + STRIDE * k)` (B a base or
#                         top) covers WORDS words at BASE + STRIDE * j for every j < COUNT, whatever `k` is: the
#                         records of an indexed window; a cut stating only some indices must say why the rest are dead
#       --state M,..      the states' names a structural predicate is applied to (default `M`)
#       --base B,..       slot bases at the current `sp`, as `getMem (B 0xOFF)` or `getMem (B + C#64)` (default
#                         `X.at_`; `verify_bus_balance`'s cuts: `--base 'spOf R0' --reg R,r`, where
#                         `spOf R0 = R0 .x2 - 0x5d0` is the `sp` after the prologue)
#       --top T,..        slot bases at the entry's `sp` (`getMem (T + C#64)`, `C` mod 2^64 signed; default none)
#       --frees NAME      instead of the live sets, the constant-size frees (calls to NAME with a constant `a3`) on the
#                         paths from each cut to the next, and the capacity word each needs the cut to pin (`free_pins`)
#   python3 -I liveness.py --selftest      checks the tool on small listings
#
# Options of every mode:
#   --decided L:taken,L:fall,..   branches the precondition decides (the other arm is not followed)
#   --exact-args      a call's arguments are only the argument registers written since the last call (whose results
#                     `a0`, `a1` count as written) or the entry, on some path to it
#   --sret f:bytes,.. a call to `f` with `a0 = sp + c` writes `c .. c + bytes` first (the contract's `SlotOut`); the
#                     same as `--out f:0:bytes`
#   --noret NAME      calls to NAME have no successor, besides `NORET`'s (repeatable)
#   --site-args L:x10,x11,..  the call at label L reads only these argument registers (repeatable; over `--arity`)
#   --ret xN,..       the registers a return reads (default `RET`: `ra`, `sp`, `s0`..`s11`, `a0`, `a1`); drop `a0`, `a1`
#                     for a function returning through its `sret` slot
#
# Calls to `NORET` (the panics, `halt`, `capacityOverflow`, `handleError`; `--noret NAME` adds a callee, repeatable)
# have no successor. `sp`'s offset from entry is followed along control flow
# (the forward pass below, which also tracks frame pointers): an early return's epilogue does not shift the code after
# it, and two paths reaching one position with different offsets stop the run.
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
NORET = ['halt', 'panicFmt', 'panicBoundsCheck', 'sliceIndexFail', 'panic', 'capacityOverflow',
         'handleError']  # calls with no successor (`--noret` adds more)
# words a structural predicate at `X.at_ off` covers (`--span` adds)
SPAN = {'DigestAtH': 4, 'EVecAtH': 3, 'EAtH': 2, 'KeccakClaimAtH': 11, 'OptVecAt': 3, 'VecAt': 3}
SPAN_INDEX = {}  # NAME: (base, stride, words, count), from `--span-index`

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
    m = re.fullmatch(r'\s*\(?Expr\.bin \(BinOp\.add\) \(Expr\.reg \(Reg\.x2\)\) '
                     r'\(Expr\.imm (0x[0-9a-f]+)#64\)\)?\s*', s)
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
    return parse_lines(open(path))


def parse_lines(lines):
    ins, lab = [], {}
    for line in lines:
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


def frames(ins, succ):
    """Per position, the registers and frame slots (entry-sp offsets) known to hold a frame pointer or a constant."""
    n = len(ins)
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
    m = re.search(r'\[L\.«?(\w+)»?\.idx\]', x[1])
    return m.group(1) if m else '?'


def call_slots(k, x, env, opts, d):
    """The frame slots (offset, 8) call `x` reads and those it writes first, through its frame-pointer arguments. The
    reads only with `--frame`; the writes are the `--out` (and `--sret`) declarations."""
    R, S = env
    name, reads, outs, seen = callee(x), set(), set(), set()
    todo = []
    for i, a in enumerate(ARGS):
        v = R.get(a)
        if v and v[0] in ('fp', 'fpx'):
            if (name, i) in opts['out'] and v[0] == 'fp':
                outs |= {(v[1] + 8 * j, 8) for j in range(opts['out'][(name, i)] // 8)}
            elif not opts['frame']:
                continue
            elif v[0] == 'fpx':
                raise SystemExit('label %s: call %s gets an indexed frame pointer in a%d' % (k, name, i))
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


def arg_writes(ins, succ):
    """Per position, the argument registers written since the last call (`a0`, `a1`: its results) or the entry (all of
    them: the function's own arguments) on some path to it. A callee reads no other: the caller-saved registers hold
    nothing after a call."""
    W = [None] * len(ins)
    W[0], todo = set(ARGS), [0]
    while todo:
        k = todo.pop()
        x, w = ins[k], set(W[k])
        if x[0] == 'call':
            w = {'x10', 'x11'}
        elif x[0] in ('set', 'load') and x[1] in ARGS:
            w.add(x[1])
        for j in succ[k]:
            if W[j] is None or not w <= W[j]:
                W[j] = (W[j] or set()) | w
                todo.append(j)
    return [set() if w is None else w for w in W]


def successors(ins, lab, opts):
    n = len(ins)
    succ = []
    for k, x in enumerate(ins):
        if x[0] == 'goto':
            succ.append([lab[x[1]]])
        elif x[0] == 'cond':
            lk = ins[k - 1][1] if k and ins[k - 1][0] == 'label' else None
            arm = opts['decided'].get(lk)
            succ.append([lab[x[2]]] if arm == 'taken' else [k + 1] if arm == 'fall' or k + 1 >= n
                        else [k + 1, lab[x[2]]])
        elif x[0] == 'ret' or x[0] == 'call' and any('L.%s.idx' % f in x[1] for f in NORET):
            succ.append([])
        else:
            succ.append([k + 1] if k + 1 < n else [])
    return succ


def analyse(ins, lab, opts=None):
    opts = dict(OPTS, **(opts or {}))
    n = len(ins)
    succ = successors(ins, lab, opts)
    # sp's offset from entry and the frame pointers, along control flow
    env = frames(ins, succ)
    delta = [0] * n
    for k in range(n):
        v = env[k][0].get('x2')
        if v and v[0] == 'fp':
            delta[k] = v[1]
        elif env[k] != ({}, {}) or k == 0:
            raise SystemExit('label %s: sp offset unknown or differing between paths (%s)' % (lab_of(ins, k), v))
    reach = [k == 0 or env[k] != ({}, {}) for k in range(n)]
    esc = {delta[k] + sp_off(x[2]) for k, x in enumerate(ins)
           if reach[k] and x[0] == 'set' and x[1] != 'x2' and sp_off(x[2]) is not None}
    W = arg_writes(ins, succ) if opts['exact_args'] else None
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
                use = opts['site_args'].get(lab_of(ins, k), set(ARGS[:opts['arity'].get(callee(x), 8)]))
                r |= (use & W[k] if W else use) | regs_of(x[1].split('Target.')[1])
                rd, wr = call_slots(lab_of(ins, k), x, env[k], opts, delta[k])
                s = {(o, w) for o, w in s if not any(c <= o and o + w <= c + 8 for c, _ in wr)} | rd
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
    """('fp', c) for a frame slot at entry-sp offset `c`, ('fpx', slots) for an indexed frame access, or None.
    Without `--frame`, only `sp + c` counts."""
    if not opts['frame']:
        c = sp_off(e)
        return None if c is None else ('fp', delta[k] + c)
    a = ev(expr(e), env[k][0])
    if a is None or a[0] == 'c':
        return None
    if a[0] == 'fp':
        return a
    if a[1] - delta[k] not in opts['index']:
        raise SystemExit('position %d: indexed frame access from sp%+#x; declare it with --index'
                         % (k, a[1] - delta[k]))
    return ('fpx', {(o, 8) for o in range(a[1], a[1] + opts['index'][a[1] - delta[k]], 8)})


OPTS = {'out': {}, 'arg': {}, 'index': {}, 'obj': {}, 'arity': {}, 'decided': {}, 'site_args': {}, 'frame': False,
        'exact_args': False}


def lean_defs(path):
    out, cur = {}, None
    for line in open(path):
        m = re.match(r"(?:def|abbrev|structure) ([\w']+)", line)
        if m or re.match(r'(?:theorem|lemma|namespace|end |/-)', line):
            cur = m.group(1) if m else None
            if cur:
                out[cur] = ''
        if cur:
            out[cur] += line
    return out


SPELL = {'reg': ['r'], 'state': ['M'], 'base': ['X.at_'], 'top': []}


def _words(pred):
    """The byte offsets, from its address, of the words structural predicate `pred` covers (SPAN)."""
    w = SPAN.get(pred, 1)
    return [8 * k for k in range(w)] if isinstance(w, int) else w


def _alt(xs):
    return '(?:%s)' % '|'.join(re.escape(x) for x in xs)


def _signed(c):
    v = int(c, 0) % 2 ** 64
    return v - 2 ** 64 if v >= 2 ** 63 else v


def mentions(name, ds, seen, sp=SPELL):
    """The registers and slots def `name` states the content of, through the defs it names: `R .xN` for `R` among
    `sp['reg']`; `getMem (B 0xOFF)` or `getMem (B + C#64)` (`B` among `sp['base']`, an offset from the current `sp`)
    or `getMem (T + C#64)` (`T` among `sp['top']`, an offset from the entry's `sp`), or the words a structural
    predicate applied to a state among `sp['state']` at such an address covers (SPAN). An address equation
    (`R .x11 = top + C`) is no mention. Returns the registers, the `sp`-relative slots and the entry-relative slots."""
    if name in seen or name not in ds:
        return set(), set(), set()
    seen.add(name)
    body = ds[name]
    num = r'(0x[0-9a-f]+|\d+)'
    rs = {'x' + x for x in re.findall(r'\b%s \.x(\d+)' % _alt(sp['reg']), body)}
    at = r'%s (?:\+ )?%s(?:#64)?' % (_alt(sp['base']), num)
    ss = {_signed(x) for x in re.findall(r'getMem \(%s\)' % at, body)}
    for pred, a in re.findall(r'\b(\w+) %s \(%s\)' % (_alt(sp['state']), at), body):
        ss |= {_signed(a) + o for o in _words(pred)}
    ts = set()
    if sp['top']:
        ts = {_signed(x) for x in re.findall(r'getMem \(%s \+ %s#64\)' % (_alt(sp['top']), num), body)}
        for pred, a in re.findall(r'\b(\w+) %s \(%s(?: \+ %s#64)?\)' % (_alt(sp['state']), _alt(sp['top']), num),
                                  body):
            ts |= {_signed(a or '0') + o for o in _words(pred)}
    for pred, t, b, st in re.findall(r'\b(\w+) %s \((%s) \+ BitVec\.ofNat 64 \(%s \+ %s \* \w+\)\)'
                                     % (_alt(sp['state']), _alt(sp['base'] + sp['top']), num, num), body):
        si = SPAN_INDEX.get(pred)
        if si and si[:2] == (int(b, 0), int(st, 0)):
            ws = {si[0] + si[1] * j + 8 * w for j in range(si[3]) for w in range(si[2])}
            (ts if t in sp['top'] else ss).update(ws)
    for ident in set(re.findall(r"\b([A-Za-z][\w']*)", body)) - {name}:
        a, b, c = mentions(ident, ds, seen, sp)
        rs |= a
        ss |= b
        ts |= c
    return rs, ss, ts


def cuts(path, wanted, lean, dead, saved, opts):
    ins, lab = parse(path)
    live, delta, esc, env = analyse(ins, lab, opts)
    gaps = 0
    for a in wanted:
        l, name = a.split(':')
        k = lab[int(l)]
        r, s = live[k]
        rm, sm, tm = mentions(name, lean, set())
        sm = sm | {t - delta[k] for t in tm}
        d = dead.get(int(l), set())
        miss = [x for x in sorted(r - rm - {'x2'}, key=lambda x: int(x[1:])) if x not in d]
        miss += ['0x%x' % (o - delta[k]) for o, w in sorted(s)
                 if o - delta[k] not in sm and o - delta[k] not in saved and '0x%x' % (o - delta[k]) not in d]
        gaps += len(miss)
        print('label %s %s: regs %s; slots %s; not in the cut: %s' % (
            l, name, ' '.join(sorted(r, key=lambda x: int(x[1:]))),
            ' '.join('0x%x' % (o - delta[k]) for o, w in sorted(s)), ' '.join(miss) or 'none'))
    print('gaps: %d' % gaps)
    return 1 if gaps else 0


def body_of(name, ds, seen=None):
    """The text of def `name` and of every def it names, transitively."""
    seen = set() if seen is None else seen
    if name in seen or name not in ds:
        return ''
    seen.add(name)
    names = set(re.findall(r"\b([A-Za-z][\w']*)", ds[name])) - {name}
    return ds[name] + ''.join(body_of(i, ds, seen) for i in names)


def free_pins(ins, lab, wanted, lean, opts, free):
    """The constant-size frees: from each cut, along every path to the next cut, a call to `free` whose
    size `a3` is a constant and whose pointer `a1` holds a `Vec`'s buffer pointer, loaded from the slot `sp + C` (in
    the walk, or by the cut's equation `R .xN = M.getMem (B C)`), needs the cut to pin that `Vec`'s capacity word
    `sp + C - 8` (`getMem (B C-8) = ...`): a representation alone leaves it existential. A constant-size free whose
    pointer has no such source is reported as unattributed (check it by hand). Returns 1 if a pin is missing."""
    opts = dict(OPTS, **opts)
    live, delta, esc, env = analyse(ins, lab, opts)
    succ = successors(ins, lab, opts)
    cut_pos = {lab[int(a.split(':')[0])] for a in wanted}
    num = r'(0x[0-9a-f]+|\d+)'
    at = r'%s (?:\+ )?%s(?:#64)?' % (_alt(SPELL['base']), num)
    gaps = 0
    for a in wanted:
        l, name = a.split(':')
        k0 = lab[int(l)]
        body = body_of(name, lean)
        prov0 = {'x' + r: _signed(c) + delta[k0] for r, c in
                 re.findall(r'\b%s \.x(\d+) = %s\.getMem \(%s\)' % (_alt(SPELL['reg']), _alt(SPELL['state']), at),
                            body)}
        pins = {_signed(c) for c in re.findall(r'getMem \(%s\) = ' % at, body)}
        need, unattr, seen = set(), set(), {}
        todo = [(k0, prov0, {})]
        while todo:
            k, prov, cst = todo.pop()
            if k != k0 and k in cut_pos:
                continue
            key = (frozenset(prov.items()), frozenset(cst.items()))
            if key in seen.setdefault(k, set()) or len(seen[k]) > 64:
                continue
            seen[k].add(key)
            x, prov, cst = ins[k], dict(prov), dict(cst)
            if x[0] == 'set':
                e = expr(x[2])
                v = ev(e, {r: ('c', c) for r, c in cst.items()})
                src = e[1][1] if e[0] == 'add' and e[1][0] == 'reg' and e[2] == ('imm', 0) else None
                prov.pop(x[1], None)
                cst.pop(x[1], None)
                if src in prov:
                    prov[x[1]] = prov[src]
                if v is not None and v[0] == 'c':
                    cst[x[1]] = v[1]
            elif x[0] == 'load':
                fa = frame_addr(x[2], k, delta, env, opts)
                prov.pop(x[1], None)
                cst.pop(x[1], None)
                if fa is not None and fa[0] == 'fp' and width(x[3]) == 8:
                    prov[x[1]] = fa[1]
            elif x[0] == 'store':
                fa = frame_addr(x[1], k, delta, env, opts)
                if fa is not None and fa[0] == 'fp':
                    prov = {r: o for r, o in prov.items() if not fa[1] - 7 <= o < fa[1] + width(x[3])}
            elif x[0] == 'call':
                if callee(x) == free and 'x13' in cst:
                    where = (lab_of(ins, k), cst['x13'])
                    if 'x11' in prov:
                        need.add(where + (prov['x11'] - 8 - delta[k0],))
                    else:
                        unattr.add(where)
                for r in CALLER:
                    prov.pop(r, None)
                    cst.pop(r, None)
                for r in ARGS:
                    v = env[k][0].get(r)
                    if v and v[0] == 'fp':
                        prov = {q: o for q, o in prov.items() if not v[1] <= o < v[1] + ESC}
            for j in succ[k]:
                todo.append((j, prov, cst))
        miss = sorted(c for _, _, c in need if c not in pins)
        gaps += len(set(miss))
        print('label %s %s: constant-size frees %s; unattributed %s; capacity not pinned: %s' % (
            l, name, ' '.join('%s(0x%x, cap at 0x%x)' % w for w in sorted(need)) or 'none',
            ' '.join('%s(0x%x)' % w for w in sorted(unattr)) or 'none',
            ' '.join('0x%x' % c for c in sorted(set(miss))) or 'none'))
    print('free pins missing: %d' % gaps)
    return 1 if gaps else 0


def selftest():
    """Small listings, each a check one of the options once failed or could fail silently."""
    def L(n):
        return 'LinstrR.Llabel (LabelKind.internal) %d,' % n
    def setr(r, e):
        return 'LinstrR.Lopn (Op.set (Reg.x%d) %s),' % (r, e)
    def sp(c):
        return '(Expr.bin (BinOp.add) (Expr.reg (Reg.x2)) (Expr.imm 0x%016x#64))' % (c % (1 << 64))
    def reg(r):
        return '(Expr.bin (BinOp.add) (Expr.reg (Reg.x%d)) (Expr.imm 0x0000000000000000#64))' % r
    def store(a, r):
        return 'LinstrR.Lopn (Op.store (Width.b8) %s (Expr.reg (Reg.x%d))),' % (a, r)
    def load(r, a):
        return 'LinstrR.Lopn (Op.load (Reg.x%d) (Width.b8) %s),' % (r, a)
    call = ('LinstrR.Lcall (L.base + 0x0#64) (Target.indirect (Expr.bin (BinOp.and) (Expr.bin (BinOp.add) '
            '(Expr.reg (Reg.x1)) (Expr.imm L.s1.lo)) (Expr.imm 0xfffffffffffffffe#64)) [L.%s.idx]),')
    def run(lines, **o):
        ins, lab = parse_lines(lines)
        live, delta, _, _ = analyse(ins, lab, o)
        return lambda l: (live[lab[l]][0], {off - delta[lab[l]] for off, _ in live[lab[l]][1]})
    # --exact-args: one label per instruction (as generated) and a jump target between the argument and the call
    # (the call to `bar` first: the entry counts every argument register as written)
    lv = run([call % 'bar', L(0), setr(10, reg(9)), L(1), 'LinstrR.Lcond (Expr.reg (Reg.x5)) 3,', L(2),
              setr(11, reg(8)), L(3), setr(12, reg(18)), L(4), setr(1, '(Expr.imm L.s1.hi)'), L(5), call % 'foo',
              L(6), 'LinstrR.Lret'], exact_args=True)
    assert {'x9', 'x8', 'x18'} <= lv(0)[0] and 'x13' not in lv(0)[0], lv(0)
    assert {'x10', 'x11', 'x12'} <= lv(5)[0] and not {'x13', 'x14'} & lv(5)[0], lv(5)
    # after a call, only its results count as written
    lv = run([call % 'bar', L(0), setr(13, reg(9)), L(1), call % 'foo', L(2), call % 'bar', L(3), 'LinstrR.Lret'],
             exact_args=True)
    assert 'x13' not in lv(2)[0] and {'x10', 'x11'} <= lv(2)[0], lv(2)
    # the function's own arguments, passed on unwritten
    lv = run([L(0), call % 'foo', L(1), setr(10, reg(0)), L(2), 'LinstrR.Lret'], exact_args=True)
    assert {'x10', 'x12'} <= lv(0)[0], lv(0)
    # --arity trims, --frame and --arg: a call reads the declared bytes through its argument, and transitively
    # through a frame pointer stored there (--obj); --out kills the declared bytes
    body = [L(0), setr(2, sp(-0x80)), L(1), store(sp(0x10), 9), L(2), store(sp(0x18), 9), L(3), store(sp(0x20), 9),
            L(4), setr(5, sp(0x40)), L(5), store(sp(0x28), 5), L(6), store(sp(0x40), 9), L(7), setr(10, sp(0x10)),
            L(8), call % 'foo', L(9), setr(2, sp(0x80)), L(10), 'LinstrR.Lret']
    lv = run(body, frame=True, arg={('foo', 0): 0x20}, obj={0x40: 8}, arity={'foo': 1})
    assert lv(7)[1] == {0x10, 0x18, 0x20, 0x28, 0x40} and lv(1)[1] == set(), lv(7)
    assert 'x11' not in lv(8)[0] and 'x10' in lv(8)[0], lv(8)
    assert run(body, frame=True, arg={('foo', 0): 0x10})(7)[1] == {0x10, 0x18}
    assert run(body, frame=True, out={('foo', 0): 0x20})(7)[1] == set()
    assert run(body, sret={'foo': 0x20})(7)[1] == set()
    # an early return's epilogue does not shift the slots after it
    lv = run([L(0), setr(2, sp(-0x40)), L(1), 'LinstrR.Lcond (Expr.reg (Reg.x10)) 4,', L(2), setr(2, sp(0x40)),
              L(3), 'LinstrR.Lret', L(4), load(5, sp(0x8)), L(5), setr(2, sp(0x40)), L(6), 'LinstrR.Lret'])
    assert lv(1)[1] == {0x8}, lv(1)
    # --cuts spellings: `R .xN` and `getMem (top + C#64)` count; an address equation states its register, no slot
    ds = {'Cut': 'R .x8 = 1#64 ∧ M.getMem (top + 18446744073709551608#64) = 0 ∧ R .x11 = top + 0x10#64 ∧ '
                 'VecAt m1 (top + 0xffffffffffffffe0#64) ∧ getMem (X.at_ 0x10) = 0'}
    sp1 = {'reg': ['R'], 'state': ['m1'], 'base': ['X.at_'], 'top': ['top']}
    rs, ss, ts = mentions('Cut', ds, set(), sp1)
    assert rs == {'x8', 'x11'} and ss == {0x10} and ts == {-8, -32, -24, -16}, (rs, ss, ts)
    assert mentions('Cut', ds, set())[0] == set()
    ds = {'Cut': 'r .x9 = 0#64 ∧ M.getMem (spOf R0 + 0x18#64) = 0 ∧ R .x10 = spOf R0 + 0x20#64'}
    rs, ss, ts = mentions('Cut', ds, set(), {'reg': ['r'], 'state': ['M'], 'base': ['spOf R0'], 'top': []})
    assert rs == {'x9'} and ss == {0x18} and ts == set(), (rs, ss, ts)
    # --frees: a constant-size free of a buffer whose pointer the cut ties to a slot needs that `Vec`'s capacity pinned,
    # also when the size is constant on one path into the call only
    prog = [L(0), setr(2, sp(-0x40)), L(1), 'LinstrR.Lcond (Expr.reg (Reg.x10)) 4,', L(2),
            setr(13, '(Expr.imm 0x28#64)'), L(3), 'LinstrR.Lgoto 5,', L(4), load(13, sp(0x8)), L(5), setr(11, reg(22)),
            L(6), call % 'deallocate', L(7),
            setr(2, sp(0x40)), L(8), 'LinstrR.Lret']
    SPELL['base'] = ['sl sp']
    cut = 'r .x22 = M.getMem (sl sp 0x10) ∧ FormAtH M (sl sp 0x8) f bs'
    assert free_pins(*parse_lines(prog), ['1:Cut'], {'Cut': cut}, {}, 'deallocate') == 1
    assert free_pins(*parse_lines(prog), ['1:Cut'], {'Cut': cut + ' ∧ M.getMem (sl sp 0x8) = 1#64'}, {},
                     'deallocate') == 0
    SPELL['base'] = ['X.at_']
    # `capacityOverflow` and a `--noret` callee have no successor: what follows the call is not live before it
    for f, extra in (('capacityOverflow', None), ('oops', 'oops')):
        if extra:
            NORET.append(extra)
        lv = run([L(0), call % f, L(1), setr(10, reg(9)), L(2), 'LinstrR.Lret'])
        assert 'x9' not in lv(0)[0], (f, lv(0))
        if extra:
            NORET.remove(extra)
    assert 'x9' in run([L(0), call % 'foo', L(1), setr(10, reg(9)), L(2), 'LinstrR.Lret'])(0)[0]
    ds = {'C': 'r .x10 = 1 ∧ LayoutsAt M (spOf R0) ∧ RecordAt M (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) ∧ q',
          'q': 'BusLayoutAtH M (spOf R0 + 0x10#64)'}
    old = dict(SPAN), dict(SPAN_INDEX)
    SPAN.update(LayoutsAt=[0x218 + 8 * k for k in range(7)], BusLayoutAtH=7)
    SPAN_INDEX['RecordAt'] = (0x3d0, 80, 10, 3)
    rs, ss, ts = mentions('C', ds, set(), dict(SPELL, top=['spOf R0']))
    assert rs == {'x10'} and ss == set(), (rs, ss)
    assert ts == {0x218 + 8 * k for k in range(7)} | {0x10 + 8 * k for k in range(7)} | {
        0x3d0 + 8 * k for k in range(30)}, sorted(ts)
    SPAN.clear(), SPAN.update(old[0]), SPAN_INDEX.clear(), SPAN_INDEX.update(old[1])
    assert mentions('C', {'C': "Chk' M ∧ r .x9 = 0", "Chk'": 'r .x10 = 0'}, set())[0] == {'x9', 'x10'}
    print('selftest: ok')


def main():
    args, list_calls = sys.argv[1:], False
    opts = {'out': {}, 'arg': {}, 'index': {}, 'obj': {}, 'arity': {}, 'decided': {}, 'site_args': {}}
    lean, dead, saved, rest, free = None, {}, set(), [], None
    while args:
        a = args.pop(0)
        if a == '--selftest':
            return selftest()
        elif a in ('--frame', '--exact-args'):
            opts[a[2:].replace('-', '_')] = True
        elif a == '--noret':
            NORET.append(args.pop(0))
        elif a == '--calls':
            list_calls = True
        elif a in ('--out', '--arg'):
            name, kk, b = args.pop(0).split(':')
            opts[a[2:]][(name, int(kk))] = int(b, 0)
        elif a == '--sret':
            opts['out'].update({(f, 0): int(b, 0) for f, b in (kv.split(':') for kv in args.pop(0).split(','))})
        elif a == '--arity':
            name, kk = args.pop(0).split(':')
            opts['arity'][name] = int(kk)
        elif a == '--span':
            name, v = args.pop(0).split(':')
            SPAN[name] = int(v, 0) if '+' not in v else [
                int(o, 0) + 8 * k for o, n in (p.split('+') for p in v.split(',')) for k in range(int(n, 0))]
        elif a == '--span-index':
            name, *v = args.pop(0).split(':')
            SPAN_INDEX[name] = tuple(int(x, 0) for x in v)
        elif a == '--ret':
            RET[:] = args.pop(0).split(',')
        elif a == '--site-args':
            l, rs = args.pop(0).split(':')
            opts['site_args'][int(l)] = set(rs.split(',')) - {''}
        elif a in ('--index', '--obj'):
            c, b = args.pop(0).split(':')
            opts[a[2:]][int(c, 0)] = int(b, 0)
        elif a == '--decided':
            opts['decided'].update({int(k): v for k, v in (kv.split(':') for kv in args.pop(0).split(','))})
        elif a == '--cuts':
            lean = lean_defs(args.pop(0))
        elif a == '--frees':
            free = args.pop(0)
        elif a == '--dead':
            for line in open(args.pop(0)):
                for l, w in re.findall(r'^(\d+(?:,\d+)*) ((?:x\d+|0x[0-9a-f]+)(?:,(?:x\d+|0x[0-9a-f]+))*) ', line):
                    for l1 in l.split(','):
                        dead.setdefault(int(l1), set()).update(w.split(','))
        elif a in ('--reg', '--state', '--base', '--top'):
            SPELL[a[2:]] = args.pop(0).split(',')
        elif a == '--saved':
            lo, hi = (int(v, 0) for v in args.pop(0).split(':'))
            saved.update(range(lo, hi, 8))
        else:
            rest.append(a)
    if lean is not None and free is not None:
        return free_pins(*parse(rest[0]), rest[1:], lean, opts, free)
    if lean is not None:
        return cuts(rest[0], rest[1:], lean, dead, saved, opts)
    path, want = rest[0], [int(a) for a in rest[1:]]
    ins, lab = parse(path)
    live, delta, esc, env = analyse(ins, lab, opts)
    if list_calls and opts.get('frame'):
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
    sys.exit(main())
