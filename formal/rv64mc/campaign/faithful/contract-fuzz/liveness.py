# Liveness over a generated template (`Rv64mc/GenF/Tmpl/...`), for WFcommon rule 17: at each cut label, the registers
# live there and the frame slots loaded before their next store, which the cut must state (or the map must list as dead
# on purpose).
#
#   python3 -I liveness.py TEMPLATE.lean [LABEL ...]      the live sets at the given labels (default: every label)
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
        t = line.strip().rstrip(',').rstrip(']').rstrip()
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


def analyse(ins, lab):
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
                r -= set(CALLER)
                r |= set(ARGS) | regs_of(x[1].split('Target.')[1])
            elif x[0] == 'ret':
                r = set(RET)
            if (r, s) != live[k]:
                live[k] = (r, s)
                changed = True
    return live, delta, esc


def main():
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
