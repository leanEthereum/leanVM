#!/usr/bin/env python3
# No part boundary inside a call's `set x1` gap, nor at a label a liveness map exempts as never a boundary.
#
#   python3 -I boundary_check.py --tmpl TEMPLATE.lean --proofs DIR [--dead MAP ...]
#   python3 -I boundary_check.py --selftest
#
# A part boundary is a pc a proof enters or leaves at: `Run .. m0 PC`, `At V (2 N)` (label N), `At V PC` or a
# symbolic run's `stop [PC, ..]`, in any `.lean` file under DIR (a function's proof directory). Label N is pc 2 N.
# It fails (exit 1) when such a pc is twice
#   * a gap label: a label right after `set x1` and right before an indirect `Lcall` through `x1`, where the cut would
#     have to state the return base the call needs (the `AsForm` and `EvCall` amendment, `wb2-defence.md`); or
#   * a label a liveness map (`--dead`, `liveness.py`'s format) exempts because no part starts there: a line whose
#     reason says "no part starts at it" or "never a part boundary".
import os
import re
import sys

SET_X1 = re.compile(r'Op\.set \(Reg\.x1\)')
LABEL = re.compile(r'Llabel \(LabelKind\.\w+\) (\d+)')
EXEMPT = ('no part starts at it', 'never a part boundary')
PCS = [re.compile(r'\bRun\b[^\n]*?\bm0 (\d+)\b'), re.compile(r'\bstop \[([\d, ]+)\]'),
       re.compile(r'\bAt \w+ (\d+)\b')]
AT = re.compile(r'\bAt \w+ \(2 \* (\d+)\)|\bAt \w+ \(2 (\d+)\)')


def gap_labels(tmpl):
    ins = [l for l in tmpl.split('\n') if re.match(r'\s*Linstr', l)]
    out = set()
    for k, l in enumerate(ins):
        m = LABEL.search(l)
        if m and 0 < k < len(ins) - 1 and SET_X1.search(ins[k - 1]) and 'Lcall' in ins[k + 1] \
                and 'Target.indirect' in ins[k + 1] and 'Reg.x1' in ins[k + 1]:
            out.add(int(m.group(1)))
    return out


def exempt_labels(dead):
    out = set()
    for line in dead.split('\n'):
        parts = line.split(' ', 2)
        if len(parts) == 3 and any(e in parts[2] for e in EXEMPT):
            out.update(int(x) for x in parts[0].split(',') if x.isdigit())
    return out


def boundaries(text):
    """(pc, line number) of every boundary in a proof file."""
    out = []
    for n, line in enumerate(text.split('\n'), 1):
        for r in PCS:
            for m in r.finditer(line):
                out += [(int(x), n) for x in re.findall(r'\d+', m.group(1))]
        for m in AT.finditer(line):
            out.append((2 * int(m.group(1) or m.group(2)), n))
    return out


def check(gap, exempt, files):
    bad = []
    for name, text in files:
        for pc, n in boundaries(text):
            if pc % 2 == 0 and pc // 2 in gap:
                bad.append('%s:%d: pc %d is label %d, inside a set x1 gap' % (name, n, pc, pc // 2))
            elif pc % 2 == 0 and pc // 2 in exempt:
                bad.append('%s:%d: pc %d is label %d, exempted as never a boundary' % (name, n, pc, pc // 2))
    return bad


def selftest():
    tmpl = '\n'.join(['  LinstrR.Llabel (LabelKind.internal) 9,',
                      '  LinstrR.Lopn (Op.set (Reg.x1) (Expr.imm L.s0.hi)),',
                      '  LinstrR.Llabel (LabelKind.internal) 10,',
                      '  LinstrR.Lcall (L.base) (Target.indirect (Expr.reg (Reg.x1))) [L.f.idx]),'])
    dead = '12,13 x1 auxiliary call-site cut: no part starts at it or right after it\n14 x9 a field'
    assert gap_labels(tmpl) == {10}, gap_labels(tmpl)
    assert exempt_labels(dead) == {12, 13}, exempt_labels(dead)
    ok = [('ok.lean', 'Run p i Q ret top rest m0 18 regs m\nrv_symTH hp stop [28] with []')]
    assert check({10}, {12, 13}, ok) == [], 'false alarm'
    gap = check({10}, {12, 13}, [('gap.lean', '(h : X) → Run p i Q ret top rest m0 20 regs m')])
    assert len(gap) == 1 and 'set x1 gap' in gap[0], gap
    ex = check({10}, {12, 13}, [('ex.lean', 'rv_symTH hp stop [26, 30] with []')])
    assert len(ex) == 1 and 'never a boundary' in ex[0], ex
    at = check({10}, {12, 13}, [('at.lean', 'theorem t : At V (2 10) := by')])
    assert len(at) == 1 and 'set x1 gap' in at[0], at
    atpc = check({10}, {12, 13}, [('atpc.lean', '(hK : ∀ r M, C r M → At V 20 r M)')])
    assert len(atpc) == 1 and 'set x1 gap' in atpc[0], atpc
    print('selftest ok')


def main(a):
    if a == ['--selftest']:
        selftest()
        return 0
    tmpl, proofs, dead = None, None, []
    while a:
        o, v, a = a[0], a[1], a[2:]
        if o == '--tmpl':
            tmpl = v
        elif o == '--proofs':
            proofs = v
        elif o == '--dead':
            dead.append(v)
        else:
            sys.exit('unknown option %s' % o)
    gap = gap_labels(open(tmpl).read())
    exempt = set().union(*[exempt_labels(open(d).read()) for d in dead]) if dead else set()
    files = []
    for root, _, names in os.walk(proofs):
        files += [(os.path.join(root, f), open(os.path.join(root, f)).read())
                  for f in sorted(names) if f.endswith('.lean')]
    bad = check(gap, exempt, files)
    for b in bad:
        print(b)
    print('boundary_check: %d gap labels, %d exempt labels, %d files, %d violations'
          % (len(gap), len(exempt), len(files), len(bad)))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
