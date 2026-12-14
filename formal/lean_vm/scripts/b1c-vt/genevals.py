# usage: python3 -I genevals.py: rewrites the data of Tables/Vt/EvalsT.lean (verify_tables' table evaluations,
# the guest's `N_COL_EVALS`: `fs_next` at the cursor, copied into `col_evals`; the permutations between them, the
# first reading the table sumcheck's sponge through its pointer, each later one the state the one before wrote; the
# last, after the tail run of the three evaluations it takes, and the pointer to its state the function returns) from
# vt_ir.txt (dump.py).
import os, sys, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from symev import IR, VT_LEAN
from vtanchor import CUR, EQP
from vtconst import const
N_EV = const('N_COL_EVALS')  # the evaluations read
N_PERM = (N_EV - 1) // 4  # a permutation before each fourth evaluation but the first
KECCAK = re.compile(r'\.atom \(\.keccak \[(.*?)\] \[(.*?)\] \(\.mk \{ state := true \}(?: rfl)?\)\)$')


def nums(s):
    return [int(x) for x in re.findall(r'\.n (\d+)', s)]


def main():
    ev = []; perm = []; last = []
    for p in sorted(IR):
        s = IR[p]
        m = re.match(r'\.atom \(\.load \(\.n (\d+)\) \(\.n %d\) (\d+)\)' % CUR, s)
        if m and int(m.group(2)) == len(ev) and p > EQP:
            b = int(m.group(1)); ev.append((p, b))
            assert IR[p + 10].startswith(f'.atom (.copy (.n {b + 9}) (.n {b}))'), (p, IR[p + 10])
        m = KECCAK.match(s)
        if not m:
            continue
        ins, outs = nums(m.group(1)), nums(m.group(2))
        assert outs == list(range(outs[0], outs[0] + 13)), (p, s)
        if ev and len(perm) < N_PERM and p > ev[-1][0] and len(ev) == 4 * (len(perm) + 1):
            perm.append((p, outs[0], ins))
        elif len(ev) == N_EV and len(perm) == N_PERM and not last and ins[8:13] == list(range(perm[-1][1] + 8,
                                                                                              perm[-1][1] + 13)):
            last.append((p, outs[0], ins))
    assert len(ev) == N_EV and len(perm) == N_PERM and last, (len(ev), len(perm), last)
    # the first permutation's state cells: the five reads of the table sumcheck's sponge pointer right before it
    p0, _, ins0 = perm[0]
    cap = ins0[8]
    assert ins0[8:13] == list(range(cap, cap + 5)), ins0
    m = re.match(r'\.atom \(\.load \(\.n %d\) \(\.n (\d+)\) 8\)$' % cap, IR[p0 - 5])
    assert m, IR[p0 - 5]
    sp = int(m.group(1))
    for i in range(5):
        assert IR[p0 - 5 + i] == f'.atom (.load (.n {cap + i}) (.n {sp}) {8 + i})', IR[p0 - 5 + i]
    # the padding run's zero, which every permutation's value slots read; the last permutation takes three
    # evaluations, its tail run `tail3T` copies of the third's cells and two zeros, right before it
    lp, lo, lins = last[0]
    nl = N_EV - 4 * N_PERM
    assert nl in (3, 4), f'genevals: {nl} evaluations past the last fourth'
    z, t = lins[13], lins[4]
    if nl == 3:
        c4, c5 = ev[-1][1] + 6, ev[-1][1] + 8
        tail = [f'.atom (.copy (.n {t}) (.n {c4}))', f'.atom (.copy (.n {t + 1}) (.n {c5}))',
                f'.atom (.const (.n {t + 2}) (word 0 0))', f'.atom (.const (.n {t + 3}) (word 0 0))']
        assert [IR[lp - 4 + i] for i in range(4)] == tail, [IR[lp - 4 + i] for i in range(4)]
    # the returned pointer: the frame address of the last permutation's state
    run = ', '.join(f'.n {lo + i}' for i in range(13))
    ptr = [(p, int(m.group(1))) for p in sorted(IR) if p > lp
           for m in [re.match(r'\.atom \(\.frameAddr \(\.n (\d+)\) \[%s\]\)$' % re.escape(run), IR[p])] if m]
    assert len(ptr) == 1, ptr
    return ev, perm, dict(vtSp=sp, vtCapAt=p0 - 5, vtCap0=cap, vtZ=z, vtTail=t, vtLastAt=lp, vtLastOut=lo,
                          vtPtrAt=ptr[0][0], vtPtr=ptr[0][1])


def fmt(items, per):
    lines = []; cur = '  ['
    for i, x in enumerate(items):
        piece = x + (', ' if i + 1 < len(items) else ']')
        if len(cur) + len(piece) > 98: lines.append(cur.rstrip()); cur = '    '
        cur += piece
    lines.append(cur)
    return '\n'.join(lines)


if __name__ == '__main__':
    ev, perm, scalars = main()
    f = os.path.join(VT_LEAN, 'EvalsT.lean'); s = open(f).read()
    a = s.index('def vtEvalData'); b = s.index('\n\n', a)
    s = s[:a] + 'def vtEvalData : List (ℕ × ℕ) :=\n' + fmt([f'({p}, {b})' for p, b in ev], 6) + s[b:]
    a = s.index('def vtPermData'); b = s.index('\n\n', a)
    s = s[:a] + 'def vtPermData : List (ℕ × ℕ) :=\n' + fmt([f'({p}, {o})' for p, o, _ in perm], 6) + s[b:]
    for name, v in scalars.items():
        s, n = re.subn(r'(abbrev %s : ℕ := )\d+' % name, lambda m: m.group(1) + str(v), s)
        assert n == 1, name
    open(f, 'w').write(s)
    print(ev[:3], [q[:2] for q in perm[:3]], scalars)
