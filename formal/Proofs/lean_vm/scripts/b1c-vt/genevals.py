# usage: python3 -I genevals.py: rewrites the data of Tables/Vt/EvalsT.lean (verify_tables' table evaluations,
# the guest's `N_COL_EVALS`: `fs_next` at the cursor, copied into `col_evals`; the permutations between them, the
# first reading the table sumcheck's sponge through its pointer, each later one the state the one before wrote; the
# last, the evaluations past the last fourth it takes, and the pointer to its state the function returns) from
# vt_ir.txt (dump.py).
import os, sys, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from symev import IR, VT_LEAN
from vtanchor import CUR, EQP
from vtconst import const
N_EV = const('N_COL_EVALS')  # the evaluations read
N_PERM = (N_EV - 1) // 4  # a permutation before each fourth evaluation but the first
N_ST = const('KECCAK_STATE')  # a state's words: 8 that an absorb replaces, then those it keeps
KECCAK = re.compile(r'\.atom \(\.keccak \[(.*?)\] \[(.*?)\] \(\.mk 0 0\)\)$')
ZEROS = {int(m.group(1)) for s in IR.values()  # the constants zero
         for m in [re.match(r'\.atom \(\.const \(\.n (\d+)\) \(word 0 0\)\)$', s)] if m}


def nums(s):
    return [int(x) for x in re.findall(r'\.n (\d+)', s)]


def main():
    ev = []; perm = []; last = []; zeros = set()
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
        assert outs == list(range(outs[0], outs[0] + N_ST)), (p, s)
        zeros |= {v for v in ins[:8] if v in ZEROS}
        if ev and len(perm) < N_PERM and p > ev[-1][0] and len(ev) == 4 * (len(perm) + 1):
            perm.append((p, outs[0], ins))
        elif len(ev) == N_EV and len(perm) == N_PERM and not last and \
                ins[8:] == list(range(perm[-1][1] + 8, perm[-1][1] + N_ST)):
            last.append((p, outs[0], ins))
    assert len(ev) == N_EV and len(perm) == N_PERM and last, (len(ev), len(perm), last)
    # the first permutation's state cells: the reads, one a cell, of the table sumcheck's sponge pointer right before it
    p0, _, ins0 = perm[0]
    cap, n_cap = ins0[8], N_ST - 8
    assert ins0[8:] == list(range(cap, cap + n_cap)), ins0
    m = re.match(r'\.atom \(\.load \(\.n %d\) \(\.n (\d+)\) 8\)$' % cap, IR[p0 - n_cap])
    assert m, IR[p0 - n_cap]
    sp = int(m.group(1))
    for i in range(n_cap):
        assert IR[p0 - n_cap + i] == f'.atom (.load (.n {cap + i}) (.n {sp}) {8 + i})', IR[p0 - n_cap + i]
    # the zero every missing rate cell reads; the last permutation takes the evaluations past the last fourth, one to four
    assert len(zeros) == 1, zeros
    z, = zeros
    lp, lo, _ = last[0]
    # the returned pointer: the frame address of the last permutation's state
    run = ', '.join(f'.n {lo + i}' for i in range(N_ST))
    ptr = [(p, int(m.group(1))) for p in sorted(IR) if p > lp
           for m in [re.match(r'\.atom \(\.frameAddr \(\.n (\d+)\) \[%s\]\)$' % re.escape(run), IR[p])] if m]
    assert len(ptr) == 1, ptr
    return ev, perm, dict(vtSp=sp, vtCapAt=p0 - n_cap, vtCap0=cap, vtZ=z, vtLastAt=lp, vtLastOut=lo,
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
