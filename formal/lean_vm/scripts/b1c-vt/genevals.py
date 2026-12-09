# usage: python3 -I genevals.py  — rewrites the data of Tables/Vt/EvalsT.lean (verify_tables' table evaluations,
# the guest's `N_COL_EVALS`: `fs_next` at the cursor, copied into `col_evals`; the permutations between them) from
# vt_ir.txt (dump.py).
import os, sys, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from symev import IR, VT_LEAN
from vtanchor import CUR, EQP
from vtconst import const
N_EV = const('N_COL_EVALS')  # the evaluations read: the tables' columns but KECCAK's `idx`
N_PERM = (N_EV - 1) // 4  # a permutation before each fourth evaluation but the first
def main():
    ev = []; perm = []; last = []
    for p in sorted(IR):
        s = IR[p]
        m = re.match(r'\.atom \(\.load \(\.n (\d+)\) \(\.n %d\) (\d+)\)' % CUR, s)
        if m and int(m.group(2)) == len(ev) and p > EQP:
            b = int(m.group(1)); ev.append((p, b))
            assert IR[p + 3].startswith(f'.atom (.copy (.n {b + 3}) (.n {b}))'), (p, IR[p + 3])
        m = re.match(r'\.atom \(\.keccak \[(.*)\] \(\.n (\d+)\) \[\.n (\d+),', s)
        if m and ev and len(perm) < N_PERM and p > ev[-1][0] and len(ev) == 4 * (len(perm) + 1):
            perm.append((p, int(m.group(3)), int(m.group(2)), int(m.group(1).split(', ')[-1][3:])))
        elif m and len(ev) == N_EV and len(perm) == N_PERM and not last and int(m.group(2)) == perm[-1][1] + 2:
            last.append((p, int(m.group(3))))
    assert len(ev) == N_EV and len(perm) == N_PERM and last, (len(ev), len(perm), last)
    return ev, perm, last[0]

def fmt(items, per):
    lines = []; cur = '  ['
    for i, x in enumerate(items):
        piece = x + (', ' if i + 1 < len(items) else ']')
        if len(cur) + len(piece) > 98: lines.append(cur.rstrip()); cur = '    '
        cur += piece
    lines.append(cur)
    return '\n'.join(lines)

if __name__ == '__main__':
    ev, perm, last = main()
    f = os.path.join(VT_LEAN, 'EvalsT.lean'); s = open(f).read()
    a = s.index('def vtEvalData'); b = s.index('\n\n', a)
    s = s[:a] + 'def vtEvalData : List (ℕ × ℕ) :=\n' + fmt([f'({p}, {b})' for p, b in ev], 6) + s[b:]
    a = s.index('def vtPermData'); b = s.index('\n\n', a)
    s = s[:a] + 'def vtPermData : List (ℕ × ℕ) :=\n' + fmt([f'({p}, {o})' for p, o, _, _ in perm], 6) + s[b:]
    # the padding run's zero (the first permutation's last message cell), the table sumcheck's token, the last one
    for name, v in (('vtZ', perm[0][3]), ('vtTok0', perm[0][2]), ('vtLastAt', last[0]), ('vtLastOut', last[1])):
        s = re.sub(r'(abbrev %s : ℕ := )\d+' % name, lambda m: m.group(1) + str(v), s)
    open(f, 'w').write(s)
    print(ev[:3], perm[:3])
