# usage: python3 -I genbglue.py > ../../LeanVM/Guest/B1/Tables/VtC/BGlueGen.lean
# verify_tables' bus sides outside the selectors (statements 809 ..< 2288 of the guest): one
# lemma per slice, the statements beyond evaluation by kind (reads of the cursor, fp_w, claim_pool,
# block_index_mle, bc_point and gkr_leaves; the KECCAKs), the others (stores, dispatches, calls, the
# bytecode share's value and its closing check) and the KECCAKs' cells' top limbs taken as hypotheses.
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtflat
from vtconst import P, const
top, flat, ctr, cend, nparams = vtflat.load()
tctr = {}
for (k, s), c in zip(flat, ctr): tctr.setdefault(k, c)
# `block_index_mle`'s buffer: the value allocated with `N_BLOCKS` cells
BIM = [int(m.group(1)) for _, s in flat for m in [re.match(r'\.atom \(\.hint \(\.alloc \(\.n (\d+)\) (\d+)\)\)$', s)]
       if m and int(m.group(2)) == const('N_BLOCKS')]
assert len(BIM) == 1, BIM
BIM = BIM[0]
# the reads by kind: fp_w's slots, the pooled claims, the push blocks' index MLEs, the cursor's words (the
# framework values and the bytecode share's first three), bc_point, the GKR leaves
_NIDX = 1 + max(int(m.group(1)) for _, s in flat for m in [re.match(r'\.atom \(\.load \(\.n \d+\) \(\.n %d\) (\d+)\)$' % BIM, s)] if m)
LIMS = {'hw': (P['fp_w'], const('N_TUPLE_SLOTS')), 'hpool': (P['claim_pool'], const('N_BUS_CLAIMS')), 'hidx': (BIM, _NIDX),
        'hcur': (P['cursor'], const('N_FRESH') + 3), 'hpt': (P['bc_point'], const('N_TUPLE_BITS')),
        'hleaves': (P['gkr_leaves'], const('N_GKR_SIDES'))}
READ = {p: (nm, n) for nm, (p, n) in LIMS.items()}
HYP = {nm: (f, LIMS[nm][0], LIMS[nm][1]) for nm, f in
       (('hw', 'W'), ('hpool', 'P'), ('hidx', 'Q'), ('hcur', 'C'), ('hpt', 'T'), ('hleaves', 'G'))}


def _defpos(name):
    """The statement defining the value the proofs cite by `val%` (`Data/ValNames`)."""
    t = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'LeanVM', 'Guest', 'Data',
                          'ValNames', 'verify_tables.lean')).read()
    v = int(re.search(r'namespace V\n.*?abbrev «verify_tables/%s» : Nat := (\d+)' % re.escape(name), t, re.S).group(1))
    return min(k for k, x in enumerate(top) if re.match(r'\.atom \(\.\w+ \(\.n %d\)' % v, x))


def _slices():
    """The bus sides' glue: from `block_index_mle`'s allocation to the count side's total, less the selectors'
    windows (each framework block's `block_selector` window, `vtFwSelT`; each table block's, `vtSelT`), cut where
    the bytecode share's first round ends (`bc_msg[2]`) and where the totals start (`beta_1`)."""
    from gensel import main as sel_rows
    from gentotal import LO, HI
    a = [k for k, x in enumerate(top) if re.match(r'\.atom \(\.hint \(\.alloc \(\.n %d\) ' % BIM, x)][0]
    wins = []
    for d, x in enumerate(top):
        if x.startswith('.dispatch') and '«block_selector__L0»' in x:
            tail = 2 if top[d + 2].startswith('.atom (.add') else 1
            wins.append((d - 9, d + 2 + tail))
    push, count = sel_rows()
    for (b, p, w, t, prev) in push + count:
        wins.append((p, p + 5 + (prev is not None)))
    wins.sort()
    cuts = sorted({_defpos('bc_msg[2]'), LO})
    out, cur = [], a
    for lo, hi in wins + [(HI + 1, HI + 1)]:
        assert cur <= lo, (cur, lo, hi)
        for c in cuts:
            if cur < c < lo:
                out.append((cur, c)); cur = c
        if cur < lo:
            out.append((cur, lo))
        cur = hi
    return out


SLICES = _slices()
def auto(s):
    m = re.match(r'\.atom \(\.(\w+)', s)
    if not m: return False
    op = m.group(1)
    if op in ('const', 'add', 'copy', 'hint'): return True
    if op == 'mul':
        v = [int(x) for x in re.findall(r'\.n (\d+)', s)]
        return v[1] < v[0] and v[2] < v[0]
    return False
out = []
for a, b in SLICES:
    rest = []; proofs = []; specials = []; khyps = []; used = set()
    for k in range(a, b):
        s = top[k]
        if auto(s): continue
        mi = re.match(r'\.dispatch \(\.n (\d+)\) \(fn_idx% «index_mle__L0» :: .*\) \[\.n ' + str(P['zeta']) + r'\] \[\.n (\d+)\]$', s)
        if mi:
            s = f'.dispatch (.n {mi.group(1)}) vtImNames [.n {P["zeta"]}] [.n {mi.group(2)}]'
            top[k] = s
        rest.append(s)
        m = re.match(r'\.atom \(\.load \(\.n (\d+)\) \(\.n (\d+)\) (\d+)\)$', s)
        if m and int(m.group(1)) == tctr[k] and int(m.group(2)) in READ:
            d, p, off = map(int, m.groups())
            nm, lim = READ[p]
            assert off < lim, (k, s)
            proofs.append(f'(vt_readAt hl {k} (by decide +kernel) (by decide +kernel) ({nm} {off} (by norm_num))).2')
            used.add(nm)
            continue
        if s.startswith('.atom (.keccak '):
            # a Fiat-Shamir permutation: thirteen words, then the zero slots `z, z+1, z, z+1`, each a constant `0`
            ins = re.findall(r'\.n (\d+)', s[:s.index('] [')])
            z = int(ins[13])
            assert [int(x) for x in ins[13:]] == [z, z + 1, z, z + 1], (k, s)
            zc = [j for j in range(k) for v in (z, z + 1) if top[j] == f'.atom (.const (.n {v}) (word 0 0))']
            assert len(zc) == 2, (k, zc)
            i13 = ', '.join(f'.n {x}' for x in ins[:13])
            proofs.append(f'vtB_keccakAt (ins := [{i13}]) (z := {z}) hl {k} (by decide +kernel) rfl rfl '
                          f'⟨(vt_constAt hl {zc[0]} (by decide +kernel)).trans word_zero, (vt_constAt hl {zc[1]} (by decide +kernel)).trans word_zero⟩ '
                          f'hk{k}')
            khyps.append((k, i13))
            continue
        specials.append(k)
        proofs.append(f'h{k}')
    name = f'vtB_glue_{a}'
    hyps = ''.join(f'\n    (h{k} : VSH (coreProgram.Rel rd) rd (vtσ rd wo args) ({top[k]}))' for k in specials)
    # a permutation's cells are `KECCAK` cells, their top limbs zero (`vtB_keccakAt`)
    hyps += ''.join(f'\n    (hk{k} : ∀ v ∈ [{i13}], (vtσ rd wo args v).limb 2 = 0)' for k, i13 in khyps)
    restl = ',\n    '.join(rest)
    if rest:
        # each statement's proof in turn (`List.forall_mem_cons`), not a case split on the list's
        # membership, which `rcases` takes in time quadratic in the list's length
        t = 'fun _ h ↦ absurd h List.not_mem_nil'
        for p in reversed(proofs):
            t = f'List.forall_mem_cons.2 ⟨fun _ ↦ {p},\n    {t}⟩'
        body = f'  exact vt_blockR hl {a} {b - a} [\n    {restl}] (by decide +kernel)\n    ({t})\n'
    else:
        body = f'  exact vt_blockR hl {a} {b - a} [] (by decide +kernel) (fun _ h ↦ absurd h (by simp))\n'
    H = ''
    for nm in ['hw', 'hpool', 'hidx', 'hcur', 'hpt', 'hleaves']:
        if nm in used:
            f, p, n = HYP[nm]
            H += f'{{{f} : ℕ → E}}\n    ({nm} : ∀ i < {n}, LoadHolds rd (vtσ rd wo args (.n {p})) i ({f} i)) '
    sys.stderr.write(f'{name}: {sorted(used)} specials {specials}\n')
    out.append(f'''set_option maxRecDepth 100000 in
theorem {name} (hl : args.length = {len(P)}) {H}{hyps} :
    ∀ s ∈ (vtPre.drop {a}).take {b - a}, VSH (coreProgram.Rel rd) rd (vtσ rd wo args) s := by
{body}''')
print('''/-
  LeanVM.Guest.B1.Tables.VtC.BGlueGen

  `verify_tables`' bus sides outside the selectors, slice by slice (generated:
  scripts/b1c-vt/genbglue.py).
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Tables.VtC.BGlue
public import LeanVM.Guest.B1.Tables.Vt.SelFw
import Mathlib.Tactic.NormNum

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Guest.B1.Fwd LeanVM.Protocol.Verifier

@[expose] public section

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}
''')
print('\n'.join(out))
print('''end

end
end LeanVM.Guest.B1.Tables''')
