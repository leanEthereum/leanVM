# usage: python3 -I genbglue.py > ../../LeanVM/Guest/B1/Tables/VtC/BGlueGen.lean
# verify_tables' bus sides outside the selectors: one lemma per slice, `vtB_glue0` on, and `vtBCuts`, the lengths of the
# slices and of the selectors' windows between them, in order. In a slice, the statements beyond evaluation go by kind:
# the reads of the cursor, fp_w, claim_pool, block_index_mle and gkr_leaves, and the KECCAKs; the others (stores,
# dispatches, calls), the KECCAKs' rate cells' top limbs and the state their capacity cells hold are hypotheses.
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
# framework values and the bytecode value), the GKR leaves
_NIDX = 1 + max(int(m.group(1)) for _, s in flat for m in [re.match(r'\.atom \(\.load \(\.n \d+\) \(\.n %d\) (\d+)\)$' % BIM, s)] if m)
LIMS = {'hw': (P['fp_w'], const('N_TUPLE_SLOTS')), 'hpool': (P['claim_pool'], const('N_BUS_CLAIMS')), 'hidx': (BIM, _NIDX),
        'hcur': (P['cursor'], const('N_FRESH') + 1),
        'hleaves': (P['gkr_leaves'], const('N_GKR_SIDES'))}
READ = {p: (nm, n) for nm, (p, n) in LIMS.items()}
HYP = {nm: (f, LIMS[nm][0], LIMS[nm][1]) for nm, f in
       (('hw', 'W'), ('hpool', 'P'), ('hidx', 'Q'), ('hcur', 'C'), ('hleaves', 'G'))}


def _slices():
    """The bus sides' glue: from `block_index_mle`'s allocation to the count side's total, less the selectors'
    windows (each framework block's `block_selector` window, `vtFwSelT`; each table block's, `vtSelT`), cut where
    the totals start (`beta_1`)."""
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
    cuts = [LO]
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
for n, (a, b) in enumerate(SLICES):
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
            # a Fiat-Shamir permutation: a state's words
            ins = [f'.n {x}' for x in re.findall(r'\.n (\d+)', s[:s.index('] [')])]
            assert len(ins) == const('KECCAK_STATE'), (k, s)
            rate, cap = ', '.join(ins[:8]), ', '.join(ins[8:])
            proofs.append(f'vtB_keccakAt (rate := [{rate}]) (cap := [{cap}]) hl {k} (by decide +kernel) rfl rfl hr{k} hc{k}')
            khyps.append((k, rate, cap))
            continue
        specials.append(k)
        proofs.append(f'h{k}')
    name = f'vtB_glue{n}'
    hyps = ''.join(f'\n    (h{k} : VSH (coreProgram.Rel rd) rd (vtσ rd wo args) ({top[k]}))' for k in specials)
    # a permutation's rate cells are `KECCAK` cells, their top limbs zero, its capacity cells a state's
    # (`vtB_keccakAt`)
    hyps += ''.join(f'\n    (hr{k} : ∀ v ∈ [{rate}], (vtσ rd wo args v).limb 2 = 0) {{S{k} : KeccakState}}'
                    f'\n    (hc{k} : [{cap}].map (vtσ rd wo args) = capOf S{k})' for k, rate, cap in khyps)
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
    for nm in ['hw', 'hpool', 'hidx', 'hcur', 'hleaves']:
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

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Fwd LeanVM.Protocol.Verifier

@[expose] public section
''')
cuts = []
for i, (a, b) in enumerate(SLICES):
    if i and SLICES[i - 1][1] < a: cuts.append(a - SLICES[i - 1][1])
    cuts.append(b - a)
print(f'''/-- The bus sides' slices' lengths, in order: `vtB_glue0`, a framework block's selector and so on; the push
sides' table blocks' selectors are one slice, the count side's another. -/
def vtBCuts : List ℕ := {cuts}

section
variable {{rd : Reader}} {{wo : ℕ → E}} {{args : List E}}
''')
print('\n'.join(out))
print('''end

end
end LeanVM.Guest.B1.Tables''')
