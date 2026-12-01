module

public import X86.Pilot.CovFill2Walks
public import X86.Pilot.CovDefs
public import X86.Cfg.Sim2HeapVec

/-!
# `coverage::sorted_firsts`: the fill loop with the registry, and `vec![0; n]`

`fillTurn`: `CovFill.turn` over `FillP` (the order block's registry entry carried): back to the head with `i + 1`, or,
at the last turn, through `vec::from_elem_global(out, 0, n)` (`At2H.fromElemUsize`) to `c40` with the order filled
(`P40`).
-/

namespace X86.Pilot.CovFill

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov

@[expose] public section

section
variable [AllocModel]

/-- Back from `from_elem`: the order filled (ghost 18), the new block (ghost 22) with its capacity and length `n`. -/
def P40 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m0 d ∧ HeapBlk m0 (g 18) ((g Reg64.rdx.idx).toNat * 8) d ∧
    HeapBlk m0 (g 22) ((g Reg64.rdx.idx).toNat * 8) d ∧
    g 23 = g Reg64.rdx.idx ∧ g 24 = g Reg64.rdx.idx ∧
    (∀ t < (g Reg64.rdx.idx).toNat, word d.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t) ∧
    0 < (g Reg64.rdx.idx).toNat ∧ (g Reg64.rdx.idx).toNat * 64 < 2 ^ 63

variable [XHostV] {k : Nat} {m0 : MachineData}

/-- The `from_elem` label. -/
abbrev feL : Label := "_RINvNtCsaWpKMZoDXGk_5alloc3vec16from_elem_globaljECsfS5akGJsFWA_8verifier"

end

end

end X86.Pilot.CovFill
