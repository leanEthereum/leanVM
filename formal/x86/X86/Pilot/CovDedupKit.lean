module

public import X86.Pilot.CovCmpKit
public import X86.Pilot.CovDedupWalks

/-!
# `coverage::sorted_firsts`: the dedup's common facts

- `H_D`, `geoD`: the dedup's heap (the order, the claims, `out`) and the frame, apart, none wrapping.
- `db_keep`: a walk writing nothing, or only an element region of the order, keeps `DB` and the order's other words.
- `sorted_facts`: the sorted order's entries, distinct, below `n`.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Pilot.CovDedup

@[expose] public section

/-- The dedup's ranges and the frame. -/
structure GeoD (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  ns : (g 18).toNat + nOf m0 * 8 ≤ 2 ^ 64
  nc : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64
  sc : (g 18).toNat + nOf m0 * 8 ≤ (clOf m0).toNat ∨ (clOf m0).toNat + 64 * nOf m0 ≤ (g 18).toNat
  fs : (g 17).toNat + 184 ≤ (g 18).toNat ∨ (g 18).toNat + nOf m0 * 8 ≤ (g 17).toNat

/-- The sorted order's entries. -/
theorem sorted_facts (m0 : MachineData) : (sorted m0).length = nOf m0 ∧
    (∀ i, i < nOf m0 → (sorted m0).getD i 0 < nOf m0) ∧
    ∀ i j, i < nOf m0 → j < nOf m0 → i ≠ j → (sorted m0).getD i 0 ≠ (sorted m0).getD j 0 := by
  have hl := CovModel.orderByKey_length (leK m0) (nOf m0)
  have hnd := CovModel.orderByKey_nodup (leK m0) (nOf m0)
  refine ⟨hl, fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by unfold sorted; omega), Option.getD_some]
    exact CovModel.orderByKey_lt _ _ (List.getElem_mem _)
  · unfold sorted at *
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    intro he
    exact hij ((hnd.getElem_inj).mp he)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

end

end

end X86.Pilot.CovPass
