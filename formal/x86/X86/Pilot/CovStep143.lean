module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: a block done

`step143`: blocks left, the next one (64); else the two `Vec`s swap: while `2 w < n` the next pass from the merged
order (46: the heap swapped first, `At2H.permHeap`), else `free` of the old source (171) with the destination the
sorted order (`sortAux_step`, `sortAux_stop`). The two leaves skipping `free` refuted (the capacity is `n`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.MallocKit


@[expose] public section

/-- The sort after the pass at width `w`, `n <= 2 w`: the pass. -/
theorem sorted_last {le : Nat → Nat → Bool} {n w kk : Nat} {ord : List Nat} (hw : w = 2 ^ kk) (hlt : w < n)
    (h : CovModel.orderByKey le n = CovModel.sortAux le n (n - kk) w ord) (h2 : n ≤ 2 * w) :
    CovModel.orderByKey le n = CovModel.pass le ord n w := by
  have hf := CovModel.fuel_pos (n := n) (k := kk) (by omega)
  rw [h, show n - kk = (n - kk - 1) + 1 by omega, CovModel.sortAux_step le n _ w ord hlt,
    CovModel.sortAux_stop le n _ _ _ h2]

/-- The sort after the pass at width `w`, `2 w < n`: the passes from width `2 w`. -/
theorem sorted_next {le : Nat → Nat → Bool} {n w kk : Nat} {ord : List Nat} (hw : w = 2 ^ kk) (hlt : w < n)
    (h : CovModel.orderByKey le n = CovModel.sortAux le n (n - kk) w ord) :
    CovModel.orderByKey le n = CovModel.sortAux le n (n - (kk + 1)) (2 * w) (CovModel.pass le ord n w) := by
  have hf := CovModel.fuel_pos (n := n) (k := kk) (by omega)
  rw [h, show n - kk = (n - (kk + 1)) + 1 by omega, CovModel.sortAux_step le n _ w ord hlt]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

omit [XHostV] [AllocModel] in
theorem ja_of {x y : BitVec 64} {v : Bool} (h : (!CmpOp.apply .ult .W64 x y && !CmpOp.apply .eq .W64 x y) = v) :
    y.toNat < x.toNat ↔ v = true := by
  rw [← h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  constructor
  · intro h1
    exact ⟨by omega, fun he => by rw [he] at h1; omega⟩
  · rintro ⟨h1, h2⟩
    have : x.toNat ≠ y.toNat := fun he => h2 (BitVec.eq_of_toNat_eq he)
    omega

omit [XHostV] [AllocModel] in
theorem dec_ne {x : BitVec 64} {v : Bool} (hx : 1 ≤ x.toNat)
    (h : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = v) :
    x.toNat = 1 ↔ v = false := by
  rw [← cnd_neq h]
  constructor
  · intro h1
    apply BitVec.eq_of_toNat_eq
    rw [sub_toNat (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide), h1]
    rfl
  · intro h1
    have := congrArg BitVec.toNat h1
    rw [sub_toNat (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide),
      show (BitVec.ofNat 64 0).toNat = 0 from rfl] at this
    omega

end

end

end X86.Pilot.CovPass
