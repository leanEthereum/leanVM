module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: a slot written

- `adv_left`, `adv_right`: the merge's next slot from the left or the right run (`merge_succ`).
- `end_iff`: the slot's next address is the block's end exactly at its last slot.
- `pb_slot`: a walk writing the frame's nothing and the destination's slot keeps `PB`, the source's words and the
  destination's words before the slot.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

theorem drop_cons_fact {l r : List Nat} {n x : Nat} (h : l.drop n = x :: r) : l.getD n 0 = x ∧ l.drop (n + 1) = r := by
  refine ⟨?_, ?_⟩
  · have h1 : (l.drop n)[0]? = some x := by rw [h]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at h1
    rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
  · rw [← List.drop_drop, h]
    rfl

/-- **The left run's head** takes the slot. -/
theorem adv_left {le : Nat → Nat → Bool} {ord p R : List Nat} {mid hi i j sl : Nat}
    (hr : p.drop sl = CovModel.merge le ord mid hi (mid - i + (hi - j)) i j ++ R) (hil : i < mid)
    (htk : j = hi ∨ (i < mid ∧ le (ord.getD i 0) (ord.getD j 0) = true)) :
    p.getD sl 0 = ord.getD i 0 ∧
      p.drop (sl + 1) = CovModel.merge le ord mid hi (mid - (i + 1) + (hi - j)) (i + 1) j ++ R := by
  rw [show mid - i + (hi - j) = (mid - (i + 1) + (hi - j)) + 1 by omega, CovModel.merge_succ,
    CovModel.iteT htk, List.cons_append] at hr
  exact drop_cons_fact hr

/-- **The right run's head** takes the slot. -/
theorem adv_right {le : Nat → Nat → Bool} {ord p R : List Nat} {mid hi i j sl : Nat}
    (hr : p.drop sl = CovModel.merge le ord mid hi (mid - i + (hi - j)) i j ++ R) (hjh : j < hi)
    (htk : ¬(j = hi ∨ (i < mid ∧ le (ord.getD i 0) (ord.getD j 0) = true))) :
    p.getD sl 0 = ord.getD j 0 ∧
      p.drop (sl + 1) = CovModel.merge le ord mid hi (mid - i + (hi - (j + 1))) i (j + 1) ++ R := by
  rw [show mid - i + (hi - j) = (mid - i + (hi - (j + 1))) + 1 by omega, CovModel.merge_succ,
    CovModel.iteF htk, List.cons_append] at hr
  exact drop_cons_fact hr

/-- **The slot's next address is the block's end** exactly at the last slot. -/
theorem end_iff {b x y : BitVec 64} {sl hi n : Nat} (hx : x.toNat = b.toNat + 8 * sl)
    (hy : y = b + BitVec.ofNat 64 (8 * hi))
    (hsl : sl < hi) (hhi : hi ≤ n) (hn : 8 * n < 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 8) x = y ↔ sl + 1 = hi) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 8) x = b + BitVec.ofNat 64 (8 * (sl + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hx, lit_toNat (by omega), lit_toNat (by omega)]
    congr 1
    omega
  rw [e, hy]
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp h)
    rw [lit_toNat (by omega), lit_toNat (by omega)] at h1
    omega
  · intro h
    rw [h]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

end

end

end X86.Pilot.CovPass
