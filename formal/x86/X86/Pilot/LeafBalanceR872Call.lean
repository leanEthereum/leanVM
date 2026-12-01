module

public import X86.Pilot.LeafBalanceR872Pre
public import X86.Pilot.LeafBalanceEqTab

/-!
# `prove_balance`: through an `eq_table` call in a round

`etAfter`: from a point of a round (`RC`, its blocks owned), a walk in the frame and `eq_table` into a frame vector
(1816 or 1840): `RC` kept, the new vector holding the model's `eqTable` in a fresh block, which joins the owned ones.
`post_vec'`: `EqTab.Post`'s vector, up to 48 coordinates.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt eAt vecE)
open X86.Pilot.EqTableSerial (nOf rP rV toV lenOf szOf)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem pow48 {n : Nat} (hn : n ≤ 48) : 2 ^ n * 16 < 2 ^ 63 :=
  calc 2 ^ n * 16 ≤ 2 ^ 48 * 16 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)
    _ < 2 ^ 63 := by decide

/-- **`eq_table`'s output**: a vector of `2^n` elements in its fresh block, holding the model's `eqTable`. -/
theorem post_vec' {D : Nat} {m m' : MachineData} (hpre : EqTab.Pre D m) (h : EqTab.Post D m m') (hn : nOf m ≤ 48) :
    capAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m ∧ lenAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m ∧
      ptrAt m'.dmem (EqTableSerial.outOf m) = EqTableSerial.blk m m' ∧
      VecAt m'.dmem (EqTableSerial.outOf m) 16 ∧
      vecE m'.dmem (EqTableSerial.outOf m) = eqTable (esAt m.dmem (rP m) (nOf m)) := by
  obtain ⟨hc, hl, hnz, -, hF, hlive, -, hT, -⟩ := h
  have hlt : 2 ^ nOf m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' : capAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m := by
    unfold capAt; rw [hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hl' : lenAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m := by
    unfold lenAt; rw [hl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hp : ptrAt m'.dmem (EqTableSerial.outOf m) = EqTableSerial.blk m m' := rfl
  have hsz : capAt m'.dmem (EqTableSerial.outOf m) * 16 = szOf m := by rw [hc', szOf, lenOf, Nat.mul_comm]
  refine ⟨hc', hl', hp, ⟨by rw [hc', hl']; exact Nat.le_refl _,
    by rw [hc']; exact pow48 hn, fun _ => ?_⟩, ?_⟩
  · rw [hp, hsz]
    obtain ⟨hnw, hnone, hmap, hg⟩ := hF
    refine ⟨hnz, hlive, hmap, hnw, hg, ?_⟩
    refine apart_of_out hnw (by unfold szOf lenOf; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by decide)
      fun i hi hin => ?_
    have e := hnone _ hin
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at e
    have := hpre.oMap i hi
    rw [e] at this
    exact absurd this (by decide)
  · rw [vecE, esAt, hl', hp, LeafBalanceEqTab.esAt_rV, LeafBalanceEqTab.eqTable_eqTab_all]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨h1, h2⟩ := hT j (List.mem_range.mp hj)
    simp only [eAt, Function.comp, toV, ← h1, ← h2, BitVec.add_assoc, BitVec.ofNat_add]

variable {C : LeafBalanceModel.Callees} {I : In} {K D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- A byte of data memory is no byte of a block fresh since. -/
theorem fresh_apart {d : DataMem} {p a : BitVec 64} {n k : Nat} (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (ha : NoWrap a k) (hk : 0 < k) (hn : 0 < n) (hm : ∀ q, InRange a k q → (d.get? q).isSome) : Apart p n a k :=
  (apart_of_out ha hk hn fun i hi hin => by have := hm _ hin; rw [hfr i hi] at this; exact absurd this (by decide)).symm

end

end

end X86.Pilot.LeafBalanceRound
