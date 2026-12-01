module

public import X86.Pilot.T0FamKit
public import X86.Pilot.TWPModel
public import X86.Pilot.WhirCommitPDFam
public import X86.Pilot.LayoutBuildKoFam

/-!
# Per-family facts for thread 0's dispatch bridge, 4

`TWP.fam` (`New_call_2f8a699f`, fixed by its parameters), `WFam.fam` (`New_call_9b5348ec`, reads the message) and
`koF`'s empty dispatch.
-/

namespace X86.Pilot.T0Fam4

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit

@[expose] public section

/-! ## `koF`'s empty dispatch -/

theorem ro0_koF [XHostV] (m : MachineData) (V : X86.Pilot.LayoutBuild.Vals) (O : BitVec 64) (m0 : MachineData) :
    nOf m0 = 0 → ∀ p, (X86.Pilot.LayoutBuild.koF m V O).out m0 0 0 p →
      ¬ (X86.Pilot.LayoutBuild.koF m V O).ro m0 p :=
  fun _ _ ho ↦ by
    obtain ⟨-, h2⟩ := ho
    unfold X86.Pilot.KeccakOutputs.Rg InRange at h2
    omega

/-! ## `TWP.fam` -/

section

open X86.Pilot.TWP

/-- **`TWP.fam` reads nothing of the entry's memory.** -/
theorem reads_twp [XHostV] (X : Ix) (m : MachineData) (q : BitVec 64) : Reads (fam X m q) fun _ _ ↦ False :=
  fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

theorem taskEntry_twp [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_2f8a699f.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_2f8a699f.placed h, rfl, rfl, by decide, by decide⟩

theorem ro0_twp [XHostV] (X : Ix) (m : MachineData) (q : BitVec 64) (m0 : MachineData) :
    nOf m0 = 0 → ∀ p, (fam X m q).out m0 0 0 p → ¬ (fam X m q).ro m0 p := fun _ p ho ↦ by
  have e : rowN m (blk m 0) (blk m 0) = 0 := by unfold rowN; omega
  rcases ho with h | h
  · exact absurd h no0
  · rw [e] at h
    exact absurd h not_inRange_zero

end

/-! ## `WFam.fam` -/

section

open X86.Pilot.WFam

theorem lt_aux {a b r s : Nat} (ha : a < r) (hb : b < s) : a * s + b < r * s := by
  have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at this
  omega

theorem idxN_lt {r s : Nat} (hr : 0 < r) (hs : 0 < s) (lm : Bool) (x : Nat) : idxN r s lm x < r * s := by
  have h1 : x % r < r := Nat.mod_lt _ hr
  have h2 : x / r % s < s := Nat.mod_lt _ hs
  cases lm
  · have := lt_aux (a := x / r % s) (b := x % r) h2 h1 (r := s) (s := r)
    simp only [idxN, Bool.false_eq_true, ite_false]
    rw [Nat.mul_comm r s]
    omega
  · have := lt_aux (a := r - 1 - x % r) (b := x / r % s) (by omega) h2 (r := r) (s := s)
    simp only [idxN, ite_true]
    omega

/-- **`WFam.fam` reads the message** (`P.rw * P.mr` words, nonzero lanes and rows). -/
theorem reads_wfam [XHostV] (P : Prm) (hr : 0 < P.rw) (hm : 0 < P.mr) (hw : P.ml8 ≤ 2 ^ 64) :
    Reads (fam P) fun _ p ↦ InRange P.mp P.ml8 p := by
  intro c d d' h
  have hv : ∀ x, word d' (P.mp + BitVec.ofNat 64 (8 * idxN P.rw P.mr P.lm x)) =
      word d (P.mp + BitVec.ofNat 64 (8 * idxN P.rw P.mr P.lm x)) := fun x ↦
    wag (o := 8 * idxN P.rw P.mr P.lm x) hw
      (by have := idxN_lt hr hm P.lm x; unfold Prm.ml8; omega) h
  refine ⟨rfl, ?_, ?_⟩
  · funext s e q
    simp only [fam, nOf_upd c d d']
  · funext s e a b
    simp only [fam]
    exact propext ⟨fun H i h1 h2 o ho ↦ (H i h1 h2 o ho).trans (hv _),
      fun H i h1 h2 o ho ↦ (H i h1 h2 o ho).trans (hv _).symm⟩

theorem taskEntry_wfam [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_9b5348ec.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_9b5348ec.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_wfam (P : Prm) : (fam P).S + 88 ≤ poolStackBytes := by
  show 65672 + 88 ≤ poolStackBytes
  decide

theorem ro0_wfam (P : Prm) (m : MachineData) : nOf m = 0 → ∀ p, (fam P).out m 0 0 p → ¬ (fam P).ro m p :=
  fun _ _ ho ↦ absurd ho.2 no0

end

end

end X86.Pilot.T0Fam4
