/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartB

  **Part B of `try_from_fn`'s loop**: from label 53 (`Ix`) past the second shifted lane's bounds check, the reads of
  the lane's element and the two shifted lanes' elements, and the first product `beta * eq_lane[i3]` (three `clmul`
  calls and the inlined reduction) added to `eq_lane[i4]`, to label 124 (`Md`).

  ## Main results

  * `partB`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartA

namespace Rv64mc.ProofF.Keccak.LaneWeights
open Rv64mc.ProofF.Shared (eMul_eq_halves')

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field LeanVM.Parameters
open Rv64mc.GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl)
open Rv64mc.ProofF.BytecodeNew.Members (ofNat_le)

/-- An element's address, `a + (k << 4)`. -/
theorem toNat_elem {a : Word} {k : Nat} (hk : k < 2 ^ 32) (h : a.toNat + 16 * k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k <<< 4).toNat = a.toNat + 16 * k := by
  have e : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, e, Nat.mod_eq_of_lt h]

/-- A word `8` past an address below `2^64 - 8`. -/
theorem toNat_add8 {a : Word} (h : a.toNat + 8 < 2 ^ 64) : (a + 8#64).toNat = a.toNat + 8 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem inner_fst (eqLane : List E) (beta : E) (j : Nat) : (Model.limbs (inner eqLane beta j)).1 =
    (Model.limbs (eqLane.getD (i4 j) 0)).1 ^^^
      (Model.eMul (Model.limbs beta) (Model.limbs (eqLane.getD (i3 j) 0))).1 := by
  rw [inner, ← Model.eAdd_eq, ← Model.eMul_eq]; rfl

theorem inner_snd (eqLane : List E) (beta : E) (j : Nat) : (Model.limbs (inner eqLane beta j)).2 =
    (Model.limbs (eqLane.getD (i4 j) 0)).2 ^^^
      (Model.eMul (Model.limbs beta) (Model.limbs (eqLane.getD (i3 j) 0))).2 := by
  rw [inner, ← Model.eAdd_eq, ← Model.eMul_eq]; rfl

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC needM : Nat} {top ret : Word}
  {m : MachineState} {regs : Reg → Word} {eqLane : List E} {beta : E} {Q : State rvIsa → Prop} {rest : List Frame}

set_option maxHeartbeats 520000 in
-- one executor run: label 53 to 124, three calls to `clmul`, six reads of the slice
set_option rv_sym.heap true in
/-- **Part B**: from label 53 of lane `j` to label 124, the inner sum computed. -/
theorem partB (F : Fx env p i L need needC needM top m regs eqLane beta) {j : Nat} {R : Reg → Word}
    {M : MachineState} (hH : Ix env m top ret regs eqLane beta j R M)
    (hk : ∀ R' M', Md env m top ret regs eqLane beta j R' M' → At p i Q ret top rest 248 R' M') :
    At p i Q ret top rest 106 R M := by
  obtain ⟨hj, h2, h10, h11, h15, h18, h19, h20, h48, hS⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hC := F.hC
  have hW := F.win
  have hstk := F.stk
  have hn := F.hn
  have hlen := F.len
  have hl28 := len_lt F.slice F.len
  have hcode := hS.2.2.2.2
  have hstat := hS.2.2.2.1
  obtain ⟨hq, hqo⟩ := slice_facts F
  have hq8 : (regs .x11).toNat % 8 = 0 := by
    rcases F.slice.2.2 with h0 | ⟨h8, -⟩
    · have := F.len; rw [h0] at this; simp at this
    · exact h8
  have hi4 := i4_lt j hj
  have hi3 := i3_lt j hj
  have hy8 : (R .x19 + 18446744073709551608#64).toNat = (regs .x11).toNat + 16 * j :=
    by rw [Heap.toNat_neg (k := 8) rfl (by omega)]; omega
  have ha4 : (regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4).toNat = (regs .x11).toNat + 16 * i4 j :=
    toNat_elem (by omega) (by omega)
  have ha4' : (regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4 + 8#64).toNat = (regs .x11).toNat + 16 * i4 j + 8 := by
    rw [toNat_add8 (by omega), ha4]
  have ha3 : (regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4).toNat = (regs .x11).toNat + 16 * i3 j :=
    toNat_elem (by omega) (by omega)
  have ha3' : (regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 + 8#64).toNat = (regs .x11).toNat + 16 * i3 j + 8 := by
    rw [toNat_add8 (by omega), ha3]
  have hst : env.stackLimit.toNat + 592 ≤ top.toNat := by omega
  have hlim := env.stackLimit.isLt
  have n1 : top + 18446744073709551080#64 ≠ R .x19 := ne_frame (k := 536) rfl (by omega) (by omega)
  have n2 : top + 18446744073709551088#64 ≠ R .x19 := ne_frame (k := 528) rfl (by omega) (by omega)
  have n3 : top + 18446744073709551080#64 ≠ regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4 :=
    ne_frame (k := 536) rfl (by omega) (by omega)
  have n4 : top + 18446744073709551088#64 ≠ regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4 :=
    ne_frame (k := 528) rfl (by omega) (by omega)
  have n5 : top + 18446744073709551080#64 ≠ regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4 + 8#64 :=
    ne_frame (k := 536) rfl (by omega) (by omega)
  have n6 : top + 18446744073709551088#64 ≠ regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4 + 8#64 :=
    ne_frame (k := 528) rfl (by omega) (by omega)
  have n7 : top + 18446744073709551080#64 ≠ regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 :=
    ne_frame (k := 536) rfl (by omega) (by omega)
  have n8 : top + 18446744073709551088#64 ≠ regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 :=
    ne_frame (k := 528) rfl (by omega) (by omega)
  have n9 : top + 18446744073709551072#64 ≠ regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 :=
    ne_frame (k := 544) rfl (by omega) (by omega)
  have n10 : top + 18446744073709551080#64 ≠ regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 + 8#64 :=
    ne_frame (k := 536) rfl (by omega) (by omega)
  have n11 : top + 18446744073709551088#64 ≠ regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 + 8#64 :=
    ne_frame (k := 528) rfl (by omega) (by omega)
  have n12 : top + 18446744073709551072#64 ≠ regs .x11 + BitVec.ofNat 64 (i3 j) <<< 4 + 8#64 :=
    ne_frame (k := 544) rfl (by omega) (by omega)
  have hkS := keep_of_slots hS.1 (top + 18446744073709551024#64)
  simp only [slots, List.foldl] at hkS
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h15 h18)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [248] with [hL] using [hC]
  -- the second shifted lane past the slice: none
  · exact absurd ((ofNat_le (by omega) (by omega)).1 hc) (by omega)
  -- the six reads of the slice, in a window
  · rw [inWindow_iff, hy8]; omega
  · rw [inWindow_iff, h19]; omega
  · rw [inWindow_iff, ha4]; omega
  · rw [inWindow_iff, ha4']; omega
  · rw [inWindow_iff, ha3]; omega
  · rw [inWindow_iff, ha3']; omega
  -- label 124
  · have x38 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := Heap.toNat_neg rfl (by omega)
    have x40 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := Heap.toNat_neg rfl (by omega)
    have x30 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := Heap.toNat_neg rfl (by omega)
    have hF := hS.2.2.1
    have v4a := slice_lo F hF (k := i4 j) (by omega) ha4
    have v4b := slice_hi F hF (k := i4 j) (by omega) ha4'
    have v3a := slice_lo F hF (k := i3 j) (by omega) ha3
    have v3b := slice_hi F hF (k := i3 j) (by omega) ha3'
    have vja := slice_lo F hF (k := j) (by omega) hy8
    have vjb := slice_hi F hF (k := j) (by omega) (a := R .x19) (by omega)
    have hsp : (top + 18446744073709551024#64).toNat = top.toNat - 592 := Heap.toNat_neg rfl (by omega)
    have hle : ∀ a : Word, top.toNat - 592 ≤ a.toNat → top + 18446744073709551024#64 ≤ a := fun a ha => by
      rw [BitVec.le_def, hsp]; exact ha
    have hk3 : ∀ a : Word, top.toNat - 592 ≤ a.toNat → m4.getMem a = (((M.setMem (top + 18446744073709551080#64)
        (M.getMem (R .x19 + 18446744073709551608#64))).setMem (top + 18446744073709551088#64)
        (M.getMem (R .x19))).setMem (top + 18446744073709551072#64)
        (M.getMem (regs .x11 + BitVec.ofNat 64 (i4 j) <<< 4 + 8#64))).getMem a := fun a ha => by
      rw [hret4_18 a (hle a ha), hret3_18 a (hle a ha), hret2_18 a (hle a ha)]
    have x48 : (top + 18446744073709551096#64).toNat = top.toNat - 520 := Heap.toNat_neg rfl (by omega)
    refine hk _ _ ⟨hj, rfl, by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x21], ?_, ?_, by rw [Tactic.rf_get_x18],
      by rw [Tactic.rf_get_x19]; exact h19, by rw [Tactic.rf_get_x20]; exact h20, ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x22, inner_fst, eMul_eq_halves']
      simp only [v3a, v3b, v4a]
      field_norm
      ac_rfl
    · rw [Tactic.rf_get_x23, inner_snd, eMul_eq_halves']
      simp only [v3a, v3b, v4b]
      field_norm
      ac_rfl
    · rw [hk3 _ (by omega), MachineState.getMem_setMem_ne (ne_frame (k := 544) rfl (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (ne_frame (k := 528) rfl (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (ne_frame (k := 536) rfl (by omega) (by omega)).symm]
      exact h48
    · rw [hk3 _ (by omega), MachineState.getMem_setMem_ne (ne_frame (k := 544) rfl (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (ne_frame (k := 528) rfl (by omega) (by omega)).symm,
        MachineState.getMem_setMem_eq]
      exact vja
    · rw [hk3 _ (by omega), MachineState.getMem_setMem_ne (ne_frame (k := 544) rfl (by omega) (by omega)).symm,
        MachineState.getMem_setMem_eq]
      exact vjb
    · exact (((((hS.scratch (by omega) hst (x := top + 18446744073709551080#64) (by omega) (by omega)).scratch
        (by omega) hst (x := top + 18446744073709551088#64) (by omega) (by omega)).scratch (by omega) hst
        (x := top + 18446744073709551072#64) (by omega) (by omega)).call (by omega) hst hret2_18 hret2_14 hret2_15
        hret2_19).call (by omega) hst hret3_18 hret3_14 hret3_15 hret3_19).call (by omega) hst hret4_18 hret4_14
        hret4_15 hret4_19

end Rv64mc.ProofF.Keccak.LaneWeights
