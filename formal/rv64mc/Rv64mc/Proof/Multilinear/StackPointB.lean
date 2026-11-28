/-
  Rv64mc.Proof.Multilinear.StackPointB

  `Placement::stack_point` never aborts on a heap holding its budget (`specB`): `StackPointT`'s safety contract with
  no stopping set, under `PreB`, `StackPointT.PreT` and `Fits env stBudget`. Its two callees are taken with their
  second contracts and heap use: `selector_point` for `k = stack_log - variables` coordinates
  (`SelectorPointB.spBudget`, `64 k + 160`), then `<[&[E]]>::concat` of the point and the selector point, two slices
  of `S = point.len() + k` elements (`ConcatSliceEB.csBudget` at `n = 2`, `16 S + 7 + 2 (128 (S + 8) + 7)`). So
  `stBudget = 400 (k + point.len()) + 2300` covers both. `k` is the word `stack_log - variables`: where `variables`
  exceeds `stack_log` it wraps and no heap holds the budget. The proof is `StackPointT.total`'s, `concat`'s sealed
  precondition now `ConcatSliceEB.PreB`.

  ## Main definitions

  * `stBudget`, `PreB`, `specB`, `CatPreB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Multilinear.StackPointT
import Rv64mc.Proof.Multilinear.SelectorPointB
import Rv64mc.Proof.Runtime.ConcatSliceEB

namespace Rv64mc.Proof.Multilinear.StackPointB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.ConcatSliceET (SliceT lenSum)
open Rv64mc.Proof.Runtime.VecHdrT (vecLen_eq vecPtr_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.StackPointT (PreT PostT Slots sliceT_of_own fin)
open Rv64mc.Proof.Multilinear.SelectorPointB (spBudget)
open Rv64mc.Proof.Runtime.ConcatSliceEB (csBudget csQ)
open Rv64mc.Gen.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

/-- `selector_point`'s budget for `stack_log - variables` coordinates and `concat`'s for two slices. -/
def stBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  400 * ((regs .x15 - regs .x11).toNat + (regs .x14).toNat) + 2300

/-- The precondition with no abort: `StackPointT.PreT` and `Fits` of `stBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env stBudget regs m

/-- **`Placement::stack_point` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- `concat`'s precondition with no abort, sealed so that the executor leaves it as one goal. -/
@[irreducible] def CatPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ConcatSliceEB.PreB env regs m

-- `StackPointT.total`'s script and `concat`'s `Fits`.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`stack_point` never aborts under `Fits` of `stBudget`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needC : Nat} (hnS : 96 + needS ≤ need) (hnC : 96 + needC ≤ need)
    (hsp : HoldsT env p L.selectorPoint.idx needS (SelectorPointB.PreB env)
      (fun regs m r' m' => SelectorPointT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + spBudget regs m) (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hcat : HoldsT env p L.concat.idx needC (Runtime.ConcatSliceEB.PreB env)
      (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + csBudget regs m) SretVecOut) : specB env p i need := by
  have hcat' : HoldsT env p L.concat.idx needC (CatPreB env)
      (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + csBudget regs m) SretVecOut := by
    unfold CatPreB; exact hcat
  rv_autoT hp stop [52] with [hL] using [hsp, hcat']
  · -- `selector_point`'s `Fits`: the prologue's saves keep `NEXT`
    simp only [spBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have := hpre_11
    unfold Fits stBudget at this
    omega
  all_goals
    have hlay := env.layout
    have hA := hpre_13.nextAddr_ge
    have hE := hpre_13.heapEnd_le
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have e8 := g 18446744073709551608#64 8 rfl (by omega)
    have e16 := g 18446744073709551600#64 16 rfl (by omega)
    have e24 := g 18446744073709551592#64 24 rfl (by omega)
    have e32 := g 18446744073709551584#64 32 rfl (by omega)
    have e40 := g 18446744073709551576#64 40 rfl (by omega)
    have e48 := g 18446744073709551568#64 48 rfl (by omega)
    have e56 := g 18446744073709551560#64 56 rfl (by omega)
    have e64 := g 18446744073709551552#64 64 rfl (by omega)
    have e72 := g 18446744073709551544#64 72 rfl (by omega)
    have e80 := g 18446744073709551536#64 80 rfl (by omega)
    have e88 := g 18446744073709551528#64 88 rfl (by omega)
    have e96 := g 18446744073709551520#64 96 rfl (by omega)
    have F1 := Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
      (Env.Frame.refl (top := top) (out := Tactic.F) hpre_5) (a := top + 18446744073709551608#64) (v := ret)
      (by omega) (by omega)) (a := top + 18446744073709551600#64) (v := regs .x8) (by omega) (by omega))
      (a := top + 18446744073709551592#64) (v := regs .x9) (by omega) (by omega))
      (a := top + 18446744073709551584#64) (v := regs .x18) (by omega) (by omega)
    have F3 : env.Frame top Tactic.F m m1 := F1.trans hret1_14 (by omega) fun b hb => .inl (by
      unfold Spec.Whir.SretOut InRange at hb
      simp only [updReg, Tactic.rf_get_x10, Layouts.Vec.byteSize, reduceCtorEq, ite_false] at hb
      omega)
    have F4 := Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot F3
      (a := top + 18446744073709551552#64) (v := regs .x13) (by omega) (by omega))
      (a := top + 18446744073709551560#64) (v := regs .x14) (by omega) (by omega))
      (a := top + 18446744073709551568#64) (v := m1.getMem (top + 18446744073709551536#64)) (by omega) (by omega))
      (a := top + 18446744073709551576#64) (v := m1.getMem (top + 18446744073709551544#64)) (by omega) (by omega)
    have hown : env.Owned m top (regs .x10) 24 := hpre_2 ▸ ⟨hpre_6, hpre_7⟩
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  · unfold CatPreB Runtime.ConcatSliceEB.PreB
    refine ⟨?_, ?_⟩
    swap
    · have s0 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551560#64 := by
        rw [BitVec.add_assoc]; rfl
      have s1 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551576#64 := by
        rw [BitVec.add_assoc]; rfl
      have s2 : top + 18446744073709551528#64 + 16#64 = top + 18446744073709551544#64 := by
        rw [BitVec.add_assoc]; rfl
      unfold Fits csBudget csQ
      simp only [updReg, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false,
        show (2#64).toNat = 2 from rfl, lenSum, Runtime.ConcatSliceET.slen, s0, s1, Nat.zero_add]
      rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
        Env.next_setMem_stack (by omega)]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
      have hsel := hret1_23
      rw [vecLen_eq, s2] at hsel
      rw [hsel]
      have hn := hret1_25
      simp only [spBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hn
      have := hpre_11
      unfold Fits stBudget at this
      rw [show (2 : Nat) ^ (2 + 1) = 8 from rfl]
      clear * - hn this
      omega
    unfold Runtime.ConcatSliceET.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false, show (2#64).toNat = 2 from rfl]
    have hn1 : (env.next m1).toNat ≤ (env.next ((((m1.setMem (top + 18446744073709551552#64) (regs .x13)).setMem
        (top + 18446744073709551560#64) (regs .x14)).setMem (top + 18446744073709551568#64)
        (m1.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551576#64)
        (m1.getMem (top + 18446744073709551544#64)))).toNat := by
      rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
        Env.next_setMem_stack (by omega)]
    refine ⟨hown.frame (top' := top + 18446744073709551520#64) F4 (by omega), hpre_8, hpre_9, by decide,
      ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by have := hpre_13.top_le; omega⟩, by omega, fun k hk => ?_⟩
    have a0 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551552#64 := by
      simp
    have a8 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551560#64 := by
      rw [BitVec.add_assoc]; rfl
    have a16 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551568#64 := by
      rw [BitVec.add_assoc]; rfl
    have a24 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551576#64 := by
      rw [BitVec.add_assoc]; rfl
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a0, a8]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq,
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_eq]
      exact sliceT_of_own (hpre_2 ▸ hpre_10) hA hE hpre_5 (by omega) (by omega) F4.1
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a16, a24]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq,
        MachineState.getMem_setMem_eq]
      have hpa : rvPtrAt (top + 18446744073709551528#64) = top + 18446744073709551536#64 := by
        unfold rvPtrAt; rw [BitVec.add_assoc]; rfl
      have hca : rvCapAt (top + 18446744073709551528#64) = top + 18446744073709551528#64 := by
        unfold rvCapAt; rw [show BitVec.ofNat 64 Layouts.RawVecInner.cap = 0#64 from rfl, BitVec.add_zero]
      have s2 : top + 18446744073709551528#64 + 16#64 = top + 18446744073709551544#64 := by
        rw [BitVec.add_assoc]; rfl
      have hb := hret1_20
      rw [hpa] at hb
      have hle := hret1_22
      rw [vecLen_eq, s2, Runtime.VecHdrT.vecCap_eq] at hle
      rw [hca] at hb
      exact sliceT_of_own (top := top) (OwnSlice.of_bufT hb hle hret1_14.2.1) hA hE hret1_14.2.1 (by omega)
        (by omega) hn1
  · have F5 : env.Frame top (Spec.Whir.SretOut Layouts.Vec.byteSize regs m) m m2 :=
      (Tactic.frame_weaken F4).trans hret2_14 (by omega) fun b hb => .inr (.inr (.inr (by
        unfold SretVecOut at hb
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hb
        exact hb)))
    have k2 : ∀ a : Word, top.toNat - 32 ≤ a.toNat → a.toNat < top.toNat → m2.getMem a = m1.getMem a := by
      intro a h1 h2
      rw [hret2_14.2.2 a ?_]
      · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
      · intro hw
        rcases hw with hw | hw | hw | hw
        · omega
        · have := hret2_14.2.1; omega
        · rw [hw] at h1; omega
        · unfold SretVecOut InRange at hw
          simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hw
          rcases hown.1 with h | h <;> omega
    have k1 : ∀ a : Word, top.toNat - 32 ≤ a.toNat → a.toNat < top.toNat →
        m1.getMem a = ((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
          (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
          (regs .x18)).getMem a := by
      intro a h1 h2
      refine hret1_14.2.2 a fun hw => ?_
      rcases hw with hw | hw | hw | hw
      · omega
      · have := hret1_14.2.1; omega
      · rw [hw] at h1; omega
      · unfold Spec.Whir.SretOut InRange at hw
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hw
        omega
    have hsl : Slots m2 top ret regs := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_eq]
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega), MachineState.getMem_setMem_eq]
    have s0 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551560#64 := by
      rw [BitVec.add_assoc]; rfl
    have s1 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551576#64 := by
      rw [BitVec.add_assoc]; rfl
    have s2 : top + 18446744073709551528#64 + 16#64 = top + 18446744073709551544#64 := by
      rw [BitVec.add_assoc]; rfl
    have hlen := hret2_22
    simp only [lenSum, Runtime.ConcatSliceET.slen, s0, s1, show (2#64).toNat = 2 from rfl, Nat.zero_add] at hlen
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq] at hlen
    have hsel := hret1_23
    rw [vecLen_eq, s2] at hsel
    rw [hsel] at hlen
    exact fin hp hL hk hpre_13 hlim hpre_12 _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hsl F5 hret2_15
      (by rw [hret2_25]; simp only [MachineState.code_setMem]; rw [hret1_26]; simp only [MachineState.code_setMem])
      ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hlen,
        hret2_23.imp_right fun h => ⟨le_trans F4.1 h.1, h.2⟩⟩

/-- `PreB` at the heap end `NEXT + stBudget`: the slot and the point are the caller's, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + stBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hsr, hw, ha, hpt⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hle : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hsr, OwnSliceB.inWin_lower hw hsr hlim hn hle, ha, OwnSliceB.lower hpt hlim hn hle⟩, ?_⟩
  show (env.next m).toNat + stBudget regs m ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Multilinear.StackPointB

/-- info: 'Rv64mc.Proof.Multilinear.StackPointB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackPointB.total
