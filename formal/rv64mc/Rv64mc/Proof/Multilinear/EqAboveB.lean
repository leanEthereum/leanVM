/-
  Rv64mc.Proof.Multilinear.EqAboveB

  `Placement::eq_above` never aborts on a window within the point and a heap holding its budget (`specB`):
  `EqAboveT`'s total contract with no stopping set, under `PreB`, `EqAboveT.PreT`, `variables ≤ point.len()` and
  `Fits env eqAboveBudget`, `64 len + 160` (`selector_point`'s for at most `len` coordinates). Then the count
  `point.len() - variables` passed to `selector_point` does not wrap, the check `variables <= point.len()` passes
  (no `slice_index_fail`), and `eq_eval` gets slices of one length (`EqEvalB.specB`). The proof is
  `EqAboveT.total`'s.

  ## Main definitions

  * `eqAboveBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Multilinear.EqAboveT
import Rv64mc.Proof.Multilinear.EqEvalB
import Rv64mc.Proof.Multilinear.SelectorPointB

namespace Rv64mc.Proof.Multilinear.EqAboveB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Multilinear.EqAbove
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.EqAboveT (PreT and63 shl4)
open Rv64mc.Gen.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

/-- `selector_point`'s budget for at most the point's length. -/
def eqAboveBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  64 * (regs .x13).toNat + 160

/-- The precondition with no abort: `EqAboveT.PreT`, the window within the point, `Fits` of `eqAboveBudget`. -/
def PreB (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env pt regs m ∧ (regs .x10).toNat ≤ pt.length ∧ Fits env eqAboveBudget regs m

/-- **`Placement::eq_above` with no abort**: `EqAbove.Post`. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsT env p i need (PreB env pt) (Post pt)

set_option rv_sym.heap true in
/-- **`Placement::eq_above` never aborts** on a window within the point, under `Fits`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needE needF : Nat} (hnS : 64 + needS ≤ need) (hnE : needE ≤ need) (hnF : 64 + needF ≤ need)
    (hsp : SelectorPointB.specB env p L.selectorPoint.idx needS) (heq : EqEvalB.specB env p L.eqEval.idx needE)
    (hfail : Aborts env p L.sliceIndexFail.idx needF) : specB env p i need := by
  intro pt
  rv_autoT hp with [hL] using [hsp, hfail, heq (Model.selectorPointRust (regs .x11 >>> (regs .x10 &&& 63#64).toNat)
    (BitVec.ofNat 64 (List.map Model.limbs pt).length - regs .x10).toNat) (pt.drop (regs .x10).toNat)]
  all_goals
    have hlen : pt.length < 2 ^ 60 := by
      have := hpre_7.1; simp only [Layouts.E.byteSize, List.length_map] at this; omega
  -- `selector_point`'s `Fits`: at most `len` coordinates
  · simp only [SelectorPointB.spBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have := hpre_10
    unfold eqAboveBudget at this
    rw [hpre_6] at this
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [List.length_map, BitVec.toNat_ofNat] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at this ⊢
    omega
  -- the check `variables <= point.len()` passes
  · have := BitVec.lt_def.1 hc
    simp only [List.length_map, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  all_goals
    have hv : (regs .x10).toNat ≤ pt.length := by
      rw [BitVec.le_def] at hc; simp at hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
    have hsub : (BitVec.ofNat 64 (List.map Model.limbs pt).length - regs .x10).toNat =
        pt.length - (regs .x10).toNat := by
      rw [BitVec.toNat_sub_of_le (by simpa using hc)]; simp; omega
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    have hF : env.Frame top Tactic.F m m1 := by
      have e : ∀ k, 8 ≤ k → k ≤ 64 → (top + BitVec.ofNat 64 (2 ^ 64 - k)).toNat = top.toNat - k :=
        fun k h1 h2 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := e 8 (by omega) (by omega)
      have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := e 16 (by omega) (by omega)
      have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := e 24 (by omega) (by omega)
      have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := e 32 (by omega) (by omega)
      have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := e 40 (by omega) (by omega)
      have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := e 64 (by omega) (by omega)
      have hS := Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
        (Env.Frame.refl (top := top) (out := Tactic.F) hpre_5) (a := top + 18446744073709551608#64) (v := ret)
        (by omega) (by omega)) (a := top + 18446744073709551600#64) (v := regs .x8) (by omega) (by omega))
        (a := top + 18446744073709551592#64) (v := regs .x9) (by omega) (by omega))
        (a := top + 18446744073709551584#64) (v := regs .x18) (by omega) (by omega))
        (a := top + 18446744073709551576#64) (v := regs .x19) (by omega) (by omega)
      refine hS.trans hret1_14 (by omega) fun a ha => .inl ?_
      unfold Spec.Whir.SretOut InRange at ha
      simp only [updReg, Tactic.rf_get_x10, Layouts.Vec.byteSize, reduceCtorEq, ite_false] at ha
      omega
    have hown : OwnSlice env m top (regs .x12) pt.length := hpre_2 ▸ hpre_8
    obtain ⟨ptr, cap, hV, -⟩ := hret1_16
    have hP : MachineState.getMem m1 (top + 18446744073709551560#64) = ptr := by
      rw [← hV.ptr_eq, Proof.Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    have hN : MachineState.getMem m1 (top + 18446744073709551568#64) =
        BitVec.ofNat 64 (List.map Model.limbs (Model.selectorPointRust (regs .x11 >>> (regs .x10 &&& 63#64).toNat)
          (BitVec.ofNat 64 (List.map Model.limbs pt).length - regs .x10).toNat)).length := by
      rw [← hV.len_eq, Proof.Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · rw [Tactic.rf_get_x11, hN]
  · rw [Tactic.rf_get_x10, hP]; exact hV.elems
  · rw [Tactic.rf_get_x13]
    apply BitVec.eq_of_toNat_eq
    rw [hsub]; simp; omega
  · rw [Tactic.rf_get_x12, shl4, List.map_drop]
    exact OwnSlice.keep (es := (List.map Model.limbs pt).drop (regs .x10).toNat)
      (by simpa using OwnSlice.drop hown hv) hF hpre_5 (by omega) (OwnSliceT.EListAt.drop hpre_7 _)
  · have hpa : rvPtrAt (top + 18446744073709551552#64) = top + 18446744073709551560#64 := by
      unfold rvPtrAt; rw [BitVec.add_assoc]; rfl
    have hca : rvCapAt (top + 18446744073709551552#64) = top + 18446744073709551552#64 := by
      unfold rvCapAt; rw [show BitVec.ofNat 64 Layouts.RawVecInner.cap = 0#64 from rfl, BitVec.add_zero]
    rw [hpa, hP] at hret1_20
    rw [hP]
    refine OwnSlice.of_bufT hret1_20 ?_ hret1_14.2.1
    have h22 := hret1_22
    rw [Proof.Runtime.VecHdrT.vecCap_eq, hret1_23] at h22
    rw [hca]
    simpa [Model.selectorPointRust] using h22
  · rw [shl4, List.length_drop]
    exact (OwnSlice.drop hown hv).frame hF (Nat.le_refl _)
  · rw [Model.selectorPointRust, List.length_map, List.length_range, hsub, List.length_drop]
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hF.trans hret3_14 (Nat.le_refl _) fun _ h => h.elim, hret3_15, fun v hv => ?_⟩
    apply hret3_16 v
    rw [← hv, placement, Model.PlacementRust.eqAbove, and63, hsub]


/-- `PreB` at the heap end `NEXT + eqAboveBudget`: the point `OwnSlice`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {pt : List E} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (PreB env pt) ret top regs m)
    (hE' : (env.next m).toNat + eqAboveBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) pt regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨h1, ho⟩, hv, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  refine ⟨⟨h1, OwnSliceB.lower ho hlim hn (by omega)⟩, hv, ?_⟩
  show (env.next m).toNat + eqAboveBudget regs m ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Multilinear.EqAboveB

/-- info: 'Rv64mc.Proof.Multilinear.EqAboveB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqAboveB.total
