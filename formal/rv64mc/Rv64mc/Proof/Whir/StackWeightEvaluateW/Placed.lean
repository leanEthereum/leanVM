/-
  Rv64mc.Proof.Whir.StackWeightEvaluateW.Placed

  `StackWeight::evaluate` on a `PlacedRing` weight computes its value, totally (`fn_placed`):
  `StackWeightEvaluateT.total`'s steps with the functional contracts of `eq_above` (`EqAboveT.specT`, over `x`),
  `RingWeight::evaluate` (`RingWeightEvaluateW.FnT`, over `x[..variables]`) and `E::mul`; the other paths are refuted
  by the ring weight's first word, a capacity below `2^63`.
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateW.Pro
import Rv64mc.Proof.Whir.RingWeightEvaluateW
import Rv64mc.Proof.Whir.StackWeightEvaluate

namespace Rv64mc.Proof.Whir.StackWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir Rv64mc.Spec.Whir.RingWeight
open Rv64mc.Spec.Whir.StackWeight
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.StackWeightEvaluateT (PreT Pro pro_keep pro_own pro_vec own_mono)
open Rv64mc.Proof.Whir.StackWeightEvaluate (add_ofNat_zero slt_ofNat)
open Rv64mc.Gen.Verifier.StackWeight.Evaluate (Link tmpl)

set_option rv_sym.heap true in
theorem fn_placed (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needA needM needF : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need)
    (hnM : needM ≤ need) (hnF : 64 + needF ≤ need) (pl : Model.PlacementRust) (w : Model.RingWeightRust)
    (x : List E) (hrw : RingWeightEvaluateW.FnT env p L.evaluate.idx needR)
    (hea : Multilinear.EqAboveT.specT env p L.eqAbove.idx needA)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hsf : Aborts env p L.sliceIndexFail.idx needF) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env (.placedRing pl w) x regs m)
      (Post (.placedRing pl w) x) (Stop := AbortStop) := by
  have hrw' := hrw w (x.take pl.variableCount)
  have hea' := hea x
  rv_autoT hp with [hL] using [hrw', hea', hmul, hsf]
  all_goals have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  all_goals rw [hpre_2] at hpre_8 hpre_10 hpre_11
  all_goals obtain ⟨-, ⟨hvc, hvc', hidx, hw⟩, hx⟩ := extraS.mp hpre_14
  all_goals have hw0 := hw
  all_goals obtain ⟨⟨pp, pc, hvp, hlp⟩, -⟩ := hw0
  all_goals have hf := vec_fields hvp
  all_goals simp only [Layouts.StackWeight.PlacedRing.f1, Layouts.RingWeight.point, Layouts.Vec.ptr,
    Layouts.Vec.len, Layouts.Vec.cap, Nat.reduceAdd, add_ofNat_zero] at hf
  all_goals try (rw [hf.2.2, slt_ofNat hvp.cap_lt] at hc_1; exact absurd hc_1 (by decide))
  rv_symT hp with [hL, hlim] using [hrw', hea', hmul, hsf]
  all_goals simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.Placement.variables,
    Layouts.Placement.index, Nat.reduceAdd] at hvc hidx
  all_goals simp only [Layouts.StackWeight.PlacedRing.f1, add_ofNat_zero] at hw
  all_goals
    have hxl : x.length < 2 ^ 64 := by
      have := hx.1.2.1; simp only [Layouts.E.byteSize, List.length_map] at this; omega
    have hn : env.next (Pro m top ret (regs .x8) (regs .x9) (regs .x18) (regs .x19) (regs .x20) (regs .x21)) =
        env.next m := (pro_keep hlim).1
    have hxM := eslice_pro (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) hlim hpre_5 hx
    have hwM := ring_pro (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) hlim hpre_5 (by omega) (by omega) hw
  · exact hxM.1.2
  · have h := hpre_10
    rw [hx.1.1, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt hxl] at h
    refine own_mono (pro_own hlim h) ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk1 : ∀ b : Word, b.toNat < (env.next (Pro m top ret (regs .x8) (regs .x9) (regs .x18) (regs .x19)
        (regs .x20) (regs .x21))).toNat ∨ (top + 18446744073709551552#64).toNat ≤ b.toNat →
        m1.getMem b = (Pro m top ret (regs .x8) (regs .x9) (regs .x18) (regs .x19) (regs .x20)
          (regs .x21)).getMem b := keep1_2
    have hne : MachineState.getMem m (regs .x10) ≠ 9223372036854775808#64 ∧
        MachineState.getMem m (regs .x10) ≠ 9223372036854775809#64 := by
      rw [hf.2.2]; have := hvp.cap_lt
      exact ⟨fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩
    have vk : ∀ c : Nat, c ≤ 40 → Runtime.VecReprT.VecT env m (regs .x10 + BitVec.ofNat 64 c) 16 →
        Runtime.VecReprT.VecT env m1 (regs .x10 + BitVec.ofNat 64 c) 16 := fun c hc hv =>
      Rv64mc.Proof.Layout.FormReprT.vecT_keep
        (pro_vec (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
          (v6 := regs .x20) (v7 := regs .x21) hlim hpre_5 hpre_8 hpre_9 hc hv) hret1_14.1
        fun b h1 h2 => keep1_2 b (by rw [toNat_add_ofNat (by omega)] at h1 h2; rw [hn, hsp]; omega)
    have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hv0 := vk 0 (by omega) (by rw [hz]; exact (hpre_13 hne.1 hne.2).1)
    have hv24 := vk 24 (by omega) (hpre_13 hne.1 hne.2).2
    rw [hz] at hv0
  · exact hv0.2.1.2.2.1
  · exact hv0.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap] using (hpre_13 hne.1 hne.2).1.2.2
  · exact hv24.2.1.2.2.1
  · exact hv24.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hpre_13 hne.1 hne.2).2.2.2
  all_goals
    have hwm1 := ring_keep hk1 hret1_14.1 (by rw [hn]; omega) (by omega) hwM
    have hxm1 := eslice_keep hk1 hret1_14.1 hxM
    have hle : pl.variableCount ≤ x.length := by
      have hlen : (x.map Model.limbs).length < 2 ^ 64 := by simpa using hxl
      rw [hvc, hx.1.1] at hc; simpa using ofNat_le_ofNat hvc' hlen hc
  · exact hwm1.1
  · exact hwm1.2
  · rw [hvc, List.length_map, List.length_take, Nat.min_eq_left hle]
  · rw [List.map_take]; exact Rv64mc.Proof.Whir.EListAt.take hxm1.1.2 _
  · have := hxm1.2
    unfold Env.Live at this ⊢; simp only [List.length_take]
    have : min pl.variableCount x.length ≤ x.length := Nat.min_le_right _ _
    simp only [Layouts.E.byteSize] at *; omega
  · intro v hv
    simp only [Model.StackWeightRust.evaluate, Option.bind_eq_bind] at hv
    obtain ⟨above, ha, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨value, hval, hv⟩ := Option.bind_eq_some_iff.1 hv
    cases hv
    have h1 := hret1_16 above (by
      simpa [Spec.Multilinear.EqAbove.placement, Lprog.updReg_apply, Tactic.rf, hvc, hidx,
        Nat.mod_eq_of_lt (show pl.variableCount < 18446744073709551616 from hvc')] using ha)
    have h3 := hret3_16 value hval
    rw [h1.1, h1.2, h3.1, h3.2, Model.eMul_eq]
    exact ⟨rfl, rfl⟩

end Rv64mc.Proof.Whir.StackWeightEvaluateW
