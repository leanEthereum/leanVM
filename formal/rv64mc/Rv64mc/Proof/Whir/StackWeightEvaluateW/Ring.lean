/-
  Rv64mc.Proof.Whir.StackWeightEvaluateW.Ring

  `StackWeight::evaluate` on a `Ring` weight computes its value, totally (`fn_ring`): `StackWeightEvaluateT.total`'s
  steps with `RingWeight::evaluate`'s functional contract (`RingWeightEvaluateW.FnT`) at the tail call; the other
  paths are refuted by the niche tag `2^63 + 1`.
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateW.Pro
import Rv64mc.Proof.Whir.RingWeightEvaluateW
import Rv64mc.Proof.Whir.StackWeightEvaluate

namespace Rv64mc.Proof.Whir.StackWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir Rv64mc.Spec.Whir.RingWeight
open Rv64mc.Spec.Whir.StackWeight
open Rv64mc.Proof.Whir.StackWeightEvaluateT (PreT Pro pro_keep pro_own pro_vec tag_eq)
open Rv64mc.Proof.Whir.StackWeightEvaluate (add_ofNat_zero)
open Rv64mc.Gen.Verifier.StackWeight.Evaluate (Link tmpl)

set_option rv_sym.heap true in
theorem fn_ring (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 64 + needR ≤ need) (w : Model.RingWeightRust) (x : List E)
    (hrw : RingWeightEvaluateW.FnT env p L.evaluate.idx needR) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env (.ring w) x regs m) (Post (.ring w) x)
      (Stop := AbortStop) := by
  have hrw' := hrw w x
  rv_autoT hp with [hL] using [hrw']
  all_goals have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  all_goals rw [hpre_2] at hpre_8 hpre_10 hpre_11
  all_goals obtain ⟨-, ⟨htag, hw⟩, hx⟩ := extraS.mp hpre_14
  all_goals simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Ring.tag, add_ofNat_zero] at htag
  all_goals try (rw [htag] at hc; exact absurd hc (by decide))
  all_goals try (rw [htag] at hc_1; exact absurd hc_1 (by decide))
  rv_symT hp with [hL, hlim] using [hrw']
  all_goals try (rw [htag] at hc; exact absurd hc (by decide))
  all_goals
    have hv8 := pro_vec (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) (c := 8) hlim hpre_5 hpre_8 hpre_9 (by omega) (hpre_12 htag).1
    have hv32 := pro_vec (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) (c := 32) hlim hpre_5 hpre_8 hpre_9 (by omega) (hpre_12 htag).2
    have hw' := ring_pro (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) hlim hpre_5
      (by simp only [Layouts.StackWeight.Ring.f0]; rw [toNat_add_ofNat (by omega)]; omega)
      (by simp only [Layouts.StackWeight.Ring.f0]; rw [toNat_add_ofNat (by omega)]; omega) hw
  all_goals try (have e : regs .x10 + 8#64 + 24#64 = regs .x10 + 32#64 := by rw [BitVec.add_assoc]; rfl
                 rw [e])
  · exact hv8.2.1.2.2.1
  · exact hv8.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hpre_12 htag).1.2.2
  · exact hv32.2.1.2.1
  · exact hv32.2.1.2.2.1
  · exact hv32.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hpre_12 htag).2.2.2
  · exact hw'.1
  · have h := hw'.2
    simp only [Layouts.StackWeight.Ring.f0, Layouts.RingWeight.coefficients] at h
    rw [e] at h; exact h
  · exact (eslice_pro hlim hpre_5 hx).1.2
  · exact hret2_16

end Rv64mc.Proof.Whir.StackWeightEvaluateW
