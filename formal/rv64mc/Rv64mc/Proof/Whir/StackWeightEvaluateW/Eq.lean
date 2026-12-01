/-
  Rv64mc.Proof.Whir.StackWeightEvaluateW.Eq

  `StackWeight::evaluate` on an `Eq` weight computes its value, totally (`fn_eq`): `StackWeightEvaluateT.total`'s
  steps with `eq_eval`'s functional contract (`EqEvalOwnT.specT`) at the tail call; the other paths are refuted by
  the niche tag `2^63`.
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateW.Pro
import Rv64mc.Proof.Whir.StackWeightEvaluate

namespace Rv64mc.Proof.Whir.StackWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir Rv64mc.Spec.Whir.RingWeight
open Rv64mc.Spec.Whir.StackWeight
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.StackWeightEvaluateT (PreT Pro pro_keep pro_own pro_vec tag_eq)
open Rv64mc.Proof.Whir.StackWeightEvaluate (add_ofNat_zero)
open Rv64mc.Gen.Verifier.StackWeight.Evaluate (Link tmpl)

set_option rv_sym.heap true in
theorem fn_eq (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : needE ≤ need) (hn : 64 ≤ need) (pt x : List E)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env (.eq pt) x regs m) (Post (.eq pt) x)
      (Stop := AbortStop) := by
  have heq' := heq pt x
  rv_autoT hp with [hL] using [heq']
  all_goals have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  all_goals rw [hpre_2] at hpre_8 hpre_10 hpre_11
  all_goals obtain ⟨-, ⟨htag, ptr, cap, hv, hlv⟩, hx⟩ := extraS.mp hpre_14
  all_goals simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.tag, add_ofNat_zero] at htag
  all_goals try (rw [htag] at hc; exact absurd hc (by decide))
  all_goals try (rw [htag] at hc_1; exact absurd hc_1 (by decide))
  all_goals have hf := vec_fields hv
  all_goals simp only [Layouts.StackWeight.Eq.f0, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.Vec.cap,
    Nat.reduceAdd] at hf
  all_goals
    have hpl : pt.length < 2 ^ 64 := by
      have := hv.elems.1; simp only [Layouts.E.byteSize, List.length_map] at this; omega
    have hxl : x.length < 2 ^ 64 := by
      have := hx.1.2.1; simp only [Layouts.E.byteSize, List.length_map] at this; omega
  · exact hf.2.1
  · rw [hf.1]
    refine hv.elems.keep (pro_keeps hlim (.inl ?_))
    unfold Env.Live at hlv; simp only [Layouts.E.byteSize, List.length_map] at hlv ⊢; omega
  · exact hx.1.1
  · exact (eslice_pro hlim hpre_5 hx).1.2
  · have h := hpre_11 htag
    rw [hf.2.1, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt hpl] at h
    exact pro_own hlim h
  · have h := hpre_10
    rw [hx.1.1, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt hxl] at h
    exact pro_own hlim h
  · exact hret1_16
end Rv64mc.Proof.Whir.StackWeightEvaluateW
