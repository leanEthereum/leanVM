/-
  Rv64mc.Proof.Whir.GluedWeightEvaluateW

  `GluedWeight::evaluate` computes `Model.GluedWeightRust.evaluate` (`specW`): the windowed partial contract with
  `GluedWeightEvaluateT.PreT` and `GluedWeightEvaluate.Pre`, from a functional total contract (`FnT`, `total`):
  `GluedWeightEvaluateT`'s steps one weight at a time, `Ood` through `eq_eval`'s functional total contract
  (`EqEvalOwnT.specT`, whose postcondition is the value) and `Queries` through `induced_weight`'s
  (`InducedWeightW.FnT`), each running the other's path only under a niche tag its weight cannot have.

  ## Main definitions

  * `PreF`, `FnT`, `specW`

  ## Main results

  * `fn_ood`, `fn_queries`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.GluedWeightEvaluateT
import Rv64mc.Proof.Whir.GluedWeightEvaluate
import Rv64mc.Proof.Whir.InducedWeightW

namespace Rv64mc.Proof.Whir.GluedWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.GluedWeightEvaluate
open Rv64mc.Proof.Whir.GluedWeightEvaluateT (PreT)
open Rv64mc.Proof.Whir.GluedWeightEvaluate (cap_ne_tag add_ofNat_zero add_ofNat_add)
open Rv64mc.Gen.Verifier.Whir.GluedWeight.Evaluate (Link tmpl)

/-- The partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (g : Model.GluedWeightRust) (x : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Pre env g x regs m

theorem extraS {env : Env} {g : Model.GluedWeightRust} {x : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env g x regs m ↔ Pre env g x regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- **An `Ood` weight**: `eq_eval` on its point and `x`, `Ok` and the value into the slot. -/
theorem fn_ood (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needE : Nat} (hnI : needI ≤ need) (hnE : 16 + needE ≤ need)
    (hiw : InducedWeightW.FnT env p L.inducedWeight.idx needI)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE) (pt x : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env (.ood pt) x regs m) (Post (.ood pt) x)
      (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  rv_autoT hp with [hL] using [hiw [] [] x, heq pt x]
  all_goals
    obtain ⟨-, -, ⟨htag, ptr, cap, hv, hlv⟩, ⟨hxl, hxe⟩, hxL, hsh⟩ := extraS.mp hpre_17
    simp only [Layouts.GluedWeight.tagOffset, add_ofNat_zero] at htag
  all_goals try exact absurd htag hc
  all_goals
    have hlay := env.layout
    have hd16 : 16 ≤ need := by omega
    have hf := Proof.Whir.vec_fields hv
    simp only [Layouts.GluedWeight.Ood.f0, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.Vec.cap, Nat.reduceAdd] at hf
    have hs8 := Proof.Whir.slot_ge (c := 18446744073709551608#64) (d := 8) hpre_3 (by decide) (by omega)
    have hs16 := Proof.Whir.slot_ge (c := 18446744073709551600#64) (d := 16) hpre_3 (by decide) hd16
    have hb := Proof.Whir.live_below hlv hpre_5
    have hb12 := Proof.Whir.live_below hxL hpre_5
    have hptl : (m.getMem (regs .x11 + 24#64)).toNat = pt.length := by
      have h1 := hv.len_le
      have h2 := hv.cap_lt
      rw [List.length_map] at h1
      rw [hf.2.1, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
    have hxn : (regs .x13).toNat = x.length := by
      have h1 := hxe.1
      simp only [Layouts.E.byteSize, List.length_map] at h1
      rw [hxl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · exact hf.2.1
  · rw [hf.1]
    exact hv.elems.keep ((Proof.Whir.keeps_slot (by simpa using hb) hs8).trans
      (Proof.Whir.keeps_slot (by simpa using hb) hs16))
  · exact hxl
  · exact hxe.keep ((Proof.Whir.keeps_slot (by simpa using hb12) hs8).trans
      (Proof.Whir.keeps_slot (by simpa using hb12) hs16))
  · rcases hpre_15 hc with h0 | ⟨⟨ho1, ho2⟩, hw, ha⟩
    · exact .inl (by rw [← hptl]; exact h0)
    · rw [← hptl]
      refine .inr ⟨⟨?_, ho2⟩, hw, ha⟩
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h16]; omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h8]; omega))]
      rw [hpre_2] at ho1
      omega
  · rcases hpre_14 with h0 | ⟨⟨ho1, ho2⟩, hw, ha⟩
    · exact .inl (by rw [← hxn]; exact h0)
    · rw [← hxn]
      refine .inr ⟨⟨?_, ho2⟩, hw, ha⟩
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h16]; omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h8]; omega))]
      rw [hpre_2] at ho1
      omega
  · have hv' := Model.eqEvalRust_eq hsh
    obtain ⟨h1, h2⟩ := hret1_16 _ hv'
    rw [show (Model.GluedWeightRust.ood pt).evaluate x = some (LeanVM.Protocol.Verifier.eqEval pt x) from hv']
    have a0 : regs .x10 + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c0 = regs .x10 + 8#64 :=
      BitVec.add_zero _
    have a8 : regs .x10 + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c1 =
        regs .x10 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have n816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Proof.Whir.off_ne (i := 8) (j := 16) (by omega) (by omega)
      (by decide)
    simp only [EAt, a0, a8, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne n816]
    exact ⟨trivial, h1, h2⟩

set_option rv_sym.heap true in
/-- **A `Queries` weight**: the tail call of `induced_weight` with the slot, the weight's two slices, `message_log`
    and `x`. -/
theorem fn_queries (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needE : Nat} (hnI : needI ≤ need) (hnE : 16 + needE ≤ need)
    (hiw : InducedWeightW.FnT env p L.inducedWeight.idx needI)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE) (ml : Nat) (qs : List Word) (qw x : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env (.queries ml qs qw) x regs m)
      (Post (.queries ml qs qw) x) (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  rv_autoT hp with [hL] using [hiw qs qw x, heq [] x]
  all_goals
    obtain ⟨-, -, ⟨hml, ⟨qptr, qcap, hq, hlq⟩, wptr, wcap, hw, hlw⟩, ⟨hxl, hxe⟩, hxL, hsh⟩ := extraS.mp hpre_17
    have hf := Proof.Whir.vec_fields hq
    have hg := Proof.Whir.vec_fields hw
    simp only [Layouts.GluedWeight.Queries.queries, Layouts.GluedWeight.Queries.query_weights, Layouts.Vec.ptr,
      Layouts.Vec.len, Layouts.Vec.cap, Nat.reduceAdd, add_ofNat_zero] at hf hg
  all_goals try exact absurd (hf.2.2.symm.trans hc) (cap_ne_tag hq.cap_lt)
  all_goals
    simp only [Layouts.GluedWeight.Queries.message_log] at hml
    have hml' := congrArg BitVec.toNat hml
    simp only [Shape] at hsh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hml'
  · exact (hpre_16 hc).1
  · exact (hpre_16 hc).2
  · omega
  · exact hf.2.1
  · rw [hf.1]; exact hq.elems
  · rw [hf.1]; exact hlq
  · exact hg.2.1
  · rw [hg.1]; exact hw.elems
  · rw [hg.1]; exact hlw
  · exact hxl
  · exact hxe
  · exact hxL
  · rw [hml'] at hret2_16
    simpa only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.f0, add_ofNat_zero, Model.GluedWeightRust.evaluate]
      using hret2_16

/-- The precondition: `GluedWeightEvaluateT.PreT` and `GluedWeightEvaluate.Pre`. -/
def PreF (env : Env) (g : Model.GluedWeightRust) (x : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Pre env g x regs m

/-- **`GluedWeight::evaluate`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ g x, HoldsT env p i need (PreF env g x) (Post g x) (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop)

/-- **`GluedWeight::evaluate`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ g x, HoldsW env p i need (PreF env g x) (Post g x) (SretOut Layouts.ResultE.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun g x => (h g x).holds_abort_code

/-- **`GluedWeight::evaluate` computes `Model.GluedWeightRust.evaluate`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needE : Nat} (hnI : needI ≤ need) (hnE : 16 + needE ≤ need)
    (hiw : InducedWeightW.FnT env p L.inducedWeight.idx needI)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE) : FnT env p i need := fun g x => by
  have h : HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env g x regs m) (Post g x)
      (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop) := by
    cases g with
    | ood pt => exact fn_ood env p i L hp hL hnI hnE hiw heq pt x
    | queries ml qs qw => exact fn_queries env p i L hp hL hnI hnE hiw heq ml qs qw x
  exact Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.GluedWeightEvaluateW

/-- info: 'Rv64mc.Proof.Whir.GluedWeightEvaluateW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.GluedWeightEvaluateW.total
