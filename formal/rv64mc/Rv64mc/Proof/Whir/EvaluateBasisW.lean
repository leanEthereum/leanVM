/-
  Rv64mc.Proof.Whir.EvaluateBasisW

  `verify_stacked_opening`'s closure `evaluate_basis` computes `StackedOpening.basisRust` (`FnT`): from
  `EvaluateBasisT.PreT` and the partial contract's `StackedOpening.BasisPre`, its result's limbs are the dot product
  of the scales with the claims' weights at the point wherever every weight evaluates (`StackedOpening.BasisPost`), or
  the run ends with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).
  `EvaluateBasisT.total`'s steps, into `loopW` (each weight by `StackWeight::evaluate`'s functional total contract,
  stored into the block) and `finW` (`dot`'s functional total contract over the scales and the block's elements).

  ## Main definitions

  * `PreF`, `FnT`, `specW`

  ## Main results

  * `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.EvaluateBasisW.Loop

namespace Rv64mc.Proof.Whir.EvaluateBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.EvaluateBasisT (PreT)
open Rv64mc.Proof.Runtime.FromIterET (saved hdr)
open Rv64mc.Gen.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

/-- `evaluate_basis`'s partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (cs : List (Model.StackWeightRust × E)) (scales point : List E)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  StackedOpening.BasisPre env cs scales point regs m

theorem extraS {env : Env} {cs : List (Model.StackWeightRust × E)} {scales point : List E} {regs : Reg → Word}
    {m : MachineState} : ExtraS env cs scales point regs m ↔ StackedOpening.BasisPre env cs scales point regs m := by
  unfold ExtraS; rfl

-- Raised: one executor run through `alloc`, `handle_error` and `reserve` on both of the block's paths.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH needE needD : Nat} (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need)
    (hnH : 96 + needH ≤ need) (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hev : StackWeightEvaluateW.FnT env p L.evaluate.idx needE)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD) (cs : List (Model.StackWeightRust × E))
    (scales point : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env cs scales point regs m)
      (StackedOpening.BasisPost cs scales point) (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [112, 132] with [hL] using [hal', hres, hhe]
  all_goals have hov := Multilinear.SelectorPoint.ovf hc_1
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
      Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    rv_closeT
  all_goals
    have hP : PreT env regs m := ⟨hpre_6, hpre_7, ⟨hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
      ⟨hpre_14, hpre_15⟩, hpre_16, hpre_17⟩
    have hB := extraS.mp hpre_18
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := Runtime.FromIterET.saved_frame hlim hpre_5
    have s96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have hcn : (m.getMem (regs .x10 + 8#64)).toNat = cs.length := by
      obtain ⟨⟨-, ⟨hcL, -⟩, hcnt, -⟩, -⟩ := hB
      simp only [StackedOpening.basisCount] at hcnt
      have hcl : cs.length < 2 ^ 64 := by
        unfold Env.Live at hcL; have := (env.next m).isLt; simp only [Layouts.StackClaim.byteSize] at hcL; omega
      rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
    have hge := hpre_20.next_ge
  -- no claims: the dangling pointer, straight to `dot`
  · have hn0 : (m.getMem (regs .x10 + 8#64)).toNat = 0 := by rw [hc]; rfl
    have hK := Runtime.FromIterET.hdr_kept rfl (fun _ _ => rfl) keep1_1
      (hret1_17 (Runtime.FromIterET.hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).1
      (hret1_17 (Runtime.FromIterET.hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).2
    have r88 : m1.getMem (top + 18446744073709551528#64) = 8#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.1
    have r80 : m1.getMem (top + 18446744073709551536#64) = 0#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.2
    have hF1 := Multilinear.frame_call_own (Runtime.FromIterET.hdr_frame hlim hF0) hret1_14 (by omega)
      fun b hb => Runtime.FromIterET.grow_stack hlim rfl hb
    refine finW env p i L hp hL hnD hdot hstop hk hpre_3 hpre_19 hpre_20 hpre_5 (by omega) hpre_2 hP hB _ _
      ⟨⟨?_, ?_, r88, ?_, ?_, ?_, ?_, ?_, hK, hF1, hret1_15, hret1_25, .inl hn0⟩, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [hc]; exact r80
    · unfold Env.Live; rw [hn0, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]; have := hF1.1; omega
    · rw [show cs.length = 0 by omega]; exact buf_zero
  · exfalso
    apply hc
    apply BitVec.eq_of_toNat_eq
    have := hov.1
    rw [hc_2] at this
    simp only [BitVec.toNat_ofNat] at this ⊢
    omega
  · exfalso
    apply hc_2
    rw [hc]
    rfl
  -- a block from `alloc`: into the loop
  · have hn0 : (m.getMem (regs .x10 + 8#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hK := Runtime.FromIterET.hdr_kept rfl keep2_1 keep3_1
      (hret3_17 (Runtime.FromIterET.hdr_spare _ _ _ _ le_rfl)).1
      (hret3_17 (Runtime.FromIterET.hdr_spare _ _ _ _ le_rfl)).2
    have r88 : m3.getMem (top + 18446744073709551528#64) = r2 .x10 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.1
    have r80 : m3.getMem (top + 18446744073709551536#64) = 0#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.2
    have hq1 := hov.1
    have hn3 := hret3_14.1
    have hm2 := hret2_14.2.1
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine loopW env p i L hp hL hnE hnD hev hdot hstop hk hpre_3 hpre_19 hpre_20 hpre_5 (by omega) hpre_2 hP hB
      (M0 := m2) ⟨hret2_16, by omega⟩ hret2_17 ((m.getMem (regs .x10 + 8#64)).toNat - 1) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, r88, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hK, ?_, hret3_15,
        hret3_25.trans hret2_19, hn3⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [r80, BitVec.add_zero]
    · rw [show (m.getMem (regs .x10 + 8#64)).toNat - ((m.getMem (regs .x10 + 8#64)).toNat - 1 + 1) = 0 by omega]
      rw [show BitVec.ofNat 64 (80 * 0) = 0#64 from rfl, BitVec.add_zero]
    · rw [r80, r88, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]
      omega
    · exact Multilinear.frame_call_own (Runtime.FromIterET.hdr_frame hlim (Tactic.frame_call hF0 hret2_14
        (by omega))) hret3_14 (by omega) fun b hb => Runtime.FromIterET.grow_stack hlim rfl hb
    · rw [show (m.getMem (regs .x10 + 8#64)).toNat - ((m.getMem (regs .x10 + 8#64)).toNat - 1 + 1) = 0 by omega]
      exact buf_zero

/-- The precondition: `EvaluateBasisT.PreT` and `StackedOpening.BasisPre`. -/
def PreF (env : Env) (cs : List (Model.StackWeightRust × E)) (scales point : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ StackedOpening.BasisPre env cs scales point regs m

/-- **`evaluate_basis`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs scales point, HoldsT env p i need (PreF env cs scales point) (StackedOpening.BasisPost cs scales point)
    (Stop := AbortStop)

/-- **`evaluate_basis`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs scales point, HoldsW env p i need (PreF env cs scales point) (StackedOpening.BasisPost cs scales point)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun cs scales point => (h cs scales point).holds_abort_code

/-- **`evaluate_basis` computes `StackedOpening.basisRust`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH needE needD : Nat} (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need)
    (hnH : 96 + needH ≤ need) (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hev : StackWeightEvaluateW.FnT env p L.evaluate.idx needE)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD) : FnT env p i need := fun cs scales point =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnR hnH hnE hnD hal hres hhe hev hdot cs scales point)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.EvaluateBasisW

/-- info: 'Rv64mc.Proof.Whir.EvaluateBasisW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.EvaluateBasisW.total
