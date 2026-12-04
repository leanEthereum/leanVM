/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.PL

  **Part PL of `RingWeight::evaluate`** (labels 1023 to 1029): the empty point's pass of coefficient `k`, the
  coefficient added to the total, to EL at `k + 1` or, after the last, to R.

  ## Main results

  * `pl_proof`: `PLGoal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Coef

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem pl_proof : PLGoal env p i L n need := by
  intro X Q ret top rest k hH kEL kR r M hEL
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hn0, hx0, hk, hA, h8, h19, h18, h10⟩ := hEL
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hfW : FrameW X.Wr X.m M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcb, hct, hc8, -⟩ := coef_win hE (by omega)
  have hcv := coef_val hE hfW hk
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hcv
  obtain ⟨hv0, hv1⟩ := hcv
  obtain ⟨cv, hcv'⟩ : ∃ cv, X.cp + BitVec.ofNat 64 (16 * k) = cv := ⟨_, rfl⟩
  rw [hcv'] at hv0 hv1
  simp only [GenF.Layouts.E.byteSize] at h18 h10
  rw [hcv'] at h18
  have hcvN : cv.toNat = X.cp.toNat + 16 * k := by rw [← hcv', toNat_add_ofNat (by omega)]
  have hcv8 : (cv + 8#64).toNat = X.cp.toNat + 16 * k + 8 := by rw [toNat_add_ofNat (by omega), hcvN]
  generalize hq0 : (Model.limbs (X.w.coefficients.getD k 0)).1 = q0 at hv0
  generalize hq1 : (Model.limbs (X.w.coefficients.getD k 0)).2 = q1 at hv1
  have c16 : cv + 16#64 = X.cp + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [← hcv', show 16 * (k + 1) = 16 * k + 16 by ring, BitVec.ofNat_add, BitVec.add_assoc]
  have hR := And.intro hFr.1 (And.intro h8 (And.intro h19 (And.intro h18 h10)))
  clear h8 h19 h18 h10
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2046, 2060]
  · have hlt : k + 1 < X.nc := by
      refine lt_of_le_of_ne hk fun he => hc ?_
      rw [← he, c16]
    refine kEL _ _ ⟨⟨rfl, hFr.2⟩, hn0, hx0, hlt, hA, ?_, ?_, ?_, rfl⟩
    · rw [Tactic.rf_get_x8, hv0, ← hq0, passes_succ X hk, hx0, pass_nil]
      simp only [e0, limbs_add]
      exact BitVec.xor_comm _ _
    · rw [Tactic.rf_get_x19, hv1, ← hq1, passes_succ X hk, hx0, pass_nil]
      simp only [e1, limbs_add]
      exact BitVec.xor_comm _ _
    · exact c16
  · have he : k + 1 = X.nc := by
      have h1 := congrArg BitVec.toNat hc
      rw [c16, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at h1
      omega
    obtain ⟨g, hg, -⟩ := hA
    refine kR _ _ ⟨⟨rfl, hFr.2⟩, by rw [hx0, hn0]; rfl, ⟨g, hg⟩, ?_, ?_⟩
    · rw [← he, Tactic.rf_get_x8, hv0, ← hq0, passes_succ X hk, hx0, pass_nil]
      simp only [e0, limbs_add]
      exact BitVec.xor_comm _ _
    · rw [← he, Tactic.rf_get_x19, hv1, ← hq1, passes_succ X hk, hx0, pass_nil]
      simp only [e1, limbs_add]
      exact BitVec.xor_comm _ _

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.pl_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.pl_proof
