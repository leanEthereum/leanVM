/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P3

  **Part P3 of `RingWeight::evaluate`** (labels 382 to 497): from I2, the first product's reversed low product
  reversed back and stored, the second product's class sums `z0` to `z2` and `z3` in two parts, its operands
  reversed: I3.

  ## Main results

  * `p3_proof`: `P3Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem p3_proof : P3Goal env p i L n need := by
  intro X Q ret top rest k j hH k3 r M hI
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, hC, h8, h9, h10, h16, h17, h5, h6, h7, h28, h29, h30, h31, h18, h19, h20, h21, h23, h24,
    m88, m98⟩ := hI
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have h2 : r .x2 = X.sp := hFr.1
  have hsp := hs.2.1
  have hroom := F.room
  obtain ⟨-, -, -, -, kc0, kc8, -, -, -, ke8, -⟩ := ks_masks hK
  replace m88 : M.getMem (X.sp + 136#64) = _ := m88
  replace m98 : M.getMem (X.sp + 152#64) = _ := m98
  simp only [e0, e1] at *
  simp only [sAt_limbs] at *
  generalize hp0 : (Model.limbs (X.prodAt k j)).1 = p0 at *
  generalize hp1 : (Model.limbs (X.prodAt k j)).2 = p1 at *
  generalize hs0 : 1#64 ^^^ (Model.limbs (X.valAt k j)).1 ^^^ (Model.limbs (X.chAt j)).1 = s0 at *
  generalize hs1 : (Model.limbs (X.valAt k j)).2 ^^^ (Model.limbs (X.chAt j)).2 = s1 at *
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h16 (And.intro h17
    (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h28 (And.intro h29 (And.intro h30 (And.intro h31
    (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h21 (And.intro h23 h24)))))))))))))))))
  clear h8 h9 h10 h16 h17 h5 h6 h7 h28 h29 h30 h31 h18 h19 h20 h21 h23 h24
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [996]
  refine k3 _ _ ?_
  unfold I3At
  simp only [e0, e1, sAt_limbs, hp0, hp1, hs0, hs1]
  simp only [kc0, kc8, ke8]
  refine fk_intro hs (hi := 0xa0) (le_refl _) (by norm_num) hFr hK (by tmpw) (by simp only [MachineState.code_setMem])
    rfl ⟨keep_cur hs (hi := 0xa0) (le_refl _) (le_refl _) hC (by tmpw), ?r8, ?r9, ?r13, ?r14, ?r31, ?r18, ?r24, ?r29,
      ?r19, ?r21, ?r20, ?r23, ?m88, ?m90, ?m98⟩
  case r13 | r14 =>
    rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  case r31 | r18 | r24 | r29 | r19 =>
    rv_mem
    simp only [zc, zq, pm, List.foldl, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  case m90 =>
    simp only [Ctx.at_]
    rv_mem
    exact reverse_net _
  case m88 =>
    simp only [Ctx.at_]
    rv_mem
    exact m88
  case m98 =>
    simp only [Ctx.at_]
    rv_mem
    exact m98
  all_goals
    rv_mem
    rfl

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p3_proof
