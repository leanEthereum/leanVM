/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P4

  **Part P4 of `RingWeight::evaluate`** (labels 498 to 644): from I3, the second product's low half `clmulLow p1 s1`
  stored, its reversed operands' low product two stages into the reversal network, the third product's operands
  `p0 ^ p1`, `s0 ^ s1`, their classes and the first products of its class sums: I4.

  ## Main results

  * `p4_proof`: `P4Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem p4_proof : P4Goal env p i L n need := by
  intro X Q ret top rest k j hH k4 r M hI
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, hC, h8, h9, h13, h14, h31, h18, h24, h29, h19, h21, h20, h23, m88, m90, m98⟩ := hI
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have h2 : r .x2 = X.sp := hFr.1
  have hsp := hs.2.1
  have hroom := F.room
  obtain ⟨-, -, -, -, kc0, kc8, kd0, kd8, ke0, ke8, kf0⟩ := ks_masks hK
  replace m88 : M.getMem (X.sp + 136#64) = _ := m88
  replace m90 : M.getMem (X.sp + 144#64) = _ := m90
  replace m98 : M.getMem (X.sp + 152#64) = _ := m98
  simp only [e0, e1] at *
  simp only [sAt_limbs] at *
  generalize hp0 : (Model.limbs (X.prodAt k j)).1 = p0 at *
  generalize hp1 : (Model.limbs (X.prodAt k j)).2 = p1 at *
  generalize hs0 : 1#64 ^^^ (Model.limbs (X.valAt k j)).1 ^^^ (Model.limbs (X.chAt j)).1 = s0 at *
  generalize hs1 : (Model.limbs (X.valAt k j)).2 ^^^ (Model.limbs (X.chAt j)).2 = s1 at *
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h13 (And.intro h14 (And.intro h31
    (And.intro h18 (And.intro h24 (And.intro h29 (And.intro h19 (And.intro h21 (And.intro h20 h23)))))))))))
  clear h8 h9 h13 h14 h31 h18 h24 h29 h19 h21 h20 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1118]
  refine total_upd .x10 (v := Model.clmulLow p1.reverse s1.reverse) ?_ ?_
  · rv_mem
    simp only [kd0, kf0, kd8, ke0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1290]
  refine k4 _ _ ?_
  unfold I4At
  simp only [e0, e1, sAt_limbs, hp0, hp1, hs0, hs1]
  simp only [kc0, kc8, kd0, kd8, ke0, ke8, kf0, m88]
  refine fk_intro hs (hi := 0xa0) (le_refl _) (by norm_num) hFr hK (by tmpw) (by simp only [MachineState.code_setMem])
    rfl ⟨keep_cur hs (hi := 0xa0) (le_refl _) (le_refl _) hC (by tmpw), ?r19, ?r29, ?r16, ?r22, ?r14, ?r17, ?r21,
      ?r9, ?r10, ?r1, ?r6, ?r27, ?r5, ?r18, ?r20, ?r23, ?m80, ?m88, ?m90, ?m98⟩
  case r19 | r29 =>
    rv_mem
    ac_rfl
  case r16 | r22 | r14 | r17 =>
    rv_mem
    simp only [classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  case r21 | r9 | r10 | r1 | r6 | r27 | r5 =>
    rv_mem
    simp only [zc, zq, pm, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, classMask_0, classMask_1,
      classMask_2, classMask_3]
    ac_rfl
  case r18 =>
    rv_mem
    simp only [net2, swapBits, bswap]
  case m80 | m88 =>
    simp only [Ctx.at_]
    rv_mem
    simp only [Model.clmulLow, zc, zq, pm, List.foldl, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  case m90 =>
    simp only [Ctx.at_]
    rv_mem
    exact m90
  case m98 =>
    simp only [Ctx.at_]
    rv_mem
    exact m98
  all_goals
    rv_mem
    rfl

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p4_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p4_proof
