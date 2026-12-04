/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P6

  **Part P6 of `RingWeight::evaluate`** (labels 794 to 894): from I5, the three products' halves combined
  (Karatsuba) and reduced into the new product `p * s`, the value's low limb read: I6.

  ## Main results

  * `p6_proof`: `P6Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Bits

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem p6_proof : P6Goal env p i L n need := by
  intro X Q ret top rest k j hH k6 r M hI
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, hC, h21, h9, h8, h22, h15, h16, h13, h11, h29, h18, ⟨h6, h7, h25, h26, h27, h31⟩, h20, h23,
    h24, h28, h30, m80, m88, m98⟩ := hI
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have h2 : r .x2 = X.sp := hFr.1
  have hsp := hs.2.1
  have hroom := F.room
  obtain ⟨hl, -, -, hj, -, -, -, -, -, k60, -⟩ := id hK
  obtain ⟨-, -, k70, -, -, -, -, -, -, ke8, -⟩ := ks_masks hK
  obtain ⟨-, -, ca0, -⟩ := id hC
  replace ca0 : M.getMem (X.sp + 160#64) = _ := ca0
  replace k60 : M.getMem (X.sp + 96#64) = _ := k60
  replace m80 : M.getMem (X.sp + 128#64) = _ := m80
  replace m88 : M.getMem (X.sp + 136#64) = _ := m88
  replace m98 : M.getMem (X.sp + 152#64) = _ := m98
  simp only [e0, e1] at *
  simp only [sAt_limbs] at *
  generalize hp0 : (Model.limbs (X.prodAt k j)).1 = p0 at *
  generalize hp1 : (Model.limbs (X.prodAt k j)).2 = p1 at *
  generalize hs0 : 1#64 ^^^ (Model.limbs (X.valAt k j)).1 ^^^ (Model.limbs (X.chAt j)).1 = s0 at *
  generalize hs1 : (Model.limbs (X.valAt k j)).2 ^^^ (Model.limbs (X.chAt j)).2 = s1 at *
  have hR := And.intro h2 (And.intro h21 (And.intro h9 (And.intro h8 (And.intro h22 (And.intro h15
    (And.intro h16 (And.intro h13 (And.intro h11 (And.intro h29 (And.intro h18 (And.intro h6 (And.intro h7
    (And.intro h25 (And.intro h26 (And.intro h27 (And.intro h31 (And.intro h20 (And.intro h23 (And.intro h24
    (And.intro h28 h30))))))))))))))))))))
  clear h21 h9 h8 h22 h15 h16 h13 h11 h29 h18 h6 h7 h25 h26 h27 h31 h20 h23 h24 h28 h30
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1618]
  refine total_upd .x11 (v := Model.clmulLow (p0 ^^^ p1).reverse (s0 ^^^ s1).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, zc, zq, pm, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, classMask_0,
      classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1654]
  refine total_upd .x12 (v := (Model.clmulLow p1.reverse s1.reverse).reverse) ?_ ?_
  · rv_mem
    exact reverse_net _
  rw [Tactic.rf_set_x12]
  refine total_upd .x10 (v := (Model.clmulLow p1.reverse s1.reverse).reverse &&& 0xaaaaaaaaaaaaaaaa#64) ?_ ?_
  · rv_mem
    rw [← reverse_net (Model.clmulLow p1.reverse s1.reverse)]
    exact (swap1_hi _).symm
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1674]
  refine total_upd .x14 (v := Model.clmulLow (p0 ^^^ p1) (s0 ^^^ s1)) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, zc, zq, pm, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, classMask_0,
      classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x14]
  rv_symTH hp stop [1730]
  refine total_upd .x11 (v := (Model.clmulLow (p0 ^^^ p1).reverse (s0 ^^^ s1).reverse).reverse) ?_ ?_
  · rv_mem
    simp only [ke8]
    rw [← reverse_net (Model.clmulLow (p0 ^^^ p1).reverse (s0 ^^^ s1).reverse)]
    simp only [swapBits, bswap]
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1790]
  refine k6 _ _ ?_
  unfold I6At
  simp only [e0, e1]
  rw [prodAt_succ X hl hj, ← Model.eMul_eq, show Model.limbs (X.prodAt k j) = (p0, p1) from Prod.ext hp0 hp1,
    sAt_limbs, hs0, hs1]
  simp only [ca0, k60, k70, m80, m88, m98]
  refine fk_intro hs (hi := 0xa0) (le_refl _) (by norm_num) hFr hK (by tmpw) rfl rfl
    ⟨keep_cur hs (hi := 0xa0) (le_refl _) (le_refl _) hC (by tmpw), ?r8, ?r9, ?r13, ?r12, ?r22,
      ⟨?k6, ?k7, ?k25, ?k26, ?k27, ?k31⟩, ?r20, ?r23, ?r28, ?r29⟩
  case r8 =>
    rv_mem
    rw [eMul_eq_halves]
    field_norm
    simp only [Model.clmul, lo128_join, hi128_join]
    ac_rfl
  case r9 =>
    rv_mem
    rw [eMul_eq_halves]
    field_norm
    simp only [lo_top]
    simp only [Model.clmul, lo128_join, hi128_join, shr1_shl1, top_bit]
    ac_rfl
  all_goals
    rv_mem
    rfl

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p6_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p6_proof
