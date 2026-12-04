/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P5

  **Part P5 of `RingWeight::evaluate`** (labels 645 to 793): from I4, the third product's class sums `z2`, `z3`, its
  operands reversed and their class sums, the first product's high word, the masks reloaded: I5.

  ## Main results

  * `p5_proof`: `P5Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem p5_proof : P5Goal env p i L n need := by
  intro X Q ret top rest k j hH k5 r M hI
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, hC, h19, h29, h16, h22, h14, h17, h21, h9, h10, h1, h6, h27, h5, h18, h20, h23, m80, m88, m90,
    m98⟩ := hI
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have h2 : r .x2 = X.sp := hFr.1
  have hsp := hs.2.1
  have hroom := F.room
  obtain ⟨-, k68, -, k78, kc0, kc8, kd0, kd8, ke0, ke8, kf0⟩ := ks_masks hK
  replace m80 : M.getMem (X.sp + 128#64) = _ := m80
  replace m88 : M.getMem (X.sp + 136#64) = _ := m88
  replace m90 : M.getMem (X.sp + 144#64) = _ := m90
  replace m98 : M.getMem (X.sp + 152#64) = _ := m98
  simp only [e0, e1] at *
  simp only [sAt_limbs] at *
  generalize hp0 : (Model.limbs (X.prodAt k j)).1 = p0 at *
  generalize hp1 : (Model.limbs (X.prodAt k j)).2 = p1 at *
  generalize hs0 : 1#64 ^^^ (Model.limbs (X.valAt k j)).1 ^^^ (Model.limbs (X.chAt j)).1 = s0 at *
  generalize hs1 : (Model.limbs (X.valAt k j)).2 ^^^ (Model.limbs (X.chAt j)).2 = s1 at *
  have hR := And.intro h2 (And.intro h19 (And.intro h29 (And.intro h16 (And.intro h22 (And.intro h14
    (And.intro h17 (And.intro h21 (And.intro h9 (And.intro h10 (And.intro h1 (And.intro h6 (And.intro h27
    (And.intro h5 (And.intro h18 (And.intro h20 h23)))))))))))))))
  clear h19 h29 h16 h22 h14 h17 h21 h9 h10 h1 h6 h27 h5 h18 h20 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1476]
  refine total_upd .x10 (v := (p0 ^^^ p1).reverse) ?_ ?_
  · rv_mem
    simp only [kc0, kc8, ke8]
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rw [Tactic.rf_set_x10]
  refine total_upd .x11 (v := (s0 ^^^ s1).reverse) ?_ ?_
  · rv_mem
    simp only [kc0, kc8, ke8]
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1588]
  refine k5 _ _ ?_
  unfold I5At
  simp only [e0, e1, sAt_limbs, hp0, hp1, hs0, hs1]
  simp only [k68, k78, kc0, kc8, kd0, kd8, ke0, kf0, m90]
  refine fk_intro hs (hi := 0xa0) (le_refl _) (by norm_num) hFr hK (by tmpw) rfl rfl
    ⟨keep_cur hs (hi := 0xa0) (le_refl _) (le_refl _) hC (by tmpw), ?r21, ?r9, ?r8, ?r22, ?r15, ?r16, ?r13, ?r11,
      ?r29, ?r18, ⟨?k6, ?k7, ?k25, ?k26, ?k27, ?k31⟩, ?r20, ?r23, ?r24, ?r28, ?r30, m80, m88, m98⟩
  case r8 | r22 | r15 | r16 | r13 | r11 =>
    rv_mem
    simp only [zc, zq, pm, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, classMask_0, classMask_1,
      classMask_2, classMask_3]
    ac_rfl
  case r29 =>
    rv_mem
    simp only [Model.clmul, hi128_join]
  all_goals
    rv_mem
    rfl

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p5_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p5_proof
