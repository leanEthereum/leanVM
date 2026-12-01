/-
  Rv64mc.Proof.Whir.InducedWeightW.Inner

  `InducedWeightT`'s inner loop with values: each pass reads the pair (`what_load`, `point_load`), computes the two
  `base_mul`s of `c * (1 + v)` (`inner_aW`) and multiplies the factor into the product by `E::mul` (`inner_bW`,
  `step_limbs`); after the last pair the product is added to the total (`tot_succ`).

  ## Main results

  * `inner_aW`, `inner_bW`, `innerW`
-/

import Rv64mc.Proof.Whir.InducedWeightW.Inv

namespace Rv64mc.Proof.Whir.InducedWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Spec.Transcript (HeapKept keepWords)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN Mem Frm IInv OInv FinInv keep_call)
open Rv64mc.Gen.Verifier.Whir.InducedWeight (Link tmpl)

/-- **The product one factor on**, on limbs as the code computes it. -/
theorem prod_succ_limbs {point : List E} {what : List K} {w : E} {j : Nat} (hp : j < point.length)
    (hw : j < what.length) :
    Model.limbs (prod point what w (j + 1)) = Model.eMul (Model.limbs (prod point what w j))
      (Model.baseMul (Model.limbs (point.getD j 0)).1 ((what.getD j 0).toBitVec ^^^ 1#64) ^^^ 1#64,
        Model.baseMul (Model.limbs (point.getD j 0)).2 ((what.getD j 0).toBitVec ^^^ 1#64)) := by
  rw [prod_succ hp hw, step_limbs, List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hw]

/-- **The total one query on**, on limbs as the code computes it: the product XORed into the total. -/
theorem tot_succ_limbs {s : Model.SubspaceRust} {point qw : List E} {qs : List Word} {k : Nat}
    (hw : k < qw.length) (hq : k < qs.length) :
    Model.limbs (tot s point qw qs (k + 1)) =
      ((Model.limbs (prod point (whatAt s qs k) (qw.getD k 0) (min point.length (whatAt s qs k).length))).1 ^^^
        (Model.limbs (tot s point qw qs k)).1,
       (Model.limbs (prod point (whatAt s qs k) (qw.getD k 0) (min point.length (whatAt s qs k).length))).2 ^^^
        (Model.limbs (tot s point qw qs k)).2) := by
  rw [tot_succ hw hq, qstep, ← Model.eAdd_eq, whatAt, List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hw]
  simp only [Model.eAdd, BitVec.xor_comm]

set_option rv_sym.heap true in
/-- The inner loop's first half (instruction 130 to 154) with values: the pair read, the two `base_mul`s. -/
theorem inner_aW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 224 + needB ≤ need) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsp : SliceN env (regs .x16) (regs .x17) 16) {qs : List Word} {qw point : List E} {s : Model.SubspaceRust}
    {c d n : Nat} {W : Word} {e : Nat}
    (hnext : ∀ R M, MInvW env ret top regs m qs qw point s c d n W e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInvW env ret top regs m qs qw point s c d n W e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hV, hT, hn, hWw, hWl, h21, h22⟩
  obtain ⟨-, -, h9, h18, h20, h19, he1, hen, hnp, hwW, hWa, hd1, hdc, hcq, hcw, hM, hF⟩ := id hI
  obtain ⟨hwp, hpa⟩ := hsp.resolve_left (by omega)
  have hlay := env.layout
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hwl := hwW.lt
  have hpl := hwp.lt
  have hnw : n ≤ (whatAt s qs (c - d)).length := by omega
  have hpn : n ≤ point.length := by omega
  have hv := what_load hWw h18 he1 hen hnw
  have hlw : (kWords ((whatAt s qs (c - d)).take n)).length = n := by simp [kWords]; omega
  rw [← hlw] at hWl
  have hpt := point_load hV.1.2.2.2.2.1 h19 he1 hen hpn
  obtain ⟨dW, dWa⟩ := hwW.dword hW hWa (x := R .x18) (o := 8 * (n - e)) (by omega) (by omega) (by omega)
  obtain ⟨dP0, dP0a⟩ := hwp.dword hW hpa (x := R .x19 + 18446744073709551608#64) (o := 16 * (n - e))
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  obtain ⟨dP8, dP8a⟩ := hwp.dword hW hpa (x := R .x19) (o := 16 * (n - e) + 8) (by omega) (by omega) (by omega)
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = BitVec.ofNat 64 (c - d) := ⟨hI.1, hI.2.1⟩
  have hX := PLift.up (And.intro hI (And.intro hM (And.intro hF (And.intro hV (And.intro hWw hWl)))))
  have hY : True → _ := fun _ => And.intro hv (And.intro hpt (And.intro hT (And.intro h21 h22)))
  clear hM hF hwW hwp hI hV hWw hWl hv hpt hT h21 h22
  rv_introT hR
  rv_symT hp stop [154] with [hL, hlim] using [hbm]
  · exact dW
  obtain ⟨hI, hM, hF, hV, hWw, hWl⟩ := hX.down
  obtain ⟨hv, hpt, hT, h21, h22⟩ := hY trivial
  obtain ⟨hM1, hF1, rd1⟩ := keep_call hM hF hlim hret1_14 (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hret1_17
    hret1_15
  obtain ⟨hM2, hF2, rd2⟩ := keep_call hM1 hF1 hlim hret2_14 (fun _ h => h.elim) (fun a h _ => keep2_1 a h) hret2_17
    hret2_15
  have hk1 := Spec.Transcript.HeapKept.of_frame hret1_14 hnM fun _ h => h.elim
  have hk2 := Spec.Transcript.HeapKept.of_frame hret2_14 hret1_14.2.1 fun _ h => h.elim
  have hV2 := vals_call (vals_call hV hlim hret1_14 hnM (fun _ h => h.elim) fun a h1 _ => rd1 a h1 id) hlim
    hret2_14 hret1_14.2.1 (fun _ h => h.elim) fun a h1 _ => rd2 a h1 id
  refine hnext _ _ ⟨⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, he1, hen, hnp, hI.2.2.2.2.2.2.2.2.2.1, hWa, hd1, hdc, hcq, hcw, hM2,
    hF2⟩, hV2, ?_, hn, keepWords hk2 (keepWords hk1 hWw hWl) (hk1.live hWl), hlw ▸ hk2.live (hk1.live hWl), ?_, ?_⟩,
    ?_, ?_⟩
  all_goals try simp only [Tactic.rf]
  · exact h9
  · exact h18
  · exact h20
  · exact h19
  · exact hT
  · exact h21
  · exact h22
  · rw [hv, hpt.1]
  · rw [hv, hpt.2]

set_option rv_sym.heap true in
/-- The inner loop's second half (instruction 154) with values: the factor multiplied into the product, then back
    to the head, or the product added to the total and on to the next query or the exit. -/
theorem inner_bW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needU : Nat} (hnU : 224 + needU ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsp : SliceN env (regs .x16) (regs .x17) 16) {qs : List Word} {qw point : List E} {s : Model.SubspaceRust}
    {c d n : Nat} {W : Word} {e : Nat} (hcm : c = min qw.length qs.length)
    (ih : ∀ e', e' < e → ∀ R M, IInvW env ret top regs m qs qw point s c d n W e' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInvW env ret top regs m qs qw point s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, 2 ≤ d → OInvW env ret top regs m qs qw point s c (d - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvW env ret top regs m qs qw point s c d n W e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hI, hV, hT, hn, hWw, hWl, h21, h22⟩, h25, h10⟩
  obtain ⟨-, -, h9, h18, h20, h19, he1, hen, hnp, hwW, hWa, hd1, hdc, hcq, hcw, hM, hF⟩ := id hI
  obtain ⟨hwp, -⟩ := hsp.resolve_left (by omega)
  have hlay := env.layout
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hwl := hwW.lt
  have hpl := hwp.lt
  have hnw : n ≤ (whatAt s qs (c - d)).length := by omega
  have hpn : n ≤ point.length := by omega
  have hkw : c - d < qw.length := by omega
  have hkq : c - d < qs.length := by omega
  have hlw : (kWords ((whatAt s qs (c - d)).take n)).length = n := by simp [kWords]; omega
  rw [← hlw] at hWl
  have hP := prod_succ_limbs (w := qw.getD (c - d) 0) (hp := (by omega : n - e < point.length))
    (hw := (by omega : n - e < (whatAt s qs (c - d)).length))
  have hS := tot_succ_limbs (s := s) (point := point) hkw hkq
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = BitVec.ofNat 64 (c - d) := ⟨hI.1, hI.2.1⟩
  have hX := PLift.up (And.intro hI (And.intro hM (And.intro hF (And.intro hV (And.intro hWw hWl)))))
  have hY : True → _ := fun _ =>
    And.intro hT (And.intro h21 (And.intro h22 (And.intro h25 (And.intro h10 (And.intro hP hS)))))
  clear hM hF hwW hI hwp hsp hV hWw hWl hT h21 h22 h25 h10 hP hS
  rv_introT hR
  rv_symT hp stop [130, 84, 192] through [72] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hI, hM, hF, hV, hWw, hWl⟩ := hX.down
    obtain ⟨hT, h21, h22, h25, h10, hP, hS⟩ := hY trivial
    obtain ⟨hM1, hF1, rd1⟩ := keep_call hM hF hlim hret1_14 (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hret1_18
      hret1_15
    have hk1 := Spec.Transcript.HeapKept.of_frame hret1_14 hnM fun _ h => h.elim
    have hV1 := vals_call hV hlim hret1_14 hnM (fun _ h => h.elim) fun a h1 _ => rd1 a h1 id
    have hc9 : (R .x9).toNat < 2 ^ 64 := (R .x9).isLt
  -- back to the head
  · have e8 : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_ofNat (by omega)
    have hn20 : 2 ≤ e := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by rw [e8]; omega))
    refine ih (e - 1) (by omega) _ _ ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, by omega, by omega, hnp, hI.2.2.2.2.2.2.2.2.2.1, hWa,
      hd1, hdc, hcq, hcw, hM1, hF1⟩, hV1, ?_, hn, keepWords hk1 hWw hWl, hlw ▸ hk1.live hWl, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact h9
    · rw [e8]; omega
    · exact h20
    · rw [toNat_add_ofNat (by omega)]; omega
    · exact hT
    all_goals simp only [show n - (e - 1) = n - e + 1 by omega, hP, h21, h22, h25, h10, Prod.mk.eta]
  -- the last query: the exit
  · have e8 : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_ofNat (by omega)
    have he' : e = 1 := by have := congrArg BitVec.toNat hc_1; rw [e8] at this; omega
    have hd' : d = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h9] at this; omega
    refine hfin _ _ ⟨⟨rfl, hM1, hF1.1⟩, ?_⟩
    rw [show min qw.length qs.length = c - d + 1 by omega]
    rw [show n - e + 1 = n by omega] at hP
    simp only [TotR, Tactic.rf, hS, ← hn, hP, h21, h22, h25, h10, Prod.mk.eta, hT.1, hT.2, and_self]
  -- the next query
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h9]; omega))
    refine hnext _ _ hd2 ⟨⟨rfl, ?_, ?_, ?_, by omega, by omega, hcq, hcw, hM1, hF1⟩, hV1, ?_⟩
    all_goals try simp only [Tactic.rf]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact h9
    · exact hF.2.2.1
    have e8 : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_ofNat (by omega)
    have he' : e = 1 := by have := congrArg BitVec.toNat hc_1; rw [e8] at this; omega
    rw [show c - (d - 1) = c - d + 1 by omega]
    rw [show n - e + 1 = n by omega] at hP
    simp only [TotR, Tactic.rf, hS, ← hn, hP, h21, h22, h25, h10, Prod.mk.eta, hT.1, hT.2, and_self]

/-- **The inner loop with values**, from its head: `inner_aW` then `inner_bW`, one pair fewer left each pass. -/
theorem innerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needU : Nat} (hnB : 224 + needB ≤ need) (hnU : 224 + needU ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsp : SliceN env (regs .x16) (regs .x17) 16) {qs : List Word} {qw point : List E} {s : Model.SubspaceRust}
    {c d n : Nat} {W : Word} (hcm : c = min qw.length qs.length)
    (hfin : ∀ R M, FinInvW env ret top regs m qs qw point s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, 2 ≤ d → OInvW env ret top regs m qs qw point s c (d - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ e R M, IInvW env ret top regs m qs qw point s c d n W e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (IInvW env ret top regs m qs qw point s c d n W) fun _ R M hI ih =>
    inner_aW env p i L hp hL hnB hbm hstk hal hW hsp
      (inner_bW env p i L hp hL hnU hmul hstk hal hW hsp hcm (fun e' h R' M' hI' => ih e' R' M' h hI') hfin hnext)
      R M hI

end Rv64mc.Proof.Whir.InducedWeightW
