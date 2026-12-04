/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P10

  **`I10Goal`** (labels 1340 to 1431): the three high words, Karatsuba's reductions, the cursors advanced, from the cut
  I9 to the next coordinate, or at the zip's end to `what`'s free or the next query.

  ## Main results

  * `step_limbs`, `i10_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

/-! ## The product's step -/

/-- **One coordinate's step** on the limbs: Karatsuba's product of the product's limbs with `f`'s. -/
theorem step_limbs {s : Model.SubspaceRust} {x qw : List E} {qs : List Word} {k j : Nat}
    (hj : j < min x.length (whatK s qs k).length) :
    Model.limbs (prodJ s x qw qs k (j + 1)) = Model.eMul ((itOf s x qw qs k j).p0, (itOf s x qw qs k j).p1)
      ((itOf s x qw qs k j).f0, (itOf s x qw qs k j).f1) := by
  have hz : j < (x.zip (whatK s qs k)).length := by rw [List.length_zip]; exact hj
  have hx : j < x.length := by omega
  have hw : j < (whatK s qs k).length := by omega
  have hp : prodJ s x qw qs k (j + 1) = stepF (prodJ s x qw qs k j) (x[j], (whatK s qs k)[j]) := by
    unfold prodJ
    rw [List.take_add_one, List.getElem?_eq_getElem hz, Option.toList_some, List.foldl_append, List.getElem_zip]
    rfl
  rw [hp, stepF, ← Model.eMul_eq, ← Model.eAdd_eq, Model.limbs_one, Model.mulKE_eq, ← Model.eMulK_eq]
  simp only [Model.eAdd, Model.eOne, Model.eMulK, Model.toBitVec_add, It.f0, It.f1, It.k, itOf,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hw, Option.getD_some,
    BitVec.zero_xor]
  rw [BitVec.xor_comm (1 : K).toBitVec]
  rfl

theorem lo_clmul (a b : Word) : lo128 (Model.clmul a b) = Model.clmulLow a b := by
  rw [Model.clmul, lo128_join]

theorem hi_clmul (a b : Word) : hi128 (Model.clmul a b) = hiv a b := by
  rw [Model.clmul, hi128_join]; rfl

theorem clmulLow_shr63 (a b : Word) : Model.clmulLow a b >>> 63 = zm a b 3 >>> 63 := by
  rw [clmulLow_zm]
  simp only [zm, BitVec.ushiftRight_or_distrib, BitVec.ushiftRight_and_distrib, classMask_0, classMask_1,
    classMask_2, classMask_3]
  simp (disch := decide) only [show 0x1111111111111111#64 >>> 63 = 0#64 by decide,
    show 0x2222222222222222#64 >>> 63 = 0#64 by decide, show 0x4444444444444444#64 >>> 63 = 0#64 by decide,
    BitVec.and_zero, BitVec.zero_or]

theorem shr1_shl1 (y : Word) : y >>> 1 <<< 1 = y &&& 0xfffffffffffffffe#64 := by
  rw [BitVec.shiftLeft_ushiftRight]; rfl

theorem rev_and_shr63 (y : Word) : (y.reverse &&& 0xfffffffffffffffe#64) >>> 63 = shl1 y >>> 63 := by
  rw [← shr1_shl1_rev y, shr1, shl1]
  generalize sw2 y = z
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- **The product after the zip's last coordinate** is the query's term. -/
theorem prodJ_len (s : Model.SubspaceRust) (x qw : List E) (qs : List Word) (k : Nat) :
    prodJ s x qw qs k (min x.length (whatK s qs k).length) = qTerm s x (qw.getD k 0, qs.getD k 0) := by
  unfold prodJ qTerm
  rw [List.take_of_length_le (by rw [List.length_zip])]
  rfl

/-- **`what`'s header at the inner cuts**: its capacity at `0x140`, its buffer below `2^64`, owning nothing when the
capacity is zero. -/
theorem if_what {X : Ctx} {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (hI : IF X ml qs qw s k j bR bI bW r M) :
    ∃ cap, M.getMem (X.at_ 0x140) = BitVec.ofNat 64 cap ∧ cap < 2 ^ 64 ∧
      (M.getMem (X.at_ 0x60)).toNat + 8 * cap < 2 ^ 64 ∧ (whatK s qs k).length ≤ cap ∧ (cap = 0 → bW = []) := by
  obtain ⟨-, -, -, -, -, -, hKW, h60, -, -⟩ := hI
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, hle, hlt, hw, hb, hlen, -, hbs⟩ := hKW
  have hpe : M.getMem (X.at_ 0x60) = ptr := by rw [h60, ← hp, at_add]; rfl
  rw [List.length_map] at hle hlen
  refine ⟨cap, by simpa [GenF.Layouts.Vec.cap] using hc, hlt, by rw [hpe]; exact hw, hle, ?_⟩
  intro h0
  subst h0
  rcases hb with ⟨-, rfl⟩ | ⟨h, -⟩
  · rw [hbs, List.eq_nil_of_length_eq_zero (show ebs.length = 0 by omega)]; rfl
  · simp at h

/-- **The cursor's step** meets the end exactly at the last coordinate. -/
theorem cur_succ {P : Word} {j len cap : Nat} (hP : P.toNat + 8 * cap < 2 ^ 64) (hl : len ≤ cap) (hj : j < len) :
    P + BitVec.ofNat 64 (8 * j) + 8#64 = P + BitVec.ofNat 64 (8 * len) ↔ j + 1 = len := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64] at this hP
    omega
  · rintro rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * j + 8 = 8 * (j + 1) by omega]

theorem add_step (P : Word) (a b c : Nat) (h : a + b = c) :
    P + BitVec.ofNat 64 a + BitVec.ofNat 64 b = P + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem IF.succ {X : Ctx} {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (h : IF X ml qs qw s k j bR bI bW r M)
    (hj : j + 1 < min X.x.length (whatK s qs k).length) : IF X ml qs qw s k (j + 1) bR bI bW r M :=
  ⟨h.1, h.2.1, hj, h.2.2.2⟩

theorem g5_of {X : Ctx} {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (hI : IF X ml qs qw s k j bR bI bW r M)
    (hj : j + 1 < min X.x.length (whatK s qs k).length) (hMk : Mk r)
    (h11 : r .x11 = M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (8 * (j + 1)))
    (h12 : r .x12 = X.regs .x12 + BitVec.ofNat 64 (8 + 16 * (j + 1)))
    (h23 : r .x23 = (Model.limbs (prodJ s X.x qw qs k (j + 1))).1)
    (h26 : r .x26 = (Model.limbs (prodJ s X.x qw qs k (j + 1))).2) : G5At X ml qs qw s k (j + 1) bR bI bW r M :=
  ⟨hI.succ hj, hMk, h11, h12, h23, h26⟩

theorem g7_of {X : Ctx} {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (hI : IF X ml qs qw s k j bR bI bW r M)
    (hMk : Mk r) (h13 : r .x13 = M.getMem (X.at_ 0x140)) (hne : r .x13 ≠ 0#64)
    (h23 : r .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1)
    (h26 : r .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2) : G7At X ml qs qw s k bR bI bW r M := by
  obtain ⟨hQF, hk, -, h68, h70, h78, hKW, h60, -, hHp⟩ := hI
  exact ⟨hQF, hMk, hk, h68, h70, h78, hKW, h60, h13, hne, h23, h26, hHp⟩

theorem g8_of {X : Ctx} {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI : List Hole} {r : Reg → Word} {M : MachineState} (hI : IF X ml qs qw s k j bR bI [] r M)
    (hMk : Mk r) (h23 : r .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1)
    (h26 : r .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2) : G8At X ml qs qw s k bR bI r M := by
  obtain ⟨hQF, hk, -, h68, h70, h78, -, -, -, hHp⟩ := hI
  rw [List.append_nil] at hHp
  exact ⟨hQF, hMk, hk, h68, h70, h78, h23, h26, hHp⟩

/-- **Karatsuba's reductions**: the Model's `reduce` on the three products' words, the shifts distributed over `^^^`
and `|||`, the high words written as the reversed products' reversals, the terms that are zero dropped. -/
macro "knorm" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  simp only [lo_clmul, hi_clmul, hiv, shr1_shl1, clmulLow_shr63, rev_and_shr63, reduce64,
    BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_or_distrib, shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 61 by decide), shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
    shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft,
    BitVec.or_zero, BitVec.zero_or]))

set_option rv_sym.heap true in
theorem i10_proof : I10Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hG5 hG7 hG8 r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h5, h6, h8, h9, h10, h11, h12, h13, h15, h16, h17, h18, h19, h20, h21, h22, h24, h25, h28, sb8⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨hIF, hc8, ha8⟩ := hIC
  have hj : j < min X.x.length (whatK s qs k).length := hIF.2.2.1
  have h88 : M.getMem (X.at_ 0x88) = M.getMem (X.at_ 0x60) +
      BitVec.ofNat 64 (8 * min X.x.length (whatK s qs k).length) := by
    rw [hIF.2.2.2.2.2.2.2.1]; exact hIF.2.2.2.2.2.2.2.2.1
  obtain ⟨cap, hcap, hcap64, hP, hle, hbW⟩ := if_what hIF
  have hc8' : M.getMem (X.sp + 200#64) = M.getMem (X.sp + 96#64) + BitVec.ofNat 64 (8 * j) := hc8
  have ha8' : M.getMem (X.sp + 168#64) = X.regs .x12 + BitVec.ofNat 64 (8 + 16 * j) := ha8
  have h88' : M.getMem (X.sp + 136#64) = M.getMem (X.sp + 96#64) +
      BitVec.ofNat 64 (8 * min X.x.length (whatK s qs k).length) := h88
  have hcap' : M.getMem (X.sp + 320#64) = BitVec.ofNat 64 cap := hcap
  have hP' : (M.getMem (X.sp + 96#64)).toNat + 8 * cap < 2 ^ 64 := hP
  have sb8' : M.getMem (X.sp + 184#64) = Model.clmulLow (itOf s X.x qw qs k j).p0 (itOf s X.x qw qs k j).f0 := sb8
  clear hc8 ha8 h88 hcap hP sb8
  have hstep := step_limbs (qw := qw) hj
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h5 (And.intro h6 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h11
    (And.intro h12 (And.intro h13 (And.intro h15 (And.intro h16 (And.intro h17 (And.intro h18 (And.intro h19
    (And.intro h20 (And.intro h21 (And.intro h22 (And.intro h24 (And.intro h25 h28))))))))))))))))))
  unfold AtV at hG5 hG7 hG8 ⊢
  rv_introT hR
  rv_symTH hp stop [2716]
  refine total_upd .x16 (v := (Model.clmulLow t.p1.reverse t.f1.reverse).reverse) (by
    rv_mem; exact shr1_shl1_rev _) ?_
  rv_symTH hp stop [2790]
  refine total_upd .x10 (v := (Model.clmulLow (t.p0 ^^^ t.p1).reverse (t.f0 ^^^ t.f1).reverse).reverse) (by
    rv_mem; grev (Model.clmulLow (t.p0 ^^^ t.p1).reverse (t.f0 ^^^ t.f1).reverse)) ?_
  refine total_upd .x13 (v := Model.clmulLow (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1)) (by
    rv_mem; rw [clmulLow_zm]; simp only [zm, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl) ?_
  refine total_upd .x30 (v := hiv t.p1 t.f1) (by rv_mem; rfl) ?_
  rv_symTH hp stop [380, 2874, 296]
  · -- the zip's end, `what` owning a buffer: its free
    rw [hc8', h88', cur_succ hP' (by omega) hj] at hc_1
    subst ht
    refine hG7 _ _ (g7_of (if_keep hH hIF ?_ ?_ ?_) ?_ ?_ hc ?_ ?_)
    · refine FrameW.setMem (FrameW.refl _ _) ?_
      unfold SW; rw [hH.sp_add_toNat (by norm_num)]; omega
    · simp only [MachineState.code_setMem]
    · rv_mem; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem <;> rfl
    · simp only [Ctx.at_]; rv_mem; rfl
    · rv_mem; rw [← prodJ_len, ← hc_1, hstep, eMul_eq_halves]; simp only [sb8']; knorm; ac_rfl
    · rv_mem; rw [← prodJ_len, ← hc_1, hstep, eMul_eq_halves]; simp only [sb8']; knorm; ac_rfl
  · -- the zip's end, `what` owning nothing: the next query
    rw [hc8', h88', cur_succ hP' (by omega) hj] at hc_1
    rw [hcap'] at hc
    have hc0 : cap = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64] at this
      exact this
    subst ht
    obtain rfl := hbW hc0
    refine hG8 _ _ (g8_of (if_keep hH hIF ?_ ?_ ?_) ?_ ?_ ?_)
    · refine FrameW.setMem (FrameW.refl _ _) ?_
      unfold SW; rw [hH.sp_add_toNat (by norm_num)]; omega
    · simp only [MachineState.code_setMem]
    · rv_mem; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem <;> rfl
    · rv_mem; rw [← prodJ_len, ← hc_1, hstep, eMul_eq_halves]; simp only [sb8']; knorm; ac_rfl
    · rv_mem; rw [← prodJ_len, ← hc_1, hstep, eMul_eq_halves]; simp only [sb8']; knorm; ac_rfl
  · -- the next coordinate
    rw [hc8', h88', cur_succ hP' (by omega) hj] at hc
    have hj1 : j + 1 < min X.x.length (whatK s qs k).length := by omega
    subst ht
    refine hG5 _ _ (g5_of (if_keep hH hIF ?_ ?_ ?_) hj1 ?_ ?_ ?_ ?_ ?_)
    · refine FrameW.setMem (FrameW.refl _ _) ?_
      unfold SW; rw [hH.sp_add_toNat (by norm_num)]; omega
    · simp only [MachineState.code_setMem]
    · rv_mem; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem <;> rfl
    · simp only [Ctx.at_]; rv_mem; rw [hc8']; exact add_step _ _ _ _ (by omega)
    · rv_mem; rw [ha8']; exact add_step _ _ _ _ (by omega)
    · rv_mem; rw [hstep, eMul_eq_halves]; simp only [sb8']; knorm; ac_rfl
    · rv_mem; rw [hstep, eMul_eq_halves]; simp only [sb8']; knorm; ac_rfl

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i10_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i10_proof

end Rv64mc.ProofF.Whir.GluedEval
