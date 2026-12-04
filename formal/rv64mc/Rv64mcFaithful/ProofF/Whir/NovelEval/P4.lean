/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P4

  **P4** (labels 253 to 387): the reversed operands' class products (`clmul_low(b.reverse, v.reverse)`), `z_3`, the
  low word, the reversed product reversed (`reverse_net`), the reduction (`baseMul_vv`), product `t` stored; to product
  `t + 1`, or after the last to the products done.

  ## Main results

  * `p4_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Store
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

theorem cls_0 (a : Word) : cls a 0 = a &&& 0x1111111111111111#64 := by rw [cls, classMask_0]

theorem cls_1 (a : Word) : cls a 1 = a &&& 0x2222222222222222#64 := by rw [cls, classMask_1]

theorem cls_2 (a : Word) : cls a 2 = a &&& 0x4444444444444444#64 := by rw [cls, classMask_2]

theorem cls_3 (a : Word) : cls a 3 = a &&& 0x8888888888888888#64 := by rw [cls, classMask_3]

/-- **`clmul_low`** as its four masked class sums of class products. -/
theorem clmulLow_cls (a b : Word) : Model.clmulLow a b =
    (cls a 0 * cls b 0 ^^^ cls a 1 * cls b 3 ^^^ cls a 2 * cls b 2 ^^^ cls a 3 * cls b 1) &&& 0x1111111111111111#64 |||
    (cls a 0 * cls b 1 ^^^ cls a 1 * cls b 0 ^^^ cls a 2 * cls b 3 ^^^ cls a 3 * cls b 2) &&& 0x2222222222222222#64 |||
    (cls a 0 * cls b 2 ^^^ cls a 1 * cls b 1 ^^^ cls a 2 * cls b 0 ^^^ cls a 3 * cls b 3) &&& 0x4444444444444444#64 |||
    (cls a 0 * cls b 3 ^^^ cls a 1 * cls b 2 ^^^ cls a 2 * cls b 1 ^^^ cls a 3 * cls b 0) &&&
      0x8888888888888888#64 := by
  rw [← classMask_0, ← classMask_1, ← classMask_2, ← classMask_3]; rfl

/-- The reversed operands' product, reversed. -/
def revP (a b : Word) : Word := (Model.clmulLow a.reverse b.reverse).reverse

/-- **`reduce`'s `v`** as the code shifts the reversed product: the high word `revP >>> 1` with its spill. -/
def wv (a b : Word) : Word := (revP a b >>> 62 ^^^ revP a b >>> 61) ^^^ revP a b >>> 1

/-- A carry-less product's high word, from the reversed product. -/
def hiv (a b : Word) : Word := revP a b >>> 1

/-- **`reduce`'s `v`**: the high word with its spill. -/
def vv (a b : Word) : Word := hiv a b ^^^ (hiv a b >>> 63 ^^^ hiv a b >>> 61 ^^^ hiv a b >>> 60)

theorem vv_wv (a b : Word) : vv a b = wv a b := by
  simp only [vv, hiv, wv, shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), ← BitVec.shiftRight_add, BitVec.zero_xor]
  ac_rfl

/-- **`base_mul`** from `clmul_low` and `reduce`'s `v`, as the code sums them. -/
theorem baseMul_code (a b : Word) : Model.baseMul a b =
    ((Model.clmulLow a b ^^^ wv a b <<< 1) ^^^ (wv a b <<< 3 ^^^ wv a b <<< 4)) ^^^ wv a b := by
  rw [← vv_wv, Model.baseMul, reduce_eq_reduce64, Model.clmul, lo128_join, hi128_join]
  simp only [reduce64, vv, hiv, revP]
  ac_rfl

/-- **Product `t` of pass `k`** as `base_mul` of its words. -/
theorem dbl_get (X : Ctx) (k t : Nat) (ht : t < 2 ^ k) (hk : k < X.what.length) :
    (dblW X k)[t]'(by rw [dblW_length]; exact ht) =
      Model.baseMul (bOf X k t) (vOf X k) := by
  have hb : t < (basK X.wk k).length := by rw [basK_length]; exact ht
  have hw : k < X.wk.length := by simp only [Ctx.wk, List.length_map]; exact hk
  have e1 : bOf X k t = ((basK X.wk k)[t]).toBitVec := by
    rw [bOf, basW, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hb), List.getElem_map]
  have e2 : vOf X k = (X.wk.getD k 0).toBitVec := by
    rw [vOf, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hw]
    simp only [Ctx.wk, List.getElem_map, BF64.toBitVec_ofBitVec]
  rw [e1, e2, Model.baseMul_eq]
  simp only [dblW, List.getElem_map]

set_option rv_sym.heap true in
theorem p4_proof : P4Goal env p i L n need := by
  intro X Q ret top rest k t bB bD ⟨hXe, F, hE, hS⟩ k2 k4 r M hN
  obtain ⟨hLF, hPS, ht, hd0, hf8, hHp, hN⟩ := hN
  dsimp only at hN
  obtain ⟨h1, h6, h9, h18, h19, h20, h21, h22, h30, h31, mb0, mb8, mc0, mc8, md8, me0⟩ := hN
  obtain ⟨hFr, -, -, hMk, -, -, -⟩ := id hLF
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hXe, ← hx2] at hroom
  rw [← hx2] at hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, -, -, -, -, m0f, m11, m44, mf0, m88, m22⟩ := hMk
  obtain ⟨-, -, -, -, -, p58, p60, p68, p70, p78, -, -, p100, p108, p110⟩ := id hPS
  simp only [Ctx.at_] at m0f m11 m44 mf0 m88 m22 p58 p60 p68 p70 p78 p100 p108 p110 mb0 mb8 mc0 mc8 md8 me0 hd0 hf8
  have hpk := Nat.one_le_two_pow (n := k)
  obtain ⟨g, lv, hA, hsub, -⟩ := hHp.own
  obtain ⟨hd1, hd2, hd3⟩ := kbuf_heap hPS.2.1 hA (fun b hb => hsub b (List.mem_append_right _ hb)) hpk
  simp only [Ctx.at_] at hd1 hd2 hd3
  have tD : (M.getMem (X.sp + 56#64) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)).toNat =
      (M.getMem (X.sp + 56#64)).toNat + 8 * t := by rw [kb8, add_toNat (by omega)]
  have e58 : ∀ v : Word, (M.setMem (M.getMem (X.sp + 56#64) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t))
      v).getMem (X.sp + 88#64) = M.getMem (X.sp + 88#64) := fun v => MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [tD, fr_toNat (o := 88) htop (by omega)] at this
    have := X.env.layout
    omega
  have hst := Stash.mk (And.intro hLF (And.intro hPS hHp))
  clear hLF hPS hHp hFr hA hsub
  unfold AtV at k2 k4 ⊢
  have hR := And.intro h2 (And.intro h1 (And.intro h6 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h20
    (And.intro h21 (And.intro h22 (And.intro h30 h31)))))))))
  rv_introT hR
  rv_symTH hp stop [640] with [hL]
  all_goals try fr_side htop hwin2 hcode
  simp only [m11, m44, m22, m88, p60, p68, p70, p78]
  refine total_upd .x10 (v := Model.clmulLow (bOf X k t).reverse (vOf X k).reverse) ?_ ?_
  · rw [Tactic.rf_get_x10]
    rw [clmulLow_cls]
    simp only [cls_0, cls_1, cls_2, cls_3, BitVec.xor_assoc, BitVec.or_assoc]
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [732] with [hL]
  all_goals try fr_side htop hwin2 hcode
  simp only [m0f, mf0, md8, me0]
  refine total_upd .x10 (v := (Model.clmulLow (bOf X k t).reverse (vOf X k).reverse).reverse) ?_ ?_
  · rw [Tactic.rf_get_x10, ← reverse_net (Model.clmulLow (bOf X k t).reverse (vOf X k).reverse)]; rfl
  rw [Tactic.rf_set_x10]
  obtain ⟨c, hcD, hc1, hc2⟩ := kbuf_in hst.out.2.1.2.1 hpk
  simp only [Ctx.at_] at hc1 hc2
  have hk : k < X.what.length := hst.out.1.2.2.2.2.2.1
  have hcm : c ∈ bB ++ bD := by rw [hcD]; simp
  have hm : c.Mem (M.getMem (X.sp + 56#64) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)).toNat := by
    unfold Hole.stop at hc2; unfold Hole.Mem Hole.stop; rw [tD]; omega
  have h8 : (M.getMem (X.sp + 56#64) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)).toNat + 8 ≤ c.stop := by
    unfold Hole.stop at hc2 ⊢; rw [tD]; omega
  have hap : ∀ c' ∈ bB, Disj c c' := fun c' h => Disj.symm (own_apart hst.out.2.2 h (by rw [hcD]; simp))
  have hlt : (M.getMem (X.sp + 56#64) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)).toNat <
      X.env.stackLimit.toNat := by rw [tD]; have := X.env.layout; omega
  have hv : ((zp (bOf X k t) (vOf X k) 0 3 &&& 1229782938247303441#64 |||
      zp (bOf X k t) (vOf X k) 1 3 &&& 2459565876494606882#64 |||
      ((tm (bOf X k t) (vOf X k) 2 0 ^^^ tm (bOf X k t) (vOf X k) 2 1 ^^^
        (tm (bOf X k t) (vOf X k) 2 2 ^^^ tm (bOf X k t) (vOf X k) 2 3)) &&& 4919131752989213764#64 |||
      (cls (bOf X k t) 0 * cls (vOf X k) 3 ^^^ cls (bOf X k t) 1 * cls (vOf X k) 2 ^^^
        (cls (bOf X k t) 2 * cls (vOf X k) 1 ^^^ cls (bOf X k t) 3 * cls (vOf X k) 0)) &&& 9838263505978427528#64)) ^^^
      wv (bOf X k t) (vOf X k) <<< 1 ^^^ (wv (bOf X k t) (vOf X k) <<< 3 ^^^ wv (bOf X k t) (vOf X k) <<< 4)) ^^^
      wv (bOf X k t) (vOf X k) = (dblW X k)[t]'(by rw [dblW_length]; exact ht) := by
    rw [dbl_get X k t ht hk, baseMul_code, clmulLow_cls (bOf X k t) (vOf X k)]
    simp only [zp, tm, cls_0, cls_1, cls_2, cls_3, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, BitVec.xor_assoc,
      BitVec.or_assoc]
  rv_symTH hp stop [352, 776] with [hL]
  · fr_side htop hwin2 hcode
  · fr_side htop hwin2 hcode
  · rw [hd0, inWindow_iff, tD]; omega
  · rw [hd0, tD]; omega
  · rw [hd0]; refine (WindowsH.after hwin2 hcode).noCodeAt ?_ (by decide)
    rw [inWindow_iff, tD]; omega
  · fr_side htop hwin2 hcode
  · fr_side htop hwin2 hcode
  all_goals simp only [hd0, hf8, mb0, mb8, mc0, mc8, p100, p108, p110, e58, p58] at hc ⊢
  all_goals obtain ⟨hLF, hPS, hHp⟩ := hst.out
  · -- product `t + 1`
    have ht1 : t + 1 < 2 ^ k := by
      have : t + 1 ≠ 2 ^ k := fun h => hc (by
        rw [← h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8]; omega)
      omega
    refine k2 _ _ ⟨lf_store hE hsl hLF hHp hcm hm h8 hap (by rw [Tactic.rf_get_x2]), ps_store hsl hPS ht
      (by simp only [Ctx.at_]; exact hlt) hv, ht1, ?_, ?_, by rw [Tactic.rf_get_x8], by rw [Tactic.rf_get_x9],
      by rw [Tactic.rf_get_x23], by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x29],
      hp_store hHp hcm hm (by omega)⟩
    · rw [Tactic.rf_get_x7, sm_heap hsl hlt (by omega)]; apply BitVec.eq_of_toNat_eq
      simp only [Ctx.at_, BitVec.toNat_add, BitVec.toNat_ofNat, kb8]; omega
    · rw [Tactic.rf_get_x26, sm_heap hsl hlt (by omega)]; apply BitVec.eq_of_toNat_eq
      simp only [Ctx.at_, BitVec.toNat_add, BitVec.toNat_ofNat, kb8]; omega
  · -- the products done
    have heq : t + 1 = 2 ^ k := by
      have := congrArg BitVec.toNat hc
      rw [add_toNat (by rw [tD]; omega), tD, kb8, add_toNat (by omega)] at this
      omega
    refine k4 _ _ ⟨lf_store hE hsl hLF hHp hcm hm h8 hap (by rw [Tactic.rf_get_x2]), ?_, by rw [Tactic.rf_get_x27],
      hp_store hHp hcm hm (by omega)⟩
    have := ps_store hsl hPS ht (by simp only [Ctx.at_]; exact hlt) hv
    rwa [heq] at this

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p4_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p4_proof
