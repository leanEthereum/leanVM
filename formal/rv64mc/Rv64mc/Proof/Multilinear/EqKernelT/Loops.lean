/-
  Rv64mc.Proof.Multilinear.EqKernelT.Loops

  `eq_kernel`'s two loops (`Proof/Multilinear/EqKernelT`). `inner` (instruction 60, `Total.loop` with the pairs left):
  `Scaler::mul` of the low element (`ScalerMulSafeT.safeT`, the scaler `ScalerOk` at the stack pointer), its result
  stored at the high element and added into the low one, both in the buffer since `2 h ≤ N`; after the last pair the
  next coordinate. `outer` (instruction 40, `Total.loop` with the coordinates left): the checks `2 << i ≤ N` and
  `i ≠ 63` (else `slice_index_fail`, `panic_fmt`), `Scaler::new` into the stack pointer's slot (`ScalerNewT.safeT`,
  whose post gives `ScalerOk`), then `inner` from all `2^i` pairs. `i` stays below `59`, since `2^(i + 1) ≤ N` and
  `16 N < 2^63`, so every shift is exact (`shl_toNat`, `half_bytes`) and the path for `i > 59` is refuted.

  ## Main results

  * `FrmS.store`, `pass_mem`, `half_bytes`, `inner`, `outer`
-/

import Rv64mc.Proof.Multilinear.EqKernelT.Parts

namespace Rv64mc.Proof.Multilinear.EqKernelT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.ScalerMulSafeT (ScalerOk)
open Rv64mc.Gen.Verifier.Multilinear.EqKernel (Link tmpl)

set_option hygiene false in
/-- A word `x + c` as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`Frm` and the scaler across a store into the buffer.** -/
theorem FrmS.store {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {N q a : Word}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (h : Frm env ret top regs m N q M ∧ ScalerOk env M (top + 18446744073709551488#64))
    (hlo : q.toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ q.toNat + 16 * N.toNat) (v : Word) :
    Frm env ret top regs m N q (M.setMem a v) ∧ ScalerOk env (M.setMem a v) (top + 18446744073709551488#64) := by
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  obtain ⟨hF, rd⟩ := Frm.store hlim ho h.1 hlo hhi v
  have hlay := env.layout
  have hnM := h.1.1.1.2.1
  have h5 := h.1.2.2.2.2.2.2.2.2.1
  have hn : env.next (M.setMem a v) = env.next M := Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  exact ⟨hF, h.2.keep (by omega) (by rw [hn]) fun b hb _ => rd b (by omega)⟩

/-- **One pass of the inner loop's memory**: `Scaler::mul` (`m1`), then the high element's and the low element's
    two words stored into the buffer; `Frm` and the scaler kept. -/
theorem pass_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m M m1 : MachineState} {N q x18 x26 : Word}
    {h j : Nat} (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (hF : Frm env ret top regs m N q M) (hS : ScalerOk env M (top + 18446744073709551488#64))
    (hf : env.Frame (top + 18446744073709551488#64) (fun _ => False) M m1)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → m1.getMem a = M.getMem a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (hs : env.Static m1)
    (h18 : x18.toNat + 16 * j = q.toNat + 8 + 16 * h) (h26 : x26.toNat + 16 * j = q.toNat + 8 + 32 * h)
    (hj1 : 1 ≤ j) (hjh : j ≤ h) (h2h : 2 * h ≤ N.toNat) (v1 v2 v3 v4 : Word) :
    Frm env ret top regs m N q ((((m1.setMem (x26 + 18446744073709551608#64) v1).setMem x26 v2).setMem
      (x18 + 18446744073709551608#64) v3).setMem x18 v4) ∧
    ScalerOk env ((((m1.setMem (x26 + 18446744073709551608#64) v1).setMem x26 v2).setMem
      (x18 + 18446744073709551608#64) v3).setMem x18 v4) (top + 18446744073709551488#64) := by
  obtain ⟨hF1, hS1⟩ := Frm.mul hlim ho hF hS hf hk hk2 hc hs
  have e26 : (x26 + 18446744073709551608#64).toNat = x26.toNat - 8 := by tn
  have e18 : (x18 + 18446744073709551608#64).toNat = x18.toNat - 8 := by tn
  exact FrmS.store hlim ho (FrmS.store hlim ho (FrmS.store hlim ho (FrmS.store hlim ho ⟨hF1, hS1⟩
    (by omega) (by omega) v1) (by omega) (by omega) v2) (by omega) (by omega) v3) (by omega) (by omega) v4

set_option rv_sym.heap true in
/-- **The inner loop**, from its head: one pair; back to the head, or on to the next coordinate (`OInv`, one fewer)
    or the exit. -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 128 + needM ≤ need) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat) {N q : Word} {k : Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hout : ∀ R M, 2 ≤ k → OInv env ret top regs m N q (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FInv env ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInv env ret top regs m N q k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInv env ret top regs m N q k) fun j R M hI ih => ?_
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, h19, h19l, h8, h20, hk1, h18, h26, h27, hj1, hjh, h2h, hS, hF⟩ := id hI
  obtain ⟨hM, hV, hl, hq, hN1, hN2, hq1, hq2, hq3, hq4⟩ := id hF
  have hhe := hW.heapEnd_le
  have hnx := hM.1.2.1
  rv_introT hI
  rv_symT hp stop [120, 80, 154] through [74] with [hL, hlim] using [hmul]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hS
  all_goals
    obtain ⟨hF2, hS2⟩ := pass_mem hlim ho hF hS hret1_14 keep1_1 keep1_2 hret1_16 hret1_15 h18 h26 hj1 hjh h2h
      (r1 .x10) (r1 .x11) (M.getMem (R .x18 + 18446744073709551608#64) ^^^ r1 .x10) (M.getMem (R .x18) ^^^ r1 .x11)
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h19, h19l, h8, h20, hk1, ?_, ?_, h27,
      ?_, ?_, h2h, hS2, hF2⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rw [toNat_add_ofNat (by omega)]
    all_goals omega
  -- the exit
  · exact hfin _ _ ⟨rfl, hF2⟩
  -- the next coordinate
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine hout _ _ hk2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, h20, by omega, hF2⟩
    all_goals simp only [Tactic.rf]
    all_goals rw [toNat_add_ofNat (by omega)]
    all_goals try rw [toNat_add_ofNat (by omega)]
    all_goals omega

/-- The low half's length in bytes as the code computes it from `W = 16 << i` (`max(W >> 4, 1) << 4`), `W = 16 h`,
    `h` at least `1`. -/
theorem half_bytes {W : Word} {h : Nat} (hW : W.toNat = 16 * h) (h1 : 1 ≤ h) (hh : 16 * h < 2 ^ 63) :
    (((W >>> 4) + BinOp.ult.eval (W >>> 4) 1#64) <<< 4).toNat = 16 * h := by
  have e4 : (W >>> 4).toNat = h := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hW]; omega
  have hu : BinOp.ult.eval (W >>> 4) 1#64 = 0#64 := by
    simp only [BinOp.eval, BitVec.ult, e4]; simp; omega
  rw [hu, BitVec.add_zero, BitVec.toNat_shiftLeft, e4, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **The outer loop**, from its head: the checks, `Scaler::new`, then the inner loop; one coordinate fewer left after
    each. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needM needS needP : Nat} (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need)
    (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnew : ScalerNewT.safeT env p L.new.idx needN) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (hpt : InWin env (regs .x11) (16 * (regs .x12).toNat) ∧ (regs .x11).toNat % 8 = 0) {N q : Word}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hfin : ∀ R M, FInv env ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInv env ret top regs m N q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInv env ret top regs m N q) fun k R M hI ih => ?_
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, h19, h19l, h8, h20, hk1, hF⟩ := id hI
  obtain ⟨hM, hV, hl, hq, hN1, hN2, hq1, hq2, hq3, hq4⟩ := id hF
  obtain ⟨hpw, hpa⟩ := hpt
  have hhe := hW.heapEnd_le
  have hnx := hM.1.2.1
  have hpos : 1 ≤ 2 ^ (R .x19).toNat := Nat.one_le_two_pow
  have hp59 : 2 ^ (R .x19).toNat < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) h19l
  have hs1 : (1#64 <<< (R .x19 &&& 63#64).toNat).toNat = 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hs2 : (2#64 <<< (R .x19 &&& 63#64).toNat).toNat = 2 * 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hs16 : (16#64 <<< (R .x19 &&& 63#64).toNat).toNat = 16 * 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  rv_introT hI
  have hin := inner env p i L hp hL hnM hmul hstk hal hW ho hstop (k := k)
    (fun R M hk2 h => ih (k - 1) R M (by omega) h) hfin
  rv_symT hp stop [120, 80, 154] through [74] with [hL, hlim] using [hnew, hsif, hpf]
  -- `i > 59`: refuted
  · exact absurd (BitVec.lt_def.1 hc_3) (by simp; omega)
  · exact absurd (BitVec.lt_def.1 hc_3) (by simp; omega)
  -- the inner loop's head
  have h2N := BitVec.le_def.1 hc_1
  rw [hs2] at h2N
  have hi1 : (R .x19).toNat + 1 < 59 := by
    have : 2 ^ ((R .x19).toNat + 1) < 2 ^ 59 := by rw [Nat.pow_succ]; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 this
  have hF3 := Frm.new hlim ho hF hret3_14 (fun a ha => by
    simpa only [Spec.Multilinear.Scaler.NewOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
    keep3_1 keep3_2 hret3_18 hret3_15
  have hS3 : ScalerOk env m3 (top + 18446744073709551488#64) := by
    by_cases hu : (1#64 <<< (R .x19 &&& 63#64).toNat).toNat ≤ 255
    · exact .inl (hret3_16 hu).1
    · have h17 := hret3_17 (by omega)
      simp only [Field.ScaledNewT.PostT, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h17
      exact .inr ⟨h17.1, h17.2.1⟩
  have hx11 := half_bytes hs16 hpos (by omega)
  refine hin (2 ^ (R .x19).toNat) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h19, hi1, h8, h20, hk1, ?_, ?_, ?_,
    hpos, Nat.le_refl _, h2N, hS3, hF3⟩
  all_goals simp only [Tactic.rf]
  · rw [toNat_add_ofNat (by omega)]
  · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), hs16]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_add, toNat_add_ofNat (by omega), hs16, hx11]; omega

end Rv64mc.Proof.Multilinear.EqKernelT
