/-
  Rv64mc.Proof.Whir.RingCoefficientsW.Outer

  `RingCoefficientsT.outer` with values: each pass reads `f_p` and `reserve`s `g.len` more coefficients. Where the
  buffer has the room it stays and the frame keeps it; where it grows, `Grown` copies its bytes to the new block
  (`EBufW.of_copy`), allocated after the powers' block, so `Sep` still holds (`coefs_reserve`, `sep_reserve`). Then
  the products' loop with `f_p`'s limbs in `x20`, `x21`, or for an empty `g` the next pass or the exit, the
  coefficients unchanged.

  ## Main results

  * `coefs_reserve`, `sep_reserve`, `outerW`
-/

import Rv64mc.Proof.Whir.RingCoefficientsW.Prods
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.RingCoefficientsT (OInv MInv FInv FinInv Mem CV PW res_ok hdr)
open Rv64mc.Proof.Whir.RingTargetW (elist_call)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The header's pointer and capacity words, as `Grown` names them. -/
theorem grown_at (top : Word) :
    rvCapAt (top + 18446744073709551488#64) = top + 18446744073709551488#64 ∧
      rvPtrAt (top + 18446744073709551488#64) = top + 18446744073709551496#64 :=
  ⟨Runtime.GrowOne.rvCapAt_eq _, by rw [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc]; rfl⟩

/-- **The coefficients across `reserve`**: kept where the pointer stays (the callee writes only the header, in the
    stack), copied where the buffer grew. -/
theorem coefs_reserve {env : Env} {m M m1 : MachineState} {top t : Word} {out : Word → Prop} {need : Nat}
    {cs : List (Word × Word)} (hco : EListAt M (cptr top M) cs)
    (hcl : cs.length ≤ (M.getMem (top + 18446744073709551488#64)).toNat) (hB : CV env m top M)
    (hB1 : CV env m top m1) (hf : env.Frame t out M m1) (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hnx1 : (env.next m1).toNat ≤ 2 ^ 32)
    (hcase : cptr top m1 = cptr top M ∨ Grown env M m1 (top + 18446744073709551488#64) need 16) :
    EListAt m1 (cptr top m1) cs := by
  have hlay := env.layout
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hB
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hB1
  rcases hcase with he | hg
  · rw [he]
    have h5 : (cptr top M).toNat + 16 * (M.getMem (top + 18446744073709551488#64)).toNat ≤
      (env.next M).toNat := hb5
    refine hco.keep (hf.keeps_live hnx ?_ fun b hb ho => ?_)
    · unfold Env.Live; simp only [Layouts.E.byteSize]; omega
    · have := hout b ho; unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; unfold cptr at hb; omega
  · obtain ⟨-, -, hcp⟩ := hg
    rw [(grown_at top).1, (grown_at top).2] at hcp
    have h5 : (cptr top m1).toNat + 16 * (m1.getMem (top + 18446744073709551488#64)).toNat ≤
      (env.next m1).toNat := c5
    refine Runtime.EBufW.of_copy hco c6 hb6 (by omega) fun k hk => hcp k ?_
    have := hco.1; simp only [Layouts.E.byteSize] at this; omega

/-- **A live buffer across a callee writing only into the stack.** -/
theorem elist_frame {env : Env} {M M' : MachineState} {a t : Word} {out : Word → Prop} {es : List (Word × Word)}
    (h : EListAt M a es) (hf : env.Frame t out M M') (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hl : es.length = 0 ∨ a.toNat + 16 * es.length ≤ (env.next M).toNat) : EListAt M' a es := by
  have hlay := env.layout
  rcases hl with h0 | hl
  · exact ⟨h.1, fun k hk => absurd hk (by omega)⟩
  refine h.keep (hf.keeps_live hnx (by unfold Env.Live; simpa [Layouts.E.byteSize] using hl) fun b hb ho => ?_)
  have := hout b ho; unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; omega

/-- **`Sep` across `reserve`**: unchanged where the buffer stays, and a grown buffer is allocated after the powers'
    block. -/
theorem sep_reserve {env : Env} {M m1 : MachineState} {top q : Word} {n need : Nat} (hS : Sep top n q M)
    (hq : n = 0 ∨ q.toNat + 16 * n ≤ (env.next M).toNat)
    (hcase : (cptr top m1 = cptr top M ∧ m1.getMem (top + 18446744073709551488#64) =
        M.getMem (top + 18446744073709551488#64)) ∨ Grown env M m1 (top + 18446744073709551488#64) need 16) :
    Sep top n q m1 := by
  rcases hcase with ⟨h1, h2⟩ | hg
  · unfold Sep; rw [h1, h2]; exact hS
  · rcases hq with h0 | hq
    · exact .inl h0
    obtain ⟨-, ⟨hfr, -⟩, -⟩ := hg
    rw [(grown_at top).2] at hfr
    exact .inr (.inr (by unfold cptr; omega))

-- Raised: `RingCoefficientsT.outer`'s run with the values' bookkeeping added exceeds the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The passes with values**, from their head: `f_p` read, `g.len` more coefficients `reserve`d, then the products'
    loop, or for an empty `g` the next pass or the exit. -/
theorem outerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 144 + needR ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} (hn16 : 16 * (regs .x13).toNat < 2 ^ 32) (hwf : InWin env (regs .x11) 128)
    (haf : (regs .x11).toNat % 8 = 0) {f g : List E} (hfl : f.length = 8) (hgn : g.length = (regs .x13).toNat)
    (hfm : (regs .x11).toNat + 128 ≤ (env.next m).toNat)
    (hgm : (regs .x12).toNat + 16 * (regs .x13).toNat ≤ (env.next m).toNat)
    (hfin : ∀ R M, FinInvW env ret top regs m f g R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩)
    (hin : ∀ k, (∀ R M, 2 ≤ k → OInvW env ret top regs m f g q (k - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, MInvW env ret top regs m f g q k j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInvW env ret top regs m f g q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvW env ret top regs m f g q) fun k R M hIW ih => ?_
  obtain ⟨hI, hIn, hS, hco, hpw⟩ := hIW
  have hlay := env.layout
  obtain ⟨-, -, -, -, h22, h23, h25, -, hk1, hk8, h480, h504, hP, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := id hB
  have hnM := hM.1.2.1
  have hnx := hM.next_le
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hwl := hwf.lt
  obtain ⟨bc, bp, -, -, -⟩ := hdr top M
  -- `f_p` read, hidden from the executor
  have hfa : (regs .x11 + R .x22).toNat = (regs .x11).toNat + 16 * (8 - k) := by
    rw [BitVec.toNat_add, h22]; omega
  have hf0 : M.getMem (regs .x11 + R .x22) = (Model.limbs (f.getD (8 - k) 0)).1 := by
    rw [Runtime.EBufW.get0 hIn.1 (k := 8 - k) (by rw [List.length_map]; omega) hfa, List.getElem_map,
      List.getD_eq_getElem]
  have hf1 : M.getMem (regs .x11 + R .x22 + 8#64) = (Model.limbs (f.getD (8 - k) 0)).2 := by
    rw [Runtime.EBufW.get1 hIn.1 (k := 8 - k) (by rw [List.length_map]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega), List.getElem_map, List.getD_eq_getElem]
  have hcl0 : ((cacc f g (8 - k)).1.map Model.limbs).length = (8 - k) * (regs .x13).toNat := by
    rw [List.length_map, length_cacc1 f g _ (by omega), hgn]
  have hpl : ((cacc f g (8 - k)).2.map Model.limbs).length = (regs .x13).toNat := by
    rw [List.length_map, length_cacc2, hgn]
  have hX : True → _ := fun _ => And.intro hIn (And.intro hS (And.intro hco (And.intro hpw (And.intro hf0 hf1))))
  clear hIn hS hco hpw hf0 hf1
  rv_introT hI
  have hd0 := hwf.dword hW haf hfa (by omega) (by omega)
  have hd8 := hwf.dword_add (k := 8) hW haf hfa (by omega) (by omega)
  rv_symT hp stop [96, 126, 172] through [92] with [hL, hlim] using [hres]
  -- `reserve`'s precondition
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  · rw [bc, bp]; exact .inr (by unfold Env.Live; omega)
  · rw [bc]; exact hb2
  · rw [bc, bp]; exact .inr ⟨hb4, by unfold Env.Live; omega, hb6⟩
  · rw [bc]; exact hb2
  all_goals
    obtain ⟨hM1, hB1, hP1, hroom, g504, rd1⟩ := res_ok (n := (regs .x13).toNat) hlim hM hB hP hret1_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep1_1 hret1_25 hret1_15 hret1_16 hret1_17 hret1_18 hret1_22 hret1_23
    have r : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → d ≤ 144 → d ≠ 128 → d ≠ 120 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c d hc' hd h1 h2 => by
      have e : (top + c).toNat = top.toNat - d := by rw [BitVec.toNat_add]; omega
      exact rd1 c (by omega) (by omega) (by omega)
    obtain ⟨hIn, hS, hco, hpw, -, -⟩ := hX trivial
    have hnx1 : (env.next m1).toNat ≤ 2 ^ 32 := by have := hM1.1.2.1; have := hW.heapEnd_le; omega
    have hout : ∀ b, b = top + 18446744073709551488#64 ∨ b = top + 18446744073709551496#64 →
        env.stackLimit.toNat ≤ b.toNat := fun b hb => by rcases hb with rfl | rfl <;> tn
    have hcase : (cptr top m1 = cptr top M ∧ m1.getMem (top + 18446744073709551488#64) =
        M.getMem (top + 18446744073709551488#64)) ∨ Grown env M m1 (top + 18446744073709551488#64)
          ((vecLen M (top + 18446744073709551488#64)).toNat + (regs .x13).toNat) 16 := by
      by_cases hr : (regs .x13).toNat ≤ (vecCap M (top + 18446744073709551488#64)).toNat -
          (vecLen M (top + 18446744073709551488#64)).toNat
      · obtain ⟨c1, p1⟩ := hret1_17 hr
        obtain ⟨-, -, bC, bP, -⟩ := hdr top m1
        obtain ⟨-, -, bC', bP', -⟩ := hdr top M
        rw [bC, bC'] at c1; rw [bP, bP'] at p1
        exact .inl ⟨p1, c1⟩
      · exact .inr (hret1_18 hr)
    have hF1 : env.Frame (top + 18446744073709551472#64) (fun b => env.stackLimit.toNat ≤ b.toNat) M m1 :=
      hret1_14.mono_out fun b hb => hout b (by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at hb
        exact hb)
    have hco1 := coefs_reserve hco (by rw [hcl0]; omega) hB hB1 hF1 (fun _ h => h) hnM hnx1
      (hcase.imp_left And.left)
    have hpw1 := elist_frame hpw hF1 (fun _ h => h) hnM (by
      rw [hpl]; rcases hP with h | h
      · exact .inl h
      · exact .inr (by omega))
    have hIn1 : Ins regs f g m1 :=
      ⟨elist_frame hIn.1 hF1 (fun _ h => h) hnM (.inr (by rw [List.length_map, hfl]; omega)),
      elist_frame hIn.2 hF1 (fun _ h => h) hnM (.inr (by rw [List.length_map, hgn]; omega))⟩
    have hS1 := sep_reserve hS (by rcases hP with h | h; exact .inl h; exact .inr (by omega)) hcase
    clear hcase
  -- `g` empty, the last pass: the exit
  · have h := congrArg BitVec.toNat hc
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat] at h
    have hn0 : (regs .x13).toNat = 0 := by rw [hc_1]; rfl
    have hk : k = 1 := by omega
    subst hk
    refine hfin _ _ ⟨⟨rfl, ?_, ?_, hM1, hB1⟩, ?_⟩
    · rw [r _ 136 rfl (by omega) (by omega) (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega) (by omega) (by omega), h504, hn0]
    · rw [coeffs_eq g hfl, cacc_nil_succ (t := 7) (by omega) (by omega)]; exact hco1
  -- `g` empty: the next pass
  · have hn0 : (regs .x13).toNat = 0 := by rw [hc_1]; rfl
    have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat]; omega))
    have h9k : 8 - (k - 1) = 8 - k + 1 := by omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, ?_, h23, h25, rfl, by omega, by omega, ?_, ?_, hP1, hM1,
      hB1⟩, hIn1, hS1, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [r _ 136 rfl (by omega) (by omega) (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega) (by omega) (by omega), h504, hn0, Nat.mul_zero, Nat.mul_zero]
    · rw [h9k, cacc_nil_succ (by omega) (by omega)]; exact hco1
    · rw [List.eq_nil_of_length_eq_zero (by rw [length_cacc2]; omega : (cacc f g (8 - (k - 1))).2.length = 0)]
      exact Runtime.EBufW.nil q.isLt
  -- the products' loop
  · have hn0 : (regs .x13).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.resolve_left hn0
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := id hB1
    obtain ⟨-, -, -, -, hf0, hf1⟩ := hX trivial
    have e9 : (9 - k) * (regs .x13).toNat = (8 - k) * (regs .x13).toNat + (regs .x13).toNat := by
      rw [show 9 - k = (8 - k) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hl : (m1.getMem (top + 18446744073709551504#64)).toNat = (8 - k) * (regs .x13).toNat := by rw [g504, h504]
    have hs4 := RingCoefficientsT.shl4 (x := m1.getMem (top + 18446744073709551504#64)) (by omega)
    refine hin k (fun R' M' h2 h' => ih (k - 1) R' M' (by omega) h') (regs .x13).toNat _ _ ⟨⟨⟨rfl, rfl, rfl, rfl,
      h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP1, hM1, hB1⟩, ?_, by omega, Nat.le_refl _, ?_, ?_, ?_⟩, hIn1, hS1,
      ?_, ?_, ?_, hpw1⟩
    all_goals try simp only [Tactic.rf]
    · rw [r _ 136 rfl (by omega) (by omega) (by omega)]; exact h480
    · rw [g504]; exact h504
    · rw [BitVec.toNat_add, hl]; omega
    · rw [toNat_add_ofNat (by omega)]
    · rw [toNat_add_ofNat (by rw [BitVec.toNat_add, hs4]; omega), BitVec.toNat_add, hs4]; omega
    · omega
    · exact hf0
    · exact hf1
    · rw [Nat.sub_self, prodsPart_zero]; exact hco1

end Rv64mc.Proof.Whir.RingCoefficientsW
