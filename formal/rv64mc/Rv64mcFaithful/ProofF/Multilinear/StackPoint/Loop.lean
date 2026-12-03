/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.Loop

  **The selector loop** (labels 55 to 62): coordinate `k`, bit `k` of `index >> variables` as an `E` (`bit_limbs`),
  written at `P + 16 k` (`bufAt_push2`), back to label 55 (`I55` at `k + 1`) or, after the last, out to label 63 with
  the whole selector point in the block (`I63b`).

  ## Main results

  * `step55`, `loop55`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Cut

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Multilinear.EqAbove (sel sel_succ sel_len bit_limbs bufAt_push2)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **One pass** (label 55): back to its head with one more coordinate written, or out to label 63. -/
theorem step55 (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {stackLog P k : Nat} (h2r : regs .x2 = top)
    (ih : ∀ R' M', I55 env L top live τ pl stackLog regs m0 P (k + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R', M'⟩)
    (h63 : ∀ R M, I63b env L top live τ pl stackLog regs m0 P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I55 env L top live τ pl stackLog regs m0 P k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨hk, hd, hB, hH, hS, h8, h18, h20, h10, h12, h13, h11, h15, h14, hbuf⟩ := hI
  obtain ⟨h2, h19, h21, h9, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hWM : WindowsH env top M := hW.after hcode
  have hA16 := le_alignSize (16 * (stackLog - pl.variableCount))
  have ew1 : (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64).toNat = P + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  have ew2 : (BitVec.ofNat 64 (P + 16 * k + 8)).toNat = P + 16 * k + 8 := by
    rw [BitVec.toNat_ofNat]; omega
  have hwin1 : inWindow (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64) 8 = true :=
    inWindow_iff.2 (.inl ⟨by rw [ew1]; omega, by rw [ew1]; omega⟩)
  have hwin2 : inWindow (BitVec.ofNat 64 (P + 16 * k + 8)) 8 = true :=
    inWindow_iff.2 (.inl ⟨by rw [ew2]; omega, by rw [ew2]; omega⟩)
  have hR := And.intro h2 (And.intro h18 (And.intro h11 (And.intro h15 h14)))
  rv_introT hR
  rv_symTH hp stop [110, 126] with [hL]
  all_goals
    have hFr : FrameW (LocW env top P (alignSize (16 * (stackLog - pl.variableCount)))) M
        ((M.setMem (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64)
          (pl.index >>> (pl.variableCount % 64) >>> (BitVec.ofNat 64 k &&& 63#64).toNat &&& 1#64)).setMem
          (BitVec.ofNat 64 (P + 16 * k + 8)) 0#64) :=
      ((FrameW.refl _ M).setMem (.inr ⟨by rw [ew1]; omega, by rw [ew1]; omega⟩)).setMem
        (.inr ⟨by rw [ew2]; omega, by rw [ew2]; omega⟩)
    have hb : BufAt ((M.setMem (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64)
          (pl.index >>> (pl.variableCount % 64) >>> (BitVec.ofNat 64 k &&& 63#64).toNat &&& 1#64)).setMem
          (BitVec.ofNat 64 (P + 16 * k + 8)) 0#64) P (sel (pl.index >>> (pl.variableCount % 64)) (k + 1)) := by
      rw [sel_succ]
      have := bufAt_push2 hbuf (e := Model.limbs (Model.bitE (pl.index >>> (pl.variableCount % 64)) k))
        (by rw [sel_len]; omega) (by rw [sel_len, ew1]) (by rw [sel_len, ew2])
      rw [bit_limbs] at this ⊢
      exact this
    have hSt' : env.Static ((M.setMem (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64)
          (pl.index >>> (pl.variableCount % 64) >>> (BitVec.ofNat 64 k &&& 63#64).toNat &&& 1#64)).setMem
          (BitVec.ofNat 64 (P + 16 * k + 8)) 0#64) :=
      EnvH.static_setMem (EnvH.static_setMem hSt (by rw [ew1]; omega)) (by rw [ew2]; omega)
    have hK := fun (R' : Reg → Word) => St.keep (R' := R') hS hB hH (by omega) h2r hFr (fun _ h => h)
      (by simp only [MachineState.code_setMem]) hSt'
  · have hk1 : k + 1 < stackLog - pl.variableCount := by
      have : stackLog - pl.variableCount ≠ k + 1 := fun h =>
        hc (by rw [h]; exact BitVec.eq_of_toNat_eq (by simp))
      omega
    refine ih _ _ ⟨hk1, hd, hB, (hK R h2 h19 h21 h9 hsv).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb⟩
    · refine (hK _ ?_ ?_ ?_ ?_ ?_).1
      · rfl
      · exact h19
      · exact h21
      · exact h9
      · exact hsv
    · exact h8
    · rfl
    · exact h20
    · exact h10
    · exact h12
    · exact h13
    · rfl
    · simp only [Tactic.rf]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp)
    · simp only [Tactic.rf]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, ew2, BitVec.toNat_ofNat]; simp; omega)
  · have hk1 : stackLog - pl.variableCount = k + 1 := by
      have := congrArg BitVec.toNat hc; simp at this; omega
    rw [← hk1] at hb
    refine h63 _ _ ⟨by omega, hd, hB, (hK R h2 h19 h21 h9 hsv).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb⟩
    · refine (hK _ ?_ ?_ ?_ ?_ ?_).1
      · rfl
      · exact h19
      · exact h21
      · exact h9
      · exact hsv
    · exact h8
    · rfl
    · exact h20
    · exact h10
    · exact h12
    · exact h13

/-- **The loop**: from label 55 with `n + 1` coordinates left, out to label 63. -/
theorem loop55 (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {stackLog P : Nat} (h2r : regs .x2 = top)
    (h63 : ∀ R M, I63b env L top live τ pl stackLog regs m0 P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ n k R M, k + n + 1 = stackLog - pl.variableCount → I55 env L top live τ pl stackLog regs m0 P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩
  | 0, _, R, M, hk, hI => step55 F h2r (fun _ _ h => absurd h.1 (by omega)) h63 R M hI
  | n + 1, k, R, M, hk, hI =>
    step55 F h2r (fun R' M' h => loop55 F h2r h63 n (k + 1) R' M' (by omega) h) h63 R M hI

end Rv64mc.ProofF.Multilinear.StackPoint
