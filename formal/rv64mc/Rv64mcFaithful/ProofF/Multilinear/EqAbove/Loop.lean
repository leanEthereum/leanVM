/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove.Loop

  **The selector loop** (labels 51 to 58): coordinate `k`, bit `k` of `index >> variables` as an `E` (`bit_limbs`),
  written at `P + 16 k` (`BufAt.push`), back to label 51 (`I51` at `k + 1`) or, after the last, out to label 59 with
  the whole selector point in the block (`I59b`).

  ## Main results

  * `step51`, `loop51`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Field.Powers (BufAt)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **One pass** (label 51): back to its head with one more coordinate written, or out to label 59. -/
theorem step51 (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {P k : Nat} (h2r : regs .x2 = top)
    (ih : ∀ R' M', I51 env L top live τ pl pt regs m0 P (k + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R', M'⟩)
    (h59 : ∀ R M, I59b env L top live τ pl pt regs m0 P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I51 env L top live τ pl pt regs m0 P k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨hk, hd, hB, hH, hS, h8, h20, h18, h11, h12, h10, h14, h13, hbuf⟩ := hI
  obtain ⟨h2, h9, h21, h19, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hWM : WindowsH env top M := hW.after hcode
  have hA16 := le_alignSize (16 * (pt.length - pl.variableCount))
  have ew1 : (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64).toNat = P + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  have ew2 : (BitVec.ofNat 64 (P + 16 * k + 8)).toNat = P + 16 * k + 8 := by
    rw [BitVec.toNat_ofNat]; omega
  have hwin1 : inWindow (BitVec.ofNat 64 (P + 16 * k + 8) + 0xfffffffffffffff8#64) 8 = true :=
    inWindow_iff.2 (.inl ⟨by rw [ew1]; omega, by rw [ew1]; omega⟩)
  have hwin2 : inWindow (BitVec.ofNat 64 (P + 16 * k + 8)) 8 = true :=
    inWindow_iff.2 (.inl ⟨by rw [ew2]; omega, by rw [ew2]; omega⟩)
  have hR := And.intro h2 (And.intro h8 (And.intro h10 (And.intro h14 h13)))
  rv_introT hR
  rv_symTH hp stop [102, 118] with [hL]
  · exact hwin1
  · exact WindowsH.noCodeAt_of_code hW hcode hwin1 (by decide)
  · exact hwin2
  · exact WindowsH.noCodeAt_of_code hW (by rw [MachineState.code_setMem, hcode]) hwin2 (by decide)
  all_goals
    have hFr : FrameW (LocW env top P (alignSize (16 * (pt.length - pl.variableCount)))) M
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
  · have hk1 : k + 1 < pt.length - pl.variableCount := by
      have : pt.length - pl.variableCount ≠ k + 1 := fun h => hc (by rw [h]; exact BitVec.eq_of_toNat_eq (by simp))
      omega
    refine ih _ _ ⟨hk1, hd, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hK R h2 h9 h21 h19 hsv).2
    · refine (hK _ ?_ ?_ ?_ ?_ ?_).1
      · rfl
      · exact h9
      · exact h21
      · exact h19
      · exact hsv
    · rfl
    · exact h20
    · exact h18
    · exact h11
    · exact h12
    · rfl
    · simp only [Tactic.rf]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp)
    · simp only [Tactic.rf]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, ew2, BitVec.toNat_ofNat]; simp; omega)
    · exact hb
  · have hk1 : pt.length - pl.variableCount = k + 1 := by
      have := congrArg BitVec.toNat hc; simp at this; omega
    rw [← hk1] at hb
    refine h59 _ _ ⟨by omega, hd, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hK R h2 h9 h21 h19 hsv).2
    · refine (hK _ ?_ ?_ ?_ ?_ ?_).1
      · rfl
      · exact h9
      · exact h21
      · exact h19
      · exact hsv
    · rfl
    · exact h20
    · exact h18
    · exact h11
    · exact h12
    · exact hb
/-- **The loop**: from label 51 with `n + 1` coordinates left, out to label 59. -/
theorem loop51 (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {P : Nat} (h2r : regs .x2 = top)
    (h59 : ∀ R M, I59b env L top live τ pl pt regs m0 P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ n k R M, k + n + 1 = pt.length - pl.variableCount → I51 env L top live τ pl pt regs m0 P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩
  | 0, _, R, M, hk, hI => step51 F h2r (fun _ _ h => absurd h.1 (by omega)) h59 R M hI
  | n + 1, k, R, M, hk, hI =>
    step51 F h2r (fun R' M' h => loop51 F h2r h59 n (k + 1) R' M' (by omega) h) h59 R M hI

end Rv64mc.ProofF.Multilinear.EqAbove
