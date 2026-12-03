/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Loops

  **The passes** (labels 38 to 51): the inner loop's cursors moved on (label 47); after the last index the pass over `s`
  is done (`stIn_all`), on to the pass over `s - 1` (label 39, `I39`) or, after the pass over `0`, out to label 58
  (`I58`). The outer loop's head (label 39) starts the pass over `k` at index `0` (`I52`, `shl_eq`).

  ## Main results

  * `step47`, `inner`, `step39`, `outer`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Inner

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF stIn init big stIn_all shl_eq)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 47 to 51, and 38**: the cursors moved on, back to label 52, or the pass done. -/
theorem step47 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P s k : Nat}
    (hAr : Ar env live regs m0 ws)
    (hnext : ∀ k', k = k' + 1 → ∀ R M, I52 env top live τ regs m0 ws P s k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩)
    (h78 : ∀ R M, 0 < s → I39 env top live τ regs m0 ws P (s - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h116 : ∀ R M, I58 env top live τ regs m0 ws P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I47 env top live τ regs m0 ws P s k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hlt := hAr.lt
  have hsm := hAr.small
  obtain ⟨hB, hS, hs, h14, h15, h12, h11, j, hjk, h10, h5, h16, h17, hZ, h13⟩ := hI
  obtain ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩ := hS
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hA8 := le_alignSize (8 * ws.length)
  have hbig := big_lt ws
  have hR := And.intro h5 (And.intro h16 (And.intro h17 (And.intro h10 h14)))
  rv_introT hR
  rv_symTH hp stop [104, 78, 116] with [hL]
  · -- the pass over `s` done
    have hjl : j + 1 = ws.length := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp at this; omega
    have e : stIn ws s (j + 1) = stF ws s := by rw [hjl]; exact stIn_all ws hs
    clear hc
    rv_symTH hp stop [78, 116] with [hL]
    · have hs0 : s = 0 := by
        have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
      subst hs0
      exact h116 _ _ ⟨by omega, hB, ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩, by rw [← e]; exact hZ,
        by rw [← e]; exact h13⟩
    · have hs0 : s ≠ 0 := by rintro rfl; exact hc rfl
      have e' : stF ws (s - 1 + 1) = stF ws s := by rw [Nat.sub_add_cancel (by omega)]
      refine h78 _ _ (by omega) ⟨by omega, hB, ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩,
        h12.trans (ofNat_sub_one (by omega) (by omega)), h11, by omega, by rw [e', ← e]; exact hZ,
        by rw [e', ← e]; exact h13⟩
  · -- back to label 52
    rw [ofNat_sub8 (by omega) (by omega)] at hc
    have hk0 : k ≠ 0 := fun h0 => hc (by rw [show 8 * (ws.length - j) - 8 = 0 by omega])
    refine hnext (k - 1) (by omega) _ _ ⟨hB, ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩, hs,
      rfl, h15, h12, h11,
      j + 1, by omega, BitVec.ofNat_add_ofNat .., ?_, ?_, BitVec.ofNat_add_ofNat .., hZ, h13⟩
    · simp only [Tactic.rf]
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat (n := 64) (8 * j) 8, Nat.mul_succ]
    · simp only [Tactic.rf]
      rw [ofNat_sub8 (by omega) (by omega)]
      congr 1; omega

/-- **The inner loop**: the pass over `s` from label 52 with `k + 1` indices left, out of it. -/
theorem inner (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P s : Nat}
    (h2r : regs .x2 = top) (hAr : Ar env live regs m0 ws)
    (h78 : ∀ R M, 0 < s → I39 env top live τ regs m0 ws P (s - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h116 : ∀ R M, I58 env top live τ regs m0 ws P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, I52 env top live τ regs m0 ws P s k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩
  | 0, R, M, hI => step52 F h2r hAr (step47 F hAr (fun _ h => absurd h (by omega)) h78 h116) R M hI
  | k + 1, R, M, hI => step52 F h2r hAr (step47 F hAr (fun k' h R' M' hI' => by
      obtain rfl : k = k' := by omega
      exact inner F h2r hAr h78 h116 k R' M' hI') h78 h116) R M hI

set_option rv_sym.heap true in
/-- **Label 39 to 46**: the pass over `k` started at index `0`. -/
theorem step39 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P k : Nat}
    (h2r : regs .x2 = top) (hAr : Ar env live regs m0 ws)
    (h78 : ∀ R M, 0 < k → I39 env top live τ regs m0 ws P (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h116 : ∀ R M, I58 env top live τ regs m0 ws P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I39 env top live τ regs m0 ws P k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx12 := hAr.x12
  have hbig := big_lt ws
  obtain ⟨hn, hB, hS, h12, h11, hk, hZ, h13⟩ := hI
  obtain ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩ := hS
  have hR := And.intro h12 (And.intro h11 (And.intro h20 (And.intro h18 h19)))
  rv_introT hR
  rv_symTH hp stop [104] with [hL]
  refine inner F h2r hAr h78 h116 (ws.length - 1) _ _ ⟨hB, ⟨h2, h8, h9, rfl, rfl, rfl, hsv, hkeep, hF, hSt,
    hcode, hH⟩, hk,
    rfl, ?_, rfl, rfl, 0, by omega, rfl, ?_, ?_, ?_, hZ, h13⟩
  all_goals simp only [Tactic.rf]
  · rw [shl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  · simp
  · rw [hx12]; rfl
  · rfl

/-- **The outer loop**: the passes from `k` down to `0`, from label 39 out to label 58. -/
theorem outer (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P : Nat}
    (h2r : regs .x2 = top) (hAr : Ar env live regs m0 ws)
    (h116 : ∀ R M, I58 env top live τ regs m0 ws P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, I39 env top live τ regs m0 ws P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩
  | 0, R, M, hI => step39 F h2r hAr (fun _ _ h => absurd h (by omega)) h116 R M hI
  | k + 1, R, M, hI => step39 F h2r hAr (fun R' M' _ hI' => outer F h2r hAr h116 k R' M' hI') h116 R M hI

end Rv64mc.ProofF.Multilinear.StackOffsets
