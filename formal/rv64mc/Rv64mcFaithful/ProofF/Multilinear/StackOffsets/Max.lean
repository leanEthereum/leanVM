/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Max

  **The maximum's loop** (labels 124 to 129, and 36, 37): the running maximum of the sizes read (`max_take`), back
  to label 126 (`I126` at `j + 1`) or, after the last size, out to the outer loop's head (label 39, `I39` at the
  largest size, nothing placed: `stF_top`).

  ## Main results

  * `maxLoop`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF stIn init big max_take take_all stF_top)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The maximum's loop**, from label 126 with `k + 1` sizes left to read, out to label 39. -/
theorem maxLoop (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P : Nat}
    (hAr : Ar env live regs m0 ws)
    (h39 : ∀ R M, I39 env top live τ regs m0 ws P (big ws) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, j + k + 1 = ws.length ∧ I126 env top live τ regs m0 ws P j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 252, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hlt := hAr.lt
  refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
  obtain ⟨j, hjk, hj1, hjn, hB, hS, h10, h13, h11, h12, hZ⟩ := hI
  have hS' := hS
  obtain ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩ := hS'
  have hWM : WindowsH env top M := hW.after hcode
  obtain ⟨wj, aj⟩ := hAr.win j hjn
  have hv := St.sz hS hAr hjn
  have e10 : (regs .x11 + BitVec.ofNat 64 (8 * j) + 8#64) = regs .x11 + BitVec.ofNat 64 (8 * (j + 1)) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; simp; omega)
  have hmx : ((Proof.Multilinear.StackOffsetsW.ns ws).take (j + 1)).foldl max 0 =
      max (R .x12).toNat (ws[j]).toNat := by rw [max_take ws hjn, h12]
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h19 (And.intro h20 (And.intro h18
    (And.intro h10 h13))))))
  rv_introT hR
  rv_symTH hp stop [252, 72] with [hL]
  all_goals try with_reducible assumption
  all_goals first
    | have hn : (R .x12).toNat = ((Proof.Multilinear.StackOffsetsW.ns ws).take (j + 1)).foldl max 0 := by
        rw [hmx, Nat.max_eq_left (Nat.le_of_lt (by rw [← hv]; exact BitVec.lt_def.1 hc))]
      clear hc
    | have hn : (ws[j]).toNat = ((Proof.Multilinear.StackOffsetsW.ns ws).take (j + 1)).foldl max 0 := by
        rw [hmx, Nat.max_eq_right (by rw [← hv]; exact BitVec.le_def.1 hc)]
      clear hc
  all_goals rv_symTH hp stop [252, 72] with [hL]
  all_goals try
    have hlt : j + 1 < ws.length := by
      have : j + 1 ≠ ws.length := fun h => hc (by rw [e10, h])
      omega
    refine ih (k - 1) _ _ (by omega) ?_
    refine ⟨j + 1, by omega, by omega, hlt, hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsv, hkeep, hF, hSt, hcode, hH⟩,
      e10, rfl,
      h11, ?_, hZ⟩
    simp only [Tactic.rf]
    first
      | exact hn
      | (rw [hv]; exact hn)
  all_goals
    have hex : j + 1 = ws.length := by
      have := congrArg BitVec.toNat hc
      rw [e10, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this; omega
    clear hc
    rv_symTH hp stop [78] with [hL]
    have hb : ((Proof.Multilinear.StackOffsetsW.ns ws).take (j + 1)).foldl max 0 = big ws := by
      rw [hex, take_all]
    refine h39 _ _ ⟨by omega, hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsv, hkeep, hF, hSt, hcode, hH⟩, ?_, h11, le_rfl,
      by rw [stF_top]; exact hZ, by rw [stF_top]; rfl⟩
    simp only [Tactic.rf]
    first
      | (rw [hb] at hn; exact ofNat_of_toNat hn)
      | (rw [hb] at hn; rw [hv]; exact ofNat_of_toNat hn)

end Rv64mc.ProofF.Multilinear.StackOffsets
