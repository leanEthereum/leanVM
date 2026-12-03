/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Log

  **The log of the cursor** (labels 58 to 105): `log2_ceil` of the final cursor by the saturating subtraction, the
  smear and the SWAR popcount (`log_zero`, `log_pos`), to label 108 (`I108`, the block the one buffer).

  ## Main results

  * `log58`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF big log_zero log_pos)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **Labels 58 to 105**: the log of the cursor, to label 108. -/
theorem log58 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P : Nat}
    (hAr : Ar env live regs m0 ws)
    (h108 : ∀ bufs R M, I108 env top live τ regs m0 ws bufs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I58 env top live τ regs m0 ws P R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx12 := hAr.x12
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  obtain ⟨hn, hB, hS, hZ, h13⟩ := hI
  obtain ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, g, hA, hhi⟩ := hS
  obtain ⟨hB0, hB1, -, hB3⟩ := hB
  rw [hx12] at hA hhi
  have hstop := hA.1.2.2.1.stop_le_hi
    (List.mem_cons_self (a := (⟨P, alignSize (8 * ws.length)⟩ : Hole)) (l := live))
  simp only [Hole.stop] at hstop
  have hA8 := le_alignSize (8 * ws.length)
  have hP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have hpost : ∀ R' : Reg → Word, R' .x2 = R .x2 → R' .x8 = R .x8 → R' .x9 = R .x9 → R' .x18 = R .x18 →
      R' .x10 = BitVec.ofNat 64 (Model.log2CeilRust (stF ws 0).2) → Sv regs R' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R', M⟩ := fun R' e2 e8 e9 e18 e10 esv =>
    h108 [⟨P, alignSize (8 * ws.length)⟩] R' M ⟨e2.trans h2, e8.trans h8, e9.trans h9, e10, esv, hkeep, hF, hSt, hcode,
      .inr ⟨by omega, _, rfl, by rw [e18, h18, hP], rfl⟩, by rw [e18, h18]; exact hZ,
      ⟨g, hA, by rw [stackOffsetsP_pos hn]; exact hhi⟩, fun b hb => by
        rw [List.mem_singleton.1 hb]
        exact ⟨hB3, by simp only [Hole.stop]; rw [stackOffsetsP_pos hn]; omega, hB0, hB1⟩⟩
  have hR := h13
  rv_introT hR
  rv_symTH hp stop [216] with [hL]
  · exact hpost _ rfl rfl rfl rfl (by simp only [Tactic.rf]; exact log_zero hc) hsv
  · exact hpost _ rfl rfl rfl rfl (by simp only [Tactic.rf]; exact log_pos _) hsv

end Rv64mc.ProofF.Multilinear.StackOffsets
