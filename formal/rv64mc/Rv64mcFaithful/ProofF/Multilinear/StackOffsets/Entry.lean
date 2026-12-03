/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Entry

  **`stack_offsets`' entry** (labels 0 to 10, and 106, 107): the prologue; for no sizes the empty result (capacity
  `0`, the dangling pointer `8`, `log2_ceil(0) = 0`) to label 108 (`I108`, no block); otherwise label 11 with the
  memory `pro`.

  ## Main results

  * `stF_nil`, `log_nil`, `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (stackOffsetsP)
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF stIn init big)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- No sizes: no offsets, the cursor `0`. -/
theorem stF_nil : stF [] 0 = ([], 0#64) := rfl

/-- `log2_ceil(0) = 0`. -/
theorem log_nil : Model.log2CeilRust 0#64 = 0 := by
  have := Proof.Multilinear.StackOffsetsW.log_zero (c := 0#64) (by decide)
  have h := congrArg BitVec.toNat this
  rw [BitVec.toNat_ofNat] at h
  have hb : Model.log2CeilRust 0#64 ≤ 64 := by unfold Model.log2CeilRust; omega
  simp at h; omega

set_option rv_sym.heap true in
/-- **Labels 0 to 10**: the empty result to label 108, or label 11. -/
theorem entry (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word}
    (h2r : regs .x2 = top) (hAr : Ar env live regs m0 ws) {g : LHeap} (hA : AllocAt env.alloc m0 g live)
    (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (h22 : ∀ R, 0 < ws.length → R .x2 = top + 0xffffffffffffffb0#64 → R .x8 = regs .x12 → R .x9 = regs .x10 →
      R .x11 = regs .x11 → R .x12 = regs .x12 → Sv regs R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 22, ret, top⟩ :: rest, R, pro m0 top regs⟩)
    (h108 : ∀ bufs R M, I108 env top live τ regs m0 ws bufs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hR := h2r
  rv_introT hR
  rv_symTH hp stop [22, 216] with [hL]
  · -- no sizes: the empty result
    have h0 : ws = [] := by
      have := hAr.len; rw [hc] at this
      have h1 := congrArg BitVec.toNat this
      have := hAr.small
      simp at h1
      exact List.length_eq_zero_iff.1 (by omega)
    subst h0
    refine h108 [] _ _ ⟨rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun a ha => rfl, ?_, ?_, ?_, .inl ⟨rfl, rfl⟩,
      ⟨by simp [stF_nil, Tactic.rf], fun k hk => absurd hk (by simp [stF_nil])⟩, ⟨g, ?_, ?_⟩,
      fun b hb => absurd hb (by simp)⟩
    · simp only [Tactic.rf]; rw [stF_nil, log_nil]
    · rv_frameTH
      all_goals unfold HeapW MayWriteH
      all_goals rw [h2r]
      all_goals left
      all_goals rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      all_goals omega
    · rv_staticTH
    · simp only [MachineState.code_setMem]
    · refine allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
        (by rv_frameTH) fun a h => ⟨by omega, by omega⟩
    · simpa [stackOffsetsP] using hτ
  · refine h22 _ (List.length_pos_iff.2 fun h0 => hc ?_) rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hAr.len, h0]; rfl

end Rv64mc.ProofF.Multilinear.StackOffsets
