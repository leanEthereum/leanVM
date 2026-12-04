/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Keep

  **What every part of `sumcheck` keeps.** The frame's room and its slots as numbers (`Ctx.Ok.sp_toNat`,
  `Ctx.Ok.at_toNat`); the rounds' count below `2^32` and in `a6` (`Fr.n_lt`, `Fr.x16`); the entry's facts as numbers
  (`next_scalars`' `Cx`, from `TranscSlotPre` with the slot's first 24 bytes: `slotPre_shrink`, `Ctx.cx_of`).

  ## Main results

  * `Ctx.Ok.room'`, `Ctx.Ok.sp_toNat`, `Ctx.Ok.at_toNat`, `Fr.n_lt`, `Fr.x16`, `slotPre_shrink`, `Ctx.cx_of`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Defs
import Rv64mcFaithful.ProofF.Transcript.NextScalars

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx cx_of)

variable {X : Ctx} {need : Nat}

/-- The frame's room: `0x150` bytes below the stack top, above the stack limit. -/
theorem Ctx.Ok.room' (O : X.Ok need) : X.env.stackLimit.toNat + 0x150 ≤ X.top.toNat := by
  have := O.room; have := O.need_ge; simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at *; omega

theorem Ctx.Ok.sp_toNat (O : X.Ok need) : X.sp.toNat = X.top.toNat - 0x150 := by
  have := O.room'
  unfold Ctx.sp; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem Ctx.Ok.at_toNat (O : X.Ok need) {o : Nat} (ho : o < 0x150) :
    (X.at_ o).toNat = X.top.toNat - 0x150 + o := by
  have := O.room'
  have := O.win.top_le
  unfold Ctx.at_; rw [BitVec.toNat_add, O.sp_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- The equalities' `24 n` bytes fit below the window's end (`InputOk`'s `ReadOk`). -/
theorem Fr.n_lt {r : Reg → Word} {M : MachineState} (F : Fr X r M) : 24 * X.n ≤ 0xc0000000 := by
  obtain ⟨-, -, -, -, -, -, ⟨hR, -⟩, -⟩ := F.1
  rcases hR with h | ⟨h, -⟩
  · simp only [GenF.Layouts.OptionE.byteSize] at h; unfold Ctx.n; omega
  · rw [inWindow_iff, BitVec.toNat_ofNat] at h
    simp only [GenF.Layouts.OptionE.byteSize] at h
    unfold Ctx.n
    omega

/-- `a6` is the rounds' count. -/
theorem Fr.x16 {r : Reg → Word} {M : MachineState} (F : Fr X r M) : (X.regs .x16).toNat = X.n := by
  have := F.n_lt
  rw [F.1.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ctx.n at this; omega)]
  rfl

/-- **`TranscSlotPre` of a 40-byte slot gives it of the slot's first 24 bytes.** -/
theorem slotPre_shrink {env : EnvH} {live bs : List Hole} {sp a slot : Word} {t : Model.TState}
    {m : MachineState} (h : TranscSlotPre env live bs sp a slot 40 t m) :
    TranscSlotPre env live bs sp a slot 24 t m := by
  obtain ⟨hbl, hTP, hoT, hoQ, hdS, hs8, hoS, hapA, hapQ, hapB⟩ := h
  refine ⟨hbl, hTP, hoT, hoQ, ?_, hs8, ?_, ?_, ?_, fun b hb => ?_⟩
  · rcases hdS with h | h | h
    · omega
    · exact .inr (.inl ⟨h.1, by omega⟩)
    · exact .inr (.inr ⟨h.1, by omega⟩)
  · rcases hoS with h | h | ⟨b, hb, h⟩
    · omega
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr ⟨b, hb, h.1, by omega⟩)
  · unfold Rv64mc.Spec.Transcript.Apart at *; omega
  · unfold Rv64mc.Spec.Transcript.Apart at *; omega
  · have := hapB b hb; unfold Rv64mc.Spec.Transcript.Apart at *; omega

/-- **The entry's facts as numbers**, from `Fr`'s `Pre` and the entry's ghost allocator. -/
theorem Ctx.cx_of (O : X.Ok need) {r : Reg → Word} {M : MachineState} (F : Fr X r M) {g : LHeap}
    (hg : GhostOk X.env.alloc g X.live) : Cx X.env X.live X.bs X.top X.regs X.m :=
  NextScalars.cx_of O.win (by have := O.room'; omega) O.align F.2.1 hg (slotPre_shrink F.1.2.1)

end Rv64mc.ProofF.Transcript.Sumcheck
