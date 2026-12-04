/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Keep

  **What the passes' frames keep**: frame words as numbers and apart (`at_toNat`, `at_ne`), the prologue's words kept
  by a frame missing their slots (`Fix.keep`), the pass's words (`Pass.keep`), and the copy's bytes inside `bO`.

  ## Main results

  * `at_toNat`, `at_ne`, `Fix.keep`, `pw_toNat`, `ob_mem`, `pow_half`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Common

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

variable {X : Ctx} {bO : Hole}

theorem at_toNat (htop : 0x260 ≤ X.top.toNat) {o : Nat} (ho : o < 0x260) : (X.at_ o).toNat = X.sp.toNat + o := by
  rw [sp_toNat htop]; exact fr_toNat htop ho

theorem at_ne (htop : 0x260 ≤ X.top.toNat) {o o' : Nat} (h : o ≠ o') (ho : o < 0x260) (ho' : o' < 0x260) :
    X.at_ o ≠ X.at_ o' := fun e => h (by
  have := congrArg BitVec.toNat e
  rw [at_toNat htop ho, at_toNat htop ho'] at this
  omega)

/-- **The prologue's words kept** by a frame that keeps their slots. -/
theorem Fix.keep {M M' : MachineState} (h : Fix X bO M)
    (hk : ∀ o, o < 0x40 ∨ (0x190 ≤ o ∧ o < 0x1d8) → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    Fix X bO M' := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := h
  exact ⟨(hk 0x0 (by omega)).trans w1, (hk 0x8 (by omega)).trans w2, (hk 0x10 (by omega)).trans w3,
    (hk 0x18 (by omega)).trans w4, (hk 0x20 (by omega)).trans w5, (hk 0x28 (by omega)).trans w6,
    (hk 0x30 (by omega)).trans w7, (hk 0x38 (by omega)).trans w8, (hk 0x190 (by omega)).trans w9,
    (hk 0x198 (by omega)).trans w10, (hk 0x1a0 (by omega)).trans w11, (hk 0x1a8 (by omega)).trans w12,
    (hk 0x1b0 (by omega)).trans w13, (hk 0x1b8 (by omega)).trans w14, (hk 0x1c0 (by omega)).trans w15,
    (hk 0x1c8 (by omega)).trans w16, (hk 0x1d0 (by omega)).trans w17⟩

/-- The copy's address as a number. -/
theorem pw_toNat (hOb : Ob X bO) (ht : X.env.alloc.top < 2 ^ 64) : (pw bO).toNat = bO.addr := by
  have := hOb.2.2.2.2.2
  unfold pw; rw [BitVec.toNat_ofNat]; omega

/-- **The copy's bytes are inside `bO`.** -/
theorem ob_mem (hOb : Ob X bO) (ht : X.env.alloc.top < 2 ^ 64) {a : Word} (h1 : (pw bO).toNat ≤ a.toNat)
    (h2 : a.toNat < (pw bO).toNat + 16 * X.t) : bO.Mem a.toNat := by
  rw [pw_toNat hOb ht] at h1 h2
  obtain ⟨hs, -⟩ := hOb
  have := le_alignSize (GenF.Layouts.E.byteSize * X.t)
  simp only [Ctx.D, GenF.Layouts.E.byteSize] at hs this
  simp only [Hole.Mem, Hole.stop]
  omega

/-- The pass's length is twice its half. -/
theorem pow_half {n k : Nat} (hk : k < n) : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
