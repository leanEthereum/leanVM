/-
  Rv64mcFaithful.ProofF.RingSwitch.Frobenius8.Defs

  **What the proof of `frobenius_8` reads off its run** (wave T4). The run: for `p = 0` the value returned at once;
  otherwise the masks of `E::square` built in registers (`0xaaaa…` loaded from the static data), and the loop at
  index 52 squares `8 p` times, counting down in `a2`, the square inlined as `E::pow` inlines it
  (`Field.EPowBlocks`). Nothing is stored.

  ## Main definitions

  * `sq`: the value squared `j` times
  * `Inv`, `LoopInv`: the loop's head after `j` squarings, and with `k + 1` left

  ## Main results

  * `limbs_sq_succ`: a squaring as `Model.eSquare`
  * `count_start`, `count_step`, `count_zero`: the counter
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime

namespace Rv64mc.ProofF.RingSwitch.Frobenius8

open RiscvZkvm.Rv64 LeanVM.Parameters

/-- **`value` squared `j` times**: the loop's value after `j` passes. -/
def sq (v : E) (j : Nat) : E := (List.range j).foldl (fun v _ => Model.squareE v) v

theorem sq_succ (v : E) (j : Nat) : sq v (j + 1) = Model.squareE (sq v j) := by
  simp [sq, List.range_succ, List.foldl_append]

theorem limbs_sq_succ (v : E) (j : Nat) : Model.limbs (sq v (j + 1)) = Model.eSquare (Model.limbs (sq v j)) := by
  rw [sq_succ, Model.squareE, Model.ofLimbsW, Model.limbs_ofLimbs, BF64.toBitVec_ofBitVec, BF64.toBitVec_ofBitVec]

theorem count_start {w : Word} (h : 8 * w.toNat < 2 ^ 64) : w <<< 3 = BitVec.ofNat 64 (8 * w.toNat - 0) := by
  apply BitVec.eq_of_toNat_eq
  have := h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.sub_zero]; omega

theorem count_step {N j : Nat} (hN : N < 2 ^ 64) (hj : j < N) :
    BitVec.ofNat 64 (N - j) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (N - (j + 1)) := by
  have := hN
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem count_zero {N j : Nat} (hN : N < 2 ^ 64) (hj : j < N) :
    BitVec.ofNat 64 (N - j) + 0xffffffffffffffff#64 = 0#64 ↔ j + 1 = N := by
  rw [count_step hN hj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- **The loop's head after `j` squarings of `N`**: `ra` and `sp` as at entry, the masks, the counter `N - j`, the
value squared `j` times, the callee-saved registers as at entry, the memory unchanged. -/
def Inv (m : MachineState) (top ret : Word) (regs : Reg → Word) (v : E) (N j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x1 = ret ∧ R .x2 = top ∧ R .x5 = 0x0000ffff0000ffff#64 ∧ R .x6 = 0xffffffff#64 ∧
    R .x13 = 0x3333333333333333#64 ∧ R .x14 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x15 = 0x00ff00ff00ff00ff#64 ∧
    R .x16 = 0xaaaaaaaaaaaaaaaa#64 ∧ R .x17 = 0x5555555555555555#64 ∧ R .x12 = BitVec.ofNat 64 (N - j) ∧
    R .x10 = (Model.limbs (sq v j)).1 ∧ R .x11 = (Model.limbs (sq v j)).2 ∧
    R .x8 = regs .x8 ∧ R .x9 = regs .x9 ∧ R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ M = m

/-- **The loop's head with `k + 1` squarings left** of `8 p`. -/
def LoopInv (m : MachineState) (top ret : Word) (regs : Reg → Word) (v : E) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j, j + k + 1 = 8 * (regs .x12).toNat ∧ Inv m top ret regs v (8 * (regs .x12).toNat) j R M

end Rv64mc.ProofF.RingSwitch.Frobenius8
