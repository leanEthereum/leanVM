/-
  LeanVM.Compiler.Kernel.HintRes

  A hint resolved at a layout, for the kernel.
-/

module

public import LeanVM.Compiler.Assemble
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field

/-!
# Resolving a hint, for the kernel

`resolveHint` gives a loop's frames with a run-time bound the word `g^(2^64 - 1 - start)`, a square-and-multiply of 64
steps at every such loop. The guest's loops start at `0` or `1`, where the word is `1` and the inverse of `g`:
`startWord` holds the two, and `resolveHintK`, which reads it, is `resolveHint` (`resolveHintK_eq`).
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Core

@[expose] public section

/-- The bits of `g^(2^64 - 1 - start)`. -/
def startWord : Nat → Nat
  | 0 => 1
  | 1 => 0x800000000000000D
  | start => (gpowK (2 ^ 64 - 1 - start)).toBitVec.toNat

theorem startWord_eq (start : Nat) : startWord start = (gpowK (2 ^ 64 - 1 - start)).toBitVec.toNat := by
  match start with
  | 0 =>
      rw [gpowK_eq (by unfold u128Bound; omega), addressOfIndex, Nat.sub_zero, g_pow_card_sub_one]
      decide
  | 1 =>
      have h : gpowK (2 ^ 64 - 1 - 1) = K.ofBits 0x800000000000000D := by
        rw [gpowK_eq (by unfold u128Bound; omega), addressOfIndex]
        have hg : K.ofBits 0x800000000000000D * g = 1 := by decide +kernel
        have hN : g ^ (2 ^ 64 - 1 - 1) * g = 1 := by
          rw [← pow_succ, show 2 ^ 64 - 1 - 1 + 1 = 2 ^ 64 - 1 by omega, g_pow_card_sub_one]
        have h0 : g ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hg
          exact absurd hg (by decide)
        exact mul_right_cancel₀ h0 (hN.trans hg.symm)
      rw [h]
      decide
  | _ + 2 => rfl

/-- `resolveHint`, a loop's word read from `startWord`. -/
def resolveHintK (l : Layout) (frameSize : Nat) : LHint → RHint
  | .allocLoopFrames ptr callee (.bound cell start) tail =>
      .allocFrames ptr (l.frame.getD callee 0) cell (startWord start) tail
  | h => resolveHint l frameSize h

theorem resolveHintK_eq (l : Layout) (frameSize : Nat) (h : LHint) :
    resolveHintK l frameSize h = resolveHint l frameSize h := by
  unfold resolveHintK
  split
  · rw [startWord_eq]; rfl
  · rfl

end
end LeanVM.Compiler
