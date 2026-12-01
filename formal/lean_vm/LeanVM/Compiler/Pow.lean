/-
  LeanVM.Compiler.Pow

  Powers of `g` for the kernel: the back end's `g^e` (a pooled constant, a pc immediate) as the
  product of five table entries on words in `ℕ`, which the kernel evaluates natively.
-/

module

public import LeanVM.Core.Pow

/-!
# Powers of `g` the kernel evaluates

The kernel evaluates a product of `K` bit by bit, through `BitVec` and a well-founded fold, so
`gpowK e`, square-and-multiply, costs it about a fifth of a second for an exponent of a large
program's code size. `gpowBits e` is the same word: for `e < 2^20` the product of the five entries
`g^(d·16^w)`, one per hexadecimal digit of `e` (`Pow.gpowN`, `Pow.ofBits_gpowN`); past `2^20`, `gpowK e`.
Compiled code runs `gpowK` (`@[csimp]`).
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Core

@[expose] public section

/-- The bits of `g^e`. -/
def gpowBits (e : Nat) : Nat :=
  if e < 2 ^ 20 then (K.ofBits (Pow.gpowN e)).toBitVec.toNat else (gpowK e).toBitVec.toNat

/-- `gpowBits` as compiled code runs it. -/
def gpowBitsC (e : Nat) : Nat := (gpowK e).toBitVec.toNat

/-- **`gpowBits e` is the bits of `g^e`.** -/
@[csimp] theorem gpowBits_eq_C : @gpowBits = @gpowBitsC := by
  funext e
  unfold gpowBits gpowBitsC
  split
  · next h => rw [Pow.ofBits_gpowN, Pow.gpowW_eq h, gpowK_eq (lt_of_lt_of_le h (by decide))]
  · rfl

theorem gpowBits_eq (e : Nat) : gpowBits e = (gpowK e).toBitVec.toNat := by
  rw [gpowBits_eq_C]
  rfl

end
end LeanVM.Compiler
