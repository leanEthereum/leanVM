/-
  Common.Generator.PowN (a copy of lean_vm's `LeanVM.Parameters.PowN`)

  The power of `K` on words in `ℕ`, for the kernel.
-/

module

public import Common.Generator.MulN

/-!
# Powers of `K` on words in `ℕ`

`K`'s `^` squares through its product, bit by bit; `powLoopN` squares by `mulN`, on the kernel's
native operations (`K.pow_eq_ofBits_powLoopN`). A decision that raises a word to a power rewrites
to it first. -/

namespace LeanVM.Parameters

@[expose] public section

/-- `acc · b^e` on words, `e < 2^n`: `b` squared by `mulN` at each of `n` steps. -/
def powLoopN : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | n + 1, acc, b, e => powLoopN n (bif Nat.beq (e % 2) 1 then mulN acc b else acc) (mulN b b) (e / 2)

theorem ofBits_powLoopN : ∀ (n acc b e : ℕ), e < 2 ^ n →
    K.ofBits (powLoopN n acc b e) = K.ofBits acc * K.ofBits b ^ e
  | 0, acc, b, e, h => by
    obtain rfl : e = 0 := by simpa using h
    simp [powLoopN]
  | n + 1, acc, b, e, h => by
    rw [powLoopN, ofBits_powLoopN n _ _ _ (by rw [pow_succ] at h; omega), ofBits_mulN]
    have he : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
    · simp only [h2, Nat.beq, Bool.cond_false]
      conv_rhs => rw [he, h2, pow_add, pow_mul]
      rw [← sq]; simp
    · simp only [h2, Nat.beq_refl, Bool.cond_true, ofBits_mulN]
      conv_rhs => rw [he, h2, pow_add, pow_mul]
      rw [← sq]; simp [mul_assoc, mul_comm]

/-- **A power of `K` on its words**: `b^e`, `e < 2^64`, by native operations on `ℕ` rather than
through `K`'s product. -/
theorem K.pow_eq_ofBits_powLoopN (b e : ℕ) (he : e < 2 ^ 64) :
    K.ofBits b ^ e = K.ofBits (powLoopN 64 1 b e) := by
  rw [ofBits_powLoopN 64 1 b e he, show K.ofBits 1 = 1 by decide +kernel, one_mul]

end

end LeanVM.Parameters
