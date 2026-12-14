module

public import Statement.Field
import Common.FieldLaws
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Products in `E` on machine words

`E`'s product is nine products of `K` words (`Statement.Field`). Here the product of two elements of
`E` computes them on machine words, each by `K`'s product, which compiles four bits at a time
(`Statement/Fast/Field.lean`), and the reduction by `y^3 = y + 1` (`mulEW`, `mulE_eq_mulEW`); a
power is computed by squaring, three products a square, on these products (`powEW`,
`powE_eq_powEW`).

`mulE` and `powE` are `E`'s product and power, monomorphic: the copies of the prover
(`LeanVM.Prover.Fast.Copy`) call them where the statement's prover multiplies in `E`, and they
compile as the word-level computations.
-/

@[expose] public section

namespace LeanVM.Prover.Fast

open LeanVM.Parameters

/-- The product in `E`. -/
def mulE (x y : E) : E := x * y

/-- A power in `E`. -/
def powE (x : E) (n : ℕ) : E := x ^ n

/-! ## Words -/

/-- A `K` word as a machine word. -/
@[inline] def wOf (a : K) : UInt64 := a.lane

/-- A machine word as a `K` word. -/
@[inline] def kOf (u : UInt64) : K := K.ofLane u

theorem kOf_xor (a b : UInt64) : kOf (a ^^^ b) = kOf a + kOf b := rfl

/-- The product of two words of `K`, reduced: `K`'s product. -/
@[inline] def mulW (a b : UInt64) : UInt64 := (kOf a * kOf b).lane

theorem kOf_mulW (a b : UInt64) : kOf (mulW a b) = kOf a * kOf b := rfl

/-! ## Triples of words -/

/-- An element of `E` as its three limbs' machine words. -/
structure W3 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64

/-- The element of `E` of three words. -/
@[inline] def W3.toE (a : W3) : E := E.ofLimbs (kOf a.w0) (kOf a.w1) (kOf a.w2)

/-- The three words of an element of `E`. -/
@[inline] def W3.ofE (x : E) : W3 := ⟨wOf (x.limb 0), wOf (x.limb 1), wOf (x.limb 2)⟩

theorem W3.toE_ofE (x : E) : (W3.ofE x).toE = x := rfl

/-- The product on words: the nine coefficient products, then `y^3 = y + 1` and `y^4 = y^2 + y`. -/
@[inline] def W3.mul (a b : W3) : W3 :=
  let d3 := mulW a.w1 b.w2 ^^^ mulW a.w2 b.w1
  let d4 := mulW a.w2 b.w2
  ⟨mulW a.w0 b.w0 ^^^ d3, mulW a.w0 b.w1 ^^^ mulW a.w1 b.w0 ^^^ d3 ^^^ d4,
    mulW a.w0 b.w2 ^^^ mulW a.w1 b.w1 ^^^ mulW a.w2 b.w0 ^^^ d4⟩

/-- **The product on words is `E`'s product.** -/
theorem W3.toE_mul (a b : W3) : (W3.mul a b).toE = a.toE * b.toE := by
  rw [E.mul_def]
  simp only [W3.mul, W3.toE, E.c0_ofLimbs, E.c1_ofLimbs, E.c2_ofLimbs, kOf_xor, kOf_mulW]

/-- In characteristic two a sum of equals vanishes. -/
theorem K.add_self (z : K) : z + z = 0 := CharTwo.add_self_eq_zero z

/-- The square on words: in characteristic two `(x_0 + x_1 y + x_2 y^2)^2 = x_0^2 + x_1^2 y^2 +
x_2^2 y^4`, and `y^4 = y^2 + y`. -/
@[inline] def W3.sq (a : W3) : W3 :=
  let s2 := mulW a.w2 a.w2
  ⟨mulW a.w0 a.w0, s2, mulW a.w1 a.w1 ^^^ s2⟩

/-- **The square on words is `E`'s square.** -/
theorem W3.toE_sq (a : W3) : (W3.sq a).toE = a.toE * a.toE := by
  rw [E.mul_def]
  simp only [W3.sq, W3.toE, E.c0_ofLimbs, E.c1_ofLimbs, E.c2_ofLimbs, kOf_xor, kOf_mulW]
  congr 1
  · linear_combination -K.add_self (kOf a.w1 * kOf a.w2)
  · linear_combination -K.add_self (kOf a.w0 * kOf a.w1) - K.add_self (kOf a.w1 * kOf a.w2)
  · linear_combination -K.add_self (kOf a.w0 * kOf a.w2)

/-! ## The product and the power -/

/-- `E`'s product on words. -/
def mulEW (x y : E) : E := (W3.mul (W3.ofE x) (W3.ofE y)).toE

/-- **`E`'s product compiles on words.** -/
@[csimp] theorem mulE_eq_mulEW : @mulE = @mulEW := by
  funext x y
  rw [mulE, mulEW, W3.toE_mul, W3.toE_ofE, W3.toE_ofE]

/-- `acc · a^n` on words, by squaring. -/
def W3.powAcc (a acc : W3) (n : ℕ) : W3 :=
  if h : n = 0 then acc
  else W3.powAcc (W3.sq a) (if n % 2 = 1 then W3.mul acc a else acc) (n / 2)
termination_by n
decreasing_by omega

theorem W3.toE_powAcc (a acc : W3) (n : ℕ) :
    (W3.powAcc a acc n).toE = acc.toE * a.toE ^ n := by
  induction n using Nat.strong_induction_on generalizing a acc with
  | _ n ih =>
    rw [W3.powAcc]
    split
    · subst_vars; simp
    · rename_i h
      rw [ih (n / 2) (by omega)]
      have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      split
      · rename_i h1
        rw [W3.toE_sq, W3.toE_mul]
        conv_rhs => rw [hn, h1, pow_add, pow_mul]
        ring
      · rename_i h1
        have h0 : n % 2 = 0 := by omega
        rw [W3.toE_sq]
        conv_rhs => rw [hn, h0, Nat.add_zero, pow_mul]
        ring

/-- The one of `E` on words. -/
def W3.one : W3 := ⟨1, 0, 0⟩

theorem W3.toE_one : W3.one.toE = 1 := by
  rw [E.one_def]
  rfl

/-- A power in `E` on words. -/
def powEW (x : E) (n : ℕ) : E := (W3.powAcc (W3.ofE x) W3.one n).toE

/-- **A power in `E` compiles on words.** -/
@[csimp] theorem powE_eq_powEW : @powE = @powEW := by
  funext x n
  rw [powE, powEW, W3.toE_powAcc, W3.toE_one, W3.toE_ofE, one_mul]

end LeanVM.Prover.Fast

end
