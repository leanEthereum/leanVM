module

public import LeanVM.Ram.Rules.Words
public import LeanVM.Ram.Dict

/-!
# The fast decoder's prices: the glue

**Words.** The decoder's dictionary holds words plus one (the lane table's indices, the pc
table's functions, the entry map's lanes), and its lane keys are below `2^72`. So an operation on
a lane, an index, a count or an offset costs at most `Glue.wide`, an operation on numbers below
`2^127` (`Glue.op_le_wide`). The entry map's keys are large: an operation on numbers below
`2^(64m)` costs at most `m` limbs a pass (`Glue.op_le_limbs`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Machine (Op limbs)

@[expose] public section

namespace Glue

/-- An operation on two numbers below `2^127`: both fetched, at most twelve limb operations
(`opBody_le_twelve`), the put. -/
def wide : ℕ := 2 * Price.fetch + 12 + Price.put

/-- `K`'s product, a call of its body (`Rule.kMulCall`). -/
def kMul : ℕ := Price.call 2 + Price.kMul + Price.body

/-- `o.getD x` on an option of a word of `E`: a call, the `case`, the default's record. -/
def optGetD : ℕ := Price.call 2 + Price.case + Price.fields 1 + Price.ctor 2 + Price.body

/-- `decide (x = y)` on words of `E`: a call, the four limbs, three word operations. -/
def eEq : ℕ := Price.call 2 + 4 * Price.field + 3 * Price.word + Price.case + Price.body

/-- `decide (IsInK w)`: limb `1` compared with `0`. -/
def isInK : ℕ := Price.field + Price.word

/-- `Nat.casesOn` on a word (`Rule.caseNat`), both arms `c₀`, `c₁` paid: the test, the
predecessor. -/
def caseNat (c₀ c₁ : ℕ) : ℕ := 2 * wide + Price.case + Price.letIn + c₀ + c₁

/-- A list walk's step: the `case` on the list, its two fields, the `&&` or the result's
record, the recursive call of `n` arguments, the body. -/
def walk (n : ℕ) : ℕ := 2 * Price.case + Price.fields 2 + Price.call n + Price.body

/-- A list walk's end: the `case`, the body. -/
def listE : ℕ := Price.case + Price.body

/-- **The constructs' prices**, as numbers (`A = 3`). -/
theorem values :
    Price.fetch = 6 ∧ Price.put = 6 ∧ Price.leaf = 12 ∧ Price.field = 18 ∧ Price.letIn = 12 ∧
      Price.case = 29 ∧ Price.body = 25 ∧ Price.arrSize = 15 ∧ Price.arrGet = 41 ∧
      Price.word = 22 ∧ Price.kMul = 144 ∧ wide = 30 ∧ kMul = 214 ∧ optGetD = 148 ∧
      eEq = 237 ∧ isInK = 40 ∧ listE = 54 ∧ (∀ c₀ c₁, caseNat c₀ c₁ = 101 + c₀ + c₁) ∧
      (∀ n, walk n = 12 * n + 128) ∧
      (∀ n, Price.ctor n = 12 * n + 13) ∧ (∀ n, Price.closure n = 12 * n + 20) ∧
      (∀ n, Price.fields n = 12 * n) ∧ (∀ n, Price.call n = 12 * n + 21) ∧
      (∀ m, Price.capture m = 17 * m) ∧ (∀ n, Price.apply n = 12 * n + 51) := by
  and_intros <;> intros <;>
    simp only [Price.fetch, Price.put, Price.leaf, Price.field, Price.letIn, Price.case,
      Price.body, Price.arrSize, Price.arrGet, Price.word, Price.kMul, wide, kMul, optGetD, eEq,
      isInK, listE, caseNat, walk, Price.ctor, Price.closure, Price.fields, Price.call,
      Price.capture, Price.apply, A]
  omega

/-- A primitive's own operations on two numbers below `2^127`, but the product's and the left
shift's: at most twelve limb operations. -/
theorem opBody_le_twelve {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 127)
    (hb : b < 2 ^ 127) (hs : o ≠ .shiftLeft) (hm : o ≠ .multiply)
    (hc : o ≠ .carrylessMultiply) : Price.opBody o a b ≤ 12 := by
  have two {x : ℕ} (h : x ≤ a) : limbs x ≤ 2 := Price.limbs_le_two (by omega)
  have ha2 : limbs a ≤ 2 := two le_rfl
  have hb2 : limbs b ≤ 2 := Price.limbs_le_two (by omega)
  have hx : a ^^^ b < 2 ^ 127 := Nat.xor_lt_two_pow ha hb
  have hx2 : limbs (a ^^^ b) ≤ 2 := Price.limbs_le_two (by omega)
  have hn2 : limbs (a &&& b) ≤ 2 := two Nat.and_le_left
  have hab := Nat.mul_le_mul ha2 hb2
  cases o with
  | shiftLeft => exact absurd rfl hs
  | multiply => exact absurd rfl hm
  | carrylessMultiply => exact absurd rfl hc
  | bitwiseAnd | bitwiseXor | equal | lessThan =>
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | bitwiseOr =>
    have : limbs (a ^^^ b ^^^ a &&& b) ≤ 2 := Price.limbs_le_two (by
      have := Nat.xor_lt_two_pow hx
        (show a &&& b < 2 ^ 127 from Nat.lt_of_le_of_lt Nat.and_le_left ha); omega)
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | shiftRight =>
    have := two (Nat.shiftRight_le a b)
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | add =>
    have : limbs (a + b) ≤ 2 := Price.limbs_le_two (by omega)
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | truncatedSubtract =>
    have := two (Nat.sub_le a b)
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | divide =>
    have := two (Nat.div_le_self a b)
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | modulo =>
    have h1 := two (Nat.div_le_self a b)
    have h2 := two (Nat.mul_div_le a b)
    have h3 := two (Nat.sub_le a (b * (a / b)))
    have h4 := Nat.mul_le_mul hb2 h1
    simp only [Price.opBody, Op.price, Op.eval]; omega
  | _ => simp only [Price.opBody]; omega

/-- **An operation on numbers below `2^127`**, but a product or a left shift, costs at most
`wide`. -/
theorem op_le_wide {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 127) (hb : b < 2 ^ 127)
    (hs : o ≠ .shiftLeft) (hm : o ≠ .multiply) (hc : o ≠ .carrylessMultiply) :
    Price.op o a b ≤ wide := by
  have := opBody_le_twelve ha hb hs hm hc
  unfold Price.op wide; omega

/-- A product of two words costs at most `wide`. -/
theorem op_mul_le_wide {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Price.op .multiply a b ≤ wide := by
  have := Price.limbs_le_two (Nat.mul_lt_mul'' ha hb |>.trans_eq (by norm_num))
  simp only [Price.op, Price.opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, wide]
  omega

/-- A number below `2^(64m)` has at most `m` limbs. -/
theorem limbs_le {x m : ℕ} (hm : 1 ≤ m) (h : x < 2 ^ (64 * m)) : limbs x ≤ m :=
  (LeanVM.Ram.Lang.limbs_le_iff hm).2 h

/-- **A sum or a bitwise operation on numbers below `2^(64m)`**, its result too: at most `3m`
limb operations. -/
theorem op_le_limbs {o : PrimitiveOperation} {a b m : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ (64 * m))
    (hb : b < 2 ^ (64 * m)) (ho : o = .add ∨ o = .bitwiseOr ∨ o = .bitwiseXor)
    (hr : o = .add → a + b < 2 ^ (64 * m)) :
    Price.op o a b ≤ 2 * Price.fetch + 3 * m + Price.put := by
  have la := limbs_le hm ha
  have lb := limbs_le hm hb
  have hx : a ^^^ b < 2 ^ (64 * m) := Nat.xor_lt_two_pow ha hb
  have lx := limbs_le hm hx
  have ln := limbs_le hm (Nat.lt_of_le_of_lt (Nat.and_le_left (m := b)) ha)
  rcases ho with rfl | rfl | rfl
  · have := limbs_le hm (hr rfl)
    simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega
  · have := limbs_le hm
      (Nat.xor_lt_two_pow hx (Nat.lt_of_le_of_lt (Nat.and_le_left (m := b)) ha))
    simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega
  · simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega

/-- **A sum of numbers below `2^(64m)`**, its result too: at most `m` limb operations. -/
theorem op_add_le_limbs {a b m : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ (64 * m)) (hb : b < 2 ^ (64 * m))
    (hr : a + b < 2 ^ (64 * m)) : Price.op .add a b ≤ 2 * Price.fetch + m + Price.put := by
  have la := limbs_le hm ha
  have lb := limbs_le hm hb
  have lr := limbs_le hm hr
  simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega

/-- **A product of a number below `2^(64m)` by one of two limbs**, its result below `2^(64m)`:
at most `2m` limb operations. -/
theorem op_mul_le_limbs {a b m : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ (64 * m)) (hb : b < 2 ^ 128)
    (hr : a * b < 2 ^ (64 * m)) : Price.op .multiply a b ≤ 2 * Price.fetch + 2 * m + Price.put := by
  have la := limbs_le hm ha
  have lb := Price.limbs_le_two hb
  have lr := limbs_le hm hr
  have := Nat.mul_le_mul la lb
  simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega

end Glue

end

end LeanVM.Ram
