module

public import Cost.Rules.Words
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.NormNum
import Mathlib.Order.Basic

/-!
# Compiled prices: the kit

What the price models (`Price/Extractor/*.lean`, `Price/Decoder/*.lean`) and their links to the
compiled prices (`Link*.lean`) share.

**The extractor's models** are written by hand as `f.priceModel`, mirroring `f`'s code as
`ram_compile` prices it (`f.price`): by the same recursion, each branch the sum of its constructs'
named prices (`Cost/Price.lean`) and its callees' models. The link is `f.price ≤ f.priceModel`, so
a model may over-approximate:

* a model reads only the shape of `f`'s arguments (sizes, levels), never their values: a
  scalar on numbers below `2^64` costs `word`, a test the dearer branch;
* a loop's round (`Ext.step`) covers every list or index recursion of the library (`Array.ofFn`'s
  `ofFnFrom`, `List.range`, `map`, `filter`, `foldl`, `all`, `any`, `sum`, `take`, `drop`, `++`,
  `getD`, `length`): the dispatch, the element's closure applied (at most `cap` captured values,
  three arguments), a cell, the recursive call, two index operations;
* `K`'s product is a call of the compiled product (`kmul`, `Rule.kMulCall`), `E`'s through its
  limbs (`Rewrite.eMul`), the inverse in `K` Itoh-Tsujii's `72` rounds (`kInv`).

`Ext.kit_eq` gives the extractor's constants at `A = 3`.

**The decoder's words.** The decoder's dictionary holds words plus one (the lane table's indices,
the pc table's functions, the entry map's lanes), and its lane keys are below `2^72`. So an
operation on a lane, an index, a count or an offset costs at most `Glue.wide`, an operation on
numbers below `2^127` (`Glue.op_le_wide`). The entry map's keys are large: an operation on numbers
below `2^(64m)` costs at most `m` limbs a pass (`Glue.op_le_limbs`). `Glue.values` gives the
constructs' prices at `A = 3`.
-/

namespace Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-- A number below `2^(64m)` has at most `m` limbs. -/
theorem Price.limbs_le {x m : ℕ} (hm : 1 ≤ m) (h : x < 2 ^ (64 * m)) : limbs x ≤ m :=
  (Cost.Ram.Lang.limbs_le_iff hm).2 h

namespace Price.Ext

/-! ## Constructs -/

/-- The most values a closure of the extractor captures. -/
def cap : ℕ := 8

/-- A closure of at most `cap` values applied to at most three arguments. -/
def lam : ℕ := apply 3 + capture cap

/-- A match on a number: `n = 0`, the predecessor bound (`Rule.caseNat`). -/
def natCase : ℕ := 2 * word + letIn + case

/-- A loop's round: the dispatch, the element's closure, a cell, the recursive call, two index
operations. -/
def step : ℕ := 2 * word + case + fields 2 + lam + ctor 2 + call 3 + body

/-- A loop's last round, its first call and its closure built. -/
def stop : ℕ := word + case + body + call 3 + closure cap

/-- `K`'s product, a call of the compiled product. -/
def kmul : ℕ := kMul + body + call 2

/-- `E`'s sum: four limbs read, two `xor`s, the pair. -/
def eAdd : ℕ := 4 * field + 2 * word + ctor 2

/-- `E`'s product: four limbs read, five products in `K`, three sums, the `let`s, the pair. -/
def eMul : ℕ := 4 * field + 5 * kmul + 3 * word + 5 * letIn + ctor 2

/-- `E`'s equality: the limbs compared, the conjunction. -/
def eEq : ℕ := 4 * field + 3 * word + case

/-- The inverse in `K` (Itoh-Tsujii): at most `72` rounds of a product and a loop's round. -/
def kInv : ℕ := 72 * (kmul + step)

/-- `Nat.testBit`: a call, a shift, an `and`, a comparison. -/
def testBit : ℕ := call 2 + body + 3 * word

/-- An array's entry, its index computed. -/
def get : ℕ := arrGet + word

/-! ## Loops -/

/-- `f 0 + … + f (n - 1)`, by raw recursion. -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- A loop of `n` rounds, each element `c`. -/
def loop (n c : ℕ) : ℕ := n * (c + step) + stop

/-- A loop of `n` rounds, element `i` costing `f i`. -/
def loopF (n : ℕ) (f : ℕ → ℕ) : ℕ := sumTo (fun i ↦ f i + step) n + stop

/-- `Array.ofFn` of `n` entries of `c` each: the loop, the array. -/
def ofFn (n c : ℕ) : ℕ := loop n c + arrOfList n

/-- `Array.ofFn` of `n` entries, entry `i` costing `f i`. -/
def ofFnF (n : ℕ) (f : ℕ → ℕ) : ℕ := loopF n f + arrOfList n

/-- `Array.map` of `n` entries of `c` each, through the list. -/
def mapArr (n c : ℕ) : ℕ := arrToList n + loop n c + arrOfList n

/-- `List.range n`. -/
def range (n : ℕ) : ℕ := loop n 0

theorem sumTo_le {f : ℕ → ℕ} {c : ℕ} : ∀ {n : ℕ}, (∀ i < n, f i ≤ c) → sumTo f n ≤ n * c
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := sumTo_le (n := n) fun i hi ↦ h i (by omega)
    have := h n (by omega)
    rw [sumTo, Nat.succ_mul]
    omega

theorem sumTo_mono {f g : ℕ → ℕ} : ∀ {n : ℕ}, (∀ i < n, f i ≤ g i) → sumTo f n ≤ sumTo g n
  | 0, _ => le_rfl
  | n + 1, h => Nat.add_le_add (sumTo_mono fun i hi ↦ h i (by omega)) (h n (by omega))

theorem sumTo_add (f g : ℕ → ℕ) : ∀ n, sumTo (fun i ↦ f i + g i) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by rw [sumTo, sumTo, sumTo, sumTo_add f g n]; omega

theorem sumTo_mul (f : ℕ → ℕ) (c : ℕ) : ∀ n, sumTo (fun i ↦ f i * c) n = sumTo f n * c
  | 0 => by simp [sumTo]
  | n + 1 => by rw [sumTo, sumTo, sumTo_mul f c n, Nat.add_mul]

/-- The geometric sum `2^(N-1) + … + 2^(N-κ)`. -/
theorem sumTo_pow (N : ℕ) : ∀ κ ≤ N, sumTo (fun i ↦ 2 ^ (N - (i + 1))) κ + 2 ^ (N - κ) = 2 ^ N
  | 0, _ => by simp [sumTo]
  | κ + 1, h => by
    have := sumTo_pow N κ (by omega)
    have e : 2 ^ (N - κ) = 2 * 2 ^ (N - (κ + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    simp only [sumTo]
    omega

theorem sumTo_pow_le {N κ : ℕ} (h : κ ≤ N) : sumTo (fun i ↦ 2 ^ (N - (i + 1))) κ ≤ 2 ^ N := by
  rw [← sumTo_pow N κ h]
  exact Nat.le_add_right _ _

theorem sumTo_succ' (f : ℕ → ℕ) : ∀ k, sumTo f (k + 1) = f 0 + sumTo (fun j ↦ f (j + 1)) k
  | 0 => by simp [sumTo]
  | k + 1 => by
    rw [sumTo, sumTo_succ' f k, sumTo]
    omega

theorem sumTo_const (c : ℕ) : ∀ n, sumTo (fun _ ↦ c) n = n * c
  | 0 => by simp [sumTo]
  | n + 1 => by rw [sumTo, sumTo_const c n, Nat.succ_mul]

theorem loopF_le {n : ℕ} {f : ℕ → ℕ} {c : ℕ} (h : ∀ i < n, f i ≤ c) : loopF n f ≤ loop n c := by
  unfold loopF loop
  have := sumTo_le (f := fun i ↦ f i + step) (c := c + step) fun i hi ↦ by
    have := h i hi
    omega
  omega

theorem loop_mono {n n' c c' : ℕ} (hn : n ≤ n') (hc : c ≤ c') : loop n c ≤ loop n' c' := by
  unfold loop
  have := Nat.mul_le_mul hn (Nat.add_le_add_right hc step)
  omega

theorem ofFn_mono {n n' c c' : ℕ} (hn : n ≤ n') (hc : c ≤ c') : ofFn n c ≤ ofFn n' c' := by
  unfold ofFn arrOfList
  have := loop_mono hn hc
  have := Nat.mul_le_mul_left (7 * A + 4) hn
  omega

/-- The kit at `A = 3`. -/
theorem kit_eq : word = 22 ∧ arrGet = 41 ∧ lam = 223 ∧ natCase = 85 ∧ step = 439 ∧ stop = 249 ∧
    kmul = 214 ∧ eAdd = 153 ∧ eMul = 1305 ∧ eEq = 167 ∧ kInv = 47016 ∧ testBit = 136 ∧
    get = 63 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loop_eq (n c : ℕ) : loop n c = n * (c + 439) + 249 := by
  unfold loop
  rw [kit_eq.2.2.2.2.1, kit_eq.2.2.2.2.2.1]

end Price.Ext

namespace Glue

/-- An operation on two numbers below `2^127`: both fetched, at most twelve limb operations
(`opBody_le_twelve`), the put. -/
def wide : ℕ := 2 * Price.fetch + 12 + Price.put

/-- `Nat.casesOn` on a word (`Rule.caseNat`), both arms `c₀`, `c₁` paid: the test, the
predecessor. -/
def caseNat (c₀ c₁ : ℕ) : ℕ := 2 * wide + Price.case + Price.letIn + c₀ + c₁

/-- A list walk's end: the `case`, the body. -/
def listE : ℕ := Price.case + Price.body

/-- **The constructs' prices**, as numbers (`A = 3`). -/
theorem values :
    Price.fetch = 6 ∧ Price.put = 6 ∧ Price.leaf = 12 ∧ Price.field = 18 ∧ Price.letIn = 12 ∧
      Price.case = 29 ∧ Price.body = 25 ∧ Price.arrSize = 15 ∧ Price.arrGet = 41 ∧
      Price.word = 22 ∧ Price.kMul = 144 ∧ wide = 30 ∧ listE = 54 ∧
      (∀ c₀ c₁, caseNat c₀ c₁ = 101 + c₀ + c₁) ∧
      (∀ n, Price.ctor n = 12 * n + 13) ∧ (∀ n, Price.closure n = 12 * n + 20) ∧
      (∀ n, Price.fields n = 12 * n) ∧ (∀ n, Price.call n = 12 * n + 21) ∧
      (∀ m, Price.capture m = 17 * m) ∧ (∀ n, Price.apply n = 12 * n + 51) := by
  and_intros <;> intros <;>
    simp only [Price.fetch, Price.put, Price.leaf, Price.field, Price.letIn, Price.case,
      Price.body, Price.arrSize, Price.arrGet, Price.word, Price.kMul, wide, listE, caseNat,
      Price.ctor, Price.closure, Price.fields, Price.call, Price.capture, Price.apply, A]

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

/-- **A sum or a bitwise operation on numbers below `2^(64m)`**, its result too: at most `3m`
limb operations. -/
theorem op_le_limbs {o : PrimitiveOperation} {a b m : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ (64 * m))
    (hb : b < 2 ^ (64 * m)) (ho : o = .add ∨ o = .bitwiseOr ∨ o = .bitwiseXor)
    (hr : o = .add → a + b < 2 ^ (64 * m)) :
    Price.op o a b ≤ 2 * Price.fetch + 3 * m + Price.put := by
  have la := Price.limbs_le hm ha
  have lb := Price.limbs_le hm hb
  have hx : a ^^^ b < 2 ^ (64 * m) := Nat.xor_lt_two_pow ha hb
  have lx := Price.limbs_le hm hx
  have ln := Price.limbs_le hm (Nat.lt_of_le_of_lt (Nat.and_le_left (m := b)) ha)
  rcases ho with rfl | rfl | rfl
  · have := Price.limbs_le hm (hr rfl)
    simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega
  · have := Price.limbs_le hm
      (Nat.xor_lt_two_pow hx (Nat.lt_of_le_of_lt (Nat.and_le_left (m := b)) ha))
    simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega
  · simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega

/-- **A sum of numbers below `2^(64m)`**, its result too: at most `m` limb operations. -/
theorem op_add_le_limbs {a b m : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ (64 * m)) (hb : b < 2 ^ (64 * m))
    (hr : a + b < 2 ^ (64 * m)) : Price.op .add a b ≤ 2 * Price.fetch + m + Price.put := by
  have la := Price.limbs_le hm ha
  have lb := Price.limbs_le hm hb
  have lr := Price.limbs_le hm hr
  simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega

/-- **A product of a number below `2^(64m)` by one of two limbs**, its result below `2^(64m)`:
at most `2m` limb operations. -/
theorem op_mul_le_limbs {a b m : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ (64 * m)) (hb : b < 2 ^ 128)
    (hr : a * b < 2 ^ (64 * m)) : Price.op .multiply a b ≤ 2 * Price.fetch + 2 * m + Price.put := by
  have la := Price.limbs_le hm ha
  have lb := Price.limbs_le_two hb
  have lr := Price.limbs_le hm hr
  have := Nat.mul_le_mul la lb
  simp only [Price.op, Price.opBody, Op.price, Op.eval]; omega

end Glue

end

end Cost.Ram
