module

public import LeanVM.Ram.Rules.Words
public import LeanVM.Ram.Dict
public import LeanVM.Guest.DecodeR.Tables

/-!
# The fast decoder's prices: the shared pieces

The fast decoder (`Guest/DecodeR/*.lean`) on the RAM, priced before the compiler (`ram_compile`)
emits each function's `f.price`: here by hand, `f.priceModel`, mirroring `f`'s code (the same
recursion, each construct at its constant of `Ram/Price.lean`, each callee at its model); the
later link is `f.price ≤ f.priceModel`. A model over-approximates where the compiled shape is not
known: a call where the compiler may inline, both arms of a short-circuit or of a `Nat.casesOn`.

**Words.** The decoder's dictionary holds words plus one (the lane table's indices, the entry
map's lanes), and every key but the entry map's is a lane key (below `2^67`). So an operation on a
dictionary's value, a lane, an index, a count or an offset is priced `Glue.wide`, an operation on
numbers below `2^127` (`Glue.op_le_wide`), and a read or a write at a lane key is priced at the
largest one. The link holds on such a dictionary.

Here: the RAM's dictionary as the decoder's (`DictLike Dict`), the glue's prices (`Glue`, their
values `Glue.values`), the list walks (`listP`, `rangeP`), and `a^n` by squaring
(`Cost.powSq.priceModel`, a round per bit of `n`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)

@[expose] public section

/-- **The RAM's dictionary is a decoder's dictionary.** -/
instance : Guest.DecodeR.DictLike Dict :=
  ⟨.empty, Dict.get, Dict.set, Dict.get_empty, fun d k v k' ↦
    (d.get_set k v k').trans (if_congr eq_comm rfl rfl)⟩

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

/-- `compare a b` on numbers below `2^127` (`compareOfLessAndEq`): two comparisons, two
`case`s. -/
def cmp : ℕ := Price.call 2 + 2 * wide + 2 * Price.case + Price.body

/-- A field of an entry of one of the guest's tables (`glob.sig j`, `preTable`): a call, the
array's entry, the field. -/
def tab : ℕ := Price.call 2 + Price.arrGet + Price.field + Price.body

/-- One element of `List.map`: the closure applied, the cons, the recursive call, the `case`. -/
def mapS : ℕ :=
  Price.apply 1 + Price.ctor 2 + Price.call 2 + Price.case + Price.fields 2 + Price.body

/-- One element of `List.all` (and of `List.findSome?`): the closure applied, the `&&`, the
recursive call, the `case`. -/
def allS : ℕ :=
  Price.apply 1 + Price.case + Price.call 2 + Price.case + Price.fields 2 + Price.body

/-- One element of `List.foldl`: the closure applied, the recursive call, the `case`. -/
def foldS : ℕ := Price.apply 2 + Price.call 3 + Price.case + Price.fields 2 + Price.body

/-- A list walk's end: the `case`, the body. -/
def listE : ℕ := Price.case + Price.body

/-- **The constructs' prices**, as numbers (`A = 3`). -/
theorem values :
    Price.fetch = 6 ∧ Price.put = 6 ∧ Price.leaf = 12 ∧ Price.field = 18 ∧ Price.letIn = 12 ∧
      Price.case = 29 ∧ Price.body = 25 ∧ Price.arrSize = 15 ∧ Price.arrGet = 41 ∧
      Price.word = 22 ∧ Price.kMul = 144 ∧ wide = 30 ∧ kMul = 214 ∧ optGetD = 148 ∧
      eEq = 237 ∧ isInK = 40 ∧ cmp = 188 ∧ tab = 129 ∧ mapS = 223 ∧ allS = 215 ∧
      foldS = 210 ∧ listE = 54 ∧ (∀ c₀ c₁, caseNat c₀ c₁ = 101 + c₀ + c₁) ∧
      (∀ n, Price.ctor n = 12 * n + 13) ∧ (∀ n, Price.closure n = 12 * n + 20) ∧
      (∀ n, Price.fields n = 12 * n) ∧ (∀ n, Price.call n = 12 * n + 21) ∧
      (∀ m, Price.capture m = 17 * m) ∧ (∀ n, Price.apply n = 12 * n + 51) := by
  and_intros <;> intros <;>
    simp only [Price.fetch, Price.put, Price.leaf, Price.field, Price.letIn, Price.case,
      Price.body, Price.arrSize, Price.arrGet, Price.word, Price.kMul, wide, kMul, optGetD, eEq,
      isInK, cmp, tab, mapS, allS, foldS, listE, caseNat, Price.ctor, Price.closure,
      Price.fields, Price.call, Price.capture, Price.apply, A]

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

end Glue

/-- **A list walked by a recursive function**: `pf x` for each element `x` above the walk's own
`s`, `e` at its end (`List.map`: `Glue.mapS`, `List.all`: `Glue.allS`). -/
def listP {α : Type} (s e : ℕ) (pf : α → ℕ) : List α → ℕ
  | [] => e
  | x :: xs => pf x + s + listP s e pf xs

theorem listP_le {α : Type} {s e c : ℕ} {pf : α → ℕ} :
    ∀ {l : List α}, (∀ x ∈ l, pf x ≤ c) → listP s e pf l ≤ (c + s) * l.length + e
  | [], _ => by simp [listP]
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := listP_le (s := s) (e := e) (l := xs) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [listP, List.length_cons, Nat.mul_succ]
    omega

/-- **`List.range n`** (`List.range.loop`): per number the test, the predecessor, the cons, the
recursive call. -/
def rangeP : ℕ → ℕ
  | 0 => Price.call 2 + Glue.caseNat 0 0 + 2 * Price.body
  | n + 1 => rangeP n + Glue.caseNat 0 (Price.ctor 2 + Price.call 2) + Price.body

theorem rangeP_eq : ∀ n, rangeP n = 208 * n + 196
  | 0 => by simp only [rangeP, Glue.values]
  | n + 1 => by
    rw [rangeP, rangeP_eq n]
    simp only [Glue.values]
    omega

/-- One round of `powSq a n` (`Cost/Rules.lean`, `a ^ n` by squaring): `n`'s test, its half, its
parity and its test, both products, the recursive call, the `let`, two `if`s. -/
def powSqStep : ℕ :=
  4 * Glue.wide + 2 * Glue.kMul + Price.call 2 + Price.letIn + 2 * Price.case + Price.body

/-- `powSq a 0`: the test, the `if`, the body. -/
def powSqEnd : ℕ := Glue.wide + Price.case + Price.body

theorem powSq_values : powSqStep = 688 ∧ powSqEnd = 84 := by
  refine ⟨?_, ?_⟩ <;> simp only [powSqStep, powSqEnd, Glue.values]

end

end LeanVM.Ram

namespace LeanVM.Cost

open LeanVM.Ram

@[expose] public section

/-- **`powSq a n`**, by its recursion on `n / 2`: a round per bit of `n`. -/
def powSq.priceModel (n : ℕ) : ℕ :=
  if n = 0 then powSqEnd else powSq.priceModel (n / 2) + powSqStep
termination_by n
decreasing_by omega

/-- **Below `2^W`, at most `W` rounds.** -/
theorem powSq.priceModel_le :
    ∀ (W n : ℕ), n < 2 ^ W → powSq.priceModel n ≤ W * powSqStep + powSqEnd
  | 0, n, h => by
    rw [powSq.priceModel]
    split_ifs <;> omega
  | W + 1, n, h => by
    rw [powSq.priceModel]
    split_ifs with hn
    · rw [Nat.succ_mul]; omega
    · have := powSq.priceModel_le W (n / 2) (by rw [Nat.pow_succ] at h; omega)
      rw [Nat.succ_mul]; omega

/-- **An offset below `2^7`**: at most `4900`. -/
theorem powSq.priceModel_le_seven {n : ℕ} (h : n < 2 ^ 7) : powSq.priceModel n ≤ 4900 := by
  have := powSq.priceModel_le 7 n h
  rw [powSq_values.1, powSq_values.2] at this
  omega

end

end LeanVM.Cost
