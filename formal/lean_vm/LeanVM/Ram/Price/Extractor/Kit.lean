module

public import LeanVM.Ram.Rules.Words

/-!
# The extractor's price models: the kit

The price models of the fast extractor's new algorithms (`Price/Extractor/*.lean`) are written by
hand as `f.priceModel`, mirroring `f`'s code as `ram_compile` will price it (`f.price`): by the
same recursion, each branch the sum of its constructs' named prices (`Ram/Price.lean`) and its
callees' models. The later link is `f.price ≤ f.priceModel`, so a model may over-approximate:

* a model reads only the shape of `f`'s arguments (sizes, levels), never their values: a
  scalar on numbers below `2^64` costs `word`, a test the dearer branch;
* a loop's round (`step`) covers every list or index recursion of the library (`Array.ofFn`'s
  `ofFnFrom`, `List.range`, `map`, `filter`, `foldl`, `all`, `any`, `sum`, `take`, `drop`, `++`,
  `getD`, `length`): the dispatch, the element's closure applied (at most `cap` captured values,
  three arguments), a cell, the recursive call, two index operations;
* `K`'s product is a call of the compiled product (`kmul`, `Rule.kMulCall`), `E`'s through its
  limbs (`Rewrite.eMul`), the inverse in `K` Itoh-Tsujii's `72` rounds (`kInv`).

Every constant below is a sum of `Price`'s; `kit_eq` gives their values at `A = 3`.
-/

namespace LeanVM.Ram.Price.Ext

@[expose] public section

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

theorem ofFnF_le {n : ℕ} {f : ℕ → ℕ} {c : ℕ} (h : ∀ i < n, f i ≤ c) : ofFnF n f ≤ ofFn n c := by
  unfold ofFnF ofFn
  have := loopF_le h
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

/-- `ofFn` in closed form. -/
theorem ofFn_eq (n c : ℕ) : ofFn n c = n * (c + 464) + 283 := by
  unfold ofFn loop arrOfList
  rw [kit_eq.2.2.2.2.1, kit_eq.2.2.2.2.2.1, A]
  ring

theorem loop_eq (n c : ℕ) : loop n c = n * (c + 439) + 249 := by
  unfold loop
  rw [kit_eq.2.2.2.2.1, kit_eq.2.2.2.2.2.1]

theorem mapArr_eq (n c : ℕ) : mapArr n c = n * (c + 496) + 312 := by
  unfold mapArr loop arrOfList arrToList
  rw [kit_eq.2.2.2.2.1, kit_eq.2.2.2.2.2.1, A]
  ring

end

end LeanVM.Ram.Price.Ext
