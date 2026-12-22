module

public import ProverAsm.Model.Table.Poly
import Mathlib.Tactic.Ring

/-!
# The high folds evaluate the extension

The specification folds a table's columns highest coordinate first (`foldHigh`), the challenges
`χ_{τ-1}, …, χ_0` in turn (`foldDown`), while `mle_eval` (`mleK`) folds the lowest first. Both
reach the extension at `χ_{<τ}` (`mleA_foldDown`): a high fold commutes with a low one
(`foldPairsA_foldHigh`).
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover

/-- The coordinates `lo + k - 1, …, lo` of `a` fixed at `χ`, the highest first. -/
def foldDown (chi : List E) (lo : Nat) : Nat → Array E → Array E
  | 0, a => a
  | k + 1, a => foldDown chi lo k (foldHigh (chi.getD (lo + k) 0) a)

theorem foldDown_succ' (chi : List E) (lo : Nat) :
    ∀ (k : Nat) (a : Array E),
      foldDown chi lo (k + 1) a = foldHigh (chi.getD lo 0) (foldDown chi (lo + 1) k a)
  | 0, a => by simp [foldDown]
  | k + 1, a => by
    rw [foldDown, foldDown_succ' chi lo k, foldDown, show lo + 1 + k = lo + (k + 1) by omega]

theorem foldDown_congr {chi chi' : List E} {lo : Nat} :
    ∀ {k : Nat}, (∀ j, lo ≤ j → j < lo + k → chi.getD j 0 = chi'.getD j 0) →
      ∀ a, foldDown chi lo k a = foldDown chi' lo k a
  | 0, _, a => rfl
  | k + 1, h, a => by
    rw [foldDown, foldDown, h (lo + k) (by omega) (by omega)]
    exact foldDown_congr (fun j h1 h2 ↦ h j h1 (by omega)) _

theorem size_foldDown (chi : List E) (lo : Nat) :
    ∀ (k : Nat) (a : Array E), (foldDown chi lo k a).size = a.size / 2 ^ k
  | 0, a => by simp [foldDown]
  | k + 1, a => by rw [foldDown, size_foldDown, size_foldHigh, Nat.div_div_eq_div_mul, pow_succ,
      Nat.mul_comm]

theorem getD_foldPairsA (r : E) (t : Array E) {i : Nat} (hi : i < t.size / 2) :
    (foldPairsA r t).getD i 0 = t.getD (2 * i) 0 * (1 + r) + t.getD (2 * i + 1) 0 * r := by
  simp only [foldPairsA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, Option.getD_some,
    dite_true]
  rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
  rfl

theorem size_foldPairsA (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

theorem array_ext_getD {a b : Array E} (hs : a.size = b.size)
    (h : ∀ i < a.size, a.getD i 0 = b.getD i 0) : a = b :=
  Array.ext hs fun i h1 h2 ↦ by
    have := h i h1
    simpa [Array.getD_eq_getD_getElem?, h1, h2] using this

/-- A low fold and a high fold commute, on at least four entries. -/
theorem foldPairsA_foldHigh (r c : E) (a : Array E) (j : Nat) (ha : a.size = 2 ^ (j + 2)) :
    foldPairsA r (foldHigh c a) = foldHigh c (foldPairsA r a) := by
  have h1 : (foldHigh c a).size = 2 ^ (j + 1) := by rw [size_foldHigh, ha, pow_succ]; simp
  have h2 : (foldPairsA r a).size = 2 ^ (j + 1) := by rw [size_foldPairsA, ha, pow_succ]; simp
  have hj : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  have hj1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  refine array_ext_getD (by simp only [size_foldPairsA, size_foldHigh]) fun i hi ↦ ?_
  simp only [size_foldPairsA, size_foldHigh, ha, hj] at hi
  rw [getD_foldPairsA r (foldHigh c a) (by simp only [size_foldHigh, ha, hj]; omega),
    getD_foldHigh c (foldPairsA r a) (by simp only [size_foldPairsA, ha, hj]; omega),
    getD_foldHigh c a (by rw [ha, hj]; omega), getD_foldHigh c a (by rw [ha, hj]; omega),
    getD_foldPairsA r a (by rw [ha, hj]; omega), getD_foldPairsA r a (by rw [ha, hj]; omega),
    size_foldPairsA, ha, hj]
  have e3 : 2 * i + 4 * 2 ^ j / 2 = 2 * (i + 4 * 2 ^ j / 2 / 2) := by omega
  have e4 : 2 * i + 1 + 4 * 2 ^ j / 2 = 2 * (i + 4 * 2 ^ j / 2 / 2) + 1 := by omega
  rw [e3, e4]
  ring

theorem foldl_foldPairsA_foldHigh (c : E) :
    ∀ (p : List E) (a : Array E), a.size = 2 ^ (p.length + 1) →
      p.foldl (fun cur r ↦ foldPairsA r cur) (foldHigh c a) =
        foldHigh c (p.foldl (fun cur r ↦ foldPairsA r cur) a)
  | [], a, _ => rfl
  | r :: p, a, ha => by
    simp only [List.foldl_cons]
    have ha' : (foldPairsA r a).size = 2 ^ (p.length + 1) := by
      rw [size_foldPairsA, ha, List.length_cons, pow_succ]; simp
    rw [foldPairsA_foldHigh r c a p.length (by simpa using ha),
      foldl_foldPairsA_foldHigh c p _ ha']

/-- Extending at `p ++ [c]` is fixing the highest coordinate at `c`, then extending at `p`. -/
theorem mleA_snoc (a : Array E) (p : List E) (c : E) (ha : a.size = 2 ^ (p.length + 1)) :
    mleA a (p ++ [c]) = mleA (foldHigh c a) p := by
  unfold mleA
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_foldPairsA_foldHigh c p a ha]
  set b := p.foldl (fun cur r ↦ foldPairsA r cur) a
  have hb : b.size = 2 := by
    have : ∀ (q : List E) (a : Array E) (k : Nat), a.size = 2 ^ (q.length + k) →
        (q.foldl (fun cur r ↦ foldPairsA r cur) a).size = 2 ^ k := by
      intro q
      induction q with
      | nil => intro a k h; simpa using h
      | cons r q ih =>
        intro a k h
        simp only [List.foldl_cons]
        exact ih _ _ (by rw [size_foldPairsA, h, List.length_cons,
          show q.length + 1 + k = (q.length + k) + 1 by omega, pow_succ]; simp)
    simpa using this p a 1 ha
  rw [getD_foldPairsA c b (by omega), getD_foldHigh c b (by omega), hb]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceDiv]
  ring

/-- **`mle_eval` is the high folds' last entry.** -/
theorem mleA_foldDown (chi : List E) :
    ∀ (tau : Nat), tau ≤ chi.length → ∀ (a : Array E), a.size = 2 ^ tau →
      mleA a (chi.take tau) = (foldDown chi 0 tau a).getD 0 0
  | 0, _, a, _ => by simp [mleA, foldDown]
  | tau + 1, h, a, ha => by
    rw [take_succ_eq (by omega), mleA_snoc a _ _ (by simpa [List.length_take, min_eq_left (by omega : tau ≤ chi.length)] using ha),
      foldDown, Nat.zero_add]
    exact mleA_foldDown chi tau (by omega) _ (by rw [size_foldHigh, ha, pow_succ]; simp)

end ProverAsm.Model.Table

end
