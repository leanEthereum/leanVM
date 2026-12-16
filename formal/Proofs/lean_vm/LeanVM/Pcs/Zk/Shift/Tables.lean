module

public import LeanVM.Pcs.Zk.Iop
public import LeanVM.Pcs.Zk.Mask
import LeanVM.Prover.Mle
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# The tables of a level's rounds

The fold rounds of a level of leanPCS run on a weight table and a lane table (`foldTables`,
`roundCoefficients`). This file proves what the shift lemma needs of them, for all tables.

* **Dot products** as sums over the indices (`dot_eq_sum_range`), on lists in a row
  (`dot_append`) and of linear combinations (`dot_zipWith_lin`).
* **The claim of the rounds** (`tableDot`): if the claim is zero and every coefficient the rounds
  send is zero, the folded weight and the folded lane have a zero dot product
  (`tableDot_foldTables`). A round sends its constant and its quadratic coefficients, and in
  characteristic two the claim gives the linear one.
* **The folded lane is a combination of the lanes** with weights that the challenges fix
  (`foldCoeff`, `getD_foldl_foldPairsA`).
* **A zero lane table** sends zeros (`roundCoefficients_zero`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover Finset

/-! ## Dot products -/

/-- `dot` as the sum of the products. -/
theorem dot_eq_zipWith_sum (a b : List E) : dot a b = (List.zipWith (· * ·) a b).sum := by
  rw [dot, List.sum_eq_foldl]

theorem dot_nil_left (b : List E) : dot [] b = 0 := by simp [dot]

theorem dot_nil_right (a : List E) : dot a [] = 0 := by simp [dot]

theorem dot_cons (x y : E) (a b : List E) : dot (x :: a) (y :: b) = x * y + dot a b := by
  simp only [dot_eq_zipWith_sum, List.zipWith_cons_cons, List.sum_cons]

/-- **`dot` as a sum over the indices** below any `n` that one of the two lists does not
exceed. -/
theorem dot_eq_sum_range : ∀ (a b : List E) (n : ℕ), a.length ≤ n ∨ b.length ≤ n →
    dot a b = ∑ i ∈ range n, a.getD i 0 * b.getD i 0
  | [], b, n, _ => by simp [dot_nil_left]
  | _ :: _, [], n, _ => by simp [dot_nil_right]
  | x :: a, y :: b, 0, h => by simp at h
  | x :: a, y :: b, n + 1, h => by
    rw [dot_cons, dot_eq_sum_range a b n (by simpa using h), sum_range_succ']
    simp [add_comm]

/-- `dot` of lists in a row, the first two of one length. -/
theorem dot_append {a a' : List E} (h : a.length = a'.length) (b b' : List E) :
    dot (a ++ b) (a' ++ b') = dot a a' + dot b b' := by
  simp only [dot_eq_zipWith_sum, List.zipWith_append h, List.sum_append]

/-- `dot` of a combination `c x + d y` of two lists of one length, entry by entry. -/
theorem dot_zipWith_lin (f : E → E → E) (c d : E) (hf : ∀ x y, f x y = c * x + d * y) :
    ∀ (a b l : List E), a.length = b.length →
      dot (List.zipWith f a b) l = c * dot a l + d * dot b l
  | [], [], l, _ => by simp [dot_nil_left]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, [], _ => by simp [dot_nil_right]
  | x :: a, y :: b, z :: l, h => by
    rw [List.zipWith_cons_cons, dot_cons, dot_cons, dot_cons,
      dot_zipWith_lin f c d hf a b l (by simpa using h), hf]
    ring

/-- `dot` of a scaled list, on the left. -/
theorem dot_map_mul_left (c : E) : ∀ (a l : List E), dot (a.map (c * ·)) l = c * dot a l
  | [], l => by simp [dot_nil_left]
  | _ :: _, [] => by simp [dot_nil_right]
  | x :: a, z :: l => by
    rw [List.map_cons, dot_cons, dot_cons, dot_map_mul_left c a l]
    ring

/-- `dot` of a scaled list, on the right. -/
theorem dot_map_mul_right (c : E) : ∀ (a l : List E), dot a (l.map (c * ·)) = c * dot a l
  | [], l => by simp [dot_nil_left]
  | _ :: _, [] => by simp [dot_nil_right]
  | x :: a, z :: l => by
    rw [List.map_cons, dot_cons, dot_cons, dot_map_mul_right c a l]
    ring

/-- `dot` reads the left list up to the length of the right one. -/
theorem dot_take_left (a l : List E) (n : ℕ) (h : l.length ≤ n) : dot (a.take n) l = dot a l := by
  rw [dot_eq_sum_range _ _ n (Or.inr h), dot_eq_sum_range _ _ n (Or.inr h)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (mem_range.mp hi),
    ← List.getD_eq_getElem?_getD]

/-- `dot` of two lists indexed by a range. -/
theorem dot_map_range (n : ℕ) (f g : ℕ → E) :
    dot ((List.range n).map f) ((List.range n).map g) = ∑ i ∈ range n, f i * g i := by
  rw [dot_eq_sum_range _ _ n (Or.inl (by simp))]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ (by simpa using hi')]
  simp

/-- `dot` with a zero list on the left. -/
theorem dot_replicate_zero (n : ℕ) (l : List E) : dot (List.replicate n 0) l = 0 := by
  rw [dot_eq_sum_range _ _ n (Or.inl (by simp))]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simpa using mem_range.mp hi), List.getElem_replicate, zero_mul]

/-- A sum over `R · N` entries, by `N` residues of `R` blocks. -/
theorem sum_range_sum_range (R N : ℕ) (g : ℕ → E) :
    ∑ u ∈ range N, ∑ row ∈ range R, g (row * N + u) = ∑ t ∈ range (R * N), g t := by
  rw [sum_comm, ← Mask.sum_range_mul R N fun row u ↦ g (row * N + u)]
  exact sum_congr rfl fun t _ ↦ by rw [Nat.div_add_mod']

/-! ## The claim of the rounds -/

/-- `Σ_(i < n) w_i p_i`, the claim of the rounds on the tables `w` and `p` of `n` entries. -/
def tableDot (n : ℕ) (w p : Array E) : E := ∑ i ∈ range n, w.getD i 0 * p.getD i 0

/-- The claim after a fold at `r` is the round polynomial at `r`. -/
theorem tableDot_foldPairsA (r : E) (w p : Array E) (n : ℕ) (hw : w.size = 2 * n)
    (hp : p.size = 2 * n) :
    tableDot n (foldPairsA r w) (foldPairsA r p) = polyEval (prodRound (w, p)) r := by
  rw [polyEval_prodRound]
  dsimp only
  rw [tableDot, show w.size / 2 = n by omega]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  rw [LeanVM.Prover.getD_foldPairsA r w (by omega), LeanVM.Prover.getD_foldPairsA r p (by omega)]
  ring

/-- **A round on a zero claim that sends zeros is zero**: the constant and the quadratic
coefficients are sent, and in characteristic two the claim, the sum of the values at `0` and `1`,
is the linear one plus the quadratic one. -/
theorem polyEval_prodRound_eq_zero (w p : Array E) (n : ℕ) (hw : w.size = 2 * n)
    (hwire : ∀ c ∈ wire none (prodRound (w, p)), c = 0) (hclaim : tableDot (2 * n) w p = 0)
    (r : E) : polyEval (prodRound (w, p)) r = 0 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hA : polyEval (prodRound (w, p)) 0 =
      ∑ u ∈ range n, w.getD (2 * u) 0 * p.getD (2 * u) 0 := by
    rw [polyEval_prodRound]
    dsimp only
    rw [show w.size / 2 = n by omega]
    exact sum_congr rfl fun u _ ↦ by ring
  have hB : polyEval (prodRound (w, p)) 1 =
      ∑ u ∈ range n, w.getD (2 * u + 1) 0 * p.getD (2 * u + 1) 0 := by
    rw [polyEval_prodRound]
    dsimp only
    rw [show w.size / 2 = n by omega]
    exact sum_congr rfl fun u _ ↦ by
      linear_combination (2 * w.getD (2 * u) 0 * p.getD (2 * u) 0 +
        w.getD (2 * u) 0 * p.getD (2 * u + 1) 0 + w.getD (2 * u + 1) 0 * p.getD (2 * u) 0) * h2
  have hAB : polyEval (prodRound (w, p)) 0 + polyEval (prodRound (w, p)) 1 = 0 := by
    rw [hA, hB, ← sum_add_distrib]
    exact (Mask.sum_range_two_mul n fun i ↦ w.getD i 0 * p.getD i 0).symm.trans hclaim
  have hl := length_prodRound (w, p)
  rcases hc : prodRound (w, p) with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, l⟩⟩⟩⟩
  all_goals rw [hc] at hl hAB hwire
  all_goals simp at hl
  obtain rfl : c0 = 0 := hwire c0 (by simp [wire])
  obtain rfl : c2 = 0 := hwire c2 (by simp [wire])
  simp only [polyEval_cons', polyEval_nil'] at hAB ⊢
  have hc1 : c1 = 0 := by linear_combination hAB
  rw [hc1]
  ring

/-- **The claim stays zero through rounds that send zeros**: after fold rounds on a zero claim
whose coefficients on the wire are all zero, the folded weight and the folded lane have a zero dot
product. -/
theorem tableDot_foldTables : ∀ (alphas : List E) (w p : Array E) (n : ℕ),
    w.size = n * 2 ^ alphas.length → p.size = n * 2 ^ alphas.length →
    (∀ c ∈ roundCoefficients (w, p) alphas, c = 0) → tableDot (n * 2 ^ alphas.length) w p = 0 →
      tableDot n (foldTables (w, p) alphas).1 (foldTables (w, p) alphas).2 = 0
  | [], w, p, n, _, _, _, h => by simpa [foldTables] using h
  | alpha :: alphas, w, p, n, hw, hp, hc, h => by
    have e : n * 2 ^ (alpha :: alphas).length = 2 * (n * 2 ^ alphas.length) := by
      rw [List.length_cons, pow_succ]
      ring
    rw [e] at hw hp h
    have hc' : ∀ c ∈ wire none (prodRound (w, p)) ++
        roundCoefficients (prodFold (w, p) alpha) alphas, c = 0 := hc
    exact tableDot_foldTables alphas (foldPairsA alpha w) (foldPairsA alpha p) n
      (by rw [Mask.size_foldPairsA, hw]; omega) (by rw [Mask.size_foldPairsA, hp]; omega)
      (fun c hm ↦ hc' c (List.mem_append_right _ hm))
      (by
        rw [tableDot_foldPairsA alpha w p _ hw hp]
        exact polyEval_prodRound_eq_zero w p _ hw
          (fun c hm ↦ hc' c (List.mem_append_left _ hm)) h alpha)

/-- The folded tables of `n · 2^k` entries have `n` entries after `k` folds. -/
theorem size_foldTables : ∀ (alphas : List E) (w p : Array E) (n : ℕ),
    w.size = n * 2 ^ alphas.length → p.size = n * 2 ^ alphas.length →
      (foldTables (w, p) alphas).1.size = n ∧ (foldTables (w, p) alphas).2.size = n
  | [], w, p, n, hw, hp =>
    show w.size = n ∧ p.size = n from ⟨by simpa using hw, by simpa using hp⟩
  | alpha :: alphas, w, p, n, hw, hp => by
    have e : n * 2 ^ (alpha :: alphas).length = 2 * (n * 2 ^ alphas.length) := by
      rw [List.length_cons, pow_succ]
      ring
    rw [e] at hw hp
    exact size_foldTables alphas (foldPairsA alpha w) (foldPairsA alpha p) n
      (by rw [Mask.size_foldPairsA, hw]; omega) (by rw [Mask.size_foldPairsA, hp]; omega)

/-- `k` rounds send `2k` coefficients. -/
theorem length_roundCoefficients : ∀ (alphas : List E) (tables : Array E × Array E),
    (roundCoefficients tables alphas).length = 2 * alphas.length
  | [], _ => rfl
  | alpha :: alphas, tables => by
    rw [roundCoefficients, List.length_append, length_roundCoefficients alphas]
    simp [wire, length_prodRound]
    omega

/-! ## The folded lane is a combination of the lanes -/

/-- **The weight of lane `u` in a fold** at `alphas`: `eq(alphas, u)`, lowest bit first. -/
def foldCoeff : List E → ℕ → E
  | [], _ => 1
  | alpha :: alphas, u => (if u % 2 = 0 then 1 + alpha else alpha) * foldCoeff alphas (u / 2)

/-- The folded lane table does not depend on the weights. -/
theorem foldTables_snd (w p : Array E) (alphas : List E) :
    (foldTables (w, p) alphas).2 = alphas.foldl (fun table alpha ↦ foldPairsA alpha table) p := by
  induction alphas generalizing w p with
  | nil => rfl
  | cons alpha alphas ih => exact ih _ _

/-- **A table folded at `alphas`**: entry `e` is the combination of the `2^k` entries of its
block, entry `u` with the weight `foldCoeff alphas u`. -/
theorem getD_foldl_foldPairsA : ∀ (alphas : List E) (p : Array E) (n : ℕ),
    p.size = n * 2 ^ alphas.length → ∀ e < n,
      (alphas.foldl (fun table alpha ↦ foldPairsA alpha table) p).getD e 0 =
        ∑ u ∈ range (2 ^ alphas.length),
          foldCoeff alphas u * p.getD (e * 2 ^ alphas.length + u) 0
  | [], p, n, _, e, _ => by simp [foldCoeff]
  | alpha :: alphas, p, n, hp, e, he => by
    have hsize : p.size = 2 * (n * 2 ^ alphas.length) := by
      rw [hp, List.length_cons, pow_succ]
      ring
    rw [List.foldl_cons, getD_foldl_foldPairsA alphas (foldPairsA alpha p) n
        (by rw [Mask.size_foldPairsA, hsize]; omega) e he,
      List.length_cons, pow_succ', Mask.sum_range_two_mul]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' := mem_range.mp hu
    have hlt : e * 2 ^ alphas.length + u < p.size / 2 := by
      rw [hsize, Nat.mul_div_cancel_left _ (by norm_num)]
      calc e * 2 ^ alphas.length + u < e * 2 ^ alphas.length + 2 ^ alphas.length := by omega
        _ = (e + 1) * 2 ^ alphas.length := by ring
        _ ≤ n * 2 ^ alphas.length := Nat.mul_le_mul_right _ (by omega)
    have c0 : foldCoeff (alpha :: alphas) (2 * u) = (1 + alpha) * foldCoeff alphas u := by
      rw [foldCoeff, ite_eq_left (by omega), show 2 * u / 2 = u by omega]
    have c1 : foldCoeff (alpha :: alphas) (2 * u + 1) = alpha * foldCoeff alphas u := by
      rw [foldCoeff, ite_eq_right (by omega), show (2 * u + 1) / 2 = u by omega]
    rw [LeanVM.Prover.getD_foldPairsA alpha p hlt, c0, c1,
      show 2 * (e * 2 ^ alphas.length + u) = e * (2 * 2 ^ alphas.length) + 2 * u by ring,
      show e * (2 * 2 ^ alphas.length) + 2 * u + 1 =
        e * (2 * 2 ^ alphas.length) + (2 * u + 1) by ring]
    ring

/-! ## A zero lane table -/

/-- A fold of a zero table is zero. -/
theorem getD_foldPairsA_zero (r : E) (p : Array E) (hp : ∀ i, p.getD i 0 = 0) (i : ℕ) :
    (foldPairsA r p).getD i 0 = 0 := by
  by_cases hi : i < p.size / 2
  · rw [LeanVM.Prover.getD_foldPairsA r p hi, hp, hp]
    ring
  · simp [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (show (foldPairsA r p).size ≤ i by rw [Mask.size_foldPairsA]; omega)]

/-- The round polynomial on a zero lane table is zero. -/
theorem prodRound_zero (w p : Array E) (hp : ∀ i, p.getD i 0 = 0) :
    ∀ c ∈ prodRound (w, p), c = 0 := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hj3 : j < 3 := by rwa [length_prodRound] at hj
  rw [← List.getD_eq_getElem _ 0 hj, getD_prodRound]
  refine sum_eq_zero fun u _ ↦ ?_
  simp only [hp]
  interval_cases j <;> simp

/-- The coefficients on the wire of a zero polynomial are zero. -/
theorem wire_none_zero (l : List E) (h : ∀ c ∈ l, c = 0) : ∀ c ∈ wire none l, c = 0 := by
  intro c hc
  simp only [wire, List.mem_cons] at hc
  rcases hc with rfl | hc
  · cases l with
    | nil => rfl
    | cons x l => exact h x (by simp)
  · exact h c (List.mem_of_mem_drop hc)

/-- **The rounds on a zero lane table send zeros.** -/
theorem roundCoefficients_zero : ∀ (alphas : List E) (w p : Array E), (∀ i, p.getD i 0 = 0) →
    ∀ c ∈ roundCoefficients (w, p) alphas, c = 0
  | [], _, _, _, c, hc => by simp [roundCoefficients] at hc
  | alpha :: alphas, w, p, hp, c, hc => by
    have hc' : c ∈ wire none (prodRound (w, p)) ++
        roundCoefficients (prodFold (w, p) alpha) alphas := hc
    rcases List.mem_append.mp hc' with h | h
    · exact wire_none_zero _ (prodRound_zero w p hp) c h
    · exact roundCoefficients_zero alphas _ _ (getD_foldPairsA_zero alpha p hp) c h

end LeanPcs

end
