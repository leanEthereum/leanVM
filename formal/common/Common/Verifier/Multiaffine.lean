module

public import Common.Statement.Stack
import Common.ToMathlib.List
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Multiaffine weights

`IsMultiaffine` (`Common/Statement/Stack.lean`) is closed under sums and scalar multiples
(`IsMultiaffine.add`, `IsMultiaffine.const_mul`, `IsMultiaffine.sum`), and restricts to a
coordinate (`IsMultiaffine.head`) and a suffix (`IsMultiaffine.append`); a product of affine
factors is multiaffine (`isMultiaffine_prod`), so the equality weight `eqEval z` is
(`isMultiaffine_eqEval`).
-/

namespace LeanVM.Protocol.IsMultiaffine

open LeanVM.Parameters

@[expose] public section

variable {n : ℕ} {Φ Ψ : List E → E}

/-- Affine in the first coordinate. -/
theorem head (hΦ : IsMultiaffine (n + 1) Φ) (r : List E) (hr : r.length = n) (X : E) :
    Φ (X :: r) = (1 - X) * Φ (0 :: r) + X * Φ (1 :: r) := by
  have := hΦ (0 :: r) (by simp [hr]) 0 (Nat.succ_pos n) X
  simpa using this

/-- Binding a prefix keeps the weight multiaffine. -/
theorem append {m : ℕ} (hΦ : IsMultiaffine (m + n) Φ) (pre : List E) (hpre : pre.length = m) :
    IsMultiaffine n fun r ↦ Φ (pre ++ r) := by
  intro l hl k hk X
  have h := hΦ (pre ++ l) (by simp [hl, hpre]) (pre.length + k) (by omega) X
  simpa [List.set_append_right _ _ (Nat.le_add_right _ _)] using h

/-- Sums of multiaffine weights are multiaffine. -/
theorem add (hΦ : IsMultiaffine n Φ) (hΨ : IsMultiaffine n Ψ) :
    IsMultiaffine n fun r ↦ Φ r + Ψ r := by
  intro l hl k hk X
  simp only [hΦ l hl k hk X, hΨ l hl k hk X]
  ring

/-- Scalar multiples of multiaffine weights are multiaffine. -/
theorem const_mul (hΦ : IsMultiaffine n Φ) (c : E) : IsMultiaffine n fun r ↦ c * Φ r := by
  intro l hl k hk X
  simp only [hΦ l hl k hk X]
  ring

/-- Constants are multiaffine. -/
theorem const (c : E) : IsMultiaffine n fun _ ↦ c := by
  intro l _ k _ X
  ring

/-- Zero is multiaffine. -/
theorem zero : IsMultiaffine n fun _ ↦ 0 := const 0

/-- Finite sums of multiaffine weights are multiaffine. -/
theorem sum {ι : Type*} (s : Finset ι) (Φs : ι → List E → E)
    (h : ∀ i ∈ s, IsMultiaffine n (Φs i)) : IsMultiaffine n fun r ↦ ∑ i ∈ s, Φs i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end
end LeanVM.Protocol.IsMultiaffine

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Products of affine factors -/

/-- A function of one variable is affine. -/
def IsAffine1 (f : E → E) : Prop := ∀ X, f X = (1 - X) * f 0 + X * f 1

theorem getD_set (l : List E) {k : ℕ} (hk : k < l.length) (i : ℕ) (X : E) :
    (l.set k X).getD i 0 = if i = k then X else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- **Products of affine factors are multiaffine.** -/
theorem isMultiaffine_prod (n : ℕ) (f : ℕ → E → E) (hf : ∀ i, IsAffine1 (f i)) :
    IsMultiaffine n fun l ↦ ∏ i : Fin n, f i (l.getD i 0) := by
  intro l hl k hk X
  have key : ∀ Y, ∏ i : Fin n, f i ((l.set k Y).getD i 0) =
      f k Y * ∏ i ∈ univ.erase (⟨k, hk⟩ : Fin n), f i (l.getD i 0) := by
    intro Y
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨k, hk⟩ : Fin n))]
    congr 1
    · rw [getD_set l (hl ▸ hk)]; simp
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [getD_set l (hl ▸ hk)]
      have : (i : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [this]
  simp only [key]
  rw [hf k X]
  ring

/-! ## The out-of-domain weight -/

/-- `eq_eval(z, x)` is the product of its coordinate factors. -/
theorem eqEval_eq_prod (z x : List E) (h : x.length = z.length) :
    eqEval z x = ∏ i : Fin z.length, (1 + z.getD i 0 + x.getD i 0) := by
  rw [eqEval, List.foldl_mul_eq_mul_prod, one_mul]
  induction z generalizing x with
  | nil => simp
  | cons a z ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.zipWith_cons_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
        Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [ih x (by simpa using h)]

/-- `eq_eval(z, ·)` is multiaffine on `|z|` coordinates. -/
theorem isMultiaffine_eqEval (z : List E) : IsMultiaffine z.length (eqEval z) := by
  have hp := isMultiaffine_prod z.length (fun i X ↦ 1 + z.getD i 0 + X) fun i X ↦ by ring
  intro l hl k hk X
  rw [eqEval_eq_prod z _ (by simp [hl]), eqEval_eq_prod z _ (by simp [hl]),
    eqEval_eq_prod z _ (by simp [hl])]
  exact hp l hl k hk X

end
end LeanVM.Protocol.Whir.Sound
