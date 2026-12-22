module

public import Spec.Prover.KeccakLayer
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.CharP.Two

/-!
# Loops, scripts and coefficient lists

The facts about the statement's prover vocabulary that the model's equivalence uses:

* `ring2`: `ring` in characteristic two;
* `sumRange_eq`: the loop is the sum;
* `Script.bind_assoc`, `Script.bind_ret`: scripts are a monad;
* `getD_addCoeffs`, `sumCoeffs_four`: coefficient lists add entrywise;
* `getD_ofFn`: arrays built by `Array.ofFn`, read.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-! ## Characteristic two -/

theorem add_self_E (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- A numeral of `E` is its parity. -/
theorem ofNat_E (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : E) = if n % 2 = 0 then 0 else 1 := rfl

/-- `ring` in characteristic two: normalize, reduce the numerals to their parity, normalize
again. -/
macro "ring2" : tactic =>
  `(tactic| first
    | ring1
    | (ring_nf
       simp (config := { failIfUnchanged := false }) only [ofNat_E, Nat.reduceMod,
         Nat.succ_ne_zero, ite_true, ite_false, reduceIte, mul_one, mul_zero, one_mul, zero_mul,
         add_zero, zero_add]
       try ring_nf))

/-- The loop is the sum. -/
theorem sumRange_eq (n : ℕ) (f : ℕ → E) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rw [sumRange, Nat.fold_zero, Finset.sum_range_zero]
  | succ n ih =>
    simp only [sumRange] at ih ⊢
    rw [Nat.fold_succ, ih, Finset.sum_range_succ]

/-- An array built by `Array.ofFn`, read. -/
theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> simp_all

theorem getD_ofFn_lt {α : Type} {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [getD_ofFn, dite_eq_left h]

/-- An entry past the end of an array is the default. -/
theorem getD_of_le {α : Type} (a : Array α) {i : ℕ} (h : a.size ≤ i) (d : α) : a.getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-! ## Scripts -/

namespace Script

variable {α β γ : Type}

theorem bind_assoc (x : Script α) (f : α → Script β) (g : β → Script γ) :
    (x.bind f).bind g = x.bind fun a ↦ (f a).bind g := by
  induction x with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

theorem bind_ret (x : Script α) : x.bind Script.ret = x := by
  induction x with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

theorem ret_bind (a : α) (f : α → Script β) : (Script.ret a).bind f = f a := rfl

/-- Two continuations that agree give the same script. -/
theorem bind_congr {x : Script α} {f g : α → Script β} (h : ∀ a, f a = g a) :
    x.bind f = x.bind g := by
  rw [funext h]

end Script

/-! ## Coefficient lists -/

theorem getD_addCoeffs :
    ∀ (a b : List E) (j : ℕ), (addCoeffs a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b, j => by simp [addCoeffs]
  | _ :: _, [], j => by simp [addCoeffs]
  | _ :: _, _ :: _, 0 => by simp [addCoeffs]
  | _ :: a, _ :: b, j + 1 => by
    simp only [addCoeffs, List.getD_cons_succ]
    exact getD_addCoeffs a b j

/-- **A sum of four-coefficient lists** is the list of the four sums. -/
theorem sumCoeffs_four (n : ℕ) (a b c d : ℕ → E) :
    sumCoeffs 4 n (fun i ↦ [a i, b i, c i, d i]) =
      [∑ i ∈ Finset.range n, a i, ∑ i ∈ Finset.range n, b i, ∑ i ∈ Finset.range n, c i,
        ∑ i ∈ Finset.range n, d i] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih]
    simp only [addCoeffs, Finset.sum_range_succ]

/-- **A sum of three-coefficient lists** is the list of the three sums. -/
theorem sumCoeffs_three (n : ℕ) (a b c : ℕ → E) :
    sumCoeffs 3 n (fun i ↦ [a i, b i, c i]) =
      [∑ i ∈ Finset.range n, a i, ∑ i ∈ Finset.range n, b i, ∑ i ∈ Finset.range n, c i] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih]
    simp only [addCoeffs, Finset.sum_range_succ]

theorem mulLine_three (a₀ a₁ x y z : E) :
    mulLine a₀ a₁ [x, y, z] = [a₀ * x, a₀ * y + a₁ * x, a₀ * z + a₁ * y, a₁ * z] := by
  simp only [mulLine, scaleCoeffs, List.map_cons, List.map_nil, addCoeffs, add_zero]

theorem scaleCoeffs_three (s x y z : E) : scaleCoeffs s [x, y, z] = [s * x, s * y, s * z] := rfl

end

end ProverAsm.Model.KeccakGkr.Layer
