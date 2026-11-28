/-
  Rv64mc.Proof.Whir.RingCoefficientsW.Model

  `Model.ringCoefficientsRust` as the compiled loops compute it. `cacc f g t` is the coefficients and the powers after
  `t` passes (`step` per `f_p`), so the coefficients are `(cacc f g 8).1` for eight `f`s (`coeffs_eq`); within a pass,
  `prodsPart a fP j` is the coefficients with the first `j` products appended, and `frobsPart w j` the powers with
  the first `j` replaced by their Frobenius images.

  ## Main definitions

  * `step`, `cacc`, `prodsPart`, `frobsPart`

  ## Main results

  * `coeffs_eq`, `cacc_succ`, `length_cacc2`, `length_cacc1`, `prodsPart_succ`, `prodsPart_full`, `frobsPart_set`,
    `frobsPart_zero`, `frobsPart_full`, `getElem_frobsPart`
-/

import Rv64mc.Model.RingSwitch

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open LeanVM.Parameters

/-- One pass over `f_p`: the products `f_p * g_b` appended, every power raised by `frobenius_8(·, 1)`. -/
def step (a : List E × List E) (fP : E) : List E × List E :=
  (a.1 ++ a.2.map (fP * ·), a.2.map (Model.frobenius8Rust · 1))

/-- The coefficients and the powers after `t` passes. -/
def cacc (f g : List E) (t : Nat) : List E × List E := (f.take t).foldl step ([], g)

theorem coeffs_eq {f : List E} (g : List E) (hf : f.length = 8) : Model.ringCoefficientsRust f g = (cacc f g 8).1 := by
  rw [cacc, List.take_of_length_le (by omega)]; rfl

theorem cacc_succ {f : List E} (g : List E) {t : Nat} (ht : t < f.length) :
    cacc f g (t + 1) = step (cacc f g t) f[t] := by
  rw [cacc, List.take_succ_eq_append_getElem ht, List.foldl_append]; rfl

theorem length_cacc2 (f g : List E) (t : Nat) : (cacc f g t).2.length = g.length := by
  rw [cacc]
  generalize f.take t = l
  suffices ∀ a : List E × List E, (l.foldl step a).2.length = a.2.length from this _
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp [step]

/-- The coefficients with the first `j` products by `fP` appended. -/
def prodsPart (a : List E × List E) (fP : E) (j : Nat) : List E := a.1 ++ (a.2.take j).map (fP * ·)

theorem prodsPart_succ (a : List E × List E) (fP : E) {j : Nat} (hj : j < a.2.length) :
    prodsPart a fP (j + 1) = prodsPart a fP j ++ [fP * a.2[j]] := by
  rw [prodsPart, prodsPart, List.take_succ_eq_append_getElem hj, List.map_append, List.append_assoc]; rfl

theorem prodsPart_zero (a : List E × List E) (fP : E) : prodsPart a fP 0 = a.1 := by
  simp [prodsPart]

theorem prodsPart_full (a : List E × List E) (fP : E) : prodsPart a fP a.2.length = (step a fP).1 := by
  rw [prodsPart, List.take_length]; rfl

theorem length_prodsPart (a : List E × List E) (fP : E) {j : Nat} (hj : j ≤ a.2.length) :
    (prodsPart a fP j).length = a.1.length + j := by
  simp [prodsPart, List.length_take, Nat.min_eq_left hj]

/-- The powers with the first `j` raised by `frobenius_8(·, 1)`. -/
def frobsPart (w : List E) (j : Nat) : List E := (w.take j).map (Model.frobenius8Rust · 1) ++ w.drop j

theorem length_frobsPart (w : List E) (j : Nat) : (frobsPart w j).length = w.length := by
  simp only [frobsPart, List.length_append, List.length_map, List.length_take, List.length_drop]; omega

theorem getElem_frobsPart (w : List E) {j : Nat} (hj : j < w.length) :
    (frobsPart w j)[j]'(by rw [length_frobsPart]; exact hj) = w[j] := by
  simp only [frobsPart]
  rw [List.getElem_append_right (by simp only [List.length_map, List.length_take]; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt hj)]

theorem frobsPart_set (w : List E) {j : Nat} (hj : j < w.length) :
    (frobsPart w j).set j (Model.frobenius8Rust w[j] 1) = frobsPart w (j + 1) := by
  refine List.ext_getElem (by simp [length_frobsPart]) fun i h1 h2 => ?_
  rw [List.getElem_set]
  simp only [frobsPart]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_map, List.length_take]; omega)]
    simp
  · simp only [show ¬ j = i from Ne.symm hij, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_take, List.getElem_drop]
      congr 1
      omega

theorem frobsPart_zero (w : List E) : frobsPart w 0 = w := by simp [frobsPart]

theorem frobsPart_full (w : List E) : frobsPart w w.length = w.map (Model.frobenius8Rust · 1) := by
  simp [frobsPart]

theorem length_cacc1 (f g : List E) (t : Nat) (ht : t ≤ f.length) : (cacc f g t).1.length = t * g.length := by
  induction t with
  | zero => simp [cacc]
  | succ t ih =>
    rw [cacc_succ g (by omega), step]
    simp only [List.length_append, List.length_map, length_cacc2, ih (by omega)]
    rw [Nat.succ_mul]

/-- With no `g`, a pass appends nothing. -/
theorem cacc_nil_succ {f g : List E} (hg : g.length = 0) {t : Nat} (ht : t < f.length) :
    (cacc f g (t + 1)).1 = (cacc f g t).1 := by
  have h0 : (cacc f g t).2 = [] := List.eq_nil_of_length_eq_zero (by rw [length_cacc2]; exact hg)
  rw [cacc_succ g ht, step, h0]; simp

end Rv64mc.Proof.Whir.RingCoefficientsW
