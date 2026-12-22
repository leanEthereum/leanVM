module

public import ProverAsm.Model.Table.FormEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The specification's polynomials, by their coefficients

Facts about `Spec/Prover/{Mle,Table}.lean`'s coefficient lists, read through `getD`: a sum of
polynomials is the sum of their coefficients (`getD_sumCoeffs`), a form's polynomial on a line is
its value there (`polyEval_formPoly`), and a summand that represents a form of degree two
(`Represents`) gives its polynomial's three coefficients (`formPoly_line`): two quadratics that agree
everywhere agree coefficient by coefficient (`three_point`). The equality weights (`eqTable`)
split by their last coordinate and sum to one.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Loops as sums -/

theorem foldl_range_add (n : Nat) (f : Nat → E) (a : E) :
    (List.range n).foldl (fun acc i ↦ acc + f i) a = a + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp [add_assoc]

/-! ## Coefficient lists -/

theorem getD_addCoeffs : ∀ (a b : List E) (j : Nat),
    (addCoeffs a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b, j => by simp [addCoeffs]
  | x :: a, [], j => by simp [addCoeffs]
  | x :: a, y :: b, j => by
    cases j with
    | zero => simp [addCoeffs]
    | succ j => simpa [addCoeffs] using getD_addCoeffs a b j

theorem length_addCoeffs : ∀ (a b : List E), (addCoeffs a b).length = max a.length b.length
  | [], b => by simp [addCoeffs]
  | x :: a, [] => by simp [addCoeffs]
  | x :: a, y :: b => by simp [addCoeffs, length_addCoeffs a b, Nat.succ_max_succ]

theorem getD_scaleCoeffs (s : E) (a : List E) (j : Nat) :
    (scaleCoeffs s a).getD j 0 = s * a.getD j 0 := by
  unfold scaleCoeffs
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[j]? <;> simp

theorem length_sumCoeffs (k n : Nat) (v : Nat → List E) (hv : ∀ i < n, (v i).length ≤ k) :
    (sumCoeffs k n v).length = k := by
  unfold sumCoeffs
  have : ∀ m ≤ n, ((List.range m).foldl (fun acc i ↦ addCoeffs acc (v i)) (List.replicate k 0)).length = k := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, length_addCoeffs,
        ih (by omega)]
      exact max_eq_left (hv m (by omega))
  exact this n le_rfl

theorem getD_sumCoeffs (k n : Nat) (v : Nat → List E) (j : Nat) :
    (sumCoeffs k n v).getD j 0 = ∑ i ∈ Finset.range n, (v i).getD j 0 := by
  unfold sumCoeffs
  induction n with
  | zero => simp [List.getElem?_replicate]; split <;> rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_addCoeffs, ih,
      Finset.sum_range_succ]

theorem eq_of_length_getD {l : List E} {n : Nat} (hl : l.length = n) :
    l = (List.range n).map fun j ↦ l.getD j 0 := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp [List.getElem?_eq_getElem h1]

theorem getD_mulLine (a0 a1 : E) (P : List E) (j : Nat) :
    (mulLine a0 a1 P).getD j 0 = a0 * P.getD j 0 + (if j = 0 then 0 else a1 * P.getD (j - 1) 0) := by
  unfold mulLine
  rw [getD_addCoeffs, getD_scaleCoeffs]
  cases j with
  | zero => simp
  | succ j =>
    have := getD_scaleCoeffs a1 P j
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    simp [this]

theorem length_mulLine (a0 a1 : E) (P : List E) :
    (mulLine a0 a1 P).length = P.length + 1 := by
  unfold mulLine scaleCoeffs
  rw [length_addCoeffs]
  simp

/-! ## A form's polynomial on a line -/

theorem polyEval_addCoeffs : ∀ (a b : List E) (x : E),
    polyEval (addCoeffs a b) x = polyEval a x + polyEval b x
  | [], b, x => by simp [addCoeffs, polyEval]
  | a :: as, [], x => by simp [addCoeffs, polyEval]
  | a :: as, b :: bs, x => by
    have := polyEval_addCoeffs as bs x
    simp only [addCoeffs, polyEval, List.foldr_cons] at this ⊢
    rw [this]; ring

theorem polyEval_scaleCoeffs (s : E) (a : List E) (x : E) :
    polyEval (scaleCoeffs s a) x = s * polyEval a x := by
  unfold scaleCoeffs polyEval
  induction a with
  | nil => simp
  | cons c a ih => simp only [List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]; ring

theorem polyEval_mulLine (a0 a1 : E) (P : List E) (x : E) :
    polyEval (mulLine a0 a1 P) x = (a0 + a1 * x) * polyEval P x := by
  unfold mulLine
  rw [polyEval_addCoeffs, polyEval_scaleCoeffs]
  simp only [polyEval, List.foldr_cons] at *
  rw [show List.foldr (fun c acc ↦ acc * x + c) 0 (scaleCoeffs a1 P) = polyEval (scaleCoeffs a1 P) x
    from rfl, polyEval_scaleCoeffs]
  unfold polyEval; ring

theorem polyEval_termPoly (line : Nat → E × E) (term : List Nat × E) (x : E) :
    polyEval (termPoly line term) x =
      term.1.foldl (fun acc i ↦ acc * ((line i).1 + x * (line i).2)) term.2 := by
  unfold termPoly
  have : ∀ (cols : List Nat) (P : List E), polyEval (cols.foldl (fun a i ↦ mulLine (line i).1 (line i).2 a) P) x =
      cols.foldl (fun acc i ↦ acc * ((line i).1 + x * (line i).2)) (polyEval P x) := by
    intro cols
    induction cols with
    | nil => simp
    | cons i cols ih => intro P; simp only [List.foldl_cons]; rw [ih, polyEval_mulLine]; ring_nf
  rw [this]
  simp [polyEval]

theorem polyEval_formPoly (terms : List (List Nat × E)) (line : Nat → E × E) (x : E) :
    polyEval (formPoly terms line) x = (Form.mk terms).evaluate fun i ↦ (line i).1 + x * (line i).2 := by
  unfold formPoly Form.evaluate sumE
  have : ∀ (ts : List (List Nat × E)) (P : List E),
      polyEval (ts.foldl (fun acc term ↦ addCoeffs acc (termPoly line term)) P) x =
      (ts.map fun t ↦ t.1.foldl (fun acc i ↦ acc * ((line i).1 + x * (line i).2)) t.2).foldl (· + ·)
        (polyEval P x) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih => intro P; simp only [List.foldl_cons, List.map_cons]; rw [ih, polyEval_addCoeffs, polyEval_termPoly]
  rw [this]
  simp [polyEval]

theorem length_termPoly (line : Nat → E × E) (term : List Nat × E) :
    (termPoly line term).length = term.1.length + 1 := by
  unfold termPoly
  have : ∀ (cols : List Nat) (P : List E), P ≠ [] →
      (cols.foldl (fun a i ↦ mulLine (line i).1 (line i).2 a) P).length = P.length + cols.length := by
    intro cols
    induction cols with
    | nil => simp
    | cons i cols ih =>
      intro P hP
      simp only [List.foldl_cons]
      rw [ih _ (by rw [← List.length_pos_iff, length_mulLine _ _ _]; omega), length_mulLine _ _ _]
      simp; omega
  rw [this _ _ (by simp)]
  simp; omega

theorem length_formPoly (terms : List (List Nat × E)) (line : Nat → E × E)
    (h : ∀ t ∈ terms, t.1.length ≤ 2) : (formPoly terms line).length ≤ 3 := by
  unfold formPoly
  have : ∀ (ts : List (List Nat × E)) (P : List E), (∀ t ∈ ts, t.1.length ≤ 2) → P.length ≤ 3 →
      (ts.foldl (fun acc term ↦ addCoeffs acc (termPoly line term)) P).length ≤ 3 := by
    intro ts
    induction ts with
    | nil => intro P _ hP; simpa using hP
    | cons t ts ih =>
      intro P ht hP
      apply ih _ (fun t' h' ↦ ht t' (List.mem_cons_of_mem _ h'))
      rw [length_addCoeffs, length_termPoly]
      have := ht t List.mem_cons_self
      omega
  exact this _ _ h (by simp)

theorem polyEval_three {L : List E} (h : L.length ≤ 3) (x : E) :
    polyEval L x = L.getD 0 0 + L.getD 1 0 * x + L.getD 2 0 * (x * x) := by
  match L, h with
  | [], _ => simp [polyEval]
  | [a], _ => simp [polyEval]
  | [a, b], _ => simp [polyEval]; ring
  | [a, b, c], _ => simp [polyEval]; ring

/-! ## Two quadratics that agree everywhere -/

/-- A scalar other than `0` and `1`. -/
def yE : E := E.ofLimbs 0 1 0

theorem yE_sq_add_ne : yE * yE - yE ≠ 0 := by
  have h0 : yE ≠ 0 := by
    intro h
    have := congrArg E.c1 h
    simp [yE, E.zero_def] at this
  have h1 : yE - 1 ≠ 0 := by
    intro h
    have := congrArg E.c0 (sub_eq_zero.1 h)
    simp [yE, E.one_def] at this
  rw [show yE * yE - yE = yE * (yE - 1) by ring]
  exact mul_ne_zero h0 h1

theorem three_point {a0 a1 a2 b0 b1 b2 : E}
    (h : ∀ x, a0 + a1 * x + a2 * (x * x) = b0 + b1 * x + b2 * (x * x)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have h0 := h 0
  have h1 := h 1
  have hy := h yE
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  have h2 : a2 = b2 := by
    have : (a2 - b2) * (yE * yE - yE) = 0 := by linear_combination hy - yE * h1 + (yE - 1) * h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right yE_sq_add_ne)
  refine ⟨h0, ?_, h2⟩
  linear_combination h1 - h0 - h2

/-! ## A summand representing a form -/

/-- The summand `s` is the form of monomials `terms`, which have degree at most two. -/
def Represents (s : Summand) (terms : List (List Nat × E)) : Prop :=
  (∀ v, (Form.mk terms).evaluate v = s.eval v) ∧ ∀ t ∈ terms, t.1.length ≤ 2

/-- A represented form's polynomial on the line from `a` to `a + b`: its coefficients are `P(a)`,
`P(a + b) + P(a) + Q(b)` and `Q(b)`. -/
theorem formPoly_line {s : Summand} {terms : List (List Nat × E)} (hr : Represents s terms)
    (line : Nat → E × E) :
    (formPoly terms line).length ≤ 3 ∧
    (formPoly terms line).getD 0 0 = s.eval (fun i ↦ (line i).1) ∧
    (formPoly terms line).getD 1 0 =
      s.eval (fun i ↦ (line i).1 + (line i).2) + s.eval (fun i ↦ (line i).1) +
        s.quad (fun i ↦ (line i).2) ∧
    (formPoly terms line).getD 2 0 = s.quad (fun i ↦ (line i).2) := by
  have hl := length_formPoly terms line hr.2
  have key : ∀ x, (formPoly terms line).getD 0 0 + (formPoly terms line).getD 1 0 * x +
      (formPoly terms line).getD 2 0 * (x * x) =
      s.eval (fun i ↦ (line i).1) + (s.eval (fun i ↦ (line i).1 + (line i).2) +
        s.eval (fun i ↦ (line i).1) + s.quad (fun i ↦ (line i).2)) * x +
        s.quad (fun i ↦ (line i).2) * (x * x) := by
    intro x
    rw [← polyEval_three hl, polyEval_formPoly, hr.1, s.eval_line]
    ring
  obtain ⟨k0, k1, k2⟩ := three_point key
  exact ⟨hl, k0, k1, k2⟩

/-! ## The equality weights -/

theorem eqTable_snoc (p : List E) (r : E) :
    eqTable (p ++ [r]) = (eqTable p).map (· * (1 + r)) ++ (eqTable p).map (· * r) := by
  simp [eqTable, List.foldl_append]

theorem size_eqTable (p : List E) : (eqTable p).size = 2 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih => rw [eqTable_snoc]; simp [ih, pow_succ]; ring

theorem getD_eqTable_low (p : List E) (r : E) {y : Nat} (hy : y < 2 ^ p.length) :
    (eqTable (p ++ [r])).getD y 0 = (eqTable p).getD y 0 * (1 + r) := by
  have hs := size_eqTable p
  rw [eqTable_snoc, Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by simp [hs, hy])]
  simp [Array.getD_eq_getD_getElem?, hs, hy]

theorem getD_eqTable_high (p : List E) (r : E) {y : Nat} (hy : y < 2 ^ p.length) :
    (eqTable (p ++ [r])).getD (y + 2 ^ p.length) 0 = (eqTable p).getD y 0 * r := by
  have hs := size_eqTable p
  rw [eqTable_snoc]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by simp [hs])]
  simp [Array.getD_eq_getD_getElem?, hs, hy]

theorem sum_eqTable (p : List E) : ∑ y ∈ Finset.range (2 ^ p.length), (eqTable p).getD y 0 = 1 := by
  induction p using List.reverseRecOn with
  | nil => simp [eqTable]
  | append_singleton p r ih =>
    rw [List.length_append, List.length_singleton, pow_succ, mul_two, Finset.sum_range_add]
    rw [Finset.sum_congr rfl fun y hy ↦ getD_eqTable_low p r (Finset.mem_range.1 hy)]
    simp only [add_comm (2 ^ p.length)]
    rw [Finset.sum_congr rfl fun y hy ↦ getD_eqTable_high p r (Finset.mem_range.1 hy)]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ih]
    grind

theorem take_succ_eq {zeta : List E} {m : Nat} (h : m < zeta.length) :
    zeta.take (m + 1) = zeta.take m ++ [zeta.getD m 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

/-! ## The high fold -/

theorem size_foldHigh (c : E) (a : Array E) : (foldHigh c a).size = a.size / 2 := by
  simp [foldHigh]

theorem getD_foldHigh (c : E) (a : Array E) {x : Nat} (hx : x < a.size / 2) :
    (foldHigh c a).getD x 0 = a.getD x 0 + c * (a.getD (x + a.size / 2) 0 + a.getD x 0) := by
  simp only [foldHigh, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hx]
  simp only [Option.getD_some, dite_true]
  grind

end ProverAsm.Model.Table

end
