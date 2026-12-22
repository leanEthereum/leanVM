module

public import ProverAsm.Model.Table.Poly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The batched forms

`table_inputs` batches a table's three bus forms by the powers of `ξ` (`BusForm::scaled`,
`BusForm::sum`), the specification by `formTerms`. `batch_represents`: when each Rust form agrees
with the specification's (`FormAgrees`), the batched summand represents the batched terms.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- A Rust form over `w` columns agrees with the specification's form `g`: `w` coefficients,
products over the columns, the same value everywhere, monomials of degree at most two. -/
structure FormAgrees (w : Nat) (f : BusForm) (g : Form) : Prop where
  length : f.coeffs.length = w
  prods : ∀ p ∈ f.prods, p.1 < w ∧ p.2.1 < w
  eval : ∀ v, g.evaluate v = f.eval v
  deg : ∀ term ∈ g.terms, term.1.length ≤ 2

/-! ## The linear part -/

/-- `Σ_i cs[i]·v[k + i]`. -/
def linEval (v : Nat → E) : List E → Nat → E
  | [], _ => 0
  | c :: cs, k => c * v k + linEval v cs (k + 1)

theorem linEval_eq (v : Nat → E) : ∀ (cs : List E) (k : Nat),
    ((cs.zipIdx k).map fun (c, i) ↦ c * v i).sum = linEval v cs k
  | [], _ => rfl
  | c :: cs, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, linEval_eq v cs (k + 1)]
    rfl

theorem linEval_add (v : Nat → E) : ∀ (a b : List E) (k : Nat), a.length = b.length →
    linEval v ((a.zip b).map fun (x, y) ↦ x + y) k = linEval v a k + linEval v b k
  | [], [], _, _ => by simp [linEval]
  | x :: a, y :: b, k, h => by
    simp only [List.zip_cons_cons, List.map_cons, linEval]
    rw [linEval_add v a b (k + 1) (by simpa using h)]
    ring

theorem linEval_scale (v : Nat → E) (w : E) : ∀ (a : List E) (k : Nat),
    linEval v (a.map (· * w)) k = w * linEval v a k
  | [], _ => by simp [linEval]
  | x :: a, k => by
    simp only [List.map_cons, linEval]
    rw [linEval_scale v w a (k + 1)]
    ring

theorem eval_eq (f : BusForm) (v : Nat → E) :
    f.eval v = f.constant + (linEval v f.coeffs 0 + (f.prods.map fun (a, b, q) ↦ v a * v b * q).sum) := by
  rw [BusForm.eval, linEval_eq]

theorem eval_scaled (f : BusForm) (w : E) (v : Nat → E) : (f.scaled w).eval v = w * f.eval v := by
  rw [eval_eq, eval_eq]
  simp only [BusForm.scaled, linEval_scale, List.map_map]
  generalize f.prods = ps
  induction ps with
  | nil => simp only [List.map_nil, List.sum_nil]; ring
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp] at ih ⊢
    linear_combination ih

/-- The sum of three forms over the same columns. -/
theorem sum_three (a b c : BusForm) (hab : a.coeffs.length = b.coeffs.length)
    (hac : a.coeffs.length = c.coeffs.length) (v : Nat → E) :
    (BusForm.sum [a, b, c]).eval v = a.eval v + b.eval v + c.eval v ∧
      (BusForm.sum [a, b, c]).coeffs.length = a.coeffs.length ∧
      (BusForm.sum [a, b, c]).prods = a.prods ++ b.prods ++ c.prods := by
  simp only [BusForm.sum, List.foldl_cons, List.foldl_nil]
  refine ⟨?_, by simp; omega, trivial⟩
  rw [eval_eq, eval_eq, eval_eq, eval_eq]
  simp only
  rw [linEval_add _ _ _ _ (by simp; omega), linEval_add _ _ _ _ hab]
  simp only [List.map_append, List.sum_append]
  ring

/-! ## The specification's batch -/

theorem foldl_add_eq (l : List E) (a : E) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

theorem foldl_mul_init (v : Nat → E) (w : E) :
    ∀ (m : List Nat) (c : E), m.foldl (fun acc i ↦ acc * v i) (w * c) = w * m.foldl (fun acc i ↦ acc * v i) c
  | [], _ => rfl
  | i :: m, c => by
    rw [List.foldl_cons, List.foldl_cons, mul_assoc, foldl_mul_init v w m]

theorem evaluate_eq (f : Form) (v : Nat → E) :
    f.evaluate v = (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * v i) t.2).sum := by
  rw [Form.evaluate, sumE, foldl_add_eq, zero_add]

theorem evaluate_formTerms (fp : List E) (fs : List Form) (v : Nat → E) :
    (Form.mk (formTerms fp fs)).evaluate v = ((fp.zip fs).map fun wf ↦ wf.1 * wf.2.evaluate v).sum := by
  rw [evaluate_eq, formTerms]
  induction fp.zip fs with
  | nil => rfl
  | cons wf l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      evaluate_eq, ← List.sum_map_mul_left, List.map_map]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun t _ ↦ foldl_mul_init v _ _ _)

/-- **The batched summand represents the batched terms.** -/
theorem batch_represents (w : Nat) (xi : E) (f0 f1 f2 : BusForm) (g0 g1 g2 : Form)
    (h0 : FormAgrees w f0 g0) (h1 : FormAgrees w f1 g1) (h2 : FormAgrees w f2 g2) :
    Represents (Summand.new (BusForm.sum [f0.scaled 1, f1.scaled xi, f2.scaled (xi * xi)]))
      (formTerms [1, xi, xi * xi] [g0, g1, g2]) := by
  have hl : ∀ (f : BusForm) (u : E), (f.scaled u).coeffs.length = f.coeffs.length :=
    fun f u ↦ by simp [BusForm.scaled]
  have hp : ∀ (f : BusForm) (u : E), (f.scaled u).prods = f.prods.map fun (a, b, c) ↦ (a, b, c * u) :=
    fun _ _ ↦ rfl
  refine ⟨fun v ↦ ?_, fun term ht ↦ ?_⟩
  · obtain ⟨hs, hlen, hprods⟩ := sum_three (f0.scaled 1) (f1.scaled xi) (f2.scaled (xi * xi))
      (by rw [hl, hl, h0.length, h1.length]) (by rw [hl, hl, h0.length, h2.length]) v
    rw [Summand.new_eval _ ?_ v, hs, eval_scaled, eval_scaled, eval_scaled, evaluate_formTerms]
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h0.eval, h1.eval, h2.eval]
      ring
    · intro p hp'
      rw [hlen, hl, h0.length]
      rw [hprods, hp, hp, hp] at hp'
      simp only [List.mem_append, List.mem_map] at hp'
      rcases hp' with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact h0.prods q hq
      · exact h1.prods q hq
      · exact h2.prods q hq
  · simp only [formTerms, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact h0.deg u hu
    · exact h1.deg u hu
    · exact h2.deg u hu

end ProverAsm.Model.Table

end
