module

public import ProverAsm.Model.KeccakGkr.Callees.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import ProverAsm.Model.KeccakGkr.Layer.Product
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Tower
import ProverAsm.Heavy

/-!
# A layer point lies in no proper subfield of `E`

`keccakLayerPoint t = (t^2 + t + x^61) / y` (`verifier::keccak::layer_point`). With `Tr` the
absolute trace, `Tr(y·s) = Tr(t^2 + t) + Tr(x^61) = 1` (`trace_y_layerPoint`), while
`Tr(y·u) = 0` for `u` with `u^(2^64) = u` or `u^(2^96) = u`, since `y + y^(2^64) + y^(2^128) = 0`
and `y + y^(2^96) = 0` (`trace_y_of_frob64`, `trace_y_of_frob96`). So `s` is fixed by neither
Frobenius power (`layerPoint_not_fixed`).
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Squarings -/

/-- `x ↦ x^2`, `n` times. -/
def sqIter (n : ℕ) (x : E) : E := (fun z ↦ z * z)^[n] x

theorem sqIter_eq (n : ℕ) (x : E) : sqIter n x = x ^ 2 ^ n := by
  induction n with
  | zero => simp [sqIter]
  | succ n ih =>
    rw [sqIter, Function.iterate_succ_apply', ← sqIter, ih, pow_succ, pow_mul, sq]

/-- `E`'s absolute trace, by squarings: `Σ_{i < 192} x^(2^i)`. -/
def traceLoop (x : E) : E :=
  ((List.range 192).foldl (fun (p : E × E) _ ↦ (p.1 + p.2, p.2 * p.2)) (0, x)).1

/-- The absolute trace. -/
def absTrace (x : E) : E := ∑ i ∈ Finset.range 192, x ^ 2 ^ i

theorem traceLoop_eq (x : E) : traceLoop x = absTrace x := by
  have h : ∀ n, (List.range n).foldl (fun (p : E × E) _ ↦ (p.1 + p.2, p.2 * p.2)) (0, x) =
      (∑ i ∈ Finset.range n, x ^ 2 ^ i, x ^ 2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ, pow_succ, pow_mul, sq]
  rw [traceLoop, absTrace, h]

/-! ## The constants -/

/-- `y`, the generator of `E` over `K`. -/
def yE : E := ⟨0, 1, 0⟩

theorem y_mul_yInv : yE * yInv = 1 := by heavy_decide

theorem y_frob64 : yE + sqIter 64 yE + sqIter 128 yE = 0 := by heavy_decide

theorem y_frob96 : yE + sqIter 96 yE = 0 := by heavy_decide

theorem traceLoop_offset : traceLoop keccakPointOffset = 1 := by heavy_decide

/-! ## The trace -/

theorem frob_add (a b : E) (n : ℕ) : (a + b) ^ 2 ^ n = a ^ 2 ^ n + b ^ 2 ^ n :=
  add_pow_char_pow a b 2 n

theorem absTrace_add (a b : E) : absTrace (a + b) = absTrace a + absTrace b := by
  simp only [absTrace, frob_add, Finset.sum_add_distrib]

theorem pow_two_pow_192 (a : E) : a ^ 2 ^ 192 = a := by
  rw [← E.card]; exact FiniteField.pow_card a

theorem absTrace_sq (a : E) : absTrace (a * a) = absTrace a := by
  unfold absTrace
  have h1 := Finset.sum_range_succ' (fun i ↦ a ^ 2 ^ i) 192
  have h2 := Finset.sum_range_succ (fun i ↦ a ^ 2 ^ i) 192
  rw [pow_two_pow_192] at h2
  rw [pow_zero, pow_one] at h1
  have h3 : ∀ i, (a * a) ^ 2 ^ i = a ^ 2 ^ (i + 1) := fun i ↦ by
    rw [← sq, ← pow_mul, pow_succ, mul_comm]
  simp only [h3]
  exact add_right_cancel (h1.symm.trans h2)

/-- **`Tr(y·s) = 1`** at a layer point. -/
theorem trace_y_layerPoint (t : E) : absTrace (yE * keccakLayerPoint t) = 1 := by
  rw [keccakLayerPoint, ← mul_assoc, mul_comm yE, mul_assoc, y_mul_yInv, mul_one, absTrace_add,
    absTrace_add, absTrace_sq, CharTwo.add_self_eq_zero, zero_add, ← traceLoop_eq,
    traceLoop_offset]

/-- The trace of `y·u` regrouped by `u`'s Frobenius orbit of length `m`, `192 = k·m`. -/
theorem absTrace_y_period {u : E} {m k : ℕ} (hmk : k * m = 192) (hu : u ^ 2 ^ m = u) :
    absTrace (yE * u) = ∑ j ∈ Finset.range m,
      u ^ 2 ^ j * (∑ i ∈ Finset.range k, yE ^ 2 ^ (m * i)) ^ 2 ^ j := by
  have hfix : ∀ i, u ^ 2 ^ (m * i) = u := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hu]
  have hper : ∀ i j, u ^ 2 ^ (m * i + j) = u ^ 2 ^ j := fun i j ↦ by
    rw [pow_add, pow_mul, hfix]
  unfold absTrace
  rw [← hmk, Layer.sum_range_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ i ∈ Finset.range k, yE ^ 2 ^ (m * i)) ^ 2 ^ j =
      ∑ i ∈ Finset.range k, (yE ^ 2 ^ (m * i)) ^ 2 ^ j := by
    have := map_sum (iterateFrobenius E 2 j) (fun i ↦ yE ^ 2 ^ (m * i)) (Finset.range k)
    simp only [iterateFrobenius_def] at this
    exact this
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, hper, ← pow_mul, ← pow_add, mul_comm (u ^ 2 ^ j)]

/-- **`Tr(y·u) = 0` when `u^(2^64) = u`.** -/
theorem trace_y_of_frob64 {u : E} (hu : u ^ 2 ^ 64 = u) : absTrace (yE * u) = 0 := by
  rw [absTrace_y_period (k := 3) (by norm_num) hu]
  have h : ∑ i ∈ Finset.range 3, yE ^ 2 ^ (64 * i) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero,
      Nat.mul_one, ← sqIter_eq]
    rw [show 64 * 2 = 128 from rfl]
    exact y_frob64
  simp [h]

/-- **`Tr(y·u) = 0` when `u^(2^96) = u`.** -/
theorem trace_y_of_frob96 {u : E} (hu : u ^ 2 ^ 96 = u) : absTrace (yE * u) = 0 := by
  rw [absTrace_y_period (k := 2) (by norm_num) hu]
  have h : ∑ i ∈ Finset.range 2, yE ^ 2 ^ (96 * i) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero,
      Nat.mul_one, ← sqIter_eq]
    exact y_frob96
  simp [h]

/-- **A layer point is fixed by neither `x ↦ x^(2^64)` nor `x ↦ x^(2^96)`.** -/
theorem layerPoint_not_fixed (t : E) :
    keccakLayerPoint t ^ 2 ^ 64 ≠ keccakLayerPoint t ∧
      keccakLayerPoint t ^ 2 ^ 96 ≠ keccakLayerPoint t := by
  have h1 := trace_y_layerPoint t
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [trace_y_of_frob64 h] at h1; exact zero_ne_one h1
  · rw [trace_y_of_frob96 h] at h1; exact zero_ne_one h1

/-! ## Subfields -/

/-- `E` as an algebra over `GF(2)`. -/
noncomputable abbrev algebraZ2 : Algebra (ZMod 2) E := (ZMod.castHom (dvd_refl 2) E).toAlgebra

/-- The proper divisors of `192` divide `64` or `96`. -/
theorem dvd_64_or_96 : ∀ d < 192, d ∣ 192 → d ∣ 64 ∨ d ∣ 96 := by heavy_decide

/-- **An element fixed by neither `x ↦ x^(2^64)` nor `x ↦ x^(2^96)` generates `E` over `GF(2)`**:
no nonempty set of its powers below `192` sums to zero. -/
theorem powers_independent {s : E} (h64 : s ^ 2 ^ 64 ≠ s) (h96 : s ^ 2 ^ 96 ≠ s) {S : Finset ℕ}
    (hS : ∀ i ∈ S, i < 192) (h0 : ∑ i ∈ S, s ^ i = 0) : S = ∅ := by
  let _ : Algebra (ZMod 2) E := algebraZ2
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  have : Algebra.IsIntegral (ZMod 2) E := Algebra.IsIntegral.of_finite (ZMod 2) E
  by_contra hne
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.2 hne
  set p : Polynomial (ZMod 2) := ∑ i ∈ S, Polynomial.X ^ i with hp
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff i0) h
    simp [hp, Polynomial.coeff_X_pow, hi0] at this
  have hps : Polynomial.aeval s p = 0 := by simp [hp, map_sum, h0]
  have hpdeg : p.natDegree ≤ 191 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
      rw [Polynomial.natDegree_X_pow]; have := hS i hi; omega
  have hint : IsIntegral (ZMod 2) s := Algebra.IsIntegral.isIntegral s
  set d := (minpoly (ZMod 2) s).natDegree with hd_def
  have hd : d < 192 := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (ZMod 2) s hp0 hps)
    omega
  have hfr : Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) {s}) = d :=
    IntermediateField.adjoin.finrank hint
  have hE : Module.finrank (ZMod 2) E = 192 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rw [E.card, ZMod.card] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  have hdvd : d ∣ 192 := by
    rw [← hE, ← Module.finrank_mul_finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) {s}) E, hfr]
    exact Dvd.intro _ rfl
  have : Fintype (IntermediateField.adjoin (ZMod 2) {s}) := Fintype.ofFinite _
  have hcard : Fintype.card (IntermediateField.adjoin (ZMod 2) {s}) = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfr]
  have hsd : s ^ 2 ^ d = s := by
    have h := FiniteField.pow_card
      (⟨s, IntermediateField.mem_adjoin_simple_self (ZMod 2) s⟩ :
        IntermediateField.adjoin (ZMod 2) {s})
    rw [hcard] at h
    exact congrArg Subtype.val h
  have hmul : ∀ m, s ^ 2 ^ (d * m) = s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hsd]
  rcases dvd_64_or_96 d hd hdvd with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact h64 (by rw [hm]; exact hmul m)
  · exact h96 (by rw [hm]; exact hmul m)

/-- **A layer point's powers below `192` are independent over `GF(2)`.** -/
theorem layerPoint_powers_independent (t : E) {S : Finset ℕ} (hS : ∀ i ∈ S, i < 192)
    (h0 : ∑ i ∈ S, keccakLayerPoint t ^ i = 0) : S = ∅ :=
  powers_independent (layerPoint_not_fixed t).1 (layerPoint_not_fixed t).2 hS h0

end

end ProverAsm.Model.KeccakGkr.Callees
