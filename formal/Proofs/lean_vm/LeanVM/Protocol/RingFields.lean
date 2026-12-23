/-
  LeanVM.Protocol.RingFields

  The facts about leanVM's fields that ring switching rests on: a word of `K` is its bits packed
  by the powers of `x`, the Frobenius periods, the injectivity of ring switching over
  `E = K[y]/(y^3 + y + 1)`, and the count of the challenges at which the drawn map misses a
  wrong claim.
-/

module

public import LeanVM.Parameters.Field
public import Common.FieldBridge
public import LeanVM.Protocol.ToArkLib.FrobeniusMap
import LeanVM.Parameters.PowN
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Vandermonde
public meta import LeanVM.Parameters.PowN

/-!
# Field facts for ring switching

Ring switching (`doc/leanvm/body/a-ring-switching.tex`, §A.3 and §A.4;
`crates/verifier/src/ring_switch.rs`) packs the `64` bit slices of `q_keccak` by
the powers of `x = g` and draws a random `F_2`-linear map `Φ` of support `{0, …, 63}`. Its
soundness rests on facts about `K = GF(2^64)` and `E = K[y]/(y^3 + y + 1)`
(`LeanVM.Parameters.Field`):

* `K.eq_sum_bits`: a word of `K` is its bits packed by the powers of `x`,
  `a = Σ_{i < 64} a_i · x^i` (through CompPoly's bridge to `GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`).
* **Ring-switching injectivity**, `ringSwitch_injective` (§A.3): a family `δ : Fin 64 → E` with
  `Σ_i x^i · δ_i^(2^k) = 0` for every `k < 64` is zero. Two steps: `limbs_eq_zero_of_frob`
  (`1, y^(2^k), y^(2^(k+1))` is a `K`-basis of `E`, the image of `1, y, y²` under a power of the
  Frobenius, so each limb family satisfies the same equations in `K`), and
  `eq_zero_of_frob_sums_K` (the polynomial `Σ_i d_i X^i`, of degree below 64, vanishes at the 64
  conjugates `x^(2^m)` of `x = g`, distinct by `g_conj_injective`, a kernel check on `K` words).
* **Soundness of the drawn map** (§A.4), `card_ringSwitch_zero_le`: for a nonzero error family
  `δ`, `Σ_i x^i Φ(δ_i) = 0` holds at no more than `2·|E|^15` of the `|E|^16` challenges
  `(f, g) ∈ E^8 × E^8`, `Φ = frobPhi 8 f g` (`ToArkLib/FrobeniusMap.lean`); as a fraction,
  `2/|E|` (`ringSwitch_zero_ratio_le`). Injectivity gives a nonzero `π_k`, `k = 8p + b < 64`,
  and each stage is linear in its own challenges.

The declarations live in `LeanVM.Protocol.Ring`.
-/

namespace LeanVM.Protocol.Ring

open LeanVM.Parameters Finset
open scoped ENNReal

@[expose] public section

/-- `|E| = 2^192`, counted with `Nat.card`. -/
theorem natCard_E : Nat.card E = 2 ^ 192 := E.nat_card

/-! ## Packing bits into `K` -/

/-- A `BF64` word is its bits packed by the powers of `x`. -/
theorem bf64_eq_sum_bits (a : BF64) :
    a = ∑ i : Fin 64, if a.toBitVec.getLsbD i then g.toBF ^ (i : ℕ) else 0 := by
  apply BF64.toQuot_injective
  have hg : BF64.toQuot g.toBF = AdjoinRoot.root BF64.basePoly := by
    rw [show g.toBF = BF64.ofBitVec (BitVec.ofNat 64 2) from rfl, BF64.toQuot, BF64.toPolyBF64,
      BF64.toBitVec_ofBitVec,
      show BitVec.ofNat 64 2 = (1 <<< 1 : BitVec 64) by native_decide,
      BinaryField.toPoly_one_shiftLeft 1 (by norm_num), pow_one, AdjoinRoot.mk_X]
  have hsum : ∀ (s : Finset (Fin 64)) (f : Fin 64 → BF64),
      BF64.toQuot (∑ i ∈ s, f i) = ∑ i ∈ s, BF64.toQuot (f i) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, BF64.toQuot_add, ih]
  rw [hsum]
  conv_lhs => rw [BF64.toQuot, BF64.toPolyBF64, BinaryField.toPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [BitVec.getLsb, BitVec.getLsbD]
  split
  · rw [map_pow, AdjoinRoot.mk_X, BF64.toQuot_npow, hg]
  · rw [map_zero, BF64.toQuot_zero]

/-- A cell of `K` is its bits packed by the powers of `x`: `a = Σ_{i < 64} a_i · x^i`. -/
theorem K.eq_sum_bits (a : K) :
    a = ∑ i : Fin 64, if a.toBitVec.getLsbD i then g ^ (i : ℕ) else 0 := by
  apply K.toBF_injective
  have hmap : ∀ (f : Fin 64 → K), (∑ i, f i).toBF = ∑ i, (f i).toBF :=
    fun f ↦ map_sum K.ringEquivBF f Finset.univ
  rw [hmap]
  conv_lhs => rw [bf64_eq_sum_bits a.toBF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : a.toBitVec.getLsbD i = true
  · rw [ite_eq_left (show a.toBF.toBitVec.getLsbD i = true from h), ite_eq_left h, K.toBF_pow]
  · rw [ite_eq_right (show ¬a.toBF.toBitVec.getLsbD i = true from h), ite_eq_right h, K.toBF_zero]

/-! ## `ofK` as a ring hom -/

private theorem ofK_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    ofK (∑ i ∈ s, f i) = ∑ i ∈ s, ofK (f i) :=
  map_sum (algebraMap K E) f s

/-! ## Frobenius periods -/

/-- In characteristic two, `x^(2^a) = x^(2^b)` with `a ≤ b` gives `x^(2^(b-a)) = x`. -/
private theorem frob_cancel {R : Type*} [CommRing R] [IsReduced R] [ExpChar R 2] (x : R)
    {a b : ℕ} (hab : a ≤ b) (h : x ^ 2 ^ a = x ^ 2 ^ b) : x ^ 2 ^ (b - a) = x := by
  apply iterateFrobenius_inj R 2 a
  simp only [iterateFrobenius_def]
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab]
  exact h.symm

/-- The Frobenius `x ↦ x^(2^m)` of a weighted sum of powers. -/
private theorem frob_sum {R : Type*} [CommRing R] [ExpChar R 2] {n : ℕ} (x : R) (v : Fin n → R)
    (m : ℕ) :
    (∑ i : Fin n, x ^ i.val * v i) ^ 2 ^ m = ∑ i : Fin n, (x ^ 2 ^ m) ^ i.val * v i ^ 2 ^ m := by
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, pow_right_comm x i.val (2 ^ m)]

/-! ## The conjugates of `x` -/

/-- Kernel check: `x^(2^d) ≠ x` for `0 < d < 64`. -/
private theorem g_frob_ne : ∀ d : Fin 64, d.val ≠ 0 → g ^ 2 ^ d.val ≠ g := by
  have h : ∀ d : Fin 64, d.val ≠ 0 → K.ofBits (powLoopN 64 1 2 (2 ^ d.val)) ≠ K.ofBits 2 := by
    native_decide
  intro d hd
  rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 _ (Nat.pow_lt_pow_right (by norm_num) d.isLt)]
  exact h d hd

/-- The 64 conjugates `x^(2^m)`, `m < 64`, of `x = g` are distinct. -/
theorem g_conj_injective : Function.Injective fun m : Fin 64 ↦ g ^ 2 ^ m.val := by
  intro a b hab
  simp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
  · exact g_frob_ne ⟨b.val - a.val, by omega⟩ (Nat.sub_ne_zero_of_lt hlt)
      (frob_cancel g hlt.le hab)
  · exact g_frob_ne ⟨a.val - b.val, by omega⟩ (Nat.sub_ne_zero_of_lt hlt)
      (frob_cancel g hlt.le hab.symm)

/-- A family of `K` whose sums `Σ_i x^i · d_i^(2^k)` vanish for every `k < 64` is zero. -/
theorem eq_zero_of_frob_sums_K (d : Fin 64 → K)
    (h : ∀ k < 64, ∑ i : Fin 64, g ^ i.val * d i ^ 2 ^ k = 0) : ∀ i, d i = 0 := by
  have hroot : ∀ m : Fin 64, ∑ i : Fin 64, (g ^ 2 ^ m.val) ^ i.val * d i = 0 := by
    intro m
    by_cases hm : m.val = 0
    · simpa [hm] using h 0 (by norm_num)
    · have hk : (∑ i : Fin 64, g ^ i.val * d i ^ 2 ^ (64 - m.val)) ^ 2 ^ m.val = 0 := by
        rw [h _ (by omega), zero_pow (pow_ne_zero _ two_ne_zero)]
      rw [frob_sum] at hk
      rw [← hk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul (d i), ← pow_add, Nat.sub_add_cancel (by omega), K.pow_two_pow_sixtyFour]
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero g_conj_injective hroot)

/-! ## The limbs of `E` -/

/-- Every `a : E` satisfies `a ^ 2 ^ 192 = a`. -/
theorem E.pow_two_pow_oneNinetyTwo (a : E) : a ^ 2 ^ 192 = a := by
  have h := FiniteField.pow_card a
  -- `simp only`, not `rw`: a goal mentioning `Fintype.card E` makes the elaborator enumerate `E`.
  simp only [E.card] at h
  exact h

/-- `1, y^(2^k), y^(2^(k+1))` are `K`-independent in `E`: the Frobenius `x ↦ x^(2^(192 − k))`
maps them to `1, y, y²`. -/
theorem limbs_eq_zero_of_frob (k : ℕ) (hk : k < 192) (a b c : K)
    (h : ofK a + ofK b * y ^ 2 ^ k + ofK c * (y ^ 2 ^ k) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hy : (y ^ 2 ^ k) ^ 2 ^ (192 - k) = y := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hk.le, E.pow_two_pow_oneNinetyTwo]
  have h' : (ofK a + ofK b * y ^ 2 ^ k + ofK c * (y ^ 2 ^ k) ^ 2) ^ 2 ^ (192 - k) = 0 := by
    rw [h, zero_pow (pow_ne_zero _ two_ne_zero)]
  rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow,
    pow_right_comm (y ^ 2 ^ k) 2 (2 ^ (192 - k)), hy, ← ofK_pow, ← ofK_pow, ← ofK_pow,
    ← ofLimbs_eq] at h'
  have h0 := congrArg (fun z : E ↦ z.limb 0) h'
  have h1 := congrArg (fun z : E ↦ z.limb 1) h'
  have h2 := congrArg (fun z : E ↦ z.limb 2) h'
  simp only [limb_ofLimbs, limb_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hn : 2 ^ (192 - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  exact ⟨(pow_eq_zero_iff hn).mp h0, (pow_eq_zero_iff hn).mp h1, (pow_eq_zero_iff hn).mp h2⟩

/-- The Frobenius `x ↦ x^(2^k)` on limbs. -/
theorem frob_limbs (x : E) (k : ℕ) :
    x ^ 2 ^ k = ofK (x.limb 0 ^ 2 ^ k) + ofK (x.limb 1 ^ 2 ^ k) * y ^ 2 ^ k +
      ofK (x.limb 2 ^ 2 ^ k) * (y ^ 2 ^ k) ^ 2 := by
  conv_lhs => rw [E.eq_sum_limbs x]
  rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, pow_right_comm y 2 (2 ^ k),
    ofK_pow, ofK_pow, ofK_pow]

/-! ## Ring switching -/

/-- The packing weights `x^i`, `i < 64`, in `E`. -/
def ringW (i : Fin 64) : E := algebraMap K E (g ^ i.val)

/-- **Ring-switching injectivity** (Annex A, §A.3): a family of `E` whose sums
`Σ_i x^i · δ_i^(2^k)` vanish for every `k < 64` is zero. -/
theorem ringSwitch_injective (δ : Fin 64 → E)
    (h : ∀ k < 64, ∑ i : Fin 64, ringW i * δ i ^ 2 ^ k = 0) : ∀ i, δ i = 0 := by
  have hsplit : ∀ k < 64, (∑ i : Fin 64, g ^ i.val * (δ i).limb 0 ^ 2 ^ k) = 0 ∧
      (∑ i : Fin 64, g ^ i.val * (δ i).limb 1 ^ 2 ^ k) = 0 ∧
      (∑ i : Fin 64, g ^ i.val * (δ i).limb 2 ^ 2 ^ k) = 0 := by
    intro k hk
    apply limbs_eq_zero_of_frob k (by omega)
    have e : ∀ i : Fin 64, ringW i * δ i ^ 2 ^ k =
        ofK (g ^ i.val * (δ i).limb 0 ^ 2 ^ k) +
          ofK (g ^ i.val * (δ i).limb 1 ^ 2 ^ k) * y ^ 2 ^ k +
          ofK (g ^ i.val * (δ i).limb 2 ^ 2 ^ k) * (y ^ 2 ^ k) ^ 2 := by
      intro i
      rw [frob_limbs (δ i) k, ofK_mul, ofK_mul, ofK_mul]
      change ofK (g ^ i.val) * _ = _
      ring
    rw [← h k hk, Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ofK_sum, ofK_sum, ofK_sum]
  have ha := eq_zero_of_frob_sums_K (fun i ↦ (δ i).limb 0) fun k hk ↦ (hsplit k hk).1
  have hb := eq_zero_of_frob_sums_K (fun i ↦ (δ i).limb 1) fun k hk ↦ (hsplit k hk).2.1
  have hc := eq_zero_of_frob_sums_K (fun i ↦ (δ i).limb 2) fun k hk ↦ (hsplit k hk).2.2
  intro i
  refine E.ext fun j ↦ ?_
  rw [limb_zero]
  fin_cases j
  exacts [ha i, hb i, hc i]

/-- A nonzero error family leaves a nonzero pairing `π_{8p + b}`, `p, b < 8`. -/
theorem exists_frobPair_ne {δ : Fin 64 → E} (hδ : δ ≠ 0) :
    ∃ p : Fin 8, ∃ b : Fin 8, frobPair univ ringW δ (8 * p + b) ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hδ (funext (ringSwitch_injective δ fun k hk ↦ ?_))
  have h := hall ⟨k / 8, by omega⟩ ⟨k % 8, by omega⟩
  rwa [frobPair, show 8 * (k / 8) + k % 8 = k from Nat.div_add_mod k 8] at h

/-- **Ring switching's soundness, counting form** (Annex A, §A.4): for a nonzero error family
`δ`, the drawn map `Φ = frobPhi 8 f g` cancels `Σ_i x^i Φ(δ_i)` at no more than `2·|E|^15` of
the challenges `(f, g)`. -/
theorem card_ringSwitch_zero_le {δ : Fin 64 → E} (hδ : δ ≠ 0) :
    Nat.card {fg : (Fin 8 → E) × (Fin 8 → E) //
      ∑ i, ringW i * frobPhi 8 fg.1 fg.2 (δ i) = 0} ≤ 2 * Nat.card E ^ 15 := by
  classical
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact card_frobPhi_zero_le univ ringW δ 8 (exists_frobPair_ne hδ)

/-- **Ring switching's soundness**: for a nonzero error family, the fraction of the challenges
`(f, g) ∈ E^8 × E^8` at which `Σ_i x^i Φ(δ_i) = 0` is at most `2/|E|`. -/
theorem ringSwitch_zero_ratio_le {δ : Fin 64 → E} (hδ : δ ≠ 0) :
    (Nat.card {fg : (Fin 8 → E) × (Fin 8 → E) //
        ∑ i, ringW i * frobPhi 8 fg.1 fg.2 (δ i) = 0} : ℝ≥0∞) /
      (Nat.card ((Fin 8 → E) × (Fin 8 → E)) : ℝ≥0∞) ≤ 2 / (Nat.card E : ℝ≥0∞) := by
  have hc : Nat.card ((Fin 8 → E) × (Fin 8 → E)) = Nat.card E * Nat.card E ^ 15 := by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    rw [← pow_add, ← pow_succ']
  have hE : (Nat.card E : ℝ≥0∞) ≠ 0 := by rw [natCard_E]; positivity
  have hE' : (Nat.card E : ℝ≥0∞) ^ 15 ≠ 0 := pow_ne_zero _ hE
  have hT : (Nat.card E : ℝ≥0∞) ^ 15 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [hc, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ ((2 * Nat.card E ^ 15 : ℕ) : ℝ≥0∞) / ((Nat.card E : ℝ≥0∞) * (Nat.card E : ℝ≥0∞) ^ 15) := by
        gcongr
        exact_mod_cast card_ringSwitch_zero_le hδ
    _ = 2 / (Nat.card E : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ hE' hT]

end
end LeanVM.Protocol.Ring
