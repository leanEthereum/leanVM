module

public import LeanVM.Protocol.Keccak.SlotWeights
public import LeanVM.Protocol.Keccak.Candidate
public import LeanVM.Protocol.Keccak.Layer
import LeanVM.Protocol.Keccak.Words
import LeanVM.ToMathlib.Finset
import LeanVM.Protocol.Compile.SpecRules.Grind
import LeanVM.Protocol.Verifier.EqKernel

/-!
# `verifyKeccak` as a specification

The Keccak reduction (`verify_keccak`) from the output-word claims to doom of the slice claims on
the committed inputs (`gkrSpec`). In order:

* the first claim, a random combination of the word claims (`firstClaim_sum`, `sum_split`);
* the twenty-four layers, chained (`layersSpec`);
* the inputs' opening, its sumcheck families and its specification (`inputSpec`);
* the whole reduction (`gkrSpec`), with its alive predicates and escape bounds.
-/

namespace LeanVM.Protocol.KeccakGkr

@[expose] public section

/-!
## The first claim

`verify_keccak` (`crates/verifier/src/keccak.rs`) draws seven output-word challenges `r_word` and
forms the first claim (`keccakFirstClaim`) at the point `r_pack` with instance weights
`eq(r_low, ·)` and position weights `eq(r_word, ⌊j/64⌋)·x^(j mod 64)`, plus
`eq(r_word, 25 + p)·x^(j mod 16)` within piece `p` of a value (`keccakPieceOfBit`,
`firstWeights`). On a candidate (`firstClaim_sum`), the claim's sum is

  `Σ_w eq(r_word, w) · stepMle inst (word w of the output)`,

a random combination of the `79` word claims (`doc/leanvm` §`keccak:claims`). The candidate is
alive before the challenges when the mismatch table `startDelta` (the `79` differences between
the words' claimed and true values) has a zero extension at the challenges drawn (`ZeroOn`); the
seven challenges escape at `L₀/|E|` each (`gkrSpec`), and after them a zero extension and the first
claim are one statement (`zeroOn_of_first`).

`sum_split`: the claims' pack and instance sums are a sum over the steps with the equality weights
of `(r_low, r_pack)`, the reading of every claim on the committed inputs.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

theorem keccakOutputWords_eq : keccakOutputWords = 79 := rfl

/-! ### Splitting the point -/

/-- A sum over pack and instance, at `b` and `a`, is a sum over the steps at `a ++ b`. -/
theorem sum_split {P : ℕ} {a b : List E} (ha : a.length = 4) (G : ℕ → E) :
    ∑ z ∈ range (2 ^ P), eqAt b z * ∑ i ∈ range 16, eqAt a i * G (i + 16 * z) =
      ∑ x ∈ range (2 ^ (P + 4)), eqAt (a ++ b) x * G x := by
  rw [show 2 ^ (P + 4) = 2 ^ P * 16 by rw [pow_add]; rfl, Finset.sum_range_mul (2 ^ P) 16]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  have e1 : (16 * y + i) / 2 ^ 4 = y := by omega
  have e2 : (16 * y + i) % 2 ^ 4 = i := by omega
  rw [eqAt_append a b (16 * y + i), ha, e1, eqAt_mod a (16 * y + i), ha, e2,
    show i + 16 * y = 16 * y + i by ring]
  ring

/-! ### The first claim -/

/-- The first claim's position weights (`keccak.rs`): bit `j`'s lane word and, within a value,
its piece (`keccakPieceOfBit`). -/
def firstWeights (wordPt : List E) : List E :=
  (List.range keccakBits).map fun j ↦
    (eqKernel wordPt).getD (j / 64) 0 * eOfNat (2 ^ (j % 64)) +
      match keccakPieceOfBit j with
      | some p => (eqKernel wordPt).getD (25 + p) 0 * eOfNat (2 ^ (j % 16))
      | none => 0

theorem firstClaim_value (inst wordPt output : List E) :
    (keccakFirstClaim inst wordPt output).value =
      dot ((eqKernel wordPt).take keccakOutputWords) output := rfl

theorem firstClaim_mu (inst wordPt output : List E) :
    (keccakFirstClaim inst wordPt output).mu = eqKernel (inst.take 4) := rfl

theorem firstClaim_point (inst wordPt output : List E) :
    (keccakFirstClaim inst wordPt output).point = inst.drop 4 := rfl

theorem firstClaim_weights (inst wordPt output : List E) :
    (keccakFirstClaim inst wordPt output).weights = firstWeights wordPt := by
  simp only [keccakFirstClaim, firstWeights]
  rfl

theorem firstWeights_length (wordPt : List E) : (firstWeights wordPt).length = 1600 := by
  rw [firstWeights, List.length_map, List.length_range]; rfl

theorem firstClaim_shape {P : ℕ} {inst : List E} (wordPt output : List E)
    (hi : inst.length = P + 4) : ClaimShape P (keccakFirstClaim inst wordPt output) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [firstClaim_mu, eqKernel_length, List.length_take, hi, min_eq_left (by omega)]; rfl
  · rw [firstClaim_point, List.length_drop, hi]; omega
  · rw [firstClaim_weights]; exact firstWeights_length wordPt

/-! ### The pieces' bits -/

/-- A piece's first bit is a multiple of `16`, its sixteen bits in one lane and in the state. -/
theorem keccakPieceBit_bounds : ∀ p < 54,
    keccakPieceBit p % 16 = 0 ∧ keccakPieceBit p % 64 + 16 ≤ 64 ∧ keccakPieceBit p + 16 ≤ 1600 := by
  decide +kernel

private theorem pieceOfBit_spec_b : ∀ j < 1600, (match keccakPieceOfBit j with
    | some p => decide (p < 54 ∧ keccakPieceBit p ≤ j ∧ j < keccakPieceBit p + 16)
    | none => true) = true := by
  decide +kernel

private theorem pieceOfBit_at : ∀ p < 54, ∀ z < 16, keccakPieceOfBit (keccakPieceBit p + z) = some p := by
  decide +kernel

/-- **The piece a bit lies in**: piece `p` exactly when `p`'s sixteen bits hold it. -/
theorem keccakPieceOfBit_eq_some {j p : ℕ} (hj : j < 1600) :
    keccakPieceOfBit j = some p ↔ p < 54 ∧ keccakPieceBit p ≤ j ∧ j < keccakPieceBit p + 16 := by
  constructor
  · intro h
    have := pieceOfBit_spec_b j hj
    rw [h] at this
    simpa using this
  · rintro ⟨hp, h1, h2⟩
    have := pieceOfBit_at p hp (j - keccakPieceBit p) (by omega)
    rwa [show keccakPieceBit p + (j - keccakPieceBit p) = j by omega] at this

/-- **A sum over the bits by piece** is a sum over the pieces and their sixteen bits. -/
theorem sum_pieceOfBit (G : ℕ → ℕ → E) :
    ∑ j ∈ range 1600, (match keccakPieceOfBit j with | some p => G p j | none => 0) =
      ∑ p ∈ range 54, ∑ z ∈ range 16, G p (keccakPieceBit p + z) := by
  have e : ∀ j ∈ range 1600, (match keccakPieceOfBit j with | some p => G p j | none => 0) =
      ∑ p ∈ range 54, if keccakPieceOfBit j = some p then G p j else 0 := by
    intro j hj
    rcases h : keccakPieceOfBit j with _ | p
    · exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
    · have hp := ((keccakPieceOfBit_eq_some (Finset.mem_range.1 hj)).1 h).1
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq (range 54) p (fun p ↦ G p j), ite_eq_left (Finset.mem_range.2 hp)]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_range.1 hp
  have hb := (keccakPieceBit_bounds p hp').2.2
  rw [← Finset.sum_filter]
  have hf : (range 1600).filter (fun j ↦ keccakPieceOfBit j = some p) =
      (range 16).map ⟨(keccakPieceBit p + ·), add_right_injective _⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hj, h⟩
      have := (keccakPieceOfBit_eq_some hj).1 h
      exact ⟨j - keccakPieceBit p, by omega, by omega⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by omega, pieceOfBit_at p hp' z hz⟩
  simp only [hf, Finset.sum_map, Function.Embedding.coeFn_mk]

theorem firstWeights_getD {wordPt : List E} (hl : wordPt.length = 7) {j : ℕ} (hj : j < 1600) :
    (firstWeights wordPt).getD j 0 = eqAt wordPt (j / 64) * eOfNat (2 ^ (j % 64)) +
      match keccakPieceOfBit j with
      | some p => eqAt wordPt (25 + p) * eOfNat (2 ^ (j % 16))
      | none => 0 := by
  rw [firstWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  rw [eqKernel_getD, hl, ite_eq_left (by omega)]
  rcases h : keccakPieceOfBit j with _ | p
  · rfl
  · have hp := ((keccakPieceOfBit_eq_some hj).1 h).1
    simp only [eqKernel_getD, hl, show 25 + p < 2 ^ 7 by omega, ↓reduceIte]

/-- A lane word in `E`: its bits times `K(1 << z)`. -/
theorem ofK_outWord_lane (a : KeccakState) {l : ℕ} (hl : l < 25) :
    ofK (outWord a l) = ∑ z ∈ range 64, bitE (sbit a (64 * l + z)) * eOfNat (2 ^ z) := by
  rw [outWord, keccakOutputWord, ite_eq_left hl, ofK_ofBits]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [sbit_lane a l (Finset.mem_range.1 hz)]
  rfl

/-- A piece in `E`: its sixteen bits from `keccakPieceBit p` on times `K(1 << z)`. -/
theorem ofK_outWord_piece (a : KeccakState) {p : ℕ} (hp : p < 54) :
    ofK (outWord a (25 + p)) =
      ∑ z ∈ range 16, bitE (sbit a (keccakPieceBit p + z)) * eOfNat (2 ^ z) := by
  have hb := keccakPieceBit_bounds p hp
  have e : outWord a (25 + p) = K.ofBits ((Keccak.lane a (keccakPieceBit p / 64)).toNat /
      2 ^ (keccakPieceBit p % 64) % 2 ^ 16) := by
    rw [outWord, keccakOutputWord, ite_eq_right (by omega), show 25 + p - 25 = p by omega]
  rw [e]
  generalize keccakPieceBit p = b at hb ⊢
  rw [ofK_ofBits, show 64 = 16 + 48 from rfl, Finset.sum_range_add]
  have h48 : ∑ x ∈ range 48, bitE (((Keccak.lane a (b / 64)).toNat / 2 ^ (b % 64) %
      2 ^ 16).testBit (16 + x)) * eOfNat (2 ^ (16 + x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega), Bool.false_and, bitE_false,
        zero_mul]
  rw [h48, add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [Nat.testBit_mod_two_pow, decide_eq_true hz', Bool.true_and, Nat.testBit_div_two_pow, sbit,
    show (b + z) / 64 = b / 64 by omega, show (b + z) % 64 = z + b % 64 by omega]
  rfl

/-- **The first claim's weights read a state's output words.** -/
theorem sum_firstWeights {wordPt : List E} (hl : wordPt.length = 7) (a : KeccakState) :
    ∑ j ∈ range 1600, (firstWeights wordPt).getD j 0 * bitE (sbit a j) =
      ∑ w ∈ range keccakOutputWords, eqAt wordPt w * ofK (outWord a w) := by
  rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [firstWeights_getD hl (Finset.mem_range.1 hj), add_mul],
    Finset.sum_add_distrib, keccakOutputWords_eq, show 79 = 25 + 54 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show 1600 = 25 * 64 from rfl, Finset.sum_range_mul]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    rw [ofK_outWord_lane a (Finset.mem_range.1 hl'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
    ring
  · have e : ∀ j, (match keccakPieceOfBit j with
        | some p => eqAt wordPt (25 + p) * eOfNat (2 ^ (j % 16))
        | none => 0) * bitE (sbit a j) = match keccakPieceOfBit j with
        | some p => eqAt wordPt (25 + p) * eOfNat (2 ^ (j % 16)) * bitE (sbit a j)
        | none => 0 := fun j ↦ by
      rcases keccakPieceOfBit j with _ | p <;> simp
    simp only [e]
    rw [sum_pieceOfBit (fun p j ↦ eqAt wordPt (25 + p) * eOfNat (2 ^ (j % 16)) * bitE (sbit a j))]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    have hb := (keccakPieceBit_bounds p hp').1
    rw [ofK_outWord_piece a hp', Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [show (keccakPieceBit p + z) % 16 = z by omega]
    ring

/-- **The first claim on a candidate**: the output words, combined. -/
theorem firstClaim_sum (P : ℕ) (col : ℕ → K) {inst wordPt : List E} (hi : inst.length = P + 4)
    (hl : wordPt.length = 7) (output : List E) :
    claimSum (statesAt (P + 4) col 0) P (keccakFirstClaim inst wordPt output).point
        (keccakFirstClaim inst wordPt output).mu (keccakFirstClaim inst wordPt output).weights =
      ∑ w ∈ range keccakOutputWords, eqAt wordPt w *
        stepMle (P + 4) inst (fun x ↦ outWord (keccakF1600 (inState (P + 4) col x)) w) := by
  have ha : (inst.take 4).length = 4 := by simp [hi]
  rw [firstClaim_point, firstClaim_mu, firstClaim_weights]
  simp only [claimSum, stAt]
  have e : ∀ z, ∑ i ∈ range 16, (eqKernel (inst.take 4)).getD i 0 * ∑ j ∈ range 1600,
      (firstWeights wordPt).getD j 0 * bitE (statesAt (P + 4) col 0 (i + 16 * z) j) =
      ∑ i ∈ range 16, eqAt (inst.take 4) i * (fun x ↦ ∑ w ∈ range keccakOutputWords,
        eqAt wordPt w * ofK (outWord (keccakF1600 (inState (P + 4) col x)) w)) (i + 16 * z) := by
    intro z
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [eqKernel_getD, ha, ite_eq_left (show i < 2 ^ 4 by
      have := Finset.mem_range.1 hi'; simpa using this)]
    refine congrArg _ ?_
    simp only [statesAt, Nat.sub_zero, stepState_24]
    exact sum_firstWeights hl _
  simp only [e]
  rw [sum_split ha (fun x ↦ ∑ w ∈ range keccakOutputWords, eqAt wordPt w *
    ofK (outWord (keccakF1600 (inState (P + 4) col x)) w)), List.take_append_drop]
  simp only [stepMle, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ### The mismatch table -/

variable (h : ℕ)

/-- The `79` mismatches: each output word's true value at `inst` against the claimed one. -/
def startDelta (col : ℕ → K) (inst output : List E) (w : ℕ) : E :=
  if w < keccakOutputWords then
    stepMle h inst (fun x ↦ outWord (keccakF1600 (inState h col x)) w) + output.getD w 0
  else 0

theorem add_eq_zero_iff_E {a b : E} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- A zero mismatch table: the output-word claims hold. -/
theorem claims_of_zeroOn (col : ℕ → K) (inst output : List E)
    (hz : ZeroOn (startDelta h col inst output) [] 7) : outClaimsTrue h col inst output := by
  rw [zeroOn_nil] at hz
  intro w hw
  have := hz w (by rw [keccakOutputWords_eq] at hw; omega)
  rw [startDelta, ite_eq_left hw] at this
  exact add_eq_zero_iff_E.1 this

/-- **After the challenges**: a true first claim leaves the mismatch table's extension zero at
them. -/
theorem zeroOn_of_first (P : ℕ) (hP : h = P + 4) (col : ℕ → K) {inst wordPt output : List E}
    (hi : inst.length = h) (hl : wordPt.length = 7) (ho : output.length = keccakOutputWords)
    (htrue : ClaimTrue (statesAt h col 0) P (keccakFirstClaim inst wordPt output)) :
    ZeroOn (startDelta h col inst output) wordPt 7 := by
  subst hP
  rw [zeroOn_full _ hl]
  rw [ClaimTrue, firstClaim_sum P col hi hl] at htrue
  have hval : (keccakFirstClaim inst wordPt output).value =
      ∑ w ∈ range keccakOutputWords, eqAt wordPt w * output.getD w 0 := by
    rw [firstClaim_value, ← ho]
    exact dot_eqKernel wordPt output (by rw [ho, hl]; decide)
  rw [hval] at htrue
  rw [show 2 ^ 7 = keccakOutputWords + 49 from rfl, Finset.sum_range_add]
  have h30 : ∑ x ∈ range 49, eqAt wordPt (keccakOutputWords + x) *
      startDelta (P + 4) col inst output (keccakOutputWords + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [startDelta, ite_eq_right (by omega), mul_zero]
  rw [h30, add_zero]
  have hw : ∀ w ∈ range keccakOutputWords, eqAt wordPt w * startDelta (P + 4) col inst output w =
      eqAt wordPt w * stepMle (P + 4) inst
        (fun x ↦ outWord (keccakF1600 (inState (P + 4) col x)) w) +
      eqAt wordPt w * output.getD w 0 := fun w hw ↦ by
    rw [startDelta, ite_eq_left (Finset.mem_range.1 hw), mul_add]
  rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib, ← htrue]
  exact CharTwo.add_self_eq_zero _

end

/-!
## The layers

`keccakLayers (List.range 24)` (`crates/verifier/src/keccak.rs`) runs `verifyKeccakLayer` at
steps `0, …, 23`. On a candidate's column `qk q`, the states at depth `d` are `statesAt … d`
(`24 - d` rounds into the permutation), and depth `d` is the round of depth `d + 1`
(`claimTrue_round`), so `layerSpec` chains (`layersSpec`): from doom of the claim at depth `d` to
doom of the claim at depth `24`, on the committed inputs.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- **The layers from depth `d`**: lead `T` (`0` when a layer is left, as it starts with a
read); each layer's groups as in `layerSpec`. -/
noncomputable def layersSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax) (hβ : (L₀ : ℝ≥0∞) * errE 2 + T ≤ εmax) :
    (n d : ℕ) → d + n = 24 → (claim : KeccakClaim) → ClaimShape P claim →
      Spec (keccakLayers (List.range' d n) claim)
        (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShape P c ∧
          Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 24) P c ∧ R q) h) εmax T T
  | 0, d, hd, claim, hs =>
    (Spec.ret (Post := fun c h ↦ ClaimShape P c ∧
        Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 24) P c ∧ R q) h) claim).mono
      (fun _ h' ↦ ⟨hs, by rw [show d = 24 by omega] at h'; exact h'⟩) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec (T := T) hst hcard R (fun q ↦ statesAt (P + 4) (qk q) (d + 1)) d P claim hs h46
      h3 hβ).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_round (P + 4) (qk q) (by omega) P claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl zero_le le_rfl).bind' fun c ↦
    if hc : ClaimShape P c then
      (layersSpec hst hcard R qk P h46 h3 hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end

/-!
## Sums over the cube

* `cube_plainFamily`: a sum over the cube of a summand of degree `d` in each coordinate is a
  plain sumcheck family of degree `d`;
* `col_split`: the column's multilinear extension, step bits low and slot bits high, slot by
  slot.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

/-- The sum over the remaining cube of `φ`, the first coordinates bound to `acc`. -/
noncomputable def cubeSum (φ : List E → E) (n : ℕ) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), φ (acc ++ bitsE u (n - acc.length))

theorem cube_plainFamily {β : Type} (φ : β → List E → E) {d : ℕ} (n : ℕ)
    (hφ : ∀ q pre post, PolyLE d fun x ↦ φ q (pre ++ x :: post)) :
    PlainFamily (fun q acc ↦ cubeSum (φ q) n acc) d n := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, cubeSum (φ q) n (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (n - (acc.length + 1))), φ q (acc ++ x :: bitsE u (n - (acc.length + 1))) := by
      intro x
      simp only [cubeSum, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    exact PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      φ q (acc ++ x :: bitsE u (n - (acc.length + 1)))) (PolyLE.sum _ fun u _ ↦ hφ q acc _)
      fun x ↦ (e x).symm
  · simp only [cubeSum, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul, bitsE_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

theorem cubeSum_nil (φ : List E → E) (n : ℕ) :
    cubeSum φ n [] = ∑ u ∈ range (2 ^ n), φ (bitsE u n) := by
  simp [cubeSum]

theorem cubeSum_full (φ : List E → E) {n : ℕ} {acc : List E} (h : acc.length = n) :
    cubeSum φ n acc = φ acc := by
  rw [cubeSum, h, Nat.sub_self]
  simp [bitsE]

/-- A product of two multilinear extensions has degree two in each coordinate. -/
theorem polyLE_mle_mul (f g : ℕ → E) (N M : ℕ) (pre post : List E) :
    PolyLE 2 fun x ↦ (∑ o ∈ range N, eqAt (pre ++ x :: post) o * f o) *
      ∑ o ∈ range M, eqAt (pre ++ x :: post) o * g o :=
  PolyLE.mul (polyLE_mle pre post N f) (polyLE_mle pre post M g)

/-- **The column's multilinear extension**, step bits low and slot bits high. -/
theorem col_split {h : ℕ} {a s : List E} (ha : a.length = h) (F : ℕ → E) :
    ∑ n ∈ range (2 ^ (h + s.length)), eqAt (a ++ s) n * F n =
      ∑ o ∈ range (2 ^ s.length), eqAt s o * ∑ x ∈ range (2 ^ h), eqAt a x * F (x + 2 ^ h * o) := by
  rw [pow_add, mul_comm, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  have hd : (2 ^ h * o + x) / 2 ^ h = o := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
  have hmod : (2 ^ h * o + x) % 2 ^ h = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  rw [eqAt_append, ha, hd, eqAt_mod a, ha, hmod, show 2 ^ h * o + x = x + 2 ^ h * o by ring]
  ring

end

/-!
## The inputs' opening

The claim at depth `24` is on the committed inputs, slot `ℓ` of `q_keccak` holding lane `ℓ` of
the input (`doc/leanvm` eq. `keccak:eq:in`). With `Φ(i)` the claim's sum restricted to instance
`i`:

* the instance rounds (`crates/verifier/src/keccak.rs`):
  `Fl acc = Σ_u μ̃(acc ++ u)·Φ̃(acc ++ u)`, a plain family of degree two on four bits, `claimSum`
  before (`Fl_nil`);
* the slot rounds: with the instance point `λ`, `Fs acc = μ̃(λ) · Σ_u Σ_z W̃_z(acc ++ u)·S̃_z(acc ++ u)`
  on five bits, `W_z(o)` the slot weights (`slotW`), `S_z(o)` slice `z` of slot `o` at the point
  `(λ, r_pack)` (`sliceMle`); before, `μ̃(λ)·Φ̃(λ)` (`Fs_nil`, by `phi_eq`: the claim's positions
  are the slots' slices);
* `S̃_z(ρ)` is slice `z`'s multilinear extension at `(λ, r_pack, ρ)`, the slice claims.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

variable (P : ℕ)

/-- The claim at depth `24` restricted to instance `i`. -/
noncomputable def PhiI (col : ℕ → K) (claim : KeccakClaim) (i : ℕ) : E :=
  ∑ z ∈ range (2 ^ P), eqAt claim.point z *
    ∑ j ∈ range 1600, claim.weights.getD j 0 * bitE (stAt (statesAt (P + 4) col 24) z i j)

/-- The instance weights, extended over the four instance bits. -/
noncomputable def MuT (mu pt : List E) : E := ∑ i ∈ range (2 ^ 4), eqAt pt i * mu.getD i 0

/-- `Φ`, extended over the four instance bits. -/
noncomputable def PhiT (col : ℕ → K) (claim : KeccakClaim) (pt : List E) : E :=
  ∑ i ∈ range (2 ^ 4), eqAt pt i * PhiI P col claim i

/-- The instance rounds' family. -/
noncomputable def Fl (col : ℕ → K) (claim : KeccakClaim) (acc : List E) : E :=
  cubeSum (fun pt ↦ MuT claim.mu pt * PhiT P col claim pt) 4 acc

theorem Fl_plainFamily {β : Type} (qk : β → ℕ → K) (claim : KeccakClaim) :
    PlainFamily (fun q acc ↦ Fl P (qk q) claim acc) 2 4 :=
  cube_plainFamily (fun q pt ↦ MuT claim.mu pt * PhiT P (qk q) claim pt) 4
    fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post

theorem Fl_nil (col : ℕ → K) (claim : KeccakClaim) :
    Fl P col claim [] = claimSum (statesAt (P + 4) col 24) P claim.point claim.mu claim.weights := by
  rw [Fl, cubeSum_nil]
  have hu : ∀ u ∈ range (2 ^ 4), MuT claim.mu (bitsE u 4) * PhiT P col claim (bitsE u 4) =
      claim.mu.getD u 0 * PhiI P col claim u := by
    intro u hu
    rw [MuT, PhiT, sum_eqAt_bitsE (Finset.mem_range.1 hu), sum_eqAt_bitsE (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, claimSum]
  simp only [PhiI, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Slice `z` of slot `o` at the steps' point `a`. -/
noncomputable def sliceMle (col : ℕ → K) (a : List E) (o z : ℕ) : E :=
  ∑ x ∈ range (2 ^ (P + 4)), eqAt a x * bitE ((col (x + 2 ^ (P + 4) * o)).toBitVec.getLsbD z)

omit P in
/-- The slot weights of the claim at depth `24`, slice `z`, extended over the slot bits. -/
noncomputable def Ws (claim : KeccakClaim) (z : ℕ) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ 5), eqAt pt o * slotW claim.weights o z

/-- Slice `z` at `(λ, r_pack)`, extended over the slot bits. -/
noncomputable def Qs (col : ℕ → K) (a : List E) (z : ℕ) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ 5), eqAt pt o * sliceMle P col a o z

/-- The slot rounds' family, at the instance point `low`. -/
noncomputable def Fs (col : ℕ → K) (claim : KeccakClaim) (low : List E) (acc : List E) : E :=
  cubeSum (fun pt ↦ MuT claim.mu low * ∑ z ∈ range 64,
    Ws claim z pt * Qs P col (low ++ claim.point) z pt) 5 acc

theorem Fs_plainFamily {β : Type} (qk : β → ℕ → K) (claim : KeccakClaim) (low : List E) :
    PlainFamily (fun q acc ↦ Fs P (qk q) claim low acc) 2 5 :=
  cube_plainFamily (fun q pt ↦ MuT claim.mu low * ∑ z ∈ range 64,
      Ws claim z pt * Qs P (qk q) (low ++ claim.point) z pt) 5
    fun _ pre post ↦ PolyLE.const_mul (PolyLE.sum _ fun _ _ ↦
      polyLE_mle_mul _ _ _ _ pre post) _

/-- The states at depth `24` are the committed inputs' bits. -/
theorem statesAt_24 (col : ℕ → K) (x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesAt (P + 4) col 24 x j =
      (col (x + 2 ^ (P + 4) * (j / 64))).toBitVec.getLsbD (j % 64) := by
  rw [statesAt, Nat.sub_self, stepState, roundsFrom_zero, sbit, lane_inState _ _ _ (by omega)]
  rfl

/-- The claim at depth `24` on step `x`. -/
noncomputable def Gin (col : ℕ → K) (claim : KeccakClaim) (x : ℕ) : E :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitE ((col (x + 2 ^ (P + 4) * (j / 64))).toBitVec.getLsbD (j % 64))

theorem Gin_eq (col : ℕ → K) (claim : KeccakClaim) (x : ℕ) :
    Gin P col claim x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitE ((col (x + 2 ^ (P + 4) * l)).toBitVec.getLsbD z) := by
  rw [Gin, show 1600 = 25 * 64 from rfl, Finset.sum_range_mul 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- **The claim's positions are the slots' slices**: `Φ̃(λ)` is the slot-weighted sum of the
slices at `(λ, r_pack)`. -/
theorem phi_eq (col : ℕ → K) (claim : KeccakClaim) {low : List E}
    (hlow : low.length = 4) :
    PhiT P col claim low = ∑ o ∈ range (2 ^ 5), ∑ z ∈ range 64,
      slotW claim.weights o z * sliceMle P col (low ++ claim.point) o z := by
  have hX : ∀ z i, ∑ j ∈ range 1600, claim.weights.getD j 0 *
      bitE (stAt (statesAt (P + 4) col 24) z i j) = Gin P col claim (i + 16 * z) := fun z i ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [stAt, statesAt_24 P col _ (Finset.mem_range.1 hj)]
  have hphi : PhiT P col claim low = ∑ z ∈ range (2 ^ P), eqAt claim.point z *
      ∑ i ∈ range 16, eqAt low i * Gin P col claim (i + 16 * z) := by
    rw [PhiT]
    simp only [PhiI, hX]
    rw [show (2 : ℕ) ^ 4 = 16 from rfl]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hphi, sum_split hlow (Gin P col claim)]
  -- the slots: `o = ℓ` for `o < 25`, nothing above
  rw [show 2 ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have hzero : ∑ x ∈ range 7, ∑ z ∈ range 64,
      slotW claim.weights (25 + x) z * sliceMle P col (low ++ claim.point) (25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotW, ite_eq_right (by omega), zero_mul]
  rw [hzero, add_zero]
  simp only [Gin_eq, sliceMle, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl' := Finset.mem_range.1 hl
  have hz' := Finset.mem_range.1 hz
  rw [slotW, ite_eq_left ⟨hl', hz'⟩]
  ring

theorem Fs_nil (col : ℕ → K) (claim : KeccakClaim) {low : List E}
    (hlow : low.length = 4) :
    Fs P col claim low [] = MuT claim.mu low * PhiT P col claim low := by
  rw [Fs, cubeSum_nil, ← Finset.mul_sum, phi_eq P col claim hlow]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [Ws, Qs, sum_eqAt_bitsE (Finset.mem_range.1 hu), sum_eqAt_bitsE (Finset.mem_range.1 hu)]

omit P in
/-- **The verifier's slot weights** are `W̃_z(ρ)`. -/
theorem fold_in (claim : KeccakClaim) {slot : List E} (hslot : slot.length = 5) {z : ℕ}
    (hz : z < 64) : (keccakSlotWeights slot claim.weights).getD z 0 = Ws claim z slot :=
  keccakSlotWeights_getD hslot claim.weights hz

/-- The slices at `(λ, r_pack, ρ)` are `S̃_z(ρ)`. -/
theorem slices_eq (col : ℕ → K) {a slot : List E} (ha : a.length = P + 4) (hslot : slot.length = 5)
    (z : ℕ) :
    ∑ n ∈ range (2 ^ (P + 4 + 5)), eqAt (a ++ slot) n * bitE ((col n).toBitVec.getLsbD z) =
      Qs P col a z slot := by
  rw [← hslot, col_split ha, Qs, hslot]
  rfl

end

/-!
## The inputs' opening as a specification

`inputTail` is the end of `verify_keccak` (`crates/verifier/src/keccak.rs`): the instance
rounds, the slot rounds, the `64` slices and the check `μ̃(λ)·⟨W̃(ρ), s⟩ = value`. `inputSpec`: from
doom of "the claim at depth `24` holds of the committed inputs" to doom of "the `64` slice claims
hold at `(λ, r_pack, ρ)`", each of the nine challenges escaping at `L₀·2/|E|`; the carried
predicate `R` rides along.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

/-- The end of `verify_keccak`, after the layers. -/
def inputTail (claim : KeccakClaim) : VerifierProgram (List E × List E) :=
  sumcheck claim.value 3 (List.replicate 4 none) >>= fun y ↦
  sumcheck y.2 3 (List.replicate keccakLaneBits none) >>= fun x ↦
  VerifierProgram.readScalars kBits >>= fun slices ↦
  VerifierProgram.require
    (multilinearEval claim.mu y.1 * dot (keccakSlotWeights x.1 claim.weights) slices = x.2) >>=
    fun _ ↦
  pure (y.1 ++ claim.point ++ x.1, slices)

theorem multilinearEval_mu {mu low : List E} (hmu : mu.length = 16) (hlow : low.length = 4) :
    multilinearEval mu low = MuT mu low := by
  rw [multilinearEval_eq low mu (by rw [hmu, hlow]; rfl), MuT, hlow]

/-- **The final check**: with true slices, the check gives the slot rounds' last claim. -/
theorem final_in (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    {low slot slices : List E} (hlow : low.length = 4) (hslot : slot.length = 5) (value : E)
    (hs : slicesTrue (P + 4) col (low ++ claim.point ++ slot) slices)
    (hc : multilinearEval claim.mu low * dot (keccakSlotWeights slot claim.weights) slices =
      value) :
    value = Fs P col claim low slot := by
  have ha : (low ++ claim.point).length = P + 4 := by
    simp [hlow, hshape.2.1]; omega
  rw [← hc, Fs, cubeSum_full _ hslot, multilinearEval_mu hshape.1 hlow,
    dot_eq _ _ (by rw [keccakSlotWeights_length, hs.2.1]), keccakSlotWeights_length]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hz' := Finset.mem_range.1 hz
  rw [fold_in claim hslot hz', hs.2.2 z hz', ← slices_eq P col ha hslot z]

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- **The inputs' opening.** Lead `0`; the nine sumcheck challenges' groups `L₀·2/|E|`, the
follower's lead `T` after the slices. -/
noncomputable def inputSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (hT : T ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax) :
    Spec (inputTail claim)
      (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 24) P claim ∧ R q))
      (fun res h ↦ Doomed C (fun q ↦ slicesTrue (P + 4) (qk q) res.1 res.2 ∧ R q) h) εmax 0 T :=
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  have he : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by rw [add_zero]; exact h2
  ((sumcheckSpec (T := 0) hst hcard R (Fl_plainFamily P qk claim) (count := 3) (by norm_num)
    (by norm_num) h0 he 4 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by rw [ClaimTrue, ← Fl_nil, hv], hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun y ↦
  if hy : y.1.length = 4 then
    ((sumcheckSpec (T := 0) hst hcard R (Fs_plainFamily P qk claim y.1) (count := 3)
      (by norm_num) (by norm_num) h0 he 5 [] y.2 (by simp)).mono
      (fun _ (hd : y.1.length = 4 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [List.nil_append, Fl, cubeSum_full _ hy, hv, Fs_nil P (qk q) claim hy], hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun x ↦
    if hx : x.1.length = 5 then
      ((doomReadN (T := T) hst (fun q ↦ x.2 = Fs P (qk q) claim y.1 x.1 ∧ R q) hT 63).mono
        (fun _ (hd : x.1.length = 5 ∧ Doomed C _ _) ↦ by simpa using hd.2) (fun _ _ h' ↦ h')
        le_rfl le_rfl le_rfl).bind' fun slices ↦
      (Spec.require
        (Pre := fun h ↦ slices.length = 63 + 1 ∧
          Doomed C (fun q ↦ x.2 = Fs P (qk q) claim y.1 x.1 ∧ R q) h)
        (Post := fun _ h ↦ Doomed C (fun q ↦
          slicesTrue (P + 4) (qk q) (y.1 ++ claim.point ++ x.1) slices ∧ R q) h)
        fun _ hd hc ↦ Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦
          ⟨final_in P (qk q) claim hshape hy hx _ hs hc, hR⟩).bind' fun _ ↦
      (Spec.ret (y.1 ++ claim.point ++ x.1, slices)).mono
        (fun _ hd ↦ hd) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hx hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end

/-!
## `verifyKeccak` as a specification

`verify_keccak` (`crates/verifier/src/keccak.rs`) is `gkrProg` (by `rfl`): the seven output-word
challenges, twenty-four layers and the inputs' opening (`inputTail`). Candidates are stacks of type
`β`, each with its `q_keccak` column `qk q` (word `n` at `qk q n`); `C h` is the set of candidates a
history binds (`Stable`, at most `L₀`).

**Alive predicates**, in order (`R` is carried throughout):

| after | a candidate `q` is alive when |
| --- | --- |
| the start | `outClaimsTrue` at `inst` |
| `j` of the seven word challenges | the mismatch table's extension at them is zero (`ZeroOn`) |
| each layer | as in `layerSpec` |
| the inputs' opening | as in `inputSpec` |

**Escape bounds** (each group, `|E| = 2^128`): the start's seven challenges `L₀/|E|` each (lead
`L₀·7/|E|`, after a grind of zero bits); per layer, `s` at `L₀·46/|E|` after a grind of
`grindingBits 46 = 3` bits (`h46`, the discounted bound), each of the `P` pack rounds and `11`
position rounds at `L₀·3/|E|` (`h3`), `β` at `L₀·2/|E|` after a grind of zero bits; the opening's
`4 + 5` rounds at `L₀·2/|E|`. At `L₀ = 1` each is within `2^-125`, and their sum over the
twenty-four layers is `(7 + 24·(3P + 81) + 18)/|E|`, `(72κ + 1681)/|E|` for `κ = P + 4`
(`doc/leanvm`, `keccak:soundness`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

/-! ### The program -/

/-- `verify_keccak`, the `do` block's join points inlined. -/
def gkrProg (inst output : List E) : VerifierProgram (List E × List E) :=
  VerifierProgram.sampleChallenges keccakOutputWordBits >>= fun wordPt ↦
  keccakLayers (List.range 24) (keccakFirstClaim inst wordPt output) >>= fun claim ↦
  inputTail claim

/-- The grind before the output-word challenges, for seven coordinates, is of zero bits:
`verify_keccak` is `gkrProg`. -/
theorem verifyKeccak_eq (inst output : List E) : verifyKeccak inst output = gkrProg inst output := by
  unfold verifyKeccak
  rw [grindingBits_eq_zero_of_le (show keccakOutputWordBits ≤ 8 by decide)]
  rfl

/-! ### The specification -/

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The postcondition: the slice claims. -/
def KeccakPost (qk : β → ℕ → K) (R : β → Prop) (P : ℕ) (C : List Ev → Set β)
    (res : List E × List E) (h : List Ev) : Prop :=
  Doomed C (fun q ↦ slicesTrue (P + 4) (qk q) res.1 res.2 ∧ R q) h

/-! ### The start -/

/-- The escape bound of the `i`-th of `n` zero-test coordinates (`1` past them, never used). -/
noncomputable def ztE (n i : ℕ) : ℝ≥0∞ := if i < n then errE 1 else 1

omit [Finite β] in
theorem zt_escape (δ : β → ℕ → E) (R : β → Prop) (pre : List E) {n : ℕ}
    (hpre : pre.length + n = 7) (acc : List E) (q : β)
    (hq : ¬ (ZeroOn (δ q) (pre ++ acc) 7 ∧ R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (pre ++ (acc ++ [c])) 7 ∧ R q)) ≤ ztE n acc.length := by
  unfold ztE
  split_ifs with hn
  · by_cases hR : R q
    · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
        (zeroOn_escape (δ q) (acc := pre ++ acc) (by simp; omega) fun h ↦ hq ⟨h, hR⟩)
      rw [List.append_assoc]; exact hc.1
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _

theorem lead_eq (L₀ : ℕ) :
    (∑ i ∈ range 7, (L₀ : ℝ≥0∞) * ztE 7 (0 + i)) + 0 = (L₀ : ℝ≥0∞) * errE 7 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ztE, errE]
  norm_num
  ring

open Classical in
/-- **The Keccak reduction** (`verify_keccak`, `keccak.rs`), round by round: from doom of "the
output-word claims hold at `inst`" to doom of "the `64` slice claims it leaves hold". Lead
`L₀·7/|E|` (the output-word challenges); every other group's lead is at most `L₀·46/|E| ≤ εmax`;
the follower's lead `T` after the slices. -/
noncomputable def gkrSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {inst output : List E} (hi : inst.length = P + 4)
    (ho : output.length = keccakOutputWords) (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax) :
    Spec (verifyKeccak inst output)
      (Doomed C (fun q ↦ outClaimsTrue (P + 4) (qk q) inst output ∧ R q))
      (KeccakPost qk R P C) εmax ((L₀ : ℝ≥0∞) * errE 7) T :=
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  have h2 : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax := le_trans (by gcongr; exact errE_mono (by norm_num)) h3
  have h2' : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by rw [add_zero]; exact h2
  let δ := fun q ↦ startDelta (P + 4) (qk q) inst output
  Spec.congr (verifyKeccak_eq inst output).symm <|
  Spec.congr (p := VerifierProgram.sampleChallenges 7 >>= fun wordPt ↦
      keccakLayers (List.range' 0 24) (keccakFirstClaim inst wordPt output) >>= fun claim ↦
      inputTail claim) (by rw [gkrProg, List.range_eq_range']; rfl) <|
  ((doomSampleN (εmax := εmax) (T := 0) hst hcard (fun acc q ↦ ZeroOn (δ q) ([] ++ acc) 7 ∧ R q)
    (ztE 7) (fun acc q hq ↦ zt_escape δ R [] (by simp) acc q hq) 7 []).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨claims_of_zeroOn (P + 4) (qk q) inst output (by simpa using hz), hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (lead_eq L₀)) le_rfl).bind' fun wordPt ↦
  if hl : wordPt.length = 7 then
    ((layersSpec (T := 0) hst hcard R qk P h46 h3 h2' 24 0 rfl
        (keccakFirstClaim inst wordPt output) (firstClaim_shape wordPt output hi)).mono
      (fun _ (hd : wordPt.length = 7 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨htrue, hR⟩ ↦
        ⟨by simpa using zeroOn_of_first (P + 4) P rfl (qk q) hi hl ho htrue, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShape P claim then
      (inputSpec hst hcard R qk P claim hc hT h2).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h')
        le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end

end

end LeanVM.Protocol.KeccakGkr
