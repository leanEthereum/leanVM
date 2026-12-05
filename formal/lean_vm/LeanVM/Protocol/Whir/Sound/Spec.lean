module

public import LeanVM.Protocol.EndToEnd.Candidates
import LeanVM.Protocol.ToArkLib.Whir.Interleaved
public import LeanVM.Protocol.Whir.Sound.Prob
import LeanVM.Protocol.ToArkLib.Whir.Counting
import LeanVM.Protocol.Field
public import LeanVM.Protocol.Whir.Sound.FoldRound
public import LeanVM.Protocol.Whir.Sound.Weights
public import LeanVM.Protocol.Whir.Sound.Tuple
import LeanVM.ToMathlib.List
public import LeanVM.Protocol.Compile.SpecRules.Leaves
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.CodingTheory.ReedSolomon
public import Mathlib.Tactic
public import LeanVM.Protocol.Whir.Sound.Novel
public import LeanVM.Protocol.Whir.Sound.Lanes
public import LeanVM.Protocol.Whir.NovelBasis
import LeanVM.Protocol.Verifier.WhirTarget
public import LeanVM.Protocol.Verifier.Phases

-- LeanVM/Protocol/Whir/Sound/Candidates.lean
section

/-!
# The level-0 list and the candidates

The level-0 oracle of the deployed WHIR opening (`verify_whir` level `0`,
`crates/verifier/src/whir.rs` at leanVM `40f877dc`)
is the committed word read lane by lane: lane `u` of column `v` is `laneOf W u v`, word `63 − u`
of leaf `v` (the program's `row.reverse.map ofK`), `laneWord μ R W`.

* `isInK_of_agree`: a codeword of the `E`-code whose entries lie in `K` on at least `2^κ`
  coordinates has a `K`-valued message. The message's limb `1` encodes a `K`-codeword vanishing
  on those coordinates, hence vanishes.
* `exists_map_of_isInK`: a polynomial over `E` of degree at most `d` with values in `K` at more
  than `d` points of `K` is over `K`, so a level-0 list member at a threshold above its degree is
  (`LeanVM.Protocol.Whir.Sound.Spec` reads a candidate off it).

The candidates are `LeanVM.Protocol.EndToEnd.Candidates`: the stack's block `u` (cells
`x + 2^(μ−6)·u`) is the message of lane `u`, `f(u, x) = q(x, u)` of Annex B "Optimizations".
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## The level-0 word and code -/

/-- The level-0 interleaved word of a committed word: lane `u` of column `v`. -/
def laneWord (μ R : ℕ) (W : Word) : Fin (2 ^ laneBits) → Fin (2 ^ (μ - laneBits + R)) → E :=
  fun u v ↦ laneOf W u v

/-! ## `K`-valuedness -/

section Limbs

variable {κ R : ℕ}

/-- The limb `i` of a message, as a `K`-valued message. -/
def msgLimb (g : (Fin κ → Bool) → E) (i : Fin 2) : (Fin κ → Bool) → K := fun u ↦ (g u).limb i

/-- A message is the sum of its limbs in the basis `1, y`. -/
theorem msg_eq_limbs (g : (Fin κ → Bool) → E) :
    g = (fun u ↦ ofK (msgLimb g 0 u)) + y • (fun u ↦ ofK (msgLimb g 1 u)) := by
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, msgLimb]
  conv_lhs => rw [E.eq_sum_limbs (g u)]
  ring

/-- The encoding of a message, limb by limb: limb `i` of a codeword entry is the `K`-encoding of
limb `i` of the message. -/
theorem enc_eq_ofLimbs (g : (Fin κ → Bool) → E) (v : Fin (2 ^ (κ + R))) :
    enc κ R g v = E.ofLimbs (encK κ R (msgLimb g 0) v) (encK κ R (msgLimb g 1) v) := by
  conv_lhs => rw [msg_eq_limbs g]
  rw [map_add, map_smul, enc_ofK, enc_ofK, ofLimbs_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Limb `i` of a codeword entry is the `K`-encoding of limb `i` of the message. -/
theorem limb_enc (g : (Fin κ → Bool) → E) (v : Fin (2 ^ (κ + R))) (i : Fin 2) :
    (enc κ R g v).limb i = encK κ R (msgLimb g i) v := by
  rw [enc_eq_ofLimbs, limb_ofLimbs]
  fin_cases i <;> rfl

/-- A `K`-message whose encoding vanishes on `2^κ` coordinates is zero. -/
theorem eq_zero_of_encK_vanish (h : κ + R ≤ 64) (a : (Fin κ → Bool) → K)
    (S : Finset (Fin (2 ^ (κ + R)))) (hS : 2 ^ κ ≤ S.card) (hv : ∀ v ∈ S, encK κ R a v = 0) :
    a = 0 := by
  have hmem : enc κ R (fun u ↦ ofK (a u)) ∈ ReedSolomon.code (domain κ R h) (2 ^ κ) := by
    rw [← range_enc h]; exact LinearMap.mem_range_self _ _
  have h0 : enc κ R (fun u ↦ ofK (a u)) = 0 :=
    eq_of_mem_code_of_agreeOn (domain κ R h) hmem (Submodule.zero_mem _) S hS fun v hvS ↦ by
      rw [enc_ofK]; simp [hv v hvS]
  have h1 : (fun u ↦ ofK (a u)) = 0 := enc_injective h (h0.trans (map_zero _).symm)
  funext u
  exact ofK_injective ((congrFun h1 u).trans (by simp))

/-- **`K`-valuedness.** If the encoding of a message lies in `K` on at least `2^κ` coordinates,
every entry of the message lies in `K`. -/
theorem isInK_of_agree (h : κ + R ≤ 64) (g : (Fin κ → Bool) → E)
    (S : Finset (Fin (2 ^ (κ + R)))) (hS : 2 ^ κ ≤ S.card) (hK : ∀ v ∈ S, IsInK (enc κ R g v)) :
    ∀ u, IsInK (g u) := by
  have h1 := eq_zero_of_encK_vanish h (msgLimb g 1) S hS fun v hv ↦ by
    rw [← limb_enc]; exact hK v hv
  exact fun u ↦ congrFun h1 u

end Limbs

/-! ## Stacks from lane messages -/

section Stack

variable {μ : ℕ}

/-- The stack whose block `u` is the `K`-message `a u`: cell `i` is `a (i / 2^κ) (i % 2^κ)`. -/
def stackOf (hμ : laneBits ≤ μ) (a : Fin (2 ^ laneBits) → (Fin (μ - laneBits) → Bool) → K) :
    Column μ :=
  ⟨Vector.ofFn fun i : Fin (2 ^ μ) ↦
    a ⟨i / 2 ^ (μ - laneBits), by
      have hi := i.isLt
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      rwa [Nat.add_sub_cancel' hμ]⟩
      ((bitsEquiv (μ - laneBits)).symm ⟨i % 2 ^ (μ - laneBits), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)⟩

/-- Block `u` of `stackOf a` is `a u`. -/
theorem blockOf_stackOf (hμ : laneBits ≤ μ)
    (a : Fin (2 ^ laneBits) → (Fin (μ - laneBits) → Bool) → K) (u : Fin (2 ^ laneBits)) :
    blockOf (stackOf hμ a) u = fun x ↦ ofK (a u x) := by
  funext x
  have hx := bitsToNat_lt x
  have hlt : bitsToNat x + 2 ^ (μ - laneBits) * u < 2 ^ μ := by
    have hu := u.isLt
    calc bitsToNat x + 2 ^ (μ - laneBits) * u < 2 ^ (μ - laneBits) * (u + 1) := by nlinarith
      _ ≤ 2 ^ (μ - laneBits) * 2 ^ laneBits := Nat.mul_le_mul_left _ hu
      _ = 2 ^ μ := by rw [← pow_add, Nat.sub_add_cancel hμ]
  simp only [EndToEnd.blockOf, stackOf, Vector.getD, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, hlt, dite_true, Option.getD_some]
  congr 2
  · apply Fin.ext
    simp only
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, zero_add]
  · apply (bitsEquiv (μ - laneBits)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [bitsEquiv_val]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- The blocks determine the stack. -/
theorem eq_of_blockOf_eq (hμ : laneBits ≤ μ) {q q' : Column μ}
    (h : ∀ u, blockOf q u = blockOf q' u) : q = q' := by
  obtain ⟨v⟩ := q
  obtain ⟨v'⟩ := q'
  congr 1
  apply Vector.ext
  intro i hi
  -- Cell `i` is cell `x + 2^κ u` of block `u = i / 2^κ`, `x = i % 2^κ`.
  have hu : i / 2 ^ (μ - laneBits) < 2 ^ laneBits := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' hμ]
    exact hi
  have hx : bitsToNat ((bitsEquiv (μ - laneBits)).symm
      ⟨i % 2 ^ (μ - laneBits), Nat.mod_lt _ (Nat.two_pow_pos _)⟩) = i % 2 ^ (μ - laneBits) := by
    rw [← bitsEquiv_val, Equiv.apply_symm_apply]
  have := congrFun (h ⟨i / 2 ^ (μ - laneBits), hu⟩) ((bitsEquiv (μ - laneBits)).symm
      ⟨i % 2 ^ (μ - laneBits), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  simp only [EndToEnd.blockOf, hx, Nat.mod_add_div] at this
  have := ofK_injective this
  simpa [Vector.getD, hi] using this

end Stack

/-! ## Polynomials over `K` -/

open Polynomial in
/-- **`K`-valuedness of a polynomial.** A polynomial over `E` of degree at most `d` whose values at
more than `d` points of `K` lie in `K` is over `K`: its limb `1` polynomial vanishes there. -/
theorem exists_map_of_isInK {P : E[X]} {d : ℕ} (hP : P.natDegree ≤ d) (S : Finset K)
    (hS : d < S.card) (hK : ∀ x ∈ S, IsInK (P.eval (ofK x))) :
    ∃ P₀ : K[X], P = P₀.map (algebraMap K E) := by
  classical
  have hφ : ∀ a : K, algebraMap K E a = ofK a := fun _ ↦ rfl
  let L : Fin 2 → K[X] := fun i ↦ ∑ n ∈ Finset.range (d + 1), monomial n ((P.coeff n).limb i)
  have hcoeff : ∀ i n, (L i).coeff n = (P.coeff n).limb i := by
    intro i n
    simp only [L, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    by_cases hn : n < d + 1
    · rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr hn) h)]
      simp
    · have h0 : ∀ b ∈ Finset.range (d + 1),
          (if b = n then (P.coeff b).limb i else 0) = 0 := fun b hb ↦ by
        have : b ≠ n := by rintro rfl; exact hn (Finset.mem_range.mp hb)
        simp [this]
      rw [Finset.sum_eq_zero h0, coeff_eq_zero_of_natDegree_lt (by omega), limb_zero]
  have hdeg : ∀ i, (L i).natDegree ≤ d := fun i ↦ natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by exact_mod_cast hn)), limb_zero]
  have hsplit : P = (L 0).map (algebraMap K E) + C y * (L 1).map (algebraMap K E) := by
    ext n
    rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, hcoeff, hcoeff, hφ, hφ]
    conv_lhs => rw [E.eq_sum_limbs (P.coeff n)]
    rw [mul_comm y]
  have heval : ∀ x : K, P.eval (ofK x) = E.ofLimbs ((L 0).eval x) ((L 1).eval x) := by
    intro x
    conv_lhs => rw [hsplit]
    rw [ofLimbs_eq, eval_add, eval_mul, eval_C, eval_map, eval_map, ← hφ x, eval₂_hom, eval₂_hom,
      hφ, hφ]
    ring
  have h1 : L 1 = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx ↦ ?_) ((hdeg 1).trans_lt hS)
    have := hK x hx
    rw [heval] at this
    simpa [IsInK] using this
  exact ⟨L 0, by rw [hsplit, h1, Polynomial.map_zero, mul_zero, add_zero]⟩

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Queries.lean
section

/-!
# Uniformity of the query positions

`sample_queries(transcript, 2^depth, t)` (`crates/verifier/src/whir.rs`,
`LeanVM.Protocol.Verifier.sampleQueries`) draws samples `c ∈ E` and reads `int(c)` (`eToNat`,
the two limbs as one 128-bit integer); the chunks
`(int(c) >> (k·depth)) mod 2^depth`, `k < min(128/depth, remaining)`, are the positions.

* `eNatEquiv`: `eToNat` is a bijection `E ≃ [0, 2^128)` (two independent 64-bit limbs).
* `card_chunks`: of the `2^128` samples, exactly `2^(128 − n·depth)·a^n` have their first `n`
  chunks in a set `S` with `a` elements in `[0, 2^depth)`, for `n·depth ≤ 128`.
* `retExp_sampleQueries_le`: the probability that all `t` positions land in `S` is at most
  `(a / 2^depth)^t`, for `1 ≤ depth ≤ 128`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset
  LeanVM.Protocol.Whir

@[expose] public section

/-! ## `int(e)` is uniform on `[0, 2^128)` -/

/-- The limbs of a word as `64`-bit digits. -/
def limbDigits (e : E) : Fin 2 → Fin (2 ^ 64) := fun i ↦ (e.limb i).toBitVec.toFin

theorem limbDigits_injective : Function.Injective limbDigits := by
  intro e e' h
  refine E.ext fun i ↦ ?_
  have := congrFun h i
  simp only [limbDigits] at this
  exact BF64.toBitVec_injective (BitVec.toFin_inj.mp this)

/-- `int(e)` as a digit expansion. -/
theorem eToNat_eq (e : E) : eToNat e = (finFunctionFinEquiv (limbDigits e) : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_two]
  simp only [eToNat, kToNat, limbDigits, BitVec.val_toFin, Fin.val_zero, Fin.val_one]
  ring

/-- **`int` is a bijection `E ≃ [0, 2^128)`.** -/
noncomputable def eNatEquiv : E ≃ Fin ((2 ^ 64) ^ 2) :=
  Equiv.ofBijective (fun e ↦ finFunctionFinEquiv (limbDigits e))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨finFunctionFinEquiv.injective.comp limbDigits_injective, by
        rw [card_E, Fintype.card_fin]; norm_num⟩)

theorem eNatEquiv_val (e : E) : (eNatEquiv e : ℕ) = eToNat e := by
  rw [eToNat_eq]; rfl

/-! ## Counting chunks -/

/-- Chunk `k` of `depth` bits of `x`. -/
def chunk (depth k x : ℕ) : ℕ := x / 2 ^ (k * depth) % 2 ^ depth

theorem chunk_eq_shiftRight (depth k x : ℕ) :
    (x >>> (k * depth)) % 2 ^ depth = chunk depth k x := by
  rw [Nat.shiftRight_eq_div_pow]; rfl

/-- The chunks of `x` below `n` digits are its base-`2^depth` digits. -/
theorem chunk_eq_digit (depth k x : ℕ) : chunk depth k x = x / (2 ^ depth) ^ k % 2 ^ depth := by
  rw [chunk, ← pow_mul, mul_comm]

/-- Adding a multiple of `(2^depth)^n` does not change the chunks below `n`. -/
theorem chunk_add_mul {depth n k : ℕ} (hk : k < n) (y u : ℕ) :
    chunk depth k (y + (2 ^ depth) ^ n * u) = chunk depth k y := by
  rw [chunk_eq_digit, chunk_eq_digit]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show (2 ^ depth) ^ (k + j + 1) * u = (2 ^ depth) ^ k * ((2 ^ depth) ^ (j + 1) * u) by ring,
    Nat.add_mul_div_left _ _ (by positivity), pow_succ, show
      (2 ^ depth) ^ j * 2 ^ depth * u = 2 ^ depth * ((2 ^ depth) ^ j * u) by ring,
    Nat.add_mul_mod_self_left]

/-- **The chunk count**: exactly `2^(128 − n·depth)·a^n` samples have their first `n` chunks in
`S`, with `a` the number of elements of `S` below `2^depth`, for `n·depth ≤ 128`. -/
theorem card_chunks (depth n : ℕ) (hn : n * depth ≤ 128) (S : ℕ → Prop) [DecidablePred S] :
    (univ.filter fun e : E ↦ ∀ k < n, S (chunk depth k (eToNat e))).card =
      2 ^ (128 - n * depth) * (univ.filter fun j : Fin (2 ^ depth) ↦ S j).card ^ n := by
  set M := 2 ^ depth
  set U := 2 ^ (128 - n * depth)
  have hUL : (2 ^ 64) ^ 2 = U * M ^ n := by
    simp only [U, M, ← pow_mul, ← pow_add]
    rw [Nat.mul_comm depth n, Nat.sub_add_cancel hn]
  let P : ℕ → Prop := fun x ↦ ∀ k < n, S (chunk depth k x)
  -- Transport to `Fin (U * M^n)`.
  have h1 : (univ.filter fun e : E ↦ P (eToNat e)).card =
      (univ.filter fun x : Fin (U * M ^ n) ↦ P x).card := by
    let eqv : E ≃ Fin (U * M ^ n) := eNatEquiv.trans (finCongr hUL)
    have hv : ∀ e, (eqv e : ℕ) = eToNat e := fun e ↦ by
      rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, eNatEquiv_val]
    rw [← Finset.card_map eqv.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hv, Equiv.apply_symm_apply]
  -- Split into the high part and the `n` digits.
  have h2 : (univ.filter fun x : Fin (U * M ^ n) ↦ P x).card =
      U * (univ.filter fun y : Fin (M ^ n) ↦ P y).card := by
    have : (univ.filter fun x : Fin (U * M ^ n) ↦ P x) =
        (univ ×ˢ (univ.filter fun y : Fin (M ^ n) ↦ P y)).map finProdFinEquiv.toEmbedding := by
      ext x
      rw [Finset.mem_map_equiv, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      conv_lhs => rw [← finProdFinEquiv.apply_symm_apply x, finProdFinEquiv_apply_val]
      exact forall₂_congr fun k hk ↦ by rw [chunk_add_mul hk]
    rw [this, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  -- The digits are a function `Fin n → Fin M`.
  have h3 : (univ.filter fun y : Fin (M ^ n) ↦ P y).card =
      (univ.filter fun j : Fin M ↦ S j).card ^ n := by
    have : (univ.filter fun y : Fin (M ^ n) ↦ P y) =
        (univ.filter fun f : Fin n → Fin M ↦ ∀ k, f k ∈ univ.filter fun j : Fin M ↦ S j).map
          finFunctionFinEquiv.toEmbedding := by
      ext y
      rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, finFunctionFinEquiv_symm_apply_val,
        P, chunk_eq_digit]
      exact ⟨fun h k ↦ h k k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩
    rw [this, Finset.card_map, card_forall_mem_fin]
  change (univ.filter fun e : E ↦ P (eToNat e)).card = _
  rw [h1, h2, h3]

/-! ## The positions -/

/-- The indicator that all positions land in `S`. -/
noncomputable def allIn (S : ℕ → Prop) [DecidablePred S] (qs : List ℕ) : ENNReal :=
  if ∀ q ∈ qs, S q then 1 else 0

theorem allIn_append (S : ℕ → Prop) [DecidablePred S] (a b : List ℕ) :
    allIn S (a ++ b) = allIn S a * allIn S b := by
  unfold allIn
  simp only [List.forall_mem_append]
  split_ifs <;> simp_all

/-- One sample: the probability that its `n` chunks land in `S`. -/
theorem avg_chunks (depth n : ℕ) (hn : n * depth ≤ 128) (S : ℕ → Prop) [DecidablePred S] :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
        allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) =
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ n := by
  have hall : ∀ c : E, allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth)
      = if ∀ k < n, S (chunk depth k (eToNat c)) then 1 else 0 := by
    intro c
    simp only [allIn, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, chunk_eq_shiftRight]
  simp only [hall]
  rw [Finset.sum_boole, card_chunks depth n hn, card_E]
  set a := (univ.filter fun j : Fin (2 ^ depth) ↦ S j).card
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h128 : (2 : ENNReal) ^ 128 = 2 ^ (128 - n * depth) * (2 ^ depth) ^ n := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm depth n, Nat.sub_add_cancel hn]
  rw [h128, ENNReal.mul_inv (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_pow]
  have hx : ((2 : ENNReal) ^ (128 - n * depth))⁻¹ * 2 ^ (128 - n * depth) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc _ = (((2 : ENNReal) ^ (128 - n * depth))⁻¹ * 2 ^ (128 - n * depth)) *
        (((2 ^ depth) ^ n)⁻¹ * (a : ENNReal) ^ n) := by ring
    _ = _ := by rw [hx, one_mul, ENNReal.inv_pow]

/-- **The query positions are i.i.d. uniform.** With `1 ≤ depth ≤ 128` and `rem ≤ fuel`, the
probability that all positions of `sampleQueriesAux depth fuel rem` land in `S` is at most
`(a / 2^depth)^rem`. -/
theorem retExp_sampleQueriesAux_le (depth : ℕ) (h1 : 1 ≤ depth) (h128 : depth ≤ 128)
    (S : ℕ → Prop) [DecidablePred S] :
    ∀ (fuel rem : ℕ), rem ≤ fuel → ∀ h₀ l,
      retExp (fun qs _ ↦ allIn S qs) h₀ l (sampleQueriesAux depth fuel rem) ≤
        ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ rem
  | 0, rem, hrem, h₀, l => by
    obtain rfl : rem = 0 := by omega
    simp [sampleQueriesAux, retExp, allIn]
  | fuel + 1, rem, hrem, h₀, l => by
    set ρ := ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal)
    by_cases h0 : rem = 0
    · subst h0
      simp [sampleQueriesAux, retExp, allIn]
    set n := min (128 / depth) rem with hn
    have hn1 : 1 ≤ n := le_min ((Nat.one_le_div_iff (by omega)).mpr h128) (by omega)
    have hnd : n * depth ≤ 128 :=
      (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self 128 depth)
    have hnr : n ≤ rem := min_le_right _ _
    simp only [sampleQueriesAux, h0, ite_false, bind_eq, pure_eq]
    rw [show sampleChallenge = (sample ret : VerifierProgram E) from rfl, VerifierProgram.bind]
    simp only [retExp, ret_bind]
    have hin : ∀ c : E,
        retExp (fun qs _ ↦ allIn S qs) h₀ (l ++ [Ev.sample c])
          ((sampleQueriesAux depth fuel (rem - n)).bind fun rest ↦
            ret ((List.range n).map (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ rest)) ≤
        allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) *
          ρ ^ (rem - n) := by
      intro c
      rw [retExp_bind]
      have : (fun a (h : List Ev) ↦ retExp (fun qs _ ↦ allIn S qs) h []
          (ret ((List.range n).map (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ a))) =
          fun a _ ↦ allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) *
            allIn S a := by
        funext a h; simp [retExp, allIn_append]
      rw [this, retExp_const_mul]
      gcongr
      exact retExp_sampleQueriesAux_le depth h1 h128 S fuel (rem - n) (by omega) _ _
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, _
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
          allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) *
            ρ ^ (rem - n) := by gcongr with c; exact hin c
      _ = ρ ^ n * ρ ^ (rem - n) := by
        rw [← Finset.sum_mul, ← mul_assoc, avg_chunks depth n hnd S]
      _ = ρ ^ rem := by rw [← pow_add]; congr 1; omega

/-- **`sample_queries` positions are i.i.d. uniform**: all `t` positions land in `S` with
probability at most `(a / 2^depth)^t`. -/
theorem retExp_sampleQueries_le (depth t : ℕ) (h1 : 1 ≤ depth) (h128 : depth ≤ 128)
    (S : ℕ → Prop) [DecidablePred S] (h₀ l : List Ev) :
    retExp (fun qs _ ↦ allIn S qs) h₀ l (sampleQueries depth t) ≤
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ t :=
  retExp_sampleQueriesAux_le depth h1 h128 S t t le_rfl h₀ l

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Group.lean
section

/-!
# Groups of challenges

The calculus bounds a move-free fragment jointly (`Spec.ofNoMove`). This module provides:

* `NoMoves`: a program whose every node is a sample, an opening, a return or a rejection, closed
  under `bind`; `NoMoves.not_isMove` discharges the hypothesis of `Spec.ofNoMove`.
* `retExp_sampleQueriesAux_restrict_len`: the positions `sample_queries` returns are below
  `2^depth` (chunks are reduced modulo `2^depth`) and as many as requested, so an expectation
  over them only sees such position lists.
* `queryFrag depth t i`: the query group `sample_queries`, `λ`, opening of commitment `i`, as one
  fragment returning `(positions, λ, rows)`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset

@[expose] public section

variable {α β : Type}

/-! ## Move-free programs -/

/-- Every node of the program is a sample, an opening, a return or a rejection. -/
inductive NoMoves : VerifierProgram α → Prop where
  | ret (a : α) : NoMoves (VerifierProgram.ret a)
  | fail : NoMoves VerifierProgram.fail
  | sample {k : E → VerifierProgram α} : (∀ c, NoMoves (k c)) → NoMoves (VerifierProgram.sample k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ rows, NoMoves (k rows)) → NoMoves (VerifierProgram.query i ps k)

theorem NoMoves.after {p q : VerifierProgram α} (hp : NoMoves p) :
    ∀ {l : List Ev}, p.after l = some q → NoMoves q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp [VerifierProgram.after] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
    | query hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h

theorem NoMoves.not_isMove {q : VerifierProgram α} (hq : NoMoves q) : ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]

/-- The hypothesis of `Spec.ofNoMove`. -/
theorem NoMoves.noMove {p : VerifierProgram α} (hp : NoMoves p) :
    ∀ {h₀ l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove :=
  fun _ ha ↦ (hp.after ha).not_isMove

theorem NoMoves.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoMoves p) (hf : ∀ a,
    NoMoves (f a)) :
    NoMoves (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact NoMoves.fail
  | sample _ ih => exact NoMoves.sample ih
  | query _ ih => exact NoMoves.query ih

theorem noMoves_sampleE : NoMoves sampleChallenge := NoMoves.sample fun c ↦ NoMoves.ret c

theorem noMoves_sampleN : ∀ n, NoMoves (sampleChallenges n)
  | 0 => NoMoves.ret []
  | n + 1 => noMoves_sampleE.bind fun _ ↦ (noMoves_sampleN n).bind fun _ ↦ NoMoves.ret _

theorem noMoves_sampleQueriesAux (depth : ℕ) : ∀ fuel rem, NoMoves (sampleQueriesAux depth fuel rem)
  | 0, rem => NoMoves.ret _
  | fuel + 1, rem => by
    unfold sampleQueriesAux
    split
    · exact NoMoves.ret _
    · exact noMoves_sampleE.bind fun _ ↦
        (noMoves_sampleQueriesAux depth fuel _).bind fun _ ↦ NoMoves.ret _

/-! ## The positions are in range -/

/-- An expectation over `sample_queries` only sees position lists of the requested length below
`2^depth`. -/
theorem retExp_sampleQueriesAux_restrict_len (depth : ℕ) (h1 : 1 ≤ depth) (h128 : depth ≤ 128)
    (g : List ℕ → List Ev → ENNReal) :
    ∀ fuel rem, rem ≤ fuel → ∀ h₀ l, retExp g h₀ l (sampleQueriesAux depth fuel rem) =
      retExp (fun qs h ↦ if (∀ q ∈ qs, q < 2 ^ depth) ∧ qs.length = rem then g qs h else 0) h₀ l
        (sampleQueriesAux depth fuel rem)
  | 0, rem, hrem, h₀, l => by
    obtain rfl : rem = 0 := by omega
    simp [sampleQueriesAux, retExp]
  | fuel + 1, rem, hrem, h₀, l => by
    unfold sampleQueriesAux
    split
    · rename_i h0
      subst h0
      simp [retExp]
    · rename_i h0
      have hn1 : 1 ≤ min (128 / depth) rem :=
        le_min ((Nat.one_le_div_iff (by omega)).mpr h128) (by omega)
      have hnr : min (128 / depth) rem ≤ rem := min_le_right _ _
      simp only [bind_eq, pure_eq]
      rw [show sampleChallenge = (sample ret : VerifierProgram E) from rfl, VerifierProgram.bind]
      simp only [retExp, ret_bind]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [retExp_bind, retExp_bind]
      rw [retExp_sampleQueriesAux_restrict_len depth h1 h128 _ fuel _ (by omega) h₀ _]
      conv_rhs => rw [retExp_sampleQueriesAux_restrict_len depth h1 h128 _ fuel _ (by omega) h₀ _]
      congr 1
      funext rest h
      simp only [retExp]
      by_cases hr : (∀ q ∈ rest, q < 2 ^ depth) ∧ rest.length = rem - min (128 / depth) rem
      · have hall : (∀ q ∈ (List.range (min (128 / depth) rem)).map
            (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ rest, q < 2 ^ depth) ∧
            ((List.range (min (128 / depth) rem)).map
            (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ rest).length = rem := by
          refine ⟨fun q hq ↦ ?_, by
            simp only [List.length_append, List.length_map, List.length_range, hr.2]; omega⟩
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hq
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · exact hr.1 q hq
        split_ifs
        simp_all
      · simp [hr]

/-! ## The query group -/

/-- The query group: positions, `λ`, the opening of commitment `i`. -/
def queryFrag (depth t i : ℕ) : VerifierProgram (List ℕ × E × List (List K)) :=
  sampleQueries depth t >>= fun qs ↦ sampleChallenge >>= fun lam ↦ queryOpenings i qs >>= fun words ↦
    VerifierProgram.ret (qs, lam, words)

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/State.lean
section

/-!
# The running state of `verify_whir`

`LeanVM.Protocol.Verifier.WhirState` (`verify_whir`'s locals, `crates/verifier/src/whir.rs`)
holds the running claim, every fold round's `α`, and the glued claims, whose weights are only
evaluated at the terminal point. This module reads it as a weighted claim:

* `runW w ℓ₀ s x`: the running weight at the point `x` of the remaining variables, the terminal
  check's `weight` at `x = tail`: the opening weight `w` at the rotated point
  `(αs ++ x)[ℓ₀:] ++ (αs ++ x)[:ℓ₀]`, plus each glued claim's scalar times its weight at
  `αs[fold_start:] ++ x`. `runW_fold`: a round's `α` binds the first remaining variable;
  `isMultiaffine_runW`: the running weight is multiaffine in the remaining variables.
* `glueLevel_eq`: gluing a level's claims adds `λ` times the out-of-domain value and `λ²` times
  the query batch to the claim, and the matching weights to the glued claims
  (`runW_glue`).
* `laneO i cs`: the lane oracle of commitment `i`: lane `j` of column `v` is entry `j` of the
  reversed leaf (level `0`, `row.reverse.map ofK`) or of the leaf regrouped into `E`, two limbs
  per lane (deeper levels, `ext_row`).
* `foldsA dom rounds O`: the oracle folded by the level's rounds with the affine combiner, the
  rounds' lanes `(2m, 2m + 1)`; `rowsOf_foldsA_concat`: on lanes split at the first variable it is
  `foldQ`, and `foldRow_eq`: the verifier's `foldRow` of an opened row is the folded oracle at the
  row's column.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset

@[expose] public section

/-! ## The running weight -/

/-- The running weight of the state `s` at the point `x` of the remaining variables. -/
def runW (w : List E → E) (ℓ₀ : ℕ) (s : WhirState) (x : List E) : E :=
  s.glued.foldl (fun weight claim ↦
      weight + claim.scalar * claim.weightAt (s.alphas.drop claim.foldStart ++ x))
    (w (rotL ℓ₀ (s.alphas ++ x)))

theorem runW_eq (w : List E → E) (ℓ₀ : ℕ) (s : WhirState) (x : List E) :
    runW w ℓ₀ s x = w (rotL ℓ₀ (s.alphas ++ x)) +
      (s.glued.map fun c ↦ c.scalar * c.weightAt (s.alphas.drop c.foldStart ++ x)).sum :=
  List.foldl_add_eq_add_sum_map _ _ _

/-- Every glued claim started at or before the current fold and owes a multiaffine weight on the
variables left when it was glued. -/
def GluedOK (μ : ℕ) (s : WhirState) : Prop :=
  ∀ c ∈ s.glued, c.foldStart ≤ s.alphas.length ∧ IsMultiaffine (μ - c.foldStart) c.weightAt

/-- **A fold round's `α` binds the first remaining variable.** -/
theorem runW_fold (w : List E → E) (ℓ₀ : ℕ) (s : WhirState) (c γ : E)
    (hg : ∀ g ∈ s.glued, g.foldStart ≤ s.alphas.length) (x : List E) :
    runW w ℓ₀ { s with claim := c, alphas := s.alphas ++ [γ] } x = runW w ℓ₀ s (γ :: x) := by
  rw [runW_eq, runW_eq]
  dsimp only
  rw [List.append_assoc, List.singleton_append]
  refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun g hgm ↦ ?_))
  rw [List.drop_append_of_le_length (hg g hgm), List.append_assoc, List.singleton_append]

/-- A list sum of multiaffine weights is multiaffine. -/
theorem isMultiaffine_listSum_mem {n : ℕ} {γ : Type*} (xs : List γ) (F : γ → List E → E)
    (hF : ∀ a ∈ xs, IsMultiaffine n (F a)) :
    IsMultiaffine n fun l ↦ (xs.map fun a ↦ F a l).sum := by
  induction xs with
  | nil => simpa using (IsMultiaffine.zero (n := n))
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF a (List.mem_cons_self ..)).add (ih fun b hb ↦ hF b (List.mem_cons_of_mem _ hb))

/-- **The running weight is multiaffine** in the remaining variables. -/
theorem isMultiaffine_runW {μ : ℕ} {w : List E → E} (hw : IsMultiaffine μ w) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ μ) (s : WhirState) (hs : s.alphas.length ≤ μ) (hg : GluedOK μ s) :
    IsMultiaffine (μ - s.alphas.length) (runW w ℓ₀ s) := by
  have hrot : IsMultiaffine (s.alphas.length + (μ - s.alphas.length))
      fun l ↦ w (rotL ℓ₀ l) := by
    rw [Nat.add_sub_cancel' hs]; exact isMultiaffine_rotL hw hℓ₀
  have h1 := hrot.append s.alphas rfl
  have key : ∀ c ∈ s.glued, IsMultiaffine (μ - s.alphas.length)
      (fun x ↦ c.scalar * c.weightAt (s.alphas.drop c.foldStart ++ x)) := by
    intro c hc
    obtain ⟨hfs, hma⟩ := hg c hc
    have heq : (s.alphas.drop c.foldStart).length + (μ - s.alphas.length) = μ - c.foldStart := by
      rw [List.length_drop]; omega
    have h' : IsMultiaffine ((s.alphas.drop c.foldStart).length + (μ - s.alphas.length))
        c.weightAt := by
      rw [heq]; exact hma
    exact (h'.append _ rfl).const_mul c.scalar
  have h2 : IsMultiaffine (μ - s.alphas.length) fun x ↦
      (s.glued.map fun c ↦ c.scalar * c.weightAt (s.alphas.drop c.foldStart ++ x)).sum :=
    isMultiaffine_listSum_mem s.glued
      (fun c x ↦ c.scalar * c.weightAt (s.alphas.drop c.foldStart ++ x)) key
  have := h1.add h2
  intro l hl k hk X
  simp only [runW_eq]
  exact this l hl k hk X

/-! ## Gluing -/

/-- **Gluing a level's claims** (`glueLevel`): the out-of-domain claim with `λ`, the query
batch with `λ²`, both at the current fold. -/
theorem glueLevel_eq (s : WhirState) (lam : E) (mu : ℕ) (z : List E) (y : E)
    (queries : List ℕ) (queryWeights : List E) (batched : E) :
    glueLevel s lam mu z y queries queryWeights batched =
      { claim := s.claim + lam * y + lam * lam * batched
        alphas := s.alphas
        glued := s.glued ++ [⟨lam, s.alphas.length, fun x ↦ eqEval z x⟩,
          ⟨lam * lam, s.alphas.length, Verifier.inducedWeight mu queries queryWeights⟩] } :=
  rfl

/-- Glued claims at the current fold add their weights. -/
theorem runW_glue (w : List E → E) (ℓ₀ : ℕ) (s : WhirState) (new : List GluedClaim) (c : E)
    (hnew : ∀ g ∈ new, g.foldStart = s.alphas.length) (x : List E) :
    runW w ℓ₀ { s with claim := c, glued := s.glued ++ new } x =
      runW w ℓ₀ s x + (new.map fun g ↦ g.scalar * g.weightAt x).sum := by
  rw [runW_eq, runW_eq]
  dsimp only
  rw [List.map_append, List.sum_append, add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)))
  rw [hnew g hg, List.drop_length, List.nil_append]

/-! ## Lane oracles of committed words -/

/-- The word of commitment `i` (the empty word if there is none). -/
def wordOf (cs : List (ℕ × ℕ × Word)) (i : ℕ) : Word :=
  (cs[i]?.map fun c ↦ c.2.2).getD fun _ ↦ []

/-- The lanes of a leaf: reversed at level `0`, regrouped into `E` deeper. -/
def lanesOf (i : ℕ) (row : List K) : List E :=
  if i = 0 then row.reverse.map ofK else extRow row

/-- **The lane oracle of commitment `i`**: lane `j` of column `v`. -/
def laneO (i : ℕ) (cs : List (ℕ × ℕ × Word)) (n : ℕ) : ℕ → Fin n → E :=
  fun j v ↦ (lanesOf i (wordOf cs i v)).getD j 0

/-- The width of commitment `i`'s leaves for `2^ℓ` lanes: one word per lane at level `0`, two
deeper. -/
def wdOf (i ℓ : ℕ) : ℕ := if i = 0 then 2 ^ ℓ else 2 * 2 ^ ℓ

theorem length_extRow (m : ℕ) : ∀ (l : List K), l.length = 2 * m → (extRow l).length = m
  | c0 :: c1 :: rest, h => by
    rw [extRow, List.length_cons]
    cases m with
    | zero => simp at h
    | succ m => rw [length_extRow m rest (by simp at h; omega)]
  | [c0], h => by simp at h; omega
  | [], h => by simp at h; subst h; rfl

/-- The lanes of a well-shaped leaf: `2^ℓ` of them. -/
theorem length_lanesOf {i ℓ : ℕ} (row : List K) (h : row.length = wdOf i ℓ) :
    (lanesOf i row).length = 2 ^ ℓ := by
  unfold lanesOf
  unfold wdOf at h
  split_ifs at h ⊢ with hi
  · simp [h]
  · exact length_extRow _ row h

/-- The word of a commitment that is present. -/
theorem wordOf_eq {cs : List (ℕ × ℕ × Word)} {i ht wd : ℕ} {W : Word}
    (hc : cs[i]? = some (ht, wd, W)) : wordOf cs i = W := by
  simp [wordOf, hc]

/-- Appending a commitment keeps the earlier ones' words. -/
theorem wordOf_append (cs : List (ℕ × ℕ × Word)) (x : ℕ × ℕ × Word) {i : ℕ} (h : i < cs.length) :
    wordOf (cs ++ [x]) i = wordOf cs i := by
  simp [wordOf, List.getElem?_append_left h]

theorem laneO_append (cs : List (ℕ × ℕ × Word)) (x : ℕ × ℕ × Word) {i : ℕ} (h : i < cs.length)
    (n : ℕ) : laneO i (cs ++ [x]) n = laneO i cs n := by
  funext j v
  simp [laneO, wordOf_append cs x h]

/-! ## The affine fold of an oracle -/

/-- One affine fold of lanes at a column whose domain point is `y`: lane `k` of the fold is
`G + (α + β y) F`, `F` and `G` the lanes `2k` and `2k + 1`. -/
def foldC (y : E) (r : FoldRound) (o : ℕ → E) : ℕ → E :=
  fun k ↦ o (2 * k + 1) + (r.alpha + r.beta * y) * o (2 * k)

/-- The folds of a level at one column, first round first. -/
def foldsC (y : E) (rounds : List FoldRound) (o : ℕ → E) : ℕ → E :=
  rounds.foldl (fun o r ↦ foldC y r o) o

/-- **The oracle folded by the level's rounds.** -/
def foldsA {n : ℕ} (dom : Fin n ↪ E) (rounds : List FoldRound) (O : ℕ → Fin n → E) :
    ℕ → Fin n → E :=
  fun k v ↦ foldsC (dom v) rounds (fun j ↦ O j v) k

/-- The last round of the folds is `foldQ` on the lanes split at their first variable. -/
theorem rowsOf_foldsA_concat {n m : ℕ} (dom : Fin n ↪ E) (rounds : List FoldRound) (r : FoldRound)
    (O : ℕ → Fin n → E) :
    rowsOf m (foldsA dom (rounds ++ [r]) O) =
      foldQ dom r.alpha r.beta (rowsOf (m + 1) (foldsA dom rounds O)) := by
  funext u x
  simp only [rowsOf, foldsA, foldsC, List.foldl_append, List.foldl_cons, List.foldl_nil, foldC,
    foldQ, bitsToNat_cons, Bool.toNat_false, Bool.toNat_true]
  ring_nf

/-- With no round, the oracle itself. -/
theorem foldsA_nil {n : ℕ} (dom : Fin n ↪ E) (O : ℕ → Fin n → E) : foldsA dom [] O = O := rfl

/-- The lanes of a list, zero past its end. -/
def laneFn (vals : List E) : ℕ → E := fun j ↦ vals.getD j 0

theorem length_foldLanes (x : K) (r : FoldRound) :
    ∀ vals : List E, (foldLanes x r vals).length = vals.length / 2
  | [] => rfl
  | [_] => by simp [foldLanes]
  | f :: g :: rest => by
    rw [foldLanes, List.length_cons, length_foldLanes x r rest]
    simp only [List.length_cons]
    omega

/-- One `foldLanes` is `foldC` on an even list. -/
theorem laneFn_foldLanes (x : K) (r : FoldRound) :
    ∀ vals : List E, Even vals.length →
      laneFn (foldLanes x r vals) = foldC (ofK x) r (laneFn vals)
  | [], _ => by funext k; simp [laneFn, foldLanes, foldC]
  | [_], h => by simp at h
  | f :: g :: rest, h => by
    have hr : Even rest.length := by
      simpa [Nat.even_add_one, parity_simps] using h
    have ih := laneFn_foldLanes x r rest hr
    funext k
    cases k with
    | zero => simp [laneFn, foldLanes, foldC]
    | succ k =>
      have := congrFun ih k
      simp only [laneFn, foldLanes, List.getD_cons_succ] at this ⊢
      rw [this]
      simp only [foldC, laneFn, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.getD_cons_succ]

/-- **The verifier's fold of an opened row**: on `2^|rounds|` lanes, `foldRow` is the folds at
the row's point, read at lane `0`. -/
theorem foldRow_eq (x : K) : ∀ (rounds : List FoldRound) (vals : List E),
    vals.length = 2 ^ rounds.length →
      foldRow vals x rounds = foldsC (ofK x) rounds (laneFn vals) 0
  | [], vals, _ => by
    simp only [foldRow, List.foldl_nil, foldsC, laneFn]
    cases vals <;> rfl
  | r :: rounds, vals, h => by
    have hev : Even vals.length := ⟨2 ^ rounds.length, by rw [h, List.length_cons, pow_succ]; ring⟩
    have hlen : (foldLanes x r vals).length = 2 ^ rounds.length := by
      rw [length_foldLanes, h, List.length_cons, pow_succ, Nat.mul_div_cancel _ two_pos]
    have := foldRow_eq x rounds (foldLanes x r vals) hlen
    simp only [foldRow, List.foldl_cons] at this ⊢
    rw [this, laneFn_foldLanes x r vals hev]
    rfl

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Generic.lean
section

/-!
# Moves under a commitment invariant

The WHIR doom predicates (`LeanVM.Protocol.Whir.Sound.Level`) depend on a history only through
its commitments (the oracles' words) and on values the program carries (its state, the
challenges). A scalar, a proof of work, a sample and an opening commit nothing, so such a
predicate is kept by every move but a commitment, where the new word is appended.

* `readInv`, `readNInv`, `roundPolyInv`: scalars and the round polynomial
  `sumcheckRoundPoly 3 σ none` keep the invariant; the round polynomial comes out in the form
  `QuadOK q σ`.
* `grindInv`: a proof of work of `b > 0` bits keeps it, the follower's lead discounted by `2^-b`.
* `commitInv`: a commitment appends its word.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

@[expose] public section

/-! ## Commitments of histories -/

@[simp] theorem commits_read (h : List Ev) (x : E) : commits (h ++ [Ev.read x]) = commits h := by
  simp [commits_append, commits]

@[simp] theorem commits_grind (h : List Ev) (b : ℕ) : commits (h ++ [Ev.grind b]) = commits h := by
  simp [commits_append, commits]

@[simp] theorem commits_sample (h : List Ev) (c : E) :
    commits (h ++ [Ev.sample c]) = commits h := by
  simp [commits_append, commits]

@[simp] theorem commits_commit (h : List Ev) (ht wd : ℕ) (W : Word) :
    commits (h ++ [Ev.commit ht wd W]) = commits h ++ [(ht, wd, W)] := by
  simp [commits_append, commits]

/-! ## Moves -/

/-- An invariant of the commitments. -/
abbrev CInv : Type := List (ℕ × ℕ × Word) → Prop

variable {εmax T : ENNReal}

/-- A scalar keeps a commitment invariant. -/
noncomputable def readInv (I : CInv) (hT : T ≤ εmax) :
    Spec readScalar (fun h ↦ I (commits h)) (fun _ h ↦ I (commits h)) εmax 0 T :=
  Spec.readE (fun h₀ x hI ↦ by simpa using hI) hT

/-- `n` scalars keep a commitment invariant (lead at most the follower's). -/
noncomputable def readNInv (I : CInv) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (readScalars n) (fun h ↦ I (commits h))
      (fun xs h ↦ xs.length = n ∧ I (commits h)) εmax T T
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ I (commits h)) []).mono
      (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => ((readInv I (T := T) hT).bind' fun x ↦
      (readNInv I hT n).bind' fun xs ↦
        (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

/-- The round polynomial has three coefficients and `q(0) + q(1) = σ`. -/
def QuadOK (quad : List E) (σ : E) : Prop :=
  ∃ c₀ c₁ c₂, quad = [c₀, c₁, c₂] ∧ polyEval quad 0 + polyEval quad 1 = σ

/-- The quadratic `sumcheckRoundPoly 3 σ none` builds from `c₀` and `[c₂]` has `q(0)+q(1) = σ`. -/
theorem quadOK_roundPoly (σ c₀ c₂ : E) :
    QuadOK (c₀ :: (σ + sumE [c₂]) :: [c₂]) σ := by
  refine ⟨_, _, _, rfl, ?_⟩
  simp only [polyEval_three, sumE, List.foldl_cons, List.foldl_nil, zero_add]
  ring_nf
  rw [show (2 : E) = 0 from CharTwo.two_eq_zero]
  ring

/-- **A round polynomial** keeps a commitment invariant and has `q(0) + q(1) = σ`; its grind,
for degree two, is of `0` bits. -/
noncomputable def roundPolyInv (I : CInv) (σ : E) (hT : T ≤ εmax) :
    Spec (sumcheckRoundPoly 3 σ none) (fun h ↦ I (commits h))
      (fun q h ↦ QuadOK q σ ∧ I (commits h)) εmax 0 T :=
  have hb0 : grindingBits (3 - 1) = 0 := by decide
  (readInv I (T := T) hT).bind' fun c₀ ↦
    (readNInv I hT 1).bind' fun tail ↦
      ((Spec.grindP (Pre := fun h ↦ tail.length = 1 ∧ I (commits h))
        (Post := fun _ h ↦ tail.length = 1 ∧ I (commits h)) (grindingBits (3 - 1))
        (fun h₀ hp ↦ by simpa [Spec.grindEvs, hb0] using hp)
        (T := T) (by simpa [hb0] using hT)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
          (by simp [hb0]) le_rfl).bind' fun _ ↦
      (Spec.ret (c₀ :: (σ + sumE tail) :: tail)).mono
        (fun h hI ↦ ⟨by
          obtain ⟨hl, -⟩ := hI
          match tail, hl with
          | [c₂], _ => exact quadOK_roundPoly σ c₀ c₂, hI.2⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- A proof of work of `b ≥ 1` bits keeps a commitment invariant. -/
noncomputable def grindInv (I : CInv) {b : ℕ} (hb : b ≠ 0) (hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax) :
    Spec (grindProofOfWork b) (fun h ↦ I (commits h)) (fun _ h ↦ I (commits h)) εmax 0 T :=
  Spec.grindPos hb (fun h₀ hI ↦ by simpa using hI) hT

/-- A commitment appends its word. -/
noncomputable def commitInv (I I' : CInv) (ht wd row : ℕ)
    (hI : ∀ cs W, I cs → WellShaped wd W → I' (cs ++ [(ht, wd, W)])) (hT : T ≤ εmax) :
    Spec (readCommitment ht wd row) (fun h ↦ I (commits h)) (fun _ h ↦ I' (commits h)) εmax 0 T :=
  Spec.commitP ht wd row (fun h₀ W hI0 hW ↦ by simpa using hI _ W hI0 hW) hT

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Folds.lean
section

/-!
# The fold rounds

`foldRounds ℓ s` (`LeanVM.Protocol.Verifier.foldRounds`, `crates/verifier/src/whir.rs`)
runs the level's affine fold rounds (`foldRound`): four scalars, a grind and `(α, β)`, the claim
folded at `α` (`foldClaim`).

* `RoundInv`: the doom of Annex B's round-by-round argument after `j` rounds of level `i`
  (`thm:rbr`, "after the batching challenge and after each fold message"): the state has
  `pre + j` `α`s, the level's code has `κ = μ − pre − ℓ`, the glued claims are well formed, and
  every tuple of degree at most the level's `d` agreeing with the oracle of commitment `i` folded
  by the level's `j` rounds (`foldsA`, `ℓ − j` lane variables left) on at least `A_j` columns
  violates the running claim `(runW w ℓ₀ s, s.claim)`.
* `RoundBounds P εmax`: the fold-round lemma at each round of the level with its escape count
  `N j`, within `εmax` after the `7`-bit grind.
* `foldRoundSpec`, `foldRoundsSpec`: the rounds keep `RoundInv` and return in it with all `ℓ`
  rounds, the commitments' extra invariant `X` untouched.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

@[expose] public section

/-! ## Two challenges -/

/-- Two challenges and a value of them. -/
def pairP {β : Type} (F : E → E → β) : VerifierProgram β :=
  sampleChallenge >>= fun α ↦ sampleChallenge >>= fun b ↦ VerifierProgram.ret (F α b)

theorem noMoves_pairP {β : Type} (F : E → E → β) : NoMoves (pairP F) :=
  noMoves_sampleE.bind fun _ ↦ noMoves_sampleE.bind fun _ ↦ NoMoves.ret _

open Classical in
/-- **Two challenges' escape**: the fraction of pairs whose value breaks a predicate of the
commitments. -/
theorem escRet_pairP {β : Type} (F : E → E → β) (Q : β → List (ℕ × ℕ × Word) → Prop)
    (h₀ : List Ev) :
    escRet (fun a h ↦ Q a (commits h)) h₀ [] (pairP F) =
      (Fintype.card E : ENNReal)⁻¹ ^ 2 *
        ((univ.filter fun t : E × E ↦ ¬ Q (F t.1 t.2) (commits h₀)).card : ENNReal) := by
  unfold escRet
  have hc := retExp_commits (fun a cs ↦ if Q a cs then (0 : ENNReal) else 1) (pairP F) h₀ []
  rw [hc, List.append_nil]
  unfold pairP
  simp only [bind_eq]
  rw [retExp_bind, retExp_sampleE]
  simp only [retExp_bind, retExp_sampleE, retExp, ← Finset.mul_sum]
  rw [← Finset.sum_boole, ← mul_assoc, ← pow_two]
  congr 1
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp_all

/-! ## The predicate through the rounds -/

/-- A predicate on the tuples of every lane count. -/
abbrev TPred := ∀ m : ℕ, ((Fin m → Bool) → Polynomial E) → Prop

/-- **The predicate after the rounds**: `B`, on the tuples of the oracle `O` at round `j`, pulled
back through each of `rounds` (`pullT`) at the threshold of the round it leads to. -/
def predFrom {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) :
    ℕ → (ℕ → Fin n → E) → List FoldRound → TPred → TPred
  | _, _, [], B => B
  | j, O, r :: rs, B => predFrom dom d thr (j + 1) (foldsA dom [r] O) rs
      fun m U ↦ pullT dom (rowsOf (m + 1) O) (thr (j + 1)) d r.alpha r.beta (B (m + 1)) U

theorem foldsA_cons {n : ℕ} (dom : Fin n ↪ E) (r : FoldRound) (rs : List FoldRound)
    (O : ℕ → Fin n → E) : foldsA dom (r :: rs) O = foldsA dom rs (foldsA dom [r] O) := rfl

/-- The last round's pull-back. -/
theorem predFrom_concat {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) (r : FoldRound) :
    ∀ (rs : List FoldRound) (j : ℕ) (O : ℕ → Fin n → E) (B : TPred),
      predFrom dom d thr j O (rs ++ [r]) B = fun m U ↦
        pullT dom (rowsOf (m + 1) (foldsA dom rs O)) (thr (j + rs.length + 1)) d r.alpha r.beta
          (predFrom dom d thr j O rs B (m + 1)) U
  | [], j, O, B => rfl
  | r' :: rs, j, O, B => by
    rw [List.cons_append, predFrom, predFrom_concat dom d thr r rs, foldsA_cons dom r' rs O, predFrom]
    have : j + 1 + rs.length = j + (r' :: rs).length := by simp; omega
    rw [this]

/-! ## The invariant -/

section

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

/-- The level's predicate after `rounds`, on the oracle of commitment `i`. -/
def roundPred (rounds : List FoldRound) (cs : List (ℕ × ℕ × Word)) : TPred :=
  predFrom P.dom P.deg P.thr 0 (laneO i cs P.n) rounds (B cs)

/-- **The fold invariant** after the rounds `rounds` of level `i`, relativised to the level's
predicate `B` pulled back through the rounds. -/
def RoundInv (s : WhirState) (rounds : List FoldRound) (cs : List (ℕ × ℕ × Word)) : Prop :=
  s.alphas.length = pre + rounds.length ∧ rounds.length ≤ P.ℓ ∧ P.κ + pre + P.ℓ = μ ∧
    GluedOK μ s ∧
    TViol P.κ P.dom (rowsOf (P.ℓ - rounds.length) (foldsA P.dom rounds (laneO i cs P.n)))
      (runW w ℓ₀ s) s.claim (P.thr rounds.length) P.deg
      (roundPred i P B rounds cs (P.ℓ - rounds.length))

end

/-- **The fold-round lemma at every round of a level**, with its escape counts within `εmax`
after the `7`-bit grinds. -/
structure RoundBounds (P : LevelCode) (εmax : ENNReal) where
  /-- The escape count of `(α, β)` of round `j + 1`. -/
  N : ℕ → ℕ
  /-- The last round's threshold exceeds the folds. -/
  hA : P.ℓ < P.A
  /-- The fold-round lemma. -/
  bound : ∀ j < P.ℓ, FoldRoundBound P.dom P.deg (P.thr (j + 1)) (N j)
  /-- The escape of `(α, β)` after its grind. -/
  eF : ∀ j < P.ℓ, (2 : ENNReal)⁻¹ ^ Whir.foldGrindingBits *
    ((N j : ENNReal) / Fintype.card E ^ 2) ≤ εmax
  /-- The escape of `(α, β)` is below one. -/
  eF1 : ∀ j < P.ℓ, (N j : ENNReal) / Fintype.card E ^ 2 < 1

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

theorem tviol_rowsOf_congr {n m m' κ : ℕ} {dom : Fin n ↪ E} {O : ℕ → Fin n → E}
    {Φ : List E → E} {σ : E} {a d : ℕ} {B : TPred} (h : m = m') :
    TViol κ dom (rowsOf m O) Φ σ a d (B m) ↔ TViol κ dom (rowsOf m' O) Φ σ a d (B m') := by
  subst h; rfl

open Classical in
/-- **A round's escapes**: from the invariant, every table leaves at most `N` pairs `(α, β)`
after which the invariant fails with one more round. -/
theorem card_foldEsc_round_le (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) {N : ℕ} (s : WhirState)
    (rounds : List FoldRound) (hj : rounds.length < P.ℓ) (cs : List (ℕ × ℕ × Word))
    (hB : FoldRoundBound P.dom P.deg (P.thr (rounds.length + 1)) N)
    (hI : RoundInv μ ℓ₀ w i P pre B s rounds cs) (u₀ w₁ c₀ c₁ : E) :
    (foldEsc P.κ P.dom (rowsOf (P.ℓ - (rounds.length + 1) + 1)
      (foldsA P.dom rounds (laneO i cs P.n))) (runW w ℓ₀ s) s.claim
      (P.thr (rounds.length + 1)) P.deg
      (roundPred i P B rounds cs (P.ℓ - (rounds.length + 1) + 1)) u₀ w₁ c₀ c₁).card ≤ N := by
  obtain ⟨hlen, -, hκ, hg, hv⟩ := hI
  set m := P.ℓ - (rounds.length + 1) with hm
  have hma : IsMultiaffine (m + 1 + P.κ) (runW w ℓ₀ s) := by
    have := isMultiaffine_runW hw hℓ₀ s (by omega) hg
    rwa [show μ - s.alphas.length = m + 1 + P.κ by omega] at this
  have hv' : TViol P.κ P.dom (rowsOf (m + 1) (foldsA P.dom rounds (laneO i cs P.n)))
      (runW w ℓ₀ s) s.claim (P.thr (rounds.length + 1) - 1) P.deg
      (roundPred i P B rounds cs (m + 1)) := by
    have ha : P.thr (rounds.length + 1) - 1 = P.thr rounds.length := by
      simp only [LevelCode.thr]; omega
    rw [ha, ← tviol_rowsOf_congr (B := roundPred i P B rounds cs)
      (show P.ℓ - rounds.length = m + 1 by omega)]
    exact hv
  exact card_foldEsc_le P.κ P.dom _ _ s.claim _ _ hB hma hv' u₀ w₁ c₀ c₁

/-! ## The rounds -/

/-- The state and the round after a round's challenges. -/
def roundOut (s : WhirState) (u₀ w₁ c₀ c₁ α b : E) : WhirState × FoldRound :=
  ({ s with claim := foldClaim s.claim α b u₀ w₁ c₀ c₁, alphas := s.alphas ++ [α] },
    ⟨α, b⟩)

/-- `foldRound` as the moves the specification composes. -/
theorem foldRound_eq (s : WhirState) :
    foldRound s = readScalar >>= fun u₀ ↦ readScalar >>= fun w₁ ↦
      readScalar >>= fun c₀ ↦ readScalar >>= fun c₁ ↦
      grindProofOfWork Whir.foldGrindingBits >>= fun _ ↦
      pairP fun α b ↦ roundOut s u₀ w₁ c₀ c₁ α b :=
  rfl

/-- After an escaping-free pair, the invariant with one more round. -/
theorem roundInv_step (s : WhirState) (rounds : List FoldRound) (u₀ w₁ c₀ c₁ α b : E)
    (t : E × E) (cs : List (ℕ × ℕ × Word)) (hlen : s.alphas.length = pre + rounds.length)
    (hj : rounds.length < P.ℓ) (hκ : P.κ + pre + P.ℓ = μ) (hg : GluedOK μ s)
    (hT : t ∉ foldEsc P.κ P.dom (rowsOf (P.ℓ - (rounds.length + 1) + 1)
      (foldsA P.dom rounds (laneO i cs P.n))) (runW w ℓ₀ s) s.claim
      (P.thr (rounds.length + 1)) P.deg
      (roundPred i P B rounds cs (P.ℓ - (rounds.length + 1) + 1)) u₀ w₁ c₀ c₁)
    (ht : t = (α, b)) :
    RoundInv μ ℓ₀ w i P pre B (roundOut s u₀ w₁ c₀ c₁ α b).1
      (rounds ++ [(roundOut s u₀ w₁ c₀ c₁ α b).2]) cs := by
  subst ht
  simp only [foldEsc, mem_filter, mem_univ, true_and, not_not] at hT
  refine ⟨by simp [roundOut, hlen]; omega, by simp; omega, hκ, fun g hgm ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hg g hgm
    exact ⟨by simp [roundOut]; omega, h2⟩
  · have hfun : runW w ℓ₀ (roundOut s u₀ w₁ c₀ c₁ α b).1 = fun r ↦ runW w ℓ₀ s (α :: r) :=
      funext (runW_fold w ℓ₀ s _ α fun g hgm ↦ (hg g hgm).1)
    rw [hfun, List.length_append, List.length_singleton, rowsOf_foldsA_concat]
    simp only [roundPred, predFrom_concat, Nat.zero_add] at hT ⊢
    exact hT

variable (μ ℓ₀ w i P pre B) in
open Classical in
/-- **One fold round's specification**: from the invariant after `j < ℓ` rounds (and an extra
invariant `X` of the commitments), the invariant after `j + 1`, `(α, β)` escaping at most
`N j / |E|²` after its grind. -/
noncomputable def foldRoundSpec {εmax : ENNReal} (X : CInv) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (RB : RoundBounds P εmax) (s : WhirState) (rounds : List FoldRound)
    (hj : rounds.length < P.ℓ) :
    Spec (foldRound s) (fun h ↦ RoundInv μ ℓ₀ w i P pre B s rounds (commits h) ∧ X (commits h))
      (fun r h ↦ RoundInv μ ℓ₀ w i P pre B r.1 (rounds ++ [r.2]) (commits h) ∧ X (commits h))
      εmax 0 0 :=
  let j := rounds.length
  let N := RB.N j
  let I : CInv := fun cs ↦ RoundInv μ ℓ₀ w i P pre B s rounds cs ∧ X cs
  Spec.congr (foldRound_eq s).symm <|
  (readInv I (T := 0) zero_le).bind' fun u₀ ↦ (readInv I (T := 0) zero_le).bind' fun w₁ ↦
  (readInv I (T := 0) zero_le).bind' fun c₀ ↦ (readInv I (T := 0) zero_le).bind' fun c₁ ↦
  (grindInv I (b := Whir.foldGrindingBits) (by decide)
      (T := (N : ENNReal) / Fintype.card E ^ 2 + 0) (by simpa using RB.eF j hj)).bind' fun _ ↦
  Spec.ofNoMove (noMoves_pairP _).noMove (RB.eF1 j hj) fun h₀ hp ↦ by
    have h := escRet_pairP (fun α b ↦ roundOut s u₀ w₁ c₀ c₁ α b)
      (fun r cs ↦ RoundInv μ ℓ₀ w i P pre B r.1 (rounds ++ [r.2]) cs ∧ X cs) h₀
    refine h.le.trans ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow]
    refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun t ht ↦ ?_).trans
      (card_foldEsc_round_le hw hℓ₀ s rounds hj _ (RB.bound j hj) hp.1 u₀ w₁ c₀ c₁)))
    obtain ⟨⟨hlen, hj', hκ, hg, -⟩, hX⟩ := hp
    simp only [mem_filter, mem_univ, true_and] at ht
    by_contra hT
    exact ht ⟨roundInv_step s rounds u₀ w₁ c₀ c₁ t.1 t.2 t _ hlen (by omega) hκ hg hT rfl, hX⟩

theorem foldRounds_succ (n : ℕ) (s : WhirState) :
    foldRounds (n + 1) s = foldRound s >>= fun r ↦ foldRounds n r.1 >>= fun rr ↦
      VerifierProgram.ret (rr.1, r.2 :: rr.2) := by
  rw [foldRounds]
  simp only [bind_eq]
  congr 1

variable (μ ℓ₀ w i P pre B) in
/-- **The fold rounds' specification**: from the invariant after `rounds`, `n` more rounds keep it
and return it with their rounds appended. -/
noncomputable def foldRoundsSpec {εmax : ENNReal} (X : CInv) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (RB : RoundBounds P εmax) :
    (n : ℕ) → (s : WhirState) → (rounds : List FoldRound) → rounds.length + n = P.ℓ →
      Spec (foldRounds n s)
        (fun h ↦ RoundInv μ ℓ₀ w i P pre B s rounds (commits h) ∧ X (commits h))
        (fun r h ↦ (RoundInv μ ℓ₀ w i P pre B r.1 (rounds ++ r.2) (commits h) ∧ X (commits h)) ∧
          r.2.length = n) εmax 0 0
  | 0, s, rounds, _ => (Spec.ret (s, [])).mono (fun _ h ↦ ⟨by simpa using h, rfl⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, s, rounds, hn => Spec.congr (foldRounds_succ n s).symm <|
    (foldRoundSpec μ ℓ₀ w i P pre B X hw hℓ₀ RB s rounds (by omega)).bind' fun r ↦
      (foldRoundsSpec X hw hℓ₀ RB n r.1 (rounds ++ [r.2]) (by simp; omega)).bind' fun rr ↦
        (Spec.ret (rr.1, r.2 :: rr.2)).mono
          (fun _ h ↦ ⟨by simpa using h.1, by simp [h.2]⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/LevelFacts.lean
section

/-!
# The level interface's facts

For a level `i` with code `P` and the next level's code `P'` (`P.κ = P'.ℓ + P'.κ`):

* `ShapeOK i P cs`: commitment `i` has the level's height `κ + R` and leaves of `wdOf i ℓ` words.
* `cOf P i cs rounds high q`: the value the verifier derives from the opened row at `q` (`batched`
  in `whirLevels`): the folded oracle at `x_q` plus `Ŵ_κ(x_q) H(x_q)`, `H` the high part
  (`batchedOf_eq`).
* `nextInv_of`: after `λ`, if no member of the next list satisfies the glued claim, the next
  level's invariant `RoundInv` holds with no round.
* `escRet_oodPoint_le`, `escRet_queries_le`: the out-of-domain point escapes a predicate at most on
  its bad points, the query positions escape `QDoom` with probability at most `((A − 1)/n)^t`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset Polynomial

@[expose] public section

/-- Commitment `i` has the level's shape. -/
def ShapeOK (i : ℕ) (P : LevelCode) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ W, cs[i]? = some (P.κ + P.R, wdOf i P.ℓ, W) ∧ ∀ v, (W v).length = wdOf i P.ℓ

/-- The value the verifier derives from the opened row at `q`. -/
noncomputable def cOf (P : LevelCode) (i : ℕ) (cs : List (ℕ × ℕ × Word))
    (rounds : List FoldRound) (high : List E) (q : ℕ) : E :=
  if h : q < P.n then foldsA P.dom rounds (laneO i cs P.n) 0 ⟨q, h⟩ +
    (hatE P.κ * polyOf high).eval (P.dom ⟨q, h⟩) else 0

/-- The verifier's batch of the opened rows (`batched` in `whirLevels`). -/
def batchedOf (index mu : ℕ) (rounds : List FoldRound) (high : List E) (queries : List ℕ)
    (queryWeights : List E) (words : List (List K)) : E :=
  sumE (List.zipWith (fun (qq, row) queryWeight ↦
    let what := subspaceAt mu (K.ofBits qq)
    queryWeight * (foldRow (lanesOf index row) (K.ofBits qq) rounds +
      novelEval high what * ofK (what.getD mu 0))) (List.zip queries words) queryWeights)

theorem sumE_eq_sum (l : List E) : sumE l = l.sum := by
  rw [sumE, List.foldl_add_eq_add_sum, zero_add]

/-- A batch over zipped queries and rows as a batch over the queries. -/
theorem sumE_zipWith_zip (G : ℕ × List K → E → E) (F : ℕ → List K → E)
    (hG : ∀ q row w, G (q, row) w = w * F q row) (W : ℕ → List K) :
    ∀ (qs : List ℕ) (ws : List E), ws.length = qs.length →
      sumE (List.zipWith G (List.zip qs (qs.map W)) ws) =
        ((ws.zip qs).map fun wq ↦ wq.1 * F wq.2 (W wq.2)).sum
  | [], [], _ => rfl
  | q :: qs, w :: ws, h => by
    have := sumE_zipWith_zip G F hG W qs ws (by simpa using h)
    rw [sumE_eq_sum] at this ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, List.sum_cons, hG] at this ⊢
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The verifier's batch** is `Σ_k λ^k c'(q_k)` with `c' = cOf`. -/
theorem batchedOf_eq (P : LevelCode) (i : ℕ) (cs : List (ℕ × ℕ × Word)) (hS : ShapeOK i P cs)
    (rounds : List FoldRound) (hr : rounds.length = P.ℓ) (high : List E)
    (hhigh : high.length ≤ 2 ^ (P.κ + 1)) (qs : List ℕ) (hq : ∀ q ∈ qs, q < P.n) (lam : E) :
    batchedOf i P.κ rounds high qs (powers lam qs.length) (qs.map (wordOf cs i)) =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) * cOf P i cs rounds high qs[k] := by
  rw [← sum_zip_powers]
  unfold batchedOf
  rw [sumE_zipWith_zip _ (fun q row ↦ foldRow (lanesOf i row) (K.ofBits q) rounds +
    novelEval high (subspaceAt P.κ (K.ofBits q)) * ofK ((subspaceAt P.κ (K.ofBits q)).getD P.κ 0))
    (fun _ _ _ ↦ rfl) (wordOf cs i) qs _ (length_powers _ _)]
  refine congrArg List.sum (List.map_congr_left fun wq hwq ↦ ?_)
  have hlt := hq _ (List.of_mem_zip hwq).2
  obtain ⟨W, hW, hlen⟩ := hS
  have hrow : (lanesOf i (wordOf cs i wq.2)).length = 2 ^ rounds.length := by
    rw [hr]; exact length_lanesOf _ (by rw [wordOf_eq hW]; exact hlen _)
  simp only [cOf, hlt, ↓reduceDIte]
  congr 1
  rw [foldRow_eq _ rounds _ hrow, novelEval_eq P.κ_lt high hhigh, subspaceAt_eq,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, eval_mul,
    show P.dom ⟨wq.2, hlt⟩ = ofK (K.ofBits wq.2) from rfl, eval_hatE, mul_comm (ofK _)]
  rfl

/-! ## The next level's predicate -/

/-- **The next level's predicate on a tuple `U`**: the polynomial with `U`'s message as low part
and the high part `high`, `P*_U = P_(g_U) + Ŵ_κ H`, satisfies level `i`'s predicate after its
rounds. -/
def nextBn (i : ℕ) (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ) (B : List (ℕ × ℕ × Word) → TPred)
    (rounds : List FoldRound) (high : List E) (cs : List (ℕ × ℕ × Word))
    (U : (Fin P'.ℓ → Bool) → E[X]) : Prop :=
  roundPred i P B rounds cs 0 fun _ ↦ msgPoly P.κ (joinMsg hκ (msgT P'.κ U)) + hatE P.κ * polyOf high

/-- `nextBn` as the next level's predicate on tuples of every lane count (only `P'.ℓ` lanes
count). -/
def nextPred (i : ℕ) (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ)
    (B : List (ℕ × ℕ × Word) → TPred) (rounds : List FoldRound) (high : List E) :
    List (ℕ × ℕ × Word) → TPred :=
  fun cs m U ↦ ∀ h : m = P'.ℓ, nextBn i P P' hκ B rounds high cs (h ▸ U)

/-- A level's predicate is **stable** if appending a commitment past level `i`'s keeps it. -/
def PredStable (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred) : Prop :=
  ∀ cs x, i < cs.length → B (cs ++ [x]) = B cs

theorem roundPred_append {i : ℕ} {P : LevelCode} {B : List (ℕ × ℕ × Word) → TPred}
    (hB : PredStable i B) (rounds : List FoldRound) (cs : List (ℕ × ℕ × Word))
    (x : ℕ × ℕ × Word) (h : i < cs.length) :
    roundPred i P B rounds (cs ++ [x]) = roundPred i P B rounds cs := by
  rw [roundPred, roundPred, laneO_append _ _ h, hB cs x h]

theorem predStable_nextPred {i : ℕ} {P P' : LevelCode} {hκ : P.κ = P'.ℓ + P'.κ}
    {B : List (ℕ × ℕ × Word) → TPred} (hB : PredStable i B) (rounds : List FoldRound)
    (high : List E) : PredStable (i + 1) (nextPred i P P' hκ B rounds high) := by
  intro cs x h
  funext m U
  simp only [nextPred, nextBn, roundPred_append hB rounds cs x (by omega)]

/-! ## The next level's invariant -/

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

/-- The running weight of a glued state. -/
theorem runW_glueLevel (s : WhirState) (lam : E) (mu : ℕ) (z : List E) (y : E)
    (qs : List ℕ) (batched : E) (x : List E) :
    runW w ℓ₀ (glueLevel s lam mu z y qs (powers lam qs.length) batched) x =
      gluedW (runW w ℓ₀ s) z mu qs lam x := by
  rw [glueLevel_eq, gluedW, runW_eq, runW_eq]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.drop_length, List.nil_append, add_zero]
  ring

/-- **After `λ`**: if no member of the next list satisfies the glued claim, the next level's
invariant holds with no round. -/
theorem nextInv_of (hκ : P.κ = P'.ℓ + P'.κ) (s : WhirState) (rounds : List FoldRound)
    (cs : List (ℕ × ℕ × Word)) (hI : RoundInv μ ℓ₀ w i P pre B s rounds cs)
    (hr : rounds.length = P.ℓ) (z : List E) (hz : z.length = P.κ)
    (y : E) (qs : List ℕ) (c' : ℕ → E) (lam batched : E) (high : List E)
    (hb : batched = ∑ k : Fin qs.length, lam ^ (k : ℕ) * c' qs[k])
    (hlam : ¬ ∃ U ∈ tlist P'.dom (rowsOf P'.ℓ (laneO (i + 1) cs P'.n)) (P'.thr 0) P'.deg,
      nextBn i P P' hκ B rounds high cs U ∧
      ∑ x, gluedW (runW w ℓ₀ s) z P.κ qs lam (bitsL x) * joinMsg hκ (msgT P'.κ U) x =
        gluedV s.claim y qs c' lam) :
    RoundInv μ ℓ₀ w (i + 1) P' (pre + P.ℓ) (nextPred i P P' hκ B rounds high)
      (glueLevel s lam P.κ z y qs (powers lam qs.length) batched) [] cs := by
  obtain ⟨hlen, -, hκ₀, hg, -⟩ := hI
  have hgl := glueLevel_eq s lam P.κ z y qs (powers lam qs.length) batched
  refine ⟨by rw [hgl]; simp [hlen, hr], by simp, by omega, ?_, ?_⟩
  · intro c hc
    rw [hgl] at hc ⊢
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with hc | rfl | rfl
    · exact hg c hc
    · refine ⟨le_rfl, ?_⟩
      rw [show μ - s.alphas.length = z.length by omega]
      exact isMultiaffine_eqEval z
    · refine ⟨le_rfl, ?_⟩
      rw [show μ - s.alphas.length = P.κ by omega]
      exact isMultiaffine_inducedWeight P.κ qs _ (length_powers _ _)
  · intro U hU hag hBU heq
    refine hlam ⟨U, (mem_tlist _ _ _ _ _).mpr ⟨hU, by simpa [foldsA_nil] using hag⟩, hBU rfl, ?_⟩
    change claimSum _ (msgT P'.κ U) = _ at heq
    rw [← sum_joinMsg hκ] at heq
    simp only [runW_glueLevel] at heq
    rw [heq, hgl, hb, gluedV]

/-! ## The groups' escapes -/

open Classical in
/-- **The out-of-domain point's escape**: a predicate of the point and the commitments breaks at
most on the points of `bad`. -/
theorem escRet_oodPoint_le (Q : List E → List (ℕ × ℕ × Word) → Prop) (mu : ℕ)
    (h₀ : List Ev) (bad : Finset (Fin mu → E))
    (hbad : ∀ f, ¬ Q (List.ofFn f) (commits h₀) → f ∈ bad) :
    escRet (fun z h ↦ Q z (commits h)) h₀ [] (sampleChallenges mu) ≤
      (Fintype.card E : ENNReal)⁻¹ ^ mu * bad.card := by
  unfold escRet
  have hc := retExp_commits (fun a cs ↦ if Q a cs then (0 : ENNReal) else 1)
    (sampleChallenges mu) h₀ []
  rw [hc, List.append_nil, retExp_sampleN]
  gcongr
  calc ∑ f : Fin mu → E, (if Q (List.ofFn f) (commits h₀) then (0 : ENNReal) else 1)
      ≤ ∑ f : Fin mu → E, (if f ∈ bad then (1 : ENNReal) else 0) :=
        Finset.sum_le_sum fun f _ ↦ by
          by_cases hq : Q (List.ofFn f) (commits h₀)
          · simp [hq]
          · simp [hq, hbad f hq]
    _ = bad.card := by rw [Finset.sum_boole]; simp

open Classical in
/-- **The query group's escape**: if the positions breaking a predicate (in range, `t` of
them) all lie in `S`, its escape is at most `(|S| / 2^depth)^t`. -/
theorem escRet_queries_le (Q : List ℕ → List (ℕ × ℕ × Word) → Prop) (depth t : ℕ)
    (h1 : 1 ≤ depth) (h128 : depth ≤ 128) (h₀ : List Ev) (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ qs : List ℕ, (∀ q ∈ qs, q < 2 ^ depth) → qs.length = t → ¬ Q qs (commits h₀) →
      ∀ q ∈ qs, S q) :
    escRet (fun qs h ↦ Q qs (commits h)) h₀ [] (sampleQueries depth t) ≤
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ t := by
  unfold escRet
  have hc := retExp_commits (fun a cs ↦ if Q a cs then (0 : ENNReal) else 1)
    (sampleQueries depth t) h₀ []
  rw [hc, List.append_nil, sampleQueries,
    retExp_sampleQueriesAux_restrict_len depth h1 h128 _ t t le_rfl]
  refine le_trans (retExp_mono (g' := fun qs _ ↦ allIn S qs) (fun qs _ ↦ ?_) _ _ _)
    (retExp_sampleQueries_le depth t h1 h128 S h₀ [])
  split_ifs with hr hQ <;> simp only [allIn, zero_le]
  · split_ifs with hall
    · exact le_rfl
    · exact absurd (hS qs hr.1 hr.2 hQ) hall

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/LevelMid.lean
section

/-!
# A level with a next one

`whirLevels` on `level :: next :: rest` (`crates/verifier/src/whir.rs`): the level's fold
rounds (`foldRoundsSpec`), then `midTail`: the next commitment, the high part, a `15`-bit grind and
the out-of-domain point (`eOod`), its value, a `17`-bit grind, then the positions (`eQuery`) and
`λ` (`eLam`) in one message after that grind, the openings, the glued claim, and the next level.

`LevelPre μ ℓ₀ w i P pre s cs`: the doom at the start of level `i`: the invariant with no round,
and the level's commitment is the last, of the level's shape. `MidOK P P' t εmax`: the level's
code relations and its groups' escapes within `εmax` after their grinds.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

@[expose] public section

/-! ## The program -/

/-- The rest of a level with a next one, after its fold rounds, its continuation `k` given the
high part and the next level's state. -/
def midTailC {α : Type} (logN : ℕ) (index : ℕ) (level next : Whir.Level)
    (k : List E → WhirState → VerifierProgram α) (s : WhirState) (rounds : List FoldRound) :
    VerifierProgram α :=
  readCommitment (logN - s.alphas.length - next.fold + next.logInvRate) (2 * 2 ^ next.fold)
      (2 * 2 ^ next.fold) >>=
    fun _ ↦ readScalars level.fold >>= fun high ↦
  grindProofOfWork Whir.oodGrindingBits >>= fun _ ↦
  sampleChallenges (logN - s.alphas.length) >>= fun z ↦
  readScalar >>= fun y ↦
  grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
  sampleQueries (logN - s.alphas.length + level.logInvRate) level.queries >>= fun qs ↦
  sampleChallenge >>= fun lam ↦
  queryOpenings index qs >>= fun words ↦
  k high (glueLevel s lam (logN - s.alphas.length) z y qs (powers lam qs.length)
    (batchedOf index (logN - s.alphas.length) rounds high qs (powers lam qs.length) words))

/-- The rest of a level with a next one, after its fold rounds. -/
def midTail (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level next : Whir.Level)
    (rest : List Whir.Level) (s : WhirState) (rounds : List FoldRound) : VerifierProgram Unit :=
  midTailC logN index level next (fun _ s' ↦ whirLevels logN laneFolds eb (index + 1) (next :: rest) s')
    s rounds

theorem whirLevels_mid (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (level next : Whir.Level) (rest : List Whir.Level) (s : WhirState) :
    whirLevels logN laneFolds eb index (level :: next :: rest) s =
      foldRounds level.fold s >>= fun r ↦ midTail logN laneFolds eb index level next rest r.1 r.2 := by
  simp only [midTail, midTailC, bind_eq]
  rfl

/-! ## The doom and the hypotheses -/

/-- **The doom at the start of level `i`**: the invariant with no round, and commitment `i` is the
last, of the level's shape. -/
def LevelPre (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (pre : ℕ)
    (B : List (ℕ × ℕ × Word) → TPred) (s : WhirState) (cs : List (ℕ × ℕ × Word)) : Prop :=
  RoundInv μ ℓ₀ w i P pre B s [] cs ∧ ShapeOK i P cs ∧ cs.length = i + 1

/-- The out-of-domain point's escape: `C(L', 2) κ |E|^(κ−1) / |E|^κ`, i.e. `C(L', 2) κ / |E|`. -/
noncomputable def eOod (P P' : LevelCode) : ENNReal :=
  (Fintype.card E : ENNReal)⁻¹ ^ P.κ *
    ((P'.listMax.choose 2 * (P.κ * Fintype.card E ^ (P.κ - 1)) : ℕ) : ENNReal)

/-- The query group's escape: `((A − 1)/n)^t`. -/
noncomputable def eQuery (P : LevelCode) (t : ℕ) : ENNReal :=
  (((P.A - 1 : ℕ) : ENNReal) / ((2 ^ (P.κ + P.R) : ℕ) : ENNReal)) ^ t

/-- The batching challenge's escape: `(t + 1) L' / |E|`, over the `t + 2` claims it batches
(the running claim, the out-of-domain claim, the `t` queries). -/
noncomputable def eLam (P' : LevelCode) (t : ℕ) : ENNReal :=
  (((t + 1) * P'.listMax : ℕ) : ENNReal) / Fintype.card E

/-- **A level with a next one**: the codes' relations and the groups' escapes within `εmax`
after their grinds. -/
structure MidOK (P P' : LevelCode) (t : ℕ) (εmax : ENNReal) : Prop where
  hκ : P.κ = P'.ℓ + P'.κ
  hℓ : 1 ≤ P.ℓ
  hℓκ : P.ℓ ≤ 2 ^ P.κ
  hA : 1 ≤ P.A
  gap : P'.n * P'.deg < P'.thr 0 * P'.thr 0
  eO : (2 : ENNReal)⁻¹ ^ Whir.oodGrindingBits * eOod P P' ≤ εmax
  eO1 : eOod P P' < 1
  eQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * (eQuery P t + eLam P' t) ≤ εmax
  eQ1 : eQuery P t < 1

/-! ## The steps -/

section Steps

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

/-- The commitment appends the next level's word, of its shape. -/
theorem mid_commit {logN : ℕ} {next : Whir.Level} (hκ : P.κ = P'.ℓ + P'.κ)
    (hnext : next.fold = P'.ℓ ∧ next.logInvRate = P'.R) (s : WhirState)
    (rounds : List FoldRound) (cs : List (ℕ × ℕ × Word))
    (hI : RoundInv μ ℓ₀ w i P pre B s rounds cs) (hB : PredStable i B) (hS : ShapeOK i P cs)
    (hlen : cs.length = i + 1)
    (hmu : logN - s.alphas.length = P.κ) (W : Word) (hW : WellShaped (2 * 2 ^ next.fold) W) :
    RoundInv μ ℓ₀ w i P pre B s rounds
        (cs ++ [(logN - s.alphas.length - next.fold + next.logInvRate, 2 * 2 ^ next.fold, W)]) ∧
      ShapeOK i P
        (cs ++ [(logN - s.alphas.length - next.fold + next.logInvRate, 2 * 2 ^ next.fold, W)]) ∧
      ShapeOK (i + 1) P'
        (cs ++ [(logN - s.alphas.length - next.fold + next.logInvRate, 2 * 2 ^ next.fold, W)]) ∧
      (cs ++ [(logN - s.alphas.length - next.fold + next.logInvRate, 2 * 2 ^ next.fold, W)]).length =
        i + 2 := by
  have hi : i < cs.length := by omega
  refine ⟨?_, ?_, ?_, by simp [hlen]⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    exact ⟨h1, h2, h3, h4, by rw [laneO_append _ _ hi, roundPred_append hB rounds cs _ hi]; exact h5⟩
  · obtain ⟨W₀, hW₀, hl⟩ := hS
    exact ⟨W₀, by rw [List.getElem?_append_left hi]; exact hW₀, hl⟩
  · refine ⟨W, ?_, fun v ↦ ?_⟩
    · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by rw [hmu, hnext.1, hnext.2, hκ]; omega, by simp [wdOf, hnext.1]⟩
    · rw [hW v]; simp [wdOf, hnext.1]

end Steps

/-! ## The interface's doom -/

section Interface

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

/-- After the next commitment. -/
def MidI1 (s : WhirState) (rounds : List FoldRound) (cs : List (ℕ × ℕ × Word)) : Prop :=
  RoundInv μ ℓ₀ w i P pre B s rounds cs ∧ ShapeOK i P cs ∧ ShapeOK (i + 1) P' cs ∧
    cs.length = i + 2 ∧ rounds.length = P.ℓ

/-- After the out-of-domain point. -/
def MidI2 (s : WhirState) (rounds : List FoldRound) (high : List E) (z : List E)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  MidI1 μ ℓ₀ w i P P' pre B s rounds cs ∧ high.length = P.ℓ ∧ z.length = P.κ ∧
    OodSep P' (rowsOf P'.ℓ (laneO (i + 1) cs P'.n)) z

/-- After the query positions. -/
def MidI3 (hκ : P.κ = P'.ℓ + P'.κ) (s : WhirState) (rounds : List FoldRound) (high : List E)
    (z : List E) (y : E) (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  MidI2 μ ℓ₀ w i P P' pre B s rounds high z cs ∧ (∀ q ∈ qs, q < P.n) ∧
    QDoom P P' hκ (rowsOf P'.ℓ (laneO (i + 1) cs P'.n)) (runW w ℓ₀ s) s.claim z y
      (cOf P i cs rounds high) (nextBn i P P' hκ B rounds high cs) qs

end Interface

section Escapes

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

open Classical in
/-- **The out-of-domain point's escape** is at most `eOod`. -/
theorem escRet_mid_ood_le (hκ : P.κ = P'.ℓ + P'.κ) (gap : P'.n * P'.deg < P'.thr 0 * P'.thr 0)
    (s : WhirState) (rounds : List FoldRound) (high : List E) (h₀ : List Ev) (hhigh : high.length = P.ℓ)
    (hI : MidI1 μ ℓ₀ w i P P' pre B s rounds (commits h₀)) :
    escRet (fun z h ↦ MidI2 μ ℓ₀ w i P P' pre B s rounds high z (commits h)) h₀ []
      (sampleChallenges P.κ) ≤ eOod P P' := by
  set Q' := rowsOf P'.ℓ (laneO (i + 1) (commits h₀) P'.n)
  refine (escRet_oodPoint_le _ P.κ h₀ (univ.filter fun f : Fin P.κ → E ↦
    ¬ OodSep P' Q' (List.ofFn f)) fun f hf ↦ ?_).trans ?_
  · simp only [mem_filter, mem_univ, true_and]
    intro hsep
    exact hf ⟨hI, hhigh, by simp, hsep⟩
  · rw [eOod]
    gcongr
    exact (card_oodSep_bad_le P' hκ Q').trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tlist_le_jl _ _ _ _ gap)))

open Classical in
/-- **The query group's escape** is at most `eQuery`. -/
theorem escRet_mid_queries_le (hκ : P.κ = P'.ℓ + P'.κ) (hA : 1 ≤ P.A) (hℓ : 1 ≤ P.ℓ)
    (hℓκ : P.ℓ ≤ 2 ^ P.κ) (s : WhirState) (rounds : List FoldRound) (high : List E)
    (z : List E) (y : E) (t : ℕ) (h₀ : List Ev)
    (hI : MidI2 μ ℓ₀ w i P P' pre B s rounds high z (commits h₀)) :
    escRet (fun qs h ↦ MidI3 μ ℓ₀ w i P P' pre B hκ s rounds high z y qs (commits h) ∧
      qs.length = t) h₀ [] (sampleQueries (P.κ + P.R) t) ≤ eQuery P t := by
  obtain ⟨⟨hR, hS, hS', hlen, hr⟩, hhigh, hz, hsep⟩ := hI
  set C : Fin P.n → E := fun v ↦ foldsA P.dom rounds (laneO i (commits h₀) P.n) 0 v
  have hviol : TViol P.κ P.dom (fun _ : Fin 0 → Bool ↦ C) (runW w ℓ₀ s) s.claim (P.thr P.ℓ)
      P.deg (roundPred i P B rounds (commits h₀) 0) := by
    have h5 := hR.2.2.2.2
    rw [tviol_rowsOf_congr (B := roundPred i P B rounds (commits h₀))
      (show P.ℓ - rounds.length = 0 by omega), hr] at h5
    have hrow : rowsOf 0 (foldsA P.dom rounds (laneO i (commits h₀) P.n)) =
        fun _ : Fin 0 → Bool ↦ C := by
      funext u v
      simp [rowsOf, C, bitsToNat]
    rwa [hrow] at h5
  have hH : (polyOf high).natDegree + 1 ≤ P.ℓ := by
    have h64 : 2 ^ P.κ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (le_of_lt P.κ_lt)
    have := natDegree_polyOf_le high (by rw [hhigh]; exact hℓκ.trans h64)
    rw [hhigh, max_eq_left hℓ] at this
    exact this
  obtain ⟨S, hScard, hSq⟩ := exists_agreeSet P P' hκ hA (rowsOf P'.ℓ (laneO (i + 1) (commits h₀) P'.n))
    C (runW w ℓ₀ s) s.claim z y
    (polyOf high) hH (cOf P i (commits h₀) rounds high) (fun q h ↦ by simp [cOf, h, C])
    (Bfin := roundPred i P B rounds (commits h₀) 0) (Bn := nextBn i P P' hκ B rounds high (commits h₀))
    (fun _ h ↦ h) hviol hsep
  have hdepth : 1 ≤ P.κ + P.R := by have := P.hR; omega
  refine (escRet_queries_le (fun qs cs ↦ MidI3 μ ℓ₀ w i P P' pre B hκ s rounds high z y qs cs ∧
      qs.length = t) (P.κ + P.R) t hdepth (by have := P.h64; omega) h₀
    (fun j ↦ ∃ h : j < P.n, (⟨j, h⟩ : Fin P.n) ∈ S) fun qs hqs hl hQ q hq ↦ ?_).trans ?_
  · refine ⟨hqs q hq, hSq qs (fun hD ↦ hQ ⟨⟨⟨⟨hR, hS, hS', hlen, hr⟩, hhigh, hz, hsep⟩,
      hqs, hD⟩, hl⟩) q hq (hqs q hq)⟩
  · rw [eQuery, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    have : (univ.filter fun j : Fin (2 ^ (P.κ + P.R)) ↦
        ∃ h : (j : ℕ) < P.n, (⟨j, h⟩ : Fin P.n) ∈ S).card ≤ P.A - 1 := by
      refine le_trans (card_le_card fun j hj ↦ ?_) (by omega : S.card ≤ P.A - 1)
      obtain ⟨-, h, hjS⟩ := mem_filter.mp hj
      exact hjS
    exact_mod_cast this

end Escapes

/-! ## The batching challenge -/

section Lambda

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

open Classical in
/-- **The batching challenge's escape**: at most `(t + 1) L'` values of `λ` leave the next
level's doom, the rows being the words' at the positions. -/
theorem card_mid_lambda_le (hκ : P.κ = P'.ℓ + P'.κ) (hℓκ : P.ℓ ≤ 2 ^ P.κ)
    (gap : P'.n * P'.deg < P'.thr 0 * P'.thr 0) (s : WhirState) (rounds : List FoldRound)
    (high : List E) (z : List E) (y : E) (qs : List ℕ)
    (cs : List (ℕ × ℕ × Word)) (hI : MidI3 μ ℓ₀ w i P P' pre B hκ s rounds high z y qs cs) :
    (univ.filter fun lam ↦ ¬ LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' hκ B rounds high) (glueLevel s lam P.κ z y qs (powers lam qs.length)
        (batchedOf i P.κ rounds high qs (powers lam qs.length) (qs.map (wordOf cs i)))) cs).card ≤
      (qs.length + 1) * P'.listMax := by
  obtain ⟨⟨⟨hR, hS, hS', hlen, hr⟩, hhigh, hz, hsep⟩, hqs, hQ⟩ := hI
  have hb := fun lam ↦ batchedOf_eq P i cs hS rounds hr high
    (by rw [hhigh]; exact hℓκ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) qs hqs lam
  refine (card_le_card fun lam hlam ↦ ?_).trans ((card_lambda_bad_le P P' hκ _ (runW w ℓ₀ s)
    s.claim z y (cOf P i cs rounds high) (nextBn i P P' hκ B rounds high cs) qs
    hqs hQ).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_tlist_le_jl _ _ _ _ gap)))
  simp only [mem_filter, mem_univ, true_and] at hlam ⊢
  by_contra hno
  refine hlam ⟨?_, hS', hlen⟩
  exact nextInv_of hκ s rounds cs hR hr z hz y qs (cOf P i cs rounds high) lam _ high
    (hb lam) hno

end Lambda

/-! ## The specification -/

section Spec

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

open Classical in
/-- **The rest of a level with a next one**: from the invariant after all its rounds, the
groups escape within `εmax` after their grinds and the next level starts in its doom. -/
noncomputable def midTailSpec {α : Type} {Post : α → List Ev → Prop} {εmax T : ENNReal}
    (logN : ℕ) (level next : Whir.Level) (hlogN : logN = μ)
    (hlev : level.fold = P.ℓ ∧ level.logInvRate = P.R)
    (hnext : next.fold = P'.ℓ ∧ next.logInvRate = P'.R) (M : MidOK P P' level.queries εmax)
    (hB : PredStable i B) (s : WhirState) (rounds : List FoldRound)
    (k : List E → WhirState → VerifierProgram α)
    (cont : ∀ (high : List E) s', Spec (k high s')
      (fun h ↦ high.length = level.fold ∧
        LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ) (nextPred i P P' M.hκ B rounds high) s'
        (commits h)) Post εmax 0 T) :
    Spec (midTailC logN i level next k s rounds)
      (fun h ↦ (RoundInv μ ℓ₀ w i P pre B s rounds (commits h) ∧
        (ShapeOK i P (commits h) ∧ (commits h).length = i + 1)) ∧ rounds.length = P.ℓ)
      Post εmax 0 T :=
  if hmu : logN - s.alphas.length = P.κ ∧ rounds.length = P.ℓ then
  (commitInv (T := 0)
      (fun cs ↦ (RoundInv μ ℓ₀ w i P pre B s rounds cs ∧ (ShapeOK i P cs ∧ cs.length = i + 1)) ∧
        rounds.length = P.ℓ)
      (MidI1 μ ℓ₀ w i P P' pre B s rounds) _ _ _ (fun cs W hI hW ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := mid_commit (logN := logN) M.hκ hnext s rounds cs hI.1.1 hB
          hI.1.2.1 hI.1.2.2 hmu.1 W hW
        exact ⟨h1, h2, h3, h4, hI.2⟩) zero_le).bind' fun _ ↦
  (readNInv (MidI1 μ ℓ₀ w i P P' pre B s rounds) (T := 0) zero_le level.fold).bind' fun high ↦
  if hh : high.length = level.fold then
  (grindInv (fun cs ↦ high.length = level.fold ∧ MidI1 μ ℓ₀ w i P P' pre B s rounds cs)
    (b := Whir.oodGrindingBits) (by decide) (T := eOod P P' + 0)
    (by simpa using M.eO)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ high.length = level.fold ∧
      MidI1 μ ℓ₀ w i P P' pre B s rounds (commits h))
    (Post := fun z h ↦ MidI2 μ ℓ₀ w i P P' pre B s rounds high z (commits h)) (T := 0)
    (noMoves_sampleN _).noMove M.eO1 fun h₀ hp ↦ by
      rw [hmu.1]
      exact escRet_mid_ood_le M.hκ M.gap s rounds high h₀ (hp.1.trans hlev.1) hp.2).bind'
    fun z ↦
  (readInv (MidI2 μ ℓ₀ w i P P' pre B s rounds high z) (T := 0) zero_le).bind' fun y ↦
  (grindInv (MidI2 μ ℓ₀ w i P P' pre B s rounds high z)
    (b := Whir.queryGrindingBits) (by decide)
    (T := eQuery P level.queries + (eLam P' level.queries + 0))
    (by simpa using M.eQ)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ MidI2 μ ℓ₀ w i P P' pre B s rounds high z (commits h))
    (Post := fun qs h ↦ MidI3 μ ℓ₀ w i P P' pre B M.hκ s rounds high z y qs (commits h) ∧
      qs.length = level.queries) (T := eLam P' level.queries + 0)
    (noMoves_sampleQueriesAux _ _ _).noMove M.eQ1 fun h₀ hp ↦ by
      rw [hmu.1, hlev.2]
      exact escRet_mid_queries_le M.hκ M.hA M.hℓ M.hℓκ s rounds high z y _ h₀ hp).bind' fun qs ↦
  (Spec.sampleE (Pre := fun h ↦ MidI3 μ ℓ₀ w i P P' pre B M.hκ s rounds high z y qs (commits h) ∧
      qs.length = level.queries)
    (Post := fun lam h ↦ (LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' M.hκ B rounds high) (glueLevel s lam (logN - s.alphas.length) z y qs (powers lam qs.length)
        (batchedOf i (logN - s.alphas.length) rounds high qs (powers lam qs.length)
          (qs.map (wordOf (commits h) i)))) (commits h)) ∧
      ShapeOK i P (commits h) ∧ ∀ q ∈ qs, q < P.n) (T := 0) (eLam P' level.queries)
    fun h₀ hp ↦ by
      rw [eLam, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun lam hlam ↦ ?_).trans
        ((card_mid_lambda_le M.hκ M.hℓκ M.gap s rounds high z y qs _ hp.1).trans
          (by rw [hp.2]))))
      simp only [mem_filter, mem_univ, true_and, commits_sample, hmu.1, not_and] at hlam ⊢
      exact fun h ↦ hlam h hp.1.1.1.2.1 hp.1.2.1).bind' fun lam ↦
  (Spec.queryP (Pre := fun h ↦ (LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' M.hκ B rounds high) (glueLevel s lam (logN - s.alphas.length) z y qs (powers lam qs.length)
        (batchedOf i (logN - s.alphas.length) rounds high qs (powers lam qs.length)
          (qs.map (wordOf (commits h) i)))) (commits h)) ∧
      ShapeOK i P (commits h) ∧ ∀ q ∈ qs, q < P.n)
    (Post := fun words h ↦ LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' M.hκ B rounds high) (glueLevel s lam (logN - s.alphas.length) z y qs (powers lam qs.length)
        (batchedOf i (logN - s.alphas.length) rounds high qs (powers lam qs.length) words))
        (commits h)) (T := 0) i qs fun h₀ rows hp hans ↦ by
      obtain ⟨hpre, ⟨W, hW, -⟩, hq⟩ := hp
      have hrows : rows = qs.map (wordOf (commits h₀) i) := by
        simp only [answer, hW, Option.map_some, Option.some.injEq] at hans
        rw [← hans, wordOf_eq hW]
        exact List.map_congr_left fun q hqm ↦ by rw [Nat.mod_eq_of_lt (hq q hqm)]
      rw [hrows]
      simpa [commits_append, commits] using hpre).bind' fun words ↦
  (cont high _).mono (fun _ hp ↦ ⟨hh, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun h hp ↦ hmu ⟨by
      obtain ⟨⟨⟨hlen, -, hκ, -⟩, -⟩, hr⟩ := hp
      omega, hp.2⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Spec

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Tail.lean
section

/-!
# The tail rounds

On the final level the prover sends the folded lane's coefficients, so no list is involved: after
the query group the verifier holds a claim about its low part `res` itself, and the tail
(`sumcheck s.claim 3 (List.replicate mu none)`, `crates/verifier/src/whir.rs`) is a plain
sumcheck on it, each round's degree-two polynomial with a `0`-bit grind.

* `tailMsg τ res n`: the low part folded by the tail challenges `τ` so far, as a message on `n`
  lane bits (the remaining variables) and no message bits.
* `TailInv`: `res` has `2^(|τ| + n)` entries, the running weight is multiaffine, and the folded
  low part violates the running claim.
* `tailSpec`: each tail round escapes with probability at most `eTail = 2/|E|`
  (`card_sumcheck_bad_le`), and the rounds return `TailDone`: the fully folded low part,
  `multilinear_eval(res, τ)`, times the running weight at `τ` differs from the final claim.
* `tailDone_ne`: the terminal check `weight · multilinear_eval(res, tail) = claim` fails under
  `TailDone`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

@[expose] public section

/-- A tail round's escape, `2/|E|`. -/
noncomputable def eTail : ENNReal := (2 : ENNReal) / Fintype.card E

/-- The low part as an integer-indexed oracle. -/
def resO (res : List E) : ℕ → Unit → E := fun j _ ↦ res.getD j 0

/-- The low part folded by the tail challenges `τ`, on the `n` remaining variables. -/
def tailMsg (τ res : List E) (n : ℕ) : (Fin n → Bool) → (Fin 0 → Bool) → E :=
  fun u _ ↦ foldsN τ (resO res) (bitsToNat u) ()

variable (Φ : List E → E) (res : List E)

/-- **The tail invariant**: the folded low part violates the running claim. -/
def TailInv (τ : List E) (n : ℕ) (target : E) : Prop :=
  res.length = 2 ^ (τ.length + n) ∧ IsMultiaffine (τ.length + n) Φ ∧
    claimSum (fun r ↦ Φ (τ ++ r)) (tailMsg τ res n) ≠ target

/-- After a tail challenge `c`. -/
def TailMid (τ : List E) (n : ℕ) (c : E) (quad : List E) : Prop :=
  res.length = 2 ^ (τ.length + 1 + n) ∧ IsMultiaffine (τ.length + 1 + n) Φ ∧
    claimSum (fun r ↦ Φ ((τ ++ [c]) ++ r)) (tailMsg (τ ++ [c]) res n) ≠ polyEval quad c

/-- At the end of the tail. -/
def TailDone (τ : List E) (t : E) : Prop :=
  res.length = 2 ^ τ.length ∧ claimSum (fun r ↦ Φ (τ ++ r)) (tailMsg τ res 0) ≠ t

variable {Φ res}

theorem foldRows_tailMsg (τ : List E) (n : ℕ) (c : E) :
    foldRows c (tailMsg τ res (n + 1)) = tailMsg (τ ++ [c]) res n := by
  funext u x
  simp [foldRows, tailMsg, bitsToNat_cons, foldsN, List.foldl_append, foldN, add_comm]

open Classical in
/-- A tail round escapes at at most two challenges. -/
theorem card_tailBad_le (τ : List E) (n : ℕ) (target : E) (quad : List E)
    (h : TailInv Φ res τ (n + 1) target) (hq : QuadOK quad target) :
    (univ.filter fun c ↦ ¬ TailMid Φ res τ n c quad).card ≤ 2 := by
  obtain ⟨hlen, hma, hviol⟩ := h
  obtain ⟨c₀, c₁, c₂, rfl, hσ⟩ := hq
  have hΦ : IsMultiaffine (n + 1 + 0) fun r ↦ Φ (τ ++ r) := hma.append τ rfl
  have hc := card_sumcheck_bad_le _ hΦ (tailMsg τ res (n + 1)) target c₀ c₁ c₂ hσ hviol
  refine (Finset.card_le_card fun c hc' ↦ ?_).trans hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TailMid, not_and, not_not] at hc' ⊢
  have := hc' (by rw [hlen]; congr 1; omega) (by
    rw [show τ.length + 1 + n = τ.length + (n + 1) by omega]; exact hma)
  rw [← this, foldRows_tailMsg]
  simp

theorem sumcheck_succ (claim : E) (n : ℕ) :
    sumcheck claim 3 (List.replicate (n + 1) none) =
      sumcheckRoundPoly 3 claim none >>= fun message ↦ sampleChallenge >>= fun c ↦
        sumcheck (polyEval message c) 3 (List.replicate n none) >>= fun r ↦
          VerifierProgram.ret (c :: r.1, r.2) := by
  rw [List.replicate_succ, sumcheck]
  simp only [bind_eq]
  rfl

variable (Φ res)

/-- **The tail rounds' specification.** -/
noncomputable def tailSpec {εmax : ENNReal} (hεT : eTail ≤ εmax) :
    (n : ℕ) → (τ : List E) → (target : E) →
      Spec (sumcheck target 3 (List.replicate n none)) (fun _ ↦ TailInv Φ res τ n target)
        (fun x _ ↦ TailDone Φ res (τ ++ x.1) x.2) εmax 0 0
  | 0, τ, target => (Spec.ret ([], target)).mono
      (fun _ h ↦ ⟨by simpa using h.1, by simpa using h.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, τ, target => Spec.congr (sumcheck_succ target n).symm <|
    (roundPolyInv (fun _ ↦ TailInv Φ res τ (n + 1) target) target (T := eTail + 0)
        (by simpa using hεT)).bind' fun quad ↦
    (Spec.sampleE (Pre := fun _ ↦ QuadOK quad target ∧ TailInv Φ res τ (n + 1) target)
        (Post := fun c _ ↦ TailMid Φ res τ n c quad) (εmax := εmax) (T := 0) eTail
        fun _ hp ↦ by
          rw [eTail, ENNReal.div_eq_inv_mul]
          gcongr
          exact_mod_cast card_tailBad_le τ n target quad hp.2 hp.1).bind' fun c ↦
    ((tailSpec hεT n (τ ++ [c]) (polyEval quad c)).mono
        (fun _ h ↦ ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun x ↦
      (Spec.ret (c :: x.1, x.2)).mono (fun _ h ↦ by simpa using h) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl

/-- **The terminal check fails** at the end of the tail. -/
theorem tailDone_ne {τ : List E} {t : E} (h : TailDone Φ res τ t) :
    ¬ Φ τ * multilinearEval res τ = t := by
  obtain ⟨hlen, hviol⟩ := h
  rw [claimSum_zero] at hviol
  rw [multilinearEval_eq_foldsN res τ hlen]
  intro heq
  apply hviol
  rw [Fintype.sum_unique]
  simp only [bitsL_zero, List.append_nil, tailMsg]
  have hb : bitsToNat (Fin.elim0 : Fin 0 → Bool) = 0 := by simp [bitsToNat]
  rw [hb]
  exact heq

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/LevelFinal.lean
section

/-!
# The final level

`whirLevels` on `[level]` (`crates/verifier/src/whir.rs`): the level's fold rounds, then
`finalTail`: the folded lane's `2^μ + ℓ` coefficients, a `17`-bit grind, the positions (one group,
`eQuery`), their rows and the check that each row folds to the
lane's value at its point, the tail sumcheck on the lane's low part (`tailSpec`), and the terminal
check, which fails.

The query group's doom is `TailInv` with no tail challenge: if the lane `P` agrees with the folded
word on at least `A` columns it violates the running claim, and so does its low part; otherwise a
position off their agreement set fails the check.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset Polynomial

@[expose] public section

/-! ## The final level's positions -/

/-- What the positions `qs` leave of a predicate `Post` of the commitments: `Post`, unless the
rows commitment `i` holds at `qs` fail the check. -/
def checkThen (Post : List (ℕ × ℕ × Word) → Prop) (i : ℕ)
    (check : List ℕ → List (List K) → Prop) (qs : List ℕ) : List (ℕ × ℕ × Word) → Prop :=
  fun cs ↦ ∀ rows, (cs[i]?.map fun c ↦ qs.map fun p ↦ c.2.2 (p % 2 ^ c.1)) = some rows →
    check qs rows → Post cs

open Classical in
/-- **The final positions' escape**: if every position list (in range, `t` of them) whose rows
pass the check while the commitments break `Post` lies in `S`, the positions leave the check
passing and `Post` broken with probability at most `(|S| / 2^depth)^t`. -/
theorem escRet_firstQueries_le (Post : List (ℕ × ℕ × Word) → Prop) (i depth t : ℕ)
    (h1 : 1 ≤ depth) (h128 : depth ≤ 128) (h₀ : List Ev) {wd : ℕ} {W : Word}
    (hc : (commits h₀)[i]? = some (depth, wd, W))
    (check : List ℕ → List (List K) → Prop)
    (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ qs : List ℕ, (∀ q ∈ qs, q < 2 ^ depth) → qs.length = t → check qs (qs.map W) →
      ¬ Post (commits h₀) → ∀ q ∈ qs, S q) :
    escRet (fun qs h ↦ checkThen Post i check qs (commits h)) h₀ [] (sampleQueries depth t) ≤
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ t :=
  escRet_queries_le (checkThen Post i check) depth t h1 h128 h₀ S fun qs hqs hlen hn ↦ by
    have hmap : (qs.map fun p ↦ W (p % 2 ^ depth)) = qs.map W :=
      List.map_congr_left fun q hq ↦ by rw [Nat.mod_eq_of_lt (hqs q hq)]
    simp only [checkThen, hc, Option.map_some, Option.some.injEq, forall_eq', hmap,
      Classical.not_imp] at hn
    exact hS qs hqs hlen hn.1 hn.2

open Classical in
/-- **The final level's query group**: the positions, the openings and the check. The positions
escape `Post` within `e`; the openings and the check keep what the positions leave. -/
noncomputable def finalQueriesSpec {εmax e : ENNReal} {Pre : List Ev → Prop}
    (Post : List (ℕ × ℕ × Word) → Prop) (i depth t : ℕ)
    (check : List ℕ → List (List K) → Prop) [∀ qs words, Decidable (check qs words)]
    (he : e < 1)
    (h : ∀ h₀, Pre h₀ → escRet (fun qs h ↦ checkThen Post i check qs (commits h)) h₀ []
      (sampleQueries depth t) ≤ e) :
    Spec (sampleQueries depth t >>= fun qs ↦ queryOpenings i qs >>= fun words ↦
        VerifierProgram.require (check qs words))
      Pre (fun _ h ↦ Post (commits h)) εmax (e + 0) 0 :=
  (Spec.ofNoMove (Pre := Pre) (Post := fun qs h ↦ checkThen Post i check qs (commits h)) (T := 0)
      (noMoves_sampleQueriesAux depth t t).noMove he h).bind' fun qs ↦
    (Spec.queryP (T := 0) (Pre := fun h ↦ checkThen Post i check qs (commits h))
      (Post := fun rows h ↦ check qs rows → Post (commits h)) i qs
      fun h₀ rows hp ha ↦ by
        rw [commits_append_query]
        exact hp rows ha).bind' fun rows ↦
    Spec.require (c := check qs rows) (Post := fun _ h ↦ Post (commits h))
      fun _ hp hc ↦ hp hc

/-! ## The program -/

/-- The final level after its fold rounds. -/
def finalTail (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (rounds : List FoldRound) : VerifierProgram Unit :=
  readScalars (2 ^ (logN - s.alphas.length) + level.fold) >>= fun folded ↦
  grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
  (sampleQueries (logN - s.alphas.length + level.logInvRate) level.queries >>= fun qs ↦
    queryOpenings index qs >>= fun words ↦
    VerifierProgram.require ((List.zip qs words).all fun (qq, row) ↦
      foldRow (lanesOf index row) (K.ofBits qq) rounds =
        novelEval folded (subspaceAt (logN - s.alphas.length) (K.ofBits qq)))) >>= fun _ ↦
  sumcheck s.claim 3 (List.replicate (logN - s.alphas.length) none) >>= fun r ↦
  VerifierProgram.require (s.glued.foldl
      (fun weight glued ↦ weight + glued.scalar * glued.weightAt ((s.alphas ++ r.1).drop glued.foldStart))
      (eb ((s.alphas ++ r.1).drop laneFolds ++ (s.alphas ++ r.1).take laneFolds)) *
    multilinearEval (folded.take (2 ^ (logN - s.alphas.length))) r.1 = r.2)

/-- `finalTail`, returning the final polynomial's coefficients. -/
def finalTailG (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (rounds : List FoldRound) : VerifierProgram (List E) :=
  readScalars (2 ^ (logN - s.alphas.length) + level.fold) >>= fun folded ↦
  grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
  (sampleQueries (logN - s.alphas.length + level.logInvRate) level.queries >>= fun qs ↦
    queryOpenings index qs >>= fun words ↦
    VerifierProgram.require ((List.zip qs words).all fun (qq, row) ↦
      foldRow (lanesOf index row) (K.ofBits qq) rounds =
        novelEval folded (subspaceAt (logN - s.alphas.length) (K.ofBits qq)))) >>= fun _ ↦
  sumcheck s.claim 3 (List.replicate (logN - s.alphas.length) none) >>= fun r ↦
  VerifierProgram.require (s.glued.foldl
      (fun weight glued ↦ weight + glued.scalar * glued.weightAt ((s.alphas ++ r.1).drop glued.foldStart))
      (eb ((s.alphas ++ r.1).drop laneFolds ++ (s.alphas ++ r.1).take laneFolds)) *
    multilinearEval (folded.take (2 ^ (logN - s.alphas.length))) r.1 = r.2) >>= fun _ ↦
  VerifierProgram.ret folded

theorem finalTailG_unit (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (rounds : List FoldRound) :
    finalTailG logN laneFolds eb index level s rounds >>= (fun _ ↦ VerifierProgram.ret ()) =
      finalTail logN laneFolds eb index level s rounds := by
  have hu : ∀ p : VerifierProgram Unit, p.bind (fun _ ↦ VerifierProgram.ret ()) = p := fun p ↦ by
    conv_rhs => rw [← VerifierProgram.bind_ret p]
  simp only [finalTailG, finalTail, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
    hu]

theorem whirLevels_final (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (level : Whir.Level) (s : WhirState) :
    whirLevels logN laneFolds eb index [level] s =
      foldRounds level.fold s >>= fun r ↦ finalTail logN laneFolds eb index level r.1 r.2 := by
  simp only [whirLevels, finalTail, bind_eq, VerifierProgram.bind_assoc]
  rfl

/-! ## The terminal weight -/

/-- The verifier's terminal weight is the running weight at the tail point. -/
theorem terminal_weight (eb : List E → E) (laneFolds : ℕ) (s : WhirState)
    (hg : ∀ g ∈ s.glued, g.foldStart ≤ s.alphas.length) (tail : List E) :
    s.glued.foldl
      (fun weight glued ↦ weight + glued.scalar * glued.weightAt ((s.alphas ++ tail).drop glued.foldStart))
      (eb ((s.alphas ++ tail).drop laneFolds ++ (s.alphas ++ tail).take laneFolds)) =
    runW eb laneFolds s tail := by
  rw [runW_eq, List.foldl_add_eq_add_sum_map]
  refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun g hgm ↦ ?_))
  rw [List.drop_append_of_le_length (hg g hgm)]

/-! ## The final query step -/

/-- **The final query step**: unless the lane's low part violates the running claim, the lane
agrees with the folded word on fewer than `A` columns. -/
theorem final_agree (P : LevelCode) (hA : 1 ≤ P.A) (hℓκ : P.ℓ ≤ 2 ^ P.κ) (C : Fin P.n → E)
    (Φ : List E → E) (σ : E) (folded : List E) (hlen : folded.length = 2 ^ P.κ + P.ℓ)
    {Bfin : ((Fin 0 → Bool) → E[X]) → Prop}
    (hviol : TViol P.κ P.dom (fun _ : Fin 0 → Bool ↦ C) Φ σ (P.thr P.ℓ) P.deg Bfin) :
    ∃ S : Finset (Fin P.n), S.card + 1 ≤ P.A ∧
      (∑ x : Fin P.κ → Bool, Φ (bitsL x) * folded.getD (bitsToNat x) 0 = σ →
        Bfin (fun _ ↦ polyOf folded) →
        ∀ v : Fin P.n, (polyOf folded).eval (P.dom v) = C v → v ∈ S) := by
  classical
  have h64 := P.κ_lt
  have hlow : lowMsg P.κ (polyOf folded) = fun u ↦ folded.getD (bitsToNat u) 0 := by
    rw [polyOf_split h64 folded hlen hℓκ, lowMsg_msgPoly_add_hat (by omega)]
  have hdeg : DegLE P.deg (fun _ : Fin 0 → Bool ↦ polyOf folded) := fun _ ↦ by
    have := natDegree_polyOf_le folded (by
      rw [hlen]
      calc 2 ^ P.κ + P.ℓ ≤ 2 ^ P.κ + 2 ^ P.κ := by omega
        _ = 2 ^ (P.κ + 1) := by ring
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 := Nat.one_le_two_pow (n := P.κ)
    rw [hlen, max_eq_left (by omega)] at this
    simp only [LevelCode.deg]
    omega
  set S := agreeT P.dom (fun _ : Fin 0 → Bool ↦ polyOf folded) (fun _ ↦ C)
  by_cases hS : P.A ≤ S.card
  · refine ⟨∅, by simpa using hA, fun heq hB ↦
      absurd ?_ (hviol _ hdeg (by simpa [LevelCode.thr] using hS) hB)⟩
    rw [tclaim, claimSum_zero, hlow]
    exact heq
  · refine ⟨S, by omega, fun _ _ v hv ↦ ?_⟩
    rw [mem_agreeT]
    exact fun _ ↦ hv

/-! ## The specification -/

/-- A claim on no message bits is a sum over the lanes. -/
theorem claimSum_msg0 {n : ℕ} (Φ : List E → E) (g : (Fin n → Bool) → (Fin 0 → Bool) → E) :
    claimSum Φ g = ∑ u, Φ (bitsL u) * g u Fin.elim0 := by
  rw [claimSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool) fun x hx ↦
    absurd (_root_.funext fun i ↦ Fin.elim0 i) hx]
  simp

theorem mem_zip_map_self {α β : Type} (W : α → β) {qs : List α} {q : α} (hq : q ∈ qs) :
    (q, W q) ∈ List.zip qs (qs.map W) := by
  induction qs with
  | nil => simp at hq
  | cons a qs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (ih hq)

/-- **The final level**: the code relations and the groups' escapes within `εmax`. -/
structure FinalOK (P : LevelCode) (t : ℕ) (εmax : ENNReal) : Prop where
  hℓκ : P.ℓ ≤ 2 ^ P.κ
  hA : 1 ≤ P.A
  eQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P t ≤ εmax
  eQ1 : eQuery P t < 1
  eT : eTail ≤ εmax

/-! ## Doom or a static condition -/

open Classical in
/-- **Doom or a static condition**: a specification whose follower's allowance is `0`, run from
its precondition or from a condition `X` of the history that every extension keeps, returns in
its postcondition or in `X`. In `X` nothing is at stake: the potential is `0`. -/
noncomputable def orInvSpec {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L : ENNReal} (S : Spec p Pre Post εmax L 0)
    (X : List Ev → Prop) (hX : ∀ h l, X h → X (h ++ l)) :
    Spec p (fun h ↦ Pre h ∨ X h) (fun a h ↦ Post a h ∨ X h) εmax L 0 where
  D h₀ l := X h₀ ∨ S.D h₀ l
  V h₀ l := if X h₀ then 0 else S.V h₀ l
  le_one h₀ l := by split_ifs; exacts [zero_le_one, S.le_one h₀ l]
  start_D h₀ hp := by
    by_cases hx : X h₀
    · exact Or.inl hx
    · exact Or.inr (S.start_D h₀ (hp.resolve_right hx))
  start_V h₀ hp := by
    split_ifs with hx
    · exact zero_le
    · exact S.start_V h₀ (hp.resolve_right hx)
  read x hl ha hD := hD.imp id (S.read x hl ha)
  grind hl ha hD := hD.imp id (S.grind hl ha)
  commit word hl ha hw hD := hD.imp id (S.commit word hl ha hw)
  sample {h₀ l k} hl ha := by
    by_cases hx : X h₀
    · simp [hx]
    · simp only [hx, ↓reduceIte]; exact S.sample hl ha
  query {h₀ l i ps k rows} hl ha hans := by
    by_cases hx : X h₀
    · simp [hx]
    · simp only [hx, ↓reduceIte]; exact S.query hl ha hans
  moveEnd hl ha hm hD := by
    rw [not_or] at hD
    simp only [hD.1, ↓reduceIte]
    exact S.moveEnd hl ha hm hD.2
  retEnd hl ha hD := by
    rw [not_or] at hD
    simp only [hD.1, ↓reduceIte]
    exact S.retEnd hl ha hD.2
  retDoom _ _ _ := by simp
  post hl ha hD := hD.elim (fun hx ↦ Or.inr (hX _ _ hx)) fun hd ↦ Or.inl (S.post hl ha hd)
  bound {h₀ l} hl hne hm hD := by
    by_cases hx : X h₀
    · simp [hx]
    · simp only [hx, ↓reduceIte]; exact S.bound hl hne hm (hD.resolve_left hx)

/-! ## The final polynomial's descent -/

/-- **The final level accepts well**: the final polynomial does not satisfy the level's
predicate after its rounds, at the commitments `cs`. With the predicate "the descent is bad", the
descent of the final polynomial is good. -/
def FinGood (i : ℕ) (P : LevelCode) (B : List (ℕ × ℕ × Word) → TPred) (rounds : List FoldRound)
    (folded : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  i < cs.length ∧ rounds.length = P.ℓ ∧ ¬ roundPred i P B rounds cs 0 fun _ ↦ polyOf folded

theorem finGood_append {i : ℕ} {P : LevelCode} {B : List (ℕ × ℕ × Word) → TPred}
    (hB : PredStable i B) (rounds : List FoldRound) (folded : List E) :
    ∀ (l cs : List (ℕ × ℕ × Word)), FinGood i P B rounds folded cs →
      FinGood i P B rounds folded (cs ++ l)
  | [], cs, h => by simpa using h
  | x :: l, cs, h => by
    rw [show cs ++ x :: l = (cs ++ [x]) ++ l by simp]
    refine finGood_append hB rounds folded l _ ⟨by simp; have := h.1; omega, h.2.1, ?_⟩
    rw [roundPred_append hB rounds cs x h.1]
    exact h.2.2

section Spec

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

open Classical in
/-- **The final level after its fold rounds**: the query group escapes within `εmax` after its
grind, each tail round within `εmax`, and the terminal check fails unless the final polynomial's
descent is good (`FinGood`). -/
noncomputable def finalTailSpec {εmax : ENNReal} (level : Whir.Level) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (hlev : level.fold = P.ℓ ∧ level.logInvRate = P.R)
    (F : FinalOK P level.queries εmax) (hB : PredStable i B) (s : WhirState)
    (rounds : List FoldRound) :
    Spec (finalTailG μ ℓ₀ w i level s rounds)
      (fun h ↦ (RoundInv μ ℓ₀ w i P pre B s rounds (commits h) ∧
        (ShapeOK i P (commits h) ∧ (commits h).length = i + 1)) ∧ rounds.length = P.ℓ)
      (fun folded h ↦ FinGood i P B rounds folded (commits h) ∧
        folded.length = 2 ^ P.κ + P.ℓ) εmax 0 0 :=
  if hmu : μ - s.alphas.length = P.κ ∧ rounds.length = P.ℓ ∧ GluedOK μ s ∧
      s.alphas.length ≤ μ then
  let I : CInv := fun cs ↦ (RoundInv μ ℓ₀ w i P pre B s rounds cs ∧
    (ShapeOK i P cs ∧ cs.length = i + 1)) ∧ rounds.length = P.ℓ
  let res := fun folded : List E ↦ folded.take (2 ^ (μ - s.alphas.length))
  let X := fun (folded : List E) (h : List Ev) ↦ FinGood i P B rounds folded (commits h)
  have hX : ∀ folded h l, X folded h → X folded (h ++ l) := fun folded h l hx ↦ by
    simp only [X, commits_append]
    exact finGood_append hB rounds folded _ _ hx
  (readNInv I (T := 0) zero_le (2 ^ (μ - s.alphas.length) + level.fold)).bind' fun folded ↦
  if hfl : folded.length = 2 ^ (μ - s.alphas.length) + level.fold then
  (grindInv (fun cs ↦ folded.length = 2 ^ (μ - s.alphas.length) + level.fold ∧ I cs)
    (b := Whir.queryGrindingBits) (by decide) (T := eQuery P level.queries + 0)
    (by simpa using F.eQ)).bind' fun _ ↦
  (finalQueriesSpec (Pre := fun h ↦ folded.length = 2 ^ (μ - s.alphas.length) + level.fold ∧
      I (commits h))
    (fun cs ↦ TailInv (runW w ℓ₀ s) (res folded) [] (μ - s.alphas.length) s.claim ∨
      FinGood i P B rounds folded cs)
    i (μ - s.alphas.length + level.logInvRate) level.queries _ F.eQ1 fun h₀ hp ↦ by
      obtain ⟨hfl, ⟨hR, ⟨W, hW, hWl⟩, hlen⟩, hr⟩ := hp
      have hκ := hmu.1
      have hres : (res folded).length = 2 ^ (([] : List E).length + (μ - s.alphas.length)) := by
        simp only [res, List.length_take, hfl, List.length_nil, zero_add]; omega
      have hma : IsMultiaffine (([] : List E).length + (μ - s.alphas.length)) (runW w ℓ₀ s) := by
        simpa using isMultiaffine_runW hw hℓ₀ s hmu.2.2.2 hmu.2.2.1
      set C : Fin P.n → E := fun v ↦ foldsA P.dom rounds (laneO i (commits h₀) P.n) 0 v
      have hviol : TViol P.κ P.dom (fun _ : Fin 0 → Bool ↦ C) (runW w ℓ₀ s) s.claim
          (P.thr P.ℓ) P.deg (roundPred i P B rounds (commits h₀) 0) := by
        have h5 := hR.2.2.2.2
        rw [tviol_rowsOf_congr (B := roundPred i P B rounds (commits h₀))
          (show P.ℓ - rounds.length = 0 by omega), hr] at h5
        have hrow : rowsOf 0 (foldsA P.dom rounds (laneO i (commits h₀) P.n)) =
            fun _ : Fin 0 → Bool ↦ C := by
          funext u v
          simp [rowsOf, C, bitsToNat]
        rwa [hrow] at h5
      obtain ⟨S, hScard, hSq⟩ := final_agree P F.hA F.hℓκ C (runW w ℓ₀ s) s.claim folded
        (by rw [hfl, hκ, hlev.1]) hviol
      have hdepth : 1 ≤ P.κ + P.R := by have := P.hR; omega
      have hW' : (commits h₀)[i]? = some (P.κ + P.R, wdOf i P.ℓ, W) := hW
      rw [hκ, hlev.2]
      refine (escRet_firstQueries_le (fun cs ↦ TailInv (runW w ℓ₀ s) (res folded) [] P.κ s.claim ∨
          FinGood i P B rounds folded cs)
        i (P.κ + P.R) level.queries hdepth (by have := P.h64; omega) h₀ hW' _
        (fun j ↦ ∃ h : j < P.n, (⟨j, h⟩ : Fin P.n) ∈ S) fun qs hqs _ hch hT q hq ↦ ?_).trans ?_
      · obtain ⟨hT1, hT2⟩ := not_or.mp hT
        have hbad : roundPred i P B rounds (commits h₀) 0 fun _ ↦ polyOf folded := by
          by_contra hn
          exact hT2 ⟨by omega, hr, hn⟩
        refine ⟨hqs q hq, hSq ?_ hbad ⟨q, hqs q hq⟩ ?_⟩
        · by_contra hne
          refine hT1 ⟨by rw [← hκ]; exact hres, by rw [← hκ]; exact hma, ?_⟩
          rw [claimSum_msg0]
          intro heq
          apply hne
          rw [← heq]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [List.nil_append, tailMsg, foldsN, List.foldl_nil, resO, res, hκ]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (bitsToNat_lt u)]
        · have hrow := (List.all_eq_true.mp hch) (q, W q) (mem_zip_map_self W hq)
          have hlanes : (lanesOf i (W q)).length = 2 ^ rounds.length := by
            rw [hr]; exact length_lanesOf _ (hWl q)
          simp only [decide_eq_true_eq] at hrow
          rw [foldRow_eq _ rounds _ hlanes, novelEval_eq P.κ_lt folded (by
            have := F.hℓκ; rw [hfl, hκ, hlev.1, pow_succ]; omega)] at hrow
          show (polyOf folded).eval (ofK (K.ofBits q)) = C ⟨q, hqs q hq⟩
          rw [← hrow]
          simp only [C, foldsA, laneO, wordOf_eq hW']
          rfl
      · rw [eQuery, Nat.cast_pow, Nat.cast_ofNat]
        gcongr
        have : (univ.filter fun j : Fin (2 ^ (P.κ + P.R)) ↦
            ∃ h : (j : ℕ) < P.n, (⟨j, h⟩ : Fin P.n) ∈ S).card ≤ P.A - 1 := by
          refine le_trans (card_le_card fun j hj ↦ ?_) (by omega : S.card ≤ P.A - 1)
          obtain ⟨-, h, hjS⟩ := mem_filter.mp hj
          exact hjS
        exact_mod_cast this).bind' fun _ ↦
  (orInvSpec (tailSpec (runW w ℓ₀ s) (res folded) F.eT (μ - s.alphas.length) [] s.claim)
    (X folded) (hX folded)).bind' fun x ↦
  (Spec.require (Post := fun _ h ↦ X folded h) fun _ hp hc ↦ by
    rcases hp with hp | hp
    · rw [terminal_weight w ℓ₀ s (fun g hg ↦ (hmu.2.2.1 g hg).1)] at hc
      exact absurd (by simpa using hc) (tailDone_ne _ _ hp)
    · exact hp).bind' fun _ ↦
  (Spec.ret (Post := fun f h ↦ FinGood i P B rounds f (commits h) ∧
      f.length = 2 ^ P.κ + P.ℓ) folded).mono (fun _ hp ↦ ⟨hp, by rw [hfl, hmu.1, hlev.1]⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hfl hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun h hp ↦ hmu ⟨by
      obtain ⟨⟨⟨hlen, -, hκ, -⟩, -⟩, hr⟩ := hp
      omega, hp.2, hp.1.1.2.2.2.1, by
      obtain ⟨⟨⟨hlen, -, hκ, -⟩, -⟩, hr⟩ := hp
      omega⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Spec

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Start.lean
section

/-!
# The starting relation

The opening's input (`verify_whir(log_n, log_inv_rate, target, root, evaluate_basis)`,
`crates/verifier/src/whir.rs` at leanVM `40f877dc`) is the
level-0 commitment `W₀`, a weight function `w` (the batched `evaluate_basis`, a function of a point
of the stack's cube, bit `0` first) and a target `t`. Its relation, in the terms of
`LeanVM.Protocol.EndToEnd.Candidates`: **every candidate `q` of `W₀` at the Johnson threshold
violates the claim**, `¬ StackClaim.Holds μ (w, t) q`, i.e. `Σ_j w(j) q_j ≠ t`.

The verifier's sumcheck runs in the order (lanes, message bits): the first `ℓ₀ = 6` variables are
the lanes, which are the stack's six high bits, and its weight at a point `p` is
`w(p[6:] ++ p[:6])` (`runW` of the initial state, the terminal check's rotated point).

* `rowsOf_laneO_zero`: the level-0 lane oracle is the candidates' lane word (`laneWord`, leaf
  words reversed) with lanes indexed by their bits.
* `claimSum_encStack`: the running claim of the encoding of a stack `q` is `Σ_j w(j) q_j`: the
  rotation exactly undoes the stack/lane relayout `f(u, x) = q(x, u)`.
* `exists_candidate_of_tuple`: a member of level 0's list, at its degree `2^κ − 1 + 6` and a
  threshold above it, is over `K`, and its low parts are the blocks of a candidate (its high
  parts `P div W_κ` the candidate's `H`); `candidates_ncard_le`: conversely each candidate has a
  list member with its blocks as low parts, so there are at most as many candidates as members.
* `levelPre_zero`: **the starting doom** `LevelPre` of level `0` from the candidates' violation:
  the claims weigh only the low parts.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset Polynomial

@[expose] public section

theorem bitsToNat_append {m n : ℕ} (x : Fin m → Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.append x u) = bitsToNat x + 2 ^ m * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd,
    Fin.val_natAdd, pow_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem boolPoint_bitsToNat {n : ℕ} (p : Fin n → Bool) : boolPoint n (bitsToNat p) = bitsL p := by
  refine List.ext_getElem (by simp [boolPoint]) fun i h₁ h₂ ↦ ?_
  simp only [boolPoint, List.getElem_map, List.getElem_range, bitsL, List.getElem_ofFn, bitE]
  have := testBit_bitsToNat p ⟨i, by simpa [boolPoint] using h₁⟩
  simp only at this
  rw [this]

/-- A sum over `2^(κ+m)` indices is a sum over the low `κ` and the high `m` bits. -/
theorem sum_split (κ m : ℕ) (f : ℕ → E) :
    ∑ j : Fin (2 ^ (κ + m)), f j =
      ∑ u : Fin m → Bool, ∑ x : Fin κ → Bool, f (bitsToNat x + 2 ^ κ * bitsToNat u) := by
  rw [← Equiv.sum_comp (bitsEquiv (κ + m)), ← (splitEquiv κ m).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp [bitsEquiv_val, splitEquiv, bitsToNat_append]

/-! ## The level-0 oracle -/

theorem getD_map_ofK (l : List K) (j : ℕ) : (l.map ofK).getD j 0 = ofK (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

/-- **The level-0 lane oracle** is the candidates' lane word. -/
theorem rowsOf_laneO_zero (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) :
    rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))) =
      fun u ↦ laneWord μ R (wordOf cs 0) (bitsEquiv laneBits u) := by
  funext u v
  simp only [rowsOf, laneO, lanesOf, ↓reduceIte]
  rw [getD_map_ofK]
  simp [laneWord, laneOf, bitsEquiv_val]

/-- **The running claim of a stack's encoding** is the stack claim: the verifier's rotated
weight undoes the relayout `f(u, x) = q(x, u)`. -/
theorem claimSum_encStack {μ : ℕ} (hμ : laneBits ≤ μ) (w : List E → E) (q : Column μ) :
    claimSum (fun r ↦ w (rotL laneBits r)) (fun u ↦ blockOf q (bitsEquiv laneBits u)) =
      ∑ j : Fin (2 ^ μ), w (boolPoint μ j) * ofK (q.values.getD j 0) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, μ = κ + laneBits := ⟨μ - laneBits, by omega⟩
  rw [sum_split κ laneBits (fun j ↦ w (boolPoint (κ + laneBits) j) * ofK (q.values.getD j 0)),
    claimSum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hrot : rotL laneBits (bitsL u ++ bitsL x) = bitsL x ++ bitsL u := by
    simp [rotL, List.drop_left' (length_bitsL u), List.take_left' (length_bitsL u)]
  rw [hrot, ← bitsL_append, ← boolPoint_bitsToNat, bitsToNat_append]
  simp [EndToEnd.blockOf, bitsEquiv_val]

/-! ## Tuples and candidates -/

/-- `W_κ` over `K` is monic. -/
theorem vanishing_monic (κ : ℕ) : (vanishing κ).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

/-- A polynomial over `K`, lifted, evaluates at a point of `K` to the lift of its value. -/
theorem eval_map_ofK (p : K[X]) (x : K) :
    (p.map (algebraMap K E)).eval (ofK x) = ofK (p.eval x) := by
  rw [eval_map, show ofK x = algebraMap K E x from rfl, eval₂_hom]
  rfl

/-- The level-0 lanes as polynomials over `E` at a column: the committed word's value. -/
theorem eval_of_mem_agreeT {μ R : ℕ} (h : μ - laneBits + R ≤ 64) (cs : List (ℕ × ℕ × Word))
    {U : (Fin laneBits → Bool) → E[X]} {v : Fin (2 ^ (μ - laneBits + R))}
    (hv : v ∈ agreeT (domain (μ - laneBits) R h) U
      (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))) (u : Fin laneBits → Bool) :
    (U u).eval (ofK (K.ofBits v)) = laneOf (wordOf cs 0) (bitsEquiv laneBits u) v := by
  rw [mem_agreeT] at hv
  have := hv u
  rw [rowsOf_laneO_zero] at this
  exact this

/-- **The candidate of a close tuple.** A tuple of degree at most `2^κ − 1 + 6` agreeing with the
level-0 word on at least `A` columns, `A` above the degree, has the blocks of a candidate as its
low parts: it is over `K`, its low part `P mod W_κ` a `K`-message and its high part `P div W_κ`
of degree below `6`. -/
theorem exists_candidate_of_tuple {μ R A : ℕ} (hμ : laneBits ≤ μ) (h : μ - laneBits + R ≤ 64)
    (hA : 2 ^ (μ - laneBits) - 1 + laneBits < A) (cs : List (ℕ × ℕ × Word))
    (U : (Fin laneBits → Bool) → E[X]) (hU : DegLE (2 ^ (μ - laneBits) - 1 + laneBits) U)
    (hag : A ≤ (agreeT (domain (μ - laneBits) R h) U
      (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))).card) :
    ∃ q ∈ Candidates μ R A (wordOf cs 0), ∀ u, lowMsg (μ - laneBits) (U u) =
      blockOf q (bitsEquiv laneBits u) := by
  classical
  set κ := μ - laneBits with hκdef
  have hκ : κ ≤ 64 := by omega
  have hφ : ∀ a : K, algebraMap K E a = ofK a := fun _ ↦ rfl
  set S := agreeT (domain κ R h) U (rowsOf laneBits (laneO 0 cs (2 ^ (κ + R))))
  -- Each lane is over `K`.
  have hK : ∀ u, ∃ P₀ : K[X], U u = P₀.map (algebraMap K E) := fun u ↦ by
    refine exists_map_of_isInK (hU u) (S.image fun v : Fin (2 ^ (κ + R)) ↦ K.ofBits v) ?_ fun x hx ↦ ?_
    · rw [Finset.card_image_of_injOn fun a _ b _ hab ↦
        (domain κ R h).injective (congrArg ofK hab)]
      omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_of_mem_agreeT h cs hv u, laneOf, isInK_iff]
      exact ⟨_, rfl⟩
  choose P₀ hP₀ using hK
  have hdeg₀ : ∀ u, (P₀ u).natDegree ≤ 2 ^ κ - 1 + laneBits := fun u ↦ by
    have := hU u
    rwa [hP₀, natDegree_map_eq_of_injective (algebraMap K E).injective] at this
  -- The low parts are `K`-messages.
  have hlow : ∀ u, msgPoly κ (lowMsg κ (U u)) = (P₀ u %ₘ vanishing κ).map (algebraMap K E) := by
    intro u
    rw [msgPoly_lowMsg hκ, hP₀, Polynomial.map_modByMonic _ (vanishing_monic κ)]
    rfl
  have hinK : ∀ u x, IsInK (lowMsg κ (U u) x) := fun u ↦
    isInK_of_agree h (lowMsg κ (U u)) Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (by omega))
      fun v _ ↦ by
        rw [enc_eq_evalOnPoints h, ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk, hlow,
          isInK_iff]
        refine ⟨(P₀ u %ₘ vanishing κ).eval (K.ofBits v), ?_⟩
        simp only [domain, Function.Embedding.coeFn_mk]
        exact eval_map_ofK _ _
  let a : Fin (2 ^ laneBits) → (Fin κ → Bool) → K :=
    fun u x ↦ (lowMsg κ (U ((bitsEquiv laneBits).symm u)) x).limb 0
  have hga : ∀ u, lowMsg κ (U u) = fun x ↦ ofK (a (bitsEquiv laneBits u) x) := fun u ↦
    funext fun x ↦ by
      obtain ⟨c, hc⟩ := (isInK_iff _).mp (hinK u x)
      simp [a, hc]
  have hblock : ∀ u, blockOf (stackOf hμ a) (bitsEquiv laneBits u) = lowMsg κ (U u) := fun u ↦ by
    rw [blockOf_stackOf, hga]
  refine ⟨stackOf hμ a, ⟨S, hag, fun u ↦ P₀ ((bitsEquiv laneBits).symm u) /ₘ vanishing κ,
    fun u ↦ ?_, fun v hv u ↦ ?_⟩, fun u ↦ (hblock u).symm⟩
  · -- The high part has degree below `6`.
    refine (degree_le_natDegree).trans_lt ?_
    rw [natDegree_divByMonic _ (vanishing_monic κ), natDegree_vanishing]
    have := hdeg₀ ((bitsEquiv laneBits).symm u)
    have h1 := Nat.one_le_two_pow (n := κ)
    have h6 : laneBits = 6 := rfl
    exact_mod_cast (show (P₀ ((bitsEquiv laneBits).symm u)).natDegree - 2 ^ κ < laneBits by omega)
  · set u' := (bitsEquiv laneBits).symm u with hu'
    have hv' := eval_of_mem_agreeT h cs hv u'
    rw [Equiv.apply_symm_apply] at hv'
    have hb : blockOf (stackOf hμ a) u = lowMsg κ (U u') := by
      rw [← hblock u', Equiv.apply_symm_apply]
    rw [laneValue, hb, ← hv', enc_eq_evalOnPoints h]
    simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk, domain,
      Function.Embedding.coeFn_mk]
    rw [hlow, hP₀ u', eval_map_ofK, eval_map_ofK, ← eval_vanishing, ← eval_mul, ← ofK_add,
      ← eval_add]
    exact (congrArg (fun p ↦ ofK (eval (K.ofBits (v : ℕ)) p))
      (modByMonic_add_div (P₀ u') (vanishing κ))).symm

/-- The level-0 tuple of a stack with high parts `H`: lane `u` is the message polynomial of
block `⟨u⟩` plus `W_κ·H_⟨u⟩`. -/
noncomputable def stackTuple {μ : ℕ} (q : Column μ) (H : Fin (2 ^ laneBits) → K[X]) :
    (Fin laneBits → Bool) → E[X] :=
  fun u ↦ msgPoly (μ - laneBits) (blockOf q (bitsEquiv laneBits u)) +
    vanE (μ - laneBits) * (H (bitsEquiv laneBits u)).map (algebraMap K E)

/-- The low parts of a stack's tuple are its blocks. -/
theorem lowMsg_stackTuple {μ : ℕ} (hκ : μ - laneBits ≤ 64) (q : Column μ)
    (H : Fin (2 ^ laneBits) → K[X]) (u : Fin laneBits → Bool) :
    lowMsg (μ - laneBits) (stackTuple q H u) = blockOf q (bitsEquiv laneBits u) :=
  lowMsg_msgPoly_add hκ _ _

/-- The tuple of a candidate lies in the level-0 list at degree `2^κ − 1 + 6`. -/
theorem stackTuple_mem {μ R A : ℕ} (h : μ - laneBits + R ≤ 64)
    (cs : List (ℕ × ℕ × Word)) {q : Column μ} {S : Finset (Fin (2 ^ (μ - laneBits + R)))}
    (hS : A ≤ S.card) {H : Fin (2 ^ laneBits) → K[X]} (hH : ∀ u, (H u).degree < laneBits)
    (hagree : ∀ v ∈ S, ∀ u, laneOf (wordOf cs 0) u v = laneValue μ R q (H u) u v) :
    stackTuple q H ∈ tlist (domain (μ - laneBits) R h)
      (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R)))) A
        (2 ^ (μ - laneBits) - 1 + laneBits) := by
  have hκ : μ - laneBits ≤ 64 := by omega
  have hφ : ∀ a : K, algebraMap K E a = ofK a := fun _ ↦ rfl
  rw [mem_tlist]
  refine ⟨fun u ↦ ?_, hS.trans (card_le_card fun v hv ↦ ?_)⟩
  · have h1 := Nat.one_le_two_pow (n := μ - laneBits)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have := natDegree_msgPoly_lt hκ (blockOf q (bitsEquiv laneBits u))
      by_cases h0 : msgPoly (μ - laneBits) (blockOf q (bitsEquiv laneBits u)) = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have := (natDegree_lt_iff_degree_lt h0).mpr (by exact_mod_cast this)
        omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_vanE, natDegree_map_eq_of_injective (algebraMap K E).injective]
      have hd := hH (bitsEquiv laneBits u)
      have : (H (bitsEquiv laneBits u)).natDegree < laneBits := by
        by_cases h0 : H (bitsEquiv laneBits u) = 0
        · rw [h0, natDegree_zero]; decide
        · exact (natDegree_lt_iff_degree_lt h0).mpr hd
      omega
  · rw [mem_agreeT]
    intro u
    rw [rowsOf_laneO_zero]
    show _ = laneOf (wordOf cs 0) (bitsEquiv laneBits u) v
    rw [hagree v hv, laneValue, stackTuple, eval_add, eval_mul, enc_eq_evalOnPoints h]
    simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk, domain,
      Function.Embedding.coeFn_mk, vanE]
    rw [eval_map_ofK, eval_map_ofK, eval_vanishing, ofK_mul]

/-- **The candidates are finite**, at most as many as the level-0 list at degree
`2^κ − 1 + 6`. -/
theorem candidates_ncard_le {μ R A : ℕ} (hμ : laneBits ≤ μ) (h : μ - laneBits + R ≤ 64)
    (cs : List (ℕ × ℕ × Word)) :
    (Candidates μ R A (wordOf cs 0)).Finite ∧ (Candidates μ R A (wordOf cs 0)).ncard ≤
      (tlist (domain (μ - laneBits) R h) (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))
        A (2 ^ (μ - laneBits) - 1 + laneBits)).card := by
  classical
  have hκ : μ - laneBits ≤ 64 := by omega
  set L := tlist (domain (μ - laneBits) R h) (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))
    A (2 ^ (μ - laneBits) - 1 + laneBits)
  let f : Column μ → (Fin laneBits → Bool) → E[X] := fun q ↦
    if hq : q ∈ Candidates μ R A (wordOf cs 0) then stackTuple q hq.choose_spec.2.choose else 0
  have hf : ∀ q ∈ Candidates μ R A (wordOf cs 0), f q ∈ L ∧
      ∀ u, lowMsg (μ - laneBits) (f q u) = blockOf q (bitsEquiv laneBits u) := by
    intro q hq
    simp only [f, hq, dite_true]
    obtain ⟨hS, hHq⟩ := hq.choose_spec
    exact ⟨stackTuple_mem h cs hS hHq.choose_spec.1 hHq.choose_spec.2,
      lowMsg_stackTuple hκ q _⟩
  have hinj : Set.InjOn f (Candidates μ R A (wordOf cs 0)) := by
    intro q hq q' hq' hqq
    refine eq_of_blockOf_eq hμ fun u ↦ ?_
    have := congrArg (fun U ↦ lowMsg (μ - laneBits) (U ((bitsEquiv laneBits).symm u))) hqq
    simp only [(hf q hq).2, (hf q' hq').2, Equiv.apply_symm_apply] at this
    exact this
  have hsub : f '' Candidates μ R A (wordOf cs 0) ⊆ ↑L := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hf q hq).1
  have hfin : (Candidates μ R A (wordOf cs 0)).Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)

/-! ## The starting doom -/

/-- **Level 0's predicate**, from a predicate `Bad` on stacks: every stack whose blocks are the
tuple's low parts is bad. -/
def lvl0Pred (μ : ℕ) (Bad : Column μ → Prop) : List (ℕ × ℕ × Word) → TPred :=
  fun _ m U ↦ ∀ h : m = laneBits, ∀ q : Column μ,
    (∀ u, lowMsg (μ - laneBits) ((h ▸ U) u) = blockOf q (bitsEquiv laneBits u)) → Bad q

theorem predStable_lvl0Pred (μ : ℕ) (Bad : Column μ → Prop) : PredStable 0 (lvl0Pred μ Bad) :=
  fun _ _ _ ↦ rfl

/-- **The starting doom**: from the bad candidates' violation, `LevelPre` of level `0` for the
initial state with level 0's predicate. -/
theorem levelPre_zero {μ R : ℕ} (P₀ : LevelCode) (hκ : P₀.κ = μ - laneBits) (hR : P₀.R = R)
    (hℓ : P₀.ℓ = laneBits) (hμ : laneBits ≤ μ) (hthr : P₀.deg < P₀.thr 0) (w : List E → E)
    (t : E) (Bad : Column μ → Prop) (cs : List (ℕ × ℕ × Word)) (hS : ShapeOK 0 P₀ cs)
    (hlen : cs.length = 1)
    (hcand : ∀ q ∈ Candidates μ R (P₀.thr 0) (wordOf cs 0), Bad q →
      ¬ StackClaim.Holds μ (w, t) q) :
    LevelPre μ laneBits w 0 P₀ 0 (lvl0Pred μ Bad) ⟨t, [], []⟩ cs := by
  refine ⟨⟨rfl, Nat.zero_le _, by omega, fun _ hc ↦ by simp at hc, ?_⟩, hS, hlen⟩
  obtain ⟨κ, R', ℓ, A, h64, hR1⟩ := P₀
  dsimp only at hκ hR hℓ hthr hcand ⊢
  subst hκ hR hℓ
  simp only [List.length_nil, Nat.sub_zero, foldsA_nil]
  intro U hU hag hB heq
  obtain ⟨q, hq, hUq⟩ := exists_candidate_of_tuple hμ h64 hthr cs U hU hag
  apply hcand q hq (hB rfl q hUq)
  have hrun : runW w laneBits ⟨t, [], []⟩ = fun r ↦ w (rotL laneBits r) := by
    funext r
    rw [runW_eq]
    simp
  have hU' : (fun u ↦ lowMsg (μ - laneBits) (U u)) = fun u ↦ blockOf q (bitsEquiv laneBits u) :=
    funext hUq
  rw [tclaim, hrun, hU'] at heq
  rw [StackClaim.Holds, ← claimSum_encStack hμ w q]
  exact heq

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Spec.lean
section

/-!
# The specification of the WHIR opening

For the ladder of levels `config = derive_config(μ, R)` (`LeanVM.Parameters.Whir.ladder`) and a
code per level (`codes i`: message variables `κ_i` after its folds, rate, folds, last threshold):

* `LadderOK μ codes εmax i levels`: the levels match the codes, and each level's groups escape
  within `εmax` after their grinds (`MidOK`, `FinalOK`); with `RoundBounds` for the fold rounds.
* `levelsSpec`: the levels from `LevelPre` of the first, never returning in doom.
* `whirSpec`: **`verifyWhir μ R t w` from `WhirPre`**: the level-0 commitment is the history's
  only one, of level 0's shape, and every candidate of its word at level 0's threshold violates
  `(w, t)`, for `w` multiaffine.
* `stackedSpec`: **`verifyStackedOpening μ R claims` from `StackedPre`** (every candidate
  violates one of the claims), with the batching challenge's escape
  `eBatch J L₀ = (J − 1)·L₀/|E|` as lead, `L₀` a bound on the candidates.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

@[expose] public section

/-! ## The ladder -/

/-- **The ladder's hypotheses** from level `i`. -/
def LadderOK (codes : ℕ → LevelCode) (εmax : ENNReal) : ℕ → List Whir.Level → Prop
  | _, [] => True
  | i, [level] => level.fold = (codes i).ℓ ∧ level.logInvRate = (codes i).R ∧
      FinalOK (codes i) level.queries εmax
  | i, level :: next :: rest => level.fold = (codes i).ℓ ∧ level.logInvRate = (codes i).R ∧
      MidOK (codes i) (codes (i + 1)) level.queries εmax ∧ LadderOK codes εmax (i + 1) (next :: rest)

theorem LadderOK.head {codes : ℕ → LevelCode} {εmax : ENNReal} {i : ℕ} {level : Whir.Level}
    {rest : List Whir.Level} (h : LadderOK codes εmax i (level :: rest)) :
    level.fold = (codes i).ℓ ∧ level.logInvRate = (codes i).R := by
  cases rest with
  | nil => exact ⟨h.1, h.2.1⟩
  | cons next rest => exact ⟨h.1, h.2.1⟩

variable {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

/-! ## The ghost levels -/

/-- **A WHIR trace**: each level's fold rounds and high part, then the last level's rounds and the
final polynomial's coefficients. It is what the agreement-set extractor descends through. -/
inductive WhirTrace where
  | final (rounds : List FoldRound) (folded : List E)
  | mid (rounds : List FoldRound) (high : List E) (rest : WhirTrace)

/-- **The levels, returning their trace**: `whirLevels` with the same events. -/
def whirLevelsG (logN laneFolds : ℕ) (eb : List E → E) :
    ℕ → List Whir.Level → WhirState → VerifierProgram WhirTrace
  | _, [], _ => VerifierProgram.fail
  | index, [level], s => foldRounds level.fold s >>= fun r ↦
      finalTailG logN laneFolds eb index level r.1 r.2 >>= fun folded ↦
        VerifierProgram.ret (.final r.2 folded)
  | index, level :: next :: rest, s => foldRounds level.fold s >>= fun r ↦
      midTailC logN index level next (fun high s' ↦
        whirLevelsG logN laneFolds eb (index + 1) (next :: rest) s' >>= fun tr ↦
          VerifierProgram.ret (.mid r.2 high tr)) r.1 r.2

theorem midTailC_bind {α β : Type} (logN index : ℕ) (level next : Whir.Level)
    (k : List E → WhirState → VerifierProgram α) (g : α → VerifierProgram β) (s : WhirState)
    (rounds : List FoldRound) :
    (midTailC logN index level next k s rounds).bind g =
      midTailC logN index level next (fun high s' ↦ (k high s').bind g) s rounds := by
  simp only [midTailC, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]

/-- The ghost levels, their trace dropped, are the levels. -/
theorem whirLevelsG_unit (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      (whirLevelsG logN laneFolds eb index levels s).bind (fun _ ↦ VerifierProgram.ret ()) =
        whirLevels logN laneFolds eb index levels s
  | index, [], s => by simp [whirLevelsG, whirLevels, VerifierProgram.bind]
  | index, [level], s => by
    rw [whirLevels_final]
    simp only [whirLevelsG, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind]
    refine congrArg (VerifierProgram.bind (foldRounds level.fold s)) (funext fun r ↦ ?_)
    rw [← finalTailG_unit, VerifierProgram.bind_eq]
  | index, level :: next :: rest, s => by
    rw [whirLevels_mid]
    simp only [whirLevelsG, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
    refine congrArg (VerifierProgram.bind (foldRounds level.fold s)) (funext fun r ↦ ?_)
    rw [midTailC_bind, midTail]
    refine congrArg (fun k ↦ midTailC logN index level next k r.1 r.2) (funext fun high ↦
      funext fun s' ↦ ?_)
    simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
    exact whirLevelsG_unit logN laneFolds eb (index + 1) (next :: rest) s'

/-- **A trace is good** from level `i` with predicate `B`: through each level's rounds and high
part, the final polynomial's descent is good (`FinGood`); the high parts and the final polynomial
have their levels' lengths. -/
def traceGood (codes : ℕ → LevelCode) :
    ℕ → (List (ℕ × ℕ × Word) → TPred) → WhirTrace → List (ℕ × ℕ × Word) → Prop
  | i, B, .final rounds folded, cs => FinGood i (codes i) B rounds folded cs ∧
      folded.length = 2 ^ (codes i).κ + (codes i).ℓ
  | i, B, .mid rounds high rest, cs => ∃ h : (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ,
      rounds.length = (codes i).ℓ ∧ high.length = (codes i).ℓ ∧
        traceGood codes (i + 1) (nextPred i (codes i) (codes (i + 1)) h B rounds high) rest cs

/-- **The levels' specification**: from level `i`'s doom with a stable predicate `B`, every
group escapes within `εmax` after its grind, and an accepting return has a good trace. -/
noncomputable def levelsSpec (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ)
    (RB : ∀ j, RoundBounds (codes j) εmax) :
    (levels : List Whir.Level) → (i pre : ℕ) → LadderOK codes εmax i levels →
      (B : List (ℕ × ℕ × Word) → TPred) → PredStable i B → (s : WhirState) →
      Spec (whirLevelsG μ ℓ₀ w i levels s)
        (fun h ↦ LevelPre μ ℓ₀ w i (codes i) pre B s (commits h))
        (fun tr h ↦ traceGood codes i B tr (commits h)) εmax 0 0
  | [], i, pre, _, B, _, s =>
    (Spec.fail (Pre := fun h ↦ LevelPre μ ℓ₀ w i (codes i) pre B s (commits h))
      (Post := fun tr h ↦ traceGood codes i B tr (commits h))).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl
  | [level], i, pre, hA, B, hB, s =>
    ((foldRoundsSpec μ ℓ₀ w i (codes i) pre B
        (fun cs ↦ ShapeOK i (codes i) cs ∧ cs.length = i + 1) hw hℓ₀ (RB i) level.fold s []
        (by simp [hA.1])).bind' fun r ↦
      ((finalTailSpec μ ℓ₀ w i (codes i) pre B level hw hℓ₀ ⟨hA.1, hA.2.1⟩ hA.2.2 hB r.1 r.2).mono
        (fun _ hp ↦ ⟨⟨by simpa using hp.1.1, hp.1.2⟩, by rw [hp.2, hA.1]⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun folded ↦
      Spec.ret (Post := fun tr h ↦ traceGood codes i B tr (commits h)) (.final r.2 folded)).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | level :: next :: rest, i, pre, hA, B, hB, s =>
    ((foldRoundsSpec μ ℓ₀ w i (codes i) pre B
        (fun cs ↦ ShapeOK i (codes i) cs ∧ cs.length = i + 1) hw hℓ₀ (RB i) level.fold s []
        (by simp [hA.1])).bind' fun r ↦
      if hr : r.2.length = (codes i).ℓ then
      (midTailSpec μ ℓ₀ w i (codes i) (codes (i + 1)) pre B μ level next rfl
        ⟨hA.1, hA.2.1⟩ hA.2.2.2.head hA.2.2.1 hB r.1 r.2 _
        (fun high s' ↦
          if hh : high.length = (codes i).ℓ then
          ((levelsSpec hw hℓ₀ RB (next :: rest) (i + 1) (pre + (codes i).ℓ) hA.2.2.2
            (nextPred i (codes i) (codes (i + 1)) hA.2.2.1.hκ B r.2 high)
            (predStable_nextPred hB r.2 high) s').bind' fun tr ↦
          (Spec.ret (Post := fun tr h ↦ traceGood codes i B tr (commits h))
            (.mid r.2 high tr)).mono (fun _ h ↦ ⟨hA.2.2.1.hκ, hr, hh, h⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          else Spec.dead.mono (fun _ hp ↦ hh (hp.1.trans hA.1)) (fun _ _ h ↦ h) le_rfl zero_le
            le_rfl)).mono
        (fun _ hp ↦ ⟨⟨by simpa using hp.1.1, hp.1.2⟩, hr⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hr (by rw [hp.2, hA.1])) (fun _ _ h ↦ h) le_rfl zero_le
        le_rfl).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The opening -/

/-- `verifyWhir`, returning its trace. -/
def verifyWhirG (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) :
    VerifierProgram WhirTrace :=
  liftOption (Whir.ladder logN logInvRate) >>= fun config ↦
    whirLevelsG logN ((config.head?.map (·.fold)).getD 0) evaluateBasis 0 config ⟨target, [], []⟩

theorem verifyWhirG_eq {R : ℕ} {t : E} {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder μ R = some (level :: rest)) :
    verifyWhirG μ R t w = whirLevelsG μ level.fold w 0 (level :: rest) ⟨t, [], []⟩ := by
  rw [verifyWhirG, hc]
  rfl

/-- The ghost opening, its trace dropped, is the opening. -/
theorem verifyWhirG_unit (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) :
    (verifyWhirG logN logInvRate target evaluateBasis).bind (fun _ ↦ VerifierProgram.ret ()) =
      verifyWhir logN logInvRate target evaluateBasis := by
  unfold verifyWhirG verifyWhir
  rcases Whir.ladder logN logInvRate with _ | config
  · rfl
  · simp only [Verifier.liftOption, VerifierProgram.bind_eq, VerifierProgram.ret_bind]
    exact whirLevelsG_unit _ _ _ _ _ _

/-- WHIR's starting relation, relativised to the bad stacks `Bad`: the level-0 commitment is the
history's only one, of level 0's shape, and every bad candidate of its word violates `(w, t)`. -/
def WhirPre (μ R : ℕ) (P₀ : LevelCode) (w : List E → E) (t : E) (Bad : Column μ → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ShapeOK 0 P₀ cs ∧ cs.length = 1 ∧
    ∀ q ∈ Candidates μ R (P₀.thr 0) (wordOf cs 0), Bad q → ¬ StackClaim.Holds μ (w, t) q

/-- **The specification of the WHIR opening.** From `WhirPre`, every group of challenges escapes
within `εmax` after its grind, and an accepting return has a good trace from level 0's
predicate. -/
noncomputable def whirSpec {R : ℕ} {t : E} {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder μ R = some (level :: rest)) (hℓ : level.fold = laneBits)
    (hμ : laneBits ≤ μ) (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R)
    (hthr : (codes 0).deg < (codes 0).thr 0) (hw : IsMultiaffine μ w)
    (RB : ∀ j, RoundBounds (codes j) εmax) (hA : LadderOK codes εmax 0 (level :: rest))
    (Bad : Column μ → Prop) :
    Spec (verifyWhirG μ R t w) (fun h ↦ WhirPre μ R (codes 0) w t Bad (commits h))
      (fun tr h ↦ traceGood codes 0 (lvl0Pred μ Bad) tr (commits h)) εmax 0 0 :=
  Spec.congr (by rw [verifyWhirG_eq hc, hℓ])
    ((levelsSpec (ℓ₀ := laneBits) hw hμ RB (level :: rest) 0 0 hA (lvl0Pred μ Bad)
      (predStable_lvl0Pred μ Bad) ⟨t, [], []⟩).mono
      (fun h hp ↦ levelPre_zero (codes 0) hκ₀ hR₀ (by rw [← hA.head.1, hℓ]) hμ hthr w t Bad
        (commits h) hp.1 hp.2.1 hp.2.2)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

/-! ## The stacked opening -/

/-- `dot (powersFrom acc ρ J) (l.map f)` is `Σ_t acc ρ^t f(l_t)`. -/
theorem dot_powersFrom_map {α : Type*} (ρ : E) (f : α → E) :
    ∀ (l : List α) (acc : E), dot (powersFrom acc ρ l.length) (l.map f) =
      ∑ k : Fin l.length, acc * ρ ^ (k : ℕ) * f l[k]
  | [], acc => by simp [dot, powersFrom]
  | x :: l, acc => by
    have ih := dot_powersFrom_map ρ f l (acc * ρ)
    rw [dot, List.foldl_add_eq_add_sum, zero_add] at ih ⊢
    simp only [List.length_cons, powersFrom, List.map_cons, List.zipWith_cons_cons,
      List.sum_cons, ih, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k _ ↦ by
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]; ring)

/-- `dot (powers ρ J) (l.map f)` is `Σ_t ρ^t f(l_t)`. -/
theorem dot_powers_map {α : Type*} (ρ : E) (f : α → E) (l : List α) :
    dot (powers ρ l.length) (l.map f) = ∑ k : Fin l.length, ρ ^ (k : ℕ) * f l[k] := by
  rw [powers, dot_powersFrom_map]
  simp

/-- The batched claim holds exactly when the discrepancies' power combination vanishes. -/
theorem batch_iff {J N : ℕ} (A : Fin J → Fin N → E) (g : Fin N → E) (c : Fin J → E) (ρ : E) :
    (∑ j : Fin N, (∑ k : Fin J, ρ ^ (k : ℕ) * A k j) * g j = ∑ k : Fin J, ρ ^ (k : ℕ) * c k) ↔
      ∑ k : Fin J, ((∑ j : Fin N, A k j * g j) - c k) * ρ ^ (k : ℕ) = 0 := by
  have h : ∑ k : Fin J, ((∑ j : Fin N, A k j * g j) - c k) * ρ ^ (k : ℕ) =
      (∑ j : Fin N, (∑ k : Fin J, ρ ^ (k : ℕ) * A k j) * g j) -
        ∑ k : Fin J, ρ ^ (k : ℕ) * c k := by
    calc ∑ k : Fin J, ((∑ j : Fin N, A k j * g j) - c k) * ρ ^ (k : ℕ)
        = ∑ k : Fin J, (∑ j : Fin N, A k j * g j) * ρ ^ (k : ℕ) -
            ∑ k : Fin J, c k * ρ ^ (k : ℕ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by
          refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun k _ ↦ by ring)
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h, sub_eq_zero]



/-- The batching challenge's escape: `(J − 1)·L₀ / |E|`. -/
noncomputable def eBatch (J L₀ : ℕ) : ENNReal := (((J - 1) * L₀ : ℕ) : ENNReal) / Fintype.card E

/-- The level-0 commitment is the history's only one: `2^(μ−6+R)` leaves of `2^6` words. -/
def ShapeOK₀ (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = 1 ∧ ∃ W, cs[0]? = some (μ - laneBits + R, 2 ^ laneBits, W) ∧
    WellShaped (2 ^ laneBits) W

/-- The opening's pooled relation, relativised to the bad stacks `Bad`: the level-0 commitment has
the right shape and every bad candidate at the threshold `A₀` violates at least one of the
claims. -/
def StackedPre (μ R A₀ : ℕ) (claims : List StackClaim) (Bad : Column μ → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ShapeOK₀ μ R cs ∧
    ∀ q ∈ Candidates μ R A₀ (wordOf cs 0), Bad q → ∃ c ∈ claims, ¬ StackClaim.Holds μ c q

/-- `verifyStackedOpening`, returning the opening's trace, in the normal form
`verifyStackedOpening_nf`. -/
def verifyStackedOpeningG (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    VerifierProgram WhirTrace :=
  (VerifierProgram.require (StackedOk claims)).bind fun _ ↦ VerifierProgram.sampleChallenge.bind fun c ↦
    verifyWhirG stackLog logInvRate (dot (powers c claims.length) (claims.map (·.2)))
      fun point ↦ dot (powers c claims.length) (claims.map fun cl ↦ cl.1 point)

/-- The ghost stacked opening, its trace dropped, is the stacked opening. -/
theorem verifyStackedOpeningG_unit (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    (verifyStackedOpeningG stackLog logInvRate claims).bind (fun _ ↦ VerifierProgram.ret ()) =
      verifyStackedOpening stackLog logInvRate claims := by
  rw [verifyStackedOpening_nf, verifyStackedOpeningG]
  simp only [VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦
    congrArg (VerifierProgram.bind _) (funext fun c ↦ ?_))
  exact verifyWhirG_unit _ _ _ _

/-- `ShapeOK₀` is level 0's shape. -/
theorem shapeOK_of_shapeOK₀ {μ R : ℕ} {P₀ : LevelCode} (hκ₀ : P₀.κ = μ - laneBits)
    (hR₀ : P₀.R = R) (hℓ : P₀.ℓ = laneBits) {cs : List (ℕ × ℕ × Word)} (h : ShapeOK₀ μ R cs) :
    ShapeOK 0 P₀ cs := by
  obtain ⟨-, W, hW, hWs⟩ := h
  refine ⟨W, by rw [hW, hκ₀, hR₀, wdOf, hℓ]; rfl, fun v ↦ ?_⟩
  rw [hWs v, wdOf, hℓ]
  rfl

/-- The batched weight of multiaffine claims is multiaffine. -/
theorem isMultiaffine_batched {μ : ℕ} (claims : List StackClaim)
    (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1) (ρ : E) :
    IsMultiaffine μ fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point) := by
  simp only [dot_powers_map]
  exact IsMultiaffine.sum _ _ fun k _ ↦ (hcl _ (List.getElem_mem _)).const_mul _

open Classical in
/-- **The batching step**: at most `(J − 1)·|C|` challenges `ρ` let a stack of a finite set `C`
satisfy the batched claim when every member of `C` violates one of the claims. -/
theorem card_batch_bad_le {μ : ℕ} (claims : List StackClaim) (C : Set (Column μ)) (hC : C.Finite)
    (hviol : ∀ q ∈ C, ∃ c ∈ claims, ¬ StackClaim.Holds μ c q) :
    (univ.filter fun ρ : E ↦ ∃ q ∈ C, StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
        (claims.map fun c ↦ c.1 point), dot (powers ρ claims.length) (claims.map (·.2))) q).card ≤
      C.ncard * (claims.length - 1) := by
  let d : Column μ → Fin claims.length → E := fun q k ↦
    (∑ j : Fin (2 ^ μ), claims[k].1 (boolPoint μ j) * ofK (q.values.getD j 0)) - claims[k].2
  have hhold : ∀ ρ q, StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
      (claims.map fun c ↦ c.1 point), dot (powers ρ claims.length) (claims.map (·.2))) q ↔
      ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0 := by
    intro ρ q
    simp only [StackClaim.Holds, dot_powers_map]
    exact batch_iff (fun k j ↦ claims[k].1 (boolPoint μ j)) (fun j ↦ ofK (q.values.getD j 0))
      (fun k ↦ claims[k].2) ρ
  refine (card_le_card fun ρ hρ ↦ ?_).trans ((card_filter_exists_le hC.toFinset
    (fun q ρ ↦ ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0) (N := claims.length - 1)
    fun q hq ↦ ?_).trans (by rw [Set.ncard_eq_toFinset_card C hC]))
  · simp only [mem_filter, mem_univ, true_and, Set.Finite.mem_toFinset] at hρ ⊢
    obtain ⟨q, hq, hh⟩ := hρ
    exact ⟨q, hq, (hhold ρ q).mp hh⟩
  · obtain ⟨c, hc, hnot⟩ := hviol q ((Set.Finite.mem_toFinset hC).mp hq)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact card_powerBatch_eq_zero_le (d q) ⟨⟨k, hk⟩, by simp only [d, sub_ne_zero]; exact hnot⟩

open Classical in
/-- **The specification of the stacked opening.** From `StackedPre` (every candidate at level 0's
threshold violates one of the `J ≤ 512` claims), the batching challenge escapes with probability
at most `eBatch J L₀ = (J − 1)·L₀/|E|`, `L₀` a bound on the candidates, and the opening
(`whirSpec`) follows. -/
noncomputable def stackedSpec {R : ℕ} {level : Whir.Level} {rest : List Whir.Level}
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1)
    (hc : Whir.ladder μ R = some (level :: rest)) (hℓ : level.fold = laneBits)
    (hμ : laneBits ≤ μ) (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R)
    (hthr : (codes 0).deg < (codes 0).thr 0) (RB : ∀ j, RoundBounds (codes j) εmax)
    (hA : LadderOK codes εmax 0 (level :: rest)) (L₀ : ℕ)
    (hfin : ∀ W, (Candidates μ R ((codes 0).thr 0) W).Finite)
    (hL₀ : ∀ W, (Candidates μ R ((codes 0).thr 0) W).ncard ≤ L₀) (Bad : Column μ → Prop) :
    Spec (verifyStackedOpeningG μ R claims)
      (fun h ↦ StackedPre μ R ((codes 0).thr 0) claims Bad (commits h))
      (fun tr h ↦ traceGood codes 0 (lvl0Pred μ Bad) tr (commits h)) εmax
      (eBatch claims.length L₀) 0 :=
  by
  have hℓ₀ : (codes 0).ℓ = laneBits := by rw [← hA.head.1, hℓ]
  let Pre := fun h ↦ StackedPre μ R ((codes 0).thr 0) claims Bad (commits h)
  let wρ := fun ρ : E ↦ fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point)
  let tρ := fun ρ : E ↦ dot (powers ρ claims.length) (claims.map (·.2))
  have S0 : Spec VerifierProgram.sampleChallenge Pre
      (fun ρ h ↦ WhirPre μ R (codes 0) (wρ ρ) (tρ ρ) Bad (commits h))
      εmax (eBatch claims.length L₀ + 0) 0 :=
    Spec.sampleE (eBatch claims.length L₀) fun h₀ hp ↦ by
      have hfinB : {q ∈ Candidates μ R ((codes 0).thr 0) (wordOf (commits h₀) 0) | Bad q}.Finite :=
        (hfin _).subset fun q hq ↦ hq.1
      rw [eBatch, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun ρ hρ ↦ ?_).trans
        ((card_batch_bad_le claims _ hfinB (by intro q hq; exact hp.2 q hq.1 hq.2)).trans ?_)))
      · simp only [mem_filter, mem_univ, true_and, commits_sample] at hρ ⊢
        by_contra hno
        exact hρ ⟨shapeOK_of_shapeOK₀ hκ₀ hR₀ hℓ₀ hp.1, hp.1.1,
          fun q hq hb hh ↦ hno ⟨q, ⟨hq, hb⟩, hh⟩⟩
      · rw [mul_comm]
        exact Nat.mul_le_mul_left _
          ((Set.ncard_le_ncard (by intro q hq; exact hq.1) (hfin _)).trans (hL₀ _))
  have F0 : ∀ ρ, Spec (verifyWhirG μ R (tρ ρ) (wρ ρ))
      (fun h ↦ WhirPre μ R (codes 0) (wρ ρ) (tρ ρ) Bad (commits h))
      (fun tr h ↦ traceGood codes 0 (lvl0Pred μ Bad) tr (commits h)) εmax 0 0 :=
    fun ρ ↦ whirSpec (codes := codes) hc hℓ hμ hκ₀ hR₀ hthr (isMultiaffine_batched claims hcl ρ)
      RB hA Bad
  have S1 := Spec.bind S0 F0
  have S2 : Spec (VerifierProgram.require (StackedOk claims)) Pre (fun _ ↦ Pre)
      εmax (eBatch claims.length L₀ + 0) (eBatch claims.length L₀ + 0) :=
    Spec.require fun _ hp _ ↦ hp
  have S3 := Spec.bind S2 fun _ ↦ S1
  exact S3.mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

end
end LeanVM.Protocol.Whir.Sound

end
