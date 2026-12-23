module

public import ProverAsm.Model.KeccakGkr.Callees.LayerPoint
public import ProverAsm.Model.KeccakGkr.Callees.BucketSums
public import Mathlib.Data.Finset.Powerset

/-!
# `PowerBasis::new` succeeds at a layer point

`PowerBasis::new(s)` eliminates row by row on the columns `s^b, b < 192`. Its invariants
(`Clmul.Inv`) say every column is its powers' sum at `s` and, after row `R`, bit `r < R` is set
in column `r` alone; the columns' powers also stay independent over `GF(2)` (`Indep`), a swap and
an elimination being invertible. If row `R` had no pivot, the `192 - R` columns from `R` on would
have no bit at or below `R`: two of their `2^(192 - R)` sums would agree (`enc`, the elements as
`192`-bit numbers), so a nonempty set of the columns would sum to zero, and so would a nonempty set
of powers of `s` (`pivot_isSome`). A layer point's powers are independent
(`layerPoint_powers_independent`), so the elimination finds every pivot (`layerPointsHaveBasis`).
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open Polynomial LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.FieldE (F192 F192.toE)

@[expose] public section

/-! ## Elements as numbers -/

/-- The `192`-bit number of an element's limbs. -/
def enc (x : E) : ℕ :=
  (limbsOf x 0).toNat ||| (limbsOf x 1).toNat <<< 64 ||| (limbsOf x 2).toNat <<< 128

theorem testBit_enc (x : E) (r : ℕ) : (enc x).testBit r = (decide (r < 192) && limbBit x r) := by
  have hz : ∀ k i, 64 ≤ i → (limbsOf x k).toNat.testBit i = false := fun k i hi ↦
    Nat.testBit_lt_two_pow ((BitVec.isLt _).trans_le (Nat.pow_le_pow_right (by decide) hi))
  unfold enc limbBit
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ← BitVec.testBit_toNat]
  rcases (show r < 64 ∨ (64 ≤ r ∧ r < 128) ∨ (128 ≤ r ∧ r < 192) ∨ 192 ≤ r by omega) with
    h | h | h | h
  · rw [show r / 64 = 0 by omega, show r % 64 = r by omega]
    simp [show ¬ 64 ≤ r by omega, show ¬ 128 ≤ r by omega, show r < 192 by omega]
  · rw [show r / 64 = 1 by omega, hz 0 r (by omega)]
    simp [h.1, show ¬ 128 ≤ r by omega, show r < 192 by omega, show r - 64 = r % 64 by omega]
  · rw [show r / 64 = 2 by omega, hz 0 r (by omega), hz 1 (r - 64) (by omega)]
    simp [h.1, show 64 ≤ r by omega, show r < 192 by omega, show r - 128 = r % 64 by omega]
  · rw [hz 0 r (by omega), hz 1 (r - 64) (by omega), hz 2 (r - 128) (by omega)]
    simp [show ¬ r < 192 by omega]

theorem enc_inj {x y : E} (h : enc x = enc y) : x = y :=
  E_ext_limbBit fun r hr ↦ by
    have := congrArg (fun n ↦ n.testBit r) h
    simpa [testBit_enc, hr] using this

/-! ## Sums of limb bits -/

theorem limbZ_finsum (f : ℕ → E) (r : ℕ) (T : Finset ℕ) :
    limbZ (∑ b ∈ T, f b) r = ∑ b ∈ T, limbZ (f b) r := by
  induction T using Finset.induction_on with
  | empty => simp [limbZ_zero]
  | insert b T hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, limbZ_add, ih]

theorem limbBit_ofLimbsE (v : Limbs) {r : ℕ} (hr : r < 192) : limbBit (ofLimbsE v) r = bitL v r := by
  unfold limbBit bitL limbsOf ofLimbsE
  rcases (show r / 64 = 0 ∨ r / 64 = 1 ∨ r / 64 = 2 by omega) with h | h | h <;> simp [h]

/-- A set of columns whose limbs have no bit at or below `R`: neither has their sum. -/
theorem limbBit_sum_low {f : ℕ → E} {T : Finset ℕ} {R : ℕ}
    (hT : ∀ b ∈ T, ∀ r ≤ R, limbBit (f b) r = false) {r : ℕ} (hr : r ≤ R) :
    limbBit (∑ b ∈ T, f b) r = false := by
  have h := limbZ_finsum f r T
  have h0 : ∑ b ∈ T, limbZ (f b) r = 0 := Finset.sum_eq_zero fun b hb ↦ by
    show (if limbBit (f b) r then (1 : ZMod 2) else 0) = 0
    rw [hT b hb r hr]; rfl
  rw [h0] at h
  unfold limbZ at h
  revert h
  cases limbBit (∑ b ∈ T, f b) r <;> decide

/-! ## The powers -/

/-- `φ s v`: the powers of `s` at `v`'s bits. -/
theorem φ_eq_sum (s : E) (v : Limbs) :
    φ s v = ∑ r ∈ Finset.range 192, if bitL v r then s ^ r else 0 := by
  rw [φ, wordsPoly_three, evalE_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · rw [evalE, eval₂_X_pow]
  · rw [evalE, eval₂_zero]

/-- A bit of the powers in `GF(2)`. -/
def bz (v : Limbs) (i : ℕ) : ZMod 2 := if bitL v i then 1 else 0

/-- A sum of conditional terms in characteristic two: the term when the count is odd. -/
theorem sum_ite_char2 (c : ℕ → Bool) (x : E) (T : Finset ℕ) :
    ∑ b ∈ T, (if c b then x else 0) =
      if ∑ b ∈ T, (if c b then (1 : ZMod 2) else 0) ≠ 0 then x else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ih]
    generalize (∑ b ∈ T, if c b = true then (1 : ZMod 2) else 0) = z
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) z with rfl | rfl <;> cases c b
    · simp
    · simp
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h11, CharTwo.add_self_eq_zero]

/-! ## Independent powers -/

/-- The columns' powers are independent over `GF(2)`: every nonempty set of them has a bit set an
odd number of times. -/
def Indep (cols : ℕ → Column) : Prop :=
  ∀ T : Finset ℕ, (∀ b ∈ T, b < 192) → T.Nonempty → ∃ i < 192, ∑ b ∈ T, bz (cols b).2 i ≠ 0

theorem bitL_unitL {b i : ℕ} (hb : b < 192) (_hi : i < 192) : bitL (unitL b) i = decide (i = b) := by
  unfold bitL unitL
  rw [Function.update_apply]
  split_ifs with h
  · rw [BitVec.getLsbD_shiftLeft]
    by_cases hib : i = b
    · subst hib; simp [Nat.mod_lt _ (show 0 < 64 by decide)]
    · have : i % 64 ≠ b % 64 := fun h' ↦ hib (by omega)
      simp [BitVec.getLsbD_one, hib]
      omega
  · simp only [BitVec.getLsbD_zero]
    symm; rw [decide_eq_false_iff_not]; omega

theorem indep_init (s : F192) : Indep (initColumns s) := by
  intro T hT ⟨b0, hb0⟩
  refine ⟨b0, hT b0 hb0, ?_⟩
  rw [Finset.sum_eq_single b0]
  · rw [bz, (initColumns_apply s (hT b0 hb0)).2, bitL_unitL (hT b0 hb0) (hT b0 hb0)]; simp
  · intro b hb hne
    rw [bz, (initColumns_apply s (hT b hb)).2, bitL_unitL (hT b hb) (hT b0 hb0)]
    simp [show b0 ≠ b from fun h ↦ hne h.symm]
  · intro h; exact absurd hb0 h

/-- **A swap and an elimination keep the powers independent.** -/
theorem indep_step {cols : ℕ → Column} (h : Indep cols) {R p : ℕ} (hR : R < 192) (hp : p < 192) :
    Indep (eliminate (swapCols cols R p) R) := by
  set c := swapCols cols R p with hc
  -- The swap permutes the columns.
  have hcI : Indep c := by
    intro T hT hne
    let σ := Equiv.swap R p
    have hmap : ∀ i, ∑ b ∈ T, bz (c b).2 i = ∑ b ∈ T.map σ.toEmbedding, bz (cols b).2 i := by
      intro i
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [hc, swapCols, Equiv.toEmbedding_apply, σ, Equiv.swap_apply_def]
      split_ifs <;> rfl
    obtain ⟨i, hi, hs⟩ := h (T.map σ.toEmbedding) (fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      simp only [Equiv.toEmbedding_apply, σ, Equiv.swap_apply_def]
      have := hT a ha
      split_ifs <;> omega) (hne.map)
    exact ⟨i, hi, by rw [hmap]; exact hs⟩
  intro T hT hne
  -- The elimination adds column `R` to the columns `cond` picks.
  set cond : ℕ → Bool := fun b ↦ bitL (c b).1 R && decide (b ≠ R) with hcond
  have hbz : ∀ b i, bz (eliminate c R b).2 i =
      bz (c b).2 i + if cond b then bz (c R).2 i else 0 := by
    intro b i
    rw [eliminate_apply]
    unfold bz
    by_cases hb : bitL (c b).1 R = true ∧ b ≠ R
    · rw [ite_eq_left hb, bitL_xorL]
      simp only [hcond, hb.1, Bool.true_and, decide_eq_true hb.2, ite_true]
      cases bitL (c b).2 i <;> cases bitL (c R).2 i <;> decide
    · rw [ite_eq_right hb]
      have : cond b = false := by
        simp only [hcond]; by_cases h1 : bitL (c b).1 R = true
        · simp only [h1, true_and, not_not] at hb; simp [hb]
        · simp [h1]
      simp [this]
  set lam := ∑ b ∈ T, (if cond b then (1 : ZMod 2) else 0) with hlam
  have hsum : ∀ i, ∑ b ∈ T, bz (eliminate c R b).2 i =
      ∑ b ∈ T, bz (c b).2 i + lam * bz (c R).2 i := by
    intro i
    simp only [hbz, Finset.sum_add_distrib, hlam, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  by_cases hl : lam = 0
  · obtain ⟨i, hi, hs⟩ := hcI T hT hne
    exact ⟨i, hi, by rw [hsum, hl, zero_mul, add_zero]; exact hs⟩
  · -- An odd number of columns gained column `R`: `T` with `R` toggled.
    have hcondT : ∃ b ∈ T, cond b = true := by
      by_contra hn
      exact hl (Finset.sum_eq_zero fun b hb ↦ by
        have : ¬ cond b = true := fun h ↦ hn ⟨b, hb, h⟩
        simp [this])
    obtain ⟨b1, hb1, hcb1⟩ := hcondT
    have hb1R : b1 ≠ R := by
      simp only [hcond, Bool.and_eq_true, decide_eq_true_eq] at hcb1; exact hcb1.2
    have hl1 : lam = 1 :=
      ((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) lam).resolve_left hl
    by_cases hRT : R ∈ T
    · obtain ⟨i, hi, hs⟩ := hcI (T.erase R) (fun b hb ↦ hT b (Finset.mem_of_mem_erase hb))
        ⟨b1, Finset.mem_erase.2 ⟨hb1R, hb1⟩⟩
      refine ⟨i, hi, ?_⟩
      rw [hsum, hl1, one_mul, ← Finset.sum_erase_add _ _ hRT, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
      exact hs
    · obtain ⟨i, hi, hs⟩ := hcI (insert R T) (fun b hb ↦ by
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact hR
          · exact hT b hb) ⟨R, Finset.mem_insert_self _ _⟩
      refine ⟨i, hi, ?_⟩
      rw [hsum, hl1, one_mul, add_comm, ← Finset.sum_insert (f := fun b ↦ bz (c b).2 i) hRT]
      exact hs

/-! ## Pivots -/

/-- **A row has a pivot** when the columns keep their invariants and the powers of `s` are
independent. -/
theorem pivot_isSome {s : E} (hind : ∀ S : Finset ℕ, (∀ i ∈ S, i < 192) →
      ∑ i ∈ S, s ^ i = 0 → S = ∅)
    {R : ℕ} (hR : R < 192) {cols : ℕ → Column} (hinv : Inv s R cols) (hI : Indep cols) :
    (pivot cols R).isSome := by
  by_contra hnone
  have hno : ∀ b, R ≤ b → b < 192 → bitL (cols b).1 R = false := by
    intro b hb1 hb2
    have h := List.find?_eq_none.1 (Option.not_isSome_iff_eq_none.1 hnone) b
      (List.mem_range'_1.2 ⟨hb1, by omega⟩)
    simpa using h
  -- The columns from `R` on have no bit at or below `R`.
  set e : ℕ → E := fun b ↦ ofLimbsE (cols b).1 with he
  have hlow : ∀ b ∈ Finset.Ico R 192, ∀ r ≤ R, limbBit (e b) r = false := by
    intro b hb r hr
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.1 hb
    rw [he, limbBit_ofLimbsE _ (by omega)]
    rcases Nat.lt_or_eq_of_le hr with hr | rfl
    · rw [hinv.2 r hr b hb2]; simp; omega
    · exact hno b hb1 hb2
  -- Two of their sums agree.
  have hmaps : Set.MapsTo (fun T : Finset ℕ ↦ enc (∑ b ∈ T, e b) >>> (R + 1))
      ↑(Finset.Ico R 192).powerset ↑(Finset.range (2 ^ (191 - R))) := by
    intro T _
    simp only [Finset.coe_range, Set.mem_Iio]
    refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
    rw [Nat.testBit_shiftRight, testBit_enc]
    simp [show ¬ R + 1 + i < 192 by omega]
  have hcard : (Finset.range (2 ^ (191 - R))).card < ((Finset.Ico R 192).powerset).card := by
    rw [Finset.card_range, Finset.card_powerset, Nat.card_Ico]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨T1, hT1, T2, hT2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_powerset] at hT1 hT2
  have hencEq : enc (∑ b ∈ T1, e b) = enc (∑ b ∈ T2, e b) := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    by_cases hi : i ≤ R
    · rw [testBit_enc, testBit_enc, limbBit_sum_low (fun b hb ↦ hlow b (hT1 hb)) hi,
        limbBit_sum_low (fun b hb ↦ hlow b (hT2 hb)) hi]
    · have h := congrArg (fun n ↦ n.testBit (i - (R + 1))) heq
      simp only [Nat.testBit_shiftRight, show R + 1 + (i - (R + 1)) = i by omega] at h
      exact h
  have hsumEq := enc_inj hencEq
  -- Their difference is a nonempty set of columns summing to zero.
  set T := (T1 ∪ T2) \ (T1 ∩ T2) with hT
  have hTsum : ∑ b ∈ T, e b = 0 := by
    have h1 := Finset.sum_sdiff (f := e) (Finset.inter_subset_union (s := T1) (t := T2))
    have h2 := Finset.sum_union_inter (f := e) (s₁ := T1) (s₂ := T2)
    rw [← h1, hsumEq, CharTwo.add_self_eq_zero, add_assoc, CharTwo.add_self_eq_zero,
      add_zero] at h2
    exact h2
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, hT, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm
      (fun b hb ↦ (Finset.mem_inter.1 (hemp (Finset.mem_union_left _ hb))).2)
      (fun b hb ↦ (Finset.mem_inter.1 (hemp (Finset.mem_union_right _ hb))).1))
  have hT192 : ∀ b ∈ T, b < 192 := fun b hb ↦ by
    rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hb).1 with h | h
    · exact (Finset.mem_Ico.1 (hT1 h)).2
    · exact (Finset.mem_Ico.1 (hT2 h)).2
  -- So is a nonempty set of powers of `s`.
  obtain ⟨i0, hi0, hodd⟩ := hI T hT192 hTne
  set S := (Finset.range 192).filter fun i ↦ ∑ b ∈ T, bz (cols b).2 i ≠ 0 with hS
  have hpow : ∑ i ∈ S, s ^ i = 0 := by
    rw [← hTsum]
    have : ∀ b ∈ T, e b = φ s (cols b).2 := fun b hb ↦ (hinv.1 b (hT192 b hb)).symm
    rw [Finset.sum_congr rfl this]
    simp only [φ_eq_sum]
    rw [Finset.sum_comm, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_ite_char2 (fun b ↦ bitL (cols b).2 i) (s ^ i) T]
    rfl
  have := hind S (fun i hi ↦ Finset.mem_range.1 (Finset.mem_filter.1 hi).1) hpow
  exact Finset.notMem_empty i0 (this ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hi0, hodd⟩)

/-! ## `PowerBasis::new` -/

/-- **`PowerBasis::new` succeeds** when the powers of `s` below `192` are independent. -/
theorem powerBasis_new_isSome (s : F192) (hind : ∀ S : Finset ℕ, (∀ i ∈ S, i < 192) →
      ∑ i ∈ S, s.toE ^ i = 0 → S = ∅) : (PowerBasis.new s).isSome := by
  have h : ∀ n ≤ 192, ∃ cols, (List.range n).foldl elimStep (some (initColumns s)) = some cols ∧
      Inv s.toE n cols ∧ Indep cols := by
    intro n hn
    induction n with
    | zero => exact ⟨_, rfl, inv_init s, indep_init s⟩
    | succ n ih =>
      obtain ⟨cols, hc, hinv, hI⟩ := ih (by omega)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (pivot_isSome hind (by omega) hinv hI)
      have hpmem := List.mem_of_find?_eq_some hp
      rw [List.mem_range'_1] at hpmem
      refine ⟨eliminate (swapCols cols n p) n, ?_, inv_step s.toE (by omega) hinv hp,
        indep_step hI (by omega) (by omega)⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hc]
      simp [elimStep, hp]
  obtain ⟨cols, hc, -, -⟩ := h 192 le_rfl
  simp [PowerBasis.new, hc]

/-- **`PowerBasis::new` succeeds at every layer point** (`prove_layer`'s `expect`). -/
theorem layerPointsHaveBasis (t : E) :
    (PowerBasis.new (toF (keccakLayerPoint t))).isSome :=
  powerBasis_new_isSome _ fun _ hS h0 ↦ layerPoint_powers_independent t hS h0

end

end ProverAsm.Model.KeccakGkr.Callees
