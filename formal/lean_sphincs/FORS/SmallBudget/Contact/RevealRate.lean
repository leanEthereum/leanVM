module

public import FORS.Base.Poisson
public import Mathlib.Analysis.Complex.ExponentialBounds
public import FORS.Scheme.RandomOracle
public import FORS.CoverPotential.GenericWitness
public import FORS.LazyRun.ExposedUniform

-- FORS/Base/Split.lean
section

@[expose] public section

/-! The split majorant of the excess of a price `Σ_l y_l` over a threshold (for FORS, `y_l` is the
cover probability at index `l`, `excess_le_split`). With `m_l = min(y_l, c1)` and `M = Σ_l m_l`,
`(Σ_l y_l - β)^+ ≤ Σ_l (y_l - c1)^+ + (M - c)^+` for any real `c` with `c ≤ β`, and the last
term is bounded by the Chernoff majorant `e^{θ (M - c)} / (e θ) = e^{-θ c} / (e θ) Π_l e^{θ m_l}`.
Iid Poisson means of the separable sum and product factorize over the leaves:
`L E[g(K)]` and `E[h(K)]^L`. -/

open ENNReal NNReal

namespace FORS.Base.H0

open Domination

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-! ### The pointwise split majorant -/

/-- **Chernoff.** `M - c ≤ e^{-θ c} / (e θ) e^{θ M}` for `θ > 0`. -/
theorem chernoff_real (M c θ : ℝ) (hθ : 0 < θ) :
    M - c ≤ Real.exp (-θ * c) / (Real.exp 1 * θ) * Real.exp (θ * M) := by
  have h := Real.add_one_le_exp (θ * (M - c) - 1)
  have e : Real.exp (θ * (M - c) - 1) = Real.exp (-θ * c) * Real.exp (θ * M) / Real.exp 1 := by
    rw [Real.exp_sub, show θ * (M - c) = -θ * c + θ * M by ring, Real.exp_add]
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [le_div_iff₀ h1] at h
  nlinarith

/-- The real split: `Σ y - c ≤ Σ (y - c1)^+ + e^{-θ c} / (e θ) Π e^{θ min(y, c1)}`. -/
theorem split_real (y : ι → ℝ) (c c1 θ : ℝ) (hθ : 0 < θ) :
    ∑ l, y l - c ≤ ∑ l, max (y l - c1) 0 +
      Real.exp (-θ * c) / (Real.exp 1 * θ) * ∏ l, Real.exp (θ * min (y l) c1) := by
  have hdec : ∑ l, y l = ∑ l, max (y l - c1) 0 + ∑ l, min (y l) c1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hch := chernoff_real (∑ l, min (y l) c1) c θ hθ
  rw [Finset.mul_sum, Real.exp_sum] at hch
  linarith

/-! ### The split by the number of big indices -/

/-- The `j`-th term of the split by the number of big indices: over the sets `T` of `j` indices, the
product of `[big l] e^{θ min(y_l, c1)}` on `T` and `e^{θ min(y_l, cap)}` off `T`. -/
noncomputable def splitTerm (y : ι → ℝ) (big : ι → Prop) [DecidablePred big] (c1 cap θ : ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ Finset.powersetCard j Finset.univ, ∏ l, if l ∈ T then (if big l then Real.exp (θ * min (y l) c1) else 0)
    else Real.exp (θ * min (y l) cap)

theorem splitTerm_nonneg (y : ι → ℝ) (big : ι → Prop) [DecidablePred big] (c1 cap θ : ℝ) (j : ℕ) :
    0 ≤ splitTerm y big c1 cap θ j :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity

/-- A set `T` of big indices that holds every big index outside a cap `cap ≥ y`: the product is
`e^{θ Σ min(y, c1)}`. -/
theorem splitTerm_ge (y : ι → ℝ) (big : ι → Prop) [DecidablePred big] (c1 cap θ : ℝ) (T : Finset ι)
    (hT : ∀ l ∈ T, big l) (hout : ∀ l, l ∉ T → min (y l) cap = min (y l) c1) :
    Real.exp (θ * ∑ l, min (y l) c1) ≤ splitTerm y big c1 cap θ T.card := by
  unfold splitTerm
  have hmem : T ∈ Finset.powersetCard T.card Finset.univ :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun T' : Finset ι => ∏ l, if l ∈ T' then
    (if big l then Real.exp (θ * min (y l) c1) else 0) else Real.exp (θ * min (y l) cap))
    (fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity) hmem)
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ T
  · rw [ite_eq_left hl, ite_eq_left (hT l hl)]
  · rw [ite_eq_right hl, hout l hl]

/-- **The split by the number of big indices.** If every index that is not big has `y ≤ c2 ≤ c1`,
the excess is at most `Σ (y - c1)^+` plus, for `j ≤ m`, the Chernoff prefactor at `θ_j` times the
`j`-th term, with cap `c2` off the big set for `j < m` and `c1` for `j = m`: exactly `j < m` big
indices give `e^{θ_j M}` for the big set, at least `m` give it for any `m` of them. -/
theorem split_J (y : ι → ℝ) (big : ι → Prop) [DecidablePred big] (c c1 c2 : ℝ) (hc2 : c2 ≤ c1)
    (hsmall : ∀ l, ¬ big l → y l ≤ c2) (m : ℕ) (θ : ℕ → ℝ) (hθ : ∀ j ≤ m, 0 < θ j) :
    ∑ l, y l - c ≤ ∑ l, max (y l - c1) 0 +
      ∑ j ∈ Finset.range (m + 1), Real.exp (-θ j * c) / (Real.exp 1 * θ j) *
        splitTerm y big c1 (if j < m then c2 else c1) (θ j) j := by
  have hdec : ∑ l, y l = ∑ l, max (y l - c1) 0 + ∑ l, min (y l) c1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [max_def, min_def]
    split_ifs <;> linarith
  set M := ∑ l, min (y l) c1
  have hterm : ∀ j ∈ Finset.range (m + 1), 0 ≤ Real.exp (-θ j * c) / (Real.exp 1 * θ j) *
      splitTerm y big c1 (if j < m then c2 else c1) (θ j) j := fun j hj =>
    mul_nonneg (div_nonneg (Real.exp_pos _).le (mul_pos (Real.exp_pos 1)
      (hθ j (by have := Finset.mem_range.1 hj; omega))).le) (splitTerm_nonneg _ _ _ _ _ _)
  -- one term of the sum bounds `M - c`
  obtain ⟨j, hj, hM⟩ : ∃ j ∈ Finset.range (m + 1), M - c ≤ Real.exp (-θ j * c) / (Real.exp 1 * θ j) *
      splitTerm y big c1 (if j < m then c2 else c1) (θ j) j := by
    set J := Finset.univ.filter big with hJ
    have hJbig : ∀ l ∈ J, big l := fun l hl => (Finset.mem_filter.1 hl).2
    rcases lt_or_ge J.card m with hlt | hge
    · refine ⟨J.card, Finset.mem_range.2 (by omega), ?_⟩
      have hge := splitTerm_ge y big c1 (if J.card < m then c2 else c1) (θ J.card) J hJbig (fun l hl => by
        rw [ite_eq_left hlt]
        have hnb : ¬ big l := fun hb => hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, hb⟩)
        have h1 := hsmall l hnb
        rw [min_eq_left h1, min_eq_left (le_trans h1 hc2)])
      exact le_trans (chernoff_real M c (θ J.card) (hθ _ hlt.le))
        (mul_le_mul_of_nonneg_left hge (div_nonneg (Real.exp_pos _).le (mul_pos (Real.exp_pos 1) (hθ _ hlt.le)).le))
    · obtain ⟨T, hTJ, hTc⟩ := Finset.exists_subset_card_eq hge
      refine ⟨m, Finset.mem_range.2 (by omega), ?_⟩
      have hge' := splitTerm_ge y big c1 (if m < m then c2 else c1) (θ m) T (fun l hl => hJbig l (hTJ hl))
        (fun l _ => by rw [ite_eq_right (lt_irrefl m)])
      rw [hTc] at hge'
      exact le_trans (chernoff_real M c (θ m) (hθ _ le_rfl))
        (mul_le_mul_of_nonneg_left hge' (div_nonneg (Real.exp_pos _).le (mul_pos (Real.exp_pos 1) (hθ _ le_rfl)).le))
  have hsum := Finset.single_le_sum hterm hj
  linarith

/-! ### Iid Poisson means of separable sums and products -/

/-- One-coordinate Poisson mean `E[h(n + K)]`, `K ~ Poisson(a)`. -/
noncomputable def pois1 (a : ℝ≥0) (h : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑' m, poisW a m * h (n + m)

/-- The Poisson mean `E[h(K)]`, `K ~ Poisson(a)`. -/
noncomputable def poisMean (a : ℝ≥0) (h : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' m, poisW a m * h m

theorem pois1_zero (a : ℝ≥0) (h : ℕ → ℝ≥0∞) : pois1 a h 0 = poisMean a h := by
  simp [pois1, poisMean]

theorem pois_sepSum (a : ℝ≥0) (j : ι) (h : ι → ℕ → ℝ≥0∞) (k : ι → ℕ) :
    pois a j (fun x => ∑ l, h l (x l)) k = ∑ l, (if l = j then pois1 a (h l) (k l) else h l (k l)) := by
  unfold pois
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = j
  · subst hl
    simp only [ite_true, Pi.add_apply, Pi.single_eq_same]
    rfl
  · simp only [ite_eq_right hl, Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
    rw [ENNReal.tsum_mul_right, poisW_tsum, one_mul]

theorem pois_sepProd (a : ℝ≥0) (j : ι) (g : ι → ℕ → ℝ≥0∞) (k : ι → ℕ) :
    pois a j (fun x => ∏ l, g l (x l)) k = ∏ l, (if l = j then pois1 a (g l) (k l) else g l (k l)) := by
  set R := ∏ l ∈ Finset.univ.erase j, g l (k l) with hR
  have hterm : ∀ n : ℕ, ∏ l, g l ((k + Pi.single j n : ι → ℕ) l) = g j (k j + n) * R := by
    intro n
    rw [prod_split j, hR]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), add_zero]
  have hrest' : ∏ l ∈ Finset.univ.erase j, (if l = j then pois1 a (g l) (k l) else g l (k l)) = R := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  unfold pois
  calc ∑' n, poisW a n * ∏ l, g l ((k + Pi.single j n : ι → ℕ) l)
      = ∑' n, poisW a n * g j (k j + n) * R := tsum_congr fun n => by rw [hterm n, mul_assoc]
    _ = pois1 a (g j) (k j) * R := by rw [ENNReal.tsum_mul_right]; rfl
    _ = _ := by rw [prod_split j, ite_eq_left rfl, hrest']

theorem poisList_sepSum (a : ℝ≥0) : ∀ (ls : List ι), ls.Nodup → ∀ (h : ι → ℕ → ℝ≥0∞) (k : ι → ℕ),
    poisList a ls (fun x => ∑ l, h l (x l)) k = ∑ l, (if l ∈ ls then pois1 a (h l) (k l) else h l (k l))
  | [], _, h, k => by simp [poisList]
  | j :: ls, hnd, h, k => by
      rw [List.nodup_cons] at hnd
      simp only [poisList]
      have e : pois a j (fun x => ∑ l, h l (x l)) =
          fun x => ∑ l, (fun l n => if l = j then pois1 a (h l) n else h l n) l (x l) := by
        funext x
        rw [pois_sepSum]
      rw [e]
      refine (poisList_sepSum a ls hnd.2 (fun l n => if l = j then pois1 a (h l) n else h l n) k).trans ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = j
      · subst hl
        simp [hnd.1]
      · by_cases hm : l ∈ ls
        · simp [hl, hm]
        · simp [hl, hm]

theorem poisList_sepProd (a : ℝ≥0) : ∀ (ls : List ι), ls.Nodup → ∀ (g : ι → ℕ → ℝ≥0∞) (k : ι → ℕ),
    poisList a ls (fun x => ∏ l, g l (x l)) k = ∏ l, (if l ∈ ls then pois1 a (g l) (k l) else g l (k l))
  | [], _, g, k => by simp [poisList]
  | j :: ls, hnd, g, k => by
      rw [List.nodup_cons] at hnd
      simp only [poisList]
      have e : pois a j (fun x => ∏ l, g l (x l)) =
          fun x => ∏ l, (fun l n => if l = j then pois1 a (g l) n else g l n) l (x l) := by
        funext x
        rw [pois_sepProd]
      rw [e]
      refine (poisList_sepProd a ls hnd.2 (fun l n => if l = j then pois1 a (g l) n else g l n) k).trans ?_
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : l = j
      · subst hl
        simp [hnd.1]
      · by_cases hm : l ∈ ls
        · simp [hl, hm]
        · simp [hl, hm]

/-- Iid Poisson mean of a separable sum: `Σ_l E[h(K)]`. -/
theorem poisIID_sepSum (a : ℝ≥0) (h : ℕ → ℝ≥0∞) :
    poisIID a (fun x : ι → ℕ => ∑ l, h (x l)) 0 = (Fintype.card ι : ℝ≥0∞) * poisMean a h := by
  unfold poisIID
  rw [poisList_sepSum a _ (Finset.nodup_toList _) (fun _ => h)]
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Pi.zero_apply, pois1_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Iid Poisson mean of a separable product: `E[g(K)]^L`. -/
theorem poisIID_sepProd (a : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    poisIID a (fun x : ι → ℕ => ∏ l, g (x l)) 0 = poisMean a g ^ Fintype.card ι := by
  unfold poisIID
  rw [poisList_sepProd a _ (Finset.nodup_toList _) (fun _ => g)]
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Pi.zero_apply, pois1_zero, Finset.prod_const,
    Finset.card_univ]

/-! ### Iid Poisson means of the terms of the split by big indices -/

theorem poisList_finset_sum (a : ℝ≥0) {α : Type} (s : Finset α) (G : α → (ι → ℕ) → ℝ≥0∞) (ls : List ι)
    (k : ι → ℕ) : poisList a ls (fun x => ∑ i ∈ s, G i x) k = ∑ i ∈ s, poisList a ls (G i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h := poisList_const_mul a 0 ls (fun _ => 0) k
      simpa using h
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [poisList_add, ih]

/-- Iid Poisson mean of a product of per-coordinate functions: `Π_l E[g_l(K)]`. -/
theorem poisIID_prod (a : ℝ≥0) (g : ι → ℕ → ℝ≥0∞) :
    poisIID a (fun x : ι → ℕ => ∏ l, g l (x l)) 0 = ∏ l, poisMean a (g l) := by
  unfold poisIID
  rw [poisList_sepProd a _ (Finset.nodup_toList _) g]
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Pi.zero_apply, pois1_zero]

/-- **The iid Poisson mean of a term of the split**:
`Σ_{|T| = j} Π_{l ∈ T} E[f] Π_{l ∉ T} E[g] = C(L, j) E[f]^j E[g]^(L - j)`. -/
theorem poisIID_subsetProd (a : ℝ≥0) (j : ℕ) (f g : ℕ → ℝ≥0∞) :
    poisIID a (fun x : ι → ℕ => ∑ T ∈ Finset.powersetCard j Finset.univ,
      ∏ l, if l ∈ T then f (x l) else g (x l)) 0 =
      ((Fintype.card ι).choose j : ℝ≥0∞) * poisMean a f ^ j * poisMean a g ^ (Fintype.card ι - j) := by
  unfold poisIID
  rw [poisList_finset_sum]
  have hT : ∀ T ∈ Finset.powersetCard j (Finset.univ : Finset ι),
      poisList a (Finset.univ : Finset ι).toList (fun x : ι → ℕ => ∏ l, if l ∈ T then f (x l) else g (x l)) 0 =
        poisMean a f ^ j * poisMean a g ^ (Fintype.card ι - j) := by
    intro T hTm
    have hc := (Finset.mem_powersetCard.1 hTm).2
    rw [← poisIID]
    refine (poisIID_prod a (fun l n => if l ∈ T then f n else g n)).trans ?_
    have e2 : ∀ l, poisMean a (fun n => if l ∈ T then f n else g n) =
        if l ∈ T then poisMean a f else poisMean a g := fun l => by split_ifs <;> rfl
    simp only [e2]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hc]
    · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff_of_subset
        (Finset.subset_univ _), Finset.card_univ, hc]
  rw [Finset.sum_congr rfl hT, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  ring

end FORS.Base.H0
end

end

-- FORS/Base/SplitCert.lean
section

@[expose] public section

/-! Rational bounds for the kernel-checkable certificates of the split bound of the one-coin H-term
(the FORS certificates are in `Contact/RevealRate.lean`): dyadic rounding, exponentials
bounded by `(1 - u / 2^s)^(-2^s)` (above) and by partial sums of the series (below), and the
Poisson weight `e^{-μ} μ^n / n!`. -/

open ENNReal NNReal

namespace FORS.Base.H0

open Domination

/-! ### Rounding and exponential bounds -/

/-- Round down to a multiple of `2^-P`. -/
def rdown (x : ℚ) (P : ℕ) : ℚ := ((⌊x * 2 ^ P⌋ : ℤ) : ℚ) / 2 ^ P

/-- Round up to a multiple of `2^-P`. -/
def rup (x : ℚ) (P : ℕ) : ℚ := ((⌈x * 2 ^ P⌉ : ℤ) : ℚ) / 2 ^ P

/-- Iterated squaring, rounded up: an upper bound for `x^(2^s)`. -/
def sqUp (P : ℕ) : ℕ → ℚ → ℚ
  | 0, x => x
  | s + 1, x => sqUp P s (rup (x * x) P)

/-- Upper bound for `e^u`: `(1 - u / 2^s)^(-2^s)`, rounded up. -/
def expUp (u : ℚ) (s P : ℕ) : ℚ := sqUp P s (rup (1 / (1 - u / 2 ^ s)) P)

/-- Partial sums of the exponential series with rounded-down terms. -/
def expLowGo (u : ℚ) (P : ℕ) : ℕ → ℕ → ℚ → ℚ → ℚ
  | 0, _, t, acc => acc + t
  | r + 1, j, t, acc => expLowGo u P r (j + 1) (rdown (t * u / (j + 1)) P) (acc + t)

/-- Lower bound for `e^u` from `J + 1` terms of the series. -/
def expLow (u : ℚ) (J P : ℕ) : ℚ := expLowGo u P J 0 1 0

/-- A lower bound for `e`. -/
def eLowQ : ℚ := 27182818283 / 10 ^ 10

theorem rdown_le (x : ℚ) (P : ℕ) : rdown x P ≤ x := by
  unfold rdown
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem rdown_nonneg {x : ℚ} (hx : 0 ≤ x) (P : ℕ) : 0 ≤ rdown x P := by
  unfold rdown
  have : (0 : ℤ) ≤ ⌊x * 2 ^ P⌋ := Int.floor_nonneg.mpr (by positivity)
  positivity

theorem le_rup (x : ℚ) (P : ℕ) : x ≤ rup x P := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem sqUp_ge (P : ℕ) : ∀ (s : ℕ) (x : ℚ) (y : ℝ), 0 ≤ y → y ≤ x → y ^ (2 ^ s) ≤ (sqUp P s x : ℝ)
  | 0, x, y, _, h => by simpa [sqUp] using h
  | s + 1, x, y, hy, h => by
      simp only [sqUp]
      have h2 : y ^ 2 ≤ ((rup (x * x) P : ℚ) : ℝ) := by
        calc y ^ 2 ≤ (x : ℝ) * x := by nlinarith
          _ = ((x * x : ℚ) : ℝ) := by push_cast; ring
          _ ≤ _ := by exact_mod_cast le_rup (x * x) P
      have := sqUp_ge P s (rup (x * x) P) (y ^ 2) (by positivity) h2
      rw [← pow_mul, ← pow_succ'] at this
      exact this

theorem exp_le_expUp (u : ℚ) (s P : ℕ) (hu : 0 ≤ u) (hus : u < 2 ^ s) : Real.exp u ≤ (expUp u s P : ℝ) := by
  set v : ℝ := (u : ℝ) / 2 ^ s with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v < 1 := by
    rw [hv, div_lt_one (by positivity)]
    exact_mod_cast hus
  have hexpv : Real.exp v ≤ 1 / (1 - v) := by
    have h := Real.one_sub_le_exp_neg v
    rw [le_div_iff₀ (by linarith)]
    calc Real.exp v * (1 - v) ≤ Real.exp v * Real.exp (-v) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hround : (1 / (1 - v) : ℝ) ≤ ((rup (1 / (1 - u / 2 ^ s)) P : ℚ) : ℝ) := by
    have := le_rup (1 / (1 - u / 2 ^ s)) P
    have h' : ((1 / (1 - u / 2 ^ s) : ℚ) : ℝ) ≤ ((rup (1 / (1 - u / 2 ^ s)) P : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'
  have h := sqUp_ge P s _ (Real.exp v) (Real.exp_pos v).le (le_trans hexpv hround)
  rw [← Real.exp_nat_mul] at h
  unfold expUp
  convert h using 2
  rw [hv]
  push_cast
  field_simp

theorem expLowGo_le (u : ℚ) (P : ℕ) (hu : 0 ≤ u) :
    ∀ (r j : ℕ) (t acc : ℚ), (t : ℝ) ≤ (u : ℝ) ^ j / j.factorial →
      (acc : ℝ) ≤ ∑ i ∈ Finset.range j, (u : ℝ) ^ i / i.factorial →
      (expLowGo u P r j t acc : ℝ) ≤ ∑ i ∈ Finset.range (j + r + 1), (u : ℝ) ^ i / i.factorial
  | 0, j, t, acc, ht, hacc => by
      simp only [expLowGo, add_zero]
      push_cast
      rw [Finset.sum_range_succ]
      linarith
  | r + 1, j, t, acc, ht, hacc => by
      simp only [expLowGo]
      have ht' : ((rdown (t * u / (j + 1)) P : ℚ) : ℝ) ≤ (u : ℝ) ^ (j + 1) / (j + 1).factorial := by
        have h1 : ((rdown (t * u / (j + 1)) P : ℚ) : ℝ) ≤ ((t * u / (j + 1) : ℚ) : ℝ) := by
          exact_mod_cast rdown_le _ P
        refine le_trans h1 ?_
        push_cast
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
        have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
        rw [div_le_div_iff₀ hj (by positivity)]
        calc (t : ℝ) * u * (((j : ℝ) + 1) * j.factorial) = ((t : ℝ) * j.factorial) * u * ((j : ℝ) + 1) := by ring
          _ ≤ ((u : ℝ) ^ j) * u * ((j : ℝ) + 1) := by
              gcongr
              rwa [le_div_iff₀ hf] at ht
          _ = _ := by ring
      have hacc' : ((acc + t : ℚ) : ℝ) ≤ ∑ i ∈ Finset.range (j + 1), (u : ℝ) ^ i / i.factorial := by
        push_cast
        rw [Finset.sum_range_succ]
        linarith
      have h := expLowGo_le u P hu r (j + 1) _ _ ht' hacc'
      rw [show j + 1 + r + 1 = j + (r + 1) + 1 by ring] at h
      exact h

theorem expLow_le (u : ℚ) (J P : ℕ) (hu : 0 ≤ u) : (expLow u J P : ℝ) ≤ Real.exp u := by
  have h := expLowGo_le u P hu J 0 1 0 (by simp) (by simp)
  refine le_trans h ?_
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hu) _

theorem expLowGo_ge (u : ℚ) (P : ℕ) (hu : 0 ≤ u) :
    ∀ (r j : ℕ) (t acc : ℚ), 0 ≤ t → acc + t ≤ expLowGo u P r j t acc
  | 0, _, _, _, _ => le_rfl
  | r + 1, j, t, acc, ht => by
      simp only [expLowGo]
      have ht' : 0 ≤ rdown (t * u / (j + 1)) P := rdown_nonneg (by positivity) P
      have := expLowGo_ge u P hu r (j + 1) _ (acc + t) ht'
      linarith

theorem one_le_expLow (u : ℚ) (J P : ℕ) (hu : 0 ≤ u) : 1 ≤ expLow u J P := by
  have := expLowGo_ge u P hu J 0 1 0 zero_le_one
  unfold expLow
  linarith

theorem eLowQ_le : (eLowQ : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  unfold eLowQ
  push_cast
  norm_num at h ⊢
  linarith

/-! ### The Poisson weight -/

/-- The Poisson weight as a real number. -/
noncomputable def pR (μ : ℝ) (n : ℕ) : ℝ := Real.exp (-μ) * μ ^ n / n.factorial

theorem pR_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) : 0 ≤ pR μ n := by unfold pR; positivity

theorem pR_succ (μ : ℝ) (n : ℕ) : pR μ (n + 1) = pR μ n * μ / (n + 1) := by
  unfold pR
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem poisW_eq_pR (μ : ℝ≥0) (n : ℕ) : poisW μ n = ENNReal.ofReal (pR μ n) := rfl

/-! ### Options -/

/-- `ofReal x ^ (2^b) ≤ ofReal (sqUp P b x)`. -/
theorem ofReal_pow_le_sqUp (P b : ℕ) (x : ℚ) :
    ENNReal.ofReal (x : ℝ) ^ (2 ^ b) ≤ ENNReal.ofReal (sqUp P b x : ℝ) := by
  rcases le_total 0 x with hx | hx
  · have hx' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    rw [← ENNReal.ofReal_pow hx']
    exact ENNReal.ofReal_le_ofReal (sqUp_ge P b x (x : ℝ) hx' le_rfl)
  · have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    rw [ENNReal.ofReal_of_nonpos hx', zero_pow (by positivity)]
    exact bot_le

end FORS.Base.H0
end

end

-- FORS/CoverBound/MarkAverage.lean
section

@[expose] public section

/-! **Averaging out the marks.** The one-coin H-term over views `ι × M` (an index and a mark) is at
most the H-term over indices alone of any function `F` of index multisets that dominates the mark
average: if, for every list of indices, the average of `f` over independent uniform marks at those
indices is at most `F` of the index multiset, then `H_{ι × M}(f) ≤ H_ι(F)`. Every operator of the
virtual future (fresh slots, coins of items, future pairs) draws uniform views, so it commutes with
averaging the marks of the views it has drawn. -/

open ENNReal

namespace FORS.Security.H0Avg

open FORS.Base.Domination FORS.Base.H0

variable {ι M : Type} [Fintype ι] [Fintype M] [Nonempty M]

/-! ### Averages over uniform marks -/

/-- The average of `f` over independent uniform marks at the listed indices, added to `d`. -/
noncomputable def avgL (f : Multiset (ι × M) → ℝ≥0∞) : List ι → Multiset (ι × M) → ℝ≥0∞
  | [], d => f d
  | l :: L, d => freshAvg Finset.univ fun m : M => avgL f L (d + {(l, m)})

/-- The average of a function of an item list over independent uniform marks of the items. -/
noncomputable def avgI (Φ : List (ι × M) → ℝ≥0∞) : List ι → ℝ≥0∞
  | [] => Φ []
  | l :: J => freshAvg Finset.univ fun m : M => avgI (fun I => Φ ((l, m) :: I)) J

omit [Fintype ι] [Fintype M] [Nonempty M] in
theorem freshAvg_comm {α β : Type} (U : Finset α) (W : Finset β) (h : α → β → ℝ≥0∞) :
    freshAvg U (fun a => freshAvg W fun b => h a b) = freshAvg W (fun b => freshAvg U fun a => h a b) := by
  unfold freshAvg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

omit [Nonempty M] in
theorem freshAvg_prod (h : ι × M → ℝ≥0∞) :
    freshAvg (Finset.univ : Finset (ι × M)) h =
      freshAvg Finset.univ fun l : ι => freshAvg Finset.univ fun m : M => h (l, m) := by
  unfold freshAvg
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    Fintype.sum_prod_type, Finset.card_univ, Finset.card_univ, mul_assoc]
  congr 1
  rw [Finset.mul_sum]

theorem freshAvg_const' (c : ℝ≥0∞) : freshAvg (Finset.univ : Finset M) (fun _ => c) = c :=
  freshAvg_const (Finset.univ : Finset M) Finset.univ_nonempty c

/-! ### Linearity of the mark averages -/

theorem avgL_shift (f : Multiset (ι × M) → ℝ≥0∞) (x : Multiset (ι × M)) :
    ∀ (L : List ι) d0, avgL (fun d => f (d + x)) L d0 = avgL f L (d0 + x)
  | [], d0 => rfl
  | l :: L, d0 => by
      simp only [avgL]
      congr 1
      funext m
      rw [avgL_shift f x L, add_right_comm]

theorem avgL_freshAvg {α : Type} (U : Finset α) (g : α → Multiset (ι × M) → ℝ≥0∞) :
    ∀ (L : List ι) d0, avgL (fun d => freshAvg U fun u => g u d) L d0 = freshAvg U fun u => avgL (g u) L d0
  | [], d0 => rfl
  | l :: L, d0 => by
      simp only [avgL]
      simp only [avgL_freshAvg U g L]
      exact freshAvg_comm _ _ _

theorem avgL_add (f g : Multiset (ι × M) → ℝ≥0∞) :
    ∀ (L : List ι) d0, avgL (fun d => f d + g d) L d0 = avgL f L d0 + avgL g L d0
  | [], d0 => rfl
  | l :: L, d0 => by
      simp only [avgL, avgL_add f g L]
      exact freshAvg_add _ _ _

theorem avgL_const_mul (c : ℝ≥0∞) (f : Multiset (ι × M) → ℝ≥0∞) :
    ∀ (L : List ι) d0, avgL (fun d => c * f d) L d0 = c * avgL f L d0
  | [], d0 => rfl
  | l :: L, d0 => by
      simp only [avgL, avgL_const_mul c f L]
      exact freshAvg_mul _ _ _

theorem avgL_mono {f g : Multiset (ι × M) → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    ∀ (L : List ι) d0, avgL f L d0 ≤ avgL g L d0
  | [], d0 => h d0
  | _ :: L, _ => freshAvg_mono _ fun _ _ => avgL_mono h L _

theorem avgI_freshAvg {α : Type} (U : Finset α) (g : α → List (ι × M) → ℝ≥0∞) :
    ∀ (J : List ι), avgI (fun I => freshAvg U fun u => g u I) J = freshAvg U fun u => avgI (g u) J
  | [] => rfl
  | l :: J => by
      simp only [avgI]
      simp only [avgI_freshAvg U (fun u I => g u ((l, _) :: I)) J]
      exact freshAvg_comm _ _ _

theorem avgI_add (Φ Ψ : List (ι × M) → ℝ≥0∞) :
    ∀ (J : List ι), avgI (fun I => Φ I + Ψ I) J = avgI Φ J + avgI Ψ J
  | [] => rfl
  | l :: J => by
      simp only [avgI, avgI_add (fun I => Φ ((l, _) :: I)) (fun I => Ψ ((l, _) :: I)) J]
      exact freshAvg_add _ _ _

theorem avgI_const_mul (c : ℝ≥0∞) (Φ : List (ι × M) → ℝ≥0∞) :
    ∀ (J : List ι), avgI (fun I => c * Φ I) J = c * avgI Φ J
  | [] => rfl
  | l :: J => by
      simp only [avgI, avgI_const_mul c (fun I => Φ ((l, _) :: I)) J]
      exact freshAvg_mul _ _ _

/-! ### The operators of the virtual future -/

/-- `f` is dominated by `F` after averaging the marks. -/
def Dominated (f : Multiset (ι × M) → ℝ≥0∞) (F : Multiset ι → ℝ≥0∞) : Prop :=
  ∀ L : List ι, avgL f L 0 ≤ F (L : Multiset ι)

omit [Fintype M] [Nonempty M] in
theorem coe_cons_eq (l : ι) (L : List ι) : ((l :: L : List ι) : Multiset ι) = (L : Multiset ι) + {l} := by
  rw [← Multiset.cons_coe, ← Multiset.singleton_add, add_comm]

theorem fresh_dominated {f : Multiset (ι × M) → ℝ≥0∞} {F : Multiset ι → ℝ≥0∞} (h : Dominated f F) :
    ∀ m, Dominated (fresh Finset.univ f m) (fresh Finset.univ F m)
  | 0 => h
  | m + 1 => by
      intro L
      have ih := fresh_dominated h m
      simp only [fresh]
      rw [avgL_freshAvg, freshAvg_prod]
      refine freshAvg_mono _ fun l _ => ?_
      calc freshAvg Finset.univ (fun mk : M => avgL (fun d => fresh Finset.univ f m (d + {(l, mk)})) L 0)
          = avgL (fresh Finset.univ f m) (l :: L) 0 := by
            simp only [avgL]
            congr 1
            funext mk
            rw [avgL_shift]
        _ ≤ fresh Finset.univ F m ((l :: L : List ι) : Multiset ι) := ih (l :: L)
        _ = _ := by rw [coe_cons_eq]

/-- Coins of items. -/
theorem slot_dominated (w : ℝ≥0∞) {g : Multiset (ι × M) → ℝ≥0∞} {G : Multiset ι → ℝ≥0∞}
    (h : Dominated g G) :
    ∀ (J L : List ι), avgI (fun I => avgL (fun d => slotValue g d (itemCoins w I)) L 0) J ≤
      slotValue G (L : Multiset ι) (itemCoins w J)
  | [], L => by
      simp only [avgI, itemCoins, List.map_nil, slotValue]
      exact h L
  | l :: J, L => by
      have ih := slot_dominated w h J
      simp only [avgI, itemCoins_cons, slotValue]
      -- split the coin of the first item
      have hsplit : ∀ mk : M, (fun I => avgL (fun d => w * slotValue g (d + {(l, mk)}) (itemCoins w I) +
          (1 - w) * slotValue g d (itemCoins w I)) L 0) =
          fun I => w * avgL (fun d => slotValue g d (itemCoins w I)) L {(l, mk)} +
            (1 - w) * avgL (fun d => slotValue g d (itemCoins w I)) L 0 := by
        intro mk
        funext I
        rw [avgL_add, avgL_const_mul, avgL_const_mul,
          avgL_shift (fun d => slotValue g d (itemCoins w I)) {(l, mk)} L 0, zero_add]
      simp only [itemCoins] at hsplit
      simp only [itemCoins, hsplit, avgI_add, avgI_const_mul]
      rw [freshAvg_add, freshAvg_mul, freshAvg_mul, freshAvg_const']
      refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
      · rw [← avgI_freshAvg]
        have hdef : (fun I => freshAvg Finset.univ fun mk : M =>
            avgL (fun d => slotValue g d (List.map (fun w' => (w, ({w'} : Multiset (ι × M)))) I)) L {(l, mk)}) =
            fun I => avgL (fun d => slotValue g d (itemCoins w I)) (l :: L) 0 := by
          funext I
          simp only [avgL, zero_add, itemCoins]
        rw [hdef]
        refine le_trans (ih (l :: L)) (le_of_eq ?_)
        rw [coe_cons_eq]
        rfl
      · exact ih L

/-- Future pairs. -/
theorem creations_dominated (lam : ℝ≥0∞) {Gv : List (ι × M) → ℝ≥0∞} {Gi : List ι → ℝ≥0∞}
    (h : ∀ J, avgI Gv J ≤ Gi J) :
    ∀ k J, avgI (creations Finset.univ lam Gv k) J ≤ creations Finset.univ lam Gi k J
  | 0, J => h J
  | k + 1, J => by
      have ih := creations_dominated lam h k
      simp only [creations]
      rw [avgI_add, avgI_const_mul, avgI_const_mul, avgI_freshAvg, freshAvg_prod]
      refine add_le_add (mul_le_mul_right (ih J) _) (mul_le_mul_right (freshAvg_mono _ fun l _ => ?_) _)
      calc freshAvg Finset.univ (fun mk : M => avgI (fun I => creations Finset.univ lam Gv k ((l, mk) :: I)) J)
          = avgI (creations Finset.univ lam Gv k) (l :: J) := rfl
        _ ≤ _ := ih (l :: J)

/-- **Averaging out the marks.** -/
theorem hTermO_le_of_dominated (w lam : ℝ≥0∞) (N q : ℕ) {f : Multiset (ι × M) → ℝ≥0∞}
    {F : Multiset ι → ℝ≥0∞} (h : Dominated f F) :
    hTermO (Finset.univ : Finset (ι × M)) w lam N q f ≤ hTermO (Finset.univ : Finset ι) w lam N q F := by
  unfold hTermO
  have hv : ∀ J, avgI (fun I => virtualOnce Finset.univ w f N I 0) J ≤ virtualOnce Finset.univ w F N J 0 := by
    intro J
    have := slot_dominated w (fresh_dominated h N) J []
    simpa [virtualOnce, avgL] using this
  exact creations_dominated lam hv q []

end FORS.Security.H0Avg
end

end

-- FORS/CoverBound/IndexFactor.lean
section

@[expose] public section

/-! **Mark averages of per-index functions.** A function of the views at one index depends on the
marks at that index only; averaged over independent uniform marks it becomes a function of the
number of views at the index. Sums and products of such functions over the indices average
termwise and factorwise. The same holds one level down, for marks that are tuples of independent
coordinates (a FORS mark: one leaf per tree). -/

open ENNReal

namespace FORS.Security.H0Avg

open FORS.Base.Domination FORS.Base.H0

/-! ### Averages over `n` uniform elements -/

section AvgN

variable {U : Type} [Fintype U] [Nonempty U]

/-- The average of `φ` over `n` independent uniform elements added to `X`. -/
noncomputable def avgN (φ : Multiset U → ℝ≥0∞) : ℕ → Multiset U → ℝ≥0∞
  | 0, X => φ X
  | n + 1, X => freshAvg Finset.univ fun u : U => avgN φ n (X + {u})

theorem avgN_mono {φ ψ : Multiset U → ℝ≥0∞} (h : ∀ X, φ X ≤ ψ X) : ∀ n X, avgN φ n X ≤ avgN ψ n X
  | 0, X => h X
  | n + 1, _ => freshAvg_mono _ fun _ _ => avgN_mono h n _

theorem avgN_add (φ ψ : Multiset U → ℝ≥0∞) : ∀ n X, avgN (fun Y => φ Y + ψ Y) n X = avgN φ n X + avgN ψ n X
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgN, avgN_add φ ψ n]
      exact freshAvg_add _ _ _

theorem avgN_const_mul (c : ℝ≥0∞) (φ : Multiset U → ℝ≥0∞) : ∀ n X, avgN (fun Y => c * φ Y) n X = c * avgN φ n X
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgN, avgN_const_mul c φ n]
      exact freshAvg_mul _ _ _

theorem avgN_const (c : ℝ≥0∞) : ∀ n X, avgN (fun _ : Multiset U => c) n X = c
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgN, avgN_const c n]
      exact freshAvg_const _ Finset.univ_nonempty c

end AvgN

/-! ### Marks at an index -/

section Marks

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [Nonempty M]

/-- The marks of the views at index `l`. -/
def marksAt (l : ι) (d : Multiset (ι × M)) : Multiset M := (d.filter fun v => v.1 = l).map Prod.snd

theorem marksAt_zero (l : ι) : marksAt l (0 : Multiset (ι × M)) = 0 := by simp [marksAt]

theorem marksAt_add_single (l l0 : ι) (m : M) (d : Multiset (ι × M)) :
    marksAt l (d + {(l0, m)}) = marksAt l d + if l0 = l then {m} else 0 := by
  unfold marksAt
  rw [Multiset.filter_add, Multiset.map_add]
  congr 1
  by_cases h : l0 = l
  · rw [ite_eq_left h, Multiset.filter_singleton, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, Multiset.filter_singleton, ite_eq_right h]
    rfl

theorem prod_update_split (F : ι → ℝ≥0∞) (l0 : ι) :
    ∏ l, F l = F l0 * ∏ l ∈ Finset.univ.erase l0, F l :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ l0)).symm

/-- **Products of per-index functions average factorwise.** -/
theorem avgL_prod_marks (φ : ι → Multiset M → ℝ≥0∞) :
    ∀ (L : List ι) (d0 : Multiset (ι × M)),
      avgL (fun d => ∏ l, φ l (marksAt l d)) L d0 = ∏ l, avgN (φ l) (L.count l) (marksAt l d0)
  | [], d0 => by simp [avgL, avgN]
  | l0 :: L, d0 => by
      simp only [avgL, avgL_prod_marks φ L]
      have hpt : ∀ m : M, ∏ l, avgN (φ l) (L.count l) (marksAt l (d0 + {(l0, m)})) =
          avgN (φ l0) (L.count l0) (marksAt l0 d0 + {m}) *
            ∏ l ∈ Finset.univ.erase l0, avgN (φ l) (L.count l) (marksAt l d0) := by
        intro m
        rw [prod_update_split _ l0, marksAt_add_single, ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [marksAt_add_single, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hl)), add_zero]
      simp only [hpt]
      rw [show (fun m : M => avgN (φ l0) (L.count l0) (marksAt l0 d0 + {m}) *
          ∏ l ∈ Finset.univ.erase l0, avgN (φ l) (L.count l) (marksAt l d0)) =
        fun m => (∏ l ∈ Finset.univ.erase l0, avgN (φ l) (L.count l) (marksAt l d0)) *
          avgN (φ l0) (L.count l0) (marksAt l0 d0 + {m}) from funext fun m => mul_comm _ _, freshAvg_mul,
        prod_update_split (fun l => avgN (φ l) ((l0 :: L).count l) (marksAt l d0)) l0,
        List.count_cons_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [List.count_cons, ite_eq_right (by simpa [beq_iff_eq] using (Ne.symm (Finset.ne_of_mem_erase hl))), add_zero]

/-- **Sums of per-index functions average termwise.** -/
theorem avgL_sum_marks (φ : ι → Multiset M → ℝ≥0∞) :
    ∀ (L : List ι) (d0 : Multiset (ι × M)),
      avgL (fun d => ∑ l, φ l (marksAt l d)) L d0 = ∑ l, avgN (φ l) (L.count l) (marksAt l d0)
  | [], d0 => by simp [avgL, avgN]
  | l0 :: L, d0 => by
      simp only [avgL, avgL_sum_marks φ L]
      rw [show (fun m : M => ∑ l, avgN (φ l) (L.count l) (marksAt l (d0 + {(l0, m)}))) =
          fun m => ∑ l, avgN (φ l) (L.count l) (marksAt l d0 + if l0 = l then {m} else 0) from
        funext fun m => by simp only [marksAt_add_single]]
      unfold freshAvg
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : l0 = l
      · subst h
        simp only [ite_true, List.count_cons_self, avgN]
        rfl
      · simp only [ite_eq_right h, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [List.count_cons, ite_eq_right (by simp [beq_iff_eq, h]), add_zero, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

/-- **Domination by separable count functions.** If `f` is below a sum plus a multiple of a
product of per-index functions, it is dominated by the corresponding count function of their
averages' majorants. -/
theorem dominated_of_split {f : Multiset (ι × M) → ℝ≥0∞} (g h : Multiset M → ℝ≥0∞) (A : ℝ≥0∞)
    (hf : ∀ d, f d ≤ ∑ l, g (marksAt l d) + A * ∏ l, h (marksAt l d))
    (gbar hbar : ℕ → ℝ≥0∞) (hg : ∀ n, avgN g n 0 ≤ gbar n) (hh : ∀ n, avgN h n 0 ≤ hbar n) :
    Dominated f (fun e => ∑ l, gbar (e.count l) + A * ∏ l, hbar (e.count l)) := by
  intro L
  refine le_trans (avgL_mono hf L 0) ?_
  rw [avgL_add, avgL_const_mul, avgL_sum_marks (fun _ => g), avgL_prod_marks (fun _ => h)]
  simp only [marksAt_zero, Multiset.coe_count]
  gcongr with l _ l _
  · exact hg _
  · exact hh _

end Marks

/-! ### Marks with independent coordinates -/

section Coords

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [Nonempty X]

theorem freshAvg_pi_prod (G : κ → X → ℝ≥0∞) :
    freshAvg (Finset.univ : Finset (κ → X)) (fun m => ∏ c, G c (m c)) =
      ∏ c, freshAvg (Finset.univ : Finset X) (G c) := by
  unfold freshAvg
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

/-- **Products over coordinates average factorwise.** -/
theorem avgN_prod_coords (ψ : κ → Multiset X → ℝ≥0∞) :
    ∀ n (X0 : Multiset (κ → X)),
      avgN (fun Ms => ∏ c, ψ c (Ms.map fun m => m c)) n X0 = ∏ c, avgN (ψ c) n (X0.map fun m => m c)
  | 0, X0 => rfl
  | n + 1, X0 => by
      simp only [avgN, avgN_prod_coords ψ n, Multiset.map_add, Multiset.map_singleton]
      rw [freshAvg_pi_prod (fun c x => avgN (ψ c) n (X0.map (fun m => m c) + {x}))]

end Coords

end FORS.Security.H0Avg
end

end

-- FORS/CoverBound/PerIndex.lean
section

@[expose] public section

/-! **From the FORS price to per-index moments.** The cover price of a multiset of disclosed views
is a sum over the indices of the probability that a uniform mark is covered by the marks at the
index, a product over the `k` trees of the per-tree cover fraction `φ`. The excess over a threshold
splits pointwise into per-index functions of the marks; their mark averages are
bounded by the first and second moments `E[y | n] = Ψ1(n)^k`, `E[y^2 | n] = Ψ2(n)^k`. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.Domination H0Avg

/-! ### A quadratic bound of the exponential -/

theorem exp_quad (z z1 : ℝ) (hz : 0 ≤ z) (hzz : z ≤ z1) (hz1 : 0 < z1) :
    Real.exp z ≤ 1 + z + (Real.exp z1 - 1 - z1) * (z / z1) ^ 2 := by
  have hser : ∀ x : ℝ, Real.exp x = 1 + x + ∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial := by
    intro x
    have he : Real.exp x = ∑' n : ℕ, x ^ n / n.factorial := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hs := Real.summable_pow_div_factorial x
    rw [he, ← hs.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  rw [hser z, hser z1]
  have hsz := (summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial z)
  have hsz1 := (summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial z1)
  have hle : ∑' n : ℕ, z ^ (n + 2) / (n + 2).factorial ≤ (z / z1) ^ 2 * ∑' n : ℕ, z1 ^ (n + 2) / (n + 2).factorial := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hsz (hsz1.mul_left _)
    have hzn : z ^ n ≤ z1 ^ n := pow_le_pow_left₀ hz hzz n
    have hfac : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hfac]
    calc z ^ (n + 2) = z ^ 2 * z ^ n := by ring
      _ ≤ z ^ 2 * z1 ^ n := by gcongr
      _ = z ^ 2 / z1 ^ 2 * z1 ^ (n + 2) := by field_simp; ring
  linarith [hle]

/-- The quadratic bound of the capped exponential. -/
theorem exp_min_le (θ c1 x : ℝ) (hθ : 0 < θ) (hc1 : 0 < c1) (hx : 0 ≤ x) :
    Real.exp (θ * min x c1) ≤ 1 + θ * x + (Real.exp (θ * c1) - 1 - θ * c1) / c1 ^ 2 * x ^ 2 := by
  have hz1 : 0 < θ * c1 := mul_pos hθ hc1
  have hA : 0 ≤ Real.exp (θ * c1) - 1 - θ * c1 := by linarith [Real.add_one_le_exp (θ * c1)]
  rcases le_total x c1 with h | h
  · rw [min_eq_left h]
    have := exp_quad (θ * x) (θ * c1) (by positivity) (by nlinarith) hz1
    calc Real.exp (θ * x) ≤ 1 + θ * x + (Real.exp (θ * c1) - 1 - θ * c1) * (θ * x / (θ * c1)) ^ 2 := this
      _ = _ := by field_simp
  · rw [min_eq_right h]
    have hx2 : c1 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hc1.le h 2
    calc Real.exp (θ * c1) = 1 + θ * c1 + (Real.exp (θ * c1) - 1 - θ * c1) / c1 ^ 2 * c1 ^ 2 := by
          field_simp; ring
      _ ≤ _ := by
          gcongr

/-! ### The per-tree cover fraction -/

/-- The target leaf is one of the disclosed leaves. -/
def CoverF (t : FLeaf) (Xs : Multiset FLeaf) : Prop := t ∈ Xs

open Classical in
/-- The per-tree cover fraction of a multiset of disclosed leaves. -/
noncomputable def φF (Xs : Multiset FLeaf) : ℝ≥0∞ :=
  freshAvg Finset.univ fun t : FLeaf => if CoverF t Xs then 1 else 0

/-- The cover probability of a multiset of disclosed marks at one index. -/
noncomputable def yM (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ := ∏ κ, φF (Ms.map fun m => m κ)

/-! ### The price at an index -/

theorem mem_marks_map (l : Fin (2 ^ subtreeHeight)) (d : Multiset View) (κ : FTree) (x : FLeaf) :
    x ∈ (marksAt l d).map (fun m => m κ) ↔ ∃ v ∈ d, v.1 = l ∧ v.2 κ = x := by
  unfold marksAt
  simp only [Multiset.map_map, Multiset.mem_map, Multiset.mem_filter, Function.comp]
  constructor
  · rintro ⟨v, ⟨hv, hl⟩, rfl⟩; exact ⟨v, hv, hl, rfl⟩
  · rintro ⟨v, hv, hl, rfl⟩; exact ⟨v, ⟨hv, hl⟩, rfl⟩

theorem coverAll_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (d : Multiset View) :
    CoverAll (l, τ) d ↔ ∀ κ, CoverF (τ κ) ((marksAt l d).map fun m => m κ) := by
  unfold CoverAll TreeCovered CoverF
  simp only [mem_marks_map]

/-- **The price is a sum over the indices.** -/
theorem price_decomp (d : Multiset View) :
    price d = ∑ l : Fin (2 ^ subtreeHeight), (landing * (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞)⁻¹) *
      yM (marksAt l d) := by
  classical
  unfold price
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, freshAvg_prod]
  have hw : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf), witness (l, τ) d =
      ∏ κ, if CoverF (τ κ) ((marksAt l d).map fun m => m κ) then 1 else 0 := by
    intro l τ
    unfold witness
    by_cases h : CoverAll (l, τ) d
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun κ _ => ite_eq_left ((coverAll_iff l τ d).1 h κ)).symm
    · rw [ite_eq_right h]
      rw [coverAll_iff] at h
      push Not at h
      obtain ⟨κ, hκ⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ κ) (ite_eq_right hκ)).symm
  simp only [hw]
  have hy : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg Finset.univ fun τ : FTree → FLeaf =>
      ∏ κ, if CoverF (τ κ) ((marksAt l d).map fun m => m κ) then (1 : ℝ≥0∞) else 0) = yM (marksAt l d) := by
    intro l
    rw [freshAvg_pi_prod (fun κ (t : FLeaf) => if CoverF t ((marksAt l d).map fun m => m κ) then (1 : ℝ≥0∞) else 0)]
    rfl
  simp only [hy]
  unfold freshAvg
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ### The per-tree moments as mark averages -/

theorem freshAvg_ofReal {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    freshAvg (Finset.univ : Finset α) (fun a => ENNReal.ofReal (g a)) = ENNReal.ofReal (avgR g) := by
  unfold freshAvg avgR
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun a _ => hg a), Finset.card_univ,
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]

theorem avgNR_nonneg {α : Type} [Fintype α] {φ : Multiset α → ℝ} (hφ : ∀ X, 0 ≤ φ X) :
    ∀ n X, 0 ≤ avgNR φ n X
  | 0, X => hφ X
  | n + 1, X => by
      unfold avgNR avgR
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun x _ => avgNR_nonneg hφ n (X + {x}))

theorem coverAvg_nonneg (X : Multiset FLeaf) : 0 ≤ avgR fun t : FLeaf => coverR t X := by
  unfold avgR
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ => coverR_nonneg t X)

/-- Mark averages of functions with real values. -/
theorem avgN_ofReal {α : Type} [Fintype α] [Nonempty α] (F : Multiset α → ℝ≥0∞) (R : Multiset α → ℝ)
    (hR : ∀ X, 0 ≤ R X) (hF : ∀ Xs, F Xs = ENNReal.ofReal (R Xs)) :
    ∀ n X0, avgN F n X0 = ENNReal.ofReal (avgNR R n X0)
  | 0, X0 => hF X0
  | n + 1, X0 => by
      simp only [avgN, avgN_ofReal F R hR hF n]
      rw [freshAvg_ofReal (fun v : α => avgNR R n (X0 + {v})) (fun v => avgNR_nonneg hR n _)]
      rfl

theorem φF_eq (Xs : Multiset FLeaf) : φF Xs = ENNReal.ofReal (avgR fun t : FLeaf => coverR t Xs) := by
  classical
  unfold φF
  have hpt : ∀ t : FLeaf, (if CoverF t Xs then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (coverR t Xs) := by
    intro t
    unfold coverR CoverF
    by_cases h : t ∈ Xs
    · rw [ite_eq_left h, ite_eq_left h, ENNReal.ofReal_one]
    · rw [ite_eq_right h, ite_eq_right h, ENNReal.ofReal_zero]
  simp only [hpt]
  exact freshAvg_ofReal _ (fun t => coverR_nonneg _ _)

theorem avgN_φF (n : ℕ) : avgN φF n 0 = ENNReal.ofReal (Ψ1R n) :=
  avgN_ofReal φF (fun X => avgR fun t : FLeaf => coverR t X) coverAvg_nonneg φF_eq n 0

theorem avgN_φF_sq (n : ℕ) : avgN (fun Xs => φF Xs ^ 2) n 0 = ENNReal.ofReal (Ψ2R n) :=
  avgN_ofReal (fun Xs => φF Xs ^ 2) (fun X => (avgR fun t : FLeaf => coverR t X) ^ 2)
    (fun X => sq_nonneg _) (fun Xs => by rw [φF_eq, ← ENNReal.ofReal_pow (coverAvg_nonneg _)]) n 0

theorem card_ftree : Fintype.card FTree = forsTrees := Fintype.card_fin _

/-- **`E[y | n] = Ψ1(n)^k`.** -/
theorem avgN_yM (n : ℕ) : avgN yM n 0 = ENNReal.ofReal (Ψ1R n) ^ forsTrees := by
  unfold yM
  rw [avgN_prod_coords (fun _ => φF) n 0]
  simp only [Multiset.map_zero, avgN_φF]
  rw [Finset.prod_const, Finset.card_univ, card_ftree]

/-- **`E[y^2 | n] = Ψ2(n)^k`.** -/
theorem avgN_yM_sq (n : ℕ) : avgN (fun Ms => yM Ms ^ 2) n 0 = ENNReal.ofReal (Ψ2R n) ^ forsTrees := by
  unfold yM
  simp only [← Finset.prod_pow]
  rw [avgN_prod_coords (fun _ Xs => φF Xs ^ 2) n 0]
  simp only [Multiset.map_zero, avgN_φF_sq]
  rw [Finset.prod_const, Finset.card_univ, card_ftree]

/-! ### The pointwise split of the excess -/

theorem φF_le_one (Xs : Multiset FLeaf) : φF Xs ≤ 1 := by
  classical
  unfold φF
  calc freshAvg Finset.univ (fun t : FLeaf => if CoverF t Xs then (1 : ℝ≥0∞) else 0)
      ≤ freshAvg Finset.univ (fun _ : FLeaf => (1 : ℝ≥0∞)) := freshAvg_mono _ fun t _ => by split_ifs <;> simp
    _ = 1 := freshAvg_const _ Finset.univ_nonempty 1

theorem yM_le_one (Ms : Multiset (FTree → FLeaf)) : yM Ms ≤ 1 :=
  Finset.prod_le_one fun _ _ => φF_le_one _

theorem yM_ne_top (Ms : Multiset (FTree → FLeaf)) : yM Ms ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Ms)

/-- The per-index weight `landing / L` of the cover probability. -/
noncomputable def κE : ℝ≥0∞ := landing * (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞)⁻¹

theorem κE_ne_top : κE ≠ ⊤ :=
  ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top landing_le_one)
    (ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero))

/-- The per-index excess part of the split. -/
noncomputable def gS (c1 : ℝ) (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ENNReal.ofReal (κE.toReal * (yM Ms).toReal - c1)

/-- The per-index Chernoff factor of the split. -/
noncomputable def hS (c1 θ : ℝ) (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ * min (κE.toReal * (yM Ms).toReal) c1))

/-- **The pointwise split** of the excess of the FORS price over a threshold. -/
theorem excess_le_split (b0 : ℝ≥0∞) (c c1 θ : ℝ) (hc : ENNReal.ofReal c ≤ b0) (hθ : 0 < θ) (d : Multiset View) :
    ForsPotential.excess b0 d ≤ ∑ l : Fin (2 ^ subtreeHeight), gS c1 (marksAt l d) +
      ENNReal.ofReal (Real.exp (-θ * c) / (Real.exp 1 * θ)) * ∏ l : Fin (2 ^ subtreeHeight), hS c1 θ (marksAt l d) := by
  unfold ForsPotential.excess
  rw [price_decomp]
  set y : Fin (2 ^ subtreeHeight) → ℝ := fun l => κE.toReal * (yM (marksAt l d)).toReal with hy
  have hsum : ∑ l : Fin (2 ^ subtreeHeight), (landing * (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞)⁻¹) *
      yM (marksAt l d) = ENNReal.ofReal (∑ l, y l) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hy, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal κE_ne_top,
      ENNReal.ofReal_toReal (yM_ne_top _)]
    rfl
  rw [hsum]
  calc ENNReal.ofReal (∑ l, y l) - b0 ≤ ENNReal.ofReal (∑ l, y l) - ENNReal.ofReal c := tsub_le_tsub_left hc _
    _ ≤ ENNReal.ofReal (∑ l, y l - c) := by
        rcases le_total c 0 with h0 | h0
        · rw [ENNReal.ofReal_of_nonpos h0, tsub_zero]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [← ENNReal.ofReal_sub _ h0]
    _ ≤ ENNReal.ofReal (∑ l, max (y l - c1) 0 +
          Real.exp (-θ * c) / (Real.exp 1 * θ) * ∏ l, Real.exp (θ * min (y l) c1)) :=
        ENNReal.ofReal_le_ofReal (FORS.Base.H0.split_real _ c c1 θ hθ)
    _ = _ := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun l _ => le_max_right _ _) (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun l _ => le_max_right _ _),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun l _ => by positivity)]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold gS
        rcases le_total (y l - c1) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]

/-! ### Bounds of the per-index parts by the moments -/

theorem gS_le_sq (c1 : ℝ) (hc1 : 0 < c1) (Ms : Multiset (FTree → FLeaf)) :
    gS c1 Ms ≤ ENNReal.ofReal (κE.toReal ^ 2 / (4 * c1)) * yM Ms ^ 2 := by
  unfold gS
  conv_rhs => rw [← ENNReal.ofReal_toReal (yM_ne_top Ms), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set x := κE.toReal * (yM Ms).toReal
  have : x - c1 ≤ x ^ 2 / (4 * c1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - 2 * c1)]
  calc x - c1 ≤ x ^ 2 / (4 * c1) := this
    _ = _ := by rw [show x = κE.toReal * (yM Ms).toReal from rfl]; ring

theorem gS_le_lin (c1 : ℝ) (hc1 : 0 < c1) (Ms : Multiset (FTree → FLeaf)) :
    gS c1 Ms ≤ ENNReal.ofReal κE.toReal * yM Ms := by
  unfold gS
  conv_rhs => rw [← ENNReal.ofReal_toReal (yM_ne_top Ms), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem hS_le_cap (c1 θ : ℝ) (hθ : 0 < θ) (Ms : Multiset (FTree → FLeaf)) :
    hS c1 θ Ms ≤ ENNReal.ofReal (Real.exp (θ * c1)) := by
  unfold hS
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ.le)

theorem hS_le_quad (c1 θ : ℝ) (hc1 : 0 < c1) (hθ : 0 < θ) (Ms : Multiset (FTree → FLeaf)) :
    hS c1 θ Ms ≤ 1 + ENNReal.ofReal (θ * κE.toReal) * yM Ms +
      ENNReal.ofReal ((Real.exp (θ * c1) - 1 - θ * c1) / c1 ^ 2 * κE.toReal ^ 2) * yM Ms ^ 2 := by
  unfold hS
  have hA : 0 ≤ (Real.exp (θ * c1) - 1 - θ * c1) / c1 ^ 2 := by
    have := Real.add_one_le_exp (θ * c1)
    exact div_nonneg (by linarith) (by positivity)
  have hy0 : 0 ≤ (yM Ms).toReal := ENNReal.toReal_nonneg
  have hk0 : 0 ≤ κE.toReal := ENNReal.toReal_nonneg
  conv_rhs => rw [← ENNReal.ofReal_toReal (yM_ne_top Ms), ← ENNReal.ofReal_pow hy0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := exp_min_le θ c1 (κE.toReal * (yM Ms).toReal) hθ hc1 (by positivity)
  calc _ ≤ _ := this
    _ = _ := by ring

end FORS.Security.H0
end

end

-- FORS/CoverBound/ClassLaw.lean
section

@[expose] public section

/-! **The class law of the cover probability at `n` views.** At an index with `n` views, each FORS
tree has `D ∈ {n, n - 1, ≤ n - 2}` distinct disclosed leaves, with the exact occupancy probabilities
`q0 = A^(n) / A^n` (all distinct), `q1 = C(n, 2) A^(n-1) / A^n` (one repeat) and `q2 = 1 - q0 - q1`.
The trees are independent, so the number `w` of trees with a repeat and the number `v ≤ w` of them
with more than one repeat follow the law `C(k, w) C(w, v) q0^(k-w) q1^(w-v) q2^v`. The cover
probability is at most the representative `κ n^(k-w) (n-1)^(w-v) (n-2)^v / A^k` of its class, and at
most the one of `(T, 0)` once `w ≥ T`; a monotone function of it averages to at most the sum over the
classes `w < T` and the overflow. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.Domination H0Avg

/-! ### The law in integers (what the kernel computes) -/

/-- The numerator over `A^n` of `q0`, all `n` leaves distinct: `A (A - 1) ⋯ (A - n + 1)`. -/
def lawW0 (a n : ℕ) : ℕ := (2 ^ a).descFactorial n

/-- The numerator over `A^n` of `q1`, exactly one repeat: `C(n, 2) A (A - 1) ⋯ (A - n + 2)`. -/
def lawW1 (a n : ℕ) : ℕ := n * (n - 1) / 2 * (2 ^ a).descFactorial (n - 1)

/-- The numerator over `A^n` of `q2`, more than one repeat. -/
def lawW2 (a n : ℕ) : ℕ := (2 ^ a) ^ n - lawW0 a n - lawW1 a n

/-- `C(n, r)` through factorials. -/
def chooseF (n r : ℕ) : ℕ := n.factorial / (r.factorial * (n - r).factorial)

/-- The numerator over `A^(n k)` of the weight of the class `(w, v)`. -/
def lawWt (k a n w v : ℕ) : ℕ :=
  chooseF k w * chooseF w v * lawW0 a n ^ (k - w) * lawW1 a n ^ (w - v) * lawW2 a n ^ v

/-- The numerator over `A^k` of the representative of the class `(w, v)`. -/
def lawY (k n w v : ℕ) : ℕ := n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v

/-- The classes `(w, v)`, `v ≤ w < T`. -/
def lawStates (T : ℕ) : List (ℕ × ℕ) :=
  (List.range T).flatMap fun w => (List.range (w + 1)).map fun v => (w, v)

/-- The numerator over `A^(n k)` of the total weight of the classes `w < T`. -/
def lawMass (k a n T : ℕ) : ℕ := ((lawStates T).map fun p => lawWt k a n p.1 p.2).sum

/-! ### The number of distinct leaves -/

/-- The number of distinct disclosed leaves of a tree. -/
def distinctD (Xs : Multiset FLeaf) : ℕ := Xs.toFinset.card

/-- `A⁻¹`, `A = 2^a` the number of leaves of a tree. -/
noncomputable def leafInv : ℝ≥0∞ := ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹

theorem φF_eq_distinct (Xs : Multiset FLeaf) : φF Xs = leafInv * (distinctD Xs : ℝ≥0∞) := by
  classical
  unfold φF freshAvg leafInv distinctD CoverF
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  have h : (Finset.univ.filter fun t : FLeaf => t ∈ Xs) = Xs.toFinset := by ext; simp
  rw [← h, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem φF_toReal (Xs : Multiset FLeaf) : (φF Xs).toReal = (distinctD Xs : ℝ) / leavesR := by
  rw [φF_eq_distinct, leafInv, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, leavesR]
  push_cast
  ring

theorem distinctD_le_card (Xs : Multiset FLeaf) : distinctD Xs ≤ Xs.card := Multiset.toFinset_card_le Xs

/-! ### The support bound -/

/-- **The support bound**: `y ≤ (n / A)^k` with `n` views. -/
theorem yM_toReal_le_card (Ms : Multiset (FTree → FLeaf)) :
    (yM Ms).toReal ≤ ((Ms.card : ℝ) / leavesR) ^ forsTrees := by
  unfold yM
  rw [ENNReal.toReal_prod]
  calc ∏ κ, (φF (Ms.map fun m => m κ)).toReal ≤ ∏ _κ : FTree, ((Ms.card : ℝ) / leavesR) := by
        refine Finset.prod_le_prod₀ (fun κ _ => ENNReal.toReal_nonneg) fun κ _ => ?_
        rw [φF_toReal]
        have h := distinctD_le_card (Ms.map fun m => m κ)
        rw [Multiset.card_map] at h
        have : (distinctD (Ms.map fun m => m κ) : ℝ) ≤ Ms.card := by exact_mod_cast h
        exact div_le_div_of_nonneg_right this leavesR_pos.le
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, card_ftree]

/-! ### The occupancy law of one tree -/

/-- One more uniform leaf: the distinct count stays at `d` with probability `d / A`. -/
noncomputable def topD (f : ℕ → ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  leafInv * ((d : ℝ≥0∞) * f d + ((2 ^ forsHeight - d : ℕ) : ℝ≥0∞) * f (d + 1))

theorem distinctD_add (X : Multiset FLeaf) (u : FLeaf) :
    distinctD (X + {u}) = if u ∈ X.toFinset then distinctD X else distinctD X + 1 := by
  classical
  unfold distinctD
  rw [Multiset.toFinset_add, Multiset.toFinset_singleton, Finset.union_comm, ← Finset.insert_eq]
  split_ifs with h
  · rw [Finset.insert_eq_of_mem h]
  · rw [Finset.card_insert_of_notMem h]

theorem freshAvg_distinct (g : ℕ → ℝ≥0∞) (X : Multiset FLeaf) :
    freshAvg Finset.univ (fun u : FLeaf => g (distinctD (X + {u}))) = topD g (distinctD X) := by
  classical
  unfold freshAvg topD leafInv
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [distinctD_add, apply_ite g]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun u : FLeaf => u ∈ X.toFinset) = X.toFinset := by ext; simp
  have h2 : (Finset.univ.filter fun u : FLeaf => u ∉ X.toFinset) = X.toFinsetᶜ := by ext; simp
  rw [h1, h2, Finset.card_compl, Fintype.card_fin]
  rfl

theorem avgN_distinct (f : ℕ → ℝ≥0∞) :
    ∀ n X, avgN (fun Xs => f (distinctD Xs)) n X = (topD^[n] f) (distinctD X)
  | 0, _ => rfl
  | n + 1, X => by
      simp only [avgN, avgN_distinct f n]
      rw [freshAvg_distinct, Function.iterate_succ_apply']

/-- The numerators over `A^n` of the law of the number of distinct leaves after `n` leaves. -/
def occW (A : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, d => d * occW A n d + if d = 0 then 0 else (A + 1 - d) * occW A n (d - 1)

theorem occW_succ (A n d : ℕ) :
    occW A (n + 1) d = d * occW A n d + if d = 0 then 0 else (A + 1 - d) * occW A n (d - 1) := rfl

theorem occW_gt (A : ℕ) : ∀ n d, n < d → occW A n d = 0
  | 0, d, h => by simp only [occW]; rw [ite_eq_right (by omega)]
  | n + 1, d, h => by
      rw [occW_succ, occW_gt A n d (by omega), occW_gt A n (d - 1) (by omega), ite_eq_right (by omega)]
      simp

theorem occW_self (A : ℕ) : ∀ n, occW A n n = A.descFactorial n
  | 0 => by simp [occW]
  | n + 1 => by
      rw [occW_succ, occW_gt A n (n + 1) (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, occW_self A n,
        Nat.descFactorial_succ, Nat.add_sub_add_right]
      ring

theorem occW_pred (A : ℕ) : ∀ n, occW A (n + 1) n = (n + 1).choose 2 * A.descFactorial n
  | 0 => by simp [occW]
  | n + 1 => by
      rw [occW_succ, ite_eq_right (by omega), Nat.add_sub_cancel, occW_self, occW_pred A n, Nat.descFactorial_succ,
        Nat.add_sub_add_right, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      ring

/-- **The occupancy law**: after `n` uniform leaves the distinct count is `d` with probability
`occW n d / A^n`. -/
theorem topD_iter_zero : ∀ n (f : ℕ → ℝ≥0∞), (topD^[n] f) 0 =
    ∑ d ∈ Finset.range (n + 1), (occW (2 ^ forsHeight) n d : ℝ≥0∞) * leafInv ^ n * f d
  | 0, f => by simp [occW]
  | n + 1, f => by
      rw [Function.iterate_succ_apply, topD_iter_zero n (topD f)]
      have h1 : ∀ d, (occW (2 ^ forsHeight) (n + 1) d : ℝ≥0∞) = (d : ℝ≥0∞) * occW (2 ^ forsHeight) n d +
          if d = 0 then 0 else ((2 ^ forsHeight + 1 - d : ℕ) : ℝ≥0∞) * occW (2 ^ forsHeight) n (d - 1) := by
        intro d
        rw [occW_succ]
        split_ifs <;> push_cast <;> ring
      simp only [h1, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun d => (d : ℝ≥0∞) * _ * _ * _), occW_gt _ n (n + 1) (by omega),
        Finset.sum_range_succ' (fun d => (if d = 0 then 0 else _) * _ * _)]
      simp only [ite_eq_left, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_zero,
        mul_zero, zero_mul, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold topD
      ring

/-! ### The three classes of a tree -/

/-- No repeat among the `n` leaves of a tree. -/
noncomputable def clsI0 (n : ℕ) (Xs : Multiset FLeaf) : ℝ≥0∞ := if distinctD Xs = n then 1 else 0

/-- Exactly one repeat. -/
noncomputable def clsI1 (n : ℕ) (Xs : Multiset FLeaf) : ℝ≥0∞ := if distinctD Xs = n - 1 then 1 else 0

/-- More than one repeat. -/
noncomputable def clsI2 (n : ℕ) (Xs : Multiset FLeaf) : ℝ≥0∞ :=
  if distinctD Xs ≠ n ∧ distinctD Xs ≠ n - 1 then 1 else 0

theorem distinctD_zero : distinctD (0 : Multiset FLeaf) = 0 := by simp [distinctD]

theorem avgN_ind (n e : ℕ) (he : e ≤ n) :
    avgN (fun Xs => if distinctD Xs = e then (1 : ℝ≥0∞) else 0) n 0 =
      (occW (2 ^ forsHeight) n e : ℝ≥0∞) * leafInv ^ n := by
  rw [avgN_distinct (fun d => if d = e then (1 : ℝ≥0∞) else 0) n 0, distinctD_zero, topD_iter_zero]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

theorem avgN_clsI0 (n : ℕ) : avgN (clsI0 n) n 0 = (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n := by
  rw [show clsI0 n = fun Xs => if distinctD Xs = n then (1 : ℝ≥0∞) else 0 from rfl, avgN_ind n n le_rfl,
    occW_self, lawW0]

theorem avgN_clsI1 (n : ℕ) (hn : 1 ≤ n) : avgN (clsI1 n) n 0 = (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n := by
  rw [show clsI1 n = fun Xs => if distinctD Xs = n - 1 then (1 : ℝ≥0∞) else 0 from rfl,
    avgN_ind n (n - 1) (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, occW_pred, lawW1, Nat.choose_two_right, Nat.add_sub_cancel]

theorem leafInv_ne_zero : leafInv ≠ 0 := by
  unfold leafInv; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

theorem leafInv_ne_top : leafInv ≠ ⊤ := by
  unfold leafInv; exact ENNReal.inv_ne_top.2 (by exact_mod_cast (Nat.two_pow_pos _).ne')

theorem pow_mul_leafInv (n : ℕ) : (((2 ^ forsHeight) ^ n : ℕ) : ℝ≥0∞) * leafInv ^ n = 1 := by
  rw [Nat.cast_pow, ← mul_pow, leafInv, ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.two_pow_pos _).ne')
    (ENNReal.natCast_ne_top _), one_pow]

theorem clsI_sum (n : ℕ) (hn : 1 ≤ n) (Xs : Multiset FLeaf) : clsI0 n Xs + clsI1 n Xs + clsI2 n Xs = 1 := by
  unfold clsI0 clsI1 clsI2
  by_cases h0 : distinctD Xs = n
  · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · by_cases h1 : distinctD Xs = n - 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega)]; simp
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left ⟨h0, h1⟩]; simp

theorem avgN_clsI_sum (n : ℕ) (hn : 1 ≤ n) :
    (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n + (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n +
      avgN (clsI2 n) n 0 = 1 := by
  rw [← avgN_clsI0, ← avgN_clsI1 n hn, ← avgN_add, ← avgN_add]
  simp only [clsI_sum n hn]
  exact avgN_const 1 n 0

theorem lawW01_le (n : ℕ) (hn : 1 ≤ n) : lawW0 forsHeight n + lawW1 forsHeight n ≤ (2 ^ forsHeight) ^ n := by
  have h := avgN_clsI_sum n hn
  have h' : ((lawW0 forsHeight n + lawW1 forsHeight n : ℕ) : ℝ≥0∞) * leafInv ^ n ≤
      (((2 ^ forsHeight) ^ n : ℕ) : ℝ≥0∞) * leafInv ^ n := by
    rw [pow_mul_leafInv, ← h, Nat.cast_add, add_mul]
    exact le_self_add
  exact_mod_cast (ENNReal.mul_le_mul_iff_left (pow_ne_zero _ leafInv_ne_zero) (pow_ne_top leafInv_ne_top)).1 h'

theorem avgN_clsI2 (n : ℕ) (hn : 1 ≤ n) : avgN (clsI2 n) n 0 = (lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n := by
  have h := avgN_clsI_sum n hn
  have hle := lawW01_le n hn
  rw [lawW2, Nat.sub_sub, ENNReal.natCast_sub, ENNReal.sub_mul (fun _ _ => pow_ne_top leafInv_ne_top),
    pow_mul_leafInv, Nat.cast_add, add_mul]
  refine ENNReal.eq_sub_of_add_eq (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (pow_ne_top leafInv_ne_top), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (pow_ne_top leafInv_ne_top)⟩) ?_
  rw [add_comm]
  exact h

/-! ### Counting the classes -/

theorem prod_three {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (t t2 : Finset ι) (ht : t2 ⊆ t)
    (x0 x1 x2 : M) :
    ∏ i, (if i ∈ t2 then x2 else if i ∈ t then x1 else x0) =
      x2 ^ t2.card * x1 ^ (t.card - t2.card) * x0 ^ (Fintype.card ι - t.card) := by
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const,
    Finset.filter_filter, Finset.filter_filter]
  have e1 : (Finset.univ.filter fun i => i ∈ t2) = t2 := by ext; simp
  have e2 : (Finset.univ.filter fun i => i ∉ t2 ∧ i ∈ t) = t \ t2 := by ext; simp [and_comm]
  have e3 : (Finset.univ.filter fun i => i ∉ t2 ∧ i ∉ t) = tᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact ⟨fun h => h.2, fun h => ⟨fun h2 => h (ht h2), h⟩⟩
  rw [e1, e2, e3, Finset.card_sdiff_of_subset ht, Finset.card_compl, mul_assoc]

theorem lawY_le_over (k n T w v : ℕ) (hTw : T ≤ w) (hwk : w ≤ k) (hvw : v ≤ w) :
    lawY k n w v ≤ lawY k n T 0 := by
  unfold lawY
  calc n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v ≤ n ^ (k - w) * (n - 1) ^ (w - v) * (n - 1) ^ v :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) v)
    _ = n ^ (k - w) * ((n - 1) ^ (w - T) * (n - 1) ^ T) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    _ ≤ n ^ (k - w) * (n ^ (w - T) * (n - 1) ^ T) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = n ^ (k - T) * (n - 1) ^ (T - 0) * (n - 2) ^ 0 := by
        rw [← mul_assoc, ← pow_add, pow_zero, mul_one, Nat.sub_zero]; congr 2; omega

theorem chooseF_eq (n r : ℕ) (h : r ≤ n) : chooseF n r = n.choose r :=
  (Nat.choose_eq_factorial_div_factorial h).symm

theorem list_sum_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ n,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, list_sum_range' f n, Finset.sum_range_succ]
      simp

theorem lawStates_sum {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) :
    ∀ T, ((lawStates T).map g).sum = ∑ w ∈ Finset.range T, ∑ v ∈ Finset.range (w + 1), g (w, v)
  | 0 => by simp [lawStates]
  | T + 1 => by
      rw [Finset.sum_range_succ, ← lawStates_sum g T, ← list_sum_range']
      simp [lawStates, List.range_succ, List.flatMap_append, List.map_flatMap, Function.comp_def]

/-- The class weights add up to `A^(n k)`. -/
theorem lawWt_total (k n : ℕ) (hn : 1 ≤ n) :
    ∑ w ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (w + 1), lawWt k forsHeight n w v =
      (2 ^ forsHeight) ^ (n * k) := by
  have hW : lawW0 forsHeight n + lawW1 forsHeight n + lawW2 forsHeight n = (2 ^ forsHeight) ^ n := by
    have := lawW01_le n hn; unfold lawW2; omega
  rw [pow_mul, ← hW, show lawW0 forsHeight n + lawW1 forsHeight n + lawW2 forsHeight n =
    (lawW2 forsHeight n + lawW1 forsHeight n) + lawW0 forsHeight n by ring, add_pow]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hw' := Finset.mem_range.1 hw
  have hv' := Finset.mem_range.1 hv
  unfold lawWt
  rw [chooseF_eq _ _ (by omega), chooseF_eq _ _ (by omega)]
  simp only [Nat.cast_id]
  ring

/-! ### Averages over multisets of a given size -/

theorem avgN_mono_card {U : Type} [Fintype U] [Nonempty U] {φ ψ : Multiset U → ℝ≥0∞} :
    ∀ n X0, (∀ X : Multiset U, X.card = n + X0.card → φ X ≤ ψ X) → avgN φ n X0 ≤ avgN ψ n X0
  | 0, X0, h => h X0 (by simp)
  | n + 1, X0, h => freshAvg_mono _ fun u _ => avgN_mono_card n _ fun X hX => h X (by
      rw [hX, Multiset.card_add, Multiset.card_singleton]; omega)

theorem avgN_finset_sum {U β : Type} [Fintype U] [Nonempty U] (s : Finset β) (φ : β → Multiset U → ℝ≥0∞) :
    ∀ n X, avgN (fun Y => ∑ b ∈ s, φ b Y) n X = ∑ b ∈ s, avgN (φ b) n X
  | 0, _ => rfl
  | n + 1, X => by
      simp only [avgN, avgN_finset_sum s φ n]
      unfold freshAvg
      rw [Finset.sum_comm, Finset.mul_sum]

/-! ### The expansion over the classes -/

/-- The factor of a tree in the expansion over the classes: more than one repeat on `t2`, one repeat
on `t \ t2`, none off `t`. -/
noncomputable def clsPsi (n : ℕ) (t t2 : Finset FTree) (κ : FTree) : Multiset FLeaf → ℝ≥0∞ :=
  if κ ∈ t2 then clsI2 n else if κ ∈ t then clsI1 n else clsI0 n

/-- The representative of the class `(w, v)`, the one of `(T, 0)` once `w ≥ T`. -/
noncomputable def clsRep (n T w v : ℕ) : ℝ :=
  κE.toReal * ((if w < T then lawY forsTrees n w v else lawY forsTrees n T 0 : ℕ) : ℝ) / leavesR ^ forsTrees

/-- **Pointwise**: with `n` views, `F(y)` is at most the sum over the classes of `F` at their
representatives times the indicator of the class. -/
theorem classLaw_pointwise (n T : ℕ) (F : ℝ → ℝ) (hFm : Monotone F)
    (Ms : Multiset (FTree → FLeaf)) (hMs : Ms.card = n) :
    ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) ≤
      ∑ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset,
        ENNReal.ofReal (F (clsRep n T t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) := by
  classical
  have hD : ∀ κ, distinctD (Ms.map fun m => m κ) ≤ n := fun κ => by
    have := distinctD_le_card (Ms.map fun m => m κ); rwa [Multiset.card_map, hMs] at this
  set t := Finset.univ.filter fun κ => distinctD (Ms.map fun m => m κ) ≠ n with htdef
  set t2 := Finset.univ.filter fun κ =>
    distinctD (Ms.map fun m => m κ) ≠ n ∧ distinctD (Ms.map fun m => m κ) ≠ n - 1 with ht2def
  have ht2 : t2 ⊆ t := fun κ h => by
    simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.1
  have hprod : ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) = 1 := by
    refine Finset.prod_eq_one fun κ _ => ?_
    unfold clsPsi
    by_cases h2 : κ ∈ t2
    · rw [ite_eq_left h2]
      simp only [t2, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      unfold clsI2; exact ite_eq_left h2
    · rw [ite_eq_right h2]
      by_cases h1 : κ ∈ t
      · rw [ite_eq_left h1]
        simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        unfold clsI1; exact ite_eq_left (by by_contra h; exact h2 ⟨h1, h⟩)
      · rw [ite_eq_right h1]
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
        unfold clsI0; exact ite_eq_left h1
  have hr : ∀ κ, distinctD (Ms.map fun m => m κ) ≤ if κ ∈ t2 then n - 2 else if κ ∈ t then n - 1 else n := by
    intro κ
    have := hD κ
    split_ifs with h2 h1
    · simp only [t2, Finset.mem_filter, Finset.mem_univ, true_and] at h2; omega
    · simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    · exact this
  have hY : lawY forsTrees n t.card t2.card = ∏ κ, (if κ ∈ t2 then n - 2 else if κ ∈ t then n - 1 else n) := by
    rw [prod_three t t2 ht2, card_ftree, lawY]; ring
  have hy : (yM Ms).toReal ≤ ((lawY forsTrees n t.card t2.card : ℕ) : ℝ) / leavesR ^ forsTrees := by
    unfold yM
    rw [ENNReal.toReal_prod]
    calc ∏ κ, (φF (Ms.map fun m => m κ)).toReal = ∏ κ, ((distinctD (Ms.map fun m => m κ) : ℝ) / leavesR) :=
          Finset.prod_congr rfl fun κ _ => φF_toReal _
      _ ≤ ∏ κ, (((if κ ∈ t2 then n - 2 else if κ ∈ t then n - 1 else n : ℕ) : ℝ) / leavesR) :=
          Finset.prod_le_prod₀ (fun _ _ => div_nonneg (Nat.cast_nonneg _) leavesR_pos.le) fun κ _ =>
            div_le_div_of_nonneg_right (by exact_mod_cast hr κ) leavesR_pos.le
      _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, card_ftree, hY, Nat.cast_prod]
  have hrep : lawY forsTrees n t.card t2.card ≤
      if t.card < T then lawY forsTrees n t.card t2.card else lawY forsTrees n T 0 := by
    split_ifs with h
    · exact le_rfl
    · exact lawY_le_over _ _ _ _ _ (by omega)
        (by have := Finset.card_le_univ t; rwa [card_ftree] at this) (Finset.card_le_card ht2)
  have hF : F (κE.toReal * (yM Ms).toReal) ≤ F (clsRep n T t.card t2.card) := by
    apply hFm
    unfold clsRep
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (hy.trans (div_le_div_of_nonneg_right ?_ (pow_pos leavesR_pos _).le)) ENNReal.toReal_nonneg
    exact_mod_cast hrep
  calc ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))
      ≤ ENNReal.ofReal (F (clsRep n T t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) := by
        rw [hprod, mul_one]; exact ENNReal.ofReal_le_ofReal hF
    _ ≤ ∑ t2' ∈ t.powerset, ENNReal.ofReal (F (clsRep n T t.card t2'.card)) *
          ∏ κ, clsPsi n t t2' κ (Ms.map fun m => m κ) :=
        Finset.single_le_sum (f := fun t2' => ENNReal.ofReal (F (clsRep n T t.card t2'.card)) *
          ∏ κ, clsPsi n t t2' κ (Ms.map fun m => m κ)) (fun _ _ => bot_le) (Finset.mem_powerset.2 ht2)
    _ ≤ _ :=
        Finset.single_le_sum (f := fun t' => ∑ t2' ∈ t'.powerset, ENNReal.ofReal (F (clsRep n T t'.card t2'.card)) *
          ∏ κ, clsPsi n t' t2' κ (Ms.map fun m => m κ)) (fun _ _ => bot_le)
          (Finset.mem_powerset.2 (Finset.subset_univ t))

/-! ### The class law -/

/-- **The class law.** For `F` monotone and nonnegative, the average of `F(y)` over `n ≥ 2` views is
at most the sum over the classes `w < T` of their weights times `F` at their representatives, plus
the rest of the mass times `F` at the representative of `(T, 0)`. -/
theorem avgN_classLaw (k a n T : ℕ) (hk : forsTrees = k) (ha : forsHeight = a) (hn : 2 ≤ n)
    (hT : T ≤ k) (F : ℝ → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFm : Monotone F) :
    avgN (fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))) n 0 ≤
      ENNReal.ofReal ((((lawStates T).map fun p =>
          (lawWt k a n p.1 p.2 : ℝ) * F (κE.toReal * (lawY k n p.1 p.2 : ℝ) / (2 ^ a : ℝ) ^ k)).sum +
        (((2 ^ a) ^ (n * k) - lawMass k a n T : ℕ) : ℝ) * F (κE.toReal * (lawY k n T 0 : ℝ) / (2 ^ a : ℝ) ^ k)) /
        ((2 ^ a : ℝ) ^ (n * k))) := by
  subst hk ha
  have hn1 : 1 ≤ n := by omega
  set L : ℝ := (2 : ℝ) ^ forsHeight with hL
  have hL0 : 0 < L := by positivity
  -- pointwise, then average over the views
  have h1 : avgN (fun Ms : Multiset (FTree → FLeaf) => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))) n 0 ≤
      avgN (fun Ms : Multiset (FTree → FLeaf) => ∑ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset,
        ENNReal.ofReal (F (clsRep n T t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ)) n 0 := by
    refine avgN_mono_card n 0 fun X hX => classLaw_pointwise n T F hFm X ?_
    rw [hX, Multiset.card_zero, add_zero]
  refine h1.trans (le_of_eq ?_)
  simp only [avgN_finset_sum, avgN_const_mul, avgN_prod_coords, Multiset.map_zero]
  have hpsi : ∀ (t t2 : Finset FTree) (κ : FTree), avgN (clsPsi n t t2 κ) n 0 =
      if κ ∈ t2 then (lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n else if κ ∈ t then
        (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n else (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n := by
    intro t t2 κ
    unfold clsPsi
    split_ifs
    · exact avgN_clsI2 n hn1
    · exact avgN_clsI1 n hn1
    · exact avgN_clsI0 n
  simp only [hpsi]
  -- the term of the classes `(w, v)`
  set G : ℕ → ℕ → ℝ≥0∞ := fun w v => ENNReal.ofReal (F (clsRep n T w v)) *
    (((lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ v * ((lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ (w - v) *
      ((lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ (forsTrees - w)) with hG
  have e0 : ∀ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset, ENNReal.ofReal (F (clsRep n T t.card t2.card)) *
      ∏ κ, (if κ ∈ t2 then (lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n else if κ ∈ t then
        (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n else (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n) =
      ∑ v ∈ Finset.range (t.card + 1), t.card.choose v • G t.card v := by
    intro t _
    rw [← Finset.sum_powerset_apply_card (G t.card)]
    refine Finset.sum_congr rfl fun t2 ht2 => ?_
    rw [prod_three t t2 (Finset.mem_powerset.1 ht2), card_ftree]
  rw [Finset.sum_congr rfl e0,
    Finset.sum_powerset_apply_card (fun w => ∑ v ∈ Finset.range (w + 1), w.choose v • G w v),
    Finset.card_univ, card_ftree]
  -- the weights
  have hp : ∀ w v, v ≤ w → w ≤ forsTrees → forsTrees.choose w • (w.choose v • G w v) =
      (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
        ENNReal.ofReal (F (clsRep n T w v)) := by
    intro w v hvw hwk
    have e : (leafInv ^ n) ^ v * (leafInv ^ n) ^ (w - v) * (leafInv ^ n) ^ (forsTrees - w) =
        leafInv ^ (n * forsTrees) := by
      rw [← pow_add, ← pow_add, ← pow_mul]; congr 2; omega
    rw [hG, lawWt, chooseF_eq _ _ hwk, chooseF_eq _ _ hvw, ← e]
    simp only [nsmul_eq_mul, mul_pow]
    push_cast
    ring
  have hsum : ∀ w ∈ Finset.range (forsTrees + 1), forsTrees.choose w • ∑ v ∈ Finset.range (w + 1), w.choose v • G w v =
      ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
        ENNReal.ofReal (F (clsRep n T w v)) := by
    intro w hw
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv => hp w v (by have := Finset.mem_range.1 hv; omega)
      (by have := Finset.mem_range.1 hw; omega)
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_range_add_sum_Ico _ (by omega : T ≤ forsTrees + 1)]
  -- the overflow
  set FT : ℝ := F (κE.toReal * (lawY forsTrees n T 0 : ℝ) / L ^ forsTrees) with hFT
  have hover : ∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1),
      (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (clsRep n T w v)) =
      (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n T : ℕ) : ℝ≥0∞) *
        leafInv ^ (n * forsTrees) * ENNReal.ofReal FT := by
    have hrep : ∀ w ∈ Finset.Ico T (forsTrees + 1), ∀ v, clsRep n T w v = κE.toReal * (lawY forsTrees n T 0 : ℝ) /
        L ^ forsTrees := by
      intro w hw v
      rw [clsRep, ite_eq_right (by have := Finset.mem_Ico.1 hw; omega), hL, leavesR]
    have hmass : ∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1), lawWt forsTrees forsHeight n w v =
        (2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n T := by
      have h := lawWt_total forsTrees n hn1
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : T ≤ forsTrees + 1)] at h
      rw [lawMass, lawStates_sum (fun p => lawWt forsTrees forsHeight n p.1 p.2)]
      dsimp only
      omega
    rw [← hmass, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hrep w hw v]
  rw [hover]
  -- to reals
  have hLi : leafInv ^ (n * forsTrees) = ENNReal.ofReal (1 / L ^ (n * forsTrees)) := by
    rw [leafInv, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div, ← ENNReal.inv_pow,
      ENNReal.ofReal_pow hL0.le, hL, ENNReal.ofReal_pow (by norm_num)]
    push_cast
    rw [ENNReal.ofReal_ofNat]
  have key : ∀ (x : ℕ) (y : ℝ), (x : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F y) =
      ENNReal.ofReal ((x : ℝ) * F y * (1 / L ^ (n * forsTrees))) := by
    intro x y
    rw [hLi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    ring_nf
  have hrep' : ∀ w ∈ Finset.range T, ∀ v, clsRep n T w v = κE.toReal * (lawY forsTrees n w v : ℝ) /
      L ^ forsTrees := by
    intro w hw v
    rw [clsRep, ite_eq_left (Finset.mem_range.1 hw), hL, leavesR]
  have hnn : ∀ (x : ℕ) (y : ℝ), 0 ≤ (x : ℝ) * F y * (1 / L ^ (n * forsTrees)) := fun x y =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF0 y)) (by positivity)
  simp only [key]
  rw [hFT, key]
  have hin : ∀ w ∈ Finset.range T, ∑ v ∈ Finset.range (w + 1),
      ENNReal.ofReal ((lawWt forsTrees forsHeight n w v : ℝ) * F (clsRep n T w v) * (1 / L ^ (n * forsTrees))) =
      ENNReal.ofReal (∑ v ∈ Finset.range (w + 1),
        (lawWt forsTrees forsHeight n w v : ℝ) * F (clsRep n T w v) * (1 / L ^ (n * forsTrees))) :=
    fun w _ => (ENNReal.ofReal_sum_of_nonneg fun v _ => hnn _ _).symm
  rw [Finset.sum_congr rfl hin, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => Finset.sum_nonneg fun v _ => hnn _ _),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun v _ => hnn _ _) (hnn _ _)]
  congr 1
  rw [lawStates_sum (fun p => (lawWt forsTrees forsHeight n p.1 p.2 : ℝ) *
    F (κE.toReal * (lawY forsTrees n p.1 p.2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)), add_div, Finset.sum_div]
  dsimp only
  congr 1
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hrep' w hw v, mul_one_div]
  · rw [mul_one_div]

end FORS.Security.H0
end

end

-- FORS/CoverBound/HTerm.lean
section

@[expose] public section

/-! **The FORS H-term.** With per-index majorants `ḡ ≥ E[g(y) | n]` and `h̄ ≥ E[h(y) | n]` that
are increasing and convex in the number of views `n`, the separable count function
`Σ_l ḡ(k_l) + A Π_l h̄(k_l)` is a good count function; averaging out the marks and the Poisson
domination of the one-coin H-term give
`H ≤ L E_μ[ḡ] + A E_μ[h̄]^L`. -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.Domination FORS.Base.H0 H0Avg

/-! ### Separable good count functions -/

/-- Monotone, convex along every coordinate, finite, with at most exponential growth. -/
structure SepGood (g : ℕ → ℝ≥0∞) : Prop where
  mono : Monotone g
  convex : ∀ n, g (n + 1) + g (n + 1) ≤ g (n + 2) + g n
  growth : ∃ C : ℝ≥0, ∀ n, g n ≤ (C : ℝ≥0∞) * 2 ^ n

theorem cross_le {a a' b b' : ℝ≥0∞} (ha : a ≤ a') (hb : b ≤ b') :
    a' * b + a * b' ≤ a' * b' + a * b := by
  obtain ⟨δ, rfl⟩ := le_iff_exists_add.1 ha
  obtain ⟨ε, rfl⟩ := le_iff_exists_add.1 hb
  calc (a + δ) * b + a * (b + ε) = a * b + δ * b + a * b + a * ε := by ring
    _ ≤ a * b + δ * b + a * b + a * ε + δ * ε := le_self_add
    _ = _ := by ring

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem prod_split_two (f : ι → ℝ≥0∞) {i j : ι} (hij : i ≠ j) :
    ∏ l, f l = f i * f j * ∏ l ∈ (Finset.univ.erase i).erase j, f l := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩), mul_assoc]

theorem prod_split_one (f : ι → ℝ≥0∞) (i : ι) : ∏ l, f l = f i * ∏ l ∈ Finset.univ.erase i, f l :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

/-- **Separable count functions are good.** -/
theorem sep_countGood {g h : ℕ → ℝ≥0∞} (hg : SepGood g) (hh : SepGood h) (A : ℝ≥0∞) (hA : A ≠ ⊤) :
    CountGood (fun k : ι → ℕ => ∑ l, g (k l) + A * ∏ l, h (k l)) where
  mono := by
    intro k k' hk
    simp only
    gcongr with l _ l _
    · exact hg.mono (hk l)
    · exact hh.mono (hk l)
  super := by
    intro k i j hij
    simp only [Pi.add_apply, Pi.single_apply]
    -- the sums
    have hsum : ∑ l, g (k l + if l = i then 1 else 0) + ∑ l, g (k l + if l = j then 1 else 0) =
        ∑ l, g (k l + (if l = i then 1 else 0) + if l = j then 1 else 0) + ∑ l, g (k l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hi : l = i
      · subst hi; simp [hij]
      · by_cases hj : l = j
        · subst hj; simp [hi, add_comm]
        · simp [hi, hj]
    -- the products
    have hprod : (∏ l, h (k l + if l = i then 1 else 0)) + ∏ l, h (k l + if l = j then 1 else 0) ≤
        (∏ l, h (k l + (if l = i then 1 else 0) + if l = j then 1 else 0)) + ∏ l, h (k l) := by
      rw [prod_split_two _ hij, prod_split_two _ hij, prod_split_two _ hij, prod_split_two _ hij]
      have hR : ∀ (e : ι → ℕ), (∀ l, l ≠ i → l ≠ j → e l = k l) →
          ∏ l ∈ (Finset.univ.erase i).erase j, h (e l) = ∏ l ∈ (Finset.univ.erase i).erase j, h (k l) := by
        intro e he
        refine Finset.prod_congr rfl fun l hl => ?_
        have hl' := Finset.mem_erase.1 hl
        have hl'' := Finset.mem_erase.1 hl'.2
        rw [he l hl''.1 hl'.1]
      rw [hR (fun l => k l + if l = i then 1 else 0) (fun l hi hj => by simp [hi]),
        hR (fun l => k l + if l = j then 1 else 0) (fun l hi hj => by simp [hj]),
        hR (fun l => k l + (if l = i then 1 else 0) + if l = j then 1 else 0) (fun l hi hj => by simp [hi, hj])]
      simp only [ite_true, ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero]
      set R := ∏ l ∈ (Finset.univ.erase i).erase j, h (k l)
      have hc := cross_le (hh.mono (Nat.le_succ (k i))) (hh.mono (Nat.le_succ (k j)))
      calc h (k i + 1) * h (k j) * R + h (k i) * h (k j + 1) * R =
            (h (k i + 1) * h (k j) + h (k i) * h (k j + 1)) * R := by ring
        _ ≤ (h (k i + 1) * h (k j + 1) + h (k i) * h (k j)) * R := mul_le_mul_left hc R
        _ = _ := by ring
    calc (∑ l, g (k l + if l = i then 1 else 0) + A * ∏ l, h (k l + if l = i then 1 else 0)) +
          (∑ l, g (k l + if l = j then 1 else 0) + A * ∏ l, h (k l + if l = j then 1 else 0)) =
        (∑ l, g (k l + if l = i then 1 else 0) + ∑ l, g (k l + if l = j then 1 else 0)) +
          A * ((∏ l, h (k l + if l = i then 1 else 0)) + ∏ l, h (k l + if l = j then 1 else 0)) := by ring
      _ ≤ (∑ l, g (k l + (if l = i then 1 else 0) + if l = j then 1 else 0) + ∑ l, g (k l)) +
          A * ((∏ l, h (k l + (if l = i then 1 else 0) + if l = j then 1 else 0)) + ∏ l, h (k l)) := by
        rw [hsum]
        exact add_le_add le_rfl (mul_le_mul_right hprod A)
      _ = _ := by ring
  convex := by
    intro k i
    simp only [Pi.add_apply, Pi.single_apply]
    have hsum : ∑ l, g (k l + if l = i then 1 else 0) + ∑ l, g (k l + if l = i then 1 else 0) ≤
        ∑ l, g (k l + (if l = i then 1 else 0) + if l = i then 1 else 0) + ∑ l, g (k l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hi : l = i
      · subst hi
        simp only [ite_true]
        exact hg.convex (k l)
      · simp [hi]
    have hprod : (∏ l, h (k l + if l = i then 1 else 0)) + ∏ l, h (k l + if l = i then 1 else 0) ≤
        (∏ l, h (k l + (if l = i then 1 else 0) + if l = i then 1 else 0)) + ∏ l, h (k l) := by
      rw [prod_split_one _ i, prod_split_one _ i, prod_split_one _ i]
      have hR : ∀ (e : ι → ℕ), (∀ l, l ≠ i → e l = k l) →
          ∏ l ∈ Finset.univ.erase i, h (e l) = ∏ l ∈ Finset.univ.erase i, h (k l) := by
        intro e he
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [he l (Finset.mem_erase.1 hl).1]
      rw [hR (fun l => k l + if l = i then 1 else 0) (fun l hi => by simp [hi]),
        hR (fun l => k l + (if l = i then 1 else 0) + if l = i then 1 else 0) (fun l hi => by simp [hi])]
      simp only [ite_true]
      set R := ∏ l ∈ Finset.univ.erase i, h (k l)
      calc h (k i + 1) * R + h (k i + 1) * R = (h (k i + 1) + h (k i + 1)) * R := by ring
        _ ≤ (h (k i + 2) + h (k i)) * R := mul_le_mul_left (hh.convex (k i)) R
        _ = _ := by ring
    calc (∑ l, g (k l + if l = i then 1 else 0) + A * ∏ l, h (k l + if l = i then 1 else 0)) +
          (∑ l, g (k l + if l = i then 1 else 0) + A * ∏ l, h (k l + if l = i then 1 else 0)) =
        (∑ l, g (k l + if l = i then 1 else 0) + ∑ l, g (k l + if l = i then 1 else 0)) +
          A * ((∏ l, h (k l + if l = i then 1 else 0)) + ∏ l, h (k l + if l = i then 1 else 0)) := by ring
      _ ≤ (∑ l, g (k l + (if l = i then 1 else 0) + if l = i then 1 else 0) + ∑ l, g (k l)) +
          A * ((∏ l, h (k l + (if l = i then 1 else 0) + if l = i then 1 else 0)) + ∏ l, h (k l)) :=
        add_le_add hsum (mul_le_mul_right hprod A)
      _ = _ := by ring
  growth := by
    obtain ⟨Cg, hCg⟩ := hg.growth
    obtain ⟨Ch, hCh⟩ := hh.growth
    refine ⟨Fintype.card ι * Cg + A.toNNReal * Ch ^ Fintype.card ι, 2, fun k => ?_⟩
    have hpow : ∀ l, (2 : ℝ≥0∞) ^ k l ≤ 2 ^ ∑ l', k l' := fun l =>
      pow_le_pow_right₀ (by norm_num) (Finset.single_le_sum (fun l' _ => Nat.zero_le (k l')) (Finset.mem_univ l))
    have h1 : ∑ l, g (k l) ≤ (Fintype.card ι : ℝ≥0∞) * Cg * 2 ^ ∑ l, k l := by
      calc ∑ l, g (k l) ≤ ∑ _l : ι, (Cg : ℝ≥0∞) * 2 ^ ∑ l', k l' :=
            Finset.sum_le_sum fun l _ => le_trans (hCg _) (mul_le_mul_right (hpow l) _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h2 : ∏ l, h (k l) ≤ (Ch : ℝ≥0∞) ^ Fintype.card ι * 2 ^ ∑ l, k l := by
      calc ∏ l, h (k l) ≤ ∏ l, (Ch : ℝ≥0∞) * 2 ^ k l := Finset.prod_le_prod fun l _ => hCh _
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum]
    calc ∑ l, g (k l) + A * ∏ l, h (k l) ≤ (Fintype.card ι : ℝ≥0∞) * Cg * 2 ^ ∑ l, k l +
          A * ((Ch : ℝ≥0∞) ^ Fintype.card ι * 2 ^ ∑ l, k l) := add_le_add h1 (mul_le_mul_right h2 A)
      _ = ((Fintype.card ι * Cg + A.toNNReal * Ch ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞) * ((2 : ℝ≥0) : ℝ≥0∞) ^ ∑ l, k l := by
        push_cast
        rw [ENNReal.coe_toNNReal hA]
        ring

theorem poisIID_sep (μ : ℝ≥0) (g h : ℕ → ℝ≥0∞) (A : ℝ≥0∞) :
    poisIID μ (fun k : ι → ℕ => ∑ l, g (k l) + A * ∏ l, h (k l)) 0 =
      (Fintype.card ι : ℝ≥0∞) * poisMean μ g + A * poisMean μ h ^ Fintype.card ι := by
  unfold poisIID
  rw [poisList_add, poisList_const_mul, ← poisIID, ← poisIID, poisIID_sepSum, poisIID_sepProd]

omit [DecidableEq ι] in
theorem uniformIndex_id [DecidableEq ι] : UniformIndex (id : ι → ι) Finset.univ := by
  intro g
  unfold freshAvg
  rw [Finset.card_univ]
  rfl

theorem cnt_id (e : Multiset ι) (l : ι) : cnt id e l = e.count l := by
  unfold cnt
  rw [Multiset.count_eq_card_filter_eq]
  congr 1
  exact Multiset.filter_congr fun x _ => by simp [eq_comm]

/-- **The FORS H-term.** -/
theorem hTermO_fors_le (w lam : ℝ≥0∞) (hw : w ≤ 1) (hlam : lam ≤ 1) (N q : ℕ) (b0 : ℝ≥0∞) (c c1 θ : ℝ)
    (hc : ENNReal.ofReal c ≤ b0) (hθ : 0 < θ) (gbar hbar : ℕ → ℝ≥0∞) (hgG : SepGood gbar) (hhG : SepGood hbar)
    (hg : ∀ n, avgN (gS c1) n 0 ≤ gbar n) (hh : ∀ n, avgN (hS c1 θ) n 0 ≤ hbar n)
    (α γ : ℝ≥0) (hα : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * α = 1)
    (hγ : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * γ = lam * w) (μ : ℝ≥0)
    (hμ : (N : ℝ≥0) * α + (q : ℝ≥0) * γ ≤ μ) :
    hTermO (Finset.univ : Finset View) w lam N q (ForsPotential.excess b0) ≤
      (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * poisMean μ gbar +
        ENNReal.ofReal (Real.exp (-θ * c) / (Real.exp 1 * θ)) * poisMean μ hbar ^ Fintype.card (Fin (2 ^ subtreeHeight)) := by
  set A := ENNReal.ofReal (Real.exp (-θ * c) / (Real.exp 1 * θ)) with hAdef
  have hdom : Dominated (ForsPotential.excess b0) (fun e : Multiset (Fin (2 ^ subtreeHeight)) =>
      ∑ l, gbar (e.count l) + A * ∏ l, hbar (e.count l)) :=
    dominated_of_split (gS c1) (hS c1 θ) A (fun d => excess_le_split b0 c c1 θ hc hθ d) gbar hbar hg hh
  refine le_trans (hTermO_le_of_dominated w lam N q hdom) ?_
  have hcnt : (fun e : Multiset (Fin (2 ^ subtreeHeight)) => ∑ l, gbar (e.count l) + A * ∏ l, hbar (e.count l)) =
      fun e => (fun k : Fin (2 ^ subtreeHeight) → ℕ => ∑ l, gbar (k l) + A * ∏ l, hbar (k l)) (cnt id e) := by
    funext e
    simp only [cnt_id]
  rw [hcnt]
  refine le_trans (hTermO_le_poisIID_of_le id Finset.univ uniformIndex_id
    (sep_countGood hgG hhG A ENNReal.ofReal_ne_top) w lam hw hlam α γ hα hγ N q μ hμ) (le_of_eq ?_)
  exact poisIID_sep μ gbar hbar A

/-! ### Count functions of the split by big indices -/

theorem countGood_add {G H : (ι → ℕ) → ℝ≥0∞} (hG : CountGood G) (hH : CountGood H) :
    CountGood (fun k => G k + H k) where
  mono := fun k k' hk => add_le_add (hG.mono hk) (hH.mono hk)
  super := fun k i j hij => by
    have h1 := hG.super k i j hij
    have h2 := hH.super k i j hij
    calc G (k + Pi.single i 1) + H (k + Pi.single i 1) + (G (k + Pi.single j 1) + H (k + Pi.single j 1)) =
          (G (k + Pi.single i 1) + G (k + Pi.single j 1)) + (H (k + Pi.single i 1) + H (k + Pi.single j 1)) := by
          ring
      _ ≤ (G (k + Pi.single i 1 + Pi.single j 1) + G k) + (H (k + Pi.single i 1 + Pi.single j 1) + H k) :=
          add_le_add h1 h2
      _ = _ := by ring
  convex := fun k i => by
    have h1 := hG.convex k i
    have h2 := hH.convex k i
    calc G (k + Pi.single i 1) + H (k + Pi.single i 1) + (G (k + Pi.single i 1) + H (k + Pi.single i 1)) =
          (G (k + Pi.single i 1) + G (k + Pi.single i 1)) + (H (k + Pi.single i 1) + H (k + Pi.single i 1)) := by
          ring
      _ ≤ (G (k + Pi.single i 1 + Pi.single i 1) + G k) + (H (k + Pi.single i 1 + Pi.single i 1) + H k) :=
          add_le_add h1 h2
      _ = _ := by ring
  growth := by
    obtain ⟨C1, r1, h1⟩ := hG.growth
    obtain ⟨C2, r2, h2⟩ := hH.growth
    refine ⟨C1 + C2, r1 + r2, fun k => ?_⟩
    have p1 : (r1 : ℝ≥0∞) ^ (∑ l, k l) ≤ ((r1 + r2 : ℝ≥0) : ℝ≥0∞) ^ (∑ l, k l) :=
      pow_le_pow_left' (by exact_mod_cast le_self_add) _
    have p2 : (r2 : ℝ≥0∞) ^ (∑ l, k l) ≤ ((r1 + r2 : ℝ≥0) : ℝ≥0∞) ^ (∑ l, k l) :=
      pow_le_pow_left' (by exact_mod_cast le_add_self) _
    calc G k + H k ≤ (C1 : ℝ≥0∞) * (r1 : ℝ≥0∞) ^ (∑ l, k l) + (C2 : ℝ≥0∞) * (r2 : ℝ≥0∞) ^ (∑ l, k l) :=
          add_le_add (h1 k) (h2 k)
      _ ≤ (C1 : ℝ≥0∞) * ((r1 + r2 : ℝ≥0) : ℝ≥0∞) ^ (∑ l, k l) +
            (C2 : ℝ≥0∞) * ((r1 + r2 : ℝ≥0) : ℝ≥0∞) ^ (∑ l, k l) :=
          add_le_add (mul_le_mul_right p1 _) (mul_le_mul_right p2 _)
      _ = _ := by push_cast; ring

theorem countGood_const_mul {G : (ι → ℕ) → ℝ≥0∞} (hG : CountGood G) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    CountGood (fun k => c * G k) where
  mono := fun k k' hk => mul_le_mul_right (hG.mono hk) c
  super := fun k i j hij => by
    have h := mul_le_mul_right (hG.super k i j hij) c
    simpa only [mul_add] using h
  convex := fun k i => by
    have h := mul_le_mul_right (hG.convex k i) c
    simpa only [mul_add] using h
  growth := by
    obtain ⟨C, r, h⟩ := hG.growth
    refine ⟨c.toNNReal * C, r, fun k => ?_⟩
    calc c * G k ≤ c * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ (∑ l, k l)) := mul_le_mul_right (h k) c
      _ = _ := by push_cast; rw [ENNReal.coe_toNNReal hc]; ring

theorem countGood_zero : CountGood (fun _ : ι → ℕ => (0 : ℝ≥0∞)) where
  mono := fun _ _ _ => le_rfl
  super := fun _ _ _ _ => by simp
  convex := fun _ _ => by simp
  growth := ⟨0, 0, fun _ => by simp⟩

theorem countGood_finset_sum {α : Type} (s : Finset α) (G : α → (ι → ℕ) → ℝ≥0∞)
    (h : ∀ i ∈ s, CountGood (G i)) : CountGood (fun k => ∑ i ∈ s, G i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (countGood_zero : CountGood (fun _ : ι → ℕ => (0 : ℝ≥0∞)))
  | insert i s hi ih =>
      have e : (fun k => ∑ x ∈ insert i s, G x k) = fun k => G i k + ∑ x ∈ s, G x k := by
        funext k; rw [Finset.sum_insert hi]
      rw [e]
      exact countGood_add (h i (Finset.mem_insert_self i s)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Separable sums are good. -/
theorem sum_countGood {g : ℕ → ℝ≥0∞} (hg : SepGood g) : CountGood (fun k : ι → ℕ => ∑ l, g (k l)) := by
  have h := sep_countGood (ι := ι) hg hg 0 ENNReal.zero_ne_top
  simpa only [zero_mul, add_zero] using h

/-- **Products of per-coordinate good functions are good.** -/
theorem prod_countGood (g : ι → ℕ → ℝ≥0∞) (hg : ∀ l, SepGood (g l)) :
    CountGood (fun k : ι → ℕ => ∏ l, g l (k l)) where
  mono := by
    intro k k' hk
    exact Finset.prod_le_prod fun l _ => (hg l).mono (hk l)
  super := by
    intro k i j hij
    simp only [Pi.add_apply, Pi.single_apply]
    rw [prod_split_two _ hij, prod_split_two _ hij, prod_split_two _ hij, prod_split_two _ hij]
    have hR : ∀ (e : ι → ℕ), (∀ l, l ≠ i → l ≠ j → e l = k l) →
        ∏ l ∈ (Finset.univ.erase i).erase j, g l (e l) = ∏ l ∈ (Finset.univ.erase i).erase j, g l (k l) := by
      intro e he
      refine Finset.prod_congr rfl fun l hl => ?_
      have hl' := Finset.mem_erase.1 hl
      have hl'' := Finset.mem_erase.1 hl'.2
      rw [he l hl''.1 hl'.1]
    rw [hR (fun l => k l + if l = i then 1 else 0) (fun l hi hj => by simp [hi]),
      hR (fun l => k l + if l = j then 1 else 0) (fun l hi hj => by simp [hj]),
      hR (fun l => k l + (if l = i then 1 else 0) + if l = j then 1 else 0) (fun l hi hj => by simp [hi, hj])]
    simp only [ite_true, ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero]
    set R := ∏ l ∈ (Finset.univ.erase i).erase j, g l (k l)
    have hc := cross_le ((hg i).mono (Nat.le_succ (k i))) ((hg j).mono (Nat.le_succ (k j)))
    calc g i (k i + 1) * g j (k j) * R + g i (k i) * g j (k j + 1) * R =
          (g i (k i + 1) * g j (k j) + g i (k i) * g j (k j + 1)) * R := by ring
      _ ≤ (g i (k i + 1) * g j (k j + 1) + g i (k i) * g j (k j)) * R := mul_le_mul_left hc R
      _ = _ := by ring
  convex := by
    intro k i
    simp only [Pi.add_apply, Pi.single_apply]
    rw [prod_split_one _ i, prod_split_one _ i, prod_split_one _ i]
    have hR : ∀ (e : ι → ℕ), (∀ l, l ≠ i → e l = k l) →
        ∏ l ∈ Finset.univ.erase i, g l (e l) = ∏ l ∈ Finset.univ.erase i, g l (k l) := by
      intro e he
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [he l (Finset.mem_erase.1 hl).1]
    rw [hR (fun l => k l + if l = i then 1 else 0) (fun l hi => by simp [hi]),
      hR (fun l => k l + (if l = i then 1 else 0) + if l = i then 1 else 0) (fun l hi => by simp [hi])]
    simp only [ite_true]
    set R := ∏ l ∈ Finset.univ.erase i, g l (k l)
    calc g i (k i + 1) * R + g i (k i + 1) * R = (g i (k i + 1) + g i (k i + 1)) * R := by ring
      _ ≤ (g i (k i + 2) + g i (k i)) * R := mul_le_mul_left ((hg i).convex (k i)) R
      _ = _ := by ring
  growth := by
    choose C hC using fun l => (hg l).growth
    refine ⟨∏ l, C l, 2, fun k => ?_⟩
    calc ∏ l, g l (k l) ≤ ∏ l, (C l : ℝ≥0∞) * 2 ^ k l := Finset.prod_le_prod fun l _ => hC l _
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          push_cast
          rfl

/-- The count function of the split by big indices, `Σ_l ḡ(k_l) + Σ_j A_j Σ_{|T| = j} Π_{l ∈ T} ā_j(k_l)
Π_{l ∉ T} h̄_j(k_l)`, is good. -/
theorem splitJ_countGood {g : ℕ → ℝ≥0∞} (hg : SepGood g) (S : Finset ℕ) (A : ℕ → ℝ≥0∞) (hA : ∀ j ∈ S, A j ≠ ⊤)
    (a h : ℕ → ℕ → ℝ≥0∞) (ha : ∀ j ∈ S, SepGood (a j)) (hh : ∀ j ∈ S, SepGood (h j)) :
    CountGood (fun k : ι → ℕ => ∑ l, g (k l) + ∑ j ∈ S, A j * ∑ T ∈ Finset.powersetCard j Finset.univ,
      ∏ l, if l ∈ T then a j (k l) else h j (k l)) := by
  refine countGood_add (sum_countGood hg) (countGood_finset_sum S _ fun j hj => ?_)
  refine countGood_const_mul ?_ (A j) (hA j hj)
  refine countGood_finset_sum _ _ fun T _ => ?_
  have e : (fun k : ι → ℕ => ∏ l, if l ∈ T then a j (k l) else h j (k l)) =
      fun k => ∏ l, (fun l n => if l ∈ T then a j n else h j n) l (k l) := rfl
  rw [e]
  refine prod_countGood (fun l n => if l ∈ T then a j n else h j n) fun l => ?_
  by_cases hl : l ∈ T
  · simp only [hl, ite_true]; exact ha j hj
  · simp only [hl, ite_false]; exact hh j hj

theorem poisIID_splitJ (μ : ℝ≥0) (g : ℕ → ℝ≥0∞) (S : Finset ℕ) (A : ℕ → ℝ≥0∞) (a h : ℕ → ℕ → ℝ≥0∞) :
    poisIID μ (fun k : ι → ℕ => ∑ l, g (k l) + ∑ j ∈ S, A j * ∑ T ∈ Finset.powersetCard j Finset.univ,
      ∏ l, if l ∈ T then a j (k l) else h j (k l)) 0 =
      (Fintype.card ι : ℝ≥0∞) * poisMean μ g + ∑ j ∈ S, A j * (((Fintype.card ι).choose j : ℝ≥0∞) *
        poisMean μ (a j) ^ j * poisMean μ (h j) ^ (Fintype.card ι - j)) := by
  unfold poisIID
  rw [poisList_add, ← poisIID, poisIID_sepSum, poisList_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poisList_const_mul, ← poisIID, poisIID_subsetProd]

/-! ### Averaging the marks of the split by big indices -/

theorem avgL_finset_sum {M : Type} [Fintype M] [Nonempty M] {α : Type} (s : Finset α)
    (f : α → Multiset (ι × M) → ℝ≥0∞) (L : List ι) (d0 : Multiset (ι × M)) :
    avgL (fun d => ∑ i ∈ s, f i d) L d0 = ∑ i ∈ s, avgL (f i) L d0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h := avgL_const_mul (ι := ι) (M := M) 0 (fun _ => 0) L d0
      simpa using h
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [avgL_add, ih]

/-- **Domination by the count function of the split by big indices.** -/
theorem dominated_of_splitJ {M : Type} [Fintype M] [Nonempty M] {f : Multiset (ι × M) → ℝ≥0∞}
    (g : Multiset M → ℝ≥0∞) (S : Finset ℕ) (A : ℕ → ℝ≥0∞) (a h : ℕ → Multiset M → ℝ≥0∞)
    (hf : ∀ d, f d ≤ ∑ l, g (marksAt l d) + ∑ j ∈ S, A j * ∑ T ∈ Finset.powersetCard j Finset.univ,
      ∏ l, if l ∈ T then a j (marksAt l d) else h j (marksAt l d))
    (gbar : ℕ → ℝ≥0∞) (abar hbar : ℕ → ℕ → ℝ≥0∞) (hg : ∀ n, avgN g n 0 ≤ gbar n)
    (ha : ∀ j ∈ S, ∀ n, avgN (a j) n 0 ≤ abar j n) (hh : ∀ j ∈ S, ∀ n, avgN (h j) n 0 ≤ hbar j n) :
    Dominated f (fun e => ∑ l, gbar (e.count l) + ∑ j ∈ S, A j * ∑ T ∈ Finset.powersetCard j Finset.univ,
      ∏ l, if l ∈ T then abar j (e.count l) else hbar j (e.count l)) := by
  intro L
  refine le_trans (avgL_mono hf L 0) ?_
  rw [avgL_add, avgL_sum_marks (fun _ => g), avgL_finset_sum]
  simp only [marksAt_zero, Multiset.coe_count]
  refine add_le_add (Finset.sum_le_sum fun l _ => hg _) (Finset.sum_le_sum fun j hj => ?_)
  rw [avgL_const_mul, avgL_finset_sum]
  refine mul_le_mul_right (Finset.sum_le_sum fun T _ => ?_) _
  rw [avgL_prod_marks (fun l Ms => if l ∈ T then a j Ms else h j Ms)]
  simp only [marksAt_zero]
  refine Finset.prod_le_prod fun l _ => ?_
  by_cases hl : l ∈ T
  · simp only [hl, ite_true]; exact ha j hj _
  · simp only [hl, ite_false]; exact hh j hj _

/-! ### The FORS H-term by the number of big indices -/

/-- The per-index factor of a big index (more than `nb` views) in the split by big indices. -/
noncomputable def aS (c1 θ : ℝ) (nb : ℕ) (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  if nb < Ms.card then hS c1 θ Ms else 0

/-- The Chernoff prefactor `e^{-θ c} / (e θ)`. -/
noncomputable def prefR (θ c : ℝ) : ℝ := Real.exp (-θ * c) / (Real.exp 1 * θ)

/-- **The pointwise split by big indices** of the excess of the FORS price: an index with at most
`nb` views has `y ≤ c2`. -/
theorem excess_le_splitJ (b0 : ℝ≥0∞) (c c1 c2 : ℝ) (hc : ENNReal.ofReal c ≤ b0) (hc2 : c2 ≤ c1) (nb : ℕ)
    (hsmall : ∀ Ms : Multiset (FTree → FLeaf), Ms.card ≤ nb → κE.toReal * (yM Ms).toReal ≤ c2)
    (m : ℕ) (θ : ℕ → ℝ) (hθ : ∀ j ≤ m, 0 < θ j) (d : Multiset View) :
    ForsPotential.excess b0 d ≤ ∑ l : Fin (2 ^ subtreeHeight), gS c1 (marksAt l d) +
      ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (prefR (θ j) c) *
        ∑ T ∈ Finset.powersetCard j Finset.univ, ∏ l : Fin (2 ^ subtreeHeight),
          if l ∈ T then aS c1 (θ j) nb (marksAt l d) else hS (if j < m then c2 else c1) (θ j) (marksAt l d) := by
  unfold ForsPotential.excess
  rw [price_decomp]
  set y : Fin (2 ^ subtreeHeight) → ℝ := fun l => κE.toReal * (yM (marksAt l d)).toReal with hy
  have hsum : ∑ l : Fin (2 ^ subtreeHeight), (landing * (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞)⁻¹) *
      yM (marksAt l d) = ENNReal.ofReal (∑ l, y l) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hy, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal κE_ne_top,
      ENNReal.ofReal_toReal (yM_ne_top _)]
    rfl
  rw [hsum]
  have hsplit := FORS.Base.H0.split_J y (fun l => nb < (marksAt l d).card) c c1 c2 hc2
    (fun l hl => hsmall _ (not_lt.1 hl)) m θ hθ
  have hpref : ∀ j ∈ Finset.range (m + 1), 0 ≤ prefR (θ j) c := fun j hj =>
    div_nonneg (Real.exp_pos _).le (mul_pos (Real.exp_pos 1) (hθ j (by have := Finset.mem_range.1 hj; omega))).le
  calc ENNReal.ofReal (∑ l, y l) - b0 ≤ ENNReal.ofReal (∑ l, y l) - ENNReal.ofReal c := tsub_le_tsub_left hc _
    _ ≤ ENNReal.ofReal (∑ l, y l - c) := by
        rcases le_total c 0 with h0 | h0
        · rw [ENNReal.ofReal_of_nonpos h0, tsub_zero]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [← ENNReal.ofReal_sub _ h0]
    _ ≤ ENNReal.ofReal (∑ l, max (y l - c1) 0 + ∑ j ∈ Finset.range (m + 1), prefR (θ j) c *
          FORS.Base.H0.splitTerm y (fun l => nb < (marksAt l d).card) c1 (if j < m then c2 else c1) (θ j) j) :=
        ENNReal.ofReal_le_ofReal hsplit
    _ = _ := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun l _ => le_max_right _ _)
          (Finset.sum_nonneg fun j hj => mul_nonneg (hpref j hj) (FORS.Base.H0.splitTerm_nonneg _ _ _ _ _ _)),
          ENNReal.ofReal_sum_of_nonneg (fun l _ => le_max_right _ _),
          ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (hpref j hj) (FORS.Base.H0.splitTerm_nonneg _ _ _ _ _ _))]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          unfold gS
          rcases le_total (y l - c1) 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
        · refine Finset.sum_congr rfl fun j hj => ?_
          unfold FORS.Base.H0.splitTerm
          rw [ENNReal.ofReal_mul (hpref j hj), ENNReal.ofReal_sum_of_nonneg (fun T _ =>
            Finset.prod_nonneg fun l _ => by split_ifs <;> positivity)]
          congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => by split_ifs <;> positivity)]
          refine Finset.prod_congr rfl fun l _ => ?_
          unfold aS hS
          split_ifs <;> simp [hy]

/-- **The FORS H-term by big indices.** -/
theorem hTermO_fors_leJ (w lam : ℝ≥0∞) (hw : w ≤ 1) (hlam : lam ≤ 1) (N q : ℕ) (b0 : ℝ≥0∞) (c c1 c2 : ℝ)
    (hc : ENNReal.ofReal c ≤ b0) (hc2 : c2 ≤ c1) (nb : ℕ)
    (hsmall : ∀ Ms : Multiset (FTree → FLeaf), Ms.card ≤ nb → κE.toReal * (yM Ms).toReal ≤ c2)
    (m : ℕ) (θ : ℕ → ℝ) (hθ : ∀ j ≤ m, 0 < θ j)
    (gbar : ℕ → ℝ≥0∞) (abar hbar : ℕ → ℕ → ℝ≥0∞) (hgG : SepGood gbar)
    (haG : ∀ j ∈ Finset.range (m + 1), SepGood (abar j)) (hhG : ∀ j ∈ Finset.range (m + 1), SepGood (hbar j))
    (hg : ∀ n, avgN (gS c1) n 0 ≤ gbar n)
    (ha : ∀ j ∈ Finset.range (m + 1), ∀ n, avgN (aS c1 (θ j) nb) n 0 ≤ abar j n)
    (hh : ∀ j ∈ Finset.range (m + 1), ∀ n, avgN (hS (if j < m then c2 else c1) (θ j)) n 0 ≤ hbar j n)
    (α γ : ℝ≥0) (hα : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * α = 1)
    (hγ : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * γ = lam * w) (μ : ℝ≥0)
    (hμ : (N : ℝ≥0) * α + (q : ℝ≥0) * γ ≤ μ) :
    hTermO (Finset.univ : Finset View) w lam N q (ForsPotential.excess b0) ≤
      (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * poisMean μ gbar +
        ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (prefR (θ j) c) *
          (((Fintype.card (Fin (2 ^ subtreeHeight))).choose j : ℝ≥0∞) * poisMean μ (abar j) ^ j *
            poisMean μ (hbar j) ^ (Fintype.card (Fin (2 ^ subtreeHeight)) - j)) := by
  set S := Finset.range (m + 1)
  set A : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (prefR (θ j) c) with hAdef
  have hdom : Dominated (ForsPotential.excess b0) (fun e : Multiset (Fin (2 ^ subtreeHeight)) =>
      ∑ l, gbar (e.count l) + ∑ j ∈ S, A j * ∑ T ∈ Finset.powersetCard j Finset.univ,
        ∏ l, if l ∈ T then abar j (e.count l) else hbar j (e.count l)) :=
    dominated_of_splitJ (gS c1) S A (fun j => aS c1 (θ j) nb) (fun j => hS (if j < m then c2 else c1) (θ j))
      (fun d => excess_le_splitJ b0 c c1 c2 hc hc2 nb hsmall m θ hθ d) gbar abar hbar hg ha hh
  refine le_trans (hTermO_le_of_dominated w lam N q hdom) ?_
  have hcnt : (fun e : Multiset (Fin (2 ^ subtreeHeight)) => ∑ l, gbar (e.count l) + ∑ j ∈ S, A j *
      ∑ T ∈ Finset.powersetCard j Finset.univ, ∏ l, if l ∈ T then abar j (e.count l) else hbar j (e.count l)) =
      fun e => (fun k : Fin (2 ^ subtreeHeight) → ℕ => ∑ l, gbar (k l) + ∑ j ∈ S, A j *
        ∑ T ∈ Finset.powersetCard j Finset.univ, ∏ l, if l ∈ T then abar j (k l) else hbar j (k l)) (cnt id e) := by
    funext e
    simp only [cnt_id]
  rw [hcnt]
  refine le_trans (hTermO_le_poisIID_of_le id Finset.univ uniformIndex_id
    (splitJ_countGood hgG S A (fun _ _ => ENNReal.ofReal_ne_top) abar hbar haG hhG) w lam hw hlam α γ hα hγ N q μ hμ)
    (le_of_eq ?_)
  exact poisIID_splitJ μ gbar S A abar hbar

end FORS.Security.H0
end

end

-- FORS/CoverBound/HTermCertificate.lean
section

@[expose] public section

/-! **Kernel-checkable certificates for the FORS H-term.** A Poisson table (rate bound
`μ̄ = m / 2^64`, weight bounds `pm[n] / 2^P` up to `n1 + 1`, geometric tail with ratio
`r = μ̄ / (n1 + 2)`), and per option the leaf tables `ḡ`, `h̄` (convex, increasing, extended
linearly beyond `n1`), which dominate the averaged split terms through the moment bounds. -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete FORS.Base.H0 FORS.Base.Domination H0Avg

/-! ### The Poisson table -/

/-- A Poisson table: rate bound `m / 2^64`, weight bounds `pm[n] / 2^P` for `n ≤ n1 + 1`, and `J`
series terms for `e^μ̄`. -/
structure PoisT where
  m : ℕ
  P : ℕ
  J : ℕ
  pm : List ℕ

namespace PoisT

def mu (t : PoisT) : ℚ := (t.m : ℚ) / 2 ^ 64
def n1 (t : PoisT) : ℕ := t.pm.length - 2
def pb (t : PoisT) (n : ℕ) : ℚ := (t.pm.getD n 0 : ℚ) / 2 ^ t.P
def r (t : PoisT) : ℚ := t.mu / (t.n1 + 2)

end PoisT

/-- The check of a Poisson table. -/
def checkPT (t : PoisT) : Bool :=
  decide (2 ≤ t.pm.length) &&
    decide ((2 : ℚ) ^ t.P ≤ (t.pm.getD 0 0 : ℚ) * expLow t.mu t.J t.P) &&
    decide (∀ n < t.pm.length - 1, t.pm.getD n 0 * t.m ≤ t.pm.getD (n + 1) 0 * ((n + 1) * 2 ^ 64)) &&
    decide (t.r < 1)

theorem PoisT.mu_nonneg (t : PoisT) : (0 : ℚ) ≤ t.mu := by unfold PoisT.mu; positivity
theorem PoisT.pb_nonneg (t : PoisT) (n : ℕ) : (0 : ℚ) ≤ t.pb n := by unfold PoisT.pb; positivity
theorem PoisT.r_nonneg (t : PoisT) : (0 : ℚ) ≤ t.r := by unfold PoisT.r; have := t.mu_nonneg; positivity

theorem checkPT_parts {t : PoisT} (ht : checkPT t = true) :
    2 ≤ t.pm.length ∧ (2 : ℚ) ^ t.P ≤ (t.pm.getD 0 0 : ℚ) * expLow t.mu t.J t.P ∧
      (∀ n < t.pm.length - 1, t.pm.getD n 0 * t.m ≤ t.pm.getD (n + 1) 0 * ((n + 1) * 2 ^ 64)) ∧ t.r < 1 := by
  simp only [checkPT, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
  exact ⟨h1, h2, h3, h4⟩

/-- **The weight bounds.** -/
theorem PoisT.pmf {t : PoisT} (ht : checkPT t = true) :
    ∀ n, n < t.pm.length → pR (t.mu : ℝ) n ≤ (t.pb n : ℝ)
  | 0, _ => by
      obtain ⟨-, h3, -⟩ := checkPT_parts ht
      have hE := expLow_le t.mu t.J t.P t.mu_nonneg
      have hE1' : (1 : ℝ) ≤ (expLow t.mu t.J t.P : ℝ) := by exact_mod_cast one_le_expLow t.mu t.J t.P t.mu_nonneg
      have h3' : (2 : ℝ) ^ t.P ≤ (t.pm.getD 0 0 : ℝ) * (expLow t.mu t.J t.P : ℝ) := by exact_mod_cast h3
      unfold pR PoisT.pb
      push_cast
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have hexp := Real.exp_pos (t.mu : ℝ)
      calc (Real.exp (t.mu : ℝ))⁻¹ * 2 ^ t.P ≤ (Real.exp (t.mu : ℝ))⁻¹ * ((t.pm.getD 0 0 : ℝ) * (expLow t.mu t.J t.P : ℝ)) := by
            gcongr
        _ ≤ (Real.exp (t.mu : ℝ))⁻¹ * ((t.pm.getD 0 0 : ℝ) * Real.exp (t.mu : ℝ)) := by gcongr
        _ = _ := by field_simp
  | n + 1, hn => by
      obtain ⟨-, -, h4, -⟩ := checkPT_parts ht
      have ih := PoisT.pmf ht n (by omega)
      have hr := h4 n (by omega)
      have hr' : (t.pm.getD n 0 : ℝ) * t.m ≤ (t.pm.getD (n + 1) 0 : ℝ) * ((n + 1) * 2 ^ 64) := by exact_mod_cast hr
      rw [pR_succ]
      have hmu0 : (0 : ℝ) ≤ (t.mu : ℝ) := by exact_mod_cast t.mu_nonneg
      calc pR (t.mu : ℝ) n * (t.mu : ℝ) / (n + 1) ≤ (t.pb n : ℝ) * (t.mu : ℝ) / (n + 1) := by gcongr
        _ ≤ (t.pb (n + 1) : ℝ) := by
            unfold PoisT.pb PoisT.mu
            push_cast
            rw [div_le_iff₀ (by positivity)]
            calc (t.pm.getD n 0 : ℝ) / 2 ^ t.P * ((t.m : ℝ) / 2 ^ 64)
                = (t.pm.getD n 0 : ℝ) * t.m / (2 ^ t.P * 2 ^ 64) := by ring
              _ ≤ (t.pm.getD (n + 1) 0 : ℝ) * ((n + 1) * 2 ^ 64) / (2 ^ t.P * 2 ^ 64) := by gcongr
              _ = _ := by field_simp

/-- **The geometric tail.** -/
theorem PoisT.tail {t : PoisT} (ht : checkPT t = true) (k : ℕ) :
    pR (t.mu : ℝ) (t.n1 + 1 + k) ≤ (t.pb (t.n1 + 1) : ℝ) * (t.r : ℝ) ^ k := by
  obtain ⟨h1, -, -, -⟩ := checkPT_parts ht
  induction k with
  | zero =>
      rw [add_zero, pow_zero, mul_one]
      exact PoisT.pmf ht _ (by unfold PoisT.n1; omega)
  | succ k ih =>
      rw [show t.n1 + 1 + (k + 1) = (t.n1 + 1 + k) + 1 by ring, pR_succ, pow_succ, ← mul_assoc]
      have hmu0 : (0 : ℝ) ≤ (t.mu : ℝ) := by exact_mod_cast t.mu_nonneg
      have hr0 : (0 : ℝ) ≤ (t.r : ℝ) := by exact_mod_cast t.r_nonneg
      have hratio : (t.mu : ℝ) / ((t.n1 + 1 + k : ℕ) + 1 : ℝ) ≤ (t.r : ℝ) := by
        unfold PoisT.r
        push_cast
        apply div_le_div_of_nonneg_left hmu0 (by positivity)
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc pR (t.mu : ℝ) (t.n1 + 1 + k) * (t.mu : ℝ) / (((t.n1 + 1 + k : ℕ) : ℝ) + 1)
          = pR (t.mu : ℝ) (t.n1 + 1 + k) * ((t.mu : ℝ) / (((t.n1 + 1 + k : ℕ) : ℝ) + 1)) := by ring
        _ ≤ ((t.pb (t.n1 + 1) : ℝ) * (t.r : ℝ) ^ k) * (t.r : ℝ) := by
            have hratio' : (t.mu : ℝ) / (((t.n1 + 1 + k : ℕ) : ℝ) + 1) ≤ (t.r : ℝ) := by exact_mod_cast hratio
            exact mul_le_mul ih hratio' (div_nonneg hmu0 (by positivity))
              (mul_nonneg (by exact_mod_cast t.pb_nonneg _) (pow_nonneg hr0 k))
        _ = _ := by ring

/-! ### Poisson means of tables with linear extensions -/

theorem tsum_geom_lin (r a J : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => r ^ k * (a + J * ((k : ℝ) + 1))) (a / (1 - r) + J / (1 - r) ^ 2) := by
  have h1 : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have h2 : HasSum (fun k : ℕ => (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have h := (h1.mul_left a).add ((h2.add h1).mul_left J)
  have hfun : (fun k : ℕ => r ^ k * (a + J * ((k : ℝ) + 1))) = fun b : ℕ => a * r ^ b + J * ((b : ℝ) * r ^ b + r ^ b) := by
    funext k; ring
  have hne : (1 - r) ≠ 0 := by linarith
  have hval : a / (1 - r) + J / (1 - r) ^ 2 = a * (1 - r)⁻¹ + J * (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    field_simp
    ring
  rw [hfun, hval]
  exact h

/-! ### Leaf tables with linear extensions -/

/-- A table extended linearly with slope `J` beyond its last entry. -/
def leafQ (tab : List ℚ) (J : ℚ) (n : ℕ) : ℚ :=
  if n < tab.length then tab.getD n 0 else tab.getD (tab.length - 1) 0 + J * ((n - (tab.length - 1) : ℕ) : ℚ)

/-- Nonnegative, increasing and convex, with an extension slope at least the last increment. -/
def checkLeaf (tab : List ℚ) (J : ℚ) : Bool :=
  decide (2 ≤ tab.length) && decide (0 ≤ tab.getD 0 0) &&
    decide (∀ n < tab.length - 1, tab.getD n 0 ≤ tab.getD (n + 1) 0) &&
    decide (∀ n < tab.length - 2, 2 * tab.getD (n + 1) 0 ≤ tab.getD n 0 + tab.getD (n + 2) 0) &&
    decide (tab.getD (tab.length - 1) 0 - tab.getD (tab.length - 2) 0 ≤ J)

theorem checkLeaf_parts {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) :
    2 ≤ tab.length ∧ 0 ≤ tab.getD 0 0 ∧ (∀ n < tab.length - 1, tab.getD n 0 ≤ tab.getD (n + 1) 0) ∧
      (∀ n < tab.length - 2, 2 * tab.getD (n + 1) 0 ≤ tab.getD n 0 + tab.getD (n + 2) 0) ∧
      tab.getD (tab.length - 1) 0 - tab.getD (tab.length - 2) 0 ≤ J := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The increments of an extended table. -/
theorem leafQ_succ_sub {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) (n : ℕ) :
    leafQ tab J (n + 1) - leafQ tab J n =
      if n + 1 < tab.length then tab.getD (n + 1) 0 - tab.getD n 0 else J := by
  obtain ⟨hl, -⟩ := checkLeaf_parts h
  unfold leafQ
  by_cases h1 : n + 1 < tab.length
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h0 : n < tab.length
    · rw [ite_eq_left h0]
      have hn : n = tab.length - 1 := by omega
      subst hn
      have : tab.length - 1 + 1 - (tab.length - 1) = 1 := by omega
      rw [this]
      push_cast
      ring
    · rw [ite_eq_right h0]
      have : n + 1 - (tab.length - 1) = (n - (tab.length - 1)) + 1 := by omega
      rw [this]
      push_cast
      ring

theorem leaf_incr_mono {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) (n : ℕ) :
    leafQ tab J (n + 1) - leafQ tab J n ≤ leafQ tab J (n + 2) - leafQ tab J (n + 1) := by
  obtain ⟨hl, -, -, hconv, hJ⟩ := checkLeaf_parts h
  rw [leafQ_succ_sub h n, leafQ_succ_sub h (n + 1)]
  by_cases h2 : n + 1 + 1 < tab.length
  · rw [ite_eq_left (by omega), ite_eq_left h2]
    have := hconv n (by omega)
    linarith
  · rw [ite_eq_right h2]
    by_cases h1 : n + 1 < tab.length
    · rw [ite_eq_left h1]
      have hn : n = tab.length - 2 := by omega
      subst hn
      have e1 : tab.length - 2 + 1 = tab.length - 1 := by omega
      rw [e1]
      exact hJ
    · rw [ite_eq_right h1]

theorem leaf_incr_nonneg {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) (n : ℕ) :
    0 ≤ leafQ tab J (n + 1) - leafQ tab J n := by
  obtain ⟨hl, -, hmono, -, hJ⟩ := checkLeaf_parts h
  have hJ0 : 0 ≤ J := le_trans (by have := hmono (tab.length - 2) (by omega); rw [show tab.length - 2 + 1 = tab.length - 1 by omega] at this; linarith) hJ
  rw [leafQ_succ_sub h n]
  split_ifs with h1
  · have := hmono n (by omega); linarith
  · exact hJ0

theorem leafQ_nonneg {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) : ∀ n, 0 ≤ leafQ tab J n
  | 0 => by
      obtain ⟨hl, h0, -⟩ := checkLeaf_parts h
      unfold leafQ
      rw [ite_eq_left (by omega)]
      exact h0
  | n + 1 => by
      have := leaf_incr_nonneg h n
      have := leafQ_nonneg h n
      linarith

theorem leafQ_mono {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) : Monotone (leafQ tab J) :=
  monotone_nat_of_le_succ fun n => by have := leaf_incr_nonneg h n; linarith

/-- **Checked tables are separable good leaves.** -/
theorem leaf_sepGood {tab : List ℚ} {J : ℚ} (h : checkLeaf tab J = true) :
    SepGood (fun n => ENNReal.ofReal (leafQ tab J n : ℝ)) where
  mono := fun a b hab => ENNReal.ofReal_le_ofReal (by exact_mod_cast leafQ_mono h hab)
  convex := by
    intro n
    have hc := leaf_incr_mono h n
    have h0 := leafQ_nonneg h n
    have h1 := leafQ_nonneg h (n + 1)
    have h2 := leafQ_nonneg h (n + 2)
    rw [← ENNReal.ofReal_add (by exact_mod_cast h1) (by exact_mod_cast h1),
      ← ENNReal.ofReal_add (by exact_mod_cast h2) (by exact_mod_cast h0)]
    apply ENNReal.ofReal_le_ofReal
    have : (leafQ tab J (n + 1) + leafQ tab J (n + 1) : ℚ) ≤ leafQ tab J (n + 2) + leafQ tab J n := by linarith
    exact_mod_cast this
  growth := by
    obtain ⟨hl, -, hmono, -, hJ⟩ := checkLeaf_parts h
    set T := tab.getD (tab.length - 1) 0
    have hJ0 : 0 ≤ J := le_trans (by have := hmono (tab.length - 2) (by omega); rw [show tab.length - 2 + 1 = tab.length - 1 by omega] at this; linarith) hJ
    have hT0 : 0 ≤ T := by
      have := leafQ_nonneg h (tab.length - 1)
      unfold leafQ at this
      rwa [ite_eq_left (by omega)] at this
    refine ⟨⟨((T + J : ℚ) : ℝ), by positivity⟩, fun n => ?_⟩
    have hle : leafQ tab J n ≤ (T + J) * ((n : ℚ) + 1) := by
      by_cases hn : n < tab.length
      · have hm := leafQ_mono h (show n ≤ tab.length - 1 by omega)
        have hT : leafQ tab J (tab.length - 1) = T := by unfold leafQ; rw [ite_eq_left (by omega)]
        rw [hT] at hm
        nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
      · unfold leafQ
        rw [ite_eq_right hn]
        have hk : ((n - (tab.length - 1) : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by
          have : n - (tab.length - 1) ≤ n + 1 := by omega
          exact_mod_cast this
        nlinarith
    have h2 : ((n : ℚ) + 1) ≤ 2 ^ n := by
      have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this
    calc ENNReal.ofReal (leafQ tab J n : ℝ) ≤ ENNReal.ofReal (((T + J : ℚ) : ℝ) * 2 ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          have : leafQ tab J n ≤ (T + J) * 2 ^ n := le_trans hle (mul_le_mul_of_nonneg_left h2 (by linarith))
          exact_mod_cast this
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_eq_coe_nnreal (by positivity)]
          rfl

/-- **Poisson means of extended tables.** -/
theorem poisMean_leaf_le {t : PoisT} (ht : checkPT t = true) {tab : List ℚ} {J : ℚ} (hleaf : checkLeaf tab J = true)
    (hlen : tab.length = t.n1 + 1) :
    poisMean ⟨(t.mu : ℝ), by exact_mod_cast t.mu_nonneg⟩ (fun n => ENNReal.ofReal (leafQ tab J n : ℝ)) ≤
      ENNReal.ofReal ((((List.range (t.n1 + 1)).map fun n => t.pb n * tab.getD n 0).sum +
        t.pb (t.n1 + 1) * (tab.getD t.n1 0 / (1 - t.r) + J / (1 - t.r) ^ 2) : ℚ) : ℝ) := by
  obtain ⟨hpm2, -, -, hr1⟩ := checkPT_parts ht
  obtain ⟨hl, -, hmono, -, hJ⟩ := checkLeaf_parts hleaf
  have hJ0 : 0 ≤ J := le_trans (by have := hmono (tab.length - 2) (by omega); rw [show tab.length - 2 + 1 = tab.length - 1 by omega] at this; linarith) hJ
  set μ : ℝ≥0 := ⟨(t.mu : ℝ), by exact_mod_cast t.mu_nonneg⟩ with hμ
  have hpm : t.pm.length = t.n1 + 2 := by unfold PoisT.n1; omega
  unfold poisMean
  have hsplit := Summable.sum_add_tsum_nat_add' (f := fun i => poisW μ i * ENNReal.ofReal (leafQ tab J i : ℝ))
    (k := t.n1 + 1) CompleteLattice.summable
  rw [← hsplit]
  have hr0 : (0 : ℝ) ≤ (t.r : ℝ) := by exact_mod_cast t.r_nonneg
  have hr1' : (t.r : ℝ) < 1 := by exact_mod_cast hr1
  -- the head
  have htab0 : ∀ n, n < t.n1 + 1 → (0 : ℝ) ≤ (tab.getD n 0 : ℝ) := by
    intro n hn
    have := leafQ_nonneg hleaf n
    unfold leafQ at this
    rw [ite_eq_left (by omega)] at this
    exact_mod_cast this
  have hhead : ∑ i ∈ Finset.range (t.n1 + 1), poisW μ i * ENNReal.ofReal (leafQ tab J i : ℝ) ≤
      ENNReal.ofReal (∑ n ∈ Finset.range (t.n1 + 1), (t.pb n : ℝ) * (tab.getD n 0 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n hn => mul_nonneg (by exact_mod_cast t.pb_nonneg n)
      (htab0 n (Finset.mem_range.1 hn)))]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : n < t.n1 + 1 := Finset.mem_range.1 hn
    have hlq : leafQ tab J n = tab.getD n 0 := by unfold leafQ; rw [ite_eq_left (by omega)]
    rw [poisW_eq_pR, ← ENNReal.ofReal_mul (pR_nonneg (NNReal.coe_nonneg μ) n), hlq]
    apply ENNReal.ofReal_le_ofReal
    have hp := t.pmf ht n (by omega)
    have hv : (0 : ℝ) ≤ (tab.getD n 0 : ℝ) := by
      have := leafQ_nonneg hleaf n; rw [hlq] at this; exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hp hv
  -- the tail
  set T := tab.getD t.n1 0
  have htail : ∑' j, poisW μ (j + (t.n1 + 1)) * ENNReal.ofReal (leafQ tab J (j + (t.n1 + 1)) : ℝ) ≤
      ENNReal.ofReal ((t.pb (t.n1 + 1) : ℝ) * ((T : ℝ) / (1 - (t.r : ℝ)) + (J : ℝ) / (1 - (t.r : ℝ)) ^ 2)) := by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := by
      have := leafQ_nonneg hleaf t.n1
      unfold leafQ at this
      rw [ite_eq_left (by omega)] at this
      exact_mod_cast this
    have hpt : ∀ j : ℕ, poisW μ (j + (t.n1 + 1)) * ENNReal.ofReal (leafQ tab J (j + (t.n1 + 1)) : ℝ) ≤
        ENNReal.ofReal ((t.pb (t.n1 + 1) : ℝ) * ((t.r : ℝ) ^ j * ((T : ℝ) + (J : ℝ) * ((j : ℝ) + 1)))) := by
      intro j
      have hlq : leafQ tab J (j + (t.n1 + 1)) = T + J * ((j : ℚ) + 1) := by
        unfold leafQ
        rw [ite_eq_right (by omega), hlen]
        have : j + (t.n1 + 1) - (t.n1 + 1 - 1) = j + 1 := by omega
        rw [this, show t.n1 + 1 - 1 = t.n1 by omega]
        push_cast
        ring
      rw [poisW_eq_pR, ← ENNReal.ofReal_mul (pR_nonneg (NNReal.coe_nonneg μ) _), hlq]
      apply ENNReal.ofReal_le_ofReal
      have hp := t.tail ht j
      rw [show t.n1 + 1 + j = j + (t.n1 + 1) by ring] at hp
      push_cast
      have hv : (0 : ℝ) ≤ (T : ℝ) + (J : ℝ) * ((j : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ0
        positivity
      calc pR (μ : ℝ) (j + (t.n1 + 1)) * ((T : ℝ) + (J : ℝ) * ((j : ℝ) + 1))
          ≤ ((t.pb (t.n1 + 1) : ℝ) * (t.r : ℝ) ^ j) * ((T : ℝ) + (J : ℝ) * ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hp hv
        _ = _ := by ring
    have hsum := tsum_geom_lin (t.r : ℝ) (T : ℝ) (J : ℝ) hr0 hr1'
    have hJ0' : (0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ0
    calc ∑' j, poisW μ (j + (t.n1 + 1)) * ENNReal.ofReal (leafQ tab J (j + (t.n1 + 1)) : ℝ)
        ≤ ∑' j : ℕ, ENNReal.ofReal ((t.pb (t.n1 + 1) : ℝ) * ((t.r : ℝ) ^ j * ((T : ℝ) + (J : ℝ) * ((j : ℝ) + 1)))) :=
          tsum_le_tsum hpt
      _ = ENNReal.ofReal (∑' j : ℕ, (t.pb (t.n1 + 1) : ℝ) * ((t.r : ℝ) ^ j * ((T : ℝ) + (J : ℝ) * ((j : ℝ) + 1)))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by exact_mod_cast t.pb_nonneg _)
            (mul_nonneg (pow_nonneg hr0 j) (by positivity))) ((hsum.mul_left _).summable)]
      _ = _ := by rw [(hsum.mul_left _).tsum_eq]
  calc _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range (t.n1 + 1), (t.pb n : ℝ) * (tab.getD n 0 : ℝ)) +
        ENNReal.ofReal ((t.pb (t.n1 + 1) : ℝ) * ((T : ℝ) / (1 - (t.r : ℝ)) + (J : ℝ) / (1 - (t.r : ℝ)) ^ 2)) :=
        add_le_add hhead htail
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add]
        · apply ENNReal.ofReal_le_ofReal
          rw [list_sum_range]
          push_cast
          exact le_rfl
        · exact Finset.sum_nonneg fun n hn => mul_nonneg (by exact_mod_cast t.pb_nonneg n)
            (htab0 n (Finset.mem_range.1 hn))
        · have hT0 : (0 : ℝ) ≤ (T : ℝ) := by
            have := leafQ_nonneg hleaf t.n1
            unfold leafQ at this
            rw [ite_eq_left (by omega)] at this
            exact_mod_cast this
          have hJ0' : (0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ0
          have h1r : 0 < 1 - (t.r : ℝ) := by linarith
          exact mul_nonneg (by exact_mod_cast t.pb_nonneg _) (by positivity)
end FORS.Security.H0
end

end

-- FORS/CoverBound/HTermOption.lean
section

@[expose] public section

/-! **One option of the FORS H-term certificate.** An option fixes the cap `c1`, the Chernoff
parameter `θ` and the threshold `cthr`, and carries the leaf tables `ḡ` (the excess part) and
`h̄ - 1` (the Chernoff factor), checked against the `k`-th powers of the moment tables, with their
Poisson means `Eg`, `Ee` and the resulting bound `B ≥ L Eg + A (1 + Ee)^L` of the H-term. -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.H0 FORS.Base.Domination H0Avg

/-- The per-index weight `2^-H` of the cover probability, `H` the total height. -/
def κQ (H : ℕ) : ℚ := 1 / 2 ^ H

/-- One option of the certificate. -/
structure OptF where
  c1 : ℚ
  θ : ℚ
  cthr : ℚ
  s : ℕ
  eC : ℚ
  A2 : ℚ
  gt : List ℚ
  Jg : ℚ
  ht : List ℚ
  Jh : ℚ
  Eg : ℚ
  Ee : ℚ
  B : ℚ

/-- The excess part bound at `n` from the moment tables. -/
def gBound (H k a : ℕ) (o : OptF) (n : ℕ) : ℚ :=
  min (κQ H * (P1tab a).getD n 0 ^ k) (κQ H ^ 2 * (P2tab a).getD n 0 ^ k / (4 * o.c1))

/-- The Chernoff factor bound (minus one) at `n` from the moment tables. -/
def hBound (H k a : ℕ) (o : OptF) (n : ℕ) : ℚ :=
  min (o.eC - 1) (o.θ * κQ H * (P1tab a).getD n 0 ^ k + o.A2 * κQ H ^ 2 * (P2tab a).getD n 0 ^ k)

/-- The check of an option against a Poisson table, for subtree height `b`. -/
def checkOptF (H b k a : ℕ) (t : PoisT) (o : OptF) : Bool :=
  decide (0 < o.c1) && decide (0 < o.θ) && decide (0 ≤ o.cthr) && decide (o.θ * o.c1 < 2 ^ o.s) &&
    decide (expUp (o.θ * o.c1) o.s t.P ≤ o.eC) &&
    decide ((o.eC - 1 - o.θ * o.c1) / o.c1 ^ 2 ≤ o.A2) &&
    decide (t.n1 ≤ 150) && decide (o.gt.length = t.n1 + 1) && decide (o.ht.length = t.n1 + 1) &&
    checkLeaf o.gt o.Jg && checkLeaf o.ht o.Jh &&
    decide (∀ n < t.n1 + 1, gBound H k a o n ≤ o.gt.getD n 0) &&
    decide (∀ n < t.n1 + 1, hBound H k a o n ≤ o.ht.getD n 0) &&
    decide (κQ H ≤ o.gt.getD t.n1 0 + o.Jg) && decide (o.eC - 1 ≤ o.ht.getD t.n1 0 + o.Jh) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.gt.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.gt.getD t.n1 0 / (1 - t.r) + o.Jg / (1 - t.r) ^ 2)) ≤ o.Eg) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.ht.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.ht.getD t.n1 0 / (1 - t.r) + o.Jh / (1 - t.r) ^ 2)) ≤ o.Ee) &&
    decide (2 ^ b * o.Eg + sqUp t.P b (1 + o.Ee) / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) ≤ o.B) &&
    decide (0 ≤ o.Eg) && decide (0 ≤ o.Ee)

theorem checkOptF_parts {H b k a : ℕ} {t : PoisT} {o : OptF} (h : checkOptF H b k a t o = true) :
    0 < o.c1 ∧ 0 < o.θ ∧ 0 ≤ o.cthr ∧ o.θ * o.c1 < 2 ^ o.s ∧ expUp (o.θ * o.c1) o.s t.P ≤ o.eC ∧
      (o.eC - 1 - o.θ * o.c1) / o.c1 ^ 2 ≤ o.A2 ∧ t.n1 ≤ 150 ∧ o.gt.length = t.n1 + 1 ∧ o.ht.length = t.n1 + 1 ∧
      checkLeaf o.gt o.Jg = true ∧ checkLeaf o.ht o.Jh = true ∧
      (∀ n < t.n1 + 1, gBound H k a o n ≤ o.gt.getD n 0) ∧ (∀ n < t.n1 + 1, hBound H k a o n ≤ o.ht.getD n 0) ∧
      κQ H ≤ o.gt.getD t.n1 0 + o.Jg ∧ o.eC - 1 ≤ o.ht.getD t.n1 0 + o.Jh ∧
      (((List.range (t.n1 + 1)).map fun n => t.pb n * o.gt.getD n 0).sum +
        t.pb (t.n1 + 1) * (o.gt.getD t.n1 0 / (1 - t.r) + o.Jg / (1 - t.r) ^ 2)) ≤ o.Eg ∧
      (((List.range (t.n1 + 1)).map fun n => t.pb n * o.ht.getD n 0).sum +
        t.pb (t.n1 + 1) * (o.ht.getD t.n1 0 / (1 - t.r) + o.Jh / (1 - t.r) ^ 2)) ≤ o.Ee ∧
      2 ^ b * o.Eg + sqUp t.P b (1 + o.Ee) / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) ≤ o.B ∧
      0 ≤ o.Eg ∧ 0 ≤ o.Ee := by
  simp only [checkOptF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩,
    h17⟩, h18⟩, h19⟩, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem leafQ_of_lt {tab : List ℚ} {J : ℚ} {n : ℕ} (h : n < tab.length) : leafQ tab J n = tab.getD n 0 := by
  unfold leafQ; rw [ite_eq_left h]

theorem leafQ_ge_end {tab : List ℚ} {J : ℚ} (hl : checkLeaf tab J = true) {n : ℕ} (hn : tab.length ≤ n) :
    tab.getD (tab.length - 1) 0 + J ≤ leafQ tab J n := by
  obtain ⟨h2, -⟩ := checkLeaf_parts hl
  have hm := leafQ_mono hl hn
  have he : leafQ tab J tab.length = tab.getD (tab.length - 1) 0 + J := by
    unfold leafQ
    rw [ite_eq_right (lt_irrefl _), show tab.length - (tab.length - 1) = 1 by omega]
    push_cast
    ring
  rw [he] at hm
  exact hm

theorem SepGood.one_add {g : ℕ → ℝ≥0∞} (hg : SepGood g) : SepGood (fun n => 1 + g n) where
  mono := fun a b hab => add_le_add le_rfl (hg.mono hab)
  convex := fun n => by
    have := hg.convex n
    calc 1 + g (n + 1) + (1 + g (n + 1)) = (1 + 1) + (g (n + 1) + g (n + 1)) := by ring
      _ ≤ (1 + 1) + (g (n + 2) + g n) := add_le_add le_rfl this
      _ = _ := by ring
  growth := by
    obtain ⟨C, hC⟩ := hg.growth
    refine ⟨1 + C, fun n => ?_⟩
    have h1 : (1 : ℝ≥0∞) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc 1 + g n ≤ 2 ^ n + C * 2 ^ n := add_le_add h1 (hC n)
      _ = _ := by push_cast; ring

theorem poisMean_one_add (μ : ℝ≥0) (g : ℕ → ℝ≥0∞) : poisMean μ (fun n => 1 + g n) = 1 + poisMean μ g := by
  unfold poisMean
  simp only [mul_add, mul_one, tsum_add, poisW_tsum]

theorem κE_toReal (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) : κE.toReal = (κQ H : ℝ) := by
  unfold κE κQ
  rw [landing_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fin]
  have hb24 : b ≤ H := hb ▸ hH ▸ subtreeHeight_le_total
  rw [hb, hH]
  have h24 : (2 : ℝ) ^ H = 2 ^ (H - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [h24]
  field_simp

/-- **The excess part is dominated by the `ḡ` table.** -/
theorem avgN_gS_le {H b k a : ℕ} (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) {t : PoisT} {o : OptF}
    (ho : checkOptF H b k a t o = true) (n : ℕ) :
    avgN (gS (o.c1 : ℝ)) n 0 ≤ ENNReal.ofReal (leafQ o.gt o.Jg n : ℝ) := by
  subst hk
  subst ha
  obtain ⟨hc1, -, -, -, -, -, h150, hgl, -, hlg, -, hgb, -, hgend, -⟩ := checkOptF_parts ho
  have hc1' : (0 : ℝ) < (o.c1 : ℝ) := by exact_mod_cast hc1
  have hκ := κE_toReal H b hH hb
  by_cases hn : n < t.n1 + 1
  · rw [leafQ_of_lt (by omega)]
    have hP1 := Ψ1R_le_tab n (by omega)
    have hP2 := Ψ2R_le_tab n (by omega)
    have hΨ1 : 0 ≤ Ψ1R n := by
      have := avgN_φF n
      exact (avgNR_nonneg coverAvg_nonneg n 0)
    have hΨ2 : 0 ≤ Ψ2R n := avgNR_nonneg (fun X => sq_nonneg _) n 0
    have hlin : avgN (gS (o.c1 : ℝ)) n 0 ≤ ENNReal.ofReal ((κQ H * (P1tab forsHeight).getD n 0 ^ forsTrees : ℚ) : ℝ) := by
      calc avgN (gS (o.c1 : ℝ)) n 0 ≤ avgN (fun Ms => ENNReal.ofReal κE.toReal * yM Ms) n 0 :=
            avgN_mono (fun Ms => gS_le_lin _ hc1' Ms) n 0
        _ = ENNReal.ofReal κE.toReal * ENNReal.ofReal (Ψ1R n) ^ forsTrees := by rw [avgN_const_mul, avgN_yM]
        _ ≤ _ := by
            rw [← ENNReal.ofReal_pow hΨ1, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            apply ENNReal.ofReal_le_ofReal
            rw [hκ]
            push_cast
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨ1 hP1 forsTrees) (by unfold κQ; positivity)
    have hsq : avgN (gS (o.c1 : ℝ)) n 0 ≤ ENNReal.ofReal ((κQ H ^ 2 * (P2tab forsHeight).getD n 0 ^ forsTrees / (4 * o.c1) : ℚ) : ℝ) := by
      calc avgN (gS (o.c1 : ℝ)) n 0 ≤ avgN (fun Ms => ENNReal.ofReal (κE.toReal ^ 2 / (4 * o.c1)) * yM Ms ^ 2) n 0 :=
            avgN_mono (fun Ms => gS_le_sq _ hc1' Ms) n 0
        _ = ENNReal.ofReal (κE.toReal ^ 2 / (4 * o.c1)) * ENNReal.ofReal (Ψ2R n) ^ forsTrees := by
            rw [avgN_const_mul, avgN_yM_sq]
        _ ≤ _ := by
            rw [← ENNReal.ofReal_pow hΨ2, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [hκ]
            push_cast
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨ2 hP2 forsTrees) (by unfold κQ; positivity)
    have hmin : avgN (gS (o.c1 : ℝ)) n 0 ≤ ENNReal.ofReal ((gBound H forsTrees forsHeight o n : ℚ) : ℝ) := by
      unfold gBound
      rcases min_choice (κQ H * (P1tab forsHeight).getD n 0 ^ forsTrees) (κQ H ^ 2 * (P2tab forsHeight).getD n 0 ^ forsTrees / (4 * o.c1)) with h | h <;>
        rw [h]
      · exact hlin
      · exact hsq
    exact le_trans hmin (ENNReal.ofReal_le_ofReal (by exact_mod_cast hgb n hn))
  · have hcap : avgN (gS (o.c1 : ℝ)) n 0 ≤ ENNReal.ofReal (κQ H : ℝ) := by
      calc avgN (gS (o.c1 : ℝ)) n 0 ≤ avgN (fun _ => ENNReal.ofReal κE.toReal) n 0 :=
            avgN_mono (fun Ms => le_trans (gS_le_lin _ hc1' Ms)
              (mul_le_of_le_one_right' (yM_le_one Ms))) n 0
        _ = _ := by rw [avgN_const, hκ]
    refine le_trans hcap (ENNReal.ofReal_le_ofReal ?_)
    have h := leafQ_ge_end hlg (n := n) (by omega)
    rw [hgl, show t.n1 + 1 - 1 = t.n1 by omega] at h
    exact_mod_cast le_trans hgend h

theorem opt_exp_le {H b k a : ℕ} {t : PoisT} {o : OptF} (ho : checkOptF H b k a t o = true) :
    Real.exp ((o.θ : ℝ) * o.c1) ≤ (o.eC : ℝ) := by
  obtain ⟨hc1, hθ, -, hs, heC, -⟩ := checkOptF_parts ho
  have h := exp_le_expUp (o.θ * o.c1) o.s t.P (by positivity) hs
  have h' : ((expUp (o.θ * o.c1) o.s t.P : ℚ) : ℝ) ≤ (o.eC : ℝ) := by exact_mod_cast heC
  push_cast at h
  linarith

/-- **The Chernoff factor is dominated by `1 + h̄`.** -/
theorem avgN_hS_le {H b k a : ℕ} (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) {t : PoisT} {o : OptF}
    (ho : checkOptF H b k a t o = true) (n : ℕ) :
    avgN (hS (o.c1 : ℝ) (o.θ : ℝ)) n 0 ≤ 1 + ENNReal.ofReal (leafQ o.ht o.Jh n : ℝ) := by
  subst hk
  subst ha
  obtain ⟨hc1, hθ, -, hs, heC, hA2, h150, -, hhl, -, hlh, -, hhb, -, hhend, -⟩ := checkOptF_parts ho
  have hc1' : (0 : ℝ) < (o.c1 : ℝ) := by exact_mod_cast hc1
  have hθ' : (0 : ℝ) < (o.θ : ℝ) := by exact_mod_cast hθ
  have hκ := κE_toReal H b hH hb
  have hexp := opt_exp_le ho
  have hκ0 : (0 : ℝ) ≤ (κQ H : ℝ) := by unfold κQ; positivity
  -- the cap
  have hcap : avgN (hS (o.c1 : ℝ) (o.θ : ℝ)) n 0 ≤ 1 + ENNReal.ofReal ((o.eC - 1 : ℚ) : ℝ) := by
    calc avgN (hS (o.c1 : ℝ) (o.θ : ℝ)) n 0 ≤ avgN (fun _ => ENNReal.ofReal (Real.exp ((o.θ : ℝ) * o.c1))) n 0 :=
          avgN_mono (fun Ms => hS_le_cap _ _ hθ' Ms) n 0
      _ = ENNReal.ofReal (Real.exp ((o.θ : ℝ) * o.c1)) := avgN_const _ n 0
      _ ≤ ENNReal.ofReal (1 + ((o.eC - 1 : ℚ) : ℝ)) := ENNReal.ofReal_le_ofReal (by push_cast; linarith)
      _ = _ := by
          have : (0 : ℝ) ≤ ((o.eC - 1 : ℚ) : ℝ) := by
            have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ (o.θ : ℝ) * o.c1)
            push_cast; linarith
          rw [ENNReal.ofReal_add zero_le_one this, ENNReal.ofReal_one]
  by_cases hn : n < t.n1 + 1
  · rw [leafQ_of_lt (by omega)]
    have hP1 := Ψ1R_le_tab n (by omega)
    have hP2 := Ψ2R_le_tab n (by omega)
    have hΨ1 : 0 ≤ Ψ1R n := avgNR_nonneg coverAvg_nonneg n 0
    have hΨ2 : 0 ≤ Ψ2R n := avgNR_nonneg (fun X => sq_nonneg _) n 0
    set A2r : ℝ := (Real.exp ((o.θ : ℝ) * o.c1) - 1 - (o.θ : ℝ) * o.c1) / (o.c1 : ℝ) ^ 2 with hA2r
    have hA2r0 : 0 ≤ A2r := by
      have := Real.add_one_le_exp ((o.θ : ℝ) * o.c1)
      exact div_nonneg (by linarith) (by positivity)
    have hA2le : A2r ≤ (o.A2 : ℝ) := by
      have h' : (((o.eC - 1 - o.θ * o.c1) / o.c1 ^ 2 : ℚ) : ℝ) ≤ (o.A2 : ℝ) := by exact_mod_cast hA2
      push_cast at h'
      refine le_trans ?_ h'
      rw [hA2r]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hquad : avgN (hS (o.c1 : ℝ) (o.θ : ℝ)) n 0 ≤
        1 + ENNReal.ofReal ((o.θ * κQ H * (P1tab forsHeight).getD n 0 ^ forsTrees + o.A2 * κQ H ^ 2 * (P2tab forsHeight).getD n 0 ^ forsTrees : ℚ) : ℝ) := by
      calc avgN (hS (o.c1 : ℝ) (o.θ : ℝ)) n 0 ≤ avgN (fun Ms => 1 + ENNReal.ofReal ((o.θ : ℝ) * κE.toReal) * yM Ms +
            ENNReal.ofReal (A2r * κE.toReal ^ 2) * yM Ms ^ 2) n 0 :=
            avgN_mono (fun Ms => hS_le_quad _ _ hc1' hθ' Ms) n 0
        _ = 1 + ENNReal.ofReal ((o.θ : ℝ) * κE.toReal) * ENNReal.ofReal (Ψ1R n) ^ forsTrees +
            ENNReal.ofReal (A2r * κE.toReal ^ 2) * ENNReal.ofReal (Ψ2R n) ^ forsTrees := by
            rw [avgN_add, avgN_add, avgN_const, avgN_const_mul, avgN_const_mul, avgN_yM, avgN_yM_sq]
        _ ≤ _ := by
            rw [add_assoc]
            refine add_le_add le_rfl ?_
            rw [← ENNReal.ofReal_pow hΨ1, ← ENNReal.ofReal_pow hΨ2, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [hκ]
            push_cast
            have h1 := pow_le_pow_left₀ hΨ1 hP1 forsTrees
            have h2 := pow_le_pow_left₀ hΨ2 hP2 forsTrees
            have hP20 : (0 : ℝ) ≤ Ψ2R n ^ forsTrees := by positivity
            apply add_le_add
            · rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hκ0) hθ'.le
            · calc A2r * (κQ H : ℝ) ^ 2 * Ψ2R n ^ forsTrees ≤ (o.A2 : ℝ) * (κQ H : ℝ) ^ 2 * Ψ2R n ^ forsTrees := by gcongr
                _ ≤ _ := by
                    have hA20 : (0 : ℝ) ≤ (o.A2 : ℝ) := le_trans hA2r0 hA2le
                    gcongr
    have hmin : avgN (hS (o.c1 : ℝ) (o.θ : ℝ)) n 0 ≤ 1 + ENNReal.ofReal ((hBound H forsTrees forsHeight o n : ℚ) : ℝ) := by
      unfold hBound
      rcases min_choice (o.eC - 1) (o.θ * κQ H * (P1tab forsHeight).getD n 0 ^ forsTrees + o.A2 * κQ H ^ 2 * (P2tab forsHeight).getD n 0 ^ forsTrees) with h | h <;>
        rw [h]
      · exact hcap
      · exact hquad
    exact le_trans hmin (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast hhb n hn)))
  · refine le_trans hcap (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have h := leafQ_ge_end hlh (n := n) (by omega)
    rw [hhl, show t.n1 + 1 - 1 = t.n1 by omega] at h
    exact_mod_cast le_trans hhend h

/-- The Chernoff prefactor at a threshold. -/
theorem pref_le (θ cthr : ℚ) (J P : ℕ) (hθ : 0 < θ) (hc : 0 ≤ cthr) :
    Real.exp (-(θ : ℝ) * cthr) / (Real.exp 1 * θ) ≤ ((1 / (expLow (θ * cthr) J P * eLowQ * θ) : ℚ) : ℝ) := by
  have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hE := expLow_le (θ * cthr) J P (by positivity)
  have hE1 : (1 : ℝ) ≤ (expLow (θ * cthr) J P : ℝ) := by exact_mod_cast one_le_expLow (θ * cthr) J P (by positivity)
  have he := eLowQ_le
  have he0 : (0 : ℝ) < (eLowQ : ℝ) := by unfold eLowQ; norm_num
  push_cast at hE ⊢
  rw [neg_mul, Real.exp_neg, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  calc (expLow (θ * cthr) J P : ℝ) * eLowQ * θ ≤ Real.exp ((θ : ℝ) * cthr) * Real.exp 1 * θ := by gcongr
    _ = _ := by ring

/-- **The rate's scalars**: over the `2^b` starts, the weights `α = 2^-b` and `γ = λ w / 2^b` total
`1` and `λ w`, and a rate `N / 2^b + q λ w / 2^b` at most `μ` is `N α + q γ ≤ μ`. -/
theorem rate_scalars {b : ℕ} (hb : subtreeHeight = b) {w lam : ℝ≥0∞} (hw : w ≤ 1) (hlam : lam ≤ 1)
    {N q : ℕ} (μ : ℝ≥0) (hrate : (N : ℝ) / 2 ^ b + (q : ℝ) * (lam * w).toReal / 2 ^ b ≤ (μ : ℝ)) :
    ∃ α γ : ℝ≥0, (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * α = 1 ∧
      (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * γ = lam * w ∧
      (N : ℝ≥0) * α + (q : ℝ≥0) * γ ≤ μ := by
  have hlw : lam * w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' hlam hw)
  have hcard : Fintype.card (Fin (2 ^ subtreeHeight)) = 2 ^ b := by rw [Fintype.card_fin, hb]
  have h2b0 : ((2 : ℝ≥0) ^ b) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hL : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ b := by rw [hcard]; push_cast; rfl
  refine ⟨((2 : ℝ≥0) ^ b)⁻¹, (lam * w).toNNReal / (2 : ℝ≥0) ^ b, ?_, ?_, ?_⟩
  · rw [hL, ENNReal.coe_inv h2b0]
    push_cast
    exact ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · rw [hL, ENNReal.coe_div h2b0, ENNReal.coe_toNNReal hlw]
    push_cast
    exact ENNReal.mul_div_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · rw [← NNReal.coe_le_coe]
    push_cast
    calc (N : ℝ) * ((2 : ℝ) ^ b)⁻¹ + (q : ℝ) * ((lam * w).toReal / 2 ^ b)
        = (N : ℝ) / 2 ^ b + (q : ℝ) * (lam * w).toReal / 2 ^ b := by ring
      _ ≤ _ := hrate

/-- **One option bounds the FORS H-term**: `H ≤ B` whenever the rate `N / 2^b + q λ w / 2^b` is
below the table rate and the base `b0` is at least the threshold `cthr`. -/
theorem hTermO_le_optF {H b k a : ℕ} (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (t : PoisT) (o : OptF) (ht : checkPT t = true)
    (ho : checkOptF H b k a t o = true) (w lam : ℝ≥0∞) (hw : w ≤ 1) (hlam : lam ≤ 1) (N q : ℕ)
    (hrate : (N : ℝ) / 2 ^ b + (q : ℝ) * (lam * w).toReal / 2 ^ b ≤ (t.mu : ℝ))
    (b0 : ℝ≥0∞) (hb0 : ENNReal.ofReal (o.cthr : ℝ) ≤ b0) :
    hTermO (Finset.univ : Finset View) w lam N q (ForsPotential.excess b0) ≤ ENNReal.ofReal (o.B : ℝ) := by
  obtain ⟨hc1, hθ, hcthr, -, -, -, -, hgl, hhl, hlg, hlh, -, -, -, -, hEg, hEe, hB, hEg0, hEe0⟩ := checkOptF_parts ho
  have hθ' : (0 : ℝ) < (o.θ : ℝ) := by exact_mod_cast hθ
  have hcard : Fintype.card (Fin (2 ^ subtreeHeight)) = 2 ^ b := by rw [Fintype.card_fin, hb]
  have hL : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ b := by rw [hcard]; push_cast; rfl
  set μ : ℝ≥0 := ⟨(t.mu : ℝ), by exact_mod_cast t.mu_nonneg⟩ with hμdef
  obtain ⟨α, γ, hα, hγ, hμ⟩ := rate_scalars hb hw hlam μ hrate
  have hmain := hTermO_fors_le w lam hw hlam N q b0 (o.cthr : ℝ) (o.c1 : ℝ) (o.θ : ℝ) hb0 hθ'
    (fun n => ENNReal.ofReal (leafQ o.gt o.Jg n : ℝ)) (fun n => 1 + ENNReal.ofReal (leafQ o.ht o.Jh n : ℝ))
    (leaf_sepGood hlg) (SepGood.one_add (leaf_sepGood hlh)) (avgN_gS_le hH hb hk ha ho) (avgN_hS_le hH hb hk ha ho) α γ hα hγ μ hμ
  rw [poisMean_one_add] at hmain
  have hg := poisMean_leaf_le ht hlg hgl
  have hh := poisMean_leaf_le ht hlh hhl
  rw [← hμdef] at hg hh
  have hEg' : poisMean μ (fun n => ENNReal.ofReal (leafQ o.gt o.Jg n : ℝ)) ≤ ENNReal.ofReal (o.Eg : ℝ) :=
    le_trans hg (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hEg))
  have hEe' : poisMean μ (fun n => ENNReal.ofReal (leafQ o.ht o.Jh n : ℝ)) ≤ ENNReal.ofReal (o.Ee : ℝ) :=
    le_trans hh (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hEe))
  have hp := pref_le o.θ o.cthr t.J t.P hθ hcthr
  set prefQ : ℚ := 1 / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) with hprefQ
  have hpref0 : 0 ≤ prefQ := by
    rw [hprefQ]
    have := one_le_expLow (o.θ * o.cthr) t.J t.P (by positivity)
    have : (0 : ℚ) < eLowQ := by unfold eLowQ; norm_num
    positivity
  have hsq0 : 0 ≤ sqUp t.P b (1 + o.Ee) := by
    have h := sqUp_ge t.P b (1 + o.Ee) ((1 + o.Ee : ℚ) : ℝ) (by push_cast; positivity) le_rfl
    have h0 : (0 : ℝ) ≤ ((1 + o.Ee : ℚ) : ℝ) ^ (2 ^ b) := by push_cast; positivity
    exact_mod_cast le_trans h0 h
  rw [hL, hcard] at hmain
  calc hTermO (Finset.univ : Finset View) w lam N q (ForsPotential.excess b0)
      ≤ (2 : ℝ≥0∞) ^ b * ENNReal.ofReal (o.Eg : ℝ) +
          ENNReal.ofReal (prefQ : ℝ) * ENNReal.ofReal ((1 + o.Ee : ℚ) : ℝ) ^ (2 ^ b) := by
        refine le_trans hmain (add_le_add (mul_le_mul_right hEg' _) (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) ?_))
        refine pow_le_pow_left' ?_ _
        rw [show ((1 + o.Ee : ℚ) : ℝ) = 1 + (o.Ee : ℝ) by push_cast; ring, ENNReal.ofReal_add zero_le_one
          (by exact_mod_cast hEe0), ENNReal.ofReal_one]
        exact add_le_add le_rfl hEe'
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ b * o.Eg) + ENNReal.ofReal (prefQ : ℝ) * ENNReal.ofReal (sqUp t.P b (1 + o.Ee) : ℝ) := by
        gcongr
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        · exact ofReal_pow_le_sqUp t.P b (1 + o.Ee)
    _ = ENNReal.ofReal (((2 : ℚ) ^ b * o.Eg + sqUp t.P b (1 + o.Ee) * prefQ : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_mul (by exact_mod_cast hpref0), ← ENNReal.ofReal_add (by
          have : (0 : ℝ) ≤ (o.Eg : ℝ) := by exact_mod_cast hEg0
          positivity) (mul_nonneg (by exact_mod_cast hpref0) (by exact_mod_cast hsq0))]
        push_cast
        ring_nf
    _ ≤ ENNReal.ofReal (o.B : ℝ) := by
        apply ENNReal.ofReal_le_ofReal
        have h8' : ((2 : ℚ) ^ b * o.Eg + sqUp t.P b (1 + o.Ee) * prefQ) ≤ o.B := by
          rw [hprefQ, mul_one_div]
          exact hB
        exact_mod_cast h8'
end FORS.Security.H0
end

end

-- FORS/CoverBound/IntTables.lean
section

@[expose] public section

/-! **Integer tables.** The leaf tables of the certificates are computed in integers: numerators over a
power of two, made convex and increasing (`convexZ`), read as rationals (`overP`), extended with the
slope `leafJ` and averaged against a Poisson table in one integer sum (`meanZ`); the exponential series
of `expLow` is summed in integers (`expLowN`). Shared by the options (`CoverBound/HTermOptionJ.lean`) and
the certificates rebuilt from their scalars (`Certificates/Build.lean`). -/

namespace FORS.Security.H0

open FORS.Base.H0

/-! ### Extension slopes -/

/-- The extension slope of a leaf table with cap `cap`. -/
def leafJ (n1 : ℕ) (tab : List ℚ) (cap : ℚ) : ℚ :=
  max (max (tab.getD n1 0 - tab.getD (n1 - 1) 0) (cap - tab.getD n1 0)) 0

/-! ### Convex integer tables -/

theorem getD_eq_get {α : Type*} {l : List α} {n : ℕ} {d : α} (h : n < l.length) : l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The loop of `convexZ`: each entry raised to at least the line through the two before it. -/
def convexGoZ : ℤ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | a, b, x :: xs => max x (2 * b - a) :: convexGoZ b (max x (2 * b - a)) xs

/-- The least convex increasing list above a list (from the left). -/
def convexZ : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: xs => x :: max y x :: convexGoZ x (max y x) xs

theorem length_convexGoZ : ∀ (a b : ℤ) (xs : List ℤ), (convexGoZ a b xs).length = xs.length
  | _, _, [] => rfl
  | _, _, _ :: xs => by simp only [convexGoZ, List.length_cons, length_convexGoZ _ _ xs]

theorem length_convexZ : ∀ xs : List ℤ, (convexZ xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: xs => by simp only [convexZ, List.length_cons, length_convexGoZ]

theorem le_convexGoZ : ∀ (a b : ℤ) (xs : List ℤ) (n : ℕ), n < xs.length →
    xs.getD n 0 ≤ (convexGoZ a b xs).getD n 0
  | _, _, [], _, h => absurd h (Nat.not_lt_zero _)
  | _, _, _ :: _, 0, _ => by simp only [convexGoZ, List.getD_cons_zero]; exact le_max_left _ _
  | _, _, _ :: xs, n + 1, h => by
      simp only [convexGoZ, List.getD_cons_succ]
      exact le_convexGoZ _ _ xs n (by simpa using h)

theorem le_convexZ : ∀ (xs : List ℤ) (n : ℕ), n < xs.length → xs.getD n 0 ≤ (convexZ xs).getD n 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], 0, _ => le_rfl
  | [_], _ + 1, h => absurd h (by simp)
  | _ :: _ :: _, 0, _ => le_rfl
  | _ :: _ :: _, 1, _ => by
      simp only [convexZ, List.getD_cons_succ, List.getD_cons_zero]; exact le_max_left _ _
  | _ :: _ :: xs, n + 2, h => by
      simp only [convexZ, List.getD_cons_succ]
      exact le_convexGoZ _ _ xs n (by simpa using h)

/-- Increasing and convex, as `checkLeaf` reads it. -/
def LeafShape {α : Type*} [Zero α] [Add α] [Mul α] [OfNat α 2] [LE α] (l : List α) : Prop :=
  (∀ n < l.length - 1, l.getD n 0 ≤ l.getD (n + 1) 0) ∧
    (∀ n < l.length - 2, 2 * l.getD (n + 1) 0 ≤ l.getD n 0 + l.getD (n + 2) 0)

theorem shape_convexGoZ : ∀ (a b : ℤ) (xs : List ℤ), a ≤ b → LeafShape (a :: b :: convexGoZ a b xs)
  | a, b, [], hab => by
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · simp only [convexGoZ, List.length_cons, List.length_nil] at hn
        obtain rfl : n = 0 := by omega
        simpa using hab
      · simp only [convexGoZ, List.length_cons, List.length_nil] at hn
        omega
  | a, b, x :: xs, hab => by
      have hc : b ≤ max x (2 * b - a) := le_trans (by omega) (le_max_right _ _)
      have hc2 : 2 * b ≤ a + max x (2 * b - a) := by have := le_max_right x (2 * b - a); omega
      obtain ⟨ih1, ih2⟩ := shape_convexGoZ b (max x (2 * b - a)) xs hc
      simp only [convexGoZ]
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · cases n with
        | zero => simpa using hab
        | succ n =>
            have := ih1 n (by simp only [List.length_cons] at hn ⊢; omega)
            simpa only [List.getD_cons_succ] using this
      · cases n with
        | zero => simpa using hc2
        | succ n =>
            have := ih2 n (by simp only [List.length_cons] at hn ⊢; omega)
            simpa only [List.getD_cons_succ] using this

theorem shape_convexZ : ∀ xs : List ℤ, LeafShape (convexZ xs)
  | [] => ⟨fun n hn => by simp [convexZ] at hn, fun n hn => by simp [convexZ] at hn⟩
  | [_] => ⟨fun n hn => by simp [convexZ] at hn, fun n hn => by simp [convexZ] at hn⟩
  | x :: y :: xs => shape_convexGoZ x (max y x) xs (le_max_right _ _)

/-- The loop of `convexN`. -/
def convexGoN : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | a, b, x :: xs => max x (2 * b - a) :: convexGoN b (max x (2 * b - a)) xs

/-- `convexZ` on natural numbers (`convexN_map`), which the kernel evaluates in fewer steps. -/
def convexN : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs => x :: max y x :: convexGoN x (max y x) xs

theorem convexGoN_map : ∀ (a b : ℕ) (xs : List ℕ),
    (convexGoN a b xs).map (↑) = convexGoZ a b (xs.map (↑) : List ℤ)
  | _, _, [] => rfl
  | a, b, x :: xs => by
      have e : ((max x (2 * b - a) : ℕ) : ℤ) = max (x : ℤ) (2 * b - a) := by omega
      simp only [convexGoN, convexGoZ, List.map_cons, e, convexGoN_map b _ xs]

theorem convexN_map : ∀ xs : List ℕ, (convexN xs).map (↑) = convexZ (xs.map (↑) : List ℤ)
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by
      have e : ((max y x : ℕ) : ℤ) = max (y : ℤ) x := by omega
      simp only [convexN, convexZ, List.map_cons, e, convexGoN_map]

theorem length_convexN (xs : List ℕ) : (convexN xs).length = xs.length := by
  rw [← List.length_map (f := ((↑) : ℕ → ℤ)), convexN_map, length_convexZ, List.length_map]

/-- The rationals of the numerators `ks` over `2^P`. -/
def overP (P : ℕ) (ks : List ℤ) : List ℚ := ks.map fun k : ℤ => (k : ℚ) / 2 ^ P

theorem length_overP (P : ℕ) (ks : List ℤ) : (overP P ks).length = ks.length := by simp [overP]

theorem getD_overP {P : ℕ} {ks : List ℤ} {n : ℕ} (h : n < ks.length) :
    (overP P ks).getD n 0 = (ks.getD n 0 : ℚ) / 2 ^ P := by
  rw [getD_eq_get (by rw [length_overP]; exact h), getD_eq_get h]
  simp [overP]

theorem shape_overP (P : ℕ) {ks : List ℤ} (h : LeafShape ks) : LeafShape (overP P ks) := by
  have hP : (0 : ℚ) < 2 ^ P := by positivity
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [length_overP] at hn
    rw [getD_overP (by omega), getD_overP (by omega)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.1 n hn) hP.le
  · rw [length_overP] at hn
    rw [getD_overP (by omega), getD_overP (by omega), getD_overP (by omega), ← mul_div_assoc, ← add_div,
      div_le_div_iff_of_pos_right hP]
    exact_mod_cast h.2 n hn

theorem checkLeaf_overP {P n1 : ℕ} {ks : List ℤ} (hl : ks.length = n1 + 1) (h1 : 1 ≤ n1)
    (h0 : 0 ≤ (overP P (convexZ ks)).getD 0 0) (cap : ℚ) :
    checkLeaf (overP P (convexZ ks)) (leafJ n1 (overP P (convexZ ks)) cap) = true := by
  have hs := shape_overP P (shape_convexZ ks)
  have hl' : (overP P (convexZ ks)).length = n1 + 1 := by rw [length_overP, length_convexZ, hl]
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by omega, h0⟩, hs.1⟩, hs.2⟩, ?_⟩
  rw [hl', show n1 + 1 - 1 = n1 by omega, show n1 + 1 - 2 = n1 - 1 by omega]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem le_leafJ (n1 : ℕ) (tab : List ℚ) (cap : ℚ) : cap ≤ tab.getD n1 0 + leafJ n1 tab cap := by
  have : cap - tab.getD n1 0 ≤ leafJ n1 tab cap := le_trans (le_max_right _ _) (le_max_left _ _)
  linarith

/-- A bound `f` below the numerators `ks` over `2^P` stays below the convex table. -/
theorem le_overP {P : ℕ} {ks : List ℤ} {n : ℕ} (h : n < ks.length) {f : ℚ} (hf : f ≤ (ks.getD n 0 : ℚ) / 2 ^ P) :
    f ≤ (overP P (convexZ ks)).getD n 0 := by
  rw [getD_overP (by rw [length_convexZ]; exact h)]
  exact le_trans hf (div_le_div_of_nonneg_right (by exact_mod_cast le_convexZ ks n h) (by positivity))

/-! ### Rounding up in integers

`cdivZ` and its two bounds are in `Scheme/RandomOracle.lean`, with the moment numerators. -/

theorem min_overP (a b : ℤ) (P : ℕ) : ((min a b : ℤ) : ℚ) / 2 ^ P = min ((a : ℚ) / 2 ^ P) ((b : ℚ) / 2 ^ P) := by
  rw [Int.cast_min, min_div_div_right (by positivity)]

/-- `rup` of a quotient of integers. -/
theorem rup_intCast_div (N : ℤ) (D P : ℕ) : rup ((N : ℚ) / D) P = mkRat (cdivZ (N * 2 ^ P) D) (2 ^ P) := by
  unfold rup
  rw [Rat.mkRat_eq_div, cdivZ_eq_ceil]
  push_cast
  congr 2
  ring_nf

/-! ### Tables from the moment tables -/

/-- `f` on the first `n1 + 1` entries of two lists. -/
def zipTab {α β γ : Type*} (n1 : ℕ) (f : α → β → γ) (l : List α) (l' : List β) : List γ :=
  (List.zipWith f l l').take (n1 + 1)

theorem length_zipTab {α β γ : Type*} {n1 : ℕ} {f : α → β → γ} {l : List α} {l' : List β}
    (h : n1 + 1 ≤ l.length) (h' : n1 + 1 ≤ l'.length) : (zipTab n1 f l l').length = n1 + 1 := by
  simp [zipTab]; omega

theorem getD_zipTab {α β γ : Type*} {n1 n : ℕ} {f : α → β → γ} {l : List α} {l' : List β} {a : α} {b : β} {c : γ}
    (h : n1 + 1 ≤ l.length) (h' : n1 + 1 ≤ l'.length) (hn : n < n1 + 1) :
    (zipTab n1 f l l').getD n c = f (l.getD n a) (l'.getD n b) := by
  rw [getD_eq_get (by rw [length_zipTab h h']; exact hn), getD_eq_get (by omega), getD_eq_get (by omega)]
  simp [zipTab]

theorem getD_tab {L : List ℕ} {T : List ℚ} (hT : L.map (fun x : ℕ => (x : ℚ) / 2 ^ 128) = T) {n : ℕ}
    (hn : n < L.length) : T.getD n 0 = (L.getD n 0 : ℚ) / 2 ^ 128 := by
  rw [← hT, getD_eq_get (by simpa using hn), getD_eq_get hn]; simp

/-- `2^k` in `ℤ`, by the power in `ℕ`. -/
abbrev p2 (k : ℕ) : ℤ := ((2 ^ k : ℕ) : ℤ)

theorem p2_pos (k : ℕ) : 0 < p2 k := by unfold p2; exact_mod_cast Nat.two_pow_pos k

/-- A power of a moment-table entry, over one power of two. -/
theorem tab_pow (x : ℚ) (k : ℕ) : (x / 2 ^ 128) ^ k = x ^ k / 2 ^ (128 * k) := by
  rw [div_pow, ← pow_mul]

/-! ### Entries in natural numbers

The kernel evaluates an entry of a table in `ℕ` in far fewer steps than the same entry in `ℤ`;
`gNat_eq` and `hNat_eq` give the `ℤ` forms the bounds are proved for. -/

/-- The excess entry from the moment numerators `x`, `y` and the cap `cn / cd` (over `2^191`). -/
def gNat (H k cn cd x y : ℕ) : ℕ :=
  min (cdiv (Nat.pow x k * 2 ^ 191) (2 ^ (H + 128 * k)))
    (cdiv (Nat.pow y k * cd * 2 ^ 191) (2 ^ (2 * H + 128 * k) * 4 * cn))

/-- The quadratic entry from the moment numerators `x`, `y`, `θ = tn / td` and `A2 = an / ad`
(over `2^128`). -/
def hNat (H k tn td an ad x y : ℕ) : ℕ :=
  cdiv ((tn * ad * Nat.pow x k * 2 ^ H + an * td * Nat.pow y k) * 2 ^ 128) (td * ad * 2 ^ (2 * H + 128 * k))

theorem gNat_eq {c1 : ℚ} (hc : 0 < c1) (H k x y : ℕ) :
    (gNat H k c1.num.toNat c1.den x y : ℤ) = min (cdivZ (((x ^ k : ℕ) : ℤ) * 2 ^ 191) (p2 (H + 128 * k)))
      (cdivZ (((y ^ k * c1.den : ℕ) : ℤ) * 2 ^ 191) (p2 (2 * H + 128 * k) * 4 * c1.num)) := by
  have hn : c1.num = (c1.num.toNat : ℤ) := (Int.toNat_of_nonneg (Rat.num_pos.mpr hc).le).symm
  have hn' : 0 < c1.num.toNat := by have := Rat.num_pos.mpr hc; omega
  unfold gNat p2
  rw [Nat.cast_min]
  conv_rhs => rw [hn]
  congr 1
  · rw [show ((x ^ k : ℕ) : ℤ) * 2 ^ 191 = ((Nat.pow x k * 2 ^ 191 : ℕ) : ℤ) by push_cast; rfl,
      cdivZ_natCast _ _ (by positivity)]
  · rw [show ((y ^ k * c1.den : ℕ) : ℤ) * 2 ^ 191 = ((Nat.pow y k * c1.den * 2 ^ 191 : ℕ) : ℤ) by push_cast; rfl,
      show ((2 ^ (2 * H + 128 * k) : ℕ) : ℤ) * 4 * (c1.num.toNat : ℤ) =
        ((2 ^ (2 * H + 128 * k) * 4 * c1.num.toNat : ℕ) : ℤ) by push_cast; rfl,
      cdivZ_natCast _ _ (by positivity)]

theorem hNat_eq {θ A2 : ℚ} (hθ : 0 ≤ θ) (hA : 0 ≤ A2) (H k x y : ℕ) :
    (hNat H k θ.num.toNat θ.den A2.num.toNat A2.den x y : ℤ) =
      cdivZ ((θ.num * A2.den * ((x ^ k : ℕ) : ℤ) * p2 H + A2.num * θ.den * ((y ^ k : ℕ) : ℤ)) * 2 ^ 128)
        (θ.den * A2.den * p2 (2 * H + 128 * k)) := by
  have hθn : θ.num = (θ.num.toNat : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hθ)).symm
  have hAn : A2.num = (A2.num.toNat : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hA)).symm
  unfold hNat p2
  rw [hθn, hAn, ← cdivZ_natCast _ _ (by have := θ.den_pos; have := A2.den_pos; positivity)]
  push_cast
  rfl

/-! ### Means -/

/-- The mean `poisMean` of `leafQ` over the table `overP P ks`, the weights times the numerators
summed in integers. -/
def meanZ (t : PoisT) (P : ℕ) (ks : List ℤ) (J : ℚ) : ℚ :=
  ((List.zipWith (fun (p : ℕ) (k : ℤ) => (p : ℤ) * k) t.pm ks).sum : ℚ) / 2 ^ (t.P + P) +
    t.pb (t.n1 + 1) * ((overP P ks).getD t.n1 0 / (1 - t.r) + J / (1 - t.r) ^ 2)

theorem sum_map_div (l : List ℚ) (c : ℚ) : (l.map (· / c)).sum = l.sum / c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_div]

theorem meanZ_eq {t : PoisT} {P : ℕ} {ks : List ℤ} (J : ℚ) (hk : ks.length = t.n1 + 1) (hp : 2 ≤ t.pm.length) :
    ((List.range (t.n1 + 1)).map fun n => t.pb n * (overP P ks).getD n 0).sum +
      t.pb (t.n1 + 1) * ((overP P ks).getD t.n1 0 / (1 - t.r) + J / (1 - t.r) ^ 2) = meanZ t P ks J := by
  have hn : t.pm.length = t.n1 + 2 := by unfold PoisT.n1; omega
  have hl : ((List.range (t.n1 + 1)).map fun n => t.pb n * (overP P ks).getD n 0) =
      ((List.zipWith (fun (p : ℕ) (k : ℤ) => (p : ℤ) * k) t.pm ks).map (fun z : ℤ => (z : ℚ))).map
        (· / 2 ^ (t.P + P)) := by
    apply List.ext_getElem
    · simp [hk, hn]
    · intro i h1 _
      have hi : i < t.n1 + 1 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
      unfold PoisT.pb
      rw [getD_overP (by omega), getD_eq_get (show i < ks.length by omega),
        getD_eq_get (show i < t.pm.length by omega)]
      push_cast
      field_simp
      ring
  unfold meanZ
  rw [hl, sum_map_div, Int.cast_list_sum]

/-! ### The exponential series in integers -/

/-- `expLowGo` on numerators over `2^P`, for `u = un / ud`: the terms `k`, the partial sum `A`. -/
def expLowN (un ud P : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, k, A => A + k
  | r + 1, j, k, A => expLowN un ud P r (j + 1) (k * un / (ud * (j + 1))) (A + k)

theorem expLowGo_eq {u : ℚ} {un ud P : ℕ} (hu : u = (un : ℚ) / ud) (hd : 0 < ud) :
    ∀ (r j k A : ℕ), expLowGo u P r j ((k : ℚ) / 2 ^ P) ((A : ℚ) / 2 ^ P) =
      (expLowN un ud P r j k A : ℚ) / 2 ^ P
  | 0, _, k, A => by simp only [expLowGo, expLowN]; push_cast; ring
  | r + 1, j, k, A => by
      simp only [expLowGo, expLowN]
      rw [← expLowGo_eq hu hd r (j + 1) (k * un / (ud * (j + 1))) (A + k)]
      congr 1
      · unfold rdown
        have e : (k : ℚ) / 2 ^ P * u / ((j : ℚ) + 1) * 2 ^ P = ((k * un : ℕ) : ℚ) / ((ud * (j + 1) : ℕ) : ℚ) := by
          rw [hu]; push_cast; field_simp
        rw [e, Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.cast_natCast]
      · push_cast; ring

/-- **`expLow` in integers.** -/
theorem expLow_eq {u : ℚ} {un ud J P : ℕ} (hd : 0 < ud) (hu : u = (un : ℚ) / ud) :
    expLow u J P = (expLowN un ud P J 0 (2 ^ P) 0 : ℚ) / 2 ^ P := by
  unfold expLow
  rw [← expLowGo_eq hu hd]
  push_cast
  rw [div_self (by positivity), zero_div]

theorem le_ceilDiv (a d : ℕ) (hd : 0 < d) : a ≤ (a + (d - 1)) / d * d := by
  have h1 := Nat.div_add_mod (a + (d - 1)) d
  have h2 := Nat.mod_lt (a + (d - 1)) hd
  rw [Nat.mul_comm]
  omega

end FORS.Security.H0
end

end

-- FORS/CoverBound/NearMoment.lean
section

@[expose] public section

/-! **The near moment.** A target is *near covered* at the free tree `κ` when every other tree is
covered. The near value of the marks at an index, summed over the free tree, has per-index mean
`Σ_κ Ψ1(n)^(k-1)`: the free tree contributes a factor one. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete H0Avg FORS.Base.Domination

/-! ### The near value of an index -/

open Classical in
/-- The per-tree factor of the near value: one at the free tree `κ`, the cover fraction elsewhere. -/
noncomputable def nearFactor (κ κ' : FTree) (Xs : Multiset FLeaf) : ℝ≥0∞ :=
  freshAvg Finset.univ fun t : FLeaf => if κ' = κ ∨ CoverF t Xs then 1 else 0

theorem nearFactor_self (κ : FTree) (Xs : Multiset FLeaf) : nearFactor κ κ Xs = 1 := by
  unfold nearFactor
  simp only [true_or, ite_true]
  exact freshAvg_const _ Finset.univ_nonempty 1

theorem nearFactor_of_ne {κ κ' : FTree} (h : κ' ≠ κ) (Xs : Multiset FLeaf) : nearFactor κ κ' Xs = φF Xs := by
  unfold nearFactor φF
  congr 1
  funext t
  by_cases hc : CoverF t Xs
  · rw [ite_eq_left (Or.inr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => h'.elim h hc), ite_eq_right hc]

/-- **The near value of a multiset of disclosed marks at one index.** -/
noncomputable def yN (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ∑ κ, ∏ κ', nearFactor κ κ' (Ms.map fun m => m κ')

theorem avgN_sum_fin {U : Type} [Fintype U] [Nonempty U] {β : Type} [DecidableEq β] (s : Finset β)
    (φ : β → Multiset U → ℝ≥0∞) (n : ℕ) (X : Multiset U) :
    avgN (fun Y => ∑ b ∈ s, φ b Y) n X = ∑ b ∈ s, avgN (φ b) n X := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact avgN_const 0 n X
  | insert b s hb ih =>
      have h1 : (fun Y => ∑ b' ∈ insert b s, φ b' Y) = fun Y => φ b Y + ∑ b' ∈ s, φ b' Y :=
        funext fun Y => Finset.sum_insert hb
      rw [h1, avgN_add, ih, Finset.sum_insert hb]

/-- **`E[near | n] = Σ_κ Ψ1(n)^(k-1)`.** -/
theorem avgN_yN (n : ℕ) :
    avgN yN n 0 = ∑ _κ : FTree, ENNReal.ofReal (Ψ1R n) ^ (forsTrees - 1) := by
  unfold yN
  rw [avgN_sum_fin]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [avgN_prod_coords (nearFactor κ) n 0]
  simp only [Multiset.map_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
  have h1 : avgN (nearFactor κ κ) n 0 = 1 := by
    rw [show nearFactor κ κ = fun _ => 1 from funext (nearFactor_self κ)]
    exact avgN_const 1 n 0
  have h2 : ∀ κ' ∈ Finset.univ.erase κ, avgN (nearFactor κ κ') n 0 = ENNReal.ofReal (Ψ1R n) := by
    intro κ' hκ'
    rw [show nearFactor κ κ' = φF from funext (nearFactor_of_ne (Finset.ne_of_mem_erase hκ'))]
    exact avgN_φF n
  rw [h1, one_mul, Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_ftree]

theorem nearFactor_le_one (κ κ' : FTree) (Xs : Multiset FLeaf) : nearFactor κ κ' Xs ≤ 1 := by
  classical
  unfold nearFactor
  calc freshAvg Finset.univ (fun t : FLeaf => if κ' = κ ∨ CoverF t Xs then (1 : ℝ≥0∞) else 0)
      ≤ freshAvg Finset.univ (fun _ : FLeaf => (1 : ℝ≥0∞)) :=
        freshAvg_mono _ fun t _ => by split_ifs <;> simp
    _ = 1 := by rw [freshAvg_const _ Finset.univ_nonempty]

theorem yN_le (Ms : Multiset (FTree → FLeaf)) : yN Ms ≤ forsTrees := by
  unfold yN
  calc ∑ κ, ∏ κ', nearFactor κ κ' (Ms.map fun m => m κ') ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun κ _ => Finset.prod_le_one fun κ' _ => nearFactor_le_one κ κ' _
    _ = forsTrees := by
        simp only [Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul, mul_one]

end FORS.Security.H0
end

end

-- FORS/SmallBudget/Contact/NearWitness.lean
section

@[expose] public section

/-! **The near witness.** A target is near covered at tree `κ` when the leaf it selects in every
other tree is disclosed by a disclosed view at its index; the witness counts the trees at which the
target is near covered. It is monotone and finite, at least one on a target covered at every tree
but one, and its fresh-digest price is a sum over the indices of `κ E` times the near value `yN` of
the index's marks. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner FORS.Base.Domination

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Every tree of the target but `κ` is covered. -/
def NearSub (target : View) (κ : FTree) (D : Multiset View) : Prop :=
  ∀ κ', κ' ≠ κ → TreeCovered target κ' D

/-- **The near witness.** -/
noncomputable def witnessNear (target : View) (D : Multiset View) : ℝ≥0∞ :=
  ∑ κ, if NearSub target κ D then 1 else 0

theorem nearSub_mono {target : View} {κ : FTree} {small large : Multiset View} (hle : small ≤ large)
    (h : NearSub target κ small) : NearSub target κ large :=
  fun κ' hκ => treeCovered_mono hle (h κ' hκ)

theorem witnessNear_le (target : View) (D : Multiset View) : witnessNear target D ≤ forsTrees := by
  unfold witnessNear
  calc ∑ κ, (if NearSub target κ D then (1 : ℝ≥0∞) else 0) ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun κ _ => by split_ifs <;> simp
    _ = forsTrees := by simp

theorem witnessNear_props : WitnessProps witnessNear := by
  intro v
  refine ⟨fun small large hle => ?_, fun D => ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (witnessNear_le v D)⟩
  unfold witnessNear
  refine Finset.sum_le_sum fun κ _ => ?_
  by_cases h : NearSub v κ small
  · rw [ite_eq_left h, ite_eq_left (nearSub_mono hle h)]
  · rw [ite_eq_right h]; exact zero_le

/-- A tree covered by the reveals is covered by disclosed views accounting for the reveals. -/
theorem treeCovered_of_treeCov {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (κ : FTree) (hcov : TreeCov (HiddenBridge.revealedSet R) (fullDigestView digest) κ) :
    TreeCovered (Lifetime.localDigestView digest) κ d := by
  unfold TreeCov at hcov
  simp only [fullDigestView, HiddenBridge.revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
  obtain ⟨v, hv, h1, h2⟩ := hD _ _ _ _ hcov
  exact ⟨v, hv, by rw [localDigestView_fst]; exact h1, by rw [localDigestView_snd]; exact h2⟩

/-- **A near-covered digest has a positive near witness.** -/
theorem nearWitness_pos {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (κ : FTree) (hnear : ∀ κ', κ' ≠ κ → TreeCov (HiddenBridge.revealedSet R) (fullDigestView digest) κ') :
    1 ≤ witnessNear (Lifetime.localDigestView digest) d := by
  have hsub : NearSub (Lifetime.localDigestView digest) κ d :=
    fun κ' hκ => treeCovered_of_treeCov hD digest κ' (hnear κ' hκ)
  unfold witnessNear
  refine le_trans ?_ (Finset.single_le_sum (f := fun κ => if NearSub (Lifetime.localDigestView digest) κ d
    then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (Finset.mem_univ κ))
  rw [ite_eq_left hsub]

end FORS.Security.ForsPotential

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.Domination H0Avg ForsPotential

theorem freshAvg_sum' {V β : Type} (U : Finset V) (s : Finset β) (g : β → V → ℝ≥0∞) :
    freshAvg U (fun u => ∑ b ∈ s, g b u) = ∑ b ∈ s, freshAvg U (g b) := by
  unfold freshAvg
  rw [Finset.sum_comm, Finset.mul_sum]

theorem nearSub_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (κ : FTree) (d : Multiset View) :
    NearSub (l, τ) κ d ↔ ∀ κ', κ' = κ ∨ CoverF (τ κ') ((marksAt l d).map fun m => m κ') := by
  unfold NearSub TreeCovered CoverF
  simp only [mem_marks_map]
  constructor
  · intro h κ'
    by_cases hκ : κ' = κ
    · exact Or.inl hκ
    · exact Or.inr (h κ' hκ)
  · intro h κ' hκ
    rcases h κ' with h0 | h1
    · exact absurd h0 hκ
    · exact h1

/-- **The near price is a sum over the indices.** -/
theorem priceNear_decomp (d : Multiset View) :
    priceW witnessNear d = ∑ l : Fin (2 ^ subtreeHeight), κE * yN (marksAt l d) := by
  classical
  unfold priceW
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, freshAvg_prod]
  have hw : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf), witnessNear (l, τ) d =
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ ∨ CoverF t ((marksAt l d).map fun m => m κ')
        then (1 : ℝ≥0∞) else 0) κ' (τ κ') := by
    intro l τ
    unfold witnessNear
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases h : NearSub (l, τ) κ d
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun κ' _ => ite_eq_left ((nearSub_iff l τ κ d).1 h κ')).symm
    · rw [ite_eq_right h]
      rw [nearSub_iff] at h
      push Not at h
      obtain ⟨κ', hκ'⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ κ') (ite_eq_right (by
        rintro (h1 | h1)
        · exact hκ'.1 h1
        · exact hκ'.2 h1))).symm
  simp only [hw]
  have hy : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg Finset.univ fun τ : FTree → FLeaf =>
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ ∨ CoverF t ((marksAt l d).map fun m => m κ')
        then (1 : ℝ≥0∞) else 0) κ' (τ κ')) = yN (marksAt l d) := by
    intro l
    unfold yN
    rw [freshAvg_sum']
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [freshAvg_pi_prod (fun κ' (t : FLeaf) => if κ' = κ ∨ CoverF t ((marksAt l d).map fun m => m κ')
        then (1 : ℝ≥0∞) else 0)]
    refine Finset.prod_congr rfl fun κ' _ => ?_
    unfold nearFactor
    rfl
  simp only [hy]
  unfold freshAvg κE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end FORS.Security.H0
end

end

-- FORS/SmallBudget/Contact/RevealRate.lean
section

@[expose] public section

/-! **One signing call opens a given FORS leaf rarely.** A fresh landed digest selects leaf `leaf` of
tree `κ` at the index of a given secret with probability `2^-b · 2^-a`: the digest picks the index
and the leaf of every tree uniformly. The cached landed pairs of the signed message add the
probability that the scan from a uniform start signs with one of them (`hitMass`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open Common.LoopWalk FORS.LoopWalk
open FORS.Base.Domination

attribute [local instance] Classical.propDecidable

/-! ### Hitting one leaf -/

/-- A kept view selects leaf `leaf` of tree `κ` at the index of `index`. -/
noncomputable def opensAt (index : Index) (κ : FTree) (leaf : FLeaf) (v : View) : ℝ≥0∞ :=
  if v.1 = localIdx index ∧ v.2 κ = leaf then 1 else 0

/-- The reveal rate `2^-b · 2^-a`. -/
noncomputable def revRate : ℝ≥0∞ := ((2 ^ subtreeHeight * 2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹

theorem opensAt_le_one (index : Index) (κ : FTree) (leaf : FLeaf) (v : View) : opensAt index κ leaf v ≤ 1 := by
  unfold opensAt
  split_ifs <;> simp [-SampleableType.prEvent_uniformSample]

/-- **A uniform kept view selects a given leaf with probability the reveal rate.** -/
theorem freshAvg_opensAt (index : Index) (κ : FTree) (leaf : FLeaf) :
    freshAvg Finset.univ (opensAt index κ leaf) ≤ revRate := by
  have hsplit : ∀ v : View, opensAt index κ leaf v =
      (if v.1 = localIdx index then 1 else 0) *
        ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1) κ' (v.2 κ') := by
    intro v
    rw [Finset.prod_eq_single κ (fun κ' _ hκ' => by simp only [ite_eq_right hκ']) (fun h => absurd (Finset.mem_univ κ) h)]
    simp only [ite_true, opensAt]
    split_ifs <;> simp_all
  have hleaf : freshAvg (Finset.univ : Finset FLeaf) (fun t => if t = leaf then (1 : ℝ≥0∞) else 0) =
      ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold freshAvg
    rw [Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq' Finset.univ leaf, ite_eq_left (Finset.mem_univ _), mul_one]
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, H0Avg.freshAvg_prod]
  simp only [hsplit]
  have hmul : ∀ (C : ℝ≥0∞) (G : (FTree → FLeaf) → ℝ≥0∞),
      freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun τ => C * G τ) =
        C * freshAvg (Finset.univ : Finset (FTree → FLeaf)) G := by
    intro C G
    unfold freshAvg
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hinner : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg (Finset.univ : Finset (FTree → FLeaf)) fun τ =>
      (if (l, τ).1 = localIdx index then (1 : ℝ≥0∞) else 0) *
        ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1) κ' ((l, τ).2 κ')) =
      (if l = localIdx index then 1 else 0) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    intro l
    refine (hmul (if l = localIdx index then 1 else 0) (fun τ => ∏ κ', (fun κ' (t : FLeaf) =>
      if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1) κ' (τ κ'))).trans ?_
    rw [H0Avg.freshAvg_pi_prod (fun κ' (t : FLeaf) => if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1)]
    congr 1
    rw [Finset.prod_eq_single κ (fun κ' _ hκ' => by simp only [ite_eq_right hκ']; exact H0Avg.freshAvg_const' 1)
      (fun h => absurd (Finset.mem_univ κ) h)]
    simp only [ite_true]
    exact hleaf
  simp only [hinner]
  unfold freshAvg revRate
  rw [Finset.card_univ, Fintype.card_fin]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (localIdx index), ite_eq_left (Finset.mem_univ _), Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]

/-! ### One signing call -/

section Reveal

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate) (parameter : PublicParameter) (data : PublicData)
  (m : Message)

/-- The probability that the scan from a uniform start signs with a cached landed pair of the
message: the mean over the starts of the walk value with payoff 1 at every cached landed pair and 0
elsewhere. -/
noncomputable def hitMass (s : State) (m : Message) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    ∑ ρ, walk (nextRand (data.steps m)) landing (stOf parameter data m s) (fun _ => 1) 0 0 digestAttemptLimit ρ

/-- A walk paying 1 at the cached landed pairs and `x` at a fresh landing pays at most `x` plus the
walk of the cached landed pairs alone. -/
theorem walk_hit_split (half : Randomness) (st : Randomness → St) (x : ℝ≥0∞) (attempts : ℕ) (ρ : Randomness) :
    walk (nextRand half) landing st (fun _ => 1) x 0 attempts ρ ≤
      x + walk (nextRand half) landing st (fun _ => 1) 0 0 attempts ρ := by
  have h := walk_add (σ := (nextRand half)) (p := landing) st (fun _ => 0) (fun _ => 1) x 0 0 0 attempts ρ
  simp only [zero_add, add_zero] at h
  rw [h]
  exact add_le_add (walk_le landing_le_one st (fun _ => bot_le) le_rfl bot_le attempts ρ) le_rfl

/-- **Reads of cached inputs keep the reveals**: a run that stops inside them reveals nothing, and
any other run reveals what a run of the continuation at the cached values reveals. -/
theorem cached_reads_reveals {α : Type} : ∀ {n : ℕ} (x : Fin n → HashInput) (w : Fin n → HashOutput)
    (state : State), (∀ i, model.parse (x i) = none) → (∀ i, state.cache (x i) = some (w i)) →
    ∀ (rest : (Fin n → HashOutput) → OracleComp CostSpec α) (budget : ℕ)
      (out : Run HashInput Coordinate α × State),
      out ∈ support (interp tg initial model (Concrete.sequenceFin (fun i =>
        (liftM (CostSpec.query (.inl (.inr (.inl (x i))))) : OracleComp CostSpec HashOutput)) >>= rest)
        budget state) →
      out.1.2.1 = [] ∨ ∃ b o, o ∈ support (interp tg initial model (rest w) b state) ∧
        out.1.2.1 = o.1.2.1
  | 0, _, w, state, _, _, rest, budget, out, hout => by
      rw [Concrete.sequenceFin, pure_bind] at hout
      refine Or.inr ⟨budget, out, ?_, rfl⟩
      rwa [show w = Fin.elim0 from funext fun i => i.elim0]
  | n + 1, x, w, state, hp, hc, rest, budget, out, hout => by
      have hstep : (Concrete.sequenceFin (fun i =>
          (liftM (CostSpec.query (.inl (.inr (.inl (x i))))) : OracleComp CostSpec HashOutput)) >>= rest) =
          liftM (CostSpec.query (.inl (.inr (.inl (x 0))))) >>= fun head =>
            (Concrete.sequenceFin fun i : Fin n =>
              (liftM (CostSpec.query (.inl (.inr (.inl (x i.succ))))) : OracleComp CostSpec HashOutput)) >>=
              fun values => rest (Fin.cons head values) := by
        rw [Concrete.sequenceFin]
        simp only [bind_assoc, pure_bind]
        rfl
      rw [hstep, interp_ordinary] at hout
      split_ifs at hout with hbudget
      · rw [ordinaryStep, hp 0] at hout
        simp only at hout
        rw [readOutside_cached _ state (w 0) (hc 0), pure_bind, support_map] at hout
        obtain ⟨o1, ho1, rfl⟩ := hout
        rcases cached_reads_reveals (Fin.tail x) (Fin.tail w) state (fun i => hp i.succ)
          (fun i => hc i.succ) (fun values => rest (Fin.cons (w 0) values)) (budget - 1) o1 ho1 with
          h | ⟨b, o, ho, heq⟩
        · exact Or.inl h
        · rw [Fin.cons_self_tail] at ho
          exact Or.inr ⟨b, o, ho, heq⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact Or.inl rfl

/-- Every reveal of a run of the final assembly from a wholly cached pair is opened by the digest of
that pair. -/
theorem finish_reveals_ok (ρ : Randomness) (b : ℕ) (s' : State) (u : DigestCall → HashOutput)
    (hparse : ∀ call, model.parse (pblk parameter data (m, ρ) call) = none)
    (hc : ∀ call, s'.cache (pblk parameter data (m, ρ) call) = some (u call))
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s')) :
    ∀ c ∈ out.1.2.1, ForsOk (truncateMessageDigest u) c := by
  rw [finishCostSource_eq] at hout
  rcases cached_reads_reveals tg initial model (pblk parameter data (m, ρ)) u s' hparse hc _ b out hout with
    h | ⟨b', o, ho, heq⟩
  · intro c hcmem
    rw [h] at hcmem
    cases hcmem
  · intro c hcmem
    rw [heq] at hcmem
    exact interp_reveals tg initial model _ (revealsIn_finishRest parameter data m ρ _) b' s' o ho c hcmem

/-- **The scan from a start, every run.** The scan from a start, completed or not, reveals a given
FORS leaf with probability at most the walk value paying the reveal rate at a fresh
landing and 1 at a cached landed pair of the message. -/
theorem reveal_scan_all (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {s : State} (hpi : PairInv parameter data m s) (attempts : ℕ) (hA : attempts ≤ 2 ^ 128) (budget : ℕ)
    (start : Randomness) (index : Index) (κ : FTree) (leaf : FLeaf) :
    ∑' o1, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m (data.step m) attempts start) budget s}[x = o1] *
        (if ∃ q, Coordinate.fors index κ leaf q ∈ o1.1.2.1 then 1 else 0) ≤
      walk (nextRand (data.steps m)) landing (stOf parameter data m s) (fun _ => 1) revRate 0 attempts start := by
  have hparse' : ∀ ρ call, model.parse (pblk parameter data (m, ρ) call) = none := fun ρ => hparse (m, ρ)
  have hkind' : ∀ ρ call, tg.kind (pblk parameter data (m, ρ) call) = .none := fun ρ => hkind (m, ρ)
  set g : View → ℝ≥0∞ := opensAt index κ leaf with hgdef
  set gp : Randomness → View → ℝ≥0∞ := fun _ v => g v with hgp
  set V : List Coordinate → ℝ≥0∞ := fun L =>
    if ∃ q, Coordinate.fors index κ leaf q ∈ L then 1 else 0 with hV
  have hV0 : V [] = 0 := by
    simp only [hV]
    rw [ite_eq_right]
    rintro ⟨q, h⟩
    cases h
  have hVfin : ∀ (ρ : Randomness) (s' : State) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data m s s' ρ →
      (∀ call, s'.cache (pblk parameter data (m, ρ) call) = some (u call)) →
      Landed parameter (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s'),
        V out.1.2.1 ≤ pairWeight parameter data m s g gp ρ u := by
    intro ρ s' u b _ hc hl out hout
    simp only [hV]
    split_ifs with hrev
    swap
    · exact bot_le
    obtain ⟨q, hmem⟩ := hrev
    obtain ⟨hi, hleaf⟩ := finish_reveals_ok tg initial model parameter data m ρ b s' u (hparse' ρ) hc out
      hout _ hmem index κ leaf q rfl
    have hhit : opensAt index κ leaf (viewOf u) = 1 := by
      unfold opensAt viewOf
      rw [ite_eq_left]
      exact ⟨by rw [localDigestView_fst, hi], by rw [localDigestView_snd, hleaf]⟩
    unfold pairWeight
    split_ifs
    · rw [hgdef, hhit]
    · simp only [hgp, hgdef, hhit, le_refl]
  have hbound := loop_boundV tg initial model parameter data m hparse' hkind' s g gp V hV0 hVfin attempts hA
    budget s start (fun _ => Or.inl rfl) hpi (fun _ _ _ => rfl)
  have hpool : ∀ ρ, poolValue parameter data m s gp ρ ≤ 1 := by
    intro ρ
    unfold poolValue
    cases pcache parameter data m s ρ with
    | none => exact bot_le
    | some u =>
        simp only [Option.elim]
        split_ifs
        · exact opensAt_le_one index κ leaf _
        · exact bot_le
  exact le_trans hbound (walk_mono _ hpool (freshAvg_opensAt index κ leaf) le_rfl attempts start)

/-- **One signing call, every run.** A signing call, completed or not, reveals a given FORS leaf
with probability at most the reveal rate plus the probability that the scan signs with
a cached landed pair of the message. -/
theorem reveal_le_all (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {s : State} (hpi : PairInv parameter data m s) (budget : ℕ)
    (index : Index) (κ : FTree) (leaf : FLeaf) :
    ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = o1] *
        (if ∃ q, Coordinate.fors index κ leaf q ∈ o1.1.2.1 then 1 else 0) ≤
      revRate + hitMass parameter data s m := by
  set cinv := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  have hcard : cinv * (Fintype.card Randomness : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  unfold signCostSource
  rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
  have hpr : ∀ ρ, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = ρ] = cinv := by
    intro ρ
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp only [hpr]
  rw [ENNReal.tsum_mul_left, tsum_fintype]
  calc _ ≤ cinv * ∑ start : Randomness, (revRate +
          walk (nextRand (data.steps m)) landing (stOf parameter data m s) (fun _ => 1) 0 0 digestAttemptLimit start) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun start _ =>
          le_trans (reveal_scan_all tg initial model parameter data m hparse hkind hpi digestAttemptLimit
            (by unfold digestAttemptLimit; norm_num) budget start index κ leaf)
            (walk_hit_split _ _ _ _ _))
    _ = revRate + hitMass parameter data s m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc, hcard,
          one_mul]
        rfl

end Reveal

end FORS.Security.ForsPotential
end

end
