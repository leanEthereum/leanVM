module

public import LeanSphincs.Proof.Unified.RouteBellman
public import LeanSphincs.Proof.CoverBound.HTerm
public import LeanSphincs.Proof.CoverBound.ClassLaw
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! Monotone Poissonization, exact cell thinning under `poisIID`, and closed-form exponential/linear
lower bounds on `bellmanDelta` for `Proof.Unified.ThinningCert`. -/

open ENNReal NNReal

namespace leanSphincs.Security.Unified

open Concrete ForsPrice ForsPotential leanSphincs.Base.Domination leanSphincs.Base.H0
  leanSphincs.Security.H0Avg leanSphincs.Security.H0

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-! ### Section 1: Binomial weights, `hTermO_eq_binFresh`, and Binomial tail bound -/

section BinFresh

variable {α : Type} [DecidableEq α]

/-- Binomial weight `C(q, k) p^k (1 - p)^(q - k)` in `ℝ≥0∞`. -/
noncomputable def binW (p : ℝ≥0∞) (q k : ℕ) : ℝ≥0∞ :=
  (q.choose k : ℝ≥0∞) * p ^ k * (1 - p) ^ (q - k)

theorem binW_succ_zero (p : ℝ≥0∞) (q : ℕ) : binW p (q + 1) 0 = (1 - p) * binW p q 0 := by
  simp [binW, pow_succ']

theorem binW_succ_succ (p : ℝ≥0∞) (q k : ℕ) (hk : k ≤ q) :
    binW p (q + 1) (k + 1) = p * binW p q k + (1 - p) * binW p q (k + 1) := by
  unfold binW
  rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_mul]
  congr 1
  · rw [pow_succ', show q + 1 - (k + 1) = q - k by omega]; ring
  · by_cases hkq : k = q
    · subst hkq; simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    · have hsub : q - k = (q - (k + 1)) + 1 := by omega
      rw [show q + 1 - (k + 1) = q - k by omega, hsub, pow_succ']; ring

theorem sum_binW_mul_pow (p r : ℝ≥0∞) (hp : p ≤ 1) :
    ∀ q : ℕ, ∑ k ∈ Finset.range (q + 1), binW p q k * r ^ k = (p * r + (1 - p)) ^ q
  | 0 => by simp [binW]
  | q + 1 => by
      rw [Finset.sum_range_succ', binW_succ_zero, pow_zero, mul_one]
      have hmid : ∑ k ∈ Finset.range (q + 1), binW p (q + 1) (k + 1) * r ^ (k + 1) =
          p * r * (∑ k ∈ Finset.range (q + 1), binW p q k * r ^ k) +
          (1 - p) * (∑ k ∈ Finset.range q, binW p q (k + 1) * r ^ (k + 1)) := by
        have hpt : ∀ k ∈ Finset.range (q + 1),
            binW p (q + 1) (k + 1) * r ^ (k + 1) =
              p * r * (binW p q k * r ^ k) + (1 - p) * (binW p q (k + 1) * r ^ (k + 1)) := fun k hk => by
          rw [binW_succ_succ p q k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), add_mul, pow_succ']; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_range_succ, show binW p q (q + 1) = 0 from by
          simp [binW, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q)], zero_mul, add_zero]
      rw [hmid, sum_binW_mul_pow p r hp q]
      have hrem : (1 - p) * (∑ k ∈ Finset.range q, binW p q (k + 1) * r ^ (k + 1)) +
          (1 - p) * binW p q 0 = (1 - p) * (p * r + (1 - p)) ^ q := by
        rw [← mul_add, ← sum_binW_mul_pow p r hp q, Finset.sum_range_succ', pow_zero, mul_one]
      calc p * r * (p * r + (1 - p)) ^ q +
            (1 - p) * (∑ k ∈ Finset.range q, binW p q (k + 1) * r ^ (k + 1)) + (1 - p) * binW p q 0
          = p * r * (p * r + (1 - p)) ^ q +
            ((1 - p) * (∑ k ∈ Finset.range q, binW p q (k + 1) * r ^ (k + 1)) + (1 - p) * binW p q 0) := by ring
        _ = p * r * (p * r + (1 - p)) ^ q + (1 - p) * (p * r + (1 - p)) ^ q := by rw [hrem]
        _ = (p * r + (1 - p)) ^ (q + 1) := by rw [pow_succ']; ring

theorem sum_binW_eq_one (p : ℝ≥0∞) (hp : p ≤ 1) (q : ℕ) :
    ∑ k ∈ Finset.range (q + 1), binW p q k = 1 := by
  have h := sum_binW_mul_pow p 1 hp q
  simp only [one_pow, mul_one] at h
  rw [h, add_tsub_cancel_of_le hp, one_pow]

/-- Exponential Binomial tail bound (`r = 2`): `Pr[Bin(q, p) > k_max] ≤ exp(q * p) / 2^(k_max + 1)`. -/
theorem binTail_le (p : ℝ≥0∞) (hp : p ≤ 1) (q k_max : ℕ) :
    ∑ k ∈ (Finset.range (q + 1)).filter (k_max < ·), binW p q k ≤
      ENNReal.ofReal (Real.exp ((q : ℝ) * p.toReal) / 2 ^ (k_max + 1)) := by
  have h1 : (2 : ℝ≥0∞) ^ (k_max + 1) * ∑ k ∈ (Finset.range (q + 1)).filter (k_max < ·), binW p q k ≤
      (p * 2 + (1 - p)) ^ q := by
    rw [Finset.mul_sum, ← sum_binW_mul_pow p 2 hp q]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hlt : k_max + 1 ≤ k := (Finset.mem_filter.1 hk).2
    rw [mul_comm]
    exact mul_le_mul_right (pow_le_pow_right₀ (by norm_num) hlt) _
  have h2 : p * 2 + (1 - p) = 1 + p := by
    calc p * 2 + (1 - p) = p + (p + (1 - p)) := by ring
      _ = p + 1 := by rw [add_tsub_cancel_of_le hp]
      _ = 1 + p := add_comm _ _
  have h3 : (1 + p) ^ q ≤ ENNReal.ofReal (Real.exp ((q : ℝ) * p.toReal)) := by
    have hp_nt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
    have hpt : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_nt).symm
    conv_lhs => rw [hpt]
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + p.toReal) ^ q ≤ (Real.exp p.toReal) ^ q :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p.toReal]) q
      _ = Real.exp ((q : ℝ) * p.toReal) := by rw [← Real.exp_nat_mul]
  have h2pos : (2 : ℝ≥0∞) ^ (k_max + 1) ≠ 0 := by positivity
  have h2nt : (2 : ℝ≥0∞) ^ (k_max + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2pos) (Or.inl h2nt), mul_comm]
  exact h1.trans (by rw [h2]; exact h3)

theorem slotValue_fresh_step (U : Finset α) (hU : U.Nonempty) (w : ℝ≥0∞) (_hw : w ≤ 1)
    (f : Multiset α → ℝ≥0∞) :
    ∀ (k : ℕ) (I : List α) (d : Multiset α),
      freshAvg U (fun u => slotValue (fresh U f k) d (itemCoins w (u :: I))) =
        w * slotValue (fresh U f (k + 1)) d (itemCoins w I) +
          (1 - w) * slotValue (fresh U f k) d (itemCoins w I) := by
  intro k I
  induction I with
  | nil =>
      intro d
      simp only [itemCoins, List.map_cons, List.map_nil, slotValue]
      rw [freshAvg_add, freshAvg_mul, freshAvg_mul, freshAvg_const _ hU]
      rfl
  | cons a I ih =>
      intro d
      simp only [itemCoins_cons, slotValue]
      have hcomm : ∀ u : α,
          w * (w * slotValue (fresh U f k) (d + {u} + {a}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) (d + {u}) (itemCoins w I)) +
          (1 - w) * (w * slotValue (fresh U f k) (d + {a}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) d (itemCoins w I)) =
          w * (w * slotValue (fresh U f k) (d + {a} + {u}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) (d + {a}) (itemCoins w I)) +
          (1 - w) * (w * slotValue (fresh U f k) (d + {u}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) d (itemCoins w I)) := fun u => by
        rw [add_right_comm d {u} {a}]; ring
      have hih_a := ih (d + {a})
      have hih_d := ih d
      simp only [itemCoins_cons, slotValue] at hih_a hih_d
      rw [show (fun u : α =>
          w * (w * slotValue (fresh U f k) (d + {u} + {a}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) (d + {u}) (itemCoins w I)) +
          (1 - w) * (w * slotValue (fresh U f k) (d + {a}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) d (itemCoins w I))) =
          fun u : α =>
          w * (w * slotValue (fresh U f k) (d + {a} + {u}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) (d + {a}) (itemCoins w I)) +
          (1 - w) * (w * slotValue (fresh U f k) (d + {u}) (itemCoins w I) +
               (1 - w) * slotValue (fresh U f k) d (itemCoins w I)) from funext hcomm]
      rw [freshAvg_add, freshAvg_mul, freshAvg_mul, hih_a, hih_d]
      ring

theorem creations_virtualOnce_eq_binFresh (U : Finset α) (hU : U.Nonempty)
    (w lam : ℝ≥0∞) (hw : w ≤ 1) (hlam : lam ≤ 1) (f : Multiset α → ℝ≥0∞) :
    ∀ (q N : ℕ) (I : List α),
      creations U lam (fun J => slotValue (fresh U f N) 0 (itemCoins w J)) q I =
        ∑ k ∈ Finset.range (q + 1), binW (lam * w) q k *
          slotValue (fresh U f (N + k)) 0 (itemCoins w I)
  | 0, N, I => by rw [Finset.sum_range_one]; simp [creations, binW]
  | q + 1, N, I => by
      simp only [creations]
      rw [creations_virtualOnce_eq_binFresh U hU w lam hw hlam f q N I]
      have hstep : freshAvg U (fun u => creations U lam (fun J => slotValue (fresh U f N) 0 (itemCoins w J)) q (u :: I)) =
          ∑ k ∈ Finset.range (q + 1), binW (lam * w) q k *
            (w * slotValue (fresh U f (N + k + 1)) 0 (itemCoins w I) +
             (1 - w) * slotValue (fresh U f (N + k)) 0 (itemCoins w I)) := by
        simp_rw [creations_virtualOnce_eq_binFresh U hU w lam hw hlam f q N]
        have hsum_avg : ∀ (s : Finset ℕ) (g : ℕ → α → ℝ≥0∞),
            freshAvg U (fun u => ∑ k ∈ s, g k u) = ∑ k ∈ s, freshAvg U (g k) := fun s g => by
          unfold freshAvg; rw [Finset.sum_comm, Finset.mul_sum]
        rw [hsum_avg]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [freshAvg_mul, slotValue_fresh_step U hU w hw f (N + k) I 0]
      rw [hstep, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have h1sub : (1 - lam) + lam * (1 - w) = 1 - lam * w := by
        have h2 : lam * w ≤ 1 := (mul_le_of_le_one_right' hw).trans hlam
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top h2) ?_
        calc (1 - lam) + lam * (1 - w) + lam * w
            = (1 - lam) + lam * ((1 - w) + w) := by ring
          _ = (1 - lam) + lam := by rw [tsub_add_cancel_of_le hw, mul_one]
          _ = 1 := tsub_add_cancel_of_le hlam
      have hsplit : ∀ k ∈ Finset.range (q + 1),
          (1 - lam) * (binW (lam * w) q k * slotValue (fresh U f (N + k)) 0 (itemCoins w I)) +
          lam * (binW (lam * w) q k * (w * slotValue (fresh U f (N + k + 1)) 0 (itemCoins w I) +
            (1 - w) * slotValue (fresh U f (N + k)) 0 (itemCoins w I))) =
          ((1 - lam * w) * binW (lam * w) q k) * slotValue (fresh U f (N + k)) 0 (itemCoins w I) +
          ((lam * w) * binW (lam * w) q k) * slotValue (fresh U f (N + (k + 1))) 0 (itemCoins w I) := fun k _ => by
        rw [← h1sub, show N + k + 1 = N + (k + 1) by omega]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => binW (lam * w) (q + 1) k * _)]
      have hzero : ((1 - lam * w) * binW (lam * w) q 0) * slotValue (fresh U f (N + 0)) 0 (itemCoins w I) =
          binW (lam * w) (q + 1) 0 * slotValue (fresh U f (N + 0)) 0 (itemCoins w I) := by
        rw [binW_succ_zero]
      have htop : (∑ k ∈ Finset.range q, ((1 - lam * w) * binW (lam * w) q (k + 1)) *
            slotValue (fresh U f (N + (k + 1))) 0 (itemCoins w I)) =
          ∑ k ∈ Finset.range (q + 1), ((1 - lam * w) * binW (lam * w) q (k + 1)) *
            slotValue (fresh U f (N + (k + 1))) 0 (itemCoins w I) := by
        rw [Finset.sum_range_succ, show binW (lam * w) q (q + 1) = 0 from by
          simp [binW, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q)], mul_zero, zero_mul, add_zero]
      rw [htop, add_right_comm, ← Finset.sum_add_distrib, hzero]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [binW_succ_succ (lam * w) q k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]; ring

/-- Exact Binomial–Fresh identity for `hTermO`. -/
theorem hTermO_eq_binFresh (U : Finset α) (hU : U.Nonempty)
    (w lam : ℝ≥0∞) (hw : w ≤ 1) (hlam : lam ≤ 1) (N q : ℕ) (f : Multiset α → ℝ≥0∞) :
    hTermO U w lam N q f =
      ∑ k ∈ Finset.range (q + 1), binW (lam * w) q k * fresh U f (N + k) 0 := by
  unfold hTermO virtualOnce
  have h := creations_virtualOnce_eq_binFresh U hU w lam hw hlam f q N []
  simpa [itemCoins, slotValue] using h

theorem fresh_mono_n (U : Finset α) (hU : U.Nonempty) {f : Multiset α → ℝ≥0∞} (hf : Monotone' f) :
    ∀ {m n : ℕ}, m ≤ n → ∀ d, fresh U f m d ≤ fresh U f n d := by
  have hstep : ∀ (k : ℕ) (d : Multiset α), fresh U f k d ≤ fresh U f (k + 1) d := by
    intro k
    induction k with
    | zero =>
        intro d; simp only [fresh]
        calc f d = freshAvg U (fun _ => f d) := (freshAvg_const U hU (f d)).symm
          _ ≤ freshAvg U (fun u => f (d + {u})) := freshAvg_mono U fun u _ => hf d (d + {u}) le_self_add
    | succ k ih =>
        intro d; simp only [fresh]
        exact freshAvg_mono U fun u _ => ih (d + {u})
  intro m n hmn
  induction hmn with
  | refl => intro d; exact le_rfl
  | step _ ih => intro d; exact (ih d).trans (hstep _ d)

theorem fresh_le_const (U : Finset α) (hU : U.Nonempty) {f : Multiset α → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ d, f d ≤ C) : ∀ n d, fresh U f n d ≤ C
  | 0, d => hC d
  | n + 1, d => by
      simp only [fresh]
      exact (freshAvg_mono U fun u _ => fresh_le_const U hU hC n (d + {u})).trans
        (le_of_eq (freshAvg_const U hU C))

end BinFresh

/-! ### Section 2: Exact Multinomial–Poisson identity (`poisIID_eq_tsum_fresh`) -/

section ExactPois

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Multiset of indices corresponding to a count vector `k : ι → ℕ` restricted to a list `ls`. -/
def msOfList : List ι → (ι → ℕ) → Multiset ι
  | [], _ => 0
  | l :: ls, k => Multiset.replicate (k l) l + msOfList ls k

noncomputable def msOf (k : ι → ℕ) : Multiset ι :=
  msOfList (Finset.univ : Finset ι).toList k

theorem msOfList_update_notMem (l0 : ι) (a : ℕ) :
    ∀ (ls : List ι) (k : ι → ℕ), l0 ∉ ls →
      msOfList ls (k + Pi.single l0 a) = msOfList ls k
  | [], _, _ => rfl
  | l :: ls, k, h => by
      have hne : l ≠ l0 := fun heq => h (heq ▸ List.mem_cons_self)
      have hnot : l0 ∉ ls := fun hm => h (List.mem_cons_of_mem l hm)
      simp only [msOfList, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero,
        msOfList_update_notMem l0 a ls k hnot]

theorem msOfList_cons_add (l : ι) (ls : List ι) (hnot : l ∉ ls) (k : ι → ℕ) (a : ℕ) :
    msOfList (l :: ls) (k + Pi.single l a) = Multiset.replicate (k l + a) l + msOfList ls k := by
  simp only [msOfList, Pi.add_apply, Pi.single_eq_same, msOfList_update_notMem l a ls k hnot]

theorem poisList_congr_off (a : ℝ≥0) : ∀ (ls : List ι) {G H : (ι → ℕ) → ℝ≥0∞} (k : ι → ℕ),
    (∀ x, (∀ j, j ∉ ls → x j = k j) → G x = H x) →
    poisList a ls G k = poisList a ls H k
  | [], _, _, k, h => h k (fun _ _ => rfl)
  | l :: ls, G, H, k, h => by
      simp only [poisList]
      refine poisList_congr_off a ls k fun x hx => ?_
      unfold pois
      refine tsum_congr fun n => ?_
      congr 1
      refine h (x + Pi.single l n) fun j hj => ?_
      have hne : j ≠ l := fun heq => hj (heq ▸ List.mem_cons_self)
      have hnot : j ∉ ls := fun hm => hj (List.mem_cons_of_mem l hm)
      simp only [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
      exact hx j hnot

theorem poisList_shift_notMem (a : ℝ≥0) (l : ι) (n : ℕ) :
    ∀ (ls : List ι), l ∉ ls → ∀ (G : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a ls G (k + Pi.single l n) = poisList a ls (fun x => G (x + Pi.single l n)) k
  | [], _, _, _ => rfl
  | b :: ls, hnot, G, k => by
      have hnot' : l ∉ ls := fun hm => hnot (List.mem_cons_of_mem b hm)
      simp only [poisList]
      rw [poisList_shift_notMem a l n ls hnot' (pois a b G) k]
      refine poisList_congr_off a ls k fun x _ => ?_
      unfold pois
      refine tsum_congr fun m => by congr 2; rw [add_right_comm]

theorem poisList_perm (a : ℝ≥0) {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    ∀ (G : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ), poisList a l₁ G k = poisList a l₂ G k := by
  induction h with
  | nil => intro G k; rfl
  | cons x _ ih => intro G k; simp only [poisList]; exact ih (pois a x G) k
  | swap x y ls =>
      intro G k; simp only [poisList]
      rw [show pois a x (pois a y G) = pois a y (pois a x G) from
        funext fun k' => pois_comm a a x y G k']
  | trans _ _ ih1 ih2 => intro G k; exact (ih1 G k).trans (ih2 G k)

theorem poisW_mul_poisW_eq (a b : ℝ≥0) (hpos : 0 < (a : ℝ) + b) (s i : ℕ) (hi : i ≤ s) :
    poisW a i * poisW b (s - i) =
      poisW (a + b) s * binW (ENNReal.ofReal ((a : ℝ) / ((a : ℝ) + b))) s i := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hb0 : (0 : ℝ) ≤ b := b.2
  have h1p : (1 : ℝ≥0∞) - ENNReal.ofReal ((a : ℝ) / ((a : ℝ) + b)) =
      ENNReal.ofReal ((b : ℝ) / ((a : ℝ) + b)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; field_simp; ring
  unfold poisW binW
  rw [h1p, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_choose ℝ hi]
  have hfac_i : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hfac_s : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hfac_si : (0 : ℝ) < ((s - i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (s - i)
  have hpow : ((a : ℝ) + b) ^ s = ((a : ℝ) + b) ^ i * ((a : ℝ) + b) ^ (s - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  push_cast
  rw [neg_add, Real.exp_add, div_pow, div_pow, hpow]
  field_simp

/-- Split `fresh (insert l S)` into binomial counts of hits on `l` vs `S`. -/
theorem fresh_insert_eq_bin (l : ι) (S : Finset ι) (hnot : l ∉ S) (hS : S.Nonempty)
    (F : Multiset ι → ℝ≥0∞) :
    ∀ (s : ℕ) (d : Multiset ι),
      fresh (insert l S) F s d =
        ∑ i ∈ Finset.range (s + 1),
          binW (ENNReal.ofReal (1 / ((S.card : ℝ) + 1))) s i *
            fresh S F (s - i) (d + Multiset.replicate i l) := by
  have hcard : ((insert l S).card : ℝ≥0∞) = (S.card : ℝ≥0∞) + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
  have hposR : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hp_eq : ENNReal.ofReal (1 / ((S.card : ℝ) + 1)) = ((S.card : ℝ≥0∞) + 1)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hposR, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h1p_eq : 1 - ENNReal.ofReal (1 / ((S.card : ℝ) + 1)) =
      (S.card : ℝ≥0∞) * ((S.card : ℝ≥0∞) + 1)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    have hsub : 1 - 1 / ((S.card : ℝ) + 1) = (S.card : ℝ) / ((S.card : ℝ) + 1) := by field_simp; ring
    rw [hsub, ENNReal.ofReal_div_of_pos hposR, ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, div_eq_mul_inv]
  have havg_split : ∀ g : ι → ℝ≥0∞,
      freshAvg (insert l S) g =
        ENNReal.ofReal (1 / ((S.card : ℝ) + 1)) * g l +
        (1 - ENNReal.ofReal (1 / ((S.card : ℝ) + 1))) * freshAvg S g := fun g => by
    unfold freshAvg
    rw [hcard, Finset.sum_insert hnot, mul_add, h1p_eq, hp_eq]
    congr 1
    have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    have hSnt : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((S.card : ℝ≥0∞) + 1)⁻¹ * ∑ x ∈ S, g x
        = ((S.card : ℝ≥0∞) * ((S.card : ℝ≥0∞) + 1)⁻¹) * ((S.card : ℝ≥0∞)⁻¹ * ∑ x ∈ S, g x) := by
            rw [mul_comm (S.card : ℝ≥0∞), mul_assoc, ← mul_assoc (S.card : ℝ≥0∞),
              ENNReal.mul_inv_cancel hS0 hSnt, one_mul]
    _ = ((S.card : ℝ≥0∞) * ((S.card : ℝ≥0∞) + 1)⁻¹) * freshAvg S g := rfl
  set p := ENNReal.ofReal (1 / ((S.card : ℝ) + 1)) with hp
  intro s
  induction s with
  | zero => intro d; simp [fresh, binW]
  | succ s ih =>
      intro d
      simp only [fresh]
      rw [havg_split]
      have hleft : fresh (insert l S) F s (d + {l}) =
          ∑ i ∈ Finset.range (s + 1), binW p s i * fresh S F (s - i) (d + Multiset.replicate (i + 1) l) := by
        rw [ih (d + {l})]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_assoc]
      have hright : freshAvg S (fun u => fresh (insert l S) F s (d + {u})) =
          ∑ i ∈ Finset.range (s + 1), binW p s i * fresh S F (s + 1 - i) (d + Multiset.replicate i l) := by
        simp_rw [ih]
        have hsum_avg : ∀ (t : Finset ℕ) (g : ℕ → ι → ℝ≥0∞),
            freshAvg S (fun u => ∑ i ∈ t, g i u) = ∑ i ∈ t, freshAvg S (g i) := fun t g => by
          unfold freshAvg; rw [Finset.sum_comm, Finset.mul_sum]
        rw [hsum_avg]
        refine Finset.sum_congr rfl fun i hi => ?_
        have his : i ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [freshAvg_mul, show s + 1 - i = (s - i) + 1 by omega]
        congr 1
        simp only [fresh]
        congr 1; funext u
        rw [add_right_comm d {u} (Multiset.replicate i l)]
      rw [hleft, hright, Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_range_succ' (fun i => binW p (s + 1) i * _),
        Finset.sum_range_succ' (fun i => (1 - p) * (binW p s i * _))]
      have htop : ∑ i ∈ Finset.range s, (1 - p) * (binW p s (i + 1) *
            fresh S F (s + 1 - (i + 1)) (d + Multiset.replicate (i + 1) l)) =
          ∑ i ∈ Finset.range (s + 1), (1 - p) * (binW p s (i + 1) *
            fresh S F (s - i) (d + Multiset.replicate (i + 1) l)) := by
        rw [Finset.sum_range_succ, show binW p s (s + 1) = 0 from by
          simp [binW, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)], zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => by rw [show s + 1 - (i + 1) = s - i by omega]
      rw [htop, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [binW_succ_succ p s i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
          show s + 1 - (i + 1) = s - i by omega]; ring
      · rw [binW_succ_zero]; simp [mul_assoc]

theorem fresh_singleton (l : ι) (F : Multiset ι → ℝ≥0∞) :
    ∀ (s : ℕ) (d : Multiset ι), fresh ({l} : Finset ι) F s d = F (d + Multiset.replicate s l)
  | 0, d => by simp [fresh]
  | s + 1, d => by
      simp only [fresh]
      have h1 : freshAvg ({l} : Finset ι) (fun u => fresh {l} F s (d + {u})) =
          fresh {l} F s (d + {l}) := by
        unfold freshAvg; simp
      rw [h1, fresh_singleton l F s (d + {l}), Multiset.replicate_succ, ← Multiset.singleton_add,
        add_assoc]

/-- Exact Multinomial–Poisson identity over any non-empty duplicate-free list `ls` of indices! -/
theorem poisList_eq_tsum_fresh (μ : ℝ≥0) (hμ : 0 < μ) (F : Multiset ι → ℝ≥0∞) :
    ∀ (ls : List ι), ls.Nodup → ls ≠ [] → ∀ (d : Multiset ι),
      poisList μ ls (fun k => F (d + msOfList ls k)) 0 =
        ∑' s : ℕ, poisW ((ls.length : ℝ≥0) * μ) s * fresh ls.toFinset F s d
  | [], _, hne, _ => absurd rfl hne
  | [l], _, _, d => by
      simp only [poisList, List.length_singleton, Nat.cast_one, one_mul, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq]
      unfold pois
      refine tsum_congr fun s => ?_
      rw [fresh_singleton]
      congr 2
      simp [msOfList]
  | l :: a :: ls', hnd, _, d => by
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
      set ls := a :: ls' with hls
      have hne : ls ≠ [] := List.cons_ne_nil a ls'
      have hS_ne : ls.toFinset.Nonempty := ⟨a, by simp [hls]⟩
      have hnotS : l ∉ ls.toFinset := by simpa using hnot
      have hcardS : ls.toFinset.card = ls.length := List.toFinset_card_of_nodup hnd'
      simp only [poisList]
      rw [poisList_pois μ μ l ls]
      unfold pois
      have hinner : ∀ n : ℕ,
          poisList μ ls (fun k => F (d + msOfList (l :: ls) k)) (0 + Pi.single l n) =
          ∑' m : ℕ, poisW ((ls.length : ℝ≥0) * μ) m * fresh ls.toFinset F m (d + Multiset.replicate n l) := fun n => by
        rw [poisList_shift_notMem μ l n ls hnot _ 0]
        have heq : poisList μ ls (fun x => F (d + msOfList (l :: ls) (x + Pi.single l n))) 0 =
            poisList μ ls (fun x => F ((d + Multiset.replicate n l) + msOfList ls x)) 0 := by
          refine poisList_congr_off μ ls 0 fun x hx => ?_
          rw [msOfList_cons_add l ls hnot x n, hx l hnot, Pi.zero_apply, zero_add, add_assoc]
        rw [heq]
        exact poisList_eq_tsum_fresh μ hμ F ls hnd' hne (d + Multiset.replicate n l)
      simp_rw [hinner, ← ENNReal.tsum_mul_left]
      rw [← tsum_prod]
      rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq, tsum_sigma']
      have hlen_add : ((l :: ls).length : ℝ≥0) * μ = μ + (ls.length : ℝ≥0) * μ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      have hpos : 0 < (μ : ℝ) + ((ls.length : ℝ≥0) * μ : ℝ≥0) := by
        have hμR : (0 : ℝ) < μ := hμ
        have hlsR : (0 : ℝ) ≤ (ls.length : ℝ) * μ := by positivity
        push_cast; linarith
      have hratio : (μ : ℝ) / ((μ : ℝ) + (((ls.length : ℝ≥0) * μ : ℝ≥0) : ℝ)) =
          1 / ((ls.toFinset.card : ℝ) + 1) := by
        rw [hcardS]; push_cast
        have hμne : (μ : ℝ) ≠ 0 := ne_of_gt hμ
        field_simp; ring
      refine tsum_congr fun s => ?_
      change ∑' x : ↥(Finset.HasAntidiagonal.antidiagonal s),
        (fun p : ℕ × ℕ => poisW μ p.1 * (poisW ((ls.length : ℝ≥0) * μ) p.2 *
          fresh ls.toFinset F p.2 (d + Multiset.replicate p.1 l))) x = _
      refine (Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal s)
        (fun p : ℕ × ℕ => poisW μ p.1 * (poisW ((ls.length : ℝ≥0) * μ) p.2 *
          fresh ls.toFinset F p.2 (d + Multiset.replicate p.1 l)))).trans ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, List.toFinset_cons (a := l) (l := ls),
        fresh_insert_eq_bin l ls.toFinset hnotS hS_ne F s d, hlen_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have his : i ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [← mul_assoc, poisW_mul_poisW_eq μ ((ls.length : ℝ≥0) * μ) hpos s i his, hratio, mul_assoc]

/-- Exact Multinomial–Poisson identity on `Finset.univ` for ANY `F : Multiset ι → ℝ≥0∞`! -/
theorem poisIID_eq_tsum_fresh [Nonempty ι] (μ : ℝ≥0) (hμ : 0 < μ) (F : Multiset ι → ℝ≥0∞) :
    poisIID μ (fun k => F (msOf k)) 0 =
      ∑' s : ℕ, poisW ((Fintype.card ι : ℝ≥0) * μ) s * fresh Finset.univ F s 0 := by
  unfold poisIID msOf
  set ls := (Finset.univ : Finset ι).toList with hls
  have hnd : ls.Nodup := Finset.nodup_toList _
  have hlen : ls.length = Fintype.card ι := Finset.length_toList _
  have hne : ls ≠ [] := by
    intro h0; rw [h0, List.length_nil] at hlen
    exact Fintype.card_ne_zero hlen.symm
  have htoF : ls.toFinset = Finset.univ := by ext x; simp [hls]
  have h := poisList_eq_tsum_fresh μ hμ F ls hnd hne 0
  simp only [zero_add, hlen, htoF] at h
  exact h

end ExactPois

/-! ### Section 3: Stirling + geometric-series lower tail for Poisson (`pois_lower_tail_le`) -/

section StirlingPoisTail

theorem poisW_sub_le (lam : ℝ≥0) (hlam_pos : (0 : ℝ) < lam) (m : ℕ) :
    ∀ j ≤ m, poisW lam (m - j) ≤
      poisW lam m * ENNReal.ofReal (((m : ℝ) / (lam : ℝ)) ^ j) := by
  intro j
  induction j with
  | zero => intro _; simp [poisW]
  | succ j ih =>
      intro hj
      have hjm : j ≤ m := by omega
      have hm_sub : m - j = (m - (j + 1)) + 1 := by omega
      have hstep : poisW lam (m - (j + 1)) ≤
          poisW lam (m - j) * ENNReal.ofReal ((m : ℝ) / (lam : ℝ)) := by
        have hsucc := poisW_succ lam (m - (j + 1))
        rw [← hm_sub] at hsucc
        have hle_m : ((m - j : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast (by omega : m - j ≤ m)
        have hlam_ne0 : (lam : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hlam_pos)
        have hlam_nt : (lam : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
        rw [ENNReal.ofReal_div_of_pos hlam_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal,
          ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hlam_ne0) (Or.inl hlam_nt), mul_comm _ (lam : ℝ≥0∞),
          ← hsucc]
        exact mul_le_mul_right hle_m _
      calc poisW lam (m - (j + 1))
          ≤ poisW lam (m - j) * ENNReal.ofReal ((m : ℝ) / (lam : ℝ)) := hstep
        _ ≤ (poisW lam m * ENNReal.ofReal (((m : ℝ) / (lam : ℝ)) ^ j)) *
              ENNReal.ofReal ((m : ℝ) / (lam : ℝ)) := mul_le_mul_left (ih hjm) _
        _ = poisW lam m * ENNReal.ofReal (((m : ℝ) / (lam : ℝ)) ^ (j + 1)) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- Sharp Stirling + geometric-series bound on `Pr[Pois(lam) < S]` for `lam > S - 1 ≥ 1`. -/
theorem pois_lower_tail_le (lam : ℝ≥0) (S : ℕ) (hS : 2 ≤ S) (hlam : ((S - 1 : ℕ) : ℝ) < lam) :
    ∑ s ∈ Finset.range S, poisW lam s ≤
      ENNReal.ofReal ((lam : ℝ) / ((lam : ℝ) - (S - 1 : ℕ)) *
        Real.exp (-(lam : ℝ) + (S - 1 : ℕ) + (S - 1 : ℕ) * Real.log ((lam : ℝ) / (S - 1 : ℕ))) /
        Real.sqrt (2 * Real.pi * (S - 1 : ℕ))) := by
  set m := S - 1 with hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlam_pos : (0 : ℝ) < lam := lt_trans hm_pos hlam
  set r : ℝ := (m : ℝ) / (lam : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hlam_pos).2 hlam
  -- Step 1: Reverse sum `∑_{s < m + 1} poisW lam s = ∑_{j < m + 1} poisW lam (m - j)`
  have hrev : ∑ s ∈ Finset.range S, poisW lam s = ∑ j ∈ Finset.range (m + 1), poisW lam (m - j) := by
    rw [show S = m + 1 by omega]
    exact (Finset.sum_range_reflect (fun s => poisW lam s) (m + 1)).symm
  -- Step 2: Geometric series bound `∑_{j ≤ m} r^j ≤ 1 / (1 - r) = lam / (lam - m)`
  have hgeom : ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (r ^ j) ≤
      ENNReal.ofReal ((lam : ℝ) / ((lam : ℝ) - m)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg hr0 j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1r : 0 < 1 - r := by linarith
    have hnum : 1 - r ^ (m + 1) ≤ 1 := by linarith [pow_nonneg hr0 (m + 1)]
    calc (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
      _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum h1r.le
      _ = (lam : ℝ) / ((lam : ℝ) - m) := by
          rw [hr]; field_simp [ne_of_gt hlam_pos, show (lam : ℝ) - m ≠ 0 by linarith]
  -- Step 3: Stirling bound on `poisW lam m`
  have hstirling : poisW lam m ≤
      ENNReal.ofReal (Real.exp (-(lam : ℝ) + m + m * Real.log ((lam : ℝ) / m)) /
        Real.sqrt (2 * Real.pi * m)) := by
    unfold poisW
    refine ENNReal.ofReal_le_ofReal ?_
    have hst := Stirling.le_factorial_stirling m
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * m) := Real.sqrt_pos.2 (by positivity)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hexp_eq : Real.exp (-(lam : ℝ) + m + m * Real.log ((lam : ℝ) / m)) =
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ m / ((m : ℝ) / Real.exp 1) ^ m := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hlam_pos hm_pos),
        div_pow, div_pow, ← Real.exp_nat_mul, mul_one]
      field_simp [ne_of_gt (Real.exp_pos _), ne_of_gt hm_pos]
    rw [hexp_eq, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos (by positivity) m) hsqrt_pos) ?_
    linarith [hst]
  -- Combine Steps 1, 2, 3
  rw [hrev]
  calc ∑ j ∈ Finset.range (m + 1), poisW lam (m - j)
      ≤ ∑ j ∈ Finset.range (m + 1), poisW lam m * ENNReal.ofReal (r ^ j) :=
        Finset.sum_le_sum fun j hj => poisW_sub_le lam hlam_pos m j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = poisW lam m * ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (r ^ j) := (Finset.mul_sum ..).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(lam : ℝ) + m + m * Real.log ((lam : ℝ) / m)) /
          Real.sqrt (2 * Real.pi * m)) *
        ENNReal.ofReal ((lam : ℝ) / ((lam : ℝ) - m)) := mul_le_mul' hstirling hgeom
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end StirlingPoisTail

/-! ### Section 4: Monotone Poissonization for `startVal` -/

section MonoPoisStart

variable [Params]

theorem avgL_swap (f : Multiset View → ℝ≥0∞) (a b : Fin (2 ^ subtreeHeight)) (L : List (Fin (2 ^ subtreeHeight)))
    (d : Multiset View) :
    avgL f (a :: b :: L) d = avgL f (b :: a :: L) d := by
  simp only [avgL]
  rw [freshAvg_comm]
  congr 1; funext m₂; congr 1; funext m₁
  rw [add_right_comm]

theorem avgL_perm (f : Multiset View → ℝ≥0∞) {L₁ L₂ : List (Fin (2 ^ subtreeHeight))} (h : L₁.Perm L₂) :
    ∀ d, avgL f L₁ d = avgL f L₂ d := by
  induction h with
  | nil => intro _; rfl
  | cons a _ ih => intro d; simp only [avgL]; congr 1; funext m; exact ih _
  | swap a b L => intro d; exact avgL_swap f b a L d
  | trans _ _ ih1 ih2 => intro d; exact (ih1 d).trans (ih2 d)

/-- Well-defined average of `f` over independent uniform marks for a multiset of indices `e`. -/
noncomputable def avgMs (f : Multiset View → ℝ≥0∞) (e : Multiset (Fin (2 ^ subtreeHeight))) : ℝ≥0∞ :=
  Quot.liftOn e (fun L => avgL f L 0) (fun _ _ h => avgL_perm f h 0)

theorem avgMs_coe (f : Multiset View → ℝ≥0∞) (L : List (Fin (2 ^ subtreeHeight))) :
    avgMs f (L : Multiset (Fin (2 ^ subtreeHeight))) = avgL f L 0 := rfl

theorem avgMs_mono {f : Multiset View → ℝ≥0∞} (hf : Monotone' f) : Monotone' (avgMs f) := by
  intro e₁ e₂ hle
  obtain ⟨e₃, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  induction e₁ using Quot.inductionOn with
  | _ L₁ =>
    induction e₃ using Quot.inductionOn with
    | _ L₃ =>
      change avgL f L₁ 0 ≤ avgL f (L₁ ++ L₃) 0
      have hgen : ∀ (A B : List (Fin (2 ^ subtreeHeight))) (d : Multiset View),
          avgL f A d ≤ avgL f (A ++ B) d := by
        intro A B
        induction A with
        | nil =>
            intro d; simp only [List.nil_append, avgL]
            induction B generalizing d with
            | nil => exact le_rfl
            | cons l B ihB =>
                simp only [avgL]
                calc f d = freshAvg Finset.univ (fun _ : FTree → FLeaf => f d) := (freshAvg_const' (f d)).symm
                  _ ≤ freshAvg Finset.univ (fun m => avgL f B (d + {(l, m)})) :=
                      freshAvg_mono _ fun m _ => (hf d (d + {(l, m)}) le_self_add).trans (ihB _)
        | cons a A ihA =>
            intro d; simp only [List.cons_append, avgL]
            exact freshAvg_mono _ fun m _ => ihA _
      exact hgen L₁ L₃ 0

theorem avgMs_le_const {f : Multiset View → ℝ≥0∞} {C : ℝ≥0∞} (hC : ∀ d, f d ≤ C)
    (e : Multiset (Fin (2 ^ subtreeHeight))) : avgMs f e ≤ C := by
  induction e using Quot.inductionOn with
  | _ L =>
    change avgL f L 0 ≤ C
    have hgen : ∀ (A : List (Fin (2 ^ subtreeHeight))) (d : Multiset View), avgL f A d ≤ C := by
      intro A
      induction A with
      | nil => intro d; exact hC d
      | cons a A ih =>
          intro d; simp only [avgL]
          exact (freshAvg_mono _ fun m _ => ih _).trans (le_of_eq (freshAvg_const' C))
    exact hgen L 0

/-- Per-count-vector average `avgK f k := avgMs f (msOf k)`. -/
noncomputable def avgK (f : Multiset View → ℝ≥0∞) (k : Fin (2 ^ subtreeHeight) → ℕ) : ℝ≥0∞ :=
  avgMs f (msOf k)

theorem startVal_le_fresh_add_binTail (wbar : ℝ≥0∞) (hw : wbar ≤ 1) (x k_max : ℕ)
    {f : Multiset View → ℝ≥0∞} {C : ℝ≥0∞} (hf : Monotone' f) (hC : ∀ d, f d ≤ C) :
    startVal wbar f x ≤
      fresh Finset.univ (avgMs f) (signatureLimit + k_max) 0 +
        C * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (k_max + 1)) := by
  have hdom : Dominated f (avgMs f) := fun L => le_of_eq (avgMs_coe f L).symm
  have h1 : startVal wbar f x ≤ hTermO Finset.univ wbar landing signatureLimit x (avgMs f) :=
    hTermO_le_of_dominated wbar landing signatureLimit x hdom
  rw [hTermO_eq_binFresh Finset.univ Finset.univ_nonempty wbar landing hw ForsPrice.landing_le_one] at h1
  refine h1.trans ?_
  have hp1 : landing * wbar ≤ 1 := mul_le_one' ForsPrice.landing_le_one hw
  have hsplit : ∑ k ∈ Finset.range (x + 1), binW (landing * wbar) x k * fresh Finset.univ (avgMs f) (signatureLimit + k) 0 =
      (∑ k ∈ (Finset.range (x + 1)).filter (· ≤ k_max),
          binW (landing * wbar) x k * fresh Finset.univ (avgMs f) (signatureLimit + k) 0) +
      (∑ k ∈ (Finset.range (x + 1)).filter (k_max < ·),
          binW (landing * wbar) x k * fresh Finset.univ (avgMs f) (signatureLimit + k) 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (x + 1)) (· ≤ k_max)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [not_le]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ k ∈ (Finset.range (x + 1)).filter (· ≤ k_max),
            binW (landing * wbar) x k * fresh Finset.univ (avgMs f) (signatureLimit + k) 0
        ≤ ∑ k ∈ (Finset.range (x + 1)).filter (· ≤ k_max),
            binW (landing * wbar) x k * fresh Finset.univ (avgMs f) (signatureLimit + k_max) 0 :=
          Finset.sum_le_sum fun k hk => mul_le_mul_right
            (fresh_mono_n Finset.univ Finset.univ_nonempty (avgMs_mono hf)
              (Nat.add_le_add_left (Finset.mem_filter.1 hk).2 _) 0) _
      _ = (∑ k ∈ (Finset.range (x + 1)).filter (· ≤ k_max), binW (landing * wbar) x k) *
            fresh Finset.univ (avgMs f) (signatureLimit + k_max) 0 := (Finset.sum_mul ..).symm
      _ ≤ 1 * fresh Finset.univ (avgMs f) (signatureLimit + k_max) 0 :=
          mul_le_mul_left ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
            (le_of_eq (sum_binW_eq_one _ hp1 x))) _
      _ = _ := one_mul _
  · calc ∑ k ∈ (Finset.range (x + 1)).filter (k_max < ·),
            binW (landing * wbar) x k * fresh Finset.univ (avgMs f) (signatureLimit + k) 0
        ≤ ∑ k ∈ (Finset.range (x + 1)).filter (k_max < ·), binW (landing * wbar) x k * C :=
          Finset.sum_le_sum fun k _ => mul_le_mul_right
            (fresh_le_const Finset.univ Finset.univ_nonempty (avgMs_le_const hC) _ 0) _
      _ = C * ∑ k ∈ (Finset.range (x + 1)).filter (k_max < ·), binW (landing * wbar) x k := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ C * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (k_max + 1)) :=
          mul_le_mul_right (binTail_le _ hp1 x k_max) _

theorem fresh_le_poisIID_mul (μ : ℝ≥0) (hμ : 0 < μ) (S : ℕ)
    {f : Multiset View → ℝ≥0∞} (hf : Monotone' f)
    {tail : ℝ≥0∞} (htail : ∑ s ∈ Finset.range S, poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ) s ≤ tail)
    (ht1 : tail < 1) :
    fresh Finset.univ (avgMs f) S 0 ≤ poisIID μ (avgK f) 0 / (1 - tail) := by
  set lam : ℝ≥0 := (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ with hlam
  have h1t_pos : (1 : ℝ≥0∞) - tail ≠ 0 := (tsub_pos_iff_lt.2 ht1).ne'
  have h1t_nt : (1 : ℝ≥0∞) - tail ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.le_div_iff_mul_le (Or.inl h1t_pos) (Or.inl h1t_nt), mul_comm]
  have htsum := poisIID_eq_tsum_fresh μ hμ (avgMs f)
  change poisIID μ (avgK f) 0 = ∑' s, poisW lam s * fresh Finset.univ (avgMs f) s 0 at htsum
  rw [htsum]
  have hge : 1 - tail ≤ ∑' s : ℕ, if S ≤ s then poisW lam s else 0 := by
    have hsplit : ∑' s : ℕ, poisW lam s =
        (∑ s ∈ Finset.range S, poisW lam s) + ∑' s : ℕ, if S ≤ s then poisW lam s else 0 := by
      have h1 : ∀ s : ℕ, poisW lam s = (if s < S then poisW lam s else 0) + (if S ≤ s then poisW lam s else 0) :=
        fun s => by
          by_cases h : s < S
          · rw [ite_eq_left h, ite_eq_right (not_le.2 h), add_zero]
          · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), zero_add]
      calc ∑' s, poisW lam s = ∑' s, ((if s < S then poisW lam s else 0) + (if S ≤ s then poisW lam s else 0)) :=
            tsum_congr h1
        _ = (∑' s, if s < S then poisW lam s else 0) + ∑' s, if S ≤ s then poisW lam s else 0 := tsum_add
        _ = (∑ s ∈ Finset.range S, poisW lam s) + ∑' s, if S ≤ s then poisW lam s else 0 := by
            congr 1; rw [tsum_eq_sum (s := Finset.range S)]
            · exact Finset.sum_congr rfl fun s hs => ite_eq_left (Finset.mem_range.1 hs)
            · intro s hs; exact ite_eq_right (by simpa using hs)
    rw [poisW_tsum lam] at hsplit
    refine tsub_le_iff_left.2 ?_
    calc (1 : ℝ≥0∞) = (∑ s ∈ Finset.range S, poisW lam s) + ∑' s, if S ≤ s then poisW lam s else 0 := hsplit
      _ ≤ tail + ∑' s, if S ≤ s then poisW lam s else 0 := add_le_add htail le_rfl
  calc (1 - tail) * fresh Finset.univ (avgMs f) S 0
      ≤ (∑' s, if S ≤ s then poisW lam s else 0) * fresh Finset.univ (avgMs f) S 0 := mul_le_mul_left hge _
    _ = ∑' s, (if S ≤ s then poisW lam s else 0) * fresh Finset.univ (avgMs f) S 0 := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' s, poisW lam s * fresh Finset.univ (avgMs f) s 0 := by
        refine tsum_le_tsum fun s => ?_
        split_ifs with hs
        · exact mul_le_mul_right (fresh_mono_n Finset.univ Finset.univ_nonempty (avgMs_mono hf) hs 0) _
        · simp

theorem fresh_le_poisIID_add (μ : ℝ≥0) (hμ : 0 < μ) (S : ℕ)
    {f : Multiset View → ℝ≥0∞} {C : ℝ≥0∞} (hf : Monotone' f) (hC : ∀ d, f d ≤ C)
    {tail : ℝ≥0∞} (htail : ∑ s ∈ Finset.range S, poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ) s ≤ tail) :
    fresh Finset.univ (avgMs f) S 0 ≤ poisIID μ (avgK f) 0 + C * tail := by
  by_cases ht1 : 1 ≤ tail
  · calc fresh Finset.univ (avgMs f) S 0 ≤ C := fresh_le_const Finset.univ Finset.univ_nonempty (avgMs_le_const hC) S 0
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * tail := mul_le_mul_right ht1 C
      _ ≤ poisIID μ (avgK f) 0 + C * tail := le_add_self
  · have hlt : tail < 1 := lt_of_not_ge ht1
    have hmul := fresh_le_poisIID_mul μ hμ S hf htail hlt
    have h1t_pos : (1 : ℝ≥0∞) - tail ≠ 0 := (tsub_pos_iff_lt.2 hlt).ne'
    have h1t_nt : (1 : ℝ≥0∞) - tail ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hmul' : (1 - tail) * fresh Finset.univ (avgMs f) S 0 ≤ poisIID μ (avgK f) 0 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl h1t_pos) (Or.inl h1t_nt), mul_comm] at hmul; exact hmul
    have hF_le : fresh Finset.univ (avgMs f) S 0 ≤ C :=
      fresh_le_const Finset.univ Finset.univ_nonempty (avgMs_le_const hC) S 0
    calc fresh Finset.univ (avgMs f) S 0
        = ((1 - tail) + tail) * fresh Finset.univ (avgMs f) S 0 := by
            rw [tsub_add_cancel_of_le hlt.le, one_mul]
      _ = (1 - tail) * fresh Finset.univ (avgMs f) S 0 + fresh Finset.univ (avgMs f) S 0 * tail := by ring
      _ ≤ poisIID μ (avgK f) 0 + C * tail := add_le_add hmul' (mul_le_mul_left hF_le _)

/-- Multiplicative Monotone Poissonization for `startVal` (used for `exc`). -/
theorem startVal_le_poisIID_mono_mul (wbar : ℝ≥0∞) (hw : wbar ≤ 1) (x k_max : ℕ)
    (μ : ℝ≥0) (hμ : 0 < μ)
    {f : Multiset View → ℝ≥0∞} {C : ℝ≥0∞} (hf : Monotone' f) (hC : ∀ d, f d ≤ C)
    {tail : ℝ≥0∞}
    (htail : ∑ s ∈ Finset.range (signatureLimit + k_max),
      poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ) s ≤ tail)
    (ht1 : tail < 1) :
    startVal wbar f x ≤
      poisIID μ (avgK f) 0 / (1 - tail) +
        C * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (k_max + 1)) :=
  (startVal_le_fresh_add_binTail wbar hw x k_max hf hC).trans
    (add_le_add (fresh_le_poisIID_mul μ hμ (signatureLimit + k_max) hf htail ht1) le_rfl)

/-- Additive Monotone Poissonization for `startVal` (used for `deltaCap - bellmanDelta`). -/
theorem startVal_le_poisIID_mono_add (wbar : ℝ≥0∞) (hw : wbar ≤ 1) (x k_max : ℕ)
    (μ : ℝ≥0) (hμ : 0 < μ)
    {f : Multiset View → ℝ≥0∞} {C : ℝ≥0∞} (hf : Monotone' f) (hC : ∀ d, f d ≤ C)
    {tail : ℝ≥0∞}
    (htail : ∑ s ∈ Finset.range (signatureLimit + k_max),
      poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ) s ≤ tail) :
    startVal wbar f x ≤
      poisIID μ (avgK f) 0 + C * tail +
        C * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (k_max + 1)) :=
  (startVal_le_fresh_add_binTail wbar hw x k_max hf hC).trans
    (add_le_add (fresh_le_poisIID_add μ hμ (signatureLimit + k_max) hf hC htail) le_rfl)

end MonoPoisStart

end leanSphincs.Security.Unified
