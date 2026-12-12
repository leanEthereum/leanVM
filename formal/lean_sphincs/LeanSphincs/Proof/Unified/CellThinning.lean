module

public import LeanSphincs.Proof.Unified.MonoPois
public import LeanSphincs.Proof.SmallBudget.Contact.NearWitness
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! Exact Poisson cell thinning (`cellProb`, `cellExpect`, `poisIID_cell_decomp`) and closed-form
exponential/linear lower bounds on `bellmanDelta` (`bellmanDelta_ge_exp`, `bellmanDelta_ge_linear`). -/

open ENNReal NNReal

namespace leanSphincs.Security.Unified

open Concrete ForsPrice ForsPotential PotentialA EncodingCode HiddenDebt
  leanSphincs.Base.Domination leanSphincs.Base.H0
  leanSphincs.Security.H0Avg leanSphincs.Security.H0

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-! ### Section 1: Exact Poisson Cell Thinning (`Cell`, `cellProb`, `cellExpect`, `poisIID_cell_decomp`) -/

section CellDecomp

variable [Params]

abbrev Idx := Fin (2 ^ subtreeHeight)

/-- A big-count cell `(n6, n7, n8, n9)` specifying exact counts of indices with `k l = 6, 7, 8, 9`
and zero indices with `k l ≥ 10`. -/
abbrev Cell := ℕ × ℕ × ℕ × ℕ

def cellSum (c : Cell) : ℕ := c.1 + c.2.1 + c.2.2.1 + c.2.2.2

/-- Total Poisson weight of small counts `{0, 1, 2, 3, 4, 5}`. -/
noncomputable def pSm (μ : ℝ≥0) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range 6, poisW μ n

/-- Conditional Poisson weight of `n ∈ {0..5}` given `n ≤ 5`. -/
noncomputable def pCond (μ : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  poisW μ n / pSm μ

theorem pSm_pos (μ : ℝ≥0) : 0 < pSm μ := by
  unfold pSm
  have h0 : poisW μ 0 ≤ ∑ n ∈ Finset.range 6, poisW μ n :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.2 (by omega))
  refine lt_of_lt_of_le ?_ h0
  unfold poisW; simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

theorem pSm_le_one (μ : ℝ≥0) : pSm μ ≤ 1 := by
  unfold pSm
  calc ∑ n ∈ Finset.range 6, poisW μ n ≤ ∑' n, poisW μ n := sum_le_tsum _
    _ = 1 := poisW_tsum μ

theorem pSm_ne_top (μ : ℝ≥0) : pSm μ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pSm_le_one μ)

theorem sum_pCond (μ : ℝ≥0) : ∑ n ∈ Finset.range 6, pCond μ n = 1 := by
  unfold pCond
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel (pSm_pos μ).ne' (pSm_ne_top μ)

/-- Number of ordered disjoint 4-tuples of subsets of `Fin M` of sizes `(n6, n7, n8, n9)`. -/
def cellCount (M : ℕ) (c : Cell) : ℕ :=
  M.choose c.1 * (M - c.1).choose c.2.1 * (M - c.1 - c.2.1).choose c.2.2.1 *
    (M - c.1 - c.2.1 - c.2.2.1).choose c.2.2.2

/-- Exact probability of cell `c` under `Pois(μ)^{⊗ 2^b}`. -/
noncomputable def cellProb (μ : ℝ≥0) (c : Cell) : ℝ≥0∞ :=
  (cellCount (2 ^ subtreeHeight) c : ℝ≥0∞) *
    poisW μ 6 ^ c.1 * poisW μ 7 ^ c.2.1 * poisW μ 8 ^ c.2.2.1 * poisW μ 9 ^ c.2.2.2 *
    pSm μ ^ (2 ^ subtreeHeight - cellSum c)

/-- Predicate that count vector `k` belongs to cell `c`. -/
def isCell (c : Cell) (k : Idx → ℕ) : Prop :=
  (Finset.univ.filter fun l => k l = 6).card = c.1 ∧
  (Finset.univ.filter fun l => k l = 7).card = c.2.1 ∧
  (Finset.univ.filter fun l => k l = 8).card = c.2.2.1 ∧
  (Finset.univ.filter fun l => k l = 9).card = c.2.2.2 ∧
  ∀ l, k l ≤ 9

theorem isCell_disjoint {c₁ c₂ : Cell} (hne : c₁ ≠ c₂) (k : Idx → ℕ) :
    ¬(isCell c₁ k ∧ isCell c₂ k) := by
  rintro ⟨⟨h1, h2, h3, h4, _⟩, ⟨g1, g2, g3, g4, _⟩⟩
  apply hne
  rcases c₁ with ⟨a1, a2, a3, a4⟩
  rcases c₂ with ⟨b1, b2, b3, b4⟩
  simp only [Prod.mk.injEq]
  exact ⟨h1.symm.trans g1, h2.symm.trans g2, h3.symm.trans g3, h4.symm.trans g4⟩

/-- Fixed-count per-index expectation over a list of `(index, count)` pairs. -/
noncomputable def avgListFixed (f : Multiset View → ℝ≥0∞) :
    List (Idx × ℕ) → Multiset View → ℝ≥0∞
  | [], d => f d
  | (l, n) :: rest, d => avgN (fun Xs => avgListFixed f rest (d + Xs.map (l, ·))) n 0

/-- Conditional small-count (`n ∈ 0..5`) i.i.d. expectation over a list of indices. -/
noncomputable def avgListSm (μ : ℝ≥0) (f : Multiset View → ℝ≥0∞) :
    List Idx → Multiset View → ℝ≥0∞
  | [], d => f d
  | l :: rest, d =>
      ∑ n ∈ Finset.range 6, pCond μ n * avgN (fun Xs => avgListSm μ f rest (d + Xs.map (l, ·))) n 0

theorem avgN_shift_add {U : Type} [Fintype U] [Nonempty U] (φ : Multiset U → ℝ≥0∞) (Y : Multiset U) :
    ∀ n X, avgN (fun Z => φ (Y + Z)) n X = avgN φ n (Y + X)
  | 0, _ => rfl
  | n + 1, X => by
      simp only [avgN]
      congr 1; funext u
      rw [avgN_shift_add φ Y n, add_assoc]

theorem avgN_eq_avgL_replicate (f : Multiset View → ℝ≥0∞) (l : Idx) :
    ∀ (n : ℕ) (d : Multiset View),
      avgN (fun Xs => f (d + Xs.map (l, ·))) n 0 = avgL f (List.replicate n l) d
  | 0, d => by simp [avgN, avgL]
  | n + 1, d => by
      simp only [avgN, List.replicate_succ, avgL]
      congr 1; funext m
      have h1 : ∀ Xs : Multiset (FTree → FLeaf),
          d + ({m} + Xs).map (l, ·) = (d + {(l, m)}) + Xs.map (l, ·) := fun Xs => by
        rw [Multiset.map_add, Multiset.map_singleton, add_assoc]
      calc avgN (fun Xs => f (d + Xs.map (l, ·))) n (0 + {m})
          = avgN (fun Xs => f (d + Xs.map (l, ·))) n ({m} + 0) := by rw [zero_add, add_zero]
        _ = avgN (fun Xs => f (d + ({m} + Xs).map (l, ·))) n 0 :=
              (avgN_shift_add (fun Xs => f (d + Xs.map (l, ·))) {m} n 0).symm
        _ = avgN (fun Xs => f ((d + {(l, m)}) + Xs.map (l, ·))) n 0 := by
              congr 1; funext Xs; rw [h1]
        _ = avgL f (List.replicate n l) (d + {(l, m)}) := avgN_eq_avgL_replicate f l n (d + {(l, m)})

theorem avgListFixed_eq_avgL (f : Multiset View → ℝ≥0∞) :
    ∀ (pairs : List (Idx × ℕ)) (d : Multiset View),
      avgListFixed f pairs d = avgL f (pairs.flatMap fun p => List.replicate p.2 p.1) d
  | [], d => rfl
  | (l, n) :: rest, d => by
      simp only [avgListFixed, List.flatMap_cons]
      have hih : (fun Xs : Multiset (FTree → FLeaf) => avgListFixed f rest (d + Xs.map (l, ·))) =
          fun Xs => avgL f (rest.flatMap fun p => List.replicate p.2 p.1) (d + Xs.map (l, ·)) :=
        funext fun Xs => avgListFixed_eq_avgL f rest _
      rw [hih, avgN_eq_avgL_replicate]
      have hgen : ∀ (A B : List Idx) (d0 : Multiset View),
          avgL (fun e => avgL f B e) A d0 = avgL f (A ++ B) d0 := by
        intro A B
        induction A with
        | nil => intro _; rfl
        | cons a A ihA => intro d0; simp only [List.cons_append, avgL]; congr 1; funext m; exact ihA _
      exact hgen (List.replicate n l) _ d

theorem avgListFixed_mono {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    ∀ pairs d, avgListFixed f pairs d ≤ avgListFixed g pairs d
  | [], d => h d
  | (_, n) :: rest, _d => avgN_mono (fun _ => avgListFixed_mono h rest _) n 0

theorem avgListSm_mono (μ : ℝ≥0) {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    ∀ ls d, avgListSm μ f ls d ≤ avgListSm μ g ls d
  | [], d => h d
  | _ :: rest, _d => Finset.sum_le_sum fun n _ => mul_le_mul_right (avgN_mono (fun _ => avgListSm_mono μ h rest _) n 0) _

theorem avgListFixed_add (f g : Multiset View → ℝ≥0∞) :
    ∀ pairs d, avgListFixed (fun e => f e + g e) pairs d = avgListFixed f pairs d + avgListFixed g pairs d
  | [], _ => rfl
  | (_, n) :: rest, d => by
      simp only [avgListFixed, avgListFixed_add f g rest]
      exact avgN_add _ _ n 0

theorem avgListSm_add (μ : ℝ≥0) (f g : Multiset View → ℝ≥0∞) :
    ∀ ls d, avgListSm μ (fun e => f e + g e) ls d = avgListSm μ f ls d + avgListSm μ g ls d
  | [], _ => rfl
  | _ :: rest, d => by
      simp only [avgListSm, avgListSm_add μ f g rest, avgN_add, mul_add, Finset.sum_add_distrib]

theorem avgListFixed_const_mul (c : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) :
    ∀ pairs d, avgListFixed (fun e => c * f e) pairs d = c * avgListFixed f pairs d
  | [], _ => rfl
  | (_, n) :: rest, d => by
      simp only [avgListFixed, avgListFixed_const_mul c f rest, avgN_const_mul]

theorem avgListSm_const_mul (μ : ℝ≥0) (c : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) :
    ∀ ls d, avgListSm μ (fun e => c * f e) ls d = c * avgListSm μ f ls d
  | [], _ => rfl
  | _ :: rest, d => by
      simp only [avgListSm, avgListSm_const_mul μ c f rest, avgN_const_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

theorem avgListFixed_const (c : ℝ≥0∞) :
    ∀ pairs d, avgListFixed (fun _ => c) pairs d = c
  | [], _ => rfl
  | (_, n) :: rest, d => by simp only [avgListFixed, avgListFixed_const c rest, avgN_const]

theorem avgListSm_const (μ : ℝ≥0) (c : ℝ≥0∞) :
    ∀ ls d, avgListSm μ (fun _ => c) ls d = c
  | [], _ => rfl
  | _ :: rest, d => by
      simp only [avgListSm, avgListSm_const μ c rest, avgN_const, ← Finset.sum_mul, sum_pCond, one_mul]

/-- Canonical list of all `2^b` indices. -/
noncomputable def allIdx : List Idx := (Finset.univ : Finset Idx).toList

theorem allIdx_nodup : allIdx.Nodup := Finset.nodup_toList _

theorem allIdx_length : allIdx.length = 2 ^ subtreeHeight := by
  unfold allIdx; rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]

/-- Canonical fixed-count pairs `(L6, 6) ++ (L7, 7) ++ (L8, 8) ++ (L9, 9)` for cell `c`. -/
noncomputable def cellFixedPairs (c : Cell) : List (Idx × ℕ) :=
  (allIdx.take c.1).map (·, 6) ++
  ((allIdx.drop c.1).take c.2.1).map (·, 7) ++
  ((allIdx.drop (c.1 + c.2.1)).take c.2.2.1).map (·, 8) ++
  ((allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2).map (·, 9)

/-- Canonical small-count indices `allIdx.drop (cellSum c)` for cell `c`. -/
noncomputable def cellSmIdxs (c : Cell) : List Idx :=
  allIdx.drop (cellSum c)

/-- Exact conditional expectation of `f` on cell `c` under `Pois(μ)^{⊗ 2^b}`. -/
noncomputable def cellExpect (μ : ℝ≥0) (c : Cell) (f : Multiset View → ℝ≥0∞) : ℝ≥0∞ :=
  avgListFixed (fun d => avgListSm μ f (cellSmIdxs c) d) (cellFixedPairs c) 0

theorem cellExpect_mono (μ : ℝ≥0) (c : Cell) {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    cellExpect μ c f ≤ cellExpect μ c g :=
  avgListFixed_mono (fun d => avgListSm_mono μ h _ d) _ 0

theorem cellExpect_add (μ : ℝ≥0) (c : Cell) (f g : Multiset View → ℝ≥0∞) :
    cellExpect μ c (fun d => f d + g d) = cellExpect μ c f + cellExpect μ c g := by
  unfold cellExpect
  have h : (fun d => avgListSm μ (fun e => f e + g e) (cellSmIdxs c) d) =
      fun d => avgListSm μ f (cellSmIdxs c) d + avgListSm μ g (cellSmIdxs c) d :=
    funext fun d => avgListSm_add μ f g _ d
  rw [h, avgListFixed_add]

theorem cellExpect_const_mul (μ : ℝ≥0) (c : Cell) (a : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) :
    cellExpect μ c (fun d => a * f d) = a * cellExpect μ c f := by
  unfold cellExpect
  have h : (fun d => avgListSm μ (fun e => a * f e) (cellSmIdxs c) d) =
      fun d => a * avgListSm μ f (cellSmIdxs c) d :=
    funext fun d => avgListSm_const_mul μ a f _ d
  rw [h, avgListFixed_const_mul]

theorem cellExpect_const (μ : ℝ≥0) (c : Cell) (a : ℝ≥0∞) :
    cellExpect μ c (fun _ => a) = a := by
  unfold cellExpect
  have h : (fun d => avgListSm μ (fun _ => a) (cellSmIdxs c) d) = fun _ => a :=
    funext fun d => avgListSm_const μ a _ d
  rw [h, avgListFixed_const]

/-- Conditional small-index mean of a single-index function `φ`. -/
noncomputable def smAvg (μ : ℝ≥0) (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n 0

theorem marksAt_add_map_eq (l l0 : Idx) (d : Multiset View) (Xs : Multiset (FTree → FLeaf)) :
    marksAt l (d + Xs.map (l0, ·)) = marksAt l d + if l0 = l then Xs else 0 := by
  unfold marksAt
  rw [Multiset.filter_add, Multiset.map_add]
  congr 1
  by_cases h : l0 = l
  · subst h; rw [ite_eq_left rfl]
    have hf : (Xs.map (fun x => (l0, x))).filter (fun v : View => v.1 = l0) = Xs.map (fun x => (l0, x)) := by
      rw [Multiset.filter_eq_self]; intro v hv
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hv; rfl
    rw [hf, Multiset.map_map]; simp [Function.comp]
  · rw [ite_eq_right h]
    have hf : (Xs.map (fun x => (l0, x))).filter (fun v : View => v.1 = l) = 0 := by
      rw [Multiset.filter_eq_nil]; intro v hv
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hv; exact h
    rw [hf, Multiset.map_zero]

theorem avgListSm_prod_marks (μ : ℝ≥0) (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∀ (ls : List Idx), ls.Nodup → ∀ (d : Multiset View),
      avgListSm μ (fun e => ∏ l ∈ ls.toFinset, φ (marksAt l e)) ls d =
        ∏ l ∈ ls.toFinset, ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n (marksAt l d)
  | [], _, _ => by simp [avgListSm]
  | l :: ls, hnd, d => by
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
      have hnotF : l ∉ ls.toFinset := by simpa using hnot
      simp only [avgListSm, List.toFinset_cons]
      have hpt : ∀ (Xs : Multiset (FTree → FLeaf)),
          avgListSm μ (fun e => ∏ j ∈ insert l ls.toFinset, φ (marksAt j e)) ls (d + Xs.map (l, ·)) =
          φ (marksAt l d + Xs) * ∏ j ∈ ls.toFinset, ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n (marksAt j d) := fun Xs => by
        have hconst : ∀ e : Multiset View,
            (∀ j ∈ ls.toFinset, j ≠ l) →
            ∏ j ∈ insert l ls.toFinset, φ (marksAt j e) =
              φ (marksAt l e) * ∏ j ∈ ls.toFinset, φ (marksAt j e) := fun e _ =>
          Finset.prod_insert hnotF
        -- `avgListSm μ · ls` never adds marks at `l` since `l ∉ ls`!
        have hl_inv : ∀ (t : List Idx), l ∉ t → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
            avgListSm μ (fun e => φ (marksAt l e) * g e) t d0 =
              φ (marksAt l d0) * avgListSm μ g t d0 := by
          intro t
          induction t with
          | nil => intro _ _ _; rfl
          | cons b t' iht =>
              intro hnt g d0
              have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
              have hnt' : l ∉ t' := fun hm => hnt (List.mem_cons_of_mem b hm)
              simp only [avgListSm]
              have hstep : ∀ n : ℕ,
                  avgN (fun Ys => avgListSm μ (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) n 0 =
                  φ (marksAt l d0) * avgN (fun Ys => avgListSm μ g t' (d0 + Ys.map (b, ·))) n 0 := fun n => by
                have hfun : (fun Ys : Multiset (FTree → FLeaf) =>
                      avgListSm μ (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) =
                    fun Ys => φ (marksAt l d0) * avgListSm μ g t' (d0 + Ys.map (b, ·)) := funext fun Ys => by
                  rw [iht hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
                rw [hfun, avgN_const_mul]
              simp_rw [hstep]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hrew : (fun e : Multiset View => ∏ j ∈ insert l ls.toFinset, φ (marksAt j e)) =
            fun e => φ (marksAt l e) * ∏ j ∈ ls.toFinset, φ (marksAt j e) :=
          funext fun e => Finset.prod_insert hnotF
        rw [hrew, hl_inv ls hnot, marksAt_add_map_eq, ite_eq_left rfl, avgListSm_prod_marks μ φ ls hnd']
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : l ≠ j := fun heq => hnotF (heq ▸ hj)
        rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
      simp_rw [hpt]
      have hmul : ∀ n : ℕ,
          avgN (fun Xs => φ (marksAt l d + Xs) *
            ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt j d)) n 0 =
          avgN φ n (marksAt l d) *
            ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt j d) := fun n => by
        rw [show (fun Xs => φ (marksAt l d + Xs) *
              ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt j d)) =
            fun Xs => (∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt j d)) *
              φ (marksAt l d + Xs) from funext fun _ => mul_comm _ _,
          avgN_const_mul, avgN_shift_add, add_zero, mul_comm]
      simp_rw [hmul, ← mul_assoc, ← Finset.sum_mul, Finset.prod_insert hnotF]

theorem avgListFixed_prod_marks (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∀ (pairs : List (Idx × ℕ)) (rest : List Idx) (μ : ℝ≥0),
      (pairs.map Prod.fst ++ rest).Nodup →
      ∀ (d : Multiset View),
        avgListFixed (fun e => avgListSm μ (fun e' =>
            ∏ l ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt l e')) rest e) pairs d =
          (∏ p ∈ pairs.toFinset, avgN φ p.2 (marksAt p.1 d)) *
            ∏ l ∈ rest.toFinset, ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n (marksAt l d) := by
  intro pairs
  induction pairs with
  | nil =>
      intro rest μ hnd d
      simp only [List.map_nil, List.nil_append, List.toFinset_nil, Finset.prod_empty, one_mul, avgListFixed]
      exact avgListSm_prod_marks μ φ rest hnd d
  | cons p pairs ih =>
      intro rest μ hnd d
      rcases p with ⟨l, n⟩
      simp only [List.map_cons, List.cons_append] at hnd ⊢
      obtain ⟨hnot_all, hnd'⟩ := List.nodup_cons.1 hnd
      have hnot_p : l ∉ pairs.map Prod.fst := fun h => hnot_all (List.mem_append_left rest h)
      have hnot_r : l ∉ rest := fun h => hnot_all (List.mem_append_right _ h)
      have hnotF : l ∉ (pairs.map Prod.fst ++ rest).toFinset := by simpa using hnot_all
      have hp_not : (l, n) ∉ pairs.toFinset := fun hm =>
        hnot_p (List.mem_map.2 ⟨(l, n), List.mem_toFinset.1 hm, rfl⟩)
      simp only [avgListFixed]
      -- Pull `φ (marksAt l e')` out of both `avgListSm` and `avgListFixed` since `l` appears in neither!
      have hl_sm : ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
          avgListSm μ (fun e => φ (marksAt l e) * g e) rest d0 =
            φ (marksAt l d0) * avgListSm μ g rest d0 := by
        have hgen : ∀ (t : List Idx), l ∉ t → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
            avgListSm μ (fun e => φ (marksAt l e) * g e) t d0 = φ (marksAt l d0) * avgListSm μ g t d0 := by
          intro t
          induction t with
          | nil => intro _ _ _; rfl
          | cons b t' iht =>
              intro hnt g d0
              have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
              have hnt' : l ∉ t' := fun hm => hnt (List.mem_cons_of_mem b hm)
              simp only [avgListSm]
              have hst : ∀ m, avgN (fun Ys => avgListSm μ (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) m 0 =
                  φ (marksAt l d0) * avgN (fun Ys => avgListSm μ g t' (d0 + Ys.map (b, ·))) m 0 := fun m => by
                have hf : (fun Ys : Multiset (FTree → FLeaf) =>
                      avgListSm μ (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) =
                    fun Ys => φ (marksAt l d0) * avgListSm μ g t' (d0 + Ys.map (b, ·)) := funext fun Ys => by
                  rw [iht hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
                rw [hf, avgN_const_mul]
              simp_rw [hst]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        exact hgen rest hnot_r
      have hl_fix : ∀ (ps : List (Idx × ℕ)), l ∉ ps.map Prod.fst → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
          avgListFixed (fun e => φ (marksAt l e) * g e) ps d0 =
            φ (marksAt l d0) * avgListFixed g ps d0 := by
        intro ps
        induction ps with
        | nil => intro _ _ _; rfl
        | cons q ps' ihp =>
            intro hnt g d0
            rcases q with ⟨b, m⟩
            have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
            have hnt' : l ∉ ps'.map Prod.fst := fun hm => hnt (List.mem_cons_of_mem b hm)
            simp only [avgListFixed]
            have hf : (fun Ys : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => φ (marksAt l e) * g e) ps' (d0 + Ys.map (b, ·))) =
                fun Ys => φ (marksAt l d0) * avgListFixed g ps' (d0 + Ys.map (b, ·)) := funext fun Ys => by
              rw [ihp hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
            rw [hf, avgN_const_mul]
      have hrew : (fun e : Multiset View => avgListSm μ (fun e' =>
            ∏ j ∈ (l :: (pairs.map Prod.fst ++ rest)).toFinset, φ (marksAt j e')) rest e) =
          fun e => φ (marksAt l e) * avgListSm μ (fun e' =>
            ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt j e')) rest e := funext fun e => by
        have h1 : (fun e' : Multiset View => ∏ j ∈ (l :: (pairs.map Prod.fst ++ rest)).toFinset, φ (marksAt j e')) =
            fun e' => φ (marksAt l e') * ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt j e') :=
          funext fun e' => by rw [List.toFinset_cons, Finset.prod_insert hnotF]
        rw [h1, hl_sm]
      rw [hrew]
      have hpt : ∀ Xs : Multiset (FTree → FLeaf),
          avgListFixed (fun e => φ (marksAt l e) * avgListSm μ (fun e' =>
              ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt j e')) rest e) pairs (d + Xs.map (l, ·)) =
          φ (marksAt l d + Xs) * ((∏ q ∈ pairs.toFinset, avgN φ q.2 (marksAt q.1 d)) *
            ∏ j ∈ rest.toFinset, ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt j d)) := fun Xs => by
        rw [hl_fix pairs hnot_p, marksAt_add_map_eq, ite_eq_left rfl, ih rest μ hnd']
        congr 1
        congr 1
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hne : l ≠ q.1 := fun heq => hnot_p (heq ▸ List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, rfl⟩)
          rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : l ≠ j := fun heq => hnot_r (heq ▸ List.mem_toFinset.1 hj)
          rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
      simp_rw [hpt]
      set R := (∏ q ∈ pairs.toFinset, avgN φ q.2 (marksAt q.1 d)) *
        ∏ j ∈ rest.toFinset, ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt j d)
      rw [show (fun Xs => φ (marksAt l d + Xs) * R) = fun Xs => R * φ (marksAt l d + Xs) from
        funext fun _ => mul_comm _ _, avgN_const_mul, avgN_shift_add, add_zero,
        List.toFinset_cons, Finset.prod_insert hp_not]; ring

theorem cell_allIdx_split (c : Cell) (_hc : cellSum c ≤ 2 ^ subtreeHeight) :
    (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c = allIdx := by
  unfold cellFixedPairs cellSmIdxs cellSum
  simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id']
  have h1 : ∀ (L : List Idx) (a b : ℕ), L.take a ++ (L.drop a).take b = L.take (a + b) := fun L a b => by
    rw [← List.take_add]
  rw [h1 allIdx c.1 c.2.1, h1 allIdx (c.1 + c.2.1) c.2.2.1,
    h1 allIdx (c.1 + c.2.1 + c.2.2.1) c.2.2.2, List.take_append_drop]

/-- Exact factorization of products of per-index functions under `cellExpect μ c`! -/
theorem cellExpect_prod_marks (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    cellExpect μ c (fun d => ∏ l : Idx, φ (marksAt l d)) =
      avgN φ 6 0 ^ c.1 * avgN φ 7 0 ^ c.2.1 * avgN φ 8 0 ^ c.2.2.1 * avgN φ 9 0 ^ c.2.2.2 *
        smAvg μ φ ^ (2 ^ subtreeHeight - cellSum c) := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; exact allIdx_nodup
  have huniv : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).toFinset = Finset.univ := by
    rw [hsplit]; unfold allIdx; ext x; simp
  unfold cellExpect
  have hrew : (fun d : Multiset View => ∏ l : Idx, φ (marksAt l d)) =
      fun d => ∏ l ∈ ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).toFinset, φ (marksAt l d) := by
    rw [huniv]
  rw [hrew, avgListFixed_prod_marks φ (cellFixedPairs c) (cellSmIdxs c) μ hnd 0]
  simp only [marksAt_zero]
  have hsm : ∏ _l ∈ (cellSmIdxs c).toFinset, ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n 0 =
      smAvg μ φ ^ (2 ^ subtreeHeight - cellSum c) := by
    rw [Finset.prod_const, List.toFinset_card_of_nodup (List.nodup_append.1 hnd).2.1]
    unfold cellSmIdxs smAvg
    rw [List.length_drop, allIdx_length]
  rw [hsm]
  congr 1
  have hnd_p : (cellFixedPairs c).Nodup := by
    have h1 := (List.nodup_append.1 hnd).1
    exact List.Nodup.of_map Prod.fst h1
  rw [List.prod_toFinset _ hnd_p]
  unfold cellFixedPairs
  have hlen_a := allIdx_length
  have hlen : (allIdx.take c.1).length = c.1 ∧
      ((allIdx.drop c.1).take c.2.1).length = c.2.1 ∧
      ((allIdx.drop (c.1 + c.2.1)).take c.2.2.1).length = c.2.2.1 ∧
      ((allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2).length = c.2.2.2 := by
    unfold cellSum at hc
    simp only [List.length_take, List.length_drop, hlen_a]
    omega
  simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, List.map_const',
    List.prod_replicate, hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2]

/-- Exact linearity of sums of per-index functions under `cellExpect μ c`! -/
theorem cellExpect_sum_marks (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) =
      (c.1 : ℝ≥0∞) * avgN φ 6 0 + (c.2.1 : ℝ≥0∞) * avgN φ 7 0 +
      (c.2.2.1 : ℝ≥0∞) * avgN φ 8 0 + (c.2.2.2 : ℝ≥0∞) * avgN φ 9 0 +
      ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvg μ φ := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; exact allIdx_nodup
  have hsum_ce : ∀ (S : Finset Idx) (g : Idx → Multiset View → ℝ≥0∞),
      cellExpect μ c (fun d => ∑ l ∈ S, g l d) = ∑ l ∈ S, cellExpect μ c (g l) := fun S g => by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact cellExpect_const μ c 0
    | insert a s ha ih =>
        have h1 : (fun d => ∑ l ∈ insert a s, g l d) = fun d => g a d + ∑ l ∈ s, g l d :=
          funext fun d => Finset.sum_insert ha
        rw [h1, cellExpect_add, ih, Finset.sum_insert ha]
  rw [hsum_ce]
  -- Evaluate `cellExpect μ c (fun d => φ (marksAt l0 d))` for a single index `l0`!
  have hone : ∀ l0 : Idx,
      cellExpect μ c (fun d => φ (marksAt l0 d)) =
        if l0 ∈ allIdx.take c.1 then avgN φ 6 0
        else if l0 ∈ (allIdx.drop c.1).take c.2.1 then avgN φ 7 0
        else if l0 ∈ (allIdx.drop (c.1 + c.2.1)).take c.2.2.1 then avgN φ 8 0
        else if l0 ∈ (allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2 then avgN φ 9 0
        else smAvg μ φ := fun l0 => by
    -- Use `cellExpect_prod_marks`? No, even cleaner: direct induction on `avgListSm` and `avgListFixed`!
    have hsm1 : ∀ (t : List Idx), t.Nodup → ∀ (d : Multiset View),
        avgListSm μ (fun e => φ (marksAt l0 e)) t d =
          if l0 ∈ t then ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n (marksAt l0 d)
          else φ (marksAt l0 d) := by
      intro t
      induction t with
      | nil => intro _ d; simp [avgListSm]
      | cons b t' iht =>
          intro hnt d
          obtain ⟨hnb, hnt'⟩ := List.nodup_cons.1 hnt
          simp only [avgListSm]
          by_cases hbl : b = l0
          · subst hbl
            rw [ite_eq_left List.mem_cons_self]
            refine Finset.sum_congr rfl fun n _ => ?_
            congr 1
            have hf : (fun Xs : Multiset (FTree → FLeaf) =>
                  avgListSm μ (fun e => φ (marksAt b e)) t' (d + Xs.map (b, ·))) =
                fun Xs => φ (marksAt b d + Xs) := funext fun Xs => by
              rw [iht hnt', ite_eq_right hnb, marksAt_add_map_eq, ite_eq_left rfl]
            rw [hf, avgN_shift_add, add_zero]
          · have hmem : (l0 ∈ b :: t') ↔ (l0 ∈ t') := by simp [Ne.symm hbl]
            simp only [hmem]
            have hf : ∀ n, avgN (fun Xs => avgListSm μ (fun e => φ (marksAt l0 e)) t' (d + Xs.map (b, ·))) n 0 =
                if l0 ∈ t' then ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt l0 d)
                else φ (marksAt l0 d) := fun n => by
              have hfun : (fun Xs : Multiset (FTree → FLeaf) =>
                    avgListSm μ (fun e => φ (marksAt l0 e)) t' (d + Xs.map (b, ·))) =
                  fun _ => if l0 ∈ t' then ∑ m ∈ Finset.range 6, pCond μ m * avgN φ m (marksAt l0 d)
                    else φ (marksAt l0 d) := funext fun Xs => by
                rw [iht hnt', marksAt_add_map_eq, ite_eq_right hbl, add_zero]
              rw [hfun, avgN_const]
            simp_rw [hf, ← Finset.sum_mul, sum_pCond, one_mul]
    have hfix1 : ∀ (ps : List (Idx × ℕ)), (ps.map Prod.fst).Nodup →
        ∀ (g : Multiset (FTree → FLeaf) → ℝ≥0∞) (d : Multiset View),
          avgListFixed (fun e => g (marksAt l0 e)) ps d =
            match ps.find? (fun p => decide (p.1 = l0)) with
            | some (_, n) => avgN g n (marksAt l0 d)
            | none => g (marksAt l0 d) := by
      intro ps
      induction ps with
      | nil => intro _ g d; simp [avgListFixed]
      | cons q ps' ihp =>
          intro hnp g d
          rcases q with ⟨b, n⟩
          obtain ⟨hnb, hnp'⟩ := List.nodup_cons.1 hnp
          simp only [avgListFixed, List.find?_cons]
          by_cases hbl : b = l0
          · subst hbl
            simp only [decide_true]
            have hf : (fun Xs : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => g (marksAt b e)) ps' (d + Xs.map (b, ·))) =
                fun Xs => g (marksAt b d + Xs) := funext fun Xs => by
              rw [ihp hnp' g]
              have hnone : ps'.find? (fun p => decide (p.1 = b)) = none :=
                List.find?_eq_none.2 fun p hp => by
                  simp only [decide_eq_true_eq]
                  exact fun heq => hnb (heq ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
              rw [hnone, marksAt_add_map_eq, ite_eq_left rfl]
            rw [hf, avgN_shift_add, add_zero]
          · simp only [decide_eq_false hbl]
            have hf : (fun Xs : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => g (marksAt l0 e)) ps' (d + Xs.map (b, ·))) =
                fun _ => match ps'.find? (fun p => decide (p.1 = l0)) with
                  | some (_, m) => avgN g m (marksAt l0 d)
                  | none => g (marksAt l0 d) := funext fun Xs => by
              rw [ihp hnp' g, marksAt_add_map_eq, ite_eq_right hbl, add_zero]
            rw [hf, avgN_const]
    -- Apply `hsm1` then `hfix1`!
    unfold cellExpect
    have hsm_nd : (cellSmIdxs c).Nodup := (List.nodup_append.1 hnd).2.1
    have hfix_nd : ((cellFixedPairs c).map Prod.fst).Nodup := (List.nodup_append.1 hnd).1
    have hdisj := (List.nodup_append.1 hnd).2.2
    have hsm_eq : (fun d : Multiset View => avgListSm μ (fun e => φ (marksAt l0 e)) (cellSmIdxs c) d) =
        fun d => (fun Xs => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n Xs else φ Xs)
          (marksAt l0 d) := funext fun d => hsm1 (cellSmIdxs c) hsm_nd d
    rw [hsm_eq, hfix1 (cellFixedPairs c) hfix_nd
      (fun Xs => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n Xs else φ Xs) 0, marksAt_zero]
    -- Case split on which slice `l0` belongs to!
    set L6 := allIdx.take c.1
    set L7 := (allIdx.drop c.1).take c.2.1
    set L8 := (allIdx.drop (c.1 + c.2.1)).take c.2.2.1
    set L9 := (allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2
    have hfind_map : ∀ (L : List Idx) (k : ℕ),
        (L.map (·, k)).find? (fun p => decide (p.1 = l0)) = if l0 ∈ L then some (l0, k) else none := fun L k => by
      induction L with
      | nil => simp
      | cons a L ihL =>
          simp only [List.map_cons, List.find?_cons]
          by_cases h : a = l0
          · subst h; simp
          · simp [h, ihL, Ne.symm h]
    have hfind_app : ∀ (A B : List (Idx × ℕ)),
        (A ++ B).find? (fun p => decide (p.1 = l0)) =
          match A.find? (fun p => decide (p.1 = l0)) with
          | some x => some x
          | none => B.find? (fun p => decide (p.1 = l0)) := fun A B => by
      induction A with
      | nil => rfl
      | cons a A ihA =>
          simp only [List.cons_append, List.find?_cons]
          cases decide (a.1 = l0) <;> simp [ihA]
    have hmem_all : l0 ∈ (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c := by
      rw [hsplit]; unfold allIdx; exact Finset.mem_toList.2 (Finset.mem_univ l0)
    have hmem_fix : l0 ∈ L6 ∨ l0 ∈ L7 ∨ l0 ∈ L8 ∨ l0 ∈ L9 → l0 ∉ cellSmIdxs c := fun hm hsm => by
      have h1 : l0 ∈ (cellFixedPairs c).map Prod.fst := by
        unfold cellFixedPairs; simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id',
          List.mem_append]; tauto
      exact hdisj l0 h1 l0 hsm rfl
    have hnot_fix : l0 ∉ L6 → l0 ∉ L7 → l0 ∉ L8 → l0 ∉ L9 → l0 ∈ cellSmIdxs c := fun h6 h7 h8 h9 => by
      rcases List.mem_append.1 hmem_all with hf | hs
      · unfold cellFixedPairs at hf
        simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id', List.mem_append] at hf
        tauto
      · exact hs
    unfold cellFixedPairs
    rw [hfind_app, hfind_app, hfind_app, hfind_map, hfind_map, hfind_map, hfind_map]
    change (match
      match
        match
          match if l0 ∈ L6 then some (l0, 6) else none with
          | some x => some x
          | none => if l0 ∈ L7 then some (l0, 7) else none with
        | some x => some x
        | none => if l0 ∈ L8 then some (l0, 8) else none with
      | some x => some x
      | none => if l0 ∈ L9 then some (l0, 9) else none with
    | some (_, n) => avgN (fun Xs => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n Xs else φ Xs) n 0
    | none => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range 6, pCond μ n * avgN φ n 0 else φ 0) = _
    by_cases h6 : l0 ∈ L6
    · simp [h6, hmem_fix (Or.inl h6)]
    · by_cases h7 : l0 ∈ L7
      · simp [h6, h7, hmem_fix (Or.inr (Or.inl h7))]
      · by_cases h8 : l0 ∈ L8
        · simp [h6, h7, h8, hmem_fix (Or.inr (Or.inr (Or.inl h8)))]
        · by_cases h9 : l0 ∈ L9
          · simp [h6, h7, h8, h9, hmem_fix (Or.inr (Or.inr (Or.inr h9)))]
          · simp [h6, h7, h8, h9, hnot_fix h6 h7 h8 h9, smAvg]
  simp_rw [hone]
  -- Sum over `Finset.univ` = sum over `allIdx` = sum over the 5 disjoint slices!
  have hsum_all : ∀ g : Idx → ℝ≥0∞, ∑ l : Idx, g l = (allIdx.map g).sum := fun g => by
    unfold allIdx; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  let L6 := allIdx.take c.1
  let L7 := (allIdx.drop c.1).take c.2.1
  let L8 := (allIdx.drop (c.1 + c.2.1)).take c.2.2.1
  let L9 := (allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2
  have hrew_l : (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c = L6 ++ L7 ++ L8 ++ L9 ++ cellSmIdxs c := by
    unfold cellFixedPairs; simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id']; rfl
  have hdisj5 : (L6 ++ L7 ++ L8 ++ L9 ++ cellSmIdxs c).Nodup := hrew_l ▸ hnd
  have hall_eq : allIdx = L6 ++ L7 ++ L8 ++ L9 ++ cellSmIdxs c := hsplit.symm.trans hrew_l
  rw [hsum_all]
  conv_lhs => arg 1; arg 2; rw [hall_eq]
  simp only [List.map_append, List.sum_append]
  have hlen_a := allIdx_length
  unfold cellSum at hc
  have hl6 : L6.length = c.1 := by simp [L6, hlen_a]; omega
  have hl7 : L7.length = c.2.1 := by simp [L7, hlen_a]; omega
  have hl8 : L8.length = c.2.2.1 := by simp [L8, hlen_a]; omega
  have hl9 : L9.length = c.2.2.2 := by simp [L9, hlen_a]; omega
  have hlsm : (cellSmIdxs c).length = 2 ^ subtreeHeight - cellSum c := by
    unfold cellSmIdxs cellSum; simp [hlen_a]
  have hnd6789 := (List.nodup_append.1 hdisj5).1
  have hnd678 := (List.nodup_append.1 hnd6789).1
  have hnd67 := (List.nodup_append.1 hnd678).1
  have hd_sm := (List.nodup_append.1 hdisj5).2.2
  have hd_9 := (List.nodup_append.1 hnd6789).2.2
  have hd_8 := (List.nodup_append.1 hnd678).2.2
  have hd_7 := (List.nodup_append.1 hnd67).2.2
  have hs6 : (L6.map fun l0 => if l0 ∈ L6 then avgN φ 6 0
      else if l0 ∈ L7 then avgN φ 7 0 else if l0 ∈ L8 then avgN φ 8 0
      else if l0 ∈ L9 then avgN φ 9 0 else smAvg μ φ).sum = (c.1 : ℝ≥0∞) * avgN φ 6 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 6 0) (fun l hl => by simp [hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl6]
  have hs7 : (L7.map fun l0 => if l0 ∈ L6 then avgN φ 6 0
      else if l0 ∈ L7 then avgN φ 7 0 else if l0 ∈ L8 then avgN φ 8 0
      else if l0 ∈ L9 then avgN φ 9 0 else smAvg μ φ).sum = (c.2.1 : ℝ≥0∞) * avgN φ 7 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 7 0) (fun l hl => by
        have hnot6 : l ∉ L6 := fun h6 => hd_7 l h6 l hl rfl
        simp [hnot6, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl7]
  have hs8 : (L8.map fun l0 => if l0 ∈ L6 then avgN φ 6 0
      else if l0 ∈ L7 then avgN φ 7 0 else if l0 ∈ L8 then avgN φ 8 0
      else if l0 ∈ L9 then avgN φ 9 0 else smAvg μ φ).sum = (c.2.2.1 : ℝ≥0∞) * avgN φ 8 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 8 0) (fun l hl => by
        have hnot6 : l ∉ L6 := fun h6 => hd_8 l (List.mem_append_left L7 h6) l hl rfl
        have hnot7 : l ∉ L7 := fun h7 => hd_8 l (List.mem_append_right L6 h7) l hl rfl
        simp [hnot6, hnot7, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl8]
  have hs9 : (L9.map fun l0 => if l0 ∈ L6 then avgN φ 6 0
      else if l0 ∈ L7 then avgN φ 7 0 else if l0 ∈ L8 then avgN φ 8 0
      else if l0 ∈ L9 then avgN φ 9 0 else smAvg μ φ).sum = (c.2.2.2 : ℝ≥0∞) * avgN φ 9 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 9 0) (fun l hl => by
        have hnot6 : l ∉ L6 := fun h6 => hd_9 l (List.mem_append_left L8 (List.mem_append_left L7 h6)) l hl rfl
        have hnot7 : l ∉ L7 := fun h7 => hd_9 l (List.mem_append_left L8 (List.mem_append_right L6 h7)) l hl rfl
        have hnot8 : l ∉ L8 := fun h8 => hd_9 l (List.mem_append_right _ h8) l hl rfl
        simp [hnot6, hnot7, hnot8, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl9]
  have hssm : ((cellSmIdxs c).map fun l0 => if l0 ∈ L6 then avgN φ 6 0
      else if l0 ∈ L7 then avgN φ 7 0 else if l0 ∈ L8 then avgN φ 8 0
      else if l0 ∈ L9 then avgN φ 9 0 else smAvg μ φ).sum =
      ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvg μ φ := by
    rw [List.map_congr_left (g := fun _ => smAvg μ φ) (fun l hl => by
        have hnot6 : l ∉ L6 := fun h6 => hd_sm l (List.mem_append_left L9 (List.mem_append_left L8 (List.mem_append_left L7 h6))) l hl rfl
        have hnot7 : l ∉ L7 := fun h7 => hd_sm l (List.mem_append_left L9 (List.mem_append_left L8 (List.mem_append_right L6 h7))) l hl rfl
        have hnot8 : l ∉ L8 := fun h8 => hd_sm l (List.mem_append_left L9 (List.mem_append_right _ h8)) l hl rfl
        have hnot9 : l ∉ L9 := fun h9 => hd_sm l (List.mem_append_right _ h9) l hl rfl
        simp [hnot6, hnot7, hnot8, hnot9]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hlsm]
  rw [hs6, hs7, hs8, hs9, hssm]

/-- Jensen's inequality for `t ↦ 1 - (1 - t)^x` under any finite weighted average with weights summing to 1! -/
theorem one_sub_pow_jensen {β : Type} (s : Finset β) (w a : β → ℝ≥0∞)
    (hw : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, a i ≤ 1) (x : ℕ) :
    ∑ i ∈ s, w i * (1 - (1 - a i) ^ x) ≤ 1 - (1 - ∑ i ∈ s, w i * a i) ^ x := by
  have hsum_a_le1 : ∑ i ∈ s, w i * a i ≤ 1 := by
    calc ∑ i ∈ s, w i * a i ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi => mul_le_mul_right (ha i hi) _
      _ = 1 := by simp [hw]
  have hw_nt : ∀ i ∈ s, w i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (fun _ _ => bot_le) hi).trans hw.le)
  have ha_nt : ∀ i ∈ s, a i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top ENNReal.one_ne_top (ha i hi)
  have hconv : (1 - ∑ i ∈ s, w i * a i) ^ x ≤ ∑ i ∈ s, w i * (1 - a i) ^ x := by
    have hwR : ∑ i ∈ s, (w i).toReal = 1 := by
      rw [← ENNReal.toReal_sum hw_nt, hw, ENNReal.toReal_one]
    have hjen := (convexOn_pow x).map_sum_le (t := s) (w := fun i => (w i).toReal)
      (p := fun i => 1 - (a i).toReal) (fun _ _ => ENNReal.toReal_nonneg) hwR
      (fun i hi => sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha i hi)))
    simp only [smul_eq_mul] at hjen
    have hsum1a : ∑ i ∈ s, (w i).toReal * (1 - (a i).toReal) = 1 - ∑ i ∈ s, (w i).toReal * (a i).toReal := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwR]
    rw [hsum1a] at hjen
    have hLHS : 1 - ∑ i ∈ s, w i * a i = ENNReal.ofReal (1 - ∑ i ∈ s, (w i).toReal * (a i).toReal) := by
      rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw_nt i hi), ENNReal.ofReal_toReal (ha_nt i hi)]
    have hRHS : ∑ i ∈ s, w i * (1 - a i) ^ x = ENNReal.ofReal (∑ i ∈ s, (w i).toReal * (1 - (a i).toReal) ^ x) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg ENNReal.toReal_nonneg
        (pow_nonneg (sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha i hi))) x))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw_nt i hi),
        ENNReal.ofReal_pow (sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha i hi))),
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (ha_nt i hi)]
    rw [hLHS, hRHS, ← ENNReal.ofReal_pow (by
      have := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_a_le1)
      rw [ENNReal.toReal_sum (fun i hi => ENNReal.mul_ne_top (hw_nt i hi) (ha_nt i hi))] at this
      simp_rw [ENNReal.toReal_mul] at this; linarith)]
    exact ENNReal.ofReal_le_ofReal hjen
  have h1 : (∑ i ∈ s, w i * (1 - (1 - a i) ^ x)) + ∑ i ∈ s, w i * (1 - a i) ^ x = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ s, (w i * (1 - (1 - a i) ^ x) + w i * (1 - a i) ^ x)
        = ∑ i ∈ s, w i * ((1 - (1 - a i) ^ x) + (1 - a i) ^ x) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i _ => by
            rw [tsub_add_cancel_of_le (pow_le_one' tsub_le_self x)]
      _ = 1 := by simp [hw]
  have hnt : ∑ i ∈ s, w i * (1 - a i) ^ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_add_self).trans h1.le)
  have heq : ∑ i ∈ s, w i * (1 - (1 - a i) ^ x) = 1 - ∑ i ∈ s, w i * (1 - a i) ^ x :=
    ENNReal.eq_sub_of_add_eq hnt h1
  rw [heq]; exact tsub_le_tsub_left hconv 1

/-- Jensen's inequality for `1 - (1 - h d)^x` under `cellExpect μ c`! -/
theorem cellExpect_jensen_one_sub_pow (μ : ℝ≥0) (c : Cell) {h : Multiset View → ℝ≥0∞}
    (hh : ∀ d, h d ≤ 1) (x : ℕ) :
    cellExpect μ c (fun d => 1 - (1 - h d) ^ x) ≤ 1 - (1 - cellExpect μ c h) ^ x := by
  have havgN : ∀ {U : Type} [Fintype U] [Nonempty U] (g : Multiset U → ℝ≥0∞), (∀ X, g X ≤ 1) →
      ∀ n X, avgN (fun Y => 1 - (1 - g Y) ^ x) n X ≤ 1 - (1 - avgN g n X) ^ x := by
    intro U _ _ g hg n
    induction n with
    | zero => intro X; exact le_rfl
    | succ n ih =>
        intro X
        simp only [avgN]
        have hstep := freshAvg_mono (Finset.univ : Finset U) fun u _ => ih (X + {u})
        refine hstep.trans ?_
        unfold freshAvg
        have hw1 : ∑ _u : U, ((Finset.univ : Finset U).card : ℝ≥0∞)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (by exact_mod_cast Finset.univ_nonempty.card_pos.ne')
            (ENNReal.natCast_ne_top _)]
        have hj := one_sub_pow_jensen (Finset.univ : Finset U) (fun _ => ((Finset.univ : Finset U).card : ℝ≥0∞)⁻¹)
          (fun u => avgN g n (X + {u})) hw1
          (fun u _ => (avgN_mono hg n _).trans (le_of_eq (avgN_const 1 n _))) x
        simpa only [Finset.mul_sum] using hj
  have hsm : ∀ (ls : List Idx) (d : Multiset View),
      avgListSm μ (fun e => 1 - (1 - h e) ^ x) ls d ≤ 1 - (1 - avgListSm μ h ls d) ^ x := by
    intro ls
    induction ls with
    | nil => intro d; exact le_rfl
    | cons l ls ih =>
        intro d
        simp only [avgListSm]
        have h1 : ∑ n ∈ Finset.range 6, pCond μ n * avgN (fun Xs => avgListSm μ (fun e => 1 - (1 - h e) ^ x) ls (d + Xs.map (l, ·))) n 0 ≤
            ∑ n ∈ Finset.range 6, pCond μ n * (1 - (1 - avgN (fun Xs => avgListSm μ h ls (d + Xs.map (l, ·))) n 0) ^ x) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_right
            ((avgN_mono (fun Xs => ih _) n 0).trans (havgN (fun Xs => avgListSm μ h ls (d + Xs.map (l, ·)))
              (fun Xs => (avgListSm_mono μ hh ls _).trans (le_of_eq (avgListSm_const μ 1 ls _))) n 0)) _
        refine h1.trans (one_sub_pow_jensen (Finset.range 6) (pCond μ) _ (sum_pCond μ) (fun n _ => ?_) x)
        exact (avgN_mono (fun Xs => (avgListSm_mono μ hh ls _).trans (le_of_eq (avgListSm_const μ 1 ls _))) n 0).trans
          (le_of_eq (avgN_const 1 n 0))
  have hfix : ∀ (ps : List (Idx × ℕ)) (g : Multiset View → ℝ≥0∞), (∀ e, g e ≤ 1) →
      ∀ d, avgListFixed (fun e => 1 - (1 - g e) ^ x) ps d ≤ 1 - (1 - avgListFixed g ps d) ^ x := by
    intro ps
    induction ps with
    | nil => intro _ _ _; exact le_rfl
    | cons p ps ih =>
        intro g hg d
        rcases p with ⟨l, n⟩
        simp only [avgListFixed]
        exact (avgN_mono (fun Xs => ih g hg _) n 0).trans (havgN _
          (fun Xs => (avgListFixed_mono hg ps _).trans (le_of_eq (avgListFixed_const 1 ps _))) n 0)
  unfold cellExpect
  exact (avgListFixed_mono (fun d => hsm (cellSmIdxs c) d) _ 0).trans
    (hfix (cellFixedPairs c) (fun d => avgListSm μ h (cellSmIdxs c) d)
      (fun d => (avgListSm_mono μ hh _ d).trans (le_of_eq (avgListSm_const μ 1 _ d))) 0)

end CellDecomp

/-! ### Section 2: Closed-form exponential and 3-line linear lower bounds on `bellmanDelta` -/

section BellmanLowerBounds

variable [Params]

theorem budget_zero_lt_pow_of_lt {r : ℕ} (hr : 1 ≤ r) (hrx : (r : ℝ) < spaceReal)
    {P : ℝ≥0∞} (hP : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal)) :
    budget 0 r < (1 - P) ^ r := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp1 : (1 : ℝ) < spaceReal := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1s : (0 : ℝ) < 1 - 1 / spaceReal := by rw [sub_pos, div_lt_one hsp]; exact hsp1
  have hbern : 1 - (r : ℝ) / spaceReal ≤ (1 - 1 / spaceReal) ^ r := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / spaceReal) by
      have : 1 / spaceReal ≤ 1 := (div_le_one hsp).2 hsp1.le; linarith) r
    simpa [sub_eq_add_neg, div_eq_mul_inv, mul_comm] using h
  have hP_lt_real : P.toReal < (2 - 1 / spaceReal) / spaceReal := by
    have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP.trans ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal hP_nt] at hP
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      have : 1 / spaceReal < 1 := (div_lt_one hsp).2 hsp1
      exact div_pos (by linarith) hsp)).1 hP
  have hP1 : P < 1 := lt_of_lt_of_le hP (by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one hsp]; unfold spaceReal
    have : (2 : ℝ) ≤ (2 : ℝ) ^ digestBits := by
      have h2 : 2 ≤ 2 ^ digestBits := by rw [digestBits_eq]; norm_num
      exact_mod_cast h2
    have hpos_inv : 0 ≤ 1 / ((2 : ℝ) ^ digestBits) := by positivity
    linarith)
  have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP1.trans ENNReal.one_lt_top)
  have h1P : (1 : ℝ≥0∞) - P = ENNReal.ofReal (1 - P.toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hP_nt]
  have h1P_pos : 0 < 1 - P.toReal := by
    have hP1' : P < ENNReal.ofReal 1 := by simpa using hP1
    have := ENNReal.toReal_lt_of_lt_ofReal hP1'
    linarith
  have hsq_lt : (1 - 1 / spaceReal) ^ 2 < 1 - P.toReal := by
    have heq : (1 - 1 / spaceReal) ^ 2 = 1 - (2 - 1 / spaceReal) / spaceReal := by field_simp [hsp.ne']; ring
    linarith
  have hbud : budget 0 r ≤ ENNReal.ofReal (((1 - 1 / spaceReal) ^ 2) ^ r) := by
    unfold budget
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_zero, sub_zero, show (spaceReal - r) / spaceReal = 1 - (r : ℝ) / spaceReal by field_simp [hsp.ne']]
    calc (1 - (r : ℝ) / spaceReal) * (1 - 1 / spaceReal) ^ r
        ≤ (1 - 1 / spaceReal) ^ r * (1 - 1 / spaceReal) ^ r :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg h1s.le r)
      _ = ((1 - 1 / spaceReal) ^ 2) ^ r := by rw [← mul_pow, sq]
  refine lt_of_le_of_lt hbud ?_
  rw [h1P, ← ENNReal.ofReal_pow h1P_pos.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos h1P_pos r)).2
    (pow_lt_pow_left₀ hsq_lt (sq_nonneg _) (by omega))

theorem digestSurplus_ge_linear {x r : ℕ} (hr : 1 ≤ r) (hrx : r < x) (hx : (x : ℝ) < spaceReal)
    {B_min P : ℝ≥0∞} (hB_le : B_min ≤ budget 0 x)
    (hP : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal)) :
    B_min * (2 * ν - P) ≤ digestSurplus r P := by
  have hr_lt : (r : ℝ) < spaceReal := lt_of_lt_of_le (by exact_mod_cast hrx) hx.le
  have hlt := budget_zero_lt_pow_of_lt hr hr_lt hP
  unfold digestSurplus
  rw [ite_eq_right (not_le.2 hlt)]
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp1 : (1 : ℝ) < spaceReal := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by rw [sub_nonneg, div_le_one hsp]; exact hsp1.le
  have hbr_ge_bx : budget 0 x ≤ budget 0 r := by
    have hstep : ∀ a b : ℕ, a ≤ b → (b : ℝ) < spaceReal → budget 0 b ≤ budget 0 a := by
      intro a b hab hb
      induction hab with
      | refl => exact le_rfl
      | @step k hle ih =>
          have hk1 : ((0 : ℕ) + k + 1 : ℝ) ≤ spaceReal := by
            simp only [Nat.cast_zero, zero_add]; exact_mod_cast hb.le
          exact (budget_succ_le 0 k hk1).trans (ih (by push_cast at hb; linarith))
    exact hstep r x (Nat.le_of_lt hrx) hx
  have hB_le_r : B_min ≤ budget 0 r := hB_le.trans hbr_ge_bx
  have hbr_nt : budget 0 r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (budget_le_one 0 r (by simpa using hr_lt))
  have hP1 : P ≤ 1 := le_of_lt (lt_of_lt_of_le hP (by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one hsp]; unfold spaceReal
    have h2 : 2 ≤ 2 ^ digestBits := by rw [digestBits_eq]; norm_num
    have : (2 : ℝ) ≤ (2 : ℝ) ^ digestBits := by exact_mod_cast h2
    have hinv : 0 ≤ 1 / ((2 : ℝ) ^ digestBits) := by positivity
    linarith))
  have hP_nt : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  -- Show `budget 0 r * (2 * ν) ≤ budget 0 r - budget 0 (r + 1)`
  have hdiff : budget 0 r * (2 * ν) + budget 0 (r + 1) ≤ budget 0 r := by
    have h2nu : (2 : ℝ≥0∞) * ν = ENNReal.ofReal (2 / spaceReal) := by
      rw [nu_eq_one_div_space, mul_one_div, ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_ofNat]
      congr 1; unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2nu]; unfold budget
    have hr1_lt : ((r + 1 : ℕ) : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hrx) hx
    have hnn1 : 0 ≤ (spaceReal - (0 : ℕ) - r) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ r := by
      rw [Nat.cast_zero, sub_zero]; exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s r)
    have hnn2 : 0 ≤ (spaceReal - (0 : ℕ) - (r + 1 : ℕ)) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ (r + 1) := by
      rw [Nat.cast_zero, sub_zero]; exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s (r + 1))
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_add (mul_nonneg hnn1 (by positivity)) hnn2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_zero, sub_zero, pow_succ]
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hident : (spaceReal - r) / spaceReal * (1 - 1 / spaceReal) ^ r -
        ((spaceReal - r) / spaceReal * (1 - 1 / spaceReal) ^ r * (2 / spaceReal) +
         (spaceReal - (r + 1 : ℕ)) / spaceReal * ((1 - 1 / spaceReal) ^ r * (1 - 1 / spaceReal))) =
        (1 - 1 / spaceReal) ^ r * ((r : ℝ) - 1) / spaceReal ^ 2 := by
      push_cast; field_simp [hsp.ne']; ring
    have hpos_rhs : 0 ≤ (1 - 1 / spaceReal) ^ r * ((r : ℝ) - 1) / spaceReal ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg h1s r) (by linarith)) (sq_nonneg _)
    linarith
  have h1 : budget 0 r * (2 * ν - P) ≤ (1 - P) * budget 0 r - budget 0 (r + 1) := by
    by_cases h2P : 2 * ν ≤ P
    · rw [tsub_eq_zero_of_le h2P, mul_zero]; exact bot_le
    · have hPle : P ≤ 2 * ν := le_of_not_ge h2P
      have hbrP_nt : budget 0 r * P ≠ ⊤ := ENNReal.mul_ne_top hbr_nt hP_nt
      have h1P_eq : (1 - P) * budget 0 r + budget 0 r * P = budget 0 r := by
        calc (1 - P) * budget 0 r + budget 0 r * P = ((1 - P) + P) * budget 0 r := by ring
          _ = budget 0 r := by rw [tsub_add_cancel_of_le hP1, one_mul]
      have hbr1_nt : budget 0 (r + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (budget_le_one 0 (r + 1) (by
          have hr1_lt : ((r + 1 : ℕ) : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hrx) hx
          simpa using hr1_lt))
      refine ENNReal.le_sub_of_add_le_right hbr1_nt ?_
      rw [← ENNReal.add_le_add_iff_right hbrP_nt, h1P_eq]
      calc budget 0 r * (2 * ν - P) + budget 0 (r + 1) + budget 0 r * P
          = budget 0 r * ((2 * ν - P) + P) + budget 0 (r + 1) := by ring
        _ = budget 0 r * (2 * ν) + budget 0 (r + 1) := by rw [tsub_add_cancel_of_le hPle]
        _ ≤ budget 0 r := hdiff
  exact (mul_le_mul_left hB_le_r _).trans h1

/-- Exact 12-line exponential lower bound on `bellmanDelta` (starting at `r = 1` where `digestSurplus` turns on):
if `M0 ≤ deltaCap B_min`, `r_eff * B_min ≤ s_cap`, `r_eff ≤ 1`,
`P < (2 - 1/spaceReal)/spaceReal`, `P + r_eff * ν ≤ 2 * ν`,
and `(B_min + M0) * P + M0 * C ≤ B_min * (2 * ν)`, then for all `1 ≤ r ≤ x`:
`M0 * (1 - (1 - (r_eff * B_min * ν) / M0)^(r - 1)) ≤ bellmanDelta s_cap B_min r P C`. -/
theorem bellmanDelta_ge_exp {x : ℕ} {s_cap B_min P C M0 r_eff : ℝ≥0∞}
    (hx : (x : ℝ) < spaceReal)
    (hB_le : B_min ≤ budget 0 x)
    (hM0_pos : 0 < M0) (hM0_nt : M0 ≠ ⊤)
    (hM0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M0 ≤ B_min)
    (hr_cap : r_eff * B_min ≤ s_cap) (hr1 : r_eff ≤ 1)
    (hP_lt : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal))
    (hP_le : P + r_eff * ν ≤ 2 * ν)
    (hZ_le : (B_min + M0) * P + M0 * C ≤ B_min * (2 * ν))
    (hPC1 : P + C ≤ 1)
    (hα1 : (r_eff * B_min * ν) / M0 ≤ 1) :
    ∀ r, 1 ≤ r → r ≤ x →
      M0 * (1 - (1 - (r_eff * B_min * ν) / M0) ^ (r - 1)) ≤ bellmanDelta s_cap B_min r P C := by
  set α := (r_eff * B_min * ν) / M0 with hα
  have hMα : M0 * α = r_eff * B_min * ν := by
    rw [hα, ENNReal.mul_div_cancel hM0_pos.ne' hM0_nt]
  have hMα_le_s : M0 * α ≤ s_cap * ν := by rw [hMα]; exact mul_le_mul_left hr_cap ν
  have hMα_le_B : M0 * α ≤ B_min * ν := by
    rw [hMα]; exact mul_le_mul_left (mul_le_of_le_one_left' hr1) ν
  have hP_le_2nu : P ≤ 2 * ν := le_self_add.trans hP_le
  have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP_lt.trans ENNReal.ofReal_lt_top)
  have hMα_le_S : M0 * α ≤ B_min * (2 * ν - P) := by
    rw [hMα]
    have hr_le : r_eff * ν ≤ 2 * ν - P := ENNReal.le_sub_of_add_le_left hP_nt hP_le
    calc r_eff * B_min * ν = B_min * (r_eff * ν) := by ring
      _ ≤ B_min * (2 * ν - P) := mul_le_mul_right hr_le _
  have hPC_M0 : (P + C) * M0 ≤ B_min * (2 * ν - P) := by
    have hB_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hB_le.trans (budget_le_one 0 x (by simpa using hx)))
    rw [ENNReal.mul_sub (fun _ _ => hB_nt)]
    refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top hB_nt hP_nt) ?_
    calc (P + C) * M0 + B_min * P = (B_min + M0) * P + M0 * C := by ring
      _ ≤ B_min * (2 * ν) := hZ_le
  -- Key 4-line linear recurrence helper: if `M0 * α ≤ A` and `q * M0 ≤ A` (with `q ≤ 1`),
  -- then `g (k + 1) ≤ A + (1 - q) * g k` where `g k = M0 * (1 - (1 - α)^k)`!
  have hrec : ∀ (A q : ℝ≥0∞) (hq : q ≤ 1) (k : ℕ),
      M0 * α ≤ A → q * M0 ≤ A →
      M0 * (1 - (1 - α) ^ (k + 1)) ≤ A + (1 - q) * (M0 * (1 - (1 - α) ^ k)) := by
    intro A q hq k hA1 hA2
    set u := (1 - α) ^ k with hu
    have hu1 : u ≤ 1 := pow_le_one' tsub_le_self k
    have hu_nt : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu1
    have hstep_g : 1 - (1 - α) ^ (k + 1) = (1 - u) + α * u := by
      rw [pow_succ', ← hu]
      exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self hu1)) (by
        calc (1 - u) + α * u + (1 - α) * u = (1 - u) + (α + (1 - α)) * u := by ring
          _ = (1 - u) + u := by rw [add_tsub_cancel_of_le hα1, one_mul]
          _ = 1 := tsub_add_cancel_of_le hu1)).symm
    calc M0 * (1 - (1 - α) ^ (k + 1))
        = M0 * (1 - u) + (M0 * α) * u := by rw [hstep_g, mul_add]; ring
      _ = ((1 - q) + q) * (M0 * (1 - u)) + (M0 * α) * u := by rw [tsub_add_cancel_of_le hq, one_mul]
      _ = (q * M0) * (1 - u) + (M0 * α) * u + (1 - q) * (M0 * (1 - u)) := by ring
      _ ≤ A * (1 - u) + A * u + (1 - q) * (M0 * (1 - u)) :=
          add_le_add (add_le_add (mul_le_mul_left hA2 _) (mul_le_mul_left hA1 _)) le_rfl
      _ = A * ((1 - u) + u) + (1 - q) * (M0 * (1 - u)) := by ring
      _ = A + (1 - q) * (M0 * (1 - u)) := by rw [tsub_add_cancel_of_le hu1, mul_one]
  intro r hr1' hrx
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp [bellmanDelta]
      · have hr_ge1 : 1 ≤ r := by omega
        have hih := ih hr_ge1 (by omega)
        have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [hsub]
        simp only [bellmanDelta]
        refine le_min ?_ (le_min ?_ ?_)
        · -- Branch 1 (cap): `g(k+1) ≤ g(k) + M0*α ≤ prev + s_cap*ν`
          have h1 := hrec (s_cap * ν) 0 bot_le (r - 1) hMα_le_s (by simp)
          simp only [tsub_zero, one_mul] at h1
          exact h1.trans (by rw [add_comm]; exact add_le_add hih le_rfl)
        · -- Branch 2 (WOTS): `g(k+1) ≤ B_min*ν + (1 - 1261*ν)*g(k)`
          have h2 := hrec (B_min * ν) (((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν)
            neighborBound_succ_mul_nu_le_one (r - 1) hMα_le_B
            (by calc ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν * M0 = ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M0 * ν := by ring
                  _ ≤ B_min * ν := mul_le_mul_left hM0_cap ν)
          exact h2.trans (add_le_add le_rfl (mul_le_mul_right hih _))
        · -- Branch 3 (digest): `g(k+1) ≤ digestSurplus r P + (1 - (P+C))*g(k)`
          have hS := digestSurplus_ge_linear hr_ge1 (by omega : r < x) hx hB_le hP_lt
          have h3 := hrec (B_min * (2 * ν - P)) (P + C) hPC1 (r - 1) hMα_le_S hPC_M0
          exact h3.trans (add_le_add hS (mul_le_mul_right hih _))

end BellmanLowerBounds

/-! ### Section 3: Exact Poisson Cell Decomposition (`poisIID_cell_decomp`, `poisIID_sum_marks`) -/

section PoisCellDecomp

attribute [local instance] Classical.propDecidable

variable [Params]

/-- Index-symmetry of a view functional: invariant under relabeling subtree indices by a permutation. -/
def IndexSymm (f : Multiset View → ℝ≥0∞) : Prop :=
  ∀ (σ : Equiv.Perm Idx) (d : Multiset View), f (d.map fun v => (σ v.1, v.2)) = f d

theorem marksAt_map_perm (σ : Equiv.Perm Idx) (l : Idx) (d : Multiset View) :
    marksAt l (d.map fun v => (σ v.1, v.2)) = marksAt (σ.symm l) d := by
  induction d using Multiset.induction_on with
  | empty => simp [marksAt]
  | cons v d ih =>
      unfold marksAt at ih ⊢
      simp only [Multiset.map_cons, Multiset.filter_cons]
      by_cases h : σ v.1 = l
      · have h' : v.1 = σ.symm l := by rw [← h, Equiv.symm_apply_apply]
        simp [h, h', ih]
      · have h' : v.1 ≠ σ.symm l := fun he => h (by rw [he, Equiv.apply_symm_apply])
        simp [h, h', ih]

theorem price_indexSymm : IndexSymm price := by
  intro σ d
  rw [price_decomp, price_decomp]
  simp_rw [marksAt_map_perm]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl

theorem priceNear_indexSymm : IndexSymm priceNear := by
  intro σ d
  unfold priceNear
  rw [priceNearU_decomp, priceNearU_decomp]
  simp_rw [marksAt_map_perm]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl

theorem indexSymm_of_price_pair (F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) :
    IndexSymm (fun d => F (price d) (priceNear d)) := fun σ d => by
  dsimp only; rw [price_indexSymm σ d, priceNear_indexSymm σ d]

theorem indexSymm_const (c : ℝ≥0∞) : IndexSymm (fun _ => c) := fun _ _ => rfl

theorem avgL_map_perm (f : Multiset View → ℝ≥0∞) (σ : Equiv.Perm Idx) :
    ∀ (L : List Idx) (d : Multiset View),
      avgL (fun e => f (e.map fun v => (σ v.1, v.2))) L d =
        avgL f (L.map σ) (d.map fun v => (σ v.1, v.2))
  | [], _ => rfl
  | l :: L, d => by
      simp only [List.map_cons, avgL]
      congr 1; funext m
      have h := avgL_map_perm f σ L (d + {(l, m)})
      simpa [Multiset.map_add, Multiset.map_singleton] using h

theorem avgMs_map_perm {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f) (σ : Equiv.Perm Idx)
    (e : Multiset Idx) : avgMs f (e.map σ) = avgMs f e := by
  induction e using Quot.inductionOn with
  | _ L =>
      change avgL f (L.map σ) 0 = avgL f L 0
      have h := avgL_map_perm f σ L 0
      simp only [Multiset.map_zero] at h
      rw [← h]
      have hfn : (fun e : Multiset View => f (e.map fun v => (σ v.1, v.2))) = f :=
        funext (hf σ)
      rw [hfn]

theorem count_msOfList_nodup {ι : Type} [DecidableEq ι] (k : ι → ℕ) :
    ∀ (ls : List ι), ls.Nodup → ∀ l, Multiset.count l (msOfList ls k) = if l ∈ ls then k l else 0
  | [], _, _ => by simp [msOfList]
  | a :: ls, hnd, l => by
      have ha_not : a ∉ ls := (List.nodup_cons.1 hnd).1
      have hls_nd : ls.Nodup := (List.nodup_cons.1 hnd).2
      simp only [msOfList, Multiset.count_add, Multiset.count_replicate,
        count_msOfList_nodup k ls hls_nd l, List.mem_cons]
      by_cases hla : l = a
      · subst hla; simp [ha_not]
      · have hne : a ≠ l := Ne.symm hla
        simp [hla, hne]

theorem msOf_comp_perm (σ : Equiv.Perm Idx) (k : Idx → ℕ) :
    msOf (k ∘ σ) = (msOf k).map σ.symm := by
  ext l
  have hnd : (Finset.univ : Finset Idx).toList.Nodup := Finset.nodup_toList _
  unfold msOf
  rw [count_msOfList_nodup (k ∘ σ) _ hnd l, ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ l))]
  rw [Multiset.count_map]
  have hfilt : (msOfList (Finset.univ : Finset Idx).toList k).filter (fun a => l = σ.symm a) =
      (msOfList (Finset.univ : Finset Idx).toList k).filter (fun a => σ l = a) := by
    congr 1; funext a; exact propext ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [← h, Equiv.symm_apply_apply]⟩
  rw [hfilt, ← Multiset.count_eq_card_filter_eq, count_msOfList_nodup k _ hnd (σ l),
    ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ (σ l)))]
  rfl

theorem avgK_perm {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f) (σ : Equiv.Perm Idx) (k : Idx → ℕ) :
    avgK f (k ∘ σ) = avgK f k := by
  unfold avgK
  rw [msOf_comp_perm, avgMs_map_perm hf]

theorem poisList_append {ι : Type} [DecidableEq ι] (a : ℝ≥0) :
    ∀ (A B : List ι) (G : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a (A ++ B) G k = poisList a B (poisList a A G) k
  | [], _, _, _ => rfl
  | x :: A, B, G, k => by
      simp only [List.cons_append, poisList]
      exact poisList_append a A B (pois a x G) k

theorem poisList_comp_perm (μ : ℝ≥0) (σ : Equiv.Perm Idx) :
    ∀ (ls : List Idx) (G : (Idx → ℕ) → ℝ≥0∞) (k : Idx → ℕ),
      poisList μ ls (fun x => G (x ∘ σ)) k = poisList μ (ls.map σ.symm) G (k ∘ σ)
  | [], _, _ => rfl
  | l :: ls, G, k => by
      simp only [List.map_cons, poisList]
      have h1 : pois μ l (fun x => G (x ∘ σ)) = fun x => pois μ (σ.symm l) G (x ∘ σ) := by
        funext x; unfold pois
        refine tsum_congr fun n => ?_
        dsimp only; congr 2; funext j
        simp only [Function.comp_apply, Pi.add_apply]
        by_cases hj : σ j = l
        · have hj' : j = σ.symm l := by rw [← hj, Equiv.symm_apply_apply]
          rw [hj, hj', Pi.single_eq_same, Pi.single_eq_same]
        · have hj' : j ≠ σ.symm l := fun h => hj (by rw [h, Equiv.apply_symm_apply])
          rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
      rw [h1]
      exact poisList_comp_perm μ σ ls (pois μ (σ.symm l) G) k

theorem poisIID_comp_perm (μ : ℝ≥0) (σ : Equiv.Perm Idx) (G : (Idx → ℕ) → ℝ≥0∞) :
    poisIID μ (fun k => G (k ∘ σ)) 0 = poisIID μ G 0 := by
  unfold poisIID
  rw [poisList_comp_perm μ σ]
  have hperm : ((Finset.univ : Finset Idx).toList.map σ.symm).Perm (Finset.univ : Finset Idx).toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map σ.symm.injective) (Finset.nodup_toList _)).2 ?_
    intro l; simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ l, Equiv.symm_apply_apply σ l⟩
  rw [poisList_perm μ hperm G]
  rfl

theorem poisList_add {ι : Type} [DecidableEq ι] (a : ℝ≥0) :
    ∀ (ls : List ι) (F G : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a ls (fun x => F x + G x) k = poisList a ls F k + poisList a ls G k
  | [], _, _, _ => rfl
  | l :: ls, F, G, k => by
      simp only [poisList]
      have h1 : pois a l (fun x => F x + G x) = fun x => pois a l F x + pois a l G x := by
        funext x; unfold pois; simp_rw [mul_add]; exact tsum_add
      rw [h1, poisList_add a ls]

theorem poisList_const_mul {ι : Type} [DecidableEq ι] (a : ℝ≥0) (c : ℝ≥0∞) :
    ∀ (ls : List ι) (F : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a ls (fun x => c * F x) k = c * poisList a ls F k
  | [], _, _ => rfl
  | l :: ls, F, k => by
      simp only [poisList]
      have h1 : pois a l (fun x => c * F x) = fun x => c * pois a l F x := by
        funext x; unfold pois; rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => by ring
      rw [h1, poisList_const_mul a c ls]

theorem poisList_const {ι : Type} [DecidableEq ι] (a : ℝ≥0) (c : ℝ≥0∞) :
    ∀ (ls : List ι) (k : ι → ℕ), poisList a ls (fun _ => c) k = c
  | [], _ => rfl
  | l :: ls, k => by
      simp only [poisList]
      have h1 : pois a l (fun _ => c) = fun _ => c := by
        funext x; unfold pois; rw [ENNReal.tsum_mul_right, poisW_tsum, one_mul]
      rw [h1, poisList_const a c ls]

theorem poisList_mono {ι : Type} [DecidableEq ι] (a : ℝ≥0) {F G : (ι → ℕ) → ℝ≥0∞}
    (h : ∀ x, F x ≤ G x) :
    ∀ (ls : List ι) (k : ι → ℕ), poisList a ls F k ≤ poisList a ls G k
  | [], k => h k
  | _l :: ls, k => poisList_mono a (fun _ => tsum_le_tsum fun _ => mul_le_mul_right (h _) _) ls k

theorem poisIID_finset_sum {β : Type} (μ : ℝ≥0) (s : Finset β) (F : β → (Idx → ℕ) → ℝ≥0∞) :
    poisIID μ (fun k => ∑ b ∈ s, F b k) 0 = ∑ b ∈ s, poisIID μ (F b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 _ 0
  | insert b s hb ih =>
      have h1 : (fun k => ∑ b' ∈ insert b s, F b' k) = fun k => F b k + ∑ b' ∈ s, F b' k :=
        funext fun k => Finset.sum_insert hb
      rw [h1]; unfold poisIID at ih ⊢; rw [poisList_add, ih, Finset.sum_insert hb]

/-- Predicate that count vector `k` places its `6, 7, 8, 9` indices on the exact sets `S6, S7, S8, S9`. -/
def isFixedCell (S6 S7 S8 S9 : Finset Idx) (k : Idx → ℕ) : Prop :=
  (∀ l ∈ S6, k l = 6) ∧ (∀ l ∈ S7, k l = 7) ∧ (∀ l ∈ S8, k l = 8) ∧ (∀ l ∈ S9, k l = 9) ∧
  (∀ l, l ∉ S6 → l ∉ S7 → l ∉ S8 → l ∉ S9 → k l ≤ 5)

/-- The finite set of all disjoint `(S6, S7, S8, S9)` placements for cell `c`. -/
noncomputable def cellTuples (c : Cell) :
    Finset (Finset Idx × Finset Idx × Finset Idx × Finset Idx) :=
  ((Finset.univ : Finset Idx).powersetCard c.1).biUnion fun S6 =>
    (((Finset.univ : Finset Idx) \ S6).powersetCard c.2.1).biUnion fun S7 =>
      ((((Finset.univ : Finset Idx) \ S6) \ S7).powersetCard c.2.2.1).biUnion fun S8 =>
        (((((Finset.univ : Finset Idx) \ S6) \ S7) \ S8).powersetCard c.2.2.2).map
          ⟨fun S9 => (S6, S7, S8, S9), fun _ _ h => by injection h with _ h; injection h with _ h; injection h⟩

theorem card_cellTuples (c : Cell) : (cellTuples c).card = cellCount (2 ^ subtreeHeight) c := by
  unfold cellTuples cellCount
  have hM : (Finset.univ : Finset Idx).card = 2 ^ subtreeHeight := by simp [Idx]
  rw [Finset.card_biUnion]
  · calc ∑ S6 ∈ Finset.powersetCard c.1 (Finset.univ : Finset Idx),
          ((((Finset.univ : Finset Idx) \ S6).powersetCard c.2.1).biUnion fun S7 =>
            ((((Finset.univ : Finset Idx) \ S6) \ S7).powersetCard c.2.2.1).biUnion fun S8 =>
              (((((Finset.univ : Finset Idx) \ S6) \ S7) \ S8).powersetCard c.2.2.2).map
                ⟨fun S9 => (S6, S7, S8, S9), _⟩).card
        = ∑ _S6 ∈ Finset.powersetCard c.1 (Finset.univ : Finset Idx),
            Nat.choose (2 ^ subtreeHeight - c.1) c.2.1 *
              Nat.choose (2 ^ subtreeHeight - c.1 - c.2.1) c.2.2.1 *
              Nat.choose (2 ^ subtreeHeight - c.1 - c.2.1 - c.2.2.1) c.2.2.2 := by
          refine Finset.sum_congr rfl fun S6 hS6 => ?_
          have hcard6 : S6.card = c.1 := (Finset.mem_powersetCard.1 hS6).2
          have hsub6 : S6 ⊆ Finset.univ := Finset.subset_univ _
          have hc6 : ((Finset.univ : Finset Idx) \ S6).card = 2 ^ subtreeHeight - c.1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub6, hM, hcard6]
          rw [Finset.card_biUnion]
          · calc _ = ∑ _S7 ∈ ((Finset.univ : Finset Idx) \ S6).powersetCard c.2.1,
                  Nat.choose (2 ^ subtreeHeight - c.1 - c.2.1) c.2.2.1 *
                    Nat.choose (2 ^ subtreeHeight - c.1 - c.2.1 - c.2.2.1) c.2.2.2 := by
                  refine Finset.sum_congr rfl fun S7 hS7 => ?_
                  have hcard7 : S7.card = c.2.1 := (Finset.mem_powersetCard.1 hS7).2
                  have hsub7 : S7 ⊆ Finset.univ \ S6 := (Finset.mem_powersetCard.1 hS7).1
                  have hc7 : (((Finset.univ : Finset Idx) \ S6) \ S7).card = 2 ^ subtreeHeight - c.1 - c.2.1 := by
                    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub7, hc6, hcard7]
                  rw [Finset.card_biUnion]
                  · calc _ = ∑ _S8 ∈ (((Finset.univ : Finset Idx) \ S6) \ S7).powersetCard c.2.2.1,
                          Nat.choose (2 ^ subtreeHeight - c.1 - c.2.1 - c.2.2.1) c.2.2.2 := by
                          refine Finset.sum_congr rfl fun S8 hS8 => ?_
                          have hcard8 : S8.card = c.2.2.1 := (Finset.mem_powersetCard.1 hS8).2
                          have hsub8 : S8 ⊆ (Finset.univ \ S6) \ S7 := (Finset.mem_powersetCard.1 hS8).1
                          rw [Finset.card_map, Finset.card_powersetCard, Finset.card_sdiff,
                            Finset.inter_eq_left.2 hsub8, hc7, hcard8]
                      _ = _ := by
                          rw [Finset.sum_const, Finset.card_powersetCard, hc7, smul_eq_mul]
                  · intro S8₁ _ S8₂ _ hne
                    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
                    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
                    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
                    exact hne (by injection h2 with _ h2; injection h2 with _ h2; injection h2 with h3 _; exact h3.symm)
              _ = _ := by
                  rw [Finset.sum_const, Finset.card_powersetCard, hc6, smul_eq_mul]; ring
          · intro S7₁ _ S7₂ _ hne
            refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
            simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
            obtain ⟨_, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, h2⟩ := hx2
            exact hne (by injection h2 with _ h2; injection h2 with h3 _; exact h3.symm)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powersetCard, hM, smul_eq_mul]; ring
  · intro S6₁ _ S6₂ _ hne
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, _, _, h2⟩ := hx2
    exact hne (by injection h2 with h3 _; exact h3.symm)

/-- Every `k` in `isCell c` matches a unique tuple in `cellTuples c`. -/
theorem isCell_indicator_eq_sum (c : Cell) (k : Idx → ℕ) (v : ℝ≥0∞) :
    (if isCell c k then v else 0) =
      ∑ t ∈ cellTuples c, if isFixedCell t.1 t.2.1 t.2.2.1 t.2.2.2 k then v else 0 := by
  classical
  have hmem_tuple : ∀ t ∈ cellTuples c,
      t.1.card = c.1 ∧ t.2.1.card = c.2.1 ∧ t.2.2.1.card = c.2.2.1 ∧ t.2.2.2.card = c.2.2.2 ∧
      Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2.1 ∧ Disjoint t.1 t.2.2.2 ∧
      Disjoint t.2.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.2 ∧ Disjoint t.2.2.1 t.2.2.2 := by
    intro ⟨S6, S7, S8, S9⟩ ht
    unfold cellTuples at ht
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_powersetCard, Prod.mk.injEq] at ht
    obtain ⟨S6', ⟨_, h6⟩, S7', ⟨h7s, h7⟩, S8', ⟨h8s, h8⟩, S9', ⟨h9s, h9⟩, rfl, rfl, rfl, rfl⟩ := ht
    refine ⟨h6, h7, h8, h9, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.2 fun l hl6 hl7 => (Finset.mem_sdiff.1 (h7s hl7)).2 hl6
    · exact Finset.disjoint_left.2 fun l hl6 hl8 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h8s hl8)).1).2 hl6
    · exact Finset.disjoint_left.2 fun l hl6 hl9 =>
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).1).2 hl6
    · exact Finset.disjoint_left.2 fun l hl7 hl8 => (Finset.mem_sdiff.1 (h8s hl8)).2 hl7
    · exact Finset.disjoint_left.2 fun l hl7 hl9 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).2 hl7
    · exact Finset.disjoint_left.2 fun l hl8 hl9 => (Finset.mem_sdiff.1 (h9s hl9)).2 hl8
  by_cases hc : isCell c k
  · rw [ite_eq_left hc]
    set t0 : Finset Idx × Finset Idx × Finset Idx × Finset Idx :=
      (Finset.univ.filter (k · = 6), Finset.univ.filter (k · = 7),
       Finset.univ.filter (k · = 8), Finset.univ.filter (k · = 9))
    have ht0_mem : t0 ∈ cellTuples c := by
      unfold cellTuples
      simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_powersetCard]
      refine ⟨t0.1, ⟨Finset.subset_univ _, hc.1⟩, t0.2.1, ⟨?_, hc.2.1⟩,
        t0.2.2.1, ⟨?_, hc.2.2.1⟩, t0.2.2.2, ⟨?_, hc.2.2.2.1⟩, rfl⟩
      · intro l hl; simp [t0] at hl ⊢; omega
      · intro l hl; simp [t0] at hl ⊢; omega
      · intro l hl; simp [t0] at hl ⊢; omega
    have ht0_fix : isFixedCell t0.1 t0.2.1 t0.2.2.1 t0.2.2.2 k := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, fun l hl => (Finset.mem_filter.1 hl).2,
        fun l hl => (Finset.mem_filter.1 hl).2, fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      intro l h6 h7 h8 h9
      simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and] at h6 h7 h8 h9
      have h9le := hc.2.2.2.2 l; omega
    rw [Finset.sum_eq_single t0]
    · exact (ite_eq_left ht0_fix).symm
    · intro t ht hne
      refine ite_eq_right fun hfix => hne ?_
      have hd := hmem_tuple t ht
      have heq6 : t.1 = t0.1 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.1 l
        · intro hk6
          by_contra hnot6
          have h7 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
          have h8 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
          have h9 : l ∉ t.2.2.2 := fun h => by have := hfix.2.2.2.1 l h; omega
          have := hfix.2.2.2.2 l hnot6 h7 h8 h9; omega
      have heq7 : t.2.1 = t0.2.1 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.1 l
        · intro hk7
          by_contra hnot7
          have h6 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h8 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
          have h9 : l ∉ t.2.2.2 := fun h => by have := hfix.2.2.2.1 l h; omega
          have := hfix.2.2.2.2 l h6 hnot7 h8 h9; omega
      have heq8 : t.2.2.1 = t0.2.2.1 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.2.1 l
        · intro hk8
          by_contra hnot8
          have h6 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h7 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
          have h9 : l ∉ t.2.2.2 := fun h => by have := hfix.2.2.2.1 l h; omega
          have := hfix.2.2.2.2 l h6 h7 hnot8 h9; omega
      have heq9 : t.2.2.2 = t0.2.2.2 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.2.2.1 l
        · intro hk9
          by_contra hnot9
          have h6 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h7 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
          have h8 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
          have := hfix.2.2.2.2 l h6 h7 h8 hnot9; omega
      exact Prod.ext heq6 (Prod.ext heq7 (Prod.ext heq8 heq9))
    · intro h; exact absurd ht0_mem h
  · rw [ite_eq_right hc]
    symm; refine Finset.sum_eq_zero fun t ht => ite_eq_right fun hfix => hc ?_
    have hd := hmem_tuple t ht
    have h6 : Finset.univ.filter (k · = 6) = t.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk6; by_contra hnot6
        have h7 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
        have h8 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
        have h9 : l ∉ t.2.2.2 := fun h => by have := hfix.2.2.2.1 l h; omega
        have := hfix.2.2.2.2 l hnot6 h7 h8 h9; omega
      · exact hfix.1 l
    have h7 : Finset.univ.filter (k · = 7) = t.2.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk7; by_contra hnot7
        have h6' : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h8 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
        have h9 : l ∉ t.2.2.2 := fun h => by have := hfix.2.2.2.1 l h; omega
        have := hfix.2.2.2.2 l h6' hnot7 h8 h9; omega
      · exact hfix.2.1 l
    have h8 : Finset.univ.filter (k · = 8) = t.2.2.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk8; by_contra hnot8
        have h6' : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h7' : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
        have h9 : l ∉ t.2.2.2 := fun h => by have := hfix.2.2.2.1 l h; omega
        have := hfix.2.2.2.2 l h6' h7' hnot8 h9; omega
      · exact hfix.2.2.1 l
    have h9 : Finset.univ.filter (k · = 9) = t.2.2.2 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk9; by_contra hnot9
        have h6' : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h7' : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
        have h8' : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
        have := hfix.2.2.2.2 l h6' h7' h8' hnot9; omega
      · exact hfix.2.2.2.1 l
    refine ⟨by rw [h6, hd.1], by rw [h7, hd.2.1], by rw [h8, hd.2.2.1], by rw [h9, hd.2.2.2.1], fun l => ?_⟩
    by_cases h1 : l ∈ t.1
    · have := hfix.1 l h1; omega
    · by_cases h2 : l ∈ t.2.1
      · have := hfix.2.1 l h2; omega
      · by_cases h3 : l ∈ t.2.2.1
        · have := hfix.2.2.1 l h3; omega
        · by_cases h4 : l ∈ t.2.2.2
          · have := hfix.2.2.2.1 l h4; omega
          · have := hfix.2.2.2.2 l h1 h2 h3 h4; omega

/-- Helper: there exists a permutation of `Idx` mapping any pairwise-disjoint 4-tuple of given sizes
to any other pairwise-disjoint 4-tuple of the same sizes. -/
theorem exists_perm_of_cellTuples {c : Cell} {t1 t2 : Finset Idx × Finset Idx × Finset Idx × Finset Idx}
    (ht1 : t1 ∈ cellTuples c) (ht2 : t2 ∈ cellTuples c) :
    ∃ σ : Equiv.Perm Idx,
      (∀ l, l ∈ t1.1 ↔ σ l ∈ t2.1) ∧ (∀ l, l ∈ t1.2.1 ↔ σ l ∈ t2.2.1) ∧
      (∀ l, l ∈ t1.2.2.1 ↔ σ l ∈ t2.2.2.1) ∧ (∀ l, l ∈ t1.2.2.2 ↔ σ l ∈ t2.2.2.2) := by
  classical
  have hinfo : ∀ t ∈ cellTuples c,
      t.1.card = c.1 ∧ t.2.1.card = c.2.1 ∧ t.2.2.1.card = c.2.2.1 ∧ t.2.2.2.card = c.2.2.2 ∧
      Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2.1 ∧ Disjoint t.1 t.2.2.2 ∧
      Disjoint t.2.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.2 ∧ Disjoint t.2.2.1 t.2.2.2 := by
    intro ⟨S6, S7, S8, S9⟩ ht
    unfold cellTuples at ht
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_powersetCard, Prod.mk.injEq] at ht
    obtain ⟨S6', ⟨_, h6⟩, S7', ⟨h7s, h7⟩, S8', ⟨h8s, h8⟩, S9', ⟨h9s, h9⟩, rfl, rfl, rfl, rfl⟩ := ht
    refine ⟨h6, h7, h8, h9,
      Finset.disjoint_left.2 fun l hl6 hl7 => (Finset.mem_sdiff.1 (h7s hl7)).2 hl6,
      Finset.disjoint_left.2 fun l hl6 hl8 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h8s hl8)).1).2 hl6,
      Finset.disjoint_left.2 fun l hl6 hl9 =>
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).1).2 hl6,
      Finset.disjoint_left.2 fun l hl7 hl8 => (Finset.mem_sdiff.1 (h8s hl8)).2 hl7,
      Finset.disjoint_left.2 fun l hl7 hl9 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).2 hl7,
      Finset.disjoint_left.2 fun l hl8 hl9 => (Finset.mem_sdiff.1 (h9s hl9)).2 hl8⟩
  have h1 := hinfo t1 ht1; have h2 := hinfo t2 ht2
  let R1 := Finset.univ \ (t1.1 ∪ t1.2.1 ∪ t1.2.2.1 ∪ t1.2.2.2)
  let R2 := Finset.univ \ (t2.1 ∪ t2.2.1 ∪ t2.2.2.1 ∪ t2.2.2.2)
  have hcardU1 : (t1.1 ∪ t1.2.1 ∪ t1.2.2.1 ∪ t1.2.2.2).card = cellSum c := by
    unfold cellSum
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1]
    · exact h1.2.2.2.2.1
    · exact Finset.disjoint_union_left.2 ⟨h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1⟩,
        h1.2.2.2.2.2.2.2.2.2⟩
  have hcardU2 : (t2.1 ∪ t2.2.1 ∪ t2.2.2.1 ∪ t2.2.2.2).card = cellSum c := by
    unfold cellSum
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1]
    · exact h2.2.2.2.2.1
    · exact Finset.disjoint_union_left.2 ⟨h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1⟩,
        h2.2.2.2.2.2.2.2.2.2⟩
  have hR : R1.card = R2.card := by
    simp only [R1, R2, Finset.card_sdiff, Finset.inter_univ, hcardU1, hcardU2]
  -- Build list bijections on each of the 5 blocks and glue via `Equiv.ofBijective`!
  let e6 : {x // x ∈ t1.1} ≃ {x // x ∈ t2.1} :=
    Fintype.equivOfCardEq (by simp [h1.1, h2.1])
  let e7 : {x // x ∈ t1.2.1} ≃ {x // x ∈ t2.2.1} :=
    Fintype.equivOfCardEq (by simp [h1.2.1, h2.2.1])
  let e8 : {x // x ∈ t1.2.2.1} ≃ {x // x ∈ t2.2.2.1} :=
    Fintype.equivOfCardEq (by simp [h1.2.2.1, h2.2.2.1])
  let e9 : {x // x ∈ t1.2.2.2} ≃ {x // x ∈ t2.2.2.2} :=
    Fintype.equivOfCardEq (by simp [h1.2.2.2.1, h2.2.2.2.1])
  let eR : {x // x ∈ R1} ≃ {x // x ∈ R2} :=
    Fintype.equivOfCardEq (by simp [hR])
  have hR1_mem : ∀ {x}, x ∉ t1.1 → x ∉ t1.2.1 → x ∉ t1.2.2.1 → x ∉ t1.2.2.2 → x ∈ R1 :=
    fun n6 n7 n8 n9 => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨n6, n7⟩, n8⟩, n9⟩⟩
  have hR2_mem : ∀ {x}, x ∉ t2.1 → x ∉ t2.2.1 → x ∉ t2.2.2.1 → x ∉ t2.2.2.2 → x ∈ R2 :=
    fun n6 n7 n8 n9 => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨n6, n7⟩, n8⟩, n9⟩⟩
  let f : Idx → Idx := fun l =>
    if h6' : l ∈ t1.1 then (e6 ⟨l, h6'⟩).1
    else if h7' : l ∈ t1.2.1 then (e7 ⟨l, h7'⟩).1
    else if h8' : l ∈ t1.2.2.1 then (e8 ⟨l, h8'⟩).1
    else if h9' : l ∈ t1.2.2.2 then (e9 ⟨l, h9'⟩).1
    else (eR ⟨l, hR1_mem h6' h7' h8' h9'⟩).1
  let g : Idx → Idx := fun l =>
    if h6' : l ∈ t2.1 then (e6.symm ⟨l, h6'⟩).1
    else if h7' : l ∈ t2.2.1 then (e7.symm ⟨l, h7'⟩).1
    else if h8' : l ∈ t2.2.2.1 then (e8.symm ⟨l, h8'⟩).1
    else if h9' : l ∈ t2.2.2.2 then (e9.symm ⟨l, h9'⟩).1
    else (eR.symm ⟨l, hR2_mem h6' h7' h8' h9'⟩).1
  have hnot : ∀ {A B : Finset Idx}, Disjoint A B → ∀ {x}, x ∈ A → x ∉ B :=
    fun hd _ hx => Finset.disjoint_left.1 hd hx
  have hR2_not : ∀ {x}, x ∈ R2 → x ∉ t2.1 ∧ x ∉ t2.2.1 ∧ x ∉ t2.2.2.1 ∧ x ∉ t2.2.2.2 := fun hx => by
    simp only [R2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩
  have hR1_not : ∀ {x}, x ∈ R1 → x ∉ t1.1 ∧ x ∉ t1.2.1 ∧ x ∉ t1.2.2.1 ∧ x ∉ t1.2.2.2 := fun hx => by
    simp only [R1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩
  have hgf : Function.LeftInverse g f := fun l => by
    dsimp only [f, g]
    by_cases h6' : l ∈ t1.1
    · rw [dite_eq_left h6']; have hm := (e6 ⟨l, h6'⟩).2; rw [dite_eq_left hm]; exact congrArg Subtype.val (e6.symm_apply_apply _)
    · rw [dite_eq_right h6']
      by_cases h7' : l ∈ t1.2.1
      · rw [dite_eq_left h7']; have hm := (e7 ⟨l, h7'⟩).2
        rw [dite_eq_right (hnot h2.2.2.2.2.1.symm hm), dite_eq_left hm]; exact congrArg Subtype.val (e7.symm_apply_apply _)
      · rw [dite_eq_right h7']
        by_cases h8' : l ∈ t1.2.2.1
        · rw [dite_eq_left h8']; have hm := (e8 ⟨l, h8'⟩).2
          rw [dite_eq_right (hnot h2.2.2.2.2.2.1.symm hm), dite_eq_right (hnot h2.2.2.2.2.2.2.2.1.symm hm), dite_eq_left hm]
          exact congrArg Subtype.val (e8.symm_apply_apply _)
        · rw [dite_eq_right h8']
          by_cases h9' : l ∈ t1.2.2.2
          · rw [dite_eq_left h9']; have hm := (e9 ⟨l, h9'⟩).2
            rw [dite_eq_right (hnot h2.2.2.2.2.2.2.1.symm hm), dite_eq_right (hnot h2.2.2.2.2.2.2.2.2.1.symm hm),
              dite_eq_right (hnot h2.2.2.2.2.2.2.2.2.2.symm hm), dite_eq_left hm]
            exact congrArg Subtype.val (e9.symm_apply_apply _)
          · rw [dite_eq_right h9']; have hm := (eR ⟨l, hR1_mem h6' h7' h8' h9'⟩).2
            obtain ⟨n6, n7, n8, n9⟩ := hR2_not hm
            rw [dite_eq_right n6, dite_eq_right n7, dite_eq_right n8, dite_eq_right n9]
            exact congrArg Subtype.val (eR.symm_apply_apply _)
  have hfg : Function.RightInverse g f := fun l => by
    dsimp only [f, g]
    by_cases h6' : l ∈ t2.1
    · rw [dite_eq_left h6']; have hm := (e6.symm ⟨l, h6'⟩).2; rw [dite_eq_left hm]; exact congrArg Subtype.val (e6.apply_symm_apply _)
    · rw [dite_eq_right h6']
      by_cases h7' : l ∈ t2.2.1
      · rw [dite_eq_left h7']; have hm := (e7.symm ⟨l, h7'⟩).2
        rw [dite_eq_right (hnot h1.2.2.2.2.1.symm hm), dite_eq_left hm]; exact congrArg Subtype.val (e7.apply_symm_apply _)
      · rw [dite_eq_right h7']
        by_cases h8' : l ∈ t2.2.2.1
        · rw [dite_eq_left h8']; have hm := (e8.symm ⟨l, h8'⟩).2
          rw [dite_eq_right (hnot h1.2.2.2.2.2.1.symm hm), dite_eq_right (hnot h1.2.2.2.2.2.2.2.1.symm hm), dite_eq_left hm]
          exact congrArg Subtype.val (e8.apply_symm_apply _)
        · rw [dite_eq_right h8']
          by_cases h9' : l ∈ t2.2.2.2
          · rw [dite_eq_left h9']; have hm := (e9.symm ⟨l, h9'⟩).2
            rw [dite_eq_right (hnot h1.2.2.2.2.2.2.1.symm hm), dite_eq_right (hnot h1.2.2.2.2.2.2.2.2.1.symm hm),
              dite_eq_right (hnot h1.2.2.2.2.2.2.2.2.2.symm hm), dite_eq_left hm]
            exact congrArg Subtype.val (e9.apply_symm_apply _)
          · rw [dite_eq_right h9']; have hm := (eR.symm ⟨l, hR2_mem h6' h7' h8' h9'⟩).2
            obtain ⟨n6, n7, n8, n9⟩ := hR1_not hm
            rw [dite_eq_right n6, dite_eq_right n7, dite_eq_right n8, dite_eq_right n9]
            exact congrArg Subtype.val (eR.apply_symm_apply _)
  let σ : Equiv.Perm Idx := ⟨f, g, hgf, hfg⟩
  refine ⟨σ, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · constructor
    · intro hl; change f l ∈ t2.1; dsimp only [f]; rw [dite_eq_left hl]; exact (e6 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]; rw [dite_eq_left hfl]; exact (e6.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.1; dsimp only [f]
      rw [dite_eq_right (hnot h1.2.2.2.2.1.symm hl), dite_eq_left hl]; exact (e7 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot h2.2.2.2.2.1.symm hfl), dite_eq_left hfl]; exact (e7.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.2.1; dsimp only [f]
      rw [dite_eq_right (hnot h1.2.2.2.2.2.1.symm hl), dite_eq_right (hnot h1.2.2.2.2.2.2.2.1.symm hl), dite_eq_left hl]
      exact (e8 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot h2.2.2.2.2.2.1.symm hfl), dite_eq_right (hnot h2.2.2.2.2.2.2.2.1.symm hfl), dite_eq_left hfl]
      exact (e8.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.2.2; dsimp only [f]
      rw [dite_eq_right (hnot h1.2.2.2.2.2.2.1.symm hl), dite_eq_right (hnot h1.2.2.2.2.2.2.2.2.1.symm hl),
        dite_eq_right (hnot h1.2.2.2.2.2.2.2.2.2.symm hl), dite_eq_left hl]
      exact (e9 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.2.2 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot h2.2.2.2.2.2.2.1.symm hfl), dite_eq_right (hnot h2.2.2.2.2.2.2.2.2.1.symm hfl),
        dite_eq_right (hnot h2.2.2.2.2.2.2.2.2.2.symm hfl), dite_eq_left hfl]
      exact (e9.symm ⟨f l, hfl⟩).2

/-- Helper: collapsing `poisList` on a list of fixed-count pairs `ps`. -/
theorem poisList_fixed_pairs (μ : ℝ≥0) :
    ∀ (ps : List (Idx × ℕ)), (ps.map Prod.fst).Nodup →
      ∀ (G : (Idx → ℕ) → ℝ≥0∞) (k : Idx → ℕ), (∀ p ∈ ps, k p.1 = 0) →
        poisList μ (ps.map Prod.fst) (fun x => if ∀ p ∈ ps, x p.1 = p.2 then G x else 0) k =
          (ps.map fun p => poisW μ p.2).prod * G (k + fun l => match ps.find? (fun p => decide (p.1 = l)) with
            | some (_, j) => j | none => 0)
  | [], _, G, k, _ => by
      simp only [List.map_nil, poisList, List.prod_nil, one_mul, List.not_mem_nil, false_implies,
        forall_const, ite_true, List.find?_nil]
      apply congrArg G; funext l; simp only [Pi.add_apply, add_zero]
  | (l, j) :: ps, hnd, G, k, hk0 => by
      have hl_not : l ∉ ps.map Prod.fst := (List.nodup_cons.1 hnd).1
      have hps_nd : (ps.map Prod.fst).Nodup := (List.nodup_cons.1 hnd).2
      simp only [List.map_cons, poisList, List.prod_cons]
      have h1 : ∀ x : Idx → ℕ, (∀ j0, j0 ∉ ps.map Prod.fst → x j0 = k j0) →
          pois μ l (fun y => if ∀ p ∈ (l, j) :: ps, y p.1 = p.2 then G y else 0) x =
            poisW μ j * (if ∀ p ∈ ps, x p.1 = p.2 then G (x + (Pi.single l j : Idx → ℕ)) else 0) := by
        intro x hx
        have hxl : x l = 0 := (hx l hl_not).trans (hk0 (l, j) List.mem_cons_self)
        unfold pois
        rw [tsum_eq_single j]
        · dsimp only
          have hcond : (∀ p ∈ (l, j) :: ps, (x + (Pi.single l j : Idx → ℕ)) p.1 = p.2) ↔ (∀ p ∈ ps, x p.1 = p.2) := by
            constructor
            · intro h p hp
              have hne : p.1 ≠ l := fun he => hl_not (he ▸ List.mem_map_of_mem hp)
              have := h p (List.mem_cons_of_mem _ hp)
              simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using this
            · intro h p hp
              rcases List.mem_cons.1 hp with rfl | hp'
              · simp [Pi.add_apply, hxl]
              · have hne : p.1 ≠ l := fun he => hl_not (he ▸ List.mem_map_of_mem hp')
                simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using h p hp'
          by_cases hc : ∀ p ∈ ps, x p.1 = p.2
          · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h => hc (hcond.1 h)), ite_eq_right hc, mul_zero]
        · intro n hn
          dsimp only
          have hne : (x + (Pi.single l n : Idx → ℕ)) l ≠ j := by simp [Pi.add_apply, hxl, hn]
          rw [ite_eq_right (fun h => hne (h (l, j) List.mem_cons_self)), mul_zero]
      rw [poisList_congr_off μ (ps.map Prod.fst) k h1, poisList_const_mul,
        poisList_fixed_pairs μ ps hps_nd (fun x => G (x + (Pi.single l j : Idx → ℕ))) k
          (fun p hp => hk0 p (List.mem_cons_of_mem _ hp))]
      rw [← mul_assoc]; congr 1
      apply congrArg G; funext x
      simp only [Pi.add_apply, List.find?_cons]
      by_cases hxl : l = x
      · subst hxl
        have hnone : ps.find? (fun p => decide (p.1 = l)) = none :=
          List.find?_eq_none.2 fun p hp => by
            simp only [decide_eq_true_eq]; exact fun he => hl_not (he ▸ List.mem_map_of_mem hp)
        simp [hnone]
      · have hne : x ≠ l := Ne.symm hxl
        simp [hxl, Pi.single_eq_of_ne hne]

/-- Helper: collapsing `poisList` on a list of small-count (`≤ 5`) indices into `avgListSm`. -/
theorem poisList_small_avgL (μ : ℝ≥0) (f : Multiset View → ℝ≥0∞) :
    ∀ (ls : List Idx), ls.Nodup →
      ∀ (k : Idx → ℕ) (d : Multiset View), (∀ l ∈ ls, k l = 0) →
        poisList μ ls (fun x => if ∀ l ∈ ls, x l ≤ 5 then
            avgL f (ls.flatMap fun l => List.replicate (x l) l) d else 0) k =
          pSm μ ^ ls.length * avgListSm μ f ls d
  | [], _, k, d, _ => by simp [poisList, avgL, avgListSm]
  | l :: ls, hnd, k, d, hk0 => by
      have hl_not : l ∉ ls := (List.nodup_cons.1 hnd).1
      have hls_nd : ls.Nodup := (List.nodup_cons.1 hnd).2
      simp only [List.length_cons, pow_succ', poisList]
      have hflat : ∀ (x : Idx → ℕ) (n : ℕ),
          ((l :: ls).flatMap fun a => List.replicate ((x + (Pi.single l n : Idx → ℕ)) a) a) =
            List.replicate (x l + n) l ++ (ls.flatMap fun a => List.replicate (x a) a) := fun x n => by
        simp only [List.flatMap_cons, Pi.add_apply, Pi.single_eq_same]
        congr 1; refine List.flatMap_congr fun a ha => ?_
        have hne : a ≠ l := fun he => hl_not (he ▸ ha)
        rw [Pi.single_eq_of_ne hne, add_zero]
      have havg_app : ∀ (A B : List Idx) (e : Multiset View),
          avgL f (A ++ B) e = avgL (fun e' => avgL f B e') A e := by
        intro A B; induction A with
        | nil => intro _; rfl
        | cons a A ih => intro e; simp only [List.cons_append, avgL]; congr 1; funext m; exact ih _
      have h1 : ∀ x : Idx → ℕ, (∀ j, j ∉ ls → x j = k j) →
          pois μ l (fun y => if ∀ a ∈ l :: ls, y a ≤ 5 then
              avgL f ((l :: ls).flatMap fun a => List.replicate (y a) a) d else 0) x =
            pSm μ * ∑ n ∈ Finset.range 6, pCond μ n *
              avgN (fun Xs => if ∀ a ∈ ls, x a ≤ 5 then
                avgL f (ls.flatMap fun a => List.replicate (x a) a) (d + Xs.map (l, ·)) else 0) n 0 := by
        intro x hx
        have hxl : x l = 0 := (hx l hl_not).trans (hk0 l List.mem_cons_self)
        unfold pois
        rw [tsum_eq_sum (s := Finset.range 6)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          dsimp only
          have hn5 : n ≤ 5 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
          have hp_eq : pSm μ * pCond μ n = poisW μ n := by
            unfold pCond
            exact ENNReal.mul_div_cancel (pSm_pos μ).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (pSm_le_one μ))
          rw [← mul_assoc, hp_eq]
          congr 1
          have hcond : (∀ a ∈ l :: ls, (x + (Pi.single l n : Idx → ℕ)) a ≤ 5) ↔ (∀ a ∈ ls, x a ≤ 5) := by
            constructor
            · intro h a ha
              have hne : a ≠ l := fun he => hl_not (he ▸ ha)
              simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using h a (List.mem_cons_of_mem _ ha)
            · intro h a ha
              rcases List.mem_cons.1 ha with rfl | ha'
              · simpa [Pi.add_apply, hxl] using hn5
              · have hne : a ≠ l := fun he => hl_not (he ▸ ha')
                simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using h a ha'
          by_cases hc : ∀ a ∈ ls, x a ≤ 5
          · rw [ite_eq_left (hcond.2 hc), hflat, hxl, zero_add, havg_app,
              ← avgN_eq_avgL_replicate]
            congr 1; funext Xs; exact (ite_eq_left hc).symm
          · rw [ite_eq_right (fun h => hc (hcond.1 h))]
            have h0 : (fun Xs : Multiset (FTree → FLeaf) => if ∀ a ∈ ls, x a ≤ 5 then
                avgL f (ls.flatMap fun a => List.replicate (x a) a) (d + Xs.map (l, ·)) else 0) = fun _ => 0 :=
              funext fun _ => ite_eq_right hc
            rw [h0, avgN_const]
        · intro n hn
          dsimp only
          have hgt : ¬ n ≤ 5 := by simp [Finset.mem_range] at hn; omega
          rw [ite_eq_right (fun h => hgt (by simpa [Pi.add_apply, hxl] using h l List.mem_cons_self)), mul_zero]
      rw [poisList_congr_off μ ls k h1, poisList_const_mul]
      -- Push `poisList` inside `∑ n ∈ Finset.range 6` and `avgN`!
      have hcomm_sum : ∀ (S : Finset ℕ) (G : ℕ → (Idx → ℕ) → ℝ≥0∞),
          poisList μ ls (fun x => ∑ n ∈ S, G n x) k = ∑ n ∈ S, poisList μ ls (G n) k := by
        intro S G
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 ls k
        | insert a S ha ih =>
            have h' : (fun x => ∑ n ∈ insert a S, G n x) = fun x => G a x + ∑ n ∈ S, G n x :=
              funext fun x => Finset.sum_insert ha
            rw [h', poisList_add, ih, Finset.sum_insert ha]
      have hcomm_avgN : ∀ {U : Type} [Fintype U] [Nonempty U] (n : ℕ) (X : Multiset U)
          (G : Multiset U → (Idx → ℕ) → ℝ≥0∞),
          poisList μ ls (fun x => avgN (fun Y => G Y x) n X) k =
            avgN (fun Y => poisList μ ls (G Y) k) n X := by
        intro U _ _ n
        classical
        induction n with
        | zero => intro X G; rfl
        | succ n ih =>
            intro X G
            simp only [avgN]
            have hfa : ∀ (H : U → (Idx → ℕ) → ℝ≥0∞),
                poisList μ ls (fun x => freshAvg Finset.univ fun u => H u x) k =
                  freshAvg Finset.univ fun u => poisList μ ls (H u) k := fun H => by
              unfold freshAvg
              rw [poisList_const_mul]
              congr 1
              have hS : ∀ (S : Finset U),
                  poisList μ ls (fun x => ∑ u ∈ S, H u x) k = ∑ u ∈ S, poisList μ ls (H u) k := by
                intro S; induction S using Finset.induction_on with
                | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 ls k
                | insert u S hu ihS =>
                    have h' : (fun x => ∑ a ∈ insert u S, H a x) = fun x => H u x + ∑ a ∈ S, H a x :=
                      funext fun x => Finset.sum_insert hu
                    rw [h', poisList_add, ihS, Finset.sum_insert hu]
              exact hS Finset.univ
            rw [hfa]
            congr 1; funext u; exact ih (X + {u}) G
      rw [hcomm_sum, mul_assoc]; congr 1
      simp only [avgListSm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [poisList_const_mul, hcomm_avgN]
      have hrec : (fun Xs : Multiset (FTree → FLeaf) =>
          poisList μ ls (fun x => if ∀ a ∈ ls, x a ≤ 5 then
            avgL f (ls.flatMap fun a => List.replicate (x a) a) (d + Xs.map (l, ·)) else 0) k) =
          fun Xs => pSm μ ^ ls.length * avgListSm μ f ls (d + Xs.map (l, ·)) :=
        funext fun Xs => poisList_small_avgL μ f ls hls_nd k (d + Xs.map (l, ·))
          (fun a ha => hk0 a (List.mem_cons_of_mem _ ha))
      rw [hrec, avgN_const_mul]; ring

/-- Canonical placement of cell `c`: exact evaluation of `poisIID` on `isFixedCell L6 L7 L8 L9`. -/
theorem poisIID_isFixedCell_canon (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (f : Multiset View → ℝ≥0∞) :
    let L6 := (allIdx.take c.1).toFinset
    let L7 := ((allIdx.drop c.1).take c.2.1).toFinset
    let L8 := ((allIdx.drop (c.1 + c.2.1)).take c.2.2.1).toFinset
    let L9 := ((allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2).toFinset
    poisIID μ (fun k => if isFixedCell L6 L7 L8 L9 k then avgK f k else 0) 0 =
      poisW μ 6 ^ c.1 * poisW μ 7 ^ c.2.1 * poisW μ 8 ^ c.2.2.1 * poisW μ 9 ^ c.2.2.2 *
        pSm μ ^ (2 ^ subtreeHeight - cellSum c) * cellExpect μ c f := by
  intro L6 L7 L8 L9
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; unfold allIdx; exact Finset.nodup_toList _
  have hfix_nd := (List.nodup_append.1 hnd).1
  have hsm_nd := (List.nodup_append.1 hnd).2.1
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hlen_a := allIdx_length
  have hlsm : (cellSmIdxs c).length = 2 ^ subtreeHeight - cellSum c := by
    unfold cellSmIdxs cellSum; simp [hlen_a]
  -- Rewrite `poisIID` using `allIdx = (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c`
  unfold poisIID
  change poisList μ allIdx _ 0 = _
  rw [← hsplit, poisList_append]
  -- First rewrite `if isFixedCell L6 L7 L8 L9 x then avgK f x else 0` as a nested condition on `cellFixedPairs c` and `cellSmIdxs c`!
  have hcond_eq : ∀ x : Idx → ℕ,
      isFixedCell L6 L7 L8 L9 x ↔
        (∀ p ∈ cellFixedPairs c, x p.1 = p.2) ∧ (∀ l ∈ cellSmIdxs c, x l ≤ 5) := by
    intro x
    have hmem_all : ∀ l : Idx, l ∈ (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c := fun l => by
      rw [hsplit]; unfold allIdx; exact Finset.mem_toList.2 (Finset.mem_univ l)
    constructor
    · intro hf
      refine ⟨fun p hp => ?_, fun l hl => ?_⟩
      · unfold cellFixedPairs at hp
        simp only [List.mem_append, List.mem_map] at hp
        rcases hp with (((⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩)
        · cases h; exact hf.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.2.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.2.2.1 a (List.mem_toFinset.2 ha)
      · have hnot_fix : l ∉ (cellFixedPairs c).map Prod.fst := fun h => hdisj l h l hl rfl
        unfold cellFixedPairs at hnot_fix
        simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id',
          List.mem_append, not_or] at hnot_fix
        exact hf.2.2.2.2 l
          (by simpa [L6] using hnot_fix.1.1.1) (by simpa [L7] using hnot_fix.1.1.2)
          (by simpa [L8] using hnot_fix.1.2) (by simpa [L9] using hnot_fix.2)
    · rintro ⟨hfix, hsm⟩
      have hget : ∀ (L : List Idx) (j : ℕ), (∀ p ∈ L.map (·, j), x p.1 = p.2) → ∀ l ∈ L.toFinset, x l = j :=
        fun L j h l hl => h (l, j) (List.mem_map_of_mem (List.mem_toFinset.1 hl))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hget (allIdx.take c.1) 6 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop c.1).take c.2.1) 7 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop (c.1 + c.2.1)).take c.2.2.1) 8 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2) 9 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · intro l h6 h7 h8 h9
        rcases List.mem_append.1 (hmem_all l) with h | h
        · unfold cellFixedPairs at h
          simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id', List.mem_append] at h
          simp only [L6, L7, L8, L9, List.mem_toFinset] at h6 h7 h8 h9
          tauto
        · exact hsm l h
  -- Rewrite inner `poisList μ ((cellFixedPairs c).map Prod.fst)`!
  have hinner : ∀ k : Idx → ℕ, (∀ l, l ∉ cellSmIdxs c → k l = 0) →
      poisList μ ((cellFixedPairs c).map Prod.fst)
        (fun x => if isFixedCell L6 L7 L8 L9 x then avgK f x else 0) k =
        ((cellFixedPairs c).map fun p => poisW μ p.2).prod *
          (if ∀ l ∈ cellSmIdxs c, k l ≤ 5 then
            avgListFixed (fun d => avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (k l) l) d)
              (cellFixedPairs c) 0 else 0) := by
    intro k hk
    have hcongr : ∀ x : Idx → ℕ, (∀ j, j ∉ (cellFixedPairs c).map Prod.fst → x j = k j) →
        (if isFixedCell L6 L7 L8 L9 x then avgK f x else 0) =
          (if ∀ p ∈ cellFixedPairs c, x p.1 = p.2 then
            (if ∀ l ∈ cellSmIdxs c, k l ≤ 5 then avgK f x else 0) else 0) := by
      intro x hx
      rw [hcond_eq]
      have hsm_eq : (∀ l ∈ cellSmIdxs c, x l ≤ 5) ↔ (∀ l ∈ cellSmIdxs c, k l ≤ 5) :=
        forall₂_congr fun l hl => by rw [hx l (fun h => hdisj l h l hl rfl)]
      rw [hsm_eq]; split_ifs <;> tauto
    rw [poisList_congr_off μ ((cellFixedPairs c).map Prod.fst) k hcongr]
    rw [poisList_fixed_pairs μ (cellFixedPairs c) hfix_nd _ k (fun p hp =>
      hk p.1 (fun hsm => hdisj p.1 (List.mem_map_of_mem hp) p.1 hsm rfl))]
    congr 1
    by_cases hsm : ∀ l ∈ cellSmIdxs c, k l ≤ 5
    · rw [ite_eq_left hsm, ite_eq_left hsm]
      set k' : Idx → ℕ := k + fun l => match (cellFixedPairs c).find? (fun p => decide (p.1 = l)) with
        | some (_, j) => j | none => 0
      -- Show `avgK f k' = avgListFixed (fun d => avgL f ((cellSmIdxs c).flatMap ...)) (cellFixedPairs c) 0`!
      unfold avgK; rw [avgListFixed_eq_avgL]
      have havg_app : ∀ (A B : List Idx) (e : Multiset View),
          avgL (fun e' => avgL f B e') A e = avgL f (A ++ B) e := by
        intro A B; induction A with
        | nil => intro _; rfl
        | cons a A ih => intro e; simp only [List.cons_append, avgL]; congr 1; funext m; exact ih _
      rw [havg_app]
      have hms_eq : msOf k' =
          (((cellFixedPairs c).flatMap fun p => List.replicate p.2 p.1) ++
            ((cellSmIdxs c).flatMap fun l => List.replicate (k l) l) : Multiset Idx) := by
        ext l
        have hnd_a : (Finset.univ : Finset Idx).toList.Nodup := Finset.nodup_toList _
        unfold msOf
        rw [count_msOfList_nodup k' _ hnd_a l, ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ l))]
        have hcount_flat : ∀ (ps : List (Idx × ℕ)), (ps.map Prod.fst).Nodup →
            List.count l (ps.flatMap fun p => List.replicate p.2 p.1) =
              match ps.find? (fun p => decide (p.1 = l)) with | some (_, j) => j | none => 0 := by
          intro ps
          induction ps with
          | nil => intro _; simp
          | cons p ps ih =>
              intro hndp
              have hp_not : p.1 ∉ ps.map Prod.fst := (List.nodup_cons.1 hndp).1
              have hps_nd' : (ps.map Prod.fst).Nodup := (List.nodup_cons.1 hndp).2
              simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hps_nd', List.find?_cons]
              by_cases hpl : p.1 = l
              · subst hpl
                have hnone : ps.find? (fun q => decide (q.1 = p.1)) = none :=
                  List.find?_eq_none.2 fun q hq => by
                    simp only [decide_eq_true_eq]; exact fun he => hp_not (he ▸ List.mem_map_of_mem hq)
                simp [hnone]
              · have hne : (p.1 == l) = false := beq_eq_false_iff_ne.2 hpl
                simp [hpl, hne]
        have hcount_sm : ∀ (ls : List Idx), ls.Nodup →
            List.count l (ls.flatMap fun a => List.replicate (k a) a) =
              if l ∈ ls then k l else 0 := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons a ls ih =>
              intro hndl
              have ha_not : a ∉ ls := (List.nodup_cons.1 hndl).1
              have hls_nd' : ls.Nodup := (List.nodup_cons.1 hndl).2
              simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hls_nd', List.mem_cons]
              by_cases hal : l = a
              · subst hal; simp [ha_not]
              · have hne : (a == l) = false := beq_eq_false_iff_ne.2 (Ne.symm hal)
                simp [hal, hne]
        rw [Multiset.coe_count, List.count_append, hcount_flat _ hfix_nd, hcount_sm _ hsm_nd]
        simp only [k', Pi.add_apply]
        by_cases hlsm' : l ∈ cellSmIdxs c
        · rw [ite_eq_left hlsm', add_comm]
        · rw [ite_eq_right hlsm', hk l hlsm', zero_add, add_zero]
      rw [hms_eq, avgMs_coe]
    · rw [ite_eq_right hsm, ite_eq_right hsm]
  rw [poisList_congr_off μ (cellSmIdxs c) 0 (fun k hk => hinner k (fun l hl => hk l hl)),
    poisList_const_mul]
  -- Pull `poisList` inside `avgListFixed`!
  have hcomm_fix : ∀ (ps : List (Idx × ℕ)) (G : Multiset View → (Idx → ℕ) → ℝ≥0∞) (d : Multiset View),
      poisList μ (cellSmIdxs c) (fun x => avgListFixed (fun e => G e x) ps d) 0 =
        avgListFixed (fun e => poisList μ (cellSmIdxs c) (G e) 0) ps d := by
    intro ps
    induction ps with
    | nil => intro G d; rfl
    | cons p ps ih =>
        intro G d; rcases p with ⟨l, n⟩
        simp only [avgListFixed]
        have hcomm_avgN : ∀ {U : Type} [Fintype U] [Nonempty U] (m : ℕ) (X : Multiset U)
            (H : Multiset U → (Idx → ℕ) → ℝ≥0∞),
            poisList μ (cellSmIdxs c) (fun x => avgN (fun Y => H Y x) m X) 0 =
              avgN (fun Y => poisList μ (cellSmIdxs c) (H Y) 0) m X := by
          intro U _ _ m; induction m with
          | zero => intro X H; rfl
          | succ m ihm =>
              intro X H; simp only [avgN]
              have hfa : ∀ (J : U → (Idx → ℕ) → ℝ≥0∞),
                  poisList μ (cellSmIdxs c) (fun x => freshAvg Finset.univ fun u => J u x) 0 =
                    freshAvg Finset.univ fun u => poisList μ (cellSmIdxs c) (J u) 0 := fun J => by
                unfold freshAvg; rw [poisList_const_mul]; congr 1
                have hS : ∀ (S : Finset U),
                    poisList μ (cellSmIdxs c) (fun x => ∑ u ∈ S, J u x) 0 =
                      ∑ u ∈ S, poisList μ (cellSmIdxs c) (J u) 0 := by
                  intro S; induction S using Finset.induction_on with
                  | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 _ 0
                  | insert u S hu ihS =>
                      have h' : (fun x => ∑ a ∈ insert u S, J a x) = fun x => J u x + ∑ a ∈ S, J a x :=
                        funext fun x => Finset.sum_insert hu
                      rw [h', poisList_add, ihS, Finset.sum_insert hu]
                exact hS Finset.univ
              rw [hfa]; congr 1; funext u; exact ihm (X + {u}) H
        have h1 : (fun x => avgN (fun Xs => avgListFixed (fun e => G e x) ps (d + Xs.map (l, ·))) n 0) =
            fun x => avgN (fun Xs => avgListFixed (fun e => G e x) ps (d + Xs.map (l, ·))) n 0 := rfl
        rw [hcomm_avgN]
        congr 1; funext Xs; exact ih G (d + Xs.map (l, ·))
  have hpush_if : (fun x : Idx → ℕ => if ∀ l ∈ cellSmIdxs c, x l ≤ 5 then
      avgListFixed (fun d => avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) d)
        (cellFixedPairs c) 0 else 0) =
      fun x => avgListFixed (fun d => if ∀ l ∈ cellSmIdxs c, x l ≤ 5 then
        avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) d else 0) (cellFixedPairs c) 0 := by
    funext x
    by_cases h : ∀ l ∈ cellSmIdxs c, x l ≤ 5
    · rw [ite_eq_left h]; congr 1; funext d; exact (ite_eq_left h).symm
    · rw [ite_eq_right h]
      have h0 : (fun d => if ∀ l ∈ cellSmIdxs c, x l ≤ 5 then
          avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) d else 0) = fun _ => 0 :=
        funext fun _ => ite_eq_right h
      rw [h0, avgListFixed_const]
  rw [hpush_if, hcomm_fix]
  have hsm_eval : (fun e : Multiset View => poisList μ (cellSmIdxs c) (fun x =>
      if ∀ l ∈ cellSmIdxs c, x l ≤ 5 then
        avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) e else 0) 0) =
      fun e => pSm μ ^ (2 ^ subtreeHeight - cellSum c) * avgListSm μ f (cellSmIdxs c) e :=
    funext fun e => by rw [poisList_small_avgL μ f (cellSmIdxs c) hsm_nd 0 e (fun _ _ => rfl), hlsm]
  rw [hsm_eval, avgListFixed_const_mul]
  -- Finally simplify `((cellFixedPairs c).map fun p => poisW μ p.2).prod`!
  have hprod_eq : ((cellFixedPairs c).map fun p => poisW μ p.2).prod =
      poisW μ 6 ^ c.1 * poisW μ 7 ^ c.2.1 * poisW μ 8 ^ c.2.2.1 * poisW μ 9 ^ c.2.2.2 := by
    unfold cellSum at hc
    unfold cellFixedPairs
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, List.map_const',
      List.prod_replicate, List.length_take, List.length_drop, hlen_a]
    have h6 : min c.1 (2 ^ subtreeHeight) = c.1 := by omega
    have h7 : min c.2.1 (2 ^ subtreeHeight - c.1) = c.2.1 := by omega
    have h8 : min c.2.2.1 (2 ^ subtreeHeight - (c.1 + c.2.1)) = c.2.2.1 := by omega
    have h9 : min c.2.2.2 (2 ^ subtreeHeight - (c.1 + c.2.1 + c.2.2.1)) = c.2.2.2 := by omega
    rw [h6, h7, h8, h9]
  rw [hprod_eq]; unfold cellExpect; ring

/-- Exact cell expectation identity for any index-symmetric functional `f`! -/
theorem poisIID_isCell_eq (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f) :
    poisIID μ (fun k => if isCell c k then avgK f k else 0) 0 =
      cellProb μ c * cellExpect μ c f := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; unfold allIdx; exact Finset.nodup_toList _
  have hlen_a := allIdx_length
  unfold cellSum at hc
  let L6 := allIdx.take c.1
  let L7 := (allIdx.drop c.1).take c.2.1
  let L8 := (allIdx.drop (c.1 + c.2.1)).take c.2.2.1
  let L9 := (allIdx.drop (c.1 + c.2.1 + c.2.2.1)).take c.2.2.2
  have hrew : (cellFixedPairs c).map Prod.fst = L6 ++ L7 ++ L8 ++ L9 := by
    unfold cellFixedPairs; simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id']; rfl
  have hnd4 : (L6 ++ L7 ++ L8 ++ L9).Nodup := hrew ▸ (List.nodup_append.1 hnd).1
  have hnd3 := (List.nodup_append.1 hnd4).1
  have hnd2 := (List.nodup_append.1 hnd3).1
  have hndL6 := (List.nodup_append.1 hnd2).1
  have hndL7 := (List.nodup_append.1 hnd2).2.1
  have hndL8 := (List.nodup_append.1 hnd3).2.1
  have hndL9 := (List.nodup_append.1 hnd4).2.1
  have hd7 := (List.nodup_append.1 hnd2).2.2
  have hd8 := (List.nodup_append.1 hnd3).2.2
  have hd9 := (List.nodup_append.1 hnd4).2.2
  let tCanon : Finset Idx × Finset Idx × Finset Idx × Finset Idx :=
    (L6.toFinset, L7.toFinset, L8.toFinset, L9.toFinset)
  have htCanon_mem : tCanon ∈ cellTuples c := by
    unfold cellTuples
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_powersetCard]
    refine ⟨L6.toFinset, ⟨Finset.subset_univ _, by rw [List.toFinset_card_of_nodup hndL6]; simp [L6, hlen_a]; omega⟩,
      L7.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL7]; simp [L7, hlen_a]; omega⟩,
      L8.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL8]; simp [L8, hlen_a]; omega⟩,
      L9.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL9]; simp [L9, hlen_a]; omega⟩,
      rfl⟩
    · intro l hl; rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, fun h6 => hd7 l (List.mem_toFinset.1 h6) l (List.mem_toFinset.1 hl) rfl⟩
    · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨Finset.mem_univ _, fun h6 => hd8 l (List.mem_append_left L7 (List.mem_toFinset.1 h6)) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h7 => hd8 l (List.mem_append_right L6 (List.mem_toFinset.1 h7)) l (List.mem_toFinset.1 hl) rfl⟩
    · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨⟨Finset.mem_univ _,
        fun h6 => hd9 l (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_toFinset.1 h6))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h7 => hd9 l (List.mem_append_left L8 (List.mem_append_right L6 (List.mem_toFinset.1 h7))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h8 => hd9 l (List.mem_append_right _ (List.mem_toFinset.1 h8)) l (List.mem_toFinset.1 hl) rfl⟩
  -- Rewrite indicator as sum over `cellTuples c`
  have hfun : (fun k => if isCell c k then avgK f k else 0) =
      fun k => ∑ t ∈ cellTuples c, if isFixedCell t.1 t.2.1 t.2.2.1 t.2.2.2 k then avgK f k else 0 :=
    funext fun k => isCell_indicator_eq_sum c k (avgK f k)
  rw [hfun, poisIID_finset_sum]
  -- Every `t ∈ cellTuples c` equals `tCanon` by `poisIID_comp_perm` + `avgK_perm`!
  have hall_eq : ∀ t ∈ cellTuples c,
      poisIID μ (fun k => if isFixedCell t.1 t.2.1 t.2.2.1 t.2.2.2 k then avgK f k else 0) 0 =
        poisIID μ (fun k => if isFixedCell tCanon.1 tCanon.2.1 tCanon.2.2.1 tCanon.2.2.2 k then avgK f k else 0) 0 := by
    intro t ht
    obtain ⟨σ, h6, h7, h8, h9⟩ := exists_perm_of_cellTuples htCanon_mem ht
    rw [← poisIID_comp_perm μ σ.symm (fun k => if isFixedCell t.1 t.2.1 t.2.2.1 t.2.2.2 k then avgK f k else 0)]
    congr 1; funext k
    have hiff : isFixedCell t.1 t.2.1 t.2.2.1 t.2.2.2 (k ∘ σ.symm) ↔
        isFixedCell tCanon.1 tCanon.2.1 tCanon.2.2.1 tCanon.2.2.2 k := by
      unfold isFixedCell
      constructor
      · rintro ⟨a6, a7, a8, a9, asm⟩
        refine ⟨fun l hl => by have := a6 (σ l) ((h6 l).1 hl); simpa using this,
          fun l hl => by have := a7 (σ l) ((h7 l).1 hl); simpa using this,
          fun l hl => by have := a8 (σ l) ((h8 l).1 hl); simpa using this,
          fun l hl => by have := a9 (σ l) ((h9 l).1 hl); simpa using this,
          fun l n6 n7 n8 n9 => by
            have := asm (σ l) (fun h => n6 ((h6 l).2 h)) (fun h => n7 ((h7 l).2 h))
              (fun h => n8 ((h8 l).2 h)) (fun h => n9 ((h9 l).2 h))
            simpa using this⟩
      · rintro ⟨a6, a7, a8, a9, asm⟩
        refine ⟨fun l hl => a6 (σ.symm l) ((h6 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a7 (σ.symm l) ((h7 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a8 (σ.symm l) ((h8 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a9 (σ.symm l) ((h9 (σ.symm l)).2 (by simpa using hl)),
          fun l n6 n7 n8 n9 => asm (σ.symm l)
            (fun h => n6 (by have := (h6 (σ.symm l)).1 h; simpa using this))
            (fun h => n7 (by have := (h7 (σ.symm l)).1 h; simpa using this))
            (fun h => n8 (by have := (h8 (σ.symm l)).1 h; simpa using this))
            (fun h => n9 (by have := (h9 (σ.symm l)).1 h; simpa using this))⟩
    rw [avgK_perm hf σ.symm k]
    by_cases h : isFixedCell tCanon.1 tCanon.2.1 tCanon.2.2.1 tCanon.2.2.2 k
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
  rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, nsmul_eq_mul, card_cellTuples,
    poisIID_isFixedCell_canon μ c hc f]
  unfold cellProb; ring

/-- Exact Poisson cell decomposition of `poisIID μ (avgK f) 0` over any list of distinct cells! -/
theorem poisIID_cell_decomp (μ : ℝ≥0) {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f)
    (cells : List Cell) (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight) :
    poisIID μ (avgK f) 0 =
      (∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c f) +
        poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) 0 := by
  classical
  have hdisj : ∀ c₁ c₂ k, isCell c₁ k → isCell c₂ k → c₁ = c₂ := fun c₁ c₂ k h1 h2 => by
    by_contra hne; exact isCell_disjoint hne k ⟨h1, h2⟩
  have hpt : ∀ k, avgK f k =
      (∑ c ∈ cells.toFinset, if isCell c k then avgK f k else 0) +
        (if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) := by
    intro k
    by_cases hex : ∃ c ∈ cells.toFinset, isCell c k
    · obtain ⟨c0, hc0_mem, hc0⟩ := hex
      rw [ite_eq_right (by push Not; exact ⟨c0, hc0_mem, hc0⟩), add_zero]
      rw [Finset.sum_eq_single c0]
      · exact (ite_eq_left hc0).symm
      · intro c _ hne; exact ite_eq_right fun h => hne (hdisj c c0 k h hc0)
      · intro h; exact absurd hc0_mem h
    · push Not at hex
      rw [ite_eq_left hex, Finset.sum_eq_zero (fun c hc' => ite_eq_right (hex c hc')), zero_add]
  have hfun : avgK f = fun k =>
      (∑ c ∈ cells.toFinset, if isCell c k then avgK f k else 0) +
        (if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) := funext hpt
  conv_lhs => rw [hfun]
  unfold poisIID
  rw [poisList_add]
  congr 1
  change poisIID μ (fun k => ∑ c ∈ cells.toFinset, if isCell c k then avgK f k else 0) 0 = _
  rw [poisIID_finset_sum]
  refine Finset.sum_congr rfl fun c hc' => poisIID_isCell_eq μ c (hc c (List.mem_toFinset.1 hc')) hf

/-- Exact `rest` probability = `1 - ∑ cellProb`. -/
theorem poisIID_rest_prob (μ : ℝ≥0) (cells : List Cell)
    (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight) :
    (∑ c ∈ cells.toFinset, cellProb μ c) +
      poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then (1 : ℝ≥0∞) else 0) 0 = 1 := by
  have h1 := poisIID_cell_decomp μ (indexSymm_const 1) cells hc
  have havg1 : ∀ k, avgK (fun _ => (1 : ℝ≥0∞)) k = 1 := fun k => by
    unfold avgK
    have : ∀ e : Multiset Idx, avgMs (fun _ => (1 : ℝ≥0∞)) e = 1 := fun e => by
      induction e using Quot.inductionOn with
      | _ L =>
          change avgL (fun _ => (1 : ℝ≥0∞)) L 0 = 1
          have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => (1 : ℝ≥0∞)) A d = 1 := by
            intro A; induction A with
            | nil => intro _; rfl
            | cons _ A ih => intro d; simp only [avgL, ih]; exact freshAvg_const' 1
          exact hgen L 0
    exact this (msOf k)
  have hce1 : ∀ c, cellExpect μ c (fun _ => (1 : ℝ≥0∞)) = 1 := fun c => by
    unfold cellExpect
    have hsm1 : (fun d => avgListSm μ (fun _ => (1 : ℝ≥0∞)) (cellSmIdxs c) d) = fun _ => 1 :=
      funext fun d => avgListSm_const μ 1 (cellSmIdxs c) d
    rw [hsm1]; exact avgListFixed_const 1 (cellFixedPairs c) 0
  simp_rw [havg1, hce1, mul_one] at h1
  rw [← h1]
  have h1f : avgK (fun _ => (1 : ℝ≥0∞)) = fun _ => 1 := funext havg1
  rw [h1f]; exact poisList_const μ 1 _ 0

/-- Exact `rest` bound for a bounded functional (`f ≤ B`). -/
theorem poisIID_rest_le_const (μ : ℝ≥0) {f : Multiset View → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : ∀ d, f d ≤ B) (cells : List Cell) (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight) :
    poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      B * (1 - ∑ c ∈ cells.toFinset, cellProb μ c) := by
  have hrp := poisIID_rest_prob μ cells hc
  have hnt : (∑ c ∈ cells.toFinset, cellProb μ c) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hrp.le)
  have heq : poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then (1 : ℝ≥0∞) else 0) 0 =
      1 - ∑ c ∈ cells.toFinset, cellProb μ c :=
    ENNReal.eq_sub_of_add_eq hnt (by rw [add_comm]; exact hrp)
  rw [← heq]
  unfold poisIID; rw [← poisList_const_mul]
  refine poisList_mono μ (fun k => ?_) _ 0
  split_ifs
  · rw [mul_one]; exact avgMs_le_const hB (msOf k)
  · simp

/-- Exact `rest` bound for a linearly dominated functional (`f ≤ α * g`). -/
theorem poisIID_rest_le_linear (μ : ℝ≥0) {f g : Multiset View → ℝ≥0∞} {α : ℝ≥0∞}
    (hg : IndexSymm g) (hfg : ∀ d, f d ≤ α * g d)
    (cells : List Cell) (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight)
    (hsum_nt : (∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c g) ≠ ⊤) :
    poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      α * (poisIID μ (avgK g) 0 - ∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c g) := by
  have hd := poisIID_cell_decomp μ hg cells hc
  have hrest_g : poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK g k else 0) 0 =
      poisIID μ (avgK g) 0 - ∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c g :=
    ENNReal.eq_sub_of_add_eq hsum_nt (by rw [add_comm]; exact hd.symm)
  rw [← hrest_g]
  unfold poisIID; rw [← poisList_const_mul]
  refine poisList_mono μ (fun k => ?_) _ 0
  split_ifs
  · unfold avgK
    have hmono : ∀ e : Multiset Idx, avgMs f e ≤ α * avgMs g e := fun e => by
      induction e using Quot.inductionOn with
      | _ L =>
          change avgL f L 0 ≤ α * avgL g L 0
          have hgen : ∀ (A : List Idx) (d : Multiset View), avgL f A d ≤ α * avgL g A d := by
            intro A; induction A with
            | nil => intro d; exact hfg d
            | cons a A ih =>
                intro d; simp only [avgL]
                calc freshAvg Finset.univ (fun m => avgL f A (d + {(a, m)}))
                    ≤ freshAvg Finset.univ (fun m => α * avgL g A (d + {(a, m)})) :=
                      freshAvg_mono _ fun m _ => ih _
                  _ = α * freshAvg Finset.univ (fun m => avgL g A (d + {(a, m)})) := by
                      unfold freshAvg; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun _ _ => by ring
          exact hgen L 0
    exact hmono (msOf k)
  · simp

/-- Exact Poisson expectation of any sum of per-index mark functionals `∑ l, φ (marksAt l d)`! -/
theorem poisIID_sum_marks (μ : ℝ≥0) (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    poisIID μ (avgK fun d => ∑ l : Idx, φ (marksAt l d)) 0 =
      ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ∑' n, poisW μ n * avgN φ n 0 := by
  have havg_sum : ∀ (S : Finset Idx) (F : Idx → Multiset View → ℝ≥0∞) (k : Idx → ℕ),
      avgK (fun d => ∑ l ∈ S, F l d) k = ∑ l ∈ S, avgK (F l) k := by
    intro S F k
    unfold avgK
    induction (msOf k) using Quot.inductionOn with
    | _ L =>
        change avgL (fun d => ∑ l ∈ S, F l d) L 0 = ∑ l ∈ S, avgL (F l) L 0
        have hgen : ∀ (A : List Idx) (d : Multiset View),
            avgL (fun e => ∑ l ∈ S, F l e) A d = ∑ l ∈ S, avgL (F l) A d := by
          intro A; induction A with
          | nil => intro _; rfl
          | cons a A ih =>
              intro d; simp only [avgL, ih]
              unfold freshAvg; rw [Finset.sum_comm, Finset.mul_sum]
        exact hgen L 0
  have hfun : avgK (fun d => ∑ l : Idx, φ (marksAt l d)) =
      fun k => ∑ l : Idx, avgK (fun d => φ (marksAt l d)) k := funext (havg_sum Finset.univ _)
  rw [hfun, poisIID_finset_sum]
  have hone : ∀ l0 : Idx, poisIID μ (avgK fun d => φ (marksAt l0 d)) 0 =
      ∑' n, poisW μ n * avgN φ n 0 := by
    intro l0
    have havg1 : ∀ k : Idx → ℕ, avgK (fun d => φ (marksAt l0 d)) k = avgN φ (k l0) 0 := by
      intro k
      unfold avgK
      have hcnt : Multiset.count l0 (msOf k) = k l0 := by
        unfold msOf
        rw [count_msOfList_nodup k _ (Finset.nodup_toList _) l0,
          ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ l0))]
      have hgen : ∀ (L : List Idx) (d : Multiset View),
          avgL (fun e => φ (marksAt l0 e)) L d = avgN φ (L.count l0) (marksAt l0 d) := by
        intro L; induction L with
        | nil => intro d; simp [avgL, avgN]
        | cons a L ih =>
            intro d; simp only [avgL, ih, List.count_cons]
            by_cases hal : a = l0
            · subst hal
              have h1 : ∀ m : FTree → FLeaf, marksAt a (d + {(a, m)}) = marksAt a d + {m} := fun m => by
                have := marksAt_add_map_eq a a d {m}
                rw [Multiset.map_singleton, ite_eq_left rfl] at this; exact this
              simp only [beq_self_eq_true, ↓reduceIte, h1]
              have h2 : ∀ n X, freshAvg Finset.univ (fun m => avgN φ n (X + {m})) = avgN φ (n + 1) X :=
                fun _ _ => rfl
              exact h2 (List.count a L) (marksAt a d)
            · have h1 : ∀ m : FTree → FLeaf, marksAt l0 (d + {(a, m)}) = marksAt l0 d := fun m => by
                have := marksAt_add_map_eq l0 a d {m}
                rw [Multiset.map_singleton, ite_eq_right hal, add_zero] at this; exact this
              rw [beq_eq_false_iff_ne.2 hal, ite_eq_right Bool.false_ne_true, add_zero]
              simp only [h1, freshAvg_const']
      induction hk_eq : msOf k using Quot.inductionOn with
      | _ L =>
          change avgL (fun e => φ (marksAt l0 e)) L 0 = avgN φ (k l0) 0
          rw [hgen L 0, show marksAt l0 0 = 0 by simp [marksAt]]
          have : L.count l0 = k l0 := by
            rw [← hcnt, hk_eq]; exact (Multiset.coe_count l0 L).symm
          rw [this]
    rw [show avgK (fun d => φ (marksAt l0 d)) = fun k => avgN φ (k l0) 0 from funext havg1]
    have hnot : l0 ∉ (Finset.univ.erase l0).toList :=
      Finset.mem_toList.not.2 (Finset.notMem_erase l0 Finset.univ)
    have hperm : (Finset.univ : Finset Idx).toList.Perm (l0 :: (Finset.univ.erase l0).toList) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (List.nodup_cons.2 ⟨hnot, Finset.nodup_toList _⟩)).2 ?_
      intro a; simp only [Finset.mem_toList, Finset.mem_univ, List.mem_cons, Finset.mem_erase,
        and_true, true_iff]; exact eq_or_ne a l0
    unfold poisIID
    rw [poisList_perm μ hperm]
    simp only [poisList]
    have hconst : ∀ x : Idx → ℕ, (∀ j, j ∉ (Finset.univ.erase l0).toList → x j = 0) →
        pois μ l0 (fun y => avgN φ (y l0) 0) x = ∑' n, poisW μ n * avgN φ n 0 := by
      intro x hx
      have hxl : x l0 = 0 := hx l0 hnot
      unfold pois
      refine tsum_congr fun n => ?_
      change poisW μ n * avgN φ ((x + (Pi.single l0 n : Idx → ℕ)) l0) 0 = poisW μ n * avgN φ n 0
      rw [Pi.add_apply, hxl, zero_add, Pi.single_eq_same]
    rw [poisList_congr_off μ _ 0 hconst, poisList_const]
  simp_rw [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end PoisCellDecomp

/-! ### Section 4: `bellmanDelta_ge_linear`, `excFn`, `bellmanUFn` splitting, and `hExtraRate_le` -/

section BellmanLinearAndSplit

attribute [local instance] Classical.propDecidable

variable [Params]

theorem one_sub_pow_le_mul (P : ℝ≥0∞) : ∀ x : ℕ, 1 - (1 - P) ^ x ≤ (x : ℝ≥0∞) * P
  | 0 => by simp
  | x + 1 => by
      have hih := one_sub_pow_le_mul P x
      have h1 : (1 - P) ^ (x + 1) ≤ 1 := pow_le_one' tsub_le_self _
      have h2 : (1 - P) ^ x ≤ 1 := pow_le_one' tsub_le_self _
      by_cases hP1 : 1 ≤ P
      · rw [tsub_eq_zero_of_le hP1, zero_pow (Nat.succ_ne_zero x), tsub_zero]
        calc (1 : ℝ≥0∞) ≤ ((x + 1 : ℕ) : ℝ≥0∞) * 1 := by simp
          _ ≤ ((x + 1 : ℕ) : ℝ≥0∞) * P := mul_le_mul_right hP1 _
      · have hPlt : P < 1 := lt_of_not_ge hP1
        have hP_nt : P ≠ ⊤ := ne_top_of_lt (hPlt.trans ENNReal.one_lt_top)
        have hstep : 1 - (1 - P) ^ (x + 1) = (1 - (1 - P) ^ x) + P * (1 - P) ^ x := by
          rw [pow_succ']
          exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self h2)) (by
            calc (1 - (1 - P) ^ x) + P * (1 - P) ^ x + (1 - P) * (1 - P) ^ x
                = (1 - (1 - P) ^ x) + (P + (1 - P)) * (1 - P) ^ x := by ring
              _ = (1 - (1 - P) ^ x) + (1 - P) ^ x := by rw [add_tsub_cancel_of_le hPlt.le, one_mul]
              _ = 1 := tsub_add_cancel_of_le h2)).symm
        rw [hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add hih (mul_le_of_le_one_right' h2)

/-- Excess cover probability above `1 - budget 0 x`: `excFn x d = (1 - (1 - price d)^x) - (1 - budget 0 x)`. -/
noncomputable def excFn (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  (1 - (1 - price d) ^ x) - (1 - budget 0 x)

theorem excFn_mono (x : ℕ) : Monotone' (excFn x) := fun d₁ d₂ hle =>
  tsub_le_tsub_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left (price_mono d₁ d₂ hle) 1) x) 1) _

theorem excFn_indexSymm (x : ℕ) : IndexSymm (excFn x) :=
  indexSymm_of_price_pair fun P _ => (1 - (1 - P) ^ x) - (1 - budget 0 x)

theorem excFn_le_one (x : ℕ) (d : Multiset View) : excFn x d ≤ 1 :=
  tsub_le_self.trans tsub_le_self

theorem excFn_le_x_mul_price (x : ℕ) (d : Multiset View) : excFn x d ≤ (x : ℝ≥0∞) * price d :=
  tsub_le_self.trans (one_sub_pow_le_mul (price d) x)

theorem onlyAFn_eq_add_excFn {x : ℕ} (hx : (x : ℝ) < spaceReal) (d : Multiset View) :
    onlyAFn x d = (1 - budget 0 x) + excFn x d := by
  unfold onlyAFn excFn bellmanA
  have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hx)
  have hP1 : (1 - price d) ^ x ≤ 1 := pow_le_one' tsub_le_self x
  by_cases hle : budget 0 x ≤ (1 - price d) ^ x
  · rw [min_eq_left hle, tsub_eq_zero_of_le (tsub_le_tsub_left hle 1), add_zero]
  · have hlt : (1 - price d) ^ x ≤ budget 0 x := le_of_not_ge hle
    rw [min_eq_right hlt, add_tsub_cancel_of_le (tsub_le_tsub_left hlt 1)]

theorem bellmanDelta_le_deltaCap (s_cap B_min P C : ℝ≥0∞) (r : ℕ) :
    bellmanDelta s_cap B_min r P C ≤ deltaCap B_min := by
  induction r with
  | zero => exact bot_le
  | succ r ih =>
      refine (bellmanDelta_step_le_enc s_cap B_min r P C).trans ?_
      have hnb_pos : ((neighborBound + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hnb_nt : ((neighborBound + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hB_eq : B_min = ((neighborBound + 1 : ℕ) : ℝ≥0∞) * deltaCap B_min := by
        unfold deltaCap; exact (ENNReal.mul_div_cancel hnb_pos hnb_nt).symm
      calc B_min * ν + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * bellmanDelta s_cap B_min r P C
          ≤ (((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * deltaCap B_min +
              (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * deltaCap B_min :=
            add_le_add (le_of_eq (by conv_lhs => rw [hB_eq]; exact mul_right_comm _ _ _)) (mul_le_mul_right ih _)
        _ = ((((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν)) * deltaCap B_min := by ring
        _ = deltaCap B_min := by rw [add_tsub_cancel_of_le neighborBound_succ_mul_nu_le_one, one_mul]

/-- Exact hinge-concave upper bound on `excFn x d`: if `budget 0 x ≤ (1 - b_star)^x`,
then `excFn x d ≤ budget 0 x * (1 - (1 - (price d - b_star) / (1 - b_star))^x)`. -/
theorem excFn_le_budget_hinge {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {b_star : ℝ≥0∞} (hb1 : b_star < 1) (hB_le : budget 0 x ≤ (1 - b_star) ^ x) (d : Multiset View) :
    excFn x d ≤ budget 0 x * (1 - (1 - (price d - b_star) / (1 - b_star)) ^ x) := by
  have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hx)
  have hB_nt : budget 0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
  have h1b_pos : (1 : ℝ≥0∞) - b_star ≠ 0 := (tsub_pos_iff_lt.2 hb1).ne'
  have h1b_nt : (1 : ℝ≥0∞) - b_star ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hP_nt : price d ≠ ⊤ := price_ne_top d
  have hb_nt : b_star ≠ ⊤ := ne_top_of_lt (hb1.trans ENNReal.one_lt_top)
  unfold excFn
  by_cases hPb : price d ≤ b_star
  · have hle : budget 0 x ≤ (1 - price d) ^ x := hB_le.trans (pow_le_pow_left' (tsub_le_tsub_left hPb 1) x)
    rw [tsub_eq_zero_of_le (tsub_le_tsub_left hle 1)]; exact bot_le
  · have hbP : b_star ≤ price d := le_of_not_ge hPb
    have hsub_eq : (1 - (1 - price d) ^ x) - (1 - budget 0 x) = budget 0 x - (1 - price d) ^ x := by
      have h1 : (1 - price d) ^ x ≤ 1 := pow_le_one' tsub_le_self x
      by_cases hle : budget 0 x ≤ (1 - price d) ^ x
      · rw [tsub_eq_zero_of_le (tsub_le_tsub_left hle 1), tsub_eq_zero_of_le hle]
      · have hlt : (1 - price d) ^ x ≤ budget 0 x := le_of_not_ge hle
        symm
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : 1 - budget 0 x ≤ 1)) ?_
        have hnt2 : (1 - price d) ^ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
        rw [← ENNReal.add_right_inj hnt2]
        calc (1 - price d) ^ x + (budget 0 x - (1 - price d) ^ x + (1 - budget 0 x))
            = ((1 - price d) ^ x + (budget 0 x - (1 - price d) ^ x)) + (1 - budget 0 x) := by ring
          _ = budget 0 x + (1 - budget 0 x) := by rw [add_tsub_cancel_of_le hlt]
          _ = 1 := add_tsub_cancel_of_le hB1
          _ = (1 - price d) ^ x + (1 - (1 - price d) ^ x) := (add_tsub_cancel_of_le h1).symm
    rw [hsub_eq]
    by_cases hP1 : 1 ≤ price d
    · have hge1 : 1 ≤ (price d - b_star) / (1 - b_star) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl h1b_pos) (Or.inl h1b_nt), one_mul]
        exact tsub_le_tsub_right hP1 b_star
      rw [tsub_eq_zero_of_le hge1]
      cases x with
      | zero => rw [pow_zero, tsub_eq_zero_of_le hB1]; exact bot_le
      | succ n =>
          rw [zero_pow (Nat.succ_ne_zero n), tsub_zero, mul_one]
          exact tsub_le_self
    · have hPlt : price d < 1 := lt_of_not_ge hP1
      have hs_le : (price d - b_star) / (1 - b_star) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl h1b_pos) (Or.inl h1b_nt), one_mul]
        exact tsub_le_tsub_right hPlt.le b_star
      have hfac : (1 - b_star) * (1 - (price d - b_star) / (1 - b_star)) = 1 - price d := by
        rw [ENNReal.mul_sub (fun _ _ => h1b_nt), mul_one, ENNReal.mul_div_cancel h1b_pos h1b_nt]
        have h1 : (1 - price d) + (price d - b_star) = 1 - b_star := by
          refine ENNReal.eq_sub_of_add_eq hb_nt ?_
          calc (1 - price d) + (price d - b_star) + b_star = (1 - price d) + ((price d - b_star) + b_star) := by ring
            _ = (1 - price d) + price d := by rw [tsub_add_cancel_of_le hbP]
            _ = 1 := tsub_add_cancel_of_le hPlt.le
        exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hP_nt tsub_le_self) h1).symm
      have hpow : budget 0 x * (1 - (price d - b_star) / (1 - b_star)) ^ x ≤ (1 - price d) ^ x := by
        rw [← hfac, mul_pow]
        exact mul_le_mul_left hB_le _
      rw [ENNReal.mul_sub (fun _ _ => hB_nt), mul_one]
      exact tsub_le_tsub_left hpow (budget 0 x)

/-- Strictly sound, zero-subtraction 3-line linear lower bound on `bellmanDelta s_cap B_min x P C`! -/
theorem bellmanDelta_ge_linear {x : ℕ} (hx1 : 1 ≤ x) (hx : (x : ℝ) < spaceReal)
    {s_cap B_min P C P_lo w_lo Z0 r_eff expF : ℝ≥0∞}
    (hB_le : B_min ≤ budget 0 x)
    (hPw : P_lo + w_lo = 2 * ν)
    (_hw_pos : 0 < w_lo) (hw_nt : w_lo ≠ ⊤)
    (hZ0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * w_lo ≤ Z0)
    (hZ0_pos : 0 < Z0) (hZ0_nt : Z0 ≠ ⊤)
    (hr_cap : r_eff * B_min ≤ s_cap) (hr1 : r_eff ≤ 1)
    (hr_lt : 2 * ν - r_eff * ν < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal))
    (_hr_le2 : r_eff * ν ≤ 2 * ν)
    (hexp1 : expF ≤ 1)
    (hexp : expF ≤ 1 - (1 - (r_eff * ν * Z0) / w_lo) ^ (x - 1)) :
    B_min * (w_lo / Z0) * expF ≤
      bellmanDelta s_cap B_min x P C +
        B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
          (w_lo / Z0) * ((if 2 * ν < P + r_eff * ν then 1 else 0) + (if 1 < P + C then 1 else 0))) := by
  have hB1 : B_min ≤ 1 := hB_le.trans (budget_le_one 0 x (by simpa using hx))
  have hB_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
  by_cases hB0 : B_min = 0
  · subst hB0; simp
  by_cases hx_eq1 : x = 1
  · subst hx_eq1
    have h0 : expF = 0 := le_antisymm (by simpa using hexp) bot_le
    rw [h0]; simp
  have hx2 : 2 ≤ x := by omega
  by_cases hbad1 : 2 * ν < P + r_eff * ν
  · rw [ite_eq_left hbad1]
    calc B_min * (w_lo / Z0) * expF
        = B_min * expF * ((w_lo / Z0) * 1) := by ring
      _ ≤ B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
            (w_lo / Z0) * (1 + if 1 < P + C then 1 else 0)) := by
          refine mul_le_mul_right ?_ _
          exact le_add_self.trans' (mul_le_mul_right le_self_add _)
      _ ≤ _ := le_add_self
  by_cases hbad2 : 1 < P + C
  · rw [ite_eq_left hbad2]
    calc B_min * (w_lo / Z0) * expF
        = B_min * expF * ((w_lo / Z0) * 1) := by ring
      _ ≤ B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
            (w_lo / Z0) * ((if 2 * ν < P + r_eff * ν then 1 else 0) + 1)) := by
          refine mul_le_mul_right ?_ _
          exact le_add_self.trans' (mul_le_mul_right le_add_self _)
      _ ≤ _ := le_add_self
  -- Good case: `P + r_eff * ν ≤ 2 * ν` and `P + C ≤ 1`!
  have hP_le : P + r_eff * ν ≤ 2 * ν := le_of_not_gt hbad1
  have hPC1 : P + C ≤ 1 := le_of_not_gt hbad2
  have hnu_nt : ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [nu_eq_one_div_space, ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl (by unfold space; simp)),
      one_mul]; unfold space; exact_mod_cast Nat.one_le_two_pow)
  have hP_lt : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal) := by
    have hP_le' : P ≤ 2 * ν - r_eff * ν := ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hr1) hnu_nt) hP_le
    exact lt_of_le_of_lt hP_le' hr_lt
  have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP_lt.trans ENNReal.ofReal_lt_top)
  have hPC_nt : P + C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hPC1
  set M_bar : ℝ≥0∞ := B_min * (w_lo / Z0) with hM_bar
  set M_eff : ℝ≥0∞ := if P + C = 0 then M_bar else min M_bar (B_min * (2 * ν - P) / (P + C)) with hM_eff
  have hM_eff_le_bar : M_eff ≤ M_bar := by
    rw [hM_eff]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hM_bar_nt : M_bar ≠ ⊤ := ENNReal.mul_ne_top hB_nt (ENNReal.div_ne_top hw_nt hZ0_pos.ne')
  have hM_eff_nt : M_eff ≠ ⊤ := ne_top_of_le_ne_top hM_bar_nt hM_eff_le_bar
  -- Step A: `M_eff * expF ≤ bellmanDelta s_cap B_min x P C`!
  have hA : M_eff * expF ≤ bellmanDelta s_cap B_min x P C := by
    by_cases hM0 : M_eff = 0
    · rw [hM0, zero_mul]; exact bot_le
    have hM0_pos : 0 < M_eff := pos_iff_ne_zero.2 hM0
    have hM0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M_eff ≤ B_min := by
      calc ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M_eff
          ≤ ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M_bar := mul_le_mul_right hM_eff_le_bar _
        _ = B_min * (((neighborBound + 1 : ℕ) : ℝ≥0∞) * w_lo / Z0) := by
              rw [hM_bar, ← mul_assoc, mul_comm _ B_min, mul_assoc, mul_div_assoc]
        _ ≤ B_min * (Z0 / Z0) := mul_le_mul_right (ENNReal.div_le_div_right hZ0_cap Z0) B_min
        _ = B_min := by rw [ENNReal.div_self hZ0_pos.ne' hZ0_nt, mul_one]
    have hZ_le : (B_min + M_eff) * P + M_eff * C ≤ B_min * (2 * ν) := by
      have h1 : M_eff * (P + C) ≤ B_min * (2 * ν - P) := by
        rw [hM_eff]; split_ifs with hPC0
        · rw [hPC0, mul_zero]; exact bot_le
        · calc min M_bar (B_min * (2 * ν - P) / (P + C)) * (P + C)
              ≤ (B_min * (2 * ν - P) / (P + C)) * (P + C) := mul_le_mul_left (min_le_right _ _) _
            _ = B_min * (2 * ν - P) := ENNReal.div_mul_cancel hPC0 hPC_nt
      have hP2nu : P ≤ 2 * ν := le_self_add.trans hP_le
      calc (B_min + M_eff) * P + M_eff * C
          = B_min * P + M_eff * (P + C) := by ring
        _ ≤ B_min * P + B_min * (2 * ν - P) := add_le_add le_rfl h1
        _ = B_min * (P + (2 * ν - P)) := by ring
        _ = B_min * (2 * ν) := by rw [add_tsub_cancel_of_le hP2nu]
    by_cases hα : r_eff * B_min * ν ≤ M_eff
    · have hα1 : (r_eff * B_min * ν) / M_eff ≤ 1 :=
        (ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hM_eff_nt)).2 (by simpa using hα)
      have hbd := bellmanDelta_ge_exp hx hB_le hM0_pos hM_eff_nt hM0_cap hr_cap hr1 hP_lt hP_le hZ_le hPC1 hα1 x hx1 le_rfl
      refine le_trans ?_ hbd
      refine mul_le_mul_right (hexp.trans (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left ?_ 1) (x - 1)) 1)) M_eff
      -- `(r_eff * ν * Z0) / w_lo = (r_eff * B_min * ν) / M_bar ≤ (r_eff * B_min * ν) / M_eff`
      have hbar_eq : (r_eff * B_min * ν) / M_bar = (r_eff * ν * Z0) / w_lo := by
        rw [hM_bar, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hB0) (Or.inl hB_nt),
          ENNReal.inv_div (Or.inl hZ0_nt) (Or.inl hZ0_pos.ne')]
        calc (B_min⁻¹ * (Z0 / w_lo)) * (r_eff * B_min * ν)
            = (B_min⁻¹ * B_min) * (r_eff * ν * (Z0 / w_lo)) := by ring
          _ = 1 * (r_eff * ν * (Z0 / w_lo)) := by rw [ENNReal.inv_mul_cancel hB0 hB_nt]
          _ = (r_eff * ν * Z0) / w_lo := by rw [one_mul, mul_div_assoc]
      rw [← hbar_eq]
      exact ENNReal.div_le_div_left hM_eff_le_bar _
    · -- `M_eff < r_eff * B_min * ν`: shrink `r_eff` to `r' := M_eff / (B_min * ν)`!
      have hlt : M_eff < r_eff * B_min * ν := lt_of_not_ge hα
      have hnu_pos : ν ≠ 0 := by
        rw [nu_eq_one_div_space]; exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, by unfold space; simp⟩
      have hBnu_pos : B_min * ν ≠ 0 := mul_ne_zero hB0 hnu_pos
      have hBnu_nt : B_min * ν ≠ ⊤ := ENNReal.mul_ne_top hB_nt hnu_nt
      set r' : ℝ≥0∞ := M_eff / (B_min * ν) with hr'
      have hr'_le : r' ≤ r_eff := by
        rw [hr', ENNReal.div_le_iff_le_mul (Or.inl hBnu_pos) (Or.inl hBnu_nt)]
        exact hlt.le.trans_eq (by ring)
      have hr'_mul : r' * B_min * ν = M_eff := by
        calc r' * B_min * ν = (M_eff / (B_min * ν)) * (B_min * ν) := by rw [hr']; ring
          _ = M_eff := ENNReal.div_mul_cancel hBnu_pos hBnu_nt
      have hα1' : (r' * B_min * ν) / M_eff = 1 := by rw [hr'_mul, ENNReal.div_self hM0 hM_eff_nt]
      have hbd := bellmanDelta_ge_exp hx hB_le hM0_pos hM_eff_nt hM0_cap
        ((mul_le_mul_left hr'_le B_min).trans hr_cap) (hr'_le.trans hr1) hP_lt
        ((add_le_add le_rfl (mul_le_mul_left hr'_le ν)).trans hP_le) hZ_le hPC1 hα1'.le x hx1 le_rfl
      rw [hα1', tsub_self, zero_pow (by omega : x - 1 ≠ 0), tsub_zero, mul_one] at hbd
      exact (mul_le_of_le_one_right' hexp1).trans hbd
  -- Step B: Pointwise algebraic lower bound `M_bar ≤ M_eff + B_min * ((P - P_lo) / Z0 + (w_lo / Z0^2) * ((P + C) - Z0))`!
  have hB : M_bar ≤ M_eff + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) := by
    rw [hM_eff]
    split_ifs with hPC0
    · exact le_self_add
    · by_cases hmin : M_bar ≤ B_min * (2 * ν - P) / (P + C)
      · rw [min_eq_left hmin]; exact le_self_add
      · rw [min_eq_right (le_of_not_ge hmin)]
        have hP2nu : P ≤ 2 * ν := le_self_add.trans hP_le
        have hw_tri : w_lo ≤ (2 * ν - P) + (P - P_lo) := by
          have hP_lo_nt : P_lo ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hnu_nt) (le_self_add.trans hPw.le)
          have hw_eq : w_lo = 2 * ν - P_lo := ENNReal.eq_sub_of_add_eq hP_lo_nt (by rw [add_comm]; exact hPw)
          by_cases hPP : P ≤ P_lo
          · rw [hw_eq]; exact (tsub_le_tsub_left hPP _).trans le_self_add
          · have hlt' : P_lo ≤ P := le_of_not_ge hPP
            have h1 : (2 * ν - P) + (P - P_lo) = 2 * ν - P_lo := by
              refine ENNReal.eq_sub_of_add_eq hP_lo_nt ?_
              calc (2 * ν - P) + (P - P_lo) + P_lo = (2 * ν - P) + ((P - P_lo) + P_lo) := by ring
                _ = (2 * ν - P) + P := by rw [tsub_add_cancel_of_le hlt']
                _ = 2 * ν := tsub_add_cancel_of_le hP2nu
            rw [h1, ← hw_eq]
        by_cases hZle : P + C ≤ Z0
        · -- Subcase 1: `P + C ≤ Z0`
          calc M_bar = B_min * (w_lo / Z0) := rfl
            _ ≤ B_min * (((2 * ν - P) + (P - P_lo)) / Z0) :=
                mul_le_mul_right (ENNReal.div_le_div_right hw_tri Z0) B_min
            _ = B_min * ((2 * ν - P) / Z0) + B_min * ((P - P_lo) / Z0) := by
                rw [ENNReal.add_div, mul_add]
            _ ≤ B_min * (2 * ν - P) / (P + C) + B_min * ((P - P_lo) / Z0) := by
                refine add_le_add ?_ le_rfl
                rw [← mul_div_assoc]; exact ENNReal.div_le_div_left hZle _
            _ ≤ B_min * (2 * ν - P) / (P + C) + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) :=
                add_le_add le_rfl (mul_le_mul_right le_self_add _)
        · -- Subcase 2: `Z0 < P + C`
          have hZlt : Z0 ≤ P + C := le_of_not_ge hZle
          have hZ2_pos : Z0 ^ 2 ≠ 0 := pow_ne_zero 2 hZ0_pos.ne'
          have hZ2_nt : Z0 ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hZ0_nt
          have hden_pos : Z0 ^ 2 * (P + C) ≠ 0 := mul_ne_zero hZ2_pos hPC0
          have hden_nt : Z0 ^ 2 * (P + C) ≠ ⊤ := ENNReal.mul_ne_top hZ2_nt hPC_nt
          have hmain : w_lo / Z0 ≤ (2 * ν - P) / (P + C) + (P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) := by
            rw [← ENNReal.mul_le_mul_iff_left hden_pos hden_nt]
            have hL : (w_lo / Z0) * (Z0 ^ 2 * (P + C)) = w_lo * Z0 * (P + C) := by
              calc (w_lo / Z0) * (Z0 ^ 2 * (P + C))
                  = ((w_lo / Z0) * Z0) * (Z0 * (P + C)) := by rw [sq]; ring
                _ = w_lo * Z0 * (P + C) := by rw [ENNReal.div_mul_cancel hZ0_pos.ne' hZ0_nt]; ring
            have hR1 : ((2 * ν - P) / (P + C)) * (Z0 ^ 2 * (P + C)) = (2 * ν - P) * Z0 ^ 2 := by
              calc ((2 * ν - P) / (P + C)) * (Z0 ^ 2 * (P + C))
                  = ((2 * ν - P) / (P + C) * (P + C)) * Z0 ^ 2 := by ring
                _ = (2 * ν - P) * Z0 ^ 2 := by rw [ENNReal.div_mul_cancel hPC0 hPC_nt]
            have hR2 : ((P - P_lo) / Z0) * (Z0 ^ 2 * (P + C)) = (P - P_lo) * Z0 * (P + C) := by
              calc ((P - P_lo) / Z0) * (Z0 ^ 2 * (P + C))
                  = (((P - P_lo) / Z0) * Z0) * (Z0 * (P + C)) := by rw [sq]; ring
                _ = (P - P_lo) * Z0 * (P + C) := by rw [ENNReal.div_mul_cancel hZ0_pos.ne' hZ0_nt]; ring
            have hR3 : ((w_lo / Z0 ^ 2) * ((P + C) - Z0)) * (Z0 ^ 2 * (P + C)) = w_lo * ((P + C) - Z0) * (P + C) := by
              calc ((w_lo / Z0 ^ 2) * ((P + C) - Z0)) * (Z0 ^ 2 * (P + C))
                  = ((w_lo / Z0 ^ 2) * Z0 ^ 2) * (((P + C) - Z0) * (P + C)) := by ring
                _ = w_lo * ((P + C) - Z0) * (P + C) := by rw [ENNReal.div_mul_cancel hZ2_pos hZ2_nt]; ring
            rw [hL, add_mul, add_mul, hR1, hR2, hR3]
            have hstep1 : w_lo * Z0 ^ 2 ≤ (2 * ν - P) * Z0 ^ 2 + (P - P_lo) * Z0 * (P + C) := by
              calc w_lo * Z0 ^ 2 ≤ ((2 * ν - P) + (P - P_lo)) * Z0 ^ 2 := mul_le_mul_left hw_tri _
                _ = (2 * ν - P) * Z0 ^ 2 + (P - P_lo) * Z0 * Z0 := by rw [add_mul, sq]; ring
                _ ≤ (2 * ν - P) * Z0 ^ 2 + (P - P_lo) * Z0 * (P + C) :=
                    add_le_add le_rfl (mul_le_mul_right hZlt _)
            have hstep2 : w_lo * Z0 * (P + C) ≤ w_lo * Z0 ^ 2 + w_lo * ((P + C) - Z0) * (P + C) := by
              calc w_lo * Z0 * (P + C)
                  = w_lo * Z0 * (Z0 + ((P + C) - Z0)) := by rw [add_tsub_cancel_of_le hZlt]
                _ = w_lo * Z0 ^ 2 + w_lo * ((P + C) - Z0) * Z0 := by rw [sq]; ring
                _ ≤ w_lo * Z0 ^ 2 + w_lo * ((P + C) - Z0) * (P + C) :=
                    add_le_add le_rfl (mul_le_mul_right hZlt _)
            exact hstep2.trans (add_le_add hstep1 le_rfl)
          calc M_bar = B_min * (w_lo / Z0) := rfl
            _ ≤ B_min * ((2 * ν - P) / (P + C) + (P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) :=
                mul_le_mul_right hmain B_min
            _ = B_min * (2 * ν - P) / (P + C) + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) := by
                rw [mul_add, mul_add, mul_div_assoc, add_assoc, ← mul_add]
  -- Combine Step A and Step B!
  calc B_min * (w_lo / Z0) * expF = M_bar * expF := rfl
    _ ≤ (M_eff + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0))) * expF :=
        mul_le_mul_left hB expF
    _ = M_eff * expF + B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) := by ring
    _ ≤ bellmanDelta s_cap B_min x P C +
          B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
            (w_lo / Z0) * ((if 2 * ν < P + r_eff * ν then 1 else 0) + (if 1 < P + C then 1 else 0))) :=
        add_le_add hA (mul_le_mul_right le_self_add _)

/-- Clean linear-hinge upper bound on `hExtraRate`! -/
theorem hExtraRate_le {x Lmax : ℕ} {s_cap B_min covCap C_0 P_1 : ℝ≥0∞}
    (hcov0 : (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
      (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * C_0 ≤ covCap)
    (hB_gap : covCap + s_cap + 2 * deltaCap B_min ≤ wMinOf x * probeFactor x * budget 0 x)
    (hP_gap : covCap + s_cap + 2 * deltaCap B_min + wMinOf x * probeFactor x * ((x : ℝ≥0∞) * P_1) ≤
      wMinOf x * probeFactor x)
    (hw1 : wMinOf x * probeFactor x ≤ 1)
    (d : Multiset View) :
    hExtraRate x Lmax s_cap B_min covCap d ≤
      (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * (priceNear d - C_0) +
        (x : ℝ≥0∞) * (price d - P_1) := by
  set L0 := (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν
  set αC := (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹
  set w := wMinOf x * probeFactor x
  have hL_le : L0 + αC * priceNear d ≤ covCap + αC * (priceNear d - C_0) := by
    calc L0 + αC * priceNear d
        ≤ L0 + αC * (C_0 + (priceNear d - C_0)) := add_le_add le_rfl (mul_le_mul_right le_add_tsub _)
      _ = (L0 + αC * C_0) + αC * (priceNear d - C_0) := by ring
      _ ≤ covCap + αC * (priceNear d - C_0) := add_le_add hcov0 le_rfl
  unfold hExtraRate
  refine max_le ?_ ?_
  · -- Branch 1
    refine tsub_le_iff_left.2 ?_
    have h1 : L0 + αC * priceNear d + s_cap + 2 * deltaCap B_min ≤
        (covCap + s_cap + 2 * deltaCap B_min) + αC * (priceNear d - C_0) := by
      calc L0 + αC * priceNear d + s_cap + 2 * deltaCap B_min
          ≤ (covCap + αC * (priceNear d - C_0)) + s_cap + 2 * deltaCap B_min :=
            add_le_add (add_le_add hL_le le_rfl) le_rfl
        _ = _ := by ring
    refine h1.trans ?_
    unfold bellmanA
    by_cases hle : budget 0 x ≤ (1 - price d) ^ x
    · rw [min_eq_left hle]
      calc (covCap + s_cap + 2 * deltaCap B_min) + αC * (priceNear d - C_0)
          ≤ w * budget 0 x + αC * (priceNear d - C_0) := add_le_add hB_gap le_rfl
        _ ≤ w * budget 0 x + (αC * (priceNear d - C_0) + (x : ℝ≥0∞) * (price d - P_1)) :=
            add_le_add le_rfl le_self_add
    · rw [min_eq_right (le_of_not_ge hle)]
      have hpow : 1 ≤ (1 - price d) ^ x + (x : ℝ≥0∞) * price d := by
        have h1' := one_sub_pow_le_mul (price d) x
        exact (tsub_le_iff_left.1 h1')
      have hw_nt : w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw1
      have hkey : covCap + s_cap + 2 * deltaCap B_min ≤ w * (1 - price d) ^ x + (x : ℝ≥0∞) * (price d - P_1) := by
        by_cases hPP : price d ≤ P_1
        · have h : covCap + s_cap + 2 * deltaCap B_min + w * ((x : ℝ≥0∞) * P_1) ≤
              w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * P_1) := by
            calc covCap + s_cap + 2 * deltaCap B_min + w * ((x : ℝ≥0∞) * P_1)
                ≤ w * 1 := by simpa using hP_gap
              _ ≤ w * ((1 - price d) ^ x + (x : ℝ≥0∞) * price d) := mul_le_mul_right hpow w
              _ = w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * price d) := mul_add _ _ _
              _ ≤ w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * P_1) :=
                  add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hPP _) w)
          have hnt : w * ((x : ℝ≥0∞) * P_1) ≠ ⊤ :=
            ne_top_of_le_ne_top hw_nt (le_add_self.trans hP_gap)
          exact ((ENNReal.add_le_add_iff_right hnt).1 h).trans le_self_add
        · have hlt' : P_1 ≤ price d := le_of_not_ge hPP
          have hnt : w * ((x : ℝ≥0∞) * P_1) ≠ ⊤ :=
            ne_top_of_le_ne_top hw_nt (le_add_self.trans hP_gap)
          rw [← ENNReal.add_le_add_iff_right hnt]
          calc covCap + s_cap + 2 * deltaCap B_min + w * ((x : ℝ≥0∞) * P_1)
              ≤ w * 1 := by simpa using hP_gap
            _ ≤ w * ((1 - price d) ^ x + (x : ℝ≥0∞) * price d) := mul_le_mul_right hpow w
            _ = w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * (P_1 + (price d - P_1))) := by
                rw [mul_add, add_tsub_cancel_of_le hlt']
            _ = w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * (price d - P_1)) + w * ((x : ℝ≥0∞) * P_1) := by ring
            _ ≤ w * (1 - price d) ^ x + (x : ℝ≥0∞) * (price d - P_1) + w * ((x : ℝ≥0∞) * P_1) :=
                add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' hw1)) le_rfl
      calc (covCap + s_cap + 2 * deltaCap B_min) + αC * (priceNear d - C_0)
          ≤ (w * (1 - price d) ^ x + (x : ℝ≥0∞) * (price d - P_1)) + αC * (priceNear d - C_0) :=
            add_le_add hkey le_rfl
        _ = w * (1 - price d) ^ x + (αC * (priceNear d - C_0) + (x : ℝ≥0∞) * (price d - P_1)) := by ring
  · -- Branch 2
    refine tsub_le_iff_left.2 ?_
    exact hL_le.trans (add_le_add le_rfl le_self_add)

end BellmanLinearAndSplit

/-! ### Section 5: Moments (`yZ`), Quadratic MGF, Antitone ClassLaw, and Cell Chernoff Bounds -/

section CellChernoff

attribute [local instance] Classical.propDecidable

variable [Params]

/-- Combined per-index mark value `yZ Ms := yM Ms + yNU Ms`. -/
noncomputable def yZ (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ := yM Ms + yNU Ms

theorem avgN_yM_mul_yN (n : ℕ) :
    avgN (fun Ms => yM Ms * yNU Ms) n 0 =
      (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) := by
  have h1 : (fun Ms => yM Ms * yNU Ms) =
      fun Ms => ∑ κ : FTree, ∏ κ' : FTree, (φF (Ms.map fun m => m κ') * nearFactorU κ κ' (Ms.map fun m => m κ')) := by
    funext Ms; unfold yM yNU; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ => (Finset.prod_mul_distrib).symm
  rw [h1, avgN_sum_finU]
  have hterm : ∀ κ : FTree, avgN (fun (Ms : Multiset (FTree → FLeaf)) => ∏ κ' : FTree, (φF (Ms.map fun m => m κ') * nearFactorU κ κ' (Ms.map fun m => m κ'))) n 0 =
      ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) := by
    intro κ
    rw [avgN_prod_coords (fun κ' Xs => φF Xs * nearFactorU κ κ' Xs) n 0]
    simp only [Multiset.map_zero]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
    have hself : avgN (fun Xs => φF Xs * nearFactorU κ κ Xs) n 0 = ENNReal.ofReal (Ψ1R n) := by
      have : (fun Xs => φF Xs * nearFactorU κ κ Xs) = φF := funext fun Xs => by rw [nearFactorU_self, mul_one]
      rw [this, avgN_φF]
    have hother : ∀ κ' ∈ Finset.univ.erase κ, avgN (fun Xs => φF Xs * nearFactorU κ κ' Xs) n 0 = ENNReal.ofReal (Ψ2R n) := by
      intro κ' hκ'
      have : (fun Xs => φF Xs * nearFactorU κ κ' Xs) = fun Xs => φF Xs ^ 2 :=
        funext fun Xs => by rw [nearFactorU_of_ne (Finset.ne_of_mem_erase hκ'), sq]
      rw [this, avgN_φF_sq]
    rw [hself, Finset.prod_congr rfl hother, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_ftree]
  rw [Finset.sum_congr rfl fun κ _ => hterm κ, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul, mul_assoc]

theorem avgN_yN_sq (n : ℕ) (_hk2 : 2 ≤ forsTrees) :
    avgN (fun Ms => yNU Ms ^ 2) n 0 =
      (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
        ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
          ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
  have hsq : (fun Ms => yNU Ms ^ 2) =
      fun Ms => ∑ κ₁ : FTree, ∑ κ₂ : FTree,
        ∏ κ' : FTree, (nearFactorU κ₁ κ' (Ms.map fun m => m κ') * nearFactorU κ₂ κ' (Ms.map fun m => m κ')) := by
    funext Ms; unfold yNU; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ₂ _ => (Finset.prod_mul_distrib).symm
  rw [hsq, avgN_sum_finU]
  have hinner : ∀ κ₁ : FTree,
      avgN (fun (Ms : Multiset (FTree → FLeaf)) => ∑ κ₂ : FTree, ∏ κ' : FTree,
          (nearFactorU κ₁ κ' (Ms.map fun m => m κ') * nearFactorU κ₂ κ' (Ms.map fun m => m κ'))) n 0 =
        ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
          ((forsTrees - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
    intro κ₁
    rw [avgN_sum_finU, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ κ₁)]
    congr 1
    · rw [avgN_prod_coords (fun κ' Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₁ κ' Xs) n 0]
      simp only [Multiset.map_zero]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁)]
      have hself : avgN (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₁ κ₁ Xs) n 0 = 1 := by
        have : (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₁ κ₁ Xs) = fun _ => 1 :=
          funext fun Xs => by rw [nearFactorU_self, mul_one]
        rw [this, avgN_const]
      have hother : ∀ κ' ∈ Finset.univ.erase κ₁,
          avgN (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₁ κ' Xs) n 0 = ENNReal.ofReal (Ψ2R n) := by
        intro κ' hκ'
        have : (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₁ κ' Xs) = fun Xs => φF Xs ^ 2 :=
          funext fun Xs => by rw [nearFactorU_of_ne (Finset.ne_of_mem_erase hκ'), sq]
        rw [this, avgN_φF_sq]
      rw [hself, one_mul, Finset.prod_congr rfl hother, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_ftree]
    · have hne_term : ∀ κ₂ ∈ Finset.univ.erase κ₁,
          avgN (fun (Ms : Multiset (FTree → FLeaf)) => ∏ κ' : FTree, (nearFactorU κ₁ κ' (Ms.map fun m => m κ') * nearFactorU κ₂ κ' (Ms.map fun m => m κ'))) n 0 =
            ENNReal.ofReal (Ψ1R n) ^ 2 * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
        intro κ₂ hκ₂
        have hne12 : κ₂ ≠ κ₁ := Finset.ne_of_mem_erase hκ₂
        rw [avgN_prod_coords (fun κ' Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₂ κ' Xs) n 0]
        simp only [Multiset.map_zero]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁),
          ← Finset.mul_prod_erase (Finset.univ.erase κ₁) _ hκ₂]
        have h1 : avgN (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₂ κ₁ Xs) n 0 = ENNReal.ofReal (Ψ1R n) := by
          have : (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₂ κ₁ Xs) = φF :=
            funext fun Xs => by rw [nearFactorU_self, one_mul, nearFactorU_of_ne hne12.symm]
          rw [this, avgN_φF]
        have h2 : avgN (fun Xs => nearFactorU κ₁ κ₂ Xs * nearFactorU κ₂ κ₂ Xs) n 0 = ENNReal.ofReal (Ψ1R n) := by
          have : (fun Xs => nearFactorU κ₁ κ₂ Xs * nearFactorU κ₂ κ₂ Xs) = φF :=
            funext fun Xs => by rw [nearFactorU_self, mul_one, nearFactorU_of_ne hne12]
          rw [this, avgN_φF]
        have h3 : ∀ κ' ∈ (Finset.univ.erase κ₁).erase κ₂,
            avgN (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₂ κ' Xs) n 0 = ENNReal.ofReal (Ψ2R n) := by
          intro κ' hκ'
          have hne2 : κ' ≠ κ₂ := Finset.ne_of_mem_erase hκ'
          have hne1 : κ' ≠ κ₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hκ')
          have : (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₂ κ' Xs) = fun Xs => φF Xs ^ 2 :=
            funext fun Xs => by rw [nearFactorU_of_ne hne1, nearFactorU_of_ne hne2, sq]
          rw [this, avgN_φF_sq]
        rw [h1, h2, Finset.prod_congr rfl h3, Finset.prod_const,
          Finset.card_erase_of_mem hκ₂, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, card_ftree, Nat.sub_sub]
        ring
      rw [Finset.sum_congr rfl hne_term, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_ftree, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun κ₁ _ => hinner κ₁, Finset.sum_const, Finset.card_univ, card_ftree,
    nsmul_eq_mul, mul_add, Nat.cast_mul]; ring

theorem avgN_yZ (n : ℕ) :
    avgN yZ n 0 = ENNReal.ofReal (Ψ1R n) ^ forsTrees +
      (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ (forsTrees - 1) := by
  unfold yZ
  rw [avgN_add, avgN_yM, avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul]

theorem avgN_yZ_sq (n : ℕ) (hk2 : 2 ≤ forsTrees) :
    avgN (fun Ms => yZ Ms ^ 2) n 0 =
      ENNReal.ofReal (Ψ2R n) ^ forsTrees +
        2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
        (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
        ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
          ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
  have hexp : (fun Ms => yZ Ms ^ 2) = fun Ms => yM Ms ^ 2 + 2 * (yM Ms * yNU Ms) + yNU Ms ^ 2 := by
    funext Ms; unfold yZ; ring
  rw [hexp, avgN_add, avgN_add, avgN_const_mul, avgN_yM_sq, avgN_yM_mul_yN, avgN_yN_sq n hk2]
  ring

theorem yN_toReal_le_card (Ms : Multiset (FTree → FLeaf)) :
    (yNU Ms).toReal ≤ (forsTrees : ℝ) * ((Ms.card : ℝ) / leavesR) ^ (forsTrees - 1) := by
  have h1 : yNU Ms ≤ ∑ _κ : FTree, (ENNReal.ofReal ((Ms.card : ℝ) / leavesR)) ^ (forsTrees - 1) := by
    unfold yNU
    refine Finset.sum_le_sum fun κ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ), nearFactorU_self, one_mul]
    calc ∏ κ' ∈ Finset.univ.erase κ, nearFactorU κ κ' (Ms.map fun m => m κ')
        ≤ ∏ _κ' ∈ Finset.univ.erase κ, ENNReal.ofReal ((Ms.card : ℝ) / leavesR) := by
          refine Finset.prod_le_prod fun κ' hκ' => ?_
          rw [nearFactorU_of_ne (Finset.ne_of_mem_erase hκ')]
          have hnt : φF (Ms.map fun m => m κ') ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (φF_le_one _)
          rw [← ENNReal.ofReal_toReal hnt, φF_toReal]
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ leavesR_pos.le)
          have := distinctD_le_card (Ms.map fun m => m κ')
          rw [Multiset.card_map] at this; exact_mod_cast this
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_ftree]
  have h2 : ∑ _κ : FTree, (ENNReal.ofReal ((Ms.card : ℝ) / leavesR)) ^ (forsTrees - 1) =
      ENNReal.ofReal ((forsTrees : ℝ) * ((Ms.card : ℝ) / leavesR) ^ (forsTrees - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) leavesR_pos.le)]
  rw [h2] at h1
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (div_nonneg (Nat.cast_nonneg _) leavesR_pos.le) _)) h1

theorem yZ_toReal_le_card (Ms : Multiset (FTree → FLeaf)) :
    (yZ Ms).toReal ≤ ((Ms.card : ℝ) / leavesR) ^ forsTrees +
      (forsTrees : ℝ) * ((Ms.card : ℝ) / leavesR) ^ (forsTrees - 1) := by
  unfold yZ
  have hM : yM Ms ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Ms)
  have hN : yNU Ms ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Ms)
  rw [ENNReal.toReal_add hM hN]
  exact add_le_add (yM_toReal_le_card Ms) (yN_toReal_le_card Ms)

/-- Pointwise quadratic upper bound for `exp(t * Y)` on `[0, M]` (`t ≥ 0, M > 0`). -/
theorem exp_le_quad_pos {t Y M : ℝ} (ht : 0 ≤ t) (hY0 : 0 ≤ Y) (hYM : Y ≤ M) (hM : 0 < M) :
    Real.exp (t * Y) ≤ 1 + t * Y + ((Real.exp (t * M) - 1 - t * M) / M ^ 2) * Y ^ 2 := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hY0' : Y = 0
  · subst hY0'; simp
  have hYpos : 0 < Y := lt_of_le_of_ne hY0 (Ne.symm hY0')
  -- Equivalently `(exp(t*Y) - 1 - t*Y) / (t*Y)^2 ≤ (exp(t*M) - 1 - t*M) / (t*M)^2`!
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → (Real.exp a - 1 - a) / a ^ 2 ≤ (Real.exp b - 1 - b) / b ^ 2 := by
    intro a b ha hab
    -- Show `f(u) = (exp u - 1 - u) / u^2` is monotone on `(0, ∞)` via `monotoneOn_of_deriv_nonneg`!
    have hnum_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ (u - 2) * Real.exp u + u + 2 := by
      intro u hu
      have hg1 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ (x - 1) * Real.exp x + 1 := by
        intro x hx
        have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun z => (z - 1) * Real.exp z + 1) (y * Real.exp y) y :=
          fun y _ => by
            have := ((hasDerivAt_id y).sub_const 1).mul (Real.hasDerivAt_exp y)
            simpa [sub_mul, one_mul, add_sub_cancel] using this.add_const 1
        have hmon : MonotoneOn (fun z => (z - 1) * Real.exp z + 1) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
            (fun y hy => (hd y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hy' : 0 < y := by rwa [interior_Ici] at hy
              rw [(hd y (Set.mem_Ici.2 hy'.le)).deriv]; positivity)
        have h0 := hmon (Set.mem_Ici.2 le_rfl) hx hx
        simpa using h0
      have hd2 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun z => (z - 2) * Real.exp z + z + 2) ((y - 1) * Real.exp y + 1) y :=
        fun y _ => by
          have := ((((hasDerivAt_id' y).sub_const 2).mul (Real.hasDerivAt_exp y)).add (hasDerivAt_id' y)).add_const 2
          convert this using 1; ring
      have hmon2 : MonotoneOn (fun z => (z - 2) * Real.exp z + z + 2) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun y hy => (hd2 y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hd2 y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' : 0 < y := by rwa [interior_Ici] at hy
            rw [(hd2 y (Set.mem_Ici.2 hy'.le)).deriv]; exact hg1 y hy'.le)
      have h0 := hmon2 (Set.mem_Ici.2 le_rfl) hu hu
      simpa using h0
    have hdf : ∀ y ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun u => (Real.exp u - 1 - u) / u ^ 2) (((y - 2) * Real.exp y + y + 2) / y ^ 3) y := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_gt hy
      have hd1 : HasDerivAt (fun u => Real.exp u - 1 - u) (Real.exp y - 1) y :=
        ((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)
      have hd2 : HasDerivAt (fun u => u ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y)
      convert hd1.div hd2 (pow_ne_zero 2 hy0) using 1
      field_simp [hy0]; ring
    have hmonf : MonotoneOn (fun u => (Real.exp u - 1 - u) / u ^ 2) (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun y hy => (hdf y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hdf y (by simpa using hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy' : 0 < y := by simpa using hy
          rw [(hdf y hy').deriv]
          exact div_nonneg (hnum_nn y hy'.le) (pow_nonneg hy'.le 3))
    exact hmonf ha (lt_of_lt_of_le ha hab) hab
  have h1 := hmono (t * Y) (t * M) (mul_pos htpos hYpos) (mul_le_mul_of_nonneg_left hYM ht)
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hY2 : 0 < Y ^ 2 := sq_pos_of_pos hYpos
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have h2 : (Real.exp (t * Y) - 1 - t * Y) / Y ^ 2 ≤ (Real.exp (t * M) - 1 - t * M) / M ^ 2 := by
    have h1' : (Real.exp (t * Y) - 1 - t * Y) / Y ^ 2 / t ^ 2 ≤ (Real.exp (t * M) - 1 - t * M) / M ^ 2 / t ^ 2 := by
      simpa [mul_pow, div_div, mul_comm] using h1
    exact (div_le_div_iff_of_pos_right ht2).1 h1'
  have h3 := (div_le_iff₀ hY2).1 h2
  linarith

/-- Pointwise quadratic upper bound for `exp(-z)` (`z ≥ 0`): `exp(-z) ≤ 1 - z + z^2 / 2`! -/
theorem exp_neg_le_quad {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (-1 + y + Real.exp (-y)) y := fun y _ => by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y) using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-y)) y := by
      have hcomp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-y) * (-1)) y :=
        HasDerivAt.comp y (Real.hasDerivAt_exp (-y)) (hasDerivAt_neg y)
      convert hcomp using 1; ring
    convert (h1.add h2).sub h3 using 1; ring
  have hmon : MonotoneOn (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : 0 < y := by rwa [interior_Ici] at hy
        rw [(hd y (Set.mem_Ici.2 hy'.le)).deriv]
        have := Real.add_one_le_exp (-y); linarith)
  have h0 := hmon (Set.mem_Ici.2 le_rfl) hz hz
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Antitone ClassLaw bound for `n ≥ 2` (exact on `v = 0, w < T`, bounded by `F 0` elsewhere)! -/
theorem avgN_classLaw_antitone (k a n T : ℕ) (hk : forsTrees = k) (ha : forsHeight = a) (hn : 2 ≤ n)
    (hT : T ≤ k) (F : ℝ → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFa : Antitone F) :
    avgN (fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))) n 0 ≤
      ENNReal.ofReal ((((List.range T).map fun w =>
          (lawWt k a n w 0 : ℝ) * F (κE.toReal * (lawY k n w 0 : ℝ) / (2 ^ a : ℝ) ^ k)).sum +
        (((2 ^ a) ^ (n * k) - ((List.range T).map fun w => lawWt k a n w 0).sum : ℕ) : ℝ) * F 0) /
        ((2 ^ a : ℝ) ^ (n * k))) := by
  subst hk ha
  have hn1 : 1 ≤ n := by omega
  set L : ℝ := (2 : ℝ) ^ forsHeight with hL
  have hL0 : 0 < L := by positivity
  let repA : ℕ → ℕ → ℝ := fun w v =>
    if w < T ∧ v = 0 then κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees else 0
  -- Pointwise upper bound using `clsPsi`!
  have hpt : ∀ Ms : Multiset (FTree → FLeaf), Ms.card = n →
      ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) ≤
        ∑ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset,
          ENNReal.ofReal (F (repA t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) := by
    intro Ms hMs
    have hD : ∀ κ, distinctD (Ms.map fun m => m κ) ≤ n := fun κ => by
      have := distinctD_le_card (Ms.map fun m => m κ); rwa [Multiset.card_map, hMs] at this
    set t := Finset.univ.filter fun κ => distinctD (Ms.map fun m => m κ) ≠ n
    set t2 := Finset.univ.filter fun κ =>
      distinctD (Ms.map fun m => m κ) ≠ n ∧ distinctD (Ms.map fun m => m κ) ≠ n - 1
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
    have hF : F (κE.toReal * (yM Ms).toReal) ≤ F (repA t.card t2.card) := by
      apply hFa
      dsimp only [repA]
      split_ifs with hcond
      · rcases hcond with ⟨_, hv0⟩
        have ht2_empty : t2 = ∅ := Finset.card_eq_zero.1 hv0
        have heq_d : ∀ κ : FTree, distinctD (Ms.map fun m => m κ) = if κ ∈ t then n - 1 else n := by
          intro κ
          by_cases h1 : κ ∈ t
          · rw [ite_eq_left h1]
            have hnot2 : κ ∉ t2 := by rw [ht2_empty]; exact Finset.notMem_empty κ
            simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hnot2
            by_contra hne; exact hnot2 ⟨h1, hne⟩
          · rw [ite_eq_right h1]
            simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1; exact h1
        have hY : lawY forsTrees n t.card 0 = ∏ κ : FTree, (if κ ∈ t then n - 1 else n) := by
          have := prod_three (M := ℕ) t ∅ (Finset.empty_subset t) n (n - 1) (n - 2)
          simp only [Finset.notMem_empty, ↓reduceIte, Finset.card_empty, pow_zero, one_mul, tsub_zero,
            card_ftree] at this
          rw [this, lawY]; simp; ring
        have hy : (yM Ms).toReal = (lawY forsTrees n t.card 0 : ℝ) / L ^ forsTrees := by
          unfold yM; rw [ENNReal.toReal_prod]
          calc ∏ κ, (φF (Ms.map fun m => m κ)).toReal
              = ∏ κ, ((distinctD (Ms.map fun m => m κ) : ℝ) / L) :=
                Finset.prod_congr rfl fun κ _ => by rw [φF_toReal, leavesR]
            _ = ∏ κ, (((if κ ∈ t then n - 1 else n : ℕ) : ℝ) / L) :=
                Finset.prod_congr rfl fun κ _ => by rw [heq_d κ]
            _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, card_ftree, hY, Nat.cast_prod]
        rw [hy, mul_div_assoc]
      · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))
        ≤ ENNReal.ofReal (F (repA t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) := by
          rw [hprod, mul_one]; exact ENNReal.ofReal_le_ofReal hF
      _ ≤ ∑ t2' ∈ t.powerset, ENNReal.ofReal (F (repA t.card t2'.card)) *
            ∏ κ, clsPsi n t t2' κ (Ms.map fun m => m κ) :=
          Finset.single_le_sum (f := fun t2' => ENNReal.ofReal (F (repA t.card t2'.card)) *
            ∏ κ, clsPsi n t t2' κ (Ms.map fun m => m κ)) (fun _ _ => bot_le) (Finset.mem_powerset.2 ht2)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun t' => ∑ t2' ∈ t'.powerset, ENNReal.ofReal (F (repA t'.card t2'.card)) *
            ∏ κ, clsPsi n t' t2' κ (Ms.map fun m => m κ)) (fun _ _ => bot_le)
            (Finset.mem_powerset.2 (Finset.subset_univ t))
  have h1 : avgN (fun Ms : Multiset (FTree → FLeaf) => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))) n 0 ≤
      avgN (fun Ms : Multiset (FTree → FLeaf) => ∑ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset,
        ENNReal.ofReal (F (repA t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ)) n 0 :=
    avgN_mono_card n 0 fun X hX => hpt X (by rw [hX, Multiset.card_zero, add_zero])
  refine h1.trans (le_of_eq ?_)
  simp only [avgN_finset_sum, avgN_const_mul, avgN_prod_coords, Multiset.map_zero]
  have hpsi : ∀ (t t2 : Finset FTree) (κ : FTree), avgN (clsPsi n t t2 κ) n 0 =
      if κ ∈ t2 then (lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n else if κ ∈ t then
        (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n else (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n := by
    intro t t2 κ; unfold clsPsi; split_ifs
    · exact avgN_clsI2 n hn1
    · exact avgN_clsI1 n hn1
    · exact avgN_clsI0 n
  simp only [hpsi]
  set G : ℕ → ℕ → ℝ≥0∞ := fun w v => ENNReal.ofReal (F (repA w v)) *
    (((lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ v * ((lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ (w - v) *
      ((lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ (forsTrees - w)) with hG
  have e0 : ∀ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset, ENNReal.ofReal (F (repA t.card t2.card)) *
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
  have hp : ∀ w v, v ≤ w → w ≤ forsTrees → forsTrees.choose w • (w.choose v • G w v) =
      (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (repA w v)) := by
    intro w v hvw hwk
    have e : (leafInv ^ n) ^ v * (leafInv ^ n) ^ (w - v) * (leafInv ^ n) ^ (forsTrees - w) =
        leafInv ^ (n * forsTrees) := by
      rw [← pow_add, ← pow_add, ← pow_mul]; congr 2; omega
    rw [hG, lawWt, chooseF_eq _ _ hwk, chooseF_eq _ _ hvw, ← e]
    simp only [nsmul_eq_mul, mul_pow]; push_cast; ring
  have hsum : ∀ w ∈ Finset.range (forsTrees + 1), forsTrees.choose w • ∑ v ∈ Finset.range (w + 1), w.choose v • G w v =
      ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
        ENNReal.ofReal (F (repA w v)) := by
    intro w hw; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv => hp w v (by have := Finset.mem_range.1 hv; omega)
      (by have := Finset.mem_range.1 hw; omega)
  rw [Finset.sum_congr rfl hsum]
  -- Split into `(w < T, v = 0)` and everything else (where `repA w v = 0`)!
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : T ≤ forsTrees + 1)]
  have hsplit_v : ∀ w ∈ Finset.range T,
      ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
          ENNReal.ofReal (F (repA w v)) =
        (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
            ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) +
          (∑ v ∈ Finset.Ico 1 (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞)) *
            leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0) := by
    intro w hw
    have hwT : w < T := Finset.mem_range.1 hw
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ w + 1), Finset.sum_range_one]
    congr 1
    · dsimp only [repA]; rw [ite_eq_left ⟨hwT, rfl⟩]
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v ≠ 0 := by have := (Finset.mem_Ico.1 hv).1; omega
      dsimp only [repA]; rw [ite_eq_right (fun h => hv0 h.2)]
  rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib, add_assoc]
  have hover : (∑ w ∈ Finset.range T, (∑ v ∈ Finset.Ico 1 (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞)) *
          leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0)) +
        (∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1),
          (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (repA w v))) =
      (((2 ^ forsHeight) ^ (n * forsTrees) - ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum : ℕ) : ℝ≥0∞) *
        leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0) := by
    have hhi : ∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1),
        (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (repA w v)) =
        (∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞)) *
          leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hwT : ¬ w < T := by have := (Finset.mem_Ico.1 hw).1; omega
      dsimp only [repA]; rw [ite_eq_right (fun h => hwT h.1)]
    rw [hhi, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]
    congr 2
    have htot := lawWt_total forsTrees n hn1
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : T ≤ forsTrees + 1)] at htot
    have hsplitN : ∑ w ∈ Finset.range T, ∑ v ∈ Finset.range (w + 1), lawWt forsTrees forsHeight n w v =
        (∑ w ∈ Finset.range T, lawWt forsTrees forsHeight n w 0) +
          ∑ w ∈ Finset.range T, ∑ v ∈ Finset.Ico 1 (w + 1), lawWt forsTrees forsHeight n w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ w + 1), Finset.sum_range_one]
    have hlist : ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum =
        ∑ w ∈ Finset.range T, lawWt forsTrees forsHeight n w 0 := by
      rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    have hnat : (∑ w ∈ Finset.range T, ∑ v ∈ Finset.Ico 1 (w + 1), lawWt forsTrees forsHeight n w v) +
        (∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1), lawWt forsTrees forsHeight n w v) =
        (2 ^ forsHeight) ^ (n * forsTrees) - ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum := by
      rw [hlist]; omega
    rw [← hnat]; push_cast; rfl
  rw [hover]
  have hLi : leafInv ^ (n * forsTrees) = ENNReal.ofReal (1 / L ^ (n * forsTrees)) := by
    rw [leafInv, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div, ← ENNReal.inv_pow,
      ENNReal.ofReal_pow hL0.le, hL, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    push_cast; rfl
  have hsum_eq : ∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
        ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) =
      ENNReal.ofReal ((((List.range T).map fun w =>
        (lawWt forsTrees forsHeight n w 0 : ℝ) * F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)).sum) /
        L ^ (n * forsTrees)) := by
    rw [hLi]
    have h1' : ∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) *
          ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) =
        ENNReal.ofReal (∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ) *
          F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hF0 _))]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) * ENNReal.ofReal (1 / L ^ (n * forsTrees)) *
            ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees))
        = (∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) *
            ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees))) *
            ENNReal.ofReal (1 / L ^ (n * forsTrees)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ENNReal.ofReal ((∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ) *
            F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) * (1 / L ^ (n * forsTrees))) := by
          rw [h1', ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hF0 _))]
      _ = _ := by
          congr 1; rw [mul_one_div, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  have hsum_nn : 0 ≤ ((List.range T).map fun w =>
      (lawWt forsTrees forsHeight n w 0 : ℝ) * F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)).sum /
      L ^ (n * forsTrees) :=
    div_nonneg (List.sum_nonneg fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx; exact mul_nonneg (Nat.cast_nonneg _) (hF0 _)) (by positivity)
  have hrem_nn : 0 ≤ (((2 ^ forsHeight) ^ (n * forsTrees) -
      ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum : ℕ) : ℝ) *
      (1 / L ^ (n * forsTrees)) * F 0 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hF0 0)
  rw [hsum_eq, hLi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (by positivity)),
    ← ENNReal.ofReal_add hsum_nn hrem_nn]
  congr 1; ring

/-- Positive-tail Chernoff hinge bound on `cellExpect μ c (fun d => (∑ l, ψ (marksAt l d)) - thr)`. -/
theorem cellExpect_hinge_pos (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (ψ : Multiset (FTree → FLeaf) → ℝ≥0∞) (hψ_nt : ∀ Xs, ψ Xs ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {thr : ℝ} (hthr : 0 ≤ thr) :
    cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) ≤
      ENNReal.ofReal (Real.exp (-t * thr - 1) / t) *
        (avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 6 0 ^ c.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 7 0 ^ c.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 8 0 ^ c.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 9 0 ^ c.2.2.2 *
         smAvg μ (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
  rw [← cellExpect_prod_marks μ c hc (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))),
    ← cellExpect_const_mul]
  refine cellExpect_mono μ c fun d => ?_
  have hsum_nt : (∑ l : Idx, ψ (marksAt l d)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hψ_nt _
  have hprod_eq : ∏ l : Idx, ENNReal.ofReal (Real.exp (t * (ψ (marksAt l d)).toReal)) =
      ENNReal.ofReal (Real.exp (t * (∑ l : Idx, ψ (marksAt l d)).toReal)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.mul_sum, ENNReal.toReal_sum (fun l _ => hψ_nt _)]
  rw [hprod_eq, ← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => rw [← ENNReal.ofReal_toReal hsum_nt, ← ENNReal.ofReal_sub _ hthr]
  refine ENNReal.ofReal_le_ofReal ?_
  set y := (∑ l : Idx, ψ (marksAt l d)).toReal
  have h1 := Real.add_one_le_exp (t * (y - thr) - 1)
  have h2 : t * (y - thr) ≤ Real.exp (t * (y - thr) - 1) := by linarith
  have h3 : y - thr ≤ Real.exp (t * (y - thr) - 1) / t := (le_div_iff₀ ht).2 (by linarith)
  have h4 : Real.exp (-t * thr - 1) / t * Real.exp (t * y) = Real.exp (t * (y - thr) - 1) / t := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  rw [h4]; exact h3

/-- Positive-tail Chernoff probability bound on `cellExpect μ c (fun d => if thr < ∑ l, ψ (marksAt l d) then 1 else 0)`. -/
theorem cellExpect_prob_pos (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (ψ : Multiset (FTree → FLeaf) → ℝ≥0∞) (hψ_nt : ∀ Xs, ψ Xs ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {thr : ℝ} (hthr : 0 ≤ thr) :
    cellExpect μ c (fun d => if ENNReal.ofReal thr < ∑ l : Idx, ψ (marksAt l d) then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-t * thr)) *
        (avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 6 0 ^ c.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 7 0 ^ c.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 8 0 ^ c.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 9 0 ^ c.2.2.2 *
         smAvg μ (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
  rw [← cellExpect_prod_marks μ c hc (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))),
    ← cellExpect_const_mul]
  refine cellExpect_mono μ c fun d => ?_
  have hsum_nt : (∑ l : Idx, ψ (marksAt l d)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hψ_nt _
  have hprod_eq : ∏ l : Idx, ENNReal.ofReal (Real.exp (t * (ψ (marksAt l d)).toReal)) =
      ENNReal.ofReal (Real.exp (t * (∑ l : Idx, ψ (marksAt l d)).toReal)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.mul_sum, ENNReal.toReal_sum (fun l _ => hψ_nt _)]
  rw [hprod_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  split_ifs with hlt
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hltR : thr < (∑ l : Idx, ψ (marksAt l d)).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hthr hsum_nt).1 hlt
    exact Real.one_le_exp (by nlinarith)
  · exact bot_le

/-- Negative-tail Chernoff hinge bound on `cellExpect μ c (fun d => (∑ l, ψ (marksAt l d)) - thr)`
via `(Y - thr)_+ ≤ (E[Y] - thr) + E[(thr - Y)_+]`! -/
theorem cellExpect_hinge_neg (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (ψ : Multiset (FTree → FLeaf) → ℝ≥0∞) (hψ_nt : ∀ Xs, ψ Xs ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {thr : ℝ} (_hthr : 0 ≤ thr) :
    cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) ≤
      (cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) +
        ENNReal.ofReal (Real.exp (t * thr - 1) / t) *
          (avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 6 0 ^ c.1 *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 7 0 ^ c.2.1 *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 8 0 ^ c.2.2.1 *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 9 0 ^ c.2.2.2 *
           smAvg μ (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
  have hneg : cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) ≤
      ENNReal.ofReal (Real.exp (t * thr - 1) / t) *
        (avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 6 0 ^ c.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 7 0 ^ c.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 8 0 ^ c.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 9 0 ^ c.2.2.2 *
         smAvg μ (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
    rw [← cellExpect_prod_marks μ c hc (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))),
      ← cellExpect_const_mul]
    refine cellExpect_mono μ c fun d => ?_
    have hsum_nt : (∑ l : Idx, ψ (marksAt l d)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hψ_nt _
    have hprod_eq : ∏ l : Idx, ENNReal.ofReal (Real.exp (-t * (ψ (marksAt l d)).toReal)) =
        ENNReal.ofReal (Real.exp (-t * (∑ l : Idx, ψ (marksAt l d)).toReal)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
        ← Finset.mul_sum, ENNReal.toReal_sum (fun l _ => hψ_nt _)]
    rw [hprod_eq, ← ENNReal.ofReal_mul (by positivity)]
    conv_lhs => rw [← ENNReal.ofReal_toReal hsum_nt, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    set y := (∑ l : Idx, ψ (marksAt l d)).toReal
    have h1 := Real.add_one_le_exp (t * (thr - y) - 1)
    have h2 : thr - y ≤ Real.exp (t * (thr - y) - 1) / t := (le_div_iff₀ ht).2 (by linarith)
    have h3 : Real.exp (t * thr - 1) / t * Real.exp (-t * y) = Real.exp (t * (thr - y) - 1) / t := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    rw [h3]; exact h2
  -- Pointwise identity: `(Y - thr) + thr = Y + (thr - Y)`!
  have hid : cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) + ENNReal.ofReal thr =
      cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) +
        cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) := by
    conv_lhs => arg 2; rw [← cellExpect_const μ c (ENNReal.ofReal thr)]
    rw [← cellExpect_add, ← cellExpect_add]
    congr 1; funext d
    by_cases hle : ENNReal.ofReal thr ≤ ∑ l : Idx, ψ (marksAt l d)
    · rw [tsub_add_cancel_of_le hle, tsub_eq_zero_of_le hle, add_zero]
    · have hlt := le_of_not_ge hle
      rw [tsub_eq_zero_of_le hlt, zero_add, add_tsub_cancel_of_le hlt]
  have h1 : cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) ≤
      (cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) +
        cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) := by
    refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top : ENNReal.ofReal thr ≠ ⊤)).1 ?_
    rw [hid]
    calc cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) +
            cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d))
        ≤ ((cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) + ENNReal.ofReal thr) +
            cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) :=
          add_le_add le_tsub_add le_rfl
      _ = _ := by ring
  exact h1.trans (add_le_add le_rfl hneg)

end CellChernoff

end leanSphincs.Security.Unified
