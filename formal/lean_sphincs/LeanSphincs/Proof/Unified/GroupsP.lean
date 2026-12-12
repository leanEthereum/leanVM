module

public import LeanSphincs.Proof.CoverPotential.OneCoin
public import LeanSphincs.Proof.LargeBudget.WeightedPotential

@[expose] public section

/-! `P`-indexed group operator (`grpP`, `grpAllP`, `termP`) for monotone functions
`F : List (Pair × View) → Multiset View → ℝ≥0∞`.
When the scan signer on message `m` hits a cached pair `(m, ρ)`, that pair becomes signed and is erased
from `P` while its view is disclosed into `d`. On a fresh digest query `p`, `probe_step_P` combines
the existing `creation_le` with `walk_hit_zero_le_fresh` to advance `F_r → F_{r+1}` up to the
tiny `O(landing * w * err)` cross-term (`~ 2^{-130} / 2^D` per query). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner ForsPotential
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

abbrev PV := Pair × View

def erasePair (P : List PV) (q : Pair) : List PV :=
  P.filter fun pv => decide (pv.1 ≠ q)

/-- Monotone in `P` (under subset), monotone in `d`, and bounded by `1`. -/
structure MonoP (F : List PV → Multiset View → ℝ≥0∞) : Prop where
  monoP : ∀ {P₁ P₂ : List PV}, (∀ x ∈ P₁, x ∈ P₂) → ∀ d, F P₁ d ≤ F P₂ d
  monoD : ∀ P, Monotone' (F P)
  le_one : ∀ P d, F P d ≤ 1

theorem MonoP.ne_top {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) (P : List PV) (d : Multiset View) :
    F P d ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hF.le_one P d)

theorem mem_erasePair_iff {P : List PV} {q : Pair} {x : PV} :
    x ∈ erasePair P q ↔ x ∈ P ∧ x.1 ≠ q := by
  simp [erasePair]

theorem erasePair_comm (P : List PV) (q₁ q₂ : Pair) (x : PV) :
    x ∈ erasePair (erasePair P q₁) q₂ ↔ x ∈ erasePair (erasePair P q₂) q₁ := by
  simp only [mem_erasePair_iff]
  tauto

theorem erasePair_cons_self (P : List PV) (p : Pair) (v : View) (hp : ∀ x ∈ P, x.1 ≠ p) (x : PV) :
    x ∈ erasePair ((p, v) :: P) p ↔ x ∈ P := by
  simp only [mem_erasePair_iff, List.mem_cons]
  constructor
  · rintro ⟨rfl | hx, hne⟩
    · exact absurd rfl hne
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, hp x hx⟩

theorem erasePair_cons_ne (P : List PV) (p q : Pair) (v : View) (hne : p ≠ q) (x : PV) :
    x ∈ erasePair ((p, v) :: P) q ↔ x ∈ (p, v) :: erasePair P q := by
  simp only [mem_erasePair_iff, List.mem_cons]
  constructor
  · rintro ⟨rfl | hx, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hq⟩
  · rintro (rfl | ⟨hx, hq⟩)
    · exact ⟨Or.inl rfl, hne⟩
    · exact ⟨Or.inr hx, hq⟩

/-! ### `walk_hit_zero_le_fresh`: stopping at `y` with payoff `0` is at most keeping `y` fresh -/

section WalkHitZero

variable {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (p : ℝ≥0∞)

theorem walk_hit_zero_le_fresh (st : α → LoopWalk.St) (item : α → ℝ≥0∞) (base fresh : ℝ≥0∞)
    (y : α) (hy : st y = .fresh) :
    ∀ (steps : ℕ) (r : α),
      walk σ p (Function.update st y .hit) (Function.update item y 0) fresh base steps r ≤
        walk σ p st item fresh base steps r
  | 0, _ => le_rfl
  | steps + 1, r => by
      simp only [walk]
      by_cases hry : r = y
      · subst hry
        simp only [Function.update_self]
        exact bot_le
      · simp only [Function.update_of_ne hry]
        cases st r with
        | hit => exact le_rfl
        | miss => exact walk_hit_zero_le_fresh st item base fresh y hy steps (σ r)
        | fresh =>
            exact add_le_add le_rfl
              (mul_le_mul_right (walk_hit_zero_le_fresh st item base fresh y hy steps (σ r)) _)

theorem gv_hit_zero_le_fresh (st : α → LoopWalk.St) (item : α → ℝ≥0∞) (base fresh : ℝ≥0∞)
    (y : α) (hy : st y = .fresh) (A : ℕ) :
    gv σ p (Function.update st y .hit) (Function.update item y 0) base fresh A ≤
      gv σ p st item base fresh A := by
  unfold gv
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hry : r = y
  · subst hry
    cases A with
    | zero => simp [walk_zero]
    | succ A =>
        rw [walk_succ_hit _ _ _ _ (Function.update_self ..), Function.update_self]
        exact bot_le
  · rw [Function.update_of_ne hry]
    exact walk_hit_zero_le_fresh σ p st item base (if st r = .fresh then base else fresh) y hy A r

end WalkHitZero

/-! ### `P`-indexed group operator `grpP` and `grpAllP` -/

section GrpP

variable (parameter : PublicParameter) (data : PublicData)

noncomputable def grpP (s : State) (m : Message) (F : List PV → Multiset View → ℝ≥0∞)
    (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    gv nextRand landing (stOf parameter data m s)
      (fun ρ => F (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
      (F P d)
      (freshAvg Finset.univ fun v => F P (d + {v}))
      digestAttemptLimit

noncomputable def grpAllP (s : State) : List Message → (List PV → Multiset View → ℝ≥0∞) →
    List PV → Multiset View → ℝ≥0∞
  | [], F => F
  | m :: Ms, F => grpP parameter data s m (grpAllP s Ms F)

variable {parameter data}

theorem grpP_le_of_le (s : State) (m : Message) {F G : List PV → Multiset View → ℝ≥0∞}
    (h : ∀ P d, F P d ≤ G P d) (P : List PV) (d : Multiset View) :
    grpP parameter data s m F P d ≤ grpP parameter data s m G P d := by
  unfold grpP
  refine mul_le_mul_right (gv_mono _ (fun ρ => h _ _) (h _ _) (freshAvg_mono _ fun v _ => h _ _) _) _

theorem grpP_congr (s : State) (m : Message) {F G : List PV → Multiset View → ℝ≥0∞}
    (h : ∀ P d, F P d = G P d) (P : List PV) (d : Multiset View) :
    grpP parameter data s m F P d = grpP parameter data s m G P d :=
  le_antisymm (grpP_le_of_le s m (fun P d => (h P d).le) P d)
    (grpP_le_of_le s m (fun P d => (h P d).ge) P d)

theorem grpP_add (s : State) (m : Message) (F G : List PV → Multiset View → ℝ≥0∞)
    (P : List PV) (d : Multiset View) :
    grpP parameter data s m (fun P' e => F P' e + G P' e) P d =
      grpP parameter data s m F P d + grpP parameter data s m G P d := by
  unfold grpP
  rw [freshAvg_add, gv_add, mul_add]

theorem grpP_const_mul (s : State) (m : Message) (c : ℝ≥0∞) (F : List PV → Multiset View → ℝ≥0∞)
    (P : List PV) (d : Multiset View) :
    grpP parameter data s m (fun P' e => c * F P' e) P d =
      c * grpP parameter data s m F P d := by
  unfold grpP
  rw [freshAvg_mul, gv_const_mul]
  ring

theorem grpP_const (s : State) (m : Message) (c : ℝ≥0∞) (P : List PV) (d : Multiset View) :
    grpP parameter data s m (fun _ _ => c) P d = c := by
  unfold grpP
  rw [freshAvg_const _ Finset.univ_nonempty, gv_const ForsPrice.landing_le_one, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

theorem grpP_monoP (s : State) (m : Message) {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) :
    MonoP (grpP parameter data s m F) where
  monoP := fun {P₁ P₂} hsub d => by
    unfold grpP
    refine mul_le_mul_right (gv_mono _ (fun ρ => hF.monoP (fun x hx => ?_) _) (hF.monoP hsub d)
      (freshAvg_mono _ fun v _ => hF.monoP hsub _) _) _
    rw [mem_erasePair_iff] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩
  monoD := fun P small large hle => by
    unfold grpP
    refine mul_le_mul_right (gv_mono _ (fun ρ => hF.monoD _ _ _ (add_le_add hle le_rfl))
      (hF.monoD _ _ _ hle) (freshAvg_mono _ fun v _ => hF.monoD _ _ _ (add_le_add hle le_rfl)) _) _
  le_one := fun P d => by
    calc grpP parameter data s m F P d ≤ grpP parameter data s m (fun _ _ => 1) P d :=
          grpP_le_of_le s m (fun P' e => hF.le_one P' e) P d
      _ = 1 := grpP_const s m 1 P d

theorem grpP_fresh (s : State) (m : Message) (hun : ∀ ρ, s.cache (blk parameter data m ρ) = none)
    (F : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) :
    grpP parameter data s m F P d = F P d := by
  have hst : ∀ ρ, stOf parameter data m s ρ = .fresh := fun ρ => by simp [stOf, hun ρ]
  unfold grpP
  have hgv : gv nextRand landing (stOf parameter data m s)
      (fun ρ => F (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)})) (F P d)
      (freshAvg Finset.univ fun v => F P (d + {v})) digestAttemptLimit =
      (Fintype.card Randomness : ℝ≥0∞) * F P d := by
    have hwalk : ∀ A r, walk nextRand landing (stOf parameter data m s)
        (fun ρ => F (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)})) (F P d) (F P d) A r = F P d := by
      intro A
      induction A with
      | zero => intro r; rfl
      | succ A ih =>
          intro r
          rw [walk_succ_fresh _ _ _ _ (hst r), ih]
          rw [← add_mul, add_tsub_cancel_of_le ForsPrice.landing_le_one, one_mul]
    unfold gv
    have hpt : ∀ r : Randomness, walk nextRand landing (stOf parameter data m s)
        (fun ρ => F (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
        (if stOf parameter data m s r = .fresh then F P d else freshAvg Finset.univ fun v => F P (d + {v}))
        (F P d) digestAttemptLimit r = F P d := fun r => by
      rw [ite_eq_left (hst r)]; exact hwalk digestAttemptLimit r
    simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hgv, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

/-- When `F` does not depend on `P`, `grpP` reduces to `grpM` with `excl = False`. -/
theorem grpP_of_indep (s : State) (m : Message) (G : Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) :
    grpP parameter data s m (fun _ e => G e) P d = grpM parameter data s (fun _ => False) m G d := by
  unfold grpP grpM grp extOf
  simp only [ite_false]

theorem grpP_comm (s : State) (m₁ m₂ : Message) {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F)
    (P : List PV) (d : Multiset View) :
    grpP parameter data s m₁ (grpP parameter data s m₂ F) P d =
      grpP parameter data s m₂ (grpP parameter data s m₁ F) P d := by
  -- Use `gv_decomp` on both `m₁` and `m₂` (finite linear combination of `(erasePair, + {v})` operators,
  -- which commute by `erasePair_comm` and `add_right_comm`!).
  have hmix : ∀ (m : Message) (H : List PV → Multiset View → ℝ≥0∞) (P' : List PV) (e : Multiset View),
      grpP parameter data s m H P' e =
        (∑ ρ : Randomness, (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
            gv nextRand landing (stOf parameter data m s) (fun x => if x = ρ then 1 else 0) 0 0 digestAttemptLimit *
            H (erasePair P' (m, ρ)) (e + {pview parameter data s (m, ρ)})) +
        ((Fintype.card Randomness : ℝ≥0∞)⁻¹ *
            gv nextRand landing (stOf parameter data m s) (fun _ => 0) 1 0 digestAttemptLimit) * H P' e +
        (∑ v : View, (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
            gv nextRand landing (stOf parameter data m s) (fun _ => 0) 0 1 digestAttemptLimit *
            (Fintype.card View : ℝ≥0∞)⁻¹ * H P' (e + {v})) := by
    intro m H P' e
    unfold grpP
    rw [gv_decomp, mul_add, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun ρ _ => by ring
      · ring
    · unfold freshAvg
      rw [mul_comm _ (gv nextRand landing _ _ _ _ _), ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_univ]
  -- Define weights for m₁ and m₂
  set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹
  set w1h : Randomness → ℝ≥0∞ := fun ρ => c * gv nextRand landing (stOf parameter data m₁ s) (fun x => if x = ρ then 1 else 0) 0 0 digestAttemptLimit
  set w1i : ℝ≥0∞ := c * gv nextRand landing (stOf parameter data m₁ s) (fun _ => 0) 1 0 digestAttemptLimit
  set w1f : View → ℝ≥0∞ := fun _ => c * gv nextRand landing (stOf parameter data m₁ s) (fun _ => 0) 0 1 digestAttemptLimit * (Fintype.card View : ℝ≥0∞)⁻¹
  set w2h : Randomness → ℝ≥0∞ := fun ρ => c * gv nextRand landing (stOf parameter data m₂ s) (fun x => if x = ρ then 1 else 0) 0 0 digestAttemptLimit
  set w2i : ℝ≥0∞ := c * gv nextRand landing (stOf parameter data m₂ s) (fun _ => 0) 1 0 digestAttemptLimit
  set w2f : View → ℝ≥0∞ := fun _ => c * gv nextRand landing (stOf parameter data m₂ s) (fun _ => 0) 0 1 digestAttemptLimit * (Fintype.card View : ℝ≥0∞)⁻¹
  have h12 : ∀ ρ₁ ρ₂, F (erasePair (erasePair P (m₁, ρ₁)) (m₂, ρ₂))
        (d + {pview parameter data s (m₁, ρ₁)} + {pview parameter data s (m₂, ρ₂)}) =
      F (erasePair (erasePair P (m₂, ρ₂)) (m₁, ρ₁))
        (d + {pview parameter data s (m₂, ρ₂)} + {pview parameter data s (m₁, ρ₁)}) := fun ρ₁ ρ₂ => by
    rw [add_right_comm d]
    exact le_antisymm
      (hF.monoP (fun x hx => (erasePair_comm P (m₁, ρ₁) (m₂, ρ₂) x).1 hx) _)
      (hF.monoP (fun x hx => (erasePair_comm P (m₁, ρ₁) (m₂, ρ₂) x).2 hx) _)
  rw [hmix m₁, hmix m₂]
  simp only [hmix m₂, hmix m₁]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  change ((∑ ρ₁, ∑ ρ₂, w1h ρ₁ * (w2h ρ₂ * F (erasePair (erasePair P (m₁, ρ₁)) (m₂, ρ₂))
        (d + {pview parameter data s (m₁, ρ₁)} + {pview parameter data s (m₂, ρ₂)}))) +
      (∑ ρ₁, w1h ρ₁ * (w2i * F (erasePair P (m₁, ρ₁)) (d + {pview parameter data s (m₁, ρ₁)}))) +
      (∑ ρ₁, ∑ v₂, w1h ρ₁ * (w2f v₂ * F (erasePair P (m₁, ρ₁))
        (d + {pview parameter data s (m₁, ρ₁)} + {v₂})))) +
      ((∑ ρ₂, w1i * (w2h ρ₂ * F (erasePair P (m₂, ρ₂)) (d + {pview parameter data s (m₂, ρ₂)}))) +
        w1i * (w2i * F P d) +
        (∑ v₂, w1i * (w2f v₂ * F P (d + {v₂})))) +
      ((∑ v₁, ∑ ρ₂, w1f v₁ * (w2h ρ₂ * F (erasePair P (m₂, ρ₂))
        (d + {v₁} + {pview parameter data s (m₂, ρ₂)}))) +
        (∑ v₁, w1f v₁ * (w2i * F P (d + {v₁}))) +
        (∑ v₁, ∑ v₂, w1f v₁ * (w2f v₂ * F P (d + {v₁} + {v₂})))) =
    ((∑ ρ₂, ∑ ρ₁, w2h ρ₂ * (w1h ρ₁ * F (erasePair (erasePair P (m₂, ρ₂)) (m₁, ρ₁))
        (d + {pview parameter data s (m₂, ρ₂)} + {pview parameter data s (m₁, ρ₁)}))) +
      (∑ ρ₂, w2h ρ₂ * (w1i * F (erasePair P (m₂, ρ₂)) (d + {pview parameter data s (m₂, ρ₂)}))) +
      (∑ ρ₂, ∑ v₁, w2h ρ₂ * (w1f v₁ * F (erasePair P (m₂, ρ₂))
        (d + {pview parameter data s (m₂, ρ₂)} + {v₁})))) +
      ((∑ ρ₁, w2i * (w1h ρ₁ * F (erasePair P (m₁, ρ₁)) (d + {pview parameter data s (m₁, ρ₁)}))) +
        w2i * (w1i * F P d) +
        (∑ v₁, w2i * (w1f v₁ * F P (d + {v₁})))) +
      ((∑ v₂, ∑ ρ₁, w2f v₂ * (w1h ρ₁ * F (erasePair P (m₁, ρ₁))
        (d + {v₂} + {pview parameter data s (m₁, ρ₁)}))) +
        (∑ v₂, w2f v₂ * (w1i * F P (d + {v₂}))) +
        (∑ v₂, ∑ v₁, w2f v₂ * (w1f v₁ * F P (d + {v₂} + {v₁}))))
  have s_hh : ∑ ρ₁, ∑ ρ₂, w1h ρ₁ * (w2h ρ₂ * F (erasePair (erasePair P (m₁, ρ₁)) (m₂, ρ₂))
        (d + {pview parameter data s (m₁, ρ₁)} + {pview parameter data s (m₂, ρ₂)})) =
      ∑ ρ₂, ∑ ρ₁, w2h ρ₂ * (w1h ρ₁ * F (erasePair (erasePair P (m₂, ρ₂)) (m₁, ρ₁))
        (d + {pview parameter data s (m₂, ρ₂)} + {pview parameter data s (m₁, ρ₁)})) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ₂ _ => Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [h12 ρ₁ ρ₂]; ring
  have s_hf : ∑ ρ₁, ∑ v₂, w1h ρ₁ * (w2f v₂ * F (erasePair P (m₁, ρ₁))
        (d + {pview parameter data s (m₁, ρ₁)} + {v₂})) =
      ∑ v₂, ∑ ρ₁, w2f v₂ * (w1h ρ₁ * F (erasePair P (m₁, ρ₁))
        (d + {v₂} + {pview parameter data s (m₁, ρ₁)})) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [add_right_comm d]; ring
  have s_fh : ∑ v₁, ∑ ρ₂, w1f v₁ * (w2h ρ₂ * F (erasePair P (m₂, ρ₂))
        (d + {v₁} + {pview parameter data s (m₂, ρ₂)})) =
      ∑ ρ₂, ∑ v₁, w2h ρ₂ * (w1f v₁ * F (erasePair P (m₂, ρ₂))
        (d + {pview parameter data s (m₂, ρ₂)} + {v₁})) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [add_right_comm d]; ring
  have s_ff : ∑ v₁, ∑ v₂, w1f v₁ * (w2f v₂ * F P (d + {v₁} + {v₂})) =
      ∑ v₂, ∑ v₁, w2f v₂ * (w1f v₁ * F P (d + {v₂} + {v₁})) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [add_right_comm d]; ring
  have s_hi : ∑ ρ₁, w1h ρ₁ * (w2i * F (erasePair P (m₁, ρ₁)) (d + {pview parameter data s (m₁, ρ₁)})) =
      ∑ ρ₁, w2i * (w1h ρ₁ * F (erasePair P (m₁, ρ₁)) (d + {pview parameter data s (m₁, ρ₁)})) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have s_ih : ∑ ρ₂, w1i * (w2h ρ₂ * F (erasePair P (m₂, ρ₂)) (d + {pview parameter data s (m₂, ρ₂)})) =
      ∑ ρ₂, w2h ρ₂ * (w1i * F (erasePair P (m₂, ρ₂)) (d + {pview parameter data s (m₂, ρ₂)})) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have s_fi : ∑ v₁, w1f v₁ * (w2i * F P (d + {v₁})) = ∑ v₁, w2i * (w1f v₁ * F P (d + {v₁})) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have s_if : ∑ v₂, w1i * (w2f v₂ * F P (d + {v₂})) = ∑ v₂, w2f v₂ * (w1i * F P (d + {v₂})) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have s_ii : w1i * (w2i * F P d) = w2i * (w1i * F P d) := by ring
  rw [s_hh, s_hf, s_fh, s_ff, s_hi, s_ih, s_fi, s_if, s_ii]
  ring

theorem grpAllP_le_of_le (s : State) {F G : List PV → Multiset View → ℝ≥0∞}
    (h : ∀ P d, F P d ≤ G P d) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms F P d ≤ grpAllP parameter data s Ms G P d
  | [], P, d => h P d
  | m :: Ms, P, d => grpP_le_of_le s m (grpAllP_le_of_le s h Ms) P d

theorem grpAllP_monoP (s : State) {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) :
    ∀ (Ms : List Message), MonoP (grpAllP parameter data s Ms F)
  | [] => hF
  | m :: Ms => grpP_monoP s m (grpAllP_monoP s hF Ms)

theorem grpAllP_perm (s : State) {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F)
    {Ms₁ Ms₂ : List Message} (h : Ms₁.Perm Ms₂) :
    ∀ (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms₁ F P d = grpAllP parameter data s Ms₂ F P d := by
  induction h with
  | nil => intro P d; rfl
  | cons m _ ih =>
      intro P d
      simp only [grpAllP]
      exact grpP_congr s m ih P d
  | swap m₁ m₂ Ms =>
      intro P d
      simp only [grpAllP]
      exact grpP_comm s m₂ m₁ (grpAllP_monoP s hF Ms) P d
  | trans _ _ ih₁ ih₂ =>
      intro P d
      exact (ih₁ P d).trans (ih₂ P d)

theorem grpAllP_add (s : State) (F G : List PV → Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms (fun P' e => F P' e + G P' e) P d =
        grpAllP parameter data s Ms F P d + grpAllP parameter data s Ms G P d
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP]
      rw [grpP_congr s m (grpAllP_add s F G Ms), grpP_add]

theorem grpAllP_const_mul (s : State) (c : ℝ≥0∞) (F : List PV → Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms (fun P' e => c * F P' e) P d =
        c * grpAllP parameter data s Ms F P d
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP]
      rw [grpP_congr s m (grpAllP_const_mul s c F Ms), grpP_const_mul]

theorem grpAllP_of_indep (s : State) (G : Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms (fun _ e => G e) P d =
        grpAll parameter data s (fun _ => False) Ms G d
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP, grpAll]
      rw [grpP_congr s m (grpAllP_of_indep s G Ms), grpP_of_indep]

theorem grpAllP_freshAvg (s : State) {W : Type} (U : Finset W) (F : W → List PV → Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms (fun P' e => freshAvg U fun u => F u P' e) P d =
        freshAvg U fun u => grpAllP parameter data s Ms (F u) P d
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP]
      rw [grpP_congr s m (grpAllP_freshAvg s U F Ms)]
      unfold grpP
      have h2 : freshAvg Finset.univ (fun v => freshAvg U fun u => grpAllP parameter data s Ms (F u) P (d + {v})) =
          freshAvg U fun u => freshAvg Finset.univ (fun v => grpAllP parameter data s Ms (F u) P (d + {v})) := by
        unfold freshAvg
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [h2]
      simp only [freshAvg]
      rw [gv_const_mul, gv_sum, ← mul_assoc, mul_comm _ ((U.card : ℝ≥0∞)⁻¹), mul_assoc, Finset.mul_sum]

/-! ### Completion lower bound for `grpAllP`: erasing a single pair costs at most `digestAttemptLimit / 2^D` -/

theorem walk_single_hit_zero {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (p : ℝ≥0∞)
    (st : α → LoopWalk.St) (y : α) :
    ∀ (A : ℕ) (r : α), (∀ j < A, (σ ^ j) r ≠ y) →
      walk σ p st (fun x => if x = y then 1 else 0) 0 0 A r = 0
  | 0, _, _ => rfl
  | A + 1, r, h => by
      have hry : r ≠ y := by simpa using h 0 (Nat.zero_lt_succ A)
      have hnext : ∀ j < A, (σ ^ j) (σ r) ≠ y := fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [pow_succ, Equiv.Perm.mul_apply] at this
      simp only [walk]
      cases st r with
      | hit => exact ite_eq_right hry
      | miss => exact walk_single_hit_zero σ p st y A (σ r) hnext
      | fresh =>
          rw [mul_zero, zero_add, walk_single_hit_zero σ p st y A (σ r) hnext, mul_zero]

theorem gv_single_hit_le {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) {p : ℝ≥0∞}
    (hp : p ≤ 1) (st : α → LoopWalk.St) (y : α) (A : ℕ) :
    gv σ p st (fun x => if x = y then 1 else 0) 0 0 A ≤ A := by
  unfold gv
  set S : Finset α := (Finset.range A).image (fun j => (σ ^ j)⁻¹ y) with hS
  calc ∑ r : α, walk σ p st (fun x => if x = y then 1 else 0) (if st r = .fresh then 0 else 0) 0 A r
      ≤ ∑ r : α, (if r ∈ S then (1 : ℝ≥0∞) else 0) := by
        refine Finset.sum_le_sum fun r _ => ?_
        simp only [ite_self]
        by_cases hr : r ∈ S
        · rw [ite_eq_left hr]
          exact walk_le hp st (fun x => by split_ifs <;> simp) zero_le_one zero_le_one A r
        · rw [ite_eq_right hr]
          have hno : ∀ j < A, (σ ^ j) r ≠ y := fun j hj heq => hr <|
            Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, by simp [← heq]⟩
          rw [walk_single_hit_zero σ p st y A r hno]
    _ = (S.card : ℝ≥0∞) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        exact congrArg Finset.card (by ext r; simp)
    _ ≤ (A : ℝ≥0∞) := by
        exact_mod_cast (Finset.card_image_le.trans (by simp : (Finset.range A).card ≤ A))

theorem grpP_eq_one_of_ne (s : State) (m : Message) (q : Pair) (v : View) (hm : m ≠ q.1)
    {F : List PV → Multiset View → ℝ≥0∞} {d : Multiset View}
    (h1 : ∀ P' e, (q, v) ∈ P' → d ≤ e → 1 ≤ F P' e)
    {P : List PV} (hq : (q, v) ∈ P) {e : Multiset View} (he : d ≤ e) :
    1 ≤ grpP parameter data s m F P e := by
  calc (1 : ℝ≥0∞) = grpP parameter data s m (fun _ _ => 1) P e := (grpP_const s m 1 P e).symm
    _ ≤ grpP parameter data s m F P e := by
        unfold grpP
        refine mul_le_mul_right (gv_mono _
          (fun ρ => h1 _ _ (mem_erasePair_iff.2 ⟨hq, fun h => hm (congrArg Prod.fst h).symm⟩)
            (he.trans (Multiset.le_add_right _ _)))
          (h1 _ _ hq he)
          (by
            exact freshAvg_mono _ fun v' _ => h1 _ _ hq (he.trans (Multiset.le_add_right _ _))) _) _

theorem grpAllP_eq_one_of_not_mem (s : State) (q : Pair) (v : View)
    {F : List PV → Multiset View → ℝ≥0∞} {d : Multiset View}
    (h1 : ∀ P' e, (q, v) ∈ P' → d ≤ e → 1 ≤ F P' e) :
    ∀ (Ms : List Message), q.1 ∉ Ms → ∀ {P : List PV}, (q, v) ∈ P → ∀ {e : Multiset View}, d ≤ e →
      1 ≤ grpAllP parameter data s Ms F P e
  | [], _, _, hq, _, he => h1 _ _ hq he
  | m :: Ms, hnm, P, hq, e, he => by
      have hm : m ≠ q.1 := fun h => hnm (h ▸ List.mem_cons_self ..)
      have hnm' : q.1 ∉ Ms := fun h => hnm (List.mem_cons_of_mem _ h)
      simp only [grpAllP]
      exact grpP_eq_one_of_ne s m q v hm (fun P' e' hq' he' =>
        grpAllP_eq_one_of_not_mem s q v h1 Ms hnm' hq' he') hq he

/-- Completion lower bound: if `(q, v) ∈ P` forces `F P' e ≥ 1` for all `e ≥ d`, then
`grpAllP` is at least `1 - digestAttemptLimit / 2^digestBits = 1 - 2^{-112}`! -/
theorem one_sub_hit_le_grpAllP (s : State) (q : Pair) (v : View)
    {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) {d : Multiset View}
    (h1 : ∀ P' e, (q, v) ∈ P' → d ≤ e → 1 ≤ F P' e)
    (Ms : List Message) (hMs : Ms.Nodup) {P : List PV} (hq : (q, v) ∈ P) {e : Multiset View} (he : d ≤ e) :
    1 - (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞) ≤
      grpAllP parameter data s Ms F P e := by
  by_cases hm : q.1 ∈ Ms
  · set Ms' := Ms.erase q.1 with hMs'
    have hperm : Ms.Perm (q.1 :: Ms') := List.perm_cons_erase hm
    have hnot : q.1 ∉ Ms' := fun h => (List.Nodup.mem_erase_iff hMs).1 h |>.1 rfl
    rw [grpAllP_perm s hF hperm P e]
    simp only [grpAllP]
    set G := grpAllP parameter data s Ms' F
    have hG1 : ∀ P' e', (q, v) ∈ P' → d ≤ e' → 1 ≤ G P' e' :=
      fun P' e' hq' he' => grpAllP_eq_one_of_not_mem s q v h1 Ms' hnot hq' he'
    set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹
    have hcard : c * (Fintype.card Randomness : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
    have hgv_le : c * gv nextRand landing (stOf parameter data q.1 s)
          (fun ρ => if ρ = q.2 then 0 else 1) 1 1 digestAttemptLimit ≤
        grpP parameter data s q.1 G P e := by
      unfold grpP
      refine mul_le_mul_right (gv_mono _ (fun ρ => ?_) (hG1 P e hq he) ?_ digestAttemptLimit) c
      · by_cases hρ : ρ = q.2
        · rw [ite_eq_left hρ]; exact bot_le
        · rw [ite_eq_right hρ]
          exact hG1 _ _ (mem_erasePair_iff.2 ⟨hq, fun h => hρ (congrArg Prod.snd h).symm⟩)
            (he.trans (Multiset.le_add_right _ _))
      · calc (1 : ℝ≥0∞) = freshAvg Finset.univ (fun _ : View => (1 : ℝ≥0∞)) :=
              (freshAvg_const _ Finset.univ_nonempty _).symm
          _ ≤ _ := freshAvg_mono _ fun v' _ => hG1 P _ hq (he.trans (Multiset.le_add_right _ _))
    have hsum : gv nextRand landing (stOf parameter data q.1 s)
          (fun ρ => if ρ = q.2 then 0 else 1) 1 1 digestAttemptLimit +
        gv nextRand landing (stOf parameter data q.1 s)
          (fun ρ => if ρ = q.2 then 1 else 0) 0 0 digestAttemptLimit =
        (Fintype.card Randomness : ℝ≥0∞) := by
      rw [← gv_add]
      have hf : (fun ρ => (if ρ = q.2 then (0 : ℝ≥0∞) else 1) + (if ρ = q.2 then 1 else 0)) = fun _ => 1 :=
        funext fun ρ => by by_cases h : ρ = q.2 <;> simp [h]
      simp only [add_zero]
      rw [hf, gv_const ForsPrice.landing_le_one, mul_one]
    have hhit : c * gv nextRand landing (stOf parameter data q.1 s)
          (fun ρ => if ρ = q.2 then 1 else 0) 0 0 digestAttemptLimit ≤
        (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞) := by
      rw [ENNReal.div_eq_inv_mul]
      exact mul_le_mul_right (gv_single_hit_le nextRand ForsPrice.landing_le_one _ q.2 digestAttemptLimit) c
    have hadd1 : c * gv nextRand landing (stOf parameter data q.1 s)
          (fun ρ => if ρ = q.2 then 0 else 1) 1 1 digestAttemptLimit +
        (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞) ≥ 1 := by
      calc (1 : ℝ≥0∞) = c * (Fintype.card Randomness : ℝ≥0∞) := hcard.symm
        _ = c * gv nextRand landing (stOf parameter data q.1 s)
              (fun ρ => if ρ = q.2 then 0 else 1) 1 1 digestAttemptLimit +
            c * gv nextRand landing (stOf parameter data q.1 s)
              (fun ρ => if ρ = q.2 then 1 else 0) 0 0 digestAttemptLimit := by rw [← mul_add, hsum]
        _ ≤ _ := add_le_add le_rfl hhit
    exact (tsub_le_iff_right.2 hadd1).trans hgv_le
  · exact tsub_le_self.trans (grpAllP_eq_one_of_not_mem s q v h1 Ms hm hq he)

/-! ### `probe_step_P`: exact probe step for `grpP` with `F_r → F_{r+1}` -/

theorem probe_step_P (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    {P : List PV} (hpP : ∀ x ∈ P, x.1 ≠ p)
    {F_r F_next : List PV → Multiset View → ℝ≥0∞} (hFr : MonoP F_r)
    (herr : Multiset View → ℝ≥0∞)
    (hH1 : ∀ P' e, F_r P' e ≤ F_next P' e)
    (hH2 : ∀ P' e, landing * (freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) + (1 - landing) * F_r P' e ≤ F_next P' e)
    (hH3 : ∀ P' e, landing * ((freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) - F_r P' e) ≤ herr e)
    (w : ℝ≥0∞) (hw : w ≤ 1) (hrate : Rate parameter data w s p.1) (d : Multiset View) :
    pairE (fun u => grpP parameter data (withPair parameter data s p u) p.1 F_r
        (if Landed (blockIndex (u firstCall)) then (p, viewOf u) :: P else P) d) ≤
      grpP parameter data s p.1 (fun P' e =>
        (1 - landing) * F_next P' e +
          landing * freshAvg Finset.univ (fun v => w * F_next P' (e + {v}) + (1 - w) * F_next P' e) +
          landing * w * herr e) P d := by
  set m := p.1
  set y := p.2
  set st := stOf parameter data m s
  have hy : st y = .fresh := by
    have h : s.cache (blk parameter data m y) = none := hp0
    simp [st, stOf, h]
  have hpt : ∀ u : DigestCall → HashOutput,
      grpP parameter data (withPair parameter data s p u) m F_r
        (if Landed (blockIndex (u firstCall)) then (p, viewOf u) :: P else P) d =
      if Landed (blockIndex (u firstCall)) then
        (fun v : View => (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
          gv nextRand landing (Function.update st y .hit)
            (Function.update
              (fun ρ => F_r ((p, v) :: erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
              y (F_r P (d + {v})))
            (F_r ((p, v) :: P) d)
            (freshAvg Finset.univ fun v' => F_r ((p, v) :: P) (d + {v'}))
            digestAttemptLimit) (viewOf u)
      else
        (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
          gv nextRand landing (Function.update st y .miss)
            (fun ρ => F_r (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
            (F_r P d)
            (freshAvg Finset.univ fun v' => F_r P (d + {v'}))
            digestAttemptLimit := by
    intro u
    unfold grpP
    rw [stOf_withPair_self]
    by_cases hl : Landed (blockIndex (u firstCall))
    · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
      congr 1
      refine gv_congr_item _ _ _ (fun ρ _ => ?_) _
      by_cases hρ : ρ = y
      · subst hρ
        rw [Function.update_self]
        have heqP : ∀ x, x ∈ erasePair ((p, viewOf u) :: P) (m, y) ↔ x ∈ P :=
          erasePair_cons_self P p (viewOf u) hpP
        have hF_eq : ∀ e, F_r (erasePair ((p, viewOf u) :: P) (m, y)) e = F_r P e := fun e =>
          le_antisymm (hFr.monoP (fun x hx => (heqP x).1 hx) e) (hFr.monoP (fun x hx => (heqP x).2 hx) e)
        rw [hF_eq, pview_withPair_self]
      · rw [Function.update_of_ne hρ]
        have hne : p ≠ (m, ρ) := fun h => hρ (congrArg Prod.snd h).symm
        have heqP : ∀ x, x ∈ erasePair ((p, viewOf u) :: P) (m, ρ) ↔ x ∈ (p, viewOf u) :: erasePair P (m, ρ) :=
          erasePair_cons_ne P p (m, ρ) (viewOf u) hne
        have hF_eq : ∀ e, F_r (erasePair ((p, viewOf u) :: P) (m, ρ)) e = F_r ((p, viewOf u) :: erasePair P (m, ρ)) e :=
          fun e => le_antisymm (hFr.monoP (fun x hx => (heqP x).1 hx) e) (hFr.monoP (fun x hx => (heqP x).2 hx) e)
        rw [hF_eq, pview_withPair_other s p (m, ρ) (Ne.symm hne)]
    · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl]
      congr 1
      refine gv_congr_item _ _ _ (fun ρ hstρ => ?_) _
      have hρ : ρ ≠ y := fun h => by subst h; rw [Function.update_self] at hstρ; cases hstρ
      have hne : (m, ρ) ≠ p := fun h => hρ (congrArg Prod.snd h)
      rw [pview_withPair_other s p (m, ρ) hne]
  simp_rw [hpt]
  rw [pairE_landed (fun v => (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
      gv nextRand landing (Function.update st y .hit)
        (Function.update
          (fun ρ => F_r ((p, v) :: erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
          y (F_r P (d + {v})))
        (F_r ((p, v) :: P) d)
        (freshAvg Finset.univ fun v' => F_r ((p, v) :: P) (d + {v'}))
        digestAttemptLimit)]
  -- Define `u` (= F_r) and `Δ` (= freshAvg_v[F_r((p,v)::·)] - F_r)
  set Δ : List PV → Multiset View → ℝ≥0∞ := fun P' e =>
    (freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) - F_r P' e with hΔ
  have hΔ_eq : ∀ P' e, (freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) = F_r P' e + Δ P' e := fun P' e => by
    have hle : F_r P' e ≤ freshAvg Finset.univ (fun v => F_r ((p, v) :: P') e) := by
      calc F_r P' e = freshAvg Finset.univ (fun _ : View => F_r P' e) := (freshAvg_const _ Finset.univ_nonempty _).symm
        _ ≤ _ := freshAvg_mono _ fun v _ => hFr.monoP (fun x hx => List.mem_cons_of_mem _ hx) e
    exact (add_tsub_cancel_of_le hle).symm
  -- Split the HIT average using linearity of `gv` (`gv_sum`, `gv_const_mul`, `gv_add`)!
  set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹
  set itemU : Randomness → ℝ≥0∞ := fun ρ => F_r (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)})
  set itemΔ : Randomness → ℝ≥0∞ := fun ρ => Δ (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)})
  set baseU : ℝ≥0∞ := F_r P d
  set baseΔ : ℝ≥0∞ := Δ P d
  set favgU : ℝ≥0∞ := freshAvg Finset.univ fun v => F_r P (d + {v})
  set favgΔ : ℝ≥0∞ := freshAvg Finset.univ fun v => Δ P (d + {v})
  have hhit_split : freshAvg Finset.univ (fun v => c *
      gv nextRand landing (Function.update st y .hit)
        (Function.update (fun ρ => F_r ((p, v) :: erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
          y (F_r P (d + {v})))
        (F_r ((p, v) :: P) d)
        (freshAvg Finset.univ fun v' => F_r ((p, v) :: P) (d + {v'}))
        digestAttemptLimit) =
      c * gv nextRand landing (Function.update st y .hit) (Function.update itemU y favgU) baseU favgU digestAttemptLimit +
      c * gv nextRand landing (Function.update st y .hit) (Function.update itemΔ y 0) baseΔ favgΔ digestAttemptLimit := by
    rw [freshAvg_mul, ← mul_add]
    congr 1
    classical
    simp only [freshAvg]
    rw [← gv_sum, ← gv_const_mul]
    have h1 : (fun ρ => ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ *
        ∑ v : View, Function.update
          (fun ρ => F_r ((p, v) :: erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)}))
          y (F_r P (d + {v})) ρ) =
        fun ρ => Function.update itemU y favgU ρ + Function.update itemΔ y 0 ρ := by
      funext ρ
      by_cases hρ : ρ = y
      · subst hρ; simp [Function.update_self, favgU, freshAvg]
      · simp only [Function.update_of_ne hρ]
        exact hΔ_eq (erasePair P (m, ρ)) (d + {pview parameter data s (m, ρ)})
    have h2 : ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v : View, F_r ((p, v) :: P) d = baseU + baseΔ :=
      hΔ_eq P d
    have h3 : ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ *
        ∑ v : View, ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v' : View, F_r ((p, v) :: P) (d + {v'}) =
        favgU + favgΔ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsw : ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ *
          ∑ v' : View, ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v : View, F_r ((p, v) :: P) (d + {v'}) =
          ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v' : View, (F_r P (d + {v'}) + Δ P (d + {v'})) := by
        congr 1; refine Finset.sum_congr rfl fun v' _ => by simpa [freshAvg] using hΔ_eq P (d + {v'})
      calc ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ *
              (((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v' : View, ∑ v : View, F_r ((p, v) :: P) (d + {v'}))
          = ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ *
              ∑ v' : View, ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v : View, F_r ((p, v) :: P) (d + {v'}) := by
              rw [Finset.mul_sum]
        _ = ((Finset.univ : Finset View).card : ℝ≥0∞)⁻¹ * ∑ v' : View, (F_r P (d + {v'}) + Δ P (d + {v'})) := hsw
        _ = favgU + favgΔ := by rw [Finset.sum_add_distrib, mul_add]; rfl
    rw [h1, h2, h3, gv_add]
  rw [hhit_split, mul_add]
  -- Bound the `Δ` part by `landing * grpP s m Δ P d` via `gv_hit_zero_le_fresh`!
  have hΔ_le : landing * (c * gv nextRand landing (Function.update st y .hit)
        (Function.update itemΔ y 0) baseΔ favgΔ digestAttemptLimit) ≤
      landing * grpP parameter data s m Δ P d := by
    refine mul_le_mul_right (mul_le_mul_right ?_ c) landing
    exact gv_hit_zero_le_fresh nextRand landing st itemΔ baseΔ favgΔ y hy digestAttemptLimit
  -- Bound the `U` part via `creation_le` (identical to `Group.probe_step`)!
  have hbf : baseU ≤ favgU := by
    calc baseU = freshAvg Finset.univ (fun _ : View => F_r P d) := (freshAvg_const _ Finset.univ_nonempty _).symm
      _ ≤ _ := freshAvg_mono _ fun v _ => hFr.monoD P _ _ (Multiset.le_add_right _ _)
  set δ := favgU - baseU
  have hfb : favgU = baseU + δ := (add_tsub_cancel_of_le hbf).symm
  have hbt : baseU ≠ ⊤ := hFr.ne_top P d
  have hδt : δ ≠ ⊤ := ne_top_of_le_ne_top (freshAvg_ne_top Finset.univ_nonempty fun _ => hFr.ne_top _ _) tsub_le_self
  have hcre := creation_le ForsPrice.landing_le_one st itemU baseU δ hbt hδt y hy digestAttemptLimit
    (fun j h0 hj => nextRand_pow_ne y j h0 (lt_trans hj digestAttemptLimit_lt))
  have hU_le : landing * (c * gv nextRand landing (Function.update st y .hit)
          (Function.update itemU y favgU) baseU favgU digestAttemptLimit) +
        (1 - landing) * (c * gv nextRand landing (Function.update st y .miss)
          itemU baseU favgU digestAttemptLimit) ≤
      grpP parameter data s m F_r P d + landing * w * (idMass nextRand landing digestAttemptLimit st * δ) := by
    have h1 : landing * (c * gv nextRand landing (Function.update st y .hit)
            (Function.update itemU y favgU) baseU favgU digestAttemptLimit) +
          (1 - landing) * (c * gv nextRand landing (Function.update st y .miss)
            itemU baseU favgU digestAttemptLimit) ≤
        grpP parameter data s m F_r P d + c * ((1 - landing) + 1) * δ := by
      calc _ = c * (landing * gv nextRand landing (Function.update st y .hit)
                (Function.update itemU y (baseU + δ)) baseU (baseU + δ) digestAttemptLimit +
              (1 - landing) * gv nextRand landing (Function.update st y .miss)
                itemU baseU (baseU + δ) digestAttemptLimit) := by rw [hfb]; ring
        _ ≤ c * (gv nextRand landing st itemU baseU (baseU + δ) digestAttemptLimit + (1 - landing) * δ + δ) :=
              mul_le_mul_right hcre c
        _ = grpP parameter data s m F_r P d + c * ((1 - landing) + 1) * δ := by
              unfold grpP; rw [← hfb]; ring
    exact h1.trans (add_le_add le_rfl (by
      rw [← mul_assoc]
      exact mul_le_mul_left hrate δ))
  -- Combine `hU_le` + `hΔ_le`!
  have hstepU : grpP parameter data s m F_r P d + idMass nextRand landing digestAttemptLimit st * δ ≤
      grpP parameter data s m (fun P' e => freshAvg Finset.univ fun v => F_r P' (e + {v})) P d := by
    unfold grpP idMass
    rw [mul_assoc, ← mul_add]
    refine mul_le_mul_right ?_ c
    calc gv nextRand landing st itemU baseU favgU digestAttemptLimit +
          gv nextRand landing st (fun _ => 0) 1 0 digestAttemptLimit * δ
        = gv nextRand landing st (fun ρ => itemU ρ + δ * 0) (baseU + δ * 1) (favgU + δ * 0) digestAttemptLimit := by
          rw [gv_add, gv_const_mul, mul_comm]
      _ ≤ _ := by
          refine gv_mono st (fun ρ => ?_) ?_ ?_ digestAttemptLimit
          · rw [mul_zero, add_zero]
            calc itemU ρ = freshAvg Finset.univ (fun _ : View => itemU ρ) := (freshAvg_const _ Finset.univ_nonempty _).symm
              _ ≤ _ := freshAvg_mono _ fun v _ => hFr.monoD _ _ _ (Multiset.le_add_right _ _)
          · rw [mul_one]; exact le_of_eq hfb.symm
          · rw [mul_zero, add_zero]
            refine freshAvg_mono _ fun v _ => ?_
            calc F_r P (d + {v}) = freshAvg Finset.univ (fun _ : View => F_r P (d + {v})) := (freshAvg_const _ Finset.univ_nonempty _).symm
              _ ≤ _ := freshAvg_mono _ fun v' _ => hFr.monoD _ _ _ (Multiset.le_add_right _ _)
  have hcomb : grpP parameter data s m F_r P d + landing * w * (idMass nextRand landing digestAttemptLimit st * δ) +
        landing * grpP parameter data s m Δ P d ≤
      grpP parameter data s m (fun P' e =>
        (1 - landing) * F_next P' e +
          landing * freshAvg Finset.univ (fun v => w * F_next P' (e + {v}) + (1 - w) * F_next P' e) +
          landing * w * herr e) P d := by
    set X := grpP parameter data s m F_r P d
    set Y := grpP parameter data s m (fun P' e => freshAvg Finset.univ fun v => F_r P' (e + {v})) P d
    set Z := grpP parameter data s m Δ P d
    have h1 : X = (1 - landing * w) * X + landing * w * X := by
      rw [← add_mul, tsub_add_cancel_of_le (mul_le_one' ForsPrice.landing_le_one hw), one_mul]
    have h2 : landing * Z = (1 - landing * w) * (landing * Z) + landing * w * (landing * Z) := by
      rw [← add_mul, tsub_add_cancel_of_le (mul_le_one' ForsPrice.landing_le_one hw), one_mul]
    calc X + landing * w * (idMass nextRand landing digestAttemptLimit st * δ) + landing * Z
        = (1 - landing * w) * (X + landing * Z) +
            landing * w * (X + idMass nextRand landing digestAttemptLimit st * δ + landing * Z) := by
          conv_lhs => rw [h1, h2]
          ring
      _ ≤ (1 - landing * w) * (X + landing * Z) + landing * w * (Y + landing * Z) :=
          add_le_add le_rfl (mul_le_mul_right (add_le_add hstepU le_rfl) _)
      _ = grpP parameter data s m (fun P' e =>
            (1 - landing * w) * (F_r P' e + landing * Δ P' e) +
            landing * w * ((freshAvg Finset.univ fun v => F_r P' (e + {v})) + landing * Δ P' e)) P d := by
          rw [grpP_add, grpP_const_mul, grpP_const_mul, grpP_add, grpP_const_mul, grpP_add, grpP_const_mul]
      _ ≤ grpP parameter data s m (fun P' e =>
            (1 - landing) * F_next P' e +
              landing * freshAvg Finset.univ (fun v => w * F_next P' (e + {v}) + (1 - w) * F_next P' e) +
              landing * w * herr e) P d := by
          refine grpP_le_of_le s m (fun P' e => ?_) P d
          have hstep1 : F_r P' e + landing * Δ P' e ≤ F_next P' e := by
            have hle_eq : F_r P' e + landing * Δ P' e =
                landing * (freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) + (1 - landing) * F_r P' e := by
              rw [hΔ_eq P' e]
              have hsp : F_r P' e = (1 - landing) * F_r P' e + landing * F_r P' e := by
                rw [← add_mul, tsub_add_cancel_of_le ForsPrice.landing_le_one, one_mul]
              conv_lhs => rw [hsp]
              ring
            rw [hle_eq]
            exact hH2 P' e
          have hstep2 : (freshAvg Finset.univ fun v => F_r P' (e + {v})) ≤
              freshAvg Finset.univ fun v => F_next P' (e + {v}) :=
            freshAvg_mono _ fun v _ => hH1 P' (e + {v})
          have hstep3 : landing * Δ P' e ≤ herr e := hH3 P' e
          have hsplit_w : (1 - landing) * F_next P' e +
              landing * freshAvg Finset.univ (fun v => w * F_next P' (e + {v}) + (1 - w) * F_next P' e) =
              (1 - landing * w) * F_next P' e +
              landing * w * freshAvg Finset.univ (fun v => F_next P' (e + {v})) := by
            rw [freshAvg_add, freshAvg_mul, freshAvg_mul, freshAvg_const _ Finset.univ_nonempty]
            have h1w : (1 - landing) + landing * (1 - w) = 1 - landing * w := by
              have hlw : landing * w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' ForsPrice.landing_le_one hw)
              refine ENNReal.eq_sub_of_add_eq hlw ?_
              calc (1 - landing) + landing * (1 - w) + landing * w
                  = (1 - landing) + landing * ((1 - w) + w) := by ring
                _ = (1 - landing) + landing := by rw [tsub_add_cancel_of_le hw, mul_one]
                _ = 1 := tsub_add_cancel_of_le ForsPrice.landing_le_one
            calc (1 - landing) * F_next P' e +
                    landing * (w * freshAvg Finset.univ (fun v => F_next P' (e + {v})) + (1 - w) * F_next P' e)
                = ((1 - landing) + landing * (1 - w)) * F_next P' e +
                    landing * w * freshAvg Finset.univ (fun v => F_next P' (e + {v})) := by ring
              _ = _ := by rw [h1w]
          rw [hsplit_w]
          calc (1 - landing * w) * (F_r P' e + landing * Δ P' e) +
                  landing * w * ((freshAvg Finset.univ fun v => F_r P' (e + {v})) + landing * Δ P' e)
              ≤ (1 - landing * w) * F_next P' e +
                  landing * w * ((freshAvg Finset.univ fun v => F_next P' (e + {v})) + herr e) :=
                add_le_add (mul_le_mul_right hstep1 _) (mul_le_mul_right (add_le_add hstep2 hstep3) _)
            _ = _ := by ring
  calc landing * (c * gv nextRand landing (Function.update st y .hit)
            (Function.update itemU y favgU) baseU favgU digestAttemptLimit) +
        landing * (c * gv nextRand landing (Function.update st y .hit)
            (Function.update itemΔ y 0) baseΔ favgΔ digestAttemptLimit) +
        (1 - landing) * (c * gv nextRand landing (Function.update st y .miss)
            itemU baseU favgU digestAttemptLimit)
      = (landing * (c * gv nextRand landing (Function.update st y .hit)
            (Function.update itemU y favgU) baseU favgU digestAttemptLimit) +
          (1 - landing) * (c * gv nextRand landing (Function.update st y .miss)
            itemU baseU favgU digestAttemptLimit)) +
        landing * (c * gv nextRand landing (Function.update st y .hit)
            (Function.update itemΔ y 0) baseΔ favgΔ digestAttemptLimit) := by ring
    _ ≤ (grpP parameter data s m F_r P d + landing * w * (idMass nextRand landing digestAttemptLimit st * δ)) +
          landing * grpP parameter data s m Δ P d := add_le_add hU_le hΔ_le
    _ ≤ _ := hcomb

theorem grpAllP_const (s : State) (c : ℝ≥0∞) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms (fun _ _ => c) P d = c
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP]
      rw [grpP_congr s m (grpAllP_const s c Ms), grpP_const]

theorem grpP_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) {m : Message}
    (hm : m ≠ p.1) (F : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) :
    grpP parameter data (withPair parameter data s p u) m F P d = grpP parameter data s m F P d := by
  unfold grpP
  rw [stOf_withPair_other s p u hm]
  congr 1
  refine gv_congr_item _ _ _ (fun ρ _ => ?_) _
  rw [pview_withPair_other s p (m, ρ) (fun h => hm (congrArg Prod.fst h)) u]

theorem grpAllP_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput)
    (F : List PV → Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message), p.1 ∉ Ms → ∀ (P : List PV) (d : Multiset View),
      grpAllP parameter data (withPair parameter data s p u) Ms F P d = grpAllP parameter data s Ms F P d
  | [], _, _, _ => rfl
  | m :: Ms, hm, P, d => by
      have hm1 : m ≠ p.1 := fun h => hm (h ▸ List.mem_cons_self ..)
      have hm2 : p.1 ∉ Ms := fun h => hm (List.mem_cons_of_mem _ h)
      simp only [grpAllP]
      rw [grpP_withPair_other s p u hm1]
      exact grpP_congr s m (grpAllP_withPair_other s p u F Ms hm2) P d

theorem grpP_congr_state {s s' : State} {m : Message}
    (hbl : ∀ ρ, s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ))
    (hland : ∀ ρ, LandedIn parameter data s (m, ρ) → ∀ call,
      s'.cache (pblk parameter data (m, ρ) call) = s.cache (pblk parameter data (m, ρ) call))
    (F : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) :
    grpP parameter data s' m F P d = grpP parameter data s m F P d := by
  have hst : stOf parameter data m s' = stOf parameter data m s := funext fun ρ => by simp [stOf, hbl ρ]
  unfold grpP
  rw [hst]
  congr 1
  refine gv_congr_item _ _ _ (fun ρ hρ => ?_) _
  have hli := landedIn_of_stOf_hit hρ
  rw [pview_congr parameter data (hland ρ hli)]

theorem grpAllP_congr_state {s s' : State}
    (hbl : ∀ q : Pair, s'.cache (blk parameter data q.1 q.2) = s.cache (blk parameter data q.1 q.2))
    (hland : ∀ q : Pair, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    (F : List PV → Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s' Ms F P d = grpAllP parameter data s Ms F P d
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP]
      rw [grpP_congr_state (fun ρ => hbl (m, ρ)) (fun ρ h => hland (m, ρ) h)]
      exact grpP_congr s m (grpAllP_congr_state hbl hland F Ms) P d

theorem grpAllP_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms)
    (L : QueryLog SigningSpec) (m : Message) (F : List PV → Multiset View → ℝ≥0∞)
    (P : List PV) (d : Multiset View) :
    grpAllP parameter data s (live L (addMsg Ms m)) F P d = grpAllP parameter data s (live L Ms) F P d := by
  unfold addMsg
  split_ifs with hm
  · rfl
  · have hun : ∀ ρ, s.cache (blk parameter data m ρ) = none := by
      intro ρ; by_contra h; exact hm (hM.mem m ρ h)
    unfold live
    rw [List.filter_cons]
    split_ifs
    · exact grpP_fresh s m hun _ P d
    · rfl

theorem grpAllP_shift (s : State) (F : List PV → Multiset View → ℝ≥0∞) (x : Multiset View) :
    ∀ (Ms : List Message) (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms (fun P' e => F P' (e + x)) P d =
        grpAllP parameter data s Ms F P (d + x)
  | [], _, _ => rfl
  | m :: Ms, P, d => by
      simp only [grpAllP]
      rw [grpP_congr s m (grpAllP_shift s F x Ms)]
      unfold grpP
      simp only [add_right_comm _ _ x]

end GrpP

end leanSphincs.Security.Unified
