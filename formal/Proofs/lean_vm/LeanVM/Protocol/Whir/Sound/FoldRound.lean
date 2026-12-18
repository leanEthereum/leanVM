/-
  LeanVM.Protocol.Whir.Sound.FoldRound

  One fold round of the deployed WHIR verifier against the round-by-round invariant: the
  fold-round lemma as a counting bound, from ArkLib's exact line agreement and the sumcheck's
  two roots.
-/

module

public import LeanVM.Protocol.Whir.Sound.Tuple
public import LeanVM.Protocol.ToArkLib.Whir.FoldInterleaved
import ToCslib.Data.Fin.Cases
import LeanVM.Protocol.ToArkLib.Whir.Counting
import Mathlib.Algebra.CharP.Two

/-!
# A fold round

Annex B (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`), `lem:fold-list` and the proof of
`thm:rbr`, "Fold challenge", and Protocol `fig:protocol`, step 1: a round of a level with running
claim `(Φ, σ)` on a word `Q` of `m + 1` lane variables reads a quadratic `q` with
`q(0) + q(1) = σ` (`QuadOK`, the sumcheck round `sumcheckRoundPoly 3 σ none`), draws `α`, and
continues with the claim `(Φ(α, ·), q(α))` on the fold `foldQ α Q`. Every round of a level is
analysed at the level's one degree `d` and threshold `A`.

* `pullT dom Q A d α B`: the predicate `B` on tuples of `Q` pulled back to the fold's tuples: if
  the tuple agrees with the fold on at least `A` columns, every tuple of `Q` of degree at most `d`
  agreeing with `Q` on all of that agreement set satisfies `B`. With `A > d` there is at most one
  such tuple, the one the descent interpolates.
* `card_foldEsc_le_of_pair`: **the fold-round lemma, counting form.** From the invariant
  `TViol κ dom Q Φ σ A d B` and a set of `X` challenges outside which a tuple agreeing with the
  fold on a set `S` of at least `A` columns is the fold of a pair of tuples agreeing with the
  halves of `Q` on all of `S`, at most `2 L + X` challenges `α`, `L` the list of `Q` at `(A, d)`,
  leave the fold escaping the invariant with `pullT B` (`foldEsc`). Outside the `X` challenges, a
  tuple agreeing with the fold on a set `S` is the fold of a tuple of `Q`'s list agreeing with `Q`
  on all of `S`, so it inherits the invariant, and its claim meets the quadratic at two points at
  most (`card_sumcheck_bad_le`).
* `card_foldEsc_le`: `X = 2^m mca` from ArkLib's exact line agreement at `(d + 1, A)` with `mca`
  exceptional challenges per pair of words, the union of the lanes' exceptional sets
  (`exists_pair_of_lineExact`).
* `card_foldEsc_le_interleaved`: `X = mca` from exact line agreement over every field, at a
  threshold above the degree (`exists_pair_of_lineExact_interleaved`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Polynomial Finset

@[expose] public section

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

theorem natDegree_le_of_degree_lt {P : E[X]} {k : ℕ} (h : P.degree < (k : ℕ)) :
    P.natDegree ≤ k - 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · have := (natDegree_lt_iff_degree_lt hP).mpr h
    omega

theorem degree_lt_of_natDegree_le {P : E[X]} {d : ℕ} (h : P.natDegree ≤ d) :
    P.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self d)

/-! ## Tuples split on the first lane variable -/

variable {n m : ℕ}

/-- The tuple with halves `F` and `G`. -/
noncomputable def joinT (F G : (Fin m → Bool) → E[X]) : (Fin (m + 1) → Bool) → E[X] :=
  fun v ↦ if v 0 then G (Fin.tail v) else F (Fin.tail v)

@[simp] theorem joinT_false (F G : (Fin m → Bool) → E[X]) (u : Fin m → Bool) :
    joinT F G (Fin.cons false u) = F u := by simp [joinT]

@[simp] theorem joinT_true (F G : (Fin m → Bool) → E[X]) (u : Fin m → Bool) :
    joinT F G (Fin.cons true u) = G u := by simp [joinT]

theorem forall_cube_succ {P : (Fin (m + 1) → Bool) → Prop} :
    (∀ v, P v) ↔ (∀ u, P (Fin.cons false u)) ∧ ∀ u, P (Fin.cons true u) := by
  refine ⟨fun h ↦ ⟨fun u ↦ h _, fun u ↦ h _⟩, fun h v ↦ ?_⟩
  rw [← Fin.cons_self_tail v]
  cases v 0
  · exact h.1 _
  · exact h.2 _

theorem agreeT_joinT (dom : Fin n ↪ E) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (F G : (Fin m → Bool) → E[X]) :
    agreeT dom (joinT F G) Q =
      agreeT dom F (fun u ↦ Q (Fin.cons false u)) ∩ agreeT dom G (fun u ↦ Q (Fin.cons true u)) := by
  ext x
  simp only [mem_agreeT, Finset.mem_inter]
  rw [forall_cube_succ]
  simp

theorem degLE_joinT {F G : (Fin m → Bool) → E[X]} {d : ℕ} (hF : DegLE d F) (hG : DegLE d G) :
    DegLE d (joinT F G) := fun v ↦ by
  unfold joinT
  split
  · exact hG _
  · exact hF _

/-! ## The round -/

variable (κ : ℕ) (dom : Fin n ↪ E) (Q : (Fin (m + 1) → Bool) → Fin n → E) (Φ : List E → E)
  (σ : E) (A d : ℕ)

/-- **The pull-back of a predicate through a fold** at threshold `A`: if `U` agrees with the fold
on at least `A` columns, every tuple of `Q` of degree at most `d` agreeing with `Q` on all of that
agreement set satisfies `B`. -/
def pullT (α : E) (B : ((Fin (m + 1) → Bool) → E[X]) → Prop) :
    ((Fin m → Bool) → E[X]) → Prop :=
  fun U ↦ A ≤ (agreeT dom U (foldQ α Q)).card →
    ∀ T, DegLE d T → agreeT dom U (foldQ α Q) ⊆ agreeT dom T Q → B T

open Classical in
/-- The challenges `α` after which the fold escapes the invariant at `(A, d)`, relativised to
the pull-back of `B`, for the round polynomial `quad`. -/
noncomputable def foldEsc (B : ((Fin (m + 1) → Bool) → E[X]) → Prop) (quad : List E) : Finset E :=
  univ.filter fun α ↦ ¬ TViol κ dom (foldQ α Q) (fun r ↦ Φ (α :: r)) (polyEval quad α) A d
    (pullT dom Q A d α B)

/-- The messages of a tuple's lanes. -/
noncomputable def msgsT {m : ℕ} (T : (Fin m → Bool) → E[X]) : (Fin m → Bool) → (Fin κ → Bool) → E :=
  fun v ↦ lowMsg κ (T v)

omit Q in
/-- The folded weight against a fold of a pair is the sumcheck's folded claim on its messages. -/
theorem tclaim_fold (F G : (Fin m → Bool) → E[X]) (α : E) :
    tclaim κ (fun r ↦ Φ (α :: r)) (fun u ↦ (1 - C α) * F u + C α * G u) =
      claimSum (fun r ↦ Φ (α :: r)) (foldRows α (msgsT κ (joinT F G))) := by
  simp only [tclaim]
  refine congrArg (claimSum _) (funext fun u ↦ funext fun x ↦ ?_)
  simp only [foldRows, msgsT, joinT_false, joinT_true]
  have h : (1 - C α) * F u + C α * G u = (1 - α) • F u + α • G u := by
    simp only [smul_eq_C_mul, map_sub, map_one]
  rw [h, map_add, map_smul, map_smul]
  rfl

open Classical in
/-- **A fold round**: from the invariant at `(A, d)` and `X` challenges outside which a tuple
agreeing with the fold on at least `A` columns is the fold of a pair agreeing with the halves of
`Q` there, every round polynomial with `q(0) + q(1) = σ` leaves at most `2 L + X` escaping
challenges, `L` the list of `Q`. -/
theorem card_foldEsc_le_of_pair {X : ℕ}
    (hpair : ∃ ex : Finset E, ex.card ≤ X ∧ ∀ s ∉ ex, ∀ (P : (Fin m → Bool) → E[X])
      (S : Finset (Fin n)), A ≤ S.card → (∀ u, (P u).degree < (d + 1 : ℕ)) →
      (∀ u, ∀ x ∈ S, (P u).eval (dom x) =
        (1 - s) * Q (Fin.cons false u) x + s * Q (Fin.cons true u) x) →
      ∃ P₀ P₁ : (Fin m → Bool) → E[X], (∀ u, (P₀ u).degree < (d + 1 : ℕ)) ∧
        (∀ u, (P₁ u).degree < (d + 1 : ℕ)) ∧ (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (dom x) = Q (Fin.cons false u) x ∧
          (P₁ u).eval (dom x) = Q (Fin.cons true u) x)
    (hΦ : IsMultiaffine (m + 1 + κ) Φ) {B : ((Fin (m + 1) → Bool) → E[X]) → Prop}
    (hv : TViol κ dom Q Φ σ A d B) {quad : List E} (hq : QuadOK quad σ) :
    (foldEsc κ dom Q Φ A d B quad).card ≤ 2 * (tlist dom Q A d).card + X := by
  obtain ⟨c₀, c₁, c₂, rfl, hσ⟩ := hq
  obtain ⟨ex, hex, hgood⟩ := hpair
  set L := (tlist dom Q A d).filter B
  have hB₁ : (univ.filter fun α ↦ ∃ T ∈ L, polyEval [c₀, c₁, c₂] α =
      claimSum (fun r ↦ Φ (α :: r)) (foldRows α (msgsT κ T))).card ≤ 2 * (tlist dom Q A d).card := by
    refine (card_filter_exists_le L _ (N := 2) fun T hT ↦ ?_).trans ?_
    · obtain ⟨hT, hb⟩ := mem_filter.mp hT
      obtain ⟨hd, hag⟩ := (mem_tlist _ _ _ _ _).mp hT
      exact card_sumcheck_bad_le Φ hΦ (msgsT κ T) σ c₀ c₁ c₂ hσ (hv T hd hag hb)
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  refine (card_le_card fun α hα ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add hB₁ hex))
  rw [mem_union]
  by_cases hαex : α ∈ ex
  · exact Or.inr hαex
  refine Or.inl ?_
  simp only [foldEsc, TViol, mem_filter, mem_univ, true_and, not_forall, not_not] at hα ⊢
  obtain ⟨U, hU, hag, hpull, hc⟩ := hα
  obtain ⟨P₀, P₁, hP₀, hP₁, hUeq, hS⟩ := hgood α hαex U _ hag
    (fun u ↦ by exact_mod_cast degree_lt_of_natDegree_le (hU u))
    (fun u x hx ↦ ((mem_agreeT _ _ _ _).mp hx) u)
  have hd₀ : DegLE d P₀ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₀ u); omega
  have hd₁ : DegLE d P₁ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₁ u); omega
  have hsub : agreeT dom U (foldQ α Q) ⊆ agreeT dom (joinT P₀ P₁) Q := fun x hx ↦ by
    rw [agreeT_joinT, Finset.mem_inter, mem_agreeT, mem_agreeT]
    exact ⟨fun u ↦ (hS u x hx).1, fun u ↦ (hS u x hx).2⟩
  have hd := degLE_joinT hd₀ hd₁
  refine ⟨joinT P₀ P₁, mem_filter.mpr ⟨(mem_tlist _ _ _ _ _).mpr ⟨hd, hag.trans (card_le_card hsub)⟩,
    hpull hag _ hd hsub⟩, ?_⟩
  rw [← tclaim_fold, ← hc]
  exact congrArg _ (funext fun u ↦ hUeq u)

/-- **A fold round by the lanes' exact line agreement**: from the invariant at `(A, d)`, every
round polynomial with `q(0) + q(1) = σ` leaves at most `2 L + 2^m mca` escaping challenges, `L` the
list of `Q`. -/
theorem card_foldEsc_le {mca : ℕ}
    (hline : ReedSolomon.LineExactAgreementBound dom (d + 1) A mca)
    (hΦ : IsMultiaffine (m + 1 + κ) Φ) {B : ((Fin (m + 1) → Bool) → E[X]) → Prop}
    (hv : TViol κ dom Q Φ σ A d B) {quad : List E} (hq : QuadOK quad σ) :
    (foldEsc κ dom Q Φ A d B quad).card ≤ 2 * (tlist dom Q A d).card + 2 ^ m * mca := by
  obtain ⟨ex, hex, hgood⟩ := exists_pair_of_lineExact dom hline
    (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u))
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.floor_natCast] at hex
  exact card_foldEsc_le_of_pair κ dom Q Φ σ A d ⟨ex, hex, hgood⟩ hΦ hv hq

/-- **A fold round by exact line agreement over every field**: from the invariant at `(A, d)`
with `A > d`, every round polynomial with `q(0) + q(1) = σ` leaves at most `2 L + mca` escaping
challenges, `L` the list of `Q`, whatever the number of lanes. -/
theorem card_foldEsc_le_interleaved {mca : ℕ} (hdA : d + 1 ≤ A)
    (hline : ∀ (F' : Type) [Field F'] [DecidableEq F'] (dom' : Fin n ↪ F'),
      ReedSolomon.LineExactAgreementBound dom' (d + 1) A mca)
    (hΦ : IsMultiaffine (m + 1 + κ) Φ) {B : ((Fin (m + 1) → Bool) → E[X]) → Prop}
    (hv : TViol κ dom Q Φ σ A d B) {quad : List E} (hq : QuadOK quad σ) :
    (foldEsc κ dom Q Φ A d B quad).card ≤ 2 * (tlist dom Q A d).card + mca := by
  obtain ⟨ex, hex, hgood⟩ := exists_pair_of_lineExact_interleaved dom hdA hline
    (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u))
  rw [Nat.floor_natCast] at hex
  exact card_foldEsc_le_of_pair κ dom Q Φ σ A d ⟨ex, hex, hgood⟩ hΦ hv hq

end
end LeanVM.Protocol.Whir.Sound
