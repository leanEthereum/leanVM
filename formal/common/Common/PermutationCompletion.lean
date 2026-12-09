module

public import Common.Probability
import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

/-!
# Completing a lazily sampled permutation

Given the permutation edges already exposed, take the mean over all bijections consistent with
them. Forward queries partition these completions by image and inverse queries by preimage.
-/

open OracleComp.PermutationConditioning LeanVM.Semantics
open scoped BigOperators

namespace Rpm.PermutationCompletion

/-- The uniform rational mean of a function on a finite type. -/
@[expose] public noncomputable def mean {α : Type} [Fintype α] (f : α → Rat) : Rat :=
  (∑ a, f a) / Fintype.card α

private theorem mean_congr {α : Type} {i j : Fintype α} {f g : α → Rat} (h : ∀ a, f a = g a) :
    @mean α i f = @mean α j g := by
  cases Subsingleton.elim i j
  rw [funext h]

public theorem mean_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → Rat) :
    mean (fun x ↦ f (e x)) = mean f := by
  simp only [mean, e.sum_comp, Fintype.card_congr e]

private theorem mean_image {S : Type} [DecidableEq S] [Fintype S] (E : List (S × S))
    (x : UnusedInputs E) (f : S → Equiv.Perm S → Rat) :
    mean (fun p : Extensions E ↦ f (p.1 x.1) p.1) =
      mean (fun y : UnusedOutputs E ↦ mean (fun p : Extensions ((x.1, y.1) :: E) ↦ f y.1 p.1)) := by
  classical
  let fam := fun y : UnusedOutputs E ↦ Extensions ((x.1, y.1) :: E)
  let e : Extensions E ≃ (y : UnusedOutputs E) × fam y :=
    (Equiv.sigmaFiberEquiv (answer E x)).symm.trans
      (Equiv.sigmaCongrRight fun y ↦ answerFiberEquivExtended E x y)
  have hsum := e.sum_comp (fun p ↦ f p.1.1 p.2.1)
  change (∑ p : Extensions E, f (p.1 x.1) p.1) = _ at hsum
  simp only [mean, hsum, Fintype.sum_sigma, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  have hc := card_extensions_eq_mul E x y
  rw [Fintype.card_congr (answerFiberEquivExtended E x y)] at hc
  simp only [hc, Nat.cast_mul, div_div, mul_comm]
  congr 1


private theorem mean_preimage {S : Type} [DecidableEq S] [Fintype S] (E : List (S × S)) (y : UnusedInputs (E.map Prod.swap))
    (f : S → Equiv.Perm S → Rat) :
    mean (fun p : Extensions E ↦ f (p.1.symm y.1) p.1) =
      mean (fun x : UnusedOutputs (E.map Prod.swap) ↦
        mean (fun p : Extensions ((x.1, y.1) :: E) ↦ f x.1 p.1)) := by
  let inv := inverseExtensionsEquiv E
  have flip := mean_equiv inv (fun p ↦ f (p.1 y.1) p.1.symm)
  change mean (fun p : Extensions E ↦ f (p.1.symm y.1) p.1) = _ at flip
  refine flip.trans ?_
  refine (mean_image (E.map Prod.swap) y (fun x p ↦ f x p.symm)).trans ?_
  congr 1
  funext x
  exact (mean_equiv (inverseExtensionsEquiv ((x.1, y.1) :: E)) (fun p ↦ f x.1 p.1.symm)).symm

/-- The expected rational value of a function of the output of a coin computation. -/
@[expose] public noncomputable def expect {α : Type} : Coins α → (α → Rat) → Rat
  | .pure a, f => f a
  | .query _ k, f => mean fun i ↦ expect (k i) f

private theorem expect_pure {α : Type} (a : α) (f : α → Rat) :
    expect (pure a) f = f a := rfl

private theorem expect_bind {α β : Type} (c : Coins α) (k : α → Coins β) (f : β → Rat) :
    expect (c >>= k) f = expect c (fun a ↦ expect (k a) f) := by
  induction c with
  | pure => rfl
  | query n k' ih =>
    change mean _ = mean _
    congr 1
    funext i
    exact ih i

private theorem expect_map {α β : Type} (c : Coins α) (g : α → β) (f : β → Rat) :
    expect (g <$> c) f = expect c (fun a ↦ f (g a)) := expect_bind c _ f

private theorem expect_coin (n : Nat) (f : Fin (n+1) → Rat) : expect (coin n) f = mean f := rfl

public theorem pr_expect {α : Type} (c : Coins α) (event : α → Prop) [DecidablePred event] :
    Pr c event = expect c (fun a ↦ if event a then 1 else 0) := by
  induction c with
  | pure a => simp [Pr_pure, expect]
  | query n k ih => simp only [Pr_query, List.sum_ofFn, expect, mean, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ih]

private theorem expect_fresh {α : Type} [Fintype α] (used : List KeccakState)
    (e : α ≃ {y // y ∉ used}) [Nonempty α] (f : KeccakState → Rat) :
    expect (freshState used) f = mean (fun a ↦ f (e a).1) := by
  classical
  let l := allStates.filter fun y ↦ decide (y ∉ used)
  have hm (z : KeccakState) : z ∈ l ↔ z ∉ used := by simp [l, mem_allStates]
  have hn : l.Nodup := nodup_allStates.filter _
  change expect (uniformElementOr _ l) f = _
  obtain ⟨a⟩ := ‹Nonempty α›
  have hne := (hm (e a).1).mpr (e a).2
  cases hl : l with
  | nil => simp [hl] at hne
  | cons z zs =>
    rw [hl] at hm hn
    let u := (List.Nodup.getEquiv (z :: zs) hn).trans (Equiv.subtypeEquivRight hm)
    rw [uniformElementOr, expect_map, expect_coin]
    exact (mean_equiv u (fun w ↦ f w.1)).trans (mean_equiv e (fun w ↦ f w.1)).symm

private def unusedRange (E : Edges) : UnusedOutputs E ≃ {y // y ∉ E.map Prod.snd} :=
  Equiv.subtypeEquivRight fun y ↦ by simp [List.mem_map]; aesop

public theorem mean_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → Rat) :
    mean (fun a ↦ mean (f a)) = mean (fun b ↦ mean (fun a ↦ f a b)) := by
  simp only [mean, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]


public theorem mean_const {α : Type} [Fintype α] [Nonempty α] (v : Rat) :
    mean (fun _ : α ↦ v) = v := by simp [mean, nsmul_eq_mul, Fintype.card_ne_zero]

/-- Answer permutation calls from one bijection, preserving the independent coins of the game. -/
@[expose] public def withPermutation (p : Equiv.Perm KeccakState) : (q : Query) → Coins q.Answer
  | .coin n => coin n
  | .permutation (.forward x) => pure (p x)
  | .permutation (.inverse y) => pure (p.symm y)

private def unusedDomain (E : Edges) :
    UnusedOutputs (E.map Prod.swap) ≃ {x // x ∉ E.map Prod.fst} :=
  Equiv.subtypeEquivRight fun x ↦ by simp [List.mem_map]; aesop

private theorem fresh_input {E : Edges} {x : KeccakState} (hn : E.lookup x = none) :
    ∀ e ∈ E, x ≠ e.1 := by simpa using List.lookup_eq_none_iff.mp hn

private theorem mem_of_lookup {E : Edges} {x y : KeccakState} (h : E.lookup x = some y) :
    (x, y) ∈ E := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem expect_completion {α : Type} (c : Comp α) (E : Edges) (he : Nonempty (Extensions E))
    (f : α → Rat) :
    expect ((c.interp lazyPermutation).run E) (fun z ↦ f z.1) =
      mean (fun p : Extensions E ↦ expect (c.interp (withPermutation p.1)) f) := by
  induction c generalizing E with
  | pure a => exact (mean_const (α := Extensions E) (f a)).symm
  | query q k ih =>
    rw [Free.interp_query, StateT.run_bind, expect_bind]
    simp only [Free.interp_query, expect_bind]
    cases q with
    | coin n =>
      change expect ((fun a ↦ (a, E)) <$> coin n) _ = mean (fun p : Extensions E ↦ expect (coin n) _)
      rw [expect_map, expect_coin]
      simp only [expect_coin]
      refine Eq.trans ?_ (mean_comm (fun i (p : Extensions E) ↦ expect ((k i).interp (withPermutation p.1)) f))
      congr 1
      funext i
      exact ih i E he
    | permutation q =>
      cases q with
      | forward x =>
        simp only [lazyPermutation, withPermutation, StateT.run, expect_pure]
        split
        next y hy =>
          change expect (((k y).interp lazyPermutation).run E) _ = _
          rw [ih y E he]
          congr 1
          funext p
          rw [show p.1 x = y from p.2 _ (mem_of_lookup hy)]
        next hn =>
          let x' : UnusedInputs E := ⟨x, fresh_input hn⟩
          have := unusedOutputs_nonempty E x' he
          rw [expect_map, expect_fresh _ (unusedRange E)]
          have part := mean_image (S := KeccakState) E x' (fun (r : KeccakState) (p : Equiv.Perm KeccakState) ↦ expect ((k r).interp (withPermutation p)) f)
          refine Eq.trans ?_ (part.symm.trans ?_)
          case refine_2 => exact mean_congr (fun _ ↦ rfl)
          apply mean_congr
          intro y
          refine (ih y.1 _ (extensions_cons_nonempty E x' y he)).trans (mean_congr fun _ ↦ rfl)
      | inverse y =>
        simp only [lazyPermutation, withPermutation, StateT.run, expect_pure]
        split
        next x hx =>
          change expect (((k x).interp lazyPermutation).run E) _ = _
          rw [ih x E he]
          congr 1
          funext p
          have h := mem_of_lookup hx
          obtain ⟨⟨a,b⟩, hab, eq⟩ := List.mem_map.mp h
          cases eq
          rw [p.1.symm_apply_eq.mpr (p.2 _ hab).symm]
        next hn =>
          let y' : UnusedInputs (E.map Prod.swap) := ⟨y, fresh_input hn⟩
          have rev := he.map (inverseExtensionsEquiv E)
          have := unusedOutputs_nonempty _ y' rev
          rw [expect_map, expect_fresh _ (unusedDomain E)]
          have part := mean_preimage (S := KeccakState) E y' (fun (r : KeccakState) (p : Equiv.Perm KeccakState) ↦ expect ((k r).interp (withPermutation p)) f)
          refine Eq.trans ?_ (part.symm.trans ?_)
          case refine_2 => exact mean_congr (fun _ ↦ rfl)
          apply mean_congr
          intro x
          refine (ih x.1 _ ((extensions_cons_nonempty _ y' x rev).map
            (inverseExtensionsEquiv ((x.1, y) :: E)).symm)).trans (mean_congr fun _ ↦ rfl)

/-- Running any adaptive game with the lazy forward and inverse permutation oracles gives the same
event probability as drawing one uniform permutation before the game. The game's coins remain
independent of that draw. -/
public theorem pr_run_eq_uniform {α : Type} (c : Comp α) (event : α → Prop) :
    Pr (run c) event =
      (∑ p : Equiv.Perm KeccakState, Pr (c.interp (withPermutation p)) event) /
        Fintype.card (Equiv.Perm KeccakState) := by
  classical
  let e : Extensions ([] : Edges) ≃ Equiv.Perm KeccakState := Equiv.subtypeUnivEquiv fun _ ↦ by simp
  rw [run, StateT.run'_eq, pr_expect, expect_map]
  rw [expect_completion c [] ⟨e.symm 1⟩ (fun a ↦ if event a then 1 else 0)]
  change mean _ = mean _
  simp only [pr_expect]
  exact mean_equiv e (fun p ↦ expect (c.interp (withPermutation p)) (fun a ↦ if event a then 1 else 0))

private theorem expect_le_one {α : Type} (c : Coins α) (f : α → Rat) (h : ∀ a, f a ≤ 1) :
    expect c f ≤ 1 := by
  induction c with
  | pure a => exact h a
  | query n k ih =>
    rw [expect, ← mean_const (α := Fin (n+1)) 1, mean, mean]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ih i) (by positivity)

/-- If the event is impossible for every permutation outside `bad`, its adaptive probability is at
most the fraction of permutations in `bad`. -/
public theorem pr_run_le_bad_fraction {α : Type} (c : Comp α) (event : α → Prop)
    (bad : Finset (Equiv.Perm KeccakState))
    (h : ∀ p ∉ bad, Pr (c.interp (withPermutation p)) event = 0) :
    Pr (run c) event ≤ (bad.card : Rat) / Fintype.card (Equiv.Perm KeccakState) := by
  classical
  rw [pr_run_eq_uniform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ p : Equiv.Perm KeccakState, (if p ∈ bad then (1 : Rat) else 0) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs with hp
      · rw [pr_expect]
        exact expect_le_one _ _ (fun a ↦ by split <;> decide)
      · exact (h p hp).le
    _ = _ := by simp

end Rpm.PermutationCompletion
