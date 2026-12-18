module

public import LeanVM.Pcs.Complete.ZkRefusal
public import LeanVM.Pcs.Complete.ZkUnfold
public import Security.LeanPcsZeroKnowledge

/-!
# The refusals of the honest prover, read in the zero-knowledge game

The refusal experiment (`zkRefusalExperiment`) embeds in the real world of
`LeanPcs.ZeroKnowledge` (`realWorld`), with a distinguisher made from the completeness adversary
(`refusalDistinguisher`): its choice is always admitted, and it says `false` exactly when the
point hides the data and the honest prover gives no opening, so that its real world says `false`
exactly when no commitment is made or no opening is given on a point that hides the data.

`pr_zkRefusal_le`: a refusal has at most the probability that this real world says `false`. The
distinguisher makes the adversary's calls and no other (`refusalDistinguisher_calls`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The distinguisher -/

/-- A distinguisher that asks nothing of a commitment: the zero point, and `true` whatever the
opening. -/
def countPoint (n : ℕ) : Commitment → Rpm.Comp (Vector E n × (Option Proof → Rpm.Comp Bool)) :=
  fun _ ↦ pure (Vector.replicate n 0, fun _ ↦ pure true)

/-- The adversary's point, the distinguisher then saying `false` exactly when the point hides
the data and no opening is given. -/
def refusalPoint (choice : ZkCompletenessChoice) :
    Commitment → Rpm.Comp (Vector E choice.n × (Option Proof → Rpm.Comp Bool)) :=
  fun commitment ↦
    (fun p ↦ (p, fun proof ↦ pure !(Zk.hides p && proof.isNone))) <$>
      choice.choosePoint commitment

/-- **The choice that counts the refusals**: the adversary's choice with `refusalPoint` if it
admits the layout, and otherwise zero data of `2^16` words at the rate exponent `1`, which do,
with `countPoint`. -/
def refusalChoice (choice : ZkCompletenessChoice) : ZeroKnowledgeChoice :=
  if ZkValid choice.n choice.logInvRate then
    ⟨choice.n, choice.logInvRate, choice.data, refusalPoint choice⟩
  else ⟨16, 1, Vector.replicate _ 0, countPoint 16⟩

/-- **The distinguisher that counts the refusals**, from a completeness adversary. Its choice is
always admitted, and its real world says `false` exactly when the honest prover makes no
commitment, or gives no opening on a point that hides the data. -/
def refusalDistinguisher (adversary : ZkCompletenessAdversary) : ZeroKnowledgeDistinguisher :=
  refusalChoice <$> adversary

/-- The choice that counts the refusals is one of two. -/
theorem refusalChoice_cases (choice : ZkCompletenessChoice) :
    refusalChoice choice = ⟨choice.n, choice.logInvRate, choice.data, refusalPoint choice⟩ ∨
      refusalChoice choice = ⟨16, 1, Vector.replicate _ 0, countPoint 16⟩ := by
  unfold refusalChoice
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The choice that counts the refusals is always admitted. -/
theorem zkValid_refusalChoice (choice : ZkCompletenessChoice) :
    ZkValid (refusalChoice choice).n (refusalChoice choice).logInvRate := by
  unfold refusalChoice
  split
  · assumption
  · decide

/-! ## Their calls -/

section Cost

variable {Q : Type} {A : Q → Type} {α β : Type}

/-- The cost of a mapped computation is the computation's. -/
theorem within_map (cost : Q → ℕ) (f : α → β) {next : β → ℕ → Prop} :
    ∀ {c : Rpm.Free Q A α} {budget : ℕ},
      c.QueryCostWithin cost budget (fun a rest ↦ next (f a) rest) →
      (f <$> c).QueryCostWithin cost budget next
  | .pure _, _, h => h
  | .query _ _, _, h => ⟨h.1, fun r ↦ within_map cost f (h.2 r)⟩

/-- A cost before a continuation holds before a weaker one. -/
theorem within_mono (cost : Q → ℕ) {next next' : α → ℕ → Prop}
    (hn : ∀ a rest, next a rest → next' a rest) :
    ∀ {c : Rpm.Free Q A α} {budget : ℕ},
      c.QueryCostWithin cost budget next → c.QueryCostWithin cost budget next'
  | .pure a, budget, h => hn a budget h
  | .query _ _, _, h => ⟨h.1, fun r ↦ within_mono cost hn (h.2 r)⟩

/-- A cost on every path is a cost before a continuation that asks nothing. -/
theorem within_of_atMost (cost : Q → ℕ) {next : α → ℕ → Prop} (hn : ∀ a rest, next a rest) :
    ∀ {c : Rpm.Free Q A α} {budget : ℕ},
      c.QueryCostAtMost cost budget → c.QueryCostWithin cost budget next
  | .pure a, budget, _ => hn a budget
  | .query _ _, _, h => ⟨h.1, fun r ↦ within_of_atMost cost hn (h.2 r)⟩

end Cost

/-- **The distinguisher that counts the refusals makes the adversary's calls.** -/
theorem refusalDistinguisher_calls {adversary : ZkCompletenessAdversary} {Q : ℕ}
    (h : adversary.CallsAtMost Q) : (refusalDistinguisher adversary).CallsAtMost Q := by
  refine within_map _ _ (within_mono _ (fun choice rest hnext commitment ↦ ?_) h)
  have key : ∀ z : ZeroKnowledgeChoice,
      z = ⟨choice.n, choice.logInvRate, choice.data, refusalPoint choice⟩ ∨
        z = ⟨16, 1, Vector.replicate _ 0, countPoint 16⟩ →
      (z.choosePoint commitment).QueryCostWithin Rpm.permutationCallCost rest
        fun x left ↦ ∀ proof, (x.2 proof).QueryCostAtMost Rpm.permutationCallCost left := by
    rintro z (rfl | rfl)
    · exact within_map _ _ (within_of_atMost _ (fun _ _ _ ↦ trivial) (hnext commitment))
    · exact fun _ ↦ trivial
  exact key _ (refusalChoice_cases choice)

/-! ## The real world after the choice -/

/-- **The real world after the distinguisher's choice.** -/
def realAfter (choice : ZeroKnowledgeChoice) : Rpm.Comp Bool := do
  if ZkValid choice.n choice.logInvRate then
    let masks ← Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))
    match ← Prover.Zk.commit Rpm.queryPermutation choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← choice.choosePoint committed.commitment
      decide (← Prover.Zk.prove Rpm.queryPermutation committed p proverFuel)
  else
    pure false

/-- The real world is the distinguisher's choice, then `realAfter`. -/
theorem realWorld_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    realWorld distinguisher = distinguisher >>= realAfter := rfl

/-- **The real world of a distinguisher made from a completeness adversary, read in VCVio**: the
adversary's choice, then `realAfter` on the choice made from it. -/
theorem toOracleComp_realWorld_map (f : ZkCompletenessChoice → ZeroKnowledgeChoice)
    (adversary : ZkCompletenessAdversary) :
    Rpm.toOracleComp (realWorld (f <$> adversary)) =
      Rpm.toOracleComp adversary >>= fun choice ↦ Rpm.toOracleComp (realAfter (f choice)) := by
  rw [realWorld_eq, Rpm.toOracleComp_bind, Rpm.toOracleComp_map, bind_map_left]

/-- The real world that counts the refusals, after the opening of the table on a point that
hides the data: whether an opening is given, the table's opening made and accepted with no fold
challenge of level `0` in `K`. -/
noncomputable def oTail {n logInvRate : ℕ} (c : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (o : Option Proof) : OracleComp Common.RandomPermutationOracles Bool :=
  match o with
  | none => pure false
  | some proof =>
    simulateQ keccakCallsOverQueryPermutation (verifyFoldsWith callKeccakF1600
      ⟨n + 2, logInvRate⟩ c.commitment (c.claimAt (Zk.point p)) proof) >>= fun fo ↦
    pure (match fo with
      | none => false
      | some folds => foldsOk folds)

/-- **After an admitted choice, the real world that counts the refusals**: the masks, the
commitment, the adversary's point and, if it hides the data, the opening of the table and
whether an opening is given (`oTail`). -/
theorem toOracleComp_realAfter_refusal (choice : ZkCompletenessChoice)
    (hV : ZkValid choice.n choice.logInvRate) :
    Rpm.toOracleComp (realAfter (refusalChoice choice)) =
      Rpm.toOracleComp (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))) >>=
        fun masks ↦
      simulateQ keccakCallsOverQueryPermutation
        (Prover.Zk.commit callKeccakF1600 choice.logInvRate choice.data masks) >>= fun o ↦
      match o with
      | none => pure false
      | some c =>
        Rpm.toOracleComp (choice.choosePoint c.commitment) >>= fun p ↦
          if Zk.hides p then
            simulateQ keccakCallsOverQueryPermutation
              (proveLog callKeccakF1600 c (Zk.point p) proverFuel) >>= fun r ↦ oTail c p r.1
          else pure true := by
  simp only [refusalChoice, hV, ↓reduceIte]
  unfold realAfter refusalPoint
  simp only [hV, ↓reduceIte, Rpm.toOracleComp_bind, toOracleComp_zkCommit]
  refine bind_congr fun masks ↦ bind_congr fun o ↦ ?_
  rcases o with _ | c
  · rfl
  · simp only [Rpm.toOracleComp_bind, bind_map_left]
    refine bind_congr fun p ↦ ?_
    rw [toOracleComp_zkProve c p proverFuel, zkProve_unfold callKeccakF1600 c p proverFuel]
    by_cases hh : Zk.hides p = true
    · simp only [hh, ↓reduceIte, simulateQ_bind, bind_assoc]
      refine bind_congr fun r ↦ ?_
      rcases r.1 with _ | proof
      · simp [oTail, toOracleComp_free_pure]
      · simp only [oTail, simulateQ_bind, bind_assoc]
        refine bind_congr fun fo ↦ ?_
        rcases fo with _ | folds
        · simp [toOracleComp_free_pure]
        · cases hf : foldsOk folds <;> simp [hf, toOracleComp_free_pure]
    · simp [hh, toOracleComp_free_pure]

/-! ## The comparison -/

/-- An event that holds of a returned value has probability one. -/
private theorem pr_pure_one {α : Type} (a : α) (E : Common.PermutationEdges KeccakState)
    (p : α → Prop) (h : p a) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
      (pure a : OracleComp Common.RandomPermutationOracles α)).run' E}[p y] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb ↦ ?_
  simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff] at hb
  rw [hb]
  exact h

/-- An event that fails of a returned value has probability zero. -/
private theorem pr_pure_zero {α : Type} (a : α) (E : Common.PermutationEdges KeccakState)
    (p : α → Prop) (h : ¬ p a) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
      (pure a : OracleComp Common.RandomPermutationOracles α)).run' E}[p y] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_
  simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff] at hb
  rw [hb]
  exact h

/-- Two returned values compare as their events do. -/
private theorem pr_pure_le {α β : Type} (a : α) (b : β)
    (E : Common.PermutationEdges KeccakState) (p : α → Prop) (q : β → Prop) (h : p a → q b) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
        (pure a : OracleComp Common.RandomPermutationOracles α)).run' E}[p y] ≤
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
        (pure b : OracleComp Common.RandomPermutationOracles β)).run' E}[q y] := by
  by_cases ha : p a
  · exact le_of_le_of_eq (prEvent_le_one _) (pr_pure_one b E q (h ha)).symm
  · exact le_of_eq_of_le (pr_pure_zero a E p ha) bot_le

/-- **After an admitted choice, a refusal is no commitment or no opening on a hiding point**,
from any edges of the lazy permutation: the refusal experiment's event has at most the
probability that the real world that counts the refusals says `false`. -/
theorem refusal_inner_le (choice : ZkCompletenessChoice)
    (hV : ZkValid choice.n choice.logInvRate) (E : Common.PermutationEdges KeccakState) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerR choice)).run' E}[
        y.1 = true ∧ y.2 = true] ≤
      Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles
          (Rpm.toOracleComp (realAfter (refusalChoice choice)))).run' E}[b = false] := by
  rw [toOracleComp_realAfter_refusal choice hV]
  unfold zkInnerR
  -- The masks, then the commitment.
  refine lazy_bind_le _ _ _ _ _ E fun r1 _ ↦ ?_
  refine lazy_bind_le _ _ _ _ _ r1.2 fun r2 _ ↦ ?_
  rcases r2 with ⟨o, E2⟩
  rcases o with _ | c
  · -- No commitment: the real world says false.
    exact le_of_le_of_eq (prEvent_le_one _) (pr_pure_one false E2 (· = false) rfl).symm
  · dsimp only
    -- The adversary's point.
    refine lazy_bind_le _ _ _ _ _ E2 fun r3 _ ↦ ?_
    by_cases hh : Zk.hides r3.1 = true
    · simp only [hh, ↓reduceIte]
      -- The opening of the table.
      refine lazy_bind_le _ _ _ _ _ r3.2 fun r4 _ ↦ ?_
      rcases r4.1.1 with _ | proof
      · -- No opening of the table: not a refusal.
        simp only [rTail, pure_bind]
        exact le_of_eq_of_le (pr_pure_zero _ _ _ (by simp)) bot_le
      · -- The verifier's fold challenges.
        simp only [rTail, oTail, bind_assoc]
        refine lazy_bind_le _ _ _ _ _ r4.2 fun r5 _ ↦ ?_
        simp only [pure_bind]
        refine pr_pure_le _ _ _ _ _ ?_
        rcases r5.1 with _ | folds
        · exact fun _ ↦ rfl
        · exact fun h ↦ by simpa using h.2
    · -- The point does not hide the data: not a refusal.
      simp only [hh]
      exact le_of_eq_of_le (pr_pure_zero _ _ _ (by simp)) bot_le

/-- **A refusal is no commitment or no opening on a hiding point**, against the lazy
permutation, read in VCVio. -/
theorem prEvent_zkRefusal_le (adversary : ZkCompletenessAdversary) :
    Pr{let o ← Common.runWithRandomPermutation
        (Rpm.toOracleComp (zkRefusalExperiment adversary))}[
        o.1 = true ∧ o.2.1 = true ∧ o.2.2 = true] ≤
      Pr{let b ← Common.runWithRandomPermutation
          (Rpm.toOracleComp (realWorld (refusalDistinguisher adversary)))}[b = false] := by
  rw [toOracleComp_zkRefusal, refusalDistinguisher, toOracleComp_realWorld_map]
  unfold Common.runWithRandomPermutation
  refine lazy_bind_le _ _ _ _ _ [] fun r _ ↦ ?_
  rw [pr_lazy_map]
  by_cases hV : ZkValid r.1.n r.1.logInvRate
  · simp only [hV, decide_true, true_and]
    exact refusal_inner_le r.1 hV r.2
  · simp [hV]

/-! ## In the statement's probabilities -/

/-- A probability is at most one. -/
theorem pr_le_one {α : Type} (c : Rpm.Coins α) (p : α → Prop) : Rpm.Pr c p ≤ 1 := by
  have h : Pr{let a ← c.toProbComp}[p a] ≤ 1 := prEvent_le_one _
  rw [Rpm.prEvent_toProbComp, ENNReal.ofReal_le_one] at h
  exact_mod_cast h

/-- A bit is `false` with the probability left by `true`. -/
theorem pr_false_eq (c : Rpm.Coins Bool) :
    Rpm.Pr c (· = false) = 1 - Rpm.Pr c (· = true) := by
  induction c with
  | pure a => cases a <;> simp [Rpm.Pr_pure]
  | query n k ih =>
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [Rpm.Pr_query, Rpm.Pr_query, List.sum_ofFn, List.sum_ofFn]
    simp only [ih, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    field_simp

/-- **A refusal is no commitment or no opening on a hiding point**: in the random-permutation
model, the refusal experiment's event has at most the probability that the real world of
`refusalDistinguisher` says `false`. -/
theorem pr_zkRefusal_le (adversary : ZkCompletenessAdversary) :
    Rpm.Pr (Rpm.run (zkRefusalExperiment adversary))
        (fun o ↦ o.1 = true ∧ o.2.1 = true ∧ o.2.2 = true) ≤
      1 - Rpm.Pr (Rpm.run (realWorld (refusalDistinguisher adversary))) (· = true) := by
  rw [← pr_false_eq, Rpm.Pr_run_le_iff _ _ (Rpm.Pr_nonneg _ _), Rpm.Pr_run]
  exact prEvent_zkRefusal_le adversary

end LeanPcs.Complete

end
