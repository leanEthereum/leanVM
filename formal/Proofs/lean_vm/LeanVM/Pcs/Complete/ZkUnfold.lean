module

public import LeanVM.Pcs.Complete.ZkExperiment
import Common.QueryCost

/-!
# The experiments of the zero-knowledge layout, read in VCVio

The statement's experiment (`zkCompletenessExperiment`), the refusal experiment
(`zkRefusalExperiment`) and the cut experiment (`zkTicketOf`, then `honestV`) are each the
adversary's choice followed by `zkInnerS`, `zkInnerR`, `zkInnerC`, three computations with the
same first parts. The adversary's side of the cut makes at most `Q + 2 · 2^41 + 2^60` calls of
`π` and `π⁻¹`.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM.Prover (grindTries)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-- **Coins that cost nothing**, when the continuation's bound holds on the values the coins can
return. -/
theorem liftCoins_bind_of_allOut {α β : Type} (cost : Rpm.Query → ℕ) (hc : ∀ n, cost (.coin n) = 0)
    (c : Rpm.Coins α) (g : α → Rpm.Comp β) {P : α → Prop} (hP : AllOut P c) (B : ℕ)
    (hg : ∀ x, P x → (g x).QueryCostAtMost cost B) :
    (Rpm.liftCoins c >>= g).QueryCostAtMost cost B := by
  induction c with
  | pure a => exact hg a hP
  | query n k ih =>
    refine ⟨by rw [hc]; omega, fun r ↦ ?_⟩
    rw [hc, Nat.sub_zero]
    exact ih r (hP r)

/-- Every value of `draws count d` is a list of `count` values of `d`. -/
theorem allOut_draws_length {A : Type} {draw : Rpm.Coins A} (h : AllOut (fun _ ↦ True) draw) :
    ∀ count : ℕ, AllOut (fun l : List A ↦ l.length = count) (draws count draw)
  | 0 => by
    simp only [draws, List.replicate_zero, List.mapM_nil]
    exact AllOut.pure' rfl
  | count + 1 => by
    simp only [draws, List.replicate_succ, List.mapM_cons]
    refine AllOut.bind (P := fun _ ↦ True) h fun x _ ↦ ?_
    refine AllOut.bind (P := fun l : List A ↦ l.length = count) (allOut_draws_length h count)
      fun xs hxs ↦ ?_
    exact AllOut.pure' (by simp [hxs])

section Unfold

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- **The honest opening of the layout** as the opening of the table with its log, then the
fold challenges and the refusal. -/
theorem zkProve_unfold {n logInvRate : ℕ} (c : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) :
    Prover.Zk.prove π c p =
      if Zk.hides p then
        proveLog π c (Zk.point p) grindTries >>= fun r ↦
          match r.1 with
          | none => pure none
          | some proof =>
            verifyFoldsWith π ⟨n + 2, logInvRate⟩ c.commitment (c.claimAt (Zk.point p)) proof >>=
              fun fo ↦ pure (match fo with
                | none => none
                | some folds => if foldsOk folds then some proof else none)
      else pure none := by
  unfold Prover.Zk.prove
  by_cases h : Zk.hides p
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← fst_proveLog]
    simp only [bind_map_left]
    refine bind_congr fun r ↦ ?_
    rcases r.1 with _ | proof
    · rfl
    · refine bind_congr fun fo ↦ ?_
      rcases fo with _ | folds
      · rfl
      · rfl
  · simp [h]

end Unfold

/-- **The statement's experiment, read in VCVio**: the choice, then `zkInnerS`. -/
theorem toOracleComp_zkExperiment (adversary : ZkCompletenessAdversary) :
    Rpm.toOracleComp (zkCompletenessExperiment adversary) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun x : Bool × Bool × Bool ↦ (⟨decide (ZkValid choice.n choice.logInvRate), x.1, x.2.1,
          x.2.2⟩ : ZkCompletenessOutcome)) <$> zkInnerS choice := by
  unfold zkCompletenessExperiment zkInnerS
  simp only [Rpm.toOracleComp_bind, toOracleComp_zkCommit, map_bind]
  refine bind_congr fun choice ↦ bind_congr fun masks ↦ bind_congr fun o ↦ ?_
  rcases o with _ | c
  · simp [toOracleComp_free_pure]
  · simp only [Rpm.toOracleComp_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    rw [zkProve_unfold]
    by_cases h : Zk.hides p
    · simp only [h, ite_true, Rpm.toOracleComp_bind, toOracleComp_proveLog, map_bind, bind_assoc]
      refine bind_congr fun r ↦ ?_
      rcases hr : r.1 with _ | proof
      · simp [sTail, claimsData, toOracleComp_free_pure]
      · simp only [sTail, Rpm.toOracleComp_bind, bind_assoc, toOracleComp_verifyFoldsWith]
        refine bind_congr fun fo ↦ ?_
        rcases fo with _ | folds
        · simp [claimsData, toOracleComp_free_pure]
        · by_cases hf : foldsOk folds = true
          · simp [hf, claimsData, toOracleComp_free_bind, toOracleComp_free_pure,
              toOracleComp_verifyWith]
          · simp [hf, claimsData, toOracleComp_free_pure]
    · simp [h, toOracleComp_free_pure, claimsData]

/-- **The refusal experiment, read in VCVio**: the choice, then `zkInnerR`. -/
theorem toOracleComp_zkRefusal (adversary : ZkCompletenessAdversary) :
    Rpm.toOracleComp (zkRefusalExperiment adversary) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun x : Bool × Bool ↦ (decide (ZkValid choice.n choice.logInvRate), x.1, x.2)) <$>
          zkInnerR choice := by
  unfold zkRefusalExperiment zkInnerR
  simp only [Rpm.toOracleComp_bind, toOracleComp_zkCommit, map_bind]
  refine bind_congr fun choice ↦ bind_congr fun masks ↦ bind_congr fun o ↦ ?_
  rcases o with _ | c
  · simp [toOracleComp_free_pure]
  · simp only [Rpm.toOracleComp_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    by_cases h : Zk.hides p
    · simp only [h, ite_true, Rpm.toOracleComp_bind, ← fst_proveLog, toOracleComp_proveLog,
        bind_map_left, map_bind]
      refine bind_congr fun r ↦ ?_
      rcases hr : r.1 with _ | proof
      · simp [rTail, toOracleComp_free_pure]
      · simp only [rTail, Rpm.toOracleComp_bind, toOracleComp_verifyFoldsWith, bind_assoc]
        refine bind_congr fun fo ↦ ?_
        rcases fo with _ | folds <;> simp [toOracleComp_free_pure]
    · simp [h, toOracleComp_free_pure]

/-- **The cut experiment, read in VCVio**: the choice, then `zkInnerC`. -/
theorem zkTicket_eq (adversary : ZkCompletenessAdversary) :
    (Rpm.toOracleComp (zkTicketOf adversary) >>= fun t ↦ (fun v ↦ (t.shape, v)) <$> honestM t) =
      Rpm.toOracleComp adversary >>= fun choice ↦ zkInnerC choice := by
  unfold zkTicketOf zkInnerC
  simp only [Rpm.toOracleComp_bind, bind_assoc, toOracleComp_zkCommit]
  refine bind_congr fun choice ↦ bind_congr fun masks ↦ bind_congr fun o ↦ ?_
  rcases o with _ | c
  · simp [toOracleComp_free_pure, badTicket]
  · simp only [Rpm.toOracleComp_bind, bind_assoc]
    refine bind_congr fun p ↦ ?_
    by_cases h : Zk.hides p
    · simp [h, toOracleComp_free_bind, toOracleComp_free_pure, toOracleComp_proveLog]
    · simp [h, toOracleComp_free_pure, badTicket]

/-- **The adversary's side makes at most `Q + 2 · 2^41 + 2^60` calls of `π` and `π⁻¹`**: the
adversary's, those of the commitments tried and the opening's. -/
theorem queryCost_zkTicketOf {adversary : ZkCompletenessAdversary} {Q : Nat}
    (h : adversary.CallsAtMost Q) :
    Common.QueryCostAtMost (Rpm.toOracleComp (zkTicketOf adversary)) Common.permutationCallCost
      (Q + (zkAttempts * 2 ^ 41 + 2 ^ 60)) := by
  rw [← Rpm.queryCostAtMost_permutationCallCost_iff]
  unfold zkTicketOf
  refine free_within_bind _ h fun choice rest hnext ↦ ?_
  refine liftCoins_bind_of_allOut _ (fun _ ↦ rfl) _ _ (allOut_draws_length (allOut_true _) _) _
    fun masks hmasks ↦ ?_
  have hcommit : (Prover.Zk.commit Rpm.queryPermutation choice.logInvRate choice.data
      masks).QueryCostAtMost Rpm.permutationCallCost (zkAttempts * 2 ^ 41) := by
    rw [Rpm.queryCostAtMost_permutationCallCost_iff, toOracleComp_zkCommit, ← hmasks]
    exact qc_simulate (qc_zkCommit _ _ _)
  rw [Nat.add_left_comm]
  refine free_bind _ hcommit fun o ↦ ?_
  rcases o with _ | committed
  · exact (show (pure _ : Rpm.Comp _).QueryCostAtMost _ (rest + 2 ^ 60) from trivial)
  · dsimp only
    refine free_bind _ (hnext committed.commitment) fun p ↦ ?_
    split
    · have hp : (proveLog Rpm.queryPermutation committed (Zk.point p) grindTries).QueryCostAtMost
          Rpm.permutationCallCost (2 ^ 60) := by
        rw [Rpm.queryCostAtMost_permutationCallCost_iff, toOracleComp_proveLog]
        exact qc_simulate (qc_proveLog _ _ (by norm_num [grindTries]))
      rw [show (2 : ℕ) ^ 60 = 2 ^ 60 + 0 from rfl]
      exact free_bind _ hp fun r ↦ trivial
    · exact trivial

end LeanPcs.Complete

end
