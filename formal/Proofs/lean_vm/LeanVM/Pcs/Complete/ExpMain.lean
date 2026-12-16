module

public import LeanVM.Pcs.Complete.ExpCut

/-!
# The statement's experiment is bounded by the cut one
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed)
open OracleComp OracleSpec
open scoped ENNReal

theorem lazy_run'_bind {α β : Type} (X : OracleComp Common.RandomPermutationOracles α)
    (f : α → OracleComp Common.RandomPermutationOracles β) (E : Common.PermutationEdges KeccakState) :
    (simulateQ Common.lazyRandomPermutationOracles (X >>= f)).run' E =
      (simulateQ Common.lazyRandomPermutationOracles X).run E >>= fun p ↦
        (simulateQ Common.lazyRandomPermutationOracles (f p.1)).run' p.2 := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

/-- **The honest side's verdict equals the experiment's after the replay**: from edges that keep the
commitment's answers, on a valid shape and coins that fit. -/
theorem inner_tail_eq (choice : CompletenessChoice) (rc : LaneRandomness K)
    (committed : Committed choice.shape) (point : Vector E choice.shape.n)
    (coins : List SwitchRandomness) (hfit : CommitCoinsFit choice.shape rc ∧
      ProveCoinsFit choice.shape coins)
    (E1 E2 E3 : Common.PermutationEdges KeccakState)
    (hc : (some committed, E2) ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation
        (commitWithHash callKeccak256 choice.shape choice.words rc))).run E1))
    (hext : Ext E2 E3) :
    (simulateQ Common.lazyRandomPermutationOracles
      (honestM ⟨choice.shape, choice.words, rc, some point, coins⟩)).run' E3 =
    (simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation
        (proveWithHash callKeccak256 callKeccakF1600 committed point coins proverFuel) >>= fun o2 ↦
      match o2 with
      | none => pure false
      | some proof =>
        simulateQ keccakCallsOverQueryPermutation
          (verifyWithHash callKeccak256 callKeccakF1600 choice.shape committed.commitment
            (committed.claimAt point) proof))).run' E3 := by
  have hrep : (simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation
        (commitWithHash callKeccak256 choice.shape choice.words rc))).run E3 =
        pure (some committed, E3) :=
    replay (fwdOnly_simulate _) E1 E2 E3 _ hc hext
  unfold honestM honestV
  dsimp only
  simp only [hfit.1, hfit.2, and_self, ite_true, simulateQ_bind]
  simp only [StateT.run'_eq, StateT.run_bind, hrep, pure_bind]
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  rcases p.1 with _ | proof
  · simp
  · simp

/-- **After the choice, the statement's experiment rejects with at most the cut experiment's
probability.** -/
theorem inner_le {Q : ℕ} (choice : CompletenessChoice)
    (hV : choice.shape.Valid) (rest : ℕ)
    (hnext : ∀ commitment, (choice.choosePoint commitment).QueryCostAtMost
      Rpm.permutationCallCost rest)
    (E1 : Common.PermutationEdges KeccakState) (hE1 : E1.length + rest ≤ Q) (hQ : Q < 2 ^ 254) :
    Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles (innerE choice)).run' E1}[b = false] ≤
      Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles (innerC choice)).run' E1}[
        b = false] := by
  unfold innerE innerC
  refine lazy_bind_le _ _ _ _ _ E1 fun r hr ↦ ?_
  obtain ⟨hr2, hrc⟩ := lazy_coins (allOut_commitCoins choice.shape) E1 r hr
  refine lazy_bind_le _ _ _ _ _ r.2 fun r2 hr2' ↦ ?_
  have hlen1 : r.2.length + rest ≤ Q := by rw [hr2]; exact hE1
  have hq : Common.QueryCostAtMost (simulateQ keccakCallsOverQueryPermutation
      (commitWithHash callKeccak256 choice.shape choice.words r.1)) Common.permutationCallCost
      (2 ^ 35) := qc_simulate (qc_commitWithHash _ _ _)
  have hr2K := hr2'
  rw [simulateQ_lazy_keccakCallsOverQueryPermutation] at hr2K
  have hsome : r2.1.isSome :=
    commit_isSome hV _ _ r2.1 (support_run_simulateQ _ _ _ _ hr2K)
  obtain ⟨hext2, hlen2⟩ := ext_of_support hq r.2 (by omega) r2 hr2'
  rcases r2 with ⟨o, E2⟩
  obtain ⟨committed, rfl⟩ := Option.isSome_iff_exists.1 hsome
  dsimp only at hext2 hlen2 ⊢
  refine lazy_bind_le _ _ _ _ _ E2 fun r3 hr3 ↦ ?_
  have hcp := (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hnext committed.commitment)
  obtain ⟨hext3, hlen3⟩ := ext_of_support hcp E2 (by omega) r3 hr3
  refine lazy_bind_le _ _ _ _ _ r3.2 fun r4 hr4 ↦ ?_
  obtain ⟨hr4e, hfitP⟩ := lazy_coins (allOut_proveCoins choice.shape) r3.2 r4 hr4
  rw [inner_tail_eq choice r.1 committed r3.1 r4.1 ⟨hrc, hfitP⟩ r.2 E2 r4.2 hr2'
    (by rw [hr4e]; exact hext3)]
  exact le_rfl

theorem pr_lazy_map {α β : Type} (f : α → β) (X : OracleComp Common.RandomPermutationOracles α)
    (E : Common.PermutationEdges KeccakState) (p : β → Prop) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (f <$> X)).run' E}[p y] =
      Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles X).run' E}[p (f b)] := by
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, StateT.run'_eq, Functor.map_map, prEvent_map,
    prEvent_map]

/-- **The statement's experiment is bounded by the cut one**: the shape valid and the honest
opening rejected or not made, for an adversary of fewer than `2^254` calls of `π` and `π⁻¹`. -/
theorem prEvent_experiment_le {adversary : CompletenessAdversary} {Q : Nat}
    (h : adversary.CallsAtMost Q) (hQ : Q < 2 ^ 254) :
    Pr{let a ← Common.runWithRandomPermutation
        (Rpm.toOracleComp (completenessExperiment adversary))}[a.1 = true ∧ a.2 = false] ≤
      Pr{let z ← runAdversaryThen (Rpm.toOracleComp (ticketOf adversary)) honestV}[
        z.1.1.shape.Valid ∧ z.1.2 = false] := by
  have hR : Pr{let z ← runAdversaryThen (Rpm.toOracleComp (ticketOf adversary)) honestV}[
        z.1.1.shape.Valid ∧ z.1.2 = false] =
      Pr{let a ← Common.runWithRandomPermutation (Rpm.toOracleComp adversary >>= fun choice ↦
        (fun b ↦ (choice.shape, b)) <$> innerC choice)}[a.1.Valid ∧ a.2 = false] := by
    rw [← ticket_eq]
    have e1 : (fun z : Ticket × Bool ↦ (z.1.shape, z.2)) <$>
        (Rpm.toOracleComp (ticketOf adversary) >>= fun t ↦
          (fun v ↦ (t, v)) <$> honestM t) =
        (Rpm.toOracleComp (ticketOf adversary) >>= fun t ↦ (fun v ↦ (t.shape, v)) <$> honestM t) := by
      simp only [map_bind, Functor.map_map]
    rw [← e1, Common.runWithRandomPermutation_map, prEvent_map]
    rw [← runAdversaryThen_fst, prEvent_map]
  rw [hR, toOracleComp_experiment, expE_eq]
  unfold Common.runWithRandomPermutation
  refine lazy_bind_le _ _ _ _ _ [] fun r hr ↦ ?_
  obtain ⟨rest, hnext, hlen, -⟩ := lazy_within _ Q h [] (by simp; omega) r hr
  rw [pr_lazy_map, pr_lazy_map]
  by_cases hV : r.1.shape.Valid
  · simp only [hV, decide_true, true_and]
    exact inner_le r.1 hV rest hnext r.2 (by simpa using hlen) hQ
  · simp [hV]

end LeanPcs.Complete

end
