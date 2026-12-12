module

public import LeanSphincs.Proof.Own.Bound
public import LeanSphincs.Proof.Rom.Game
public import LeanSphincs.Proof.Reduction.Absorb
public import LeanSphincs.Proof.Reduction.Memo
public import LeanSphincs.Proof.Transfer.Rerun

@[expose] public section

/-! The adversary's own hash calls through the transformations of the reduction chain: absorbing its SHAKE256
queries (each becomes one Keccak-256 query on the same input), memoizing its signing requests, and answering
its long hash inputs privately. None of them adds a hash query on any path. -/

open OracleComp OracleSpec
open leanSphincs.Transfer

namespace leanSphincs.Security

variable [Params]

open Internalize Short TwoOracles Absorb

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- The cost of a query of the one-oracle world: one for a hash query. -/
def worldCost : OracleWorld.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A world computation in the adversary's interface makes the same hash queries. -/
theorem ownBound_liftWorld {α : Type} {x : OracleComp OracleWorld α} {n : ℕ}
    (h : Model.QueryCostAtMost x worldCost n) : OwnBound (liftWorld x) n := by
  unfold OwnBound liftWorld
  refine isWeightBound_simulateQ liftWorldImpl worldCost ownCost (fun t => ?_) h
  rcases t with t | t <;> exact isWeightBound_query ownCost _

/-! ### Absorbing the SHAKE256 queries -/

theorem privateShake_cost (input : HashInput) (st : QueryCache ShakeSpec) :
    Model.QueryCostAtMost ((privateShake input).run st) worldCost 0 := by
  change Model.QueryCostAtMost (match st input with
    | some answer => pure (answer, st)
    | none => (fun answer => (answer, st.cacheQuery input answer)) <$>
        (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput)) worldCost 0
  split
  · exact isWeightBound_pure _ _ _
  · exact isWeightBound_map _ (isWeightBound_liftM_probComp worldCost (fun _ => rfl) _)

/-- A query of the adversary in the one-oracle world: a hash query, to Keccak-256 or SHAKE256, becomes one
Keccak-256 query; a draw and a signing request make none. -/
theorem absorbAdv_ownBound (gs : STab) (t : (HashWorld + SigningSpec).Domain) (st : QueryCache ShakeSpec) :
    OwnBound ((absorbAdv gs t).run st) (Game.ownHashCost t) := by
  rcases t with (draw | input | input) | message
  · change OwnBound (liftWorld ((fun answer => (answer, st)) <$>
      (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _))) 0
    exact ownBound_liftWorld (isWeightBound_map _ (isWeightBound_query worldCost (.inl draw)))
  · change OwnBound (liftWorld ((fun answer => (answer, st)) <$>
      (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _))) 1
    exact ownBound_liftWorld (isWeightBound_map _ (isWeightBound_query worldCost (.inr input)))
  · change OwnBound (liftWorld ((liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld HashOutput) >>=
      fun _ => (shakeAnswer IsShort gs input).run st)) 1
    refine ownBound_liftWorld ((isWeightBound_query worldCost (.inr input)).bind (b := 0) fun _ => ?_)
    unfold shakeAnswer
    split
    · exact isWeightBound_pure _ _ _
    · exact privateShake_cost input st
  · change OwnBound ((fun answer => (answer, st)) <$>
      (liftM (AdvSpec.query (.inr message)) : OracleComp AdvSpec _)) 0
    exact isWeightBound_map _ (isWeightBound_query ownCost (.inr message))

/-- The absorbed adversary makes no more hash queries than the adversary itself. -/
theorem absorb_ownBound (gs : STab) (adversary : Game.Adversary) (a : ℕ)
    (h : Game.HasOwnQueryBound adversary a) : (absorb gs adversary).OwnBound a := by
  intro pk
  change OwnBound ((simulateQ (absorbAdv gs) (adversary.main pk)).run' ∅) a
  rw [StateT.run'_eq]
  exact isWeightBound_map _ (isWeightBound_run_simulateQ (absorbAdv gs) Game.ownHashCost ownCost
    (absorbAdv_ownBound gs) (h pk) ∅)

/-! ### Memoizing the signing requests -/

theorem memoImpl_ownBound (t : AdvSpec.Domain) (record : Memo.Record) :
    OwnBound ((Memo.memoImpl t).run record) (ownCost t) := by
  rcases t with t | m
  · rw [Memo.memoImpl_world]
    exact isWeightBound_map _ (isWeightBound_query ownCost (.inl t))
  · cases hm : record m with
    | some signature =>
        rw [Memo.memoImpl_sign_some m record signature hm]
        exact isWeightBound_pure _ _ _
    | none =>
        rw [Memo.memoImpl_sign_none m record hm]
        exact isWeightBound_map _ (isWeightBound_query ownCost (.inr m))

/-- The memoizing adversary makes no more hash queries. -/
theorem memoAdv_ownBound (adversary : Adversary) (a : ℕ) (h : adversary.OwnBound a) :
    (Memo.memoAdv adversary).OwnBound a := by
  intro pk
  change OwnBound ((simulateQ Memo.memoImpl (adversary.main pk)).run' Memo.emptyRecord) a
  rw [StateT.run'_eq]
  exact isWeightBound_map _ (isWeightBound_run_simulateQ Memo.memoImpl ownCost ownCost
    memoImpl_ownBound (h pk) _)

/-! ### Answering the long inputs privately -/

theorem internalImpl_ownBound (t : AdvSpec.Domain) (cache : QueryCache HashSpec) :
    OwnBound ((internalImpl t).run cache) (ownCost t) := by
  rcases t with (draw | input) | m
  · change OwnBound ((fun answer => (answer, cache)) <$>
      (liftM (AdvSpec.query (.inl (.inl draw))) : OracleComp AdvSpec _)) 0
    exact isWeightBound_map _ (isWeightBound_query ownCost (.inl (.inl draw)))
  · change OwnBound ((if IsShort input then forward (.inl (.inr input)) else privateRead input).run cache) 1
    split_ifs with hs
    · change OwnBound ((fun answer => (answer, cache)) <$>
        (liftM (AdvSpec.query (.inl (.inr input))) : OracleComp AdvSpec _)) 1
      exact isWeightBound_map _ (isWeightBound_query ownCost (.inl (.inr input)))
    · refine Common.QueryCostAtMost.mono ?_ (Nat.zero_le 1)
      change Model.QueryCostAtMost (match cache input with
        | some answer => pure (answer, cache)
        | none => (fun answer => (answer, cache.cacheQuery input answer)) <$>
            liftWorld (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp OracleWorld HashOutput))
        ownCost 0
      split
      · exact isWeightBound_pure _ _ _
      · exact isWeightBound_map _
          (ownBound_liftWorld (isWeightBound_liftM_probComp worldCost (fun _ => rfl) _))
  · change OwnBound ((fun answer => (answer, cache)) <$>
      (liftM (AdvSpec.query (.inr m)) : OracleComp AdvSpec _)) 0
    exact isWeightBound_map _ (isWeightBound_query ownCost (.inr m))

/-- The internalized adversary makes no more hash queries: a long input is answered privately. -/
theorem internalize_ownBound (adversary : Adversary) (a : ℕ) (h : adversary.OwnBound a) :
    (internalize adversary).OwnBound a := by
  intro pk
  change OwnBound ((simulateQ internalImpl (adversary.main pk)).run' ∅) a
  rw [StateT.run'_eq]
  exact isWeightBound_map _ (isWeightBound_run_simulateQ internalImpl ownCost ownCost
    internalImpl_ownBound (h pk) _)

/-! ### The adversaries of the reduction chain -/

/-- The memoizing absorbed adversary of the reduction chain makes at most the adversary's own hash queries. -/
theorem ownBound_memo_absorb (gs : STab) (adversary : Game.Adversary) (a : ℕ)
    (h : Game.HasOwnQueryBound adversary a) : (Memo.memoAdv (absorb gs adversary)).OwnBound a :=
  memoAdv_ownBound _ a (absorb_ownBound gs adversary a h)

end leanSphincs.Security
