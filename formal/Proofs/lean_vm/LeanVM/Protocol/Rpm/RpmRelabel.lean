/-
  LeanVM.Protocol.Rpm.RpmRelabel

  The random-permutation experiment of `Security/LeanVmSoundness.lean`, on lane states, is the real world
  of `common`'s transfer game, on byte states.
-/

module

public import LeanVM.Protocol.Rpm.Game
public import LeanVM.Protocol.Rpm.RomRelabel
public import LeanVM.Protocol.WithHash

@[expose] public section

/-!
# The experiment on lanes is the real world on bytes

A uniformly random permutation of the lane states, read on bytes through `stateEquiv`, is a
uniformly random permutation of the byte states: the lazily sampled permutation on lanes
(`Common.lazyRandomPermutation` at `KState`) is the one on bytes (at `Common.KState`) with its edges read
on lanes (`lazyPerm_relabel`, `Common/Lanes.lean`). With Keccak-256 over the permutation on lanes being `common`'s sponge
over it (`keccak256With_rpm`), the experiment `knowledgeSoundnessExperimentVcv`
(`LeanVM/Protocol/ExperimentVcv.lean`) of a
deterministic adversary (`detExperiment`, `Game.lean`) is the real world `Common.realGame2` of the
transfer game `game` (`detExperiment_evalDistEq`), and so is an
honest computation such as the completeness experiment (`rpmHonest_evalDistEq`).
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The real world of the game -/

/-- The real world of `common`'s two-oracle model: `H` the sponge over the lazily sampled
permutation, `π`, `π⁻¹` and `F = π` the permutation. -/
noncomputable abbrev RR : QueryImpl D2Spec (StateT (Common.PermutationEdges Common.KState) ProbComp) :=
  Common.realImpl Common.keccakPadding Common.KState.zero ∘ₛ Common.toOne

/-! ## The verifier's queries -/

/-- `π` on lanes is the lane reading of `π` on bytes. -/
theorem perm_eq_lanePerm :
    (lazyPermutationForward : KeccakState → StateT (Common.PermutationEdges KeccakState) ProbComp KeccakState) =
      lanePerm (fun x ↦ KState.toRpm <$> lazyPermutationForward (KState.ofRpm x)) := by
  funext s
  simp only [lanePerm, Functor.map_map, ofRpm_toRpm, id_map']

/-- **leanVM's calls in the random-permutation model are the kit's real world**: Keccak-256 over
the lazily sampled permutation is `common`'s sponge over it (`keccak256With_rpm`). -/
theorem keccakCalls_eq_real : keccakCallsOverRandomPermutation = keccakKit.real := by
  funext t
  rcases t with m | x
  · change keccak256With lazyPermutationForward m = keccakKit.hashWith lazyPermutationForward m
    conv_lhs => rw [perm_eq_lanePerm, keccak256With_rpm]
    rfl
  · rfl

/-- **The verifier's queries on bytes in the real world are the verifier's queries in the
random-permutation experiment**, the permutation's edges read on lanes. -/
theorem post_relabel {β : Type} (X : OracleComp KeccakCalls β) (s : Common.PermutationEdges Common.KState) :
    Prod.map id projLog <$> (simulateQ (RR ∘ₛ Common.hfEmbed ∘ₛ toRHF) X).run s =ᵈ
      (simulateQ keccakCallsOverRandomPermutation X).run (projLog s) := by
  rw [toRHF_eq, keccakCalls_eq_real]
  exact keccakKit.post_relabel X s

/-! ## The adversary -/

/-- **The adversary on bytes with its transcript, in the real world, is the adversary of the
random-permutation experiment**, the permutation's edges read on lanes. -/
theorem adv_relabel {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) (s : Common.PermutationEdges Common.KState)
    (T : PermutationTranscript) :
    (fun p ↦ (p.1.1, (projLog p.2, p.1.2))) <$>
        (simulateQ (RR ∘ₛ Common.advEmbed) ((simulateQ logRel A).run T)).run s =ᵈ
      (simulateQ loggedPermDet A).run (projLog s, T) := by
  rw [logRel_eq]
  exact keccakKit.adv_relabel A s T

/-! ## The experiments -/

theorem post_relabel' {β : Type} (X : OracleComp KeccakCalls β) (s : Common.PermutationEdges Common.KState) :
    (simulateQ (RR ∘ₛ Common.hfEmbed ∘ₛ toRHF) X).run' s =ᵈ
      (simulateQ keccakCallsOverRandomPermutation X).run' (projLog s) := by
  rw [toRHF_eq, keccakCalls_eq_real]
  exact keccakKit.post_relabel' X s

theorem realGame2_eq {δ : Type} (D : OracleComp D2Spec δ) :
    Common.realGame2 Common.keccakPadding Common.KState.zero D = (simulateQ RR D).run' [] :=
  keccakKit.realGame2_eq D

/-- **The random-permutation experiment is the real world of the transfer game.** -/
theorem detExperiment_evalDistEq (A : DetAdversary) :
    detExperiment A =ᵈ Common.realGame2 Common.keccakPadding Common.KState.zero (game A) := by
  rw [realGame2_eq, game, Common.rpmGame2]
  simp only [simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [postR, simulateQ_map, StateT.run_map, Functor.map_map, RR,
    QueryImpl.simulateQ_compose]
  have hadv := (adv_relabel A [] []).symm
  simp only [projLog, logMap, List.map_nil, QueryImpl.simulateQ_compose] at hadv
  rw [detExperiment, advR]
  refine EvalDistEq.trans (EvalDistEq.bind_left hadv _) ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  have h := (post_relabel' (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1.1 p.1.1.1.2 p.1.1.2) p.2).symm.map
    fun v ↦ ((p.1.1, v), p.1.2)
  simp only [StateT.run'_eq, Functor.map_map, QueryImpl.simulateQ_compose, projLog, logMap] at h
  simp only [StateT.run'_eq, bind_pure_comp, Functor.map_map]
  exact h

/-- The completeness game: nothing before, no adversary, then the honest computation with the
hash and the direct permutation calls. -/
def honestGame {β : Type} (X : OracleComp KeccakCalls β) : OracleComp D2Spec β :=
  Common.rpmGame2 (pure ()) (fun _ ↦ (pure () : OracleComp RSpec Unit))
    (fun _ _ ↦ simulateQ toRHF X)

/-- **An honest computation in the random-permutation model is the real world of its game.** -/
theorem rpmHonest_evalDistEq {β : Type} (X : OracleComp KeccakCalls β) :
    (simulateQ keccakCallsOverRandomPermutation X).run' [] =ᵈ
      Common.realGame2 Common.keccakPadding Common.KState.zero (honestGame X) := by
  rw [keccakCalls_eq_real, honestGame, toRHF_eq]
  exact keccakKit.rpmHonest_evalDistEq X

end LeanVM.RpmVcv

end
