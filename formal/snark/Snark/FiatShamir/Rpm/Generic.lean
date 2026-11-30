/-
  Snark.FiatShamir.Rpm.Generic

  The transfer from the random-permutation model to the two-oracle random-oracle model for any
  adversary querying `π` and `π⁻¹`, followed by any computation over the verifier's calls that
  follows the duplex discipline: the step of leanVM's completeness proof, for any verifier.
-/

module

public import Snark.FiatShamir.Rpm.Error
public import Snark.FiatShamir.Rpm.Transfer
public import Snark.FiatShamir.WithHash
import Snark.FiatShamir.Rpm.RomRelabel
import Snark.FiatShamir.Rpm.RpmRelabel

@[expose] public section

/-!
# The transfer, for any verifier

`runAdversaryThen A V` (`Protocol/WithHash.lean`), here `detRunLogged A V` for a deterministic
adversary (`Game.lean`, where `rpmRunLogged_le_det` bounds an adversary with coins by one): an
adversary `A` against the lazily sampled permutation (its queries recorded, as in
`knowledgeSoundnessExperiment`), then a computation `V` on its output over the calls
`KeccakCalls`, with Keccak-256 the sponge over the same permutation and Keccak-f[1600] the
permutation; its outputs and the transcript. It is the real world of a transfer game
(`detRunLogged_evalDistEq`), and `Common.keccak256_transfer2` moves it to the random-oracle game
of the adversary with the indifferentiability simulator, an event of which is bounded by one of
any experiment after the transfer's random-oracle adversary (`romAdv`) that bounds it on every
run of the adversary (`romGameG_le`).

If `V` follows the duplex discipline (`DuplexVm`) and makes at most `QV` permutation calls, then
for every event `E` of the outputs there is an adversary `A'` against the two independent random
oracles, of as many queries as `A`, whose experiment (`romStep`) has `E` with probability at least
that of `detRun A V` less `rpmError (Q + QV)` (`detRun_le_rom`): coins do not help (`exists_det`).
-/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-! ## The experiment and its game -/

/-- The computation on the adversary's output, its queries read on bytes, with the adversary's
transcript. -/
def postG (V : α → OracleComp KeccakCalls β) (z : α × PermutationTranscript) :
    OracleComp HFSpec ((α × β) × PermutationTranscript) :=
  (fun v ↦ ((z.1, v), z.2)) <$> simulateQ toRHF (V z.1)

/-- **The transfer game** of `detRunLogged A V`. -/
def gameG (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) : OracleComp D2Spec ((α × β) × PermutationTranscript) :=
  Common.rpmGame2 (pure ()) (fun _ ↦ advR A) (fun _ z ↦ postG V z)

/-- **The experiment is the real world of the transfer game.** -/
theorem detRunLogged_evalDistEq (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) :
    detRunLogged A V =ᵈ Common.realGame2 Common.keccakPadding Common.KState.zero (gameG A V) := by
  rw [realGame2_eq, gameG, Common.rpmGame2]
  simp only [simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [postG, simulateQ_map, StateT.run_map, Functor.map_map, RR,
    QueryImpl.simulateQ_compose]
  have hadv := (adv_relabel A [] []).symm
  simp only [projLog, logMap, List.map_nil, QueryImpl.simulateQ_compose] at hadv
  rw [detRunLogged, advR]
  refine EvalDistEq.trans (EvalDistEq.bind_left hadv _) ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  have h := (post_relabel' (V p.1.1) p.2).symm.map fun v ↦ ((p.1.1, v), p.1.2)
  simp only [StateT.run'_eq, Functor.map_map, QueryImpl.simulateQ_compose, projLog, logMap] at h
  simp only [StateT.run'_eq, bind_pure_comp, Functor.map_map]
  exact h

/-! ## The game's discipline and permutation calls -/

theorem duplex_postG (V : α → OracleComp KeccakCalls β) (hV : ∀ a, DuplexVm (V a) [])
    (z : α × PermutationTranscript) :
    Common.Duplex Common.KState.zero Common.keccakNF (postG V z) [] :=
  duplex_map _ _ [] (duplex_toRHF _ [] (hV z.1))

/-- **The permutation calls of the transfer game**: the adversary's `Q`, then at most `QV` of the
computation. -/
theorem isWeightBound_gameG {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {V : α → OracleComp KeccakCalls β}
    {Q QV : ℕ} (hA : A.IsTotalQueryBound Q)
    (hV : ∀ a, Common.QueryCostAtMost (V a) hashBlocks QV) :
    Common.QueryCostAtMost (gameG A V) gameCost (Q + QV) := by
  rw [gameG, Common.rpmGame2, simulateQ_pure, pure_bind]
  refine (isWeightBound_advEmbed (isWeightBound_advR_cost hA)).bind fun z ↦ ?_
  rw [postG, simulateQ_map]
  exact Common.isWeightBound_map _ (isWeightBound_hfEmbed_toRHF (hV _))

/-! ## The random-oracle side -/

/-- The computation's phase of the random-oracle experiment, from the adversary's output and the
oracles' cache. -/
noncomputable def romStep (V : α → OracleComp KeccakCalls β) (p : α × KeccakCalls.QueryCache) :
    ProbComp (α × β) :=
  (fun r ↦ (p.1, r.1)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run p.2

/-- **The random-oracle game of the transfer against an experiment after the transfer's
adversary**, with coins: an event `E` of the game has probability at most that of `E'` in the
experiment `g` after `romAdv A`, if on every run of the adversary with the simulator, `E` of the
computation answered from the cache it left is at most `E'` of `g` from that cache. -/
theorem romGameG_le (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) (E : (α × β) × PermutationTranscript → Prop) {γ : Type}
    (g : α × KeccakCalls.QueryCache → ProbComp γ) (E' : γ → Prop)
    (h : ∀ p ∈ support ((simulateQ HFS.romImpl
        (Common.advS2 Common.keccakPadding Common.KState.zero (advR A))).run ∅),
      Pr{let v ← (simulateQ KeccakCalls.randomOracle (V p.1.1)).run' (cmap p.2)}[
          E ((p.1.1, v), p.1.2)] ≤
        Pr{let y ← g (p.1.1, cmap p.2)}[E' y]) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
          (fun _ z ↦ postG V z) x a)}[E a] ≤
      Pr{let y ← (simulateQ KeccakCalls.romImpl (romAdv A)).run ∅ >>= g}[E' y] := by
  set X := Common.advS2 Common.keccakPadding Common.KState.zero (advR A)
  set J := (simulateQ HFS.romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
        (fun _ z ↦ postG V z) x a) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postG V p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : (simulateQ KeccakCalls.romImpl (romAdv A)).run ∅ >>= g =ᵈ
      J >>= fun p ↦ g (p.1.1, cmap p.2) := by
    rw [romAdv, simulateQ_map, StateT.run_map]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ le_trans (le_of_eq ?_)
    (h p hp)
  rw [postG, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map]
  have h := (run'_toRHF (V p.1.1) p.2).prEvent_eq (fun v ↦ E ((p.1.1, v), p.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  rw [StateT.run'_eq, prEvent_map]
  exact h

/-! ## The transfer -/

/-- **From the random-permutation model to the two-oracle random-oracle model.** For an adversary
`A` of at most `Q` queries to `π` and `π⁻¹`, and a computation `V` that follows the duplex
discipline with at most `QV` permutation calls, every event of `detRun A V` has probability at
most that of the random-oracle experiment of some adversary `A'` of at most `Q` queries to the two
random oracles, plus `rpmError (Q + QV)`. -/
theorem detRun_le_rom (A : OracleComp (Common.permutationOracleSpec KeccakState) α) (V : α → OracleComp KeccakCalls β)
    (hV : ∀ a, DuplexVm (V a) []) {Q QV : ℕ} (hA : A.IsTotalQueryBound Q)
    (hVw : ∀ a, Common.QueryCostAtMost (V a) hashBlocks QV) (E : α × β → Prop) :
    ∃ A' : OracleComp KeccakCalls α, A'.IsTotalQueryBound Q ∧
      Pr{let z ← detRun A V}[E z] ≤
        Pr{let z ← (simulateQ KeccakCalls.randomOracle A').run ∅ >>= romStep V}[E z] +
          rpmError (Q + QV) := by
  obtain ⟨A', hA', hle⟩ := exists_det (romStep V) E (romAdv A) Q (isWeightBound_romAdv hA) ∅
  refine ⟨A', hA', ?_⟩
  rw [detRun_eq_map, prEvent_map, (detRunLogged_evalDistEq A V).prEvent_eq, gameG]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advR A)
    (fun _ z ↦ postG V z) (fun _ z ↦ duplex_postG V hV z) (Q + QV) (isWeightBound_gameG hA hVw)
    (E ∘ fun z ↦ z.1)
  refine h1.trans (add_le_add ((romGameG_le A V _ (romStep V) E fun p _ ↦ le_of_eq ?_).trans hle)
    le_rfl)
  rw [romStep, prEvent_map, StateT.run'_eq, prEvent_map]
  rfl

/-- The random-oracle experiment of `romStep` is `romExperiment`'s, without the final cache. -/
theorem romStep_eq (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool) :
    (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStep V =
      (fun w ↦ w.1) <$> LeanVM.Protocol.Rom.romExperiment A V := by
  rw [LeanVM.Protocol.Rom.romExperiment_eq, map_bind]
  refine bind_congr fun p ↦ ?_
  simp only [romStep, Functor.map_map]

end LeanVM.Rpm

end
