/-
  Snark.FiatShamir.Rpm.Transfer

  The pieces of the transfer from the random-permutation model to the two-oracle random-oracle
  model that no verifier fixes: the duplex discipline on bytes, the games' query costs, and the
  transfer for a computation followed by a verifier.
-/

module

public import Snark.FiatShamir.Rpm.Cost
public import Snark.FiatShamir.Rpm.Duplex
public import Snark.FiatShamir.Rpm.Game
public import Snark.EndToEnd.Errors
public import Common.Keccak
import Snark.FiatShamir.Rpm.RomRelabel
import Snark.FiatShamir.Rpm.RpmRelabel

@[expose] public section

/-!
# The transfer's generic pieces

* `duplex_toRHF`: a computation over the calls of `Statement.lean` that follows the duplex
  discipline on lanes (`DuplexVm`) follows `common`'s on bytes (`Common.Duplex`); `duplex_map`: a
  map keeps it.
* `gameCost`, `advCost`: the costs of the game's and the adversary's queries in `common`'s
  two-oracle transfer; `isWeightBound_advEmbed`, `isWeightBound_hfEmbed_toRHF`: the adversary's
  and the verifier's queries embedded in the game keep their costs.
* `rpm_le_of_rom`: for a computation then a verifier, both following the duplex discipline, of at
  most `N` permutation calls, the rejection probability in the random-permutation model is at most
  the random-oracle experiment's plus `rpmError N`.
-/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The duplex discipline on bytes -/

/-- An admissible permutation call on lanes is admissible on bytes. -/
theorem admissible_toRpm {hist : List KeccakState} {x : KeccakState} (h : AdmissibleVm hist x) :
    Common.Admissible Common.KState.zero Common.keccakNF (hist.map KState.toRpm)
      (KState.toRpm x) := by
  rcases h with h | ⟨y, hy, h⟩
  · left
    have hk := keccakNF_of_keep x (Vector.replicate 25 0) fun i hi ↦ by simp [h i hi]
    rw [toRpm_zero] at hk
    exact hk
  · right
    exact ⟨KState.toRpm y, List.mem_map_of_mem hy, keccakNF_of_keep x y h⟩

/-- **The discipline on lanes is the discipline on bytes**: a computation over the calls of
`Statement.lean` (`HashSpec`) whose permutation calls follow the duplex discipline on lanes, read
on bytes, follows `common`'s duplex discipline (`Common.Duplex`, at the zero state, for the
non-final blocks `Common.keccakNF`). -/
theorem duplex_toRHF {β : Type} (V : OracleComp KeccakCalls β) (hist : List KeccakState)
    (hV : DuplexVm V hist) :
    Common.Duplex Common.KState.zero Common.keccakNF (simulateQ toRHF V)
      (hist.map KState.toRpm) := by
  induction V using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [duplexVm_query_bind] at hV
    rcases t with m | x
    · simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self, toRHF,
        bind_map_left]
      intro d
      exact ih _ hist (hV _)
    · simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self, toRHF,
        bind_map_left]
      refine ⟨admissible_toRpm hV.1, fun y ↦ ?_⟩
      have := ih (KState.ofRpm y) (KState.ofRpm y :: hist) (hV.2 _)
      rw [List.map_cons, toRpm_ofRpm] at this
      exact this

/-- A map keeps the duplex discipline. -/
theorem duplex_map {α β : Type} (f : α → β) (X : OracleComp HFSpec α)
    (hist : List Common.KState)
    (hX : Common.Duplex Common.KState.zero Common.keccakNF X hist) :
    Common.Duplex Common.KState.zero Common.keccakNF (f <$> X) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [map_bind]
    rcases t with n | m | x
    · exact fun u ↦ ih u hist (hX u)
    · exact fun u ↦ ih u hist (hX u)
    · exact ⟨hX.1, fun y ↦ ih y (y :: hist) (hX.2 y)⟩

/-! ## The permutation calls of the games -/

/-- Weight bounds through a stateless simulation. -/
theorem isWeightBound_simulateQ' {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {α : Type} (impl : QueryImpl spec (OracleComp spec')) (w : ι → ℕ) (w' : ι' → ℕ)
    (h : ∀ t, Common.QueryCostAtMost (impl t) w' (w t)) {X : OracleComp spec α} {n : ℕ}
    (hX : Common.QueryCostAtMost X w n) : Common.QueryCostAtMost (simulateQ impl X) w' n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self]
    exact ((h t).bind fun u ↦ ih u (hX.2 u)).mono (by omega)

/-- The cost of the game's queries (`Common.queryCost2`): a hash of `n` bytes `⌊n / 136⌋ + 1`,
a permutation query or call one. -/
abbrev gameCost : D2Spec.Domain → ℕ := Common.queryCost2 (Dg := Common.DigestBytes) Common.keccakPadding

/-- The cost of the adversary's queries (`Common.queryCost`). -/
abbrev advCost : RSpec.Domain → ℕ :=
  Common.queryCost (Dg := Common.DigestBytes) (St := Common.KState) Common.keccakPadding

/-- The adversary's permutation queries, one each. -/
theorem isWeightBound_advR_cost {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) : Common.QueryCostAtMost (advR A) advCost Q := by
  refine Common.isWeightBound_run_simulateQ logRel (fun _ ↦ 1) _ (fun q T ↦ ?_)
    (isWeightBound_one_of_total hA) []
  simp only [logRel, StateT.run_mk, relP]
  exact Common.isWeightBound_map _ (Common.isWeightBound_map _
    (Common.isWeightBound_query advCost (.inr (.inr (permQueryToRpm q)))))

theorem isWeightBound_advEmbed {α : Type} {X : OracleComp RSpec α} {n : ℕ}
    (hX : Common.QueryCostAtMost X advCost n) :
    Common.QueryCostAtMost (simulateQ Common.advEmbed X) gameCost n := by
  refine isWeightBound_simulateQ' _ _ _ (fun t ↦ ?_) hX
  rcases t with k | m | q
  · exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inl k)
  · exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inr (.inl m))
  · exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inr (.inr (.inl q)))

theorem isWeightBound_hfEmbed_toRHF {β : Type} {V : OracleComp KeccakCalls β} {n : ℕ}
    (hV : Common.QueryCostAtMost V hashBlocks n) :
    Common.QueryCostAtMost (simulateQ Common.hfEmbed (simulateQ toRHF V)) gameCost n := by
  rw [← QueryImpl.simulateQ_compose]
  refine isWeightBound_simulateQ' _ _ _ (fun t ↦ ?_) hV
  rcases t with m | x
  · simp only [QueryImpl.apply_compose, toRHF, simulateQ_map]
    refine Common.isWeightBound_map _ ?_
    simp only [Common.hQuery, hq_eq, simulateQ_spec_query]
    have := Common.isWeightBound_query (spec := D2Spec) gameCost (.inr (.inl m))
    rwa [show gameCost (.inr (.inl m)) = hashBlocks (.inl m) from Common.keccakPad_length m]
      at this
  · simp only [QueryImpl.apply_compose, toRHF, simulateQ_map]
    refine Common.isWeightBound_map _ ?_
    simp only [Common.fQuery, hq_eq, simulateQ_spec_query]
    exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inr (.inr (.inr _)))

/-! ## A computation then a verifier -/

open LeanVM.Protocol.Rom (romExperiment)

/-- The verdict of a prover then a verifier against the random oracles is the random-oracle
experiment's. -/
theorem run'_bind_eq (X : OracleComp KeccakCalls Proof) (V : Proof → OracleComp KeccakCalls Bool) :
    (simulateQ KeccakCalls.randomOracle (X >>= V)).run' ∅ = (fun z ↦ z.1.2) <$> romExperiment X V := by
  simp only [romExperiment, simulateQ_map, StateT.run_map, map_bind, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind]
  refine bind_congr fun p ↦ ?_
  simp

/-- **From the random-oracle model to the random-permutation model**, for a prover then a
verifier: if they follow the duplex discipline and make at most `N` permutation calls, the
rejection probability in the random-permutation model is at most the random-oracle experiment's
plus `rpmError N` (`Common.keccak256_transfer2`). -/
theorem rpm_le_of_rom (X : OracleComp KeccakCalls Proof) (V : Proof → OracleComp KeccakCalls Bool)
    {N : ℕ} (hd : DuplexVm (X >>= V) []) (hN : Common.QueryCostAtMost (X >>= V) hashBlocks N)
    {ε : ℝ≥0∞} (hrom : Pr{let z ← romExperiment X V}[z.1.2 = false] ≤ ε) :
    Pr{let v ← (simulateQ keccakCallsOverRandomPermutation (X >>= V)).run' []}[v = false] ≤ ε + rpmError N := by
  have hG : Common.QueryCostAtMost (honestGame (X >>= V)) gameCost N := by
    rw [honestGame, Common.rpmGame2, simulateQ_pure, pure_bind, simulateQ_pure, pure_bind]
    exact isWeightBound_hfEmbed_toRHF hN
  rw [(rpmHonest_evalDistEq _).prEvent_eq, honestGame]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ (pure () : OracleComp RSpec Unit))
    (fun _ _ ↦ simulateQ toRHF (X >>= V)) (fun _ _ ↦ duplex_toRHF _ [] hd) N hG (· = false)
  refine h1.trans (add_le_add (le_of_eq_of_le ?_ hrom) le_rfl)
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero
        ((fun _ ↦ (pure () : OracleComp RSpec Unit)) x) >>= fun a ↦
          (fun _ _ ↦ simulateQ toRHF (X >>= V)) x a) =
      (simulateQ HFS.romImpl (simulateQ toRHF (X >>= V))).run' ∅ := by
    simp [Common.romRun2, Common.advS2]
  rw [e1, (run'_toRHF _ _).prEvent_eq, cmap_empty, run'_bind_eq, prEvent_map]

end LeanVM.Rpm

end
