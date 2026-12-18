/-
  LeanVM.Protocol.Rpm.KitTransfer

  The transfer from the random-permutation model to the two-oracle random-oracle model, for any
  sponge hash over Keccak-f[1600] (`SpongeKit`) and any computation over its calls that follows
  the duplex discipline.
-/

module

public import LeanVM.Protocol.Rpm.Kit
public import LeanVM.Protocol.Errors
import Common.RomComm
import VCVio.EvalDist.Monad.Basic

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The transfer, for any sponge hash

For a kit `K` with its laws (`SpongeKit.Laws`) and a lawful padding:

* `K.blocks`: the permutation calls of a call, a hash the blocks of its padding;
* `detRun_le_rom`: for a deterministic adversary `A` of `π` and `π⁻¹` and a computation `V` over
  the calls that follows the duplex discipline (`DuplexVm`), every event of `K.detRun A V` has at
  most the probability of the same event for some adversary of the two random oracles of as many
  queries, plus `rpmError (Q + QV)`;
* `rpm_le_rom`, `rom_le_rpm`: an honest computation's events have probabilities within `rpmError`
  in the two models;
* `K.evaluations`: the hash evaluations a transcript of permutation queries holds, which are the
  hash answers the random oracle cached for the transfer's adversary (`evaluations_eq_cache`).
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-- The computation's phase of the random-oracle experiment, from the adversary's output and the
oracles' cache. -/
noncomputable def romStepOf {D α β : Type} [SampleableType D] (V : α → OracleComp (CallsOf D) β)
    (p : α × (CallsOf D).QueryCache) : ProbComp (α × β) :=
  (fun r ↦ (p.1, r.1)) <$> (simulateQ (CallsOf D).randomOracle (V p.1)).run p.2

/-- The answer of the first pair at `x`. -/
def lookupEval {D : Type} (P : List (Bytes × D)) (x : Bytes) : Option D :=
  (P.find? (·.1 = x)).map (·.2)

/-- There are `2^1600` Keccak states. -/
theorem card_keccakState : Fintype.card KeccakState = 2 ^ 1600 := by
  rw [← Common.card_kState]
  exact Fintype.card_congr stateEquiv

namespace SpongeKit

variable {D Dg E : Type} [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E]
  [Fintype Dg] [Fintype E] [SampleableType Dg] [SampleableType E] [SampleableType D]
  (K : SpongeKit D Dg E)

variable {α β : Type}

include K in
theorem card_state : Fintype.card (Common.SpState Dg E Common.KCap) = 2 ^ 1600 := by
  rw [← card_keccakState]
  exact Fintype.card_congr K.state.symm

/-! ## The duplex discipline on split states -/

/-- An admissible permutation call on lanes is admissible on split states. -/
theorem admissible_state (hK : K.Laws) {hist : List KeccakState} {x : KeccakState}
    (h : AdmissibleVm hist x) :
    Common.Admissible K.iv K.NF (hist.map K.state) (K.state x) := by
  rcases h with h | ⟨y, hy, h⟩
  · left
    have hk := hK.keep x (Vector.replicate 25 0) fun i hi ↦ by simp [h i hi]
    rw [hK.state_zero] at hk
    exact hk
  · right
    exact ⟨K.state y, List.mem_map_of_mem hy, hK.keep x y h⟩

/-- **The discipline on lanes is the discipline on split states**: a computation over the calls
whose permutation calls follow the duplex discipline on lanes, read on split states, follows
`common`'s duplex discipline. -/
theorem duplex_toRHF (hK : K.Laws) (V : OracleComp (CallsOf D) β) (hist : List KeccakState)
    (hV : DuplexVm V hist) :
    Common.Duplex K.iv K.NF (simulateQ K.toRHF V) (hist.map K.state) := by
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
      refine ⟨K.admissible_state hK hV.1, fun y ↦ ?_⟩
      have := ih (K.state.symm y) (K.state.symm y :: hist) (hV.2 _)
      rw [List.map_cons, Equiv.apply_symm_apply] at this
      exact this

/-- A map keeps the duplex discipline. -/
theorem duplex_map (f : α → β) (X : OracleComp (HFSpecOf Dg E) α)
    (hist : List (Common.SpState Dg E Common.KCap))
    (hX : Common.Duplex K.iv K.NF X hist) : Common.Duplex K.iv K.NF (f <$> X) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [map_bind]
    rcases t with n | m | x
    · exact fun u ↦ ih u hist (hX u)
    · exact fun u ↦ ih u hist (hX u)
    · exact ⟨hX.1, fun y ↦ ih y (y :: hist) (hX.2 y)⟩

/-! ## The permutation calls of the games -/

/-- **The permutation calls of a call**: a hash costs the blocks of its padding, a permutation
one. -/
def blocks : (CallsOf D).Domain → ℕ
  | .inl x => (K.pad.pad x).length
  | .inr _ => 1

/-- The cost of the game's queries (`Common.queryCost2`). -/
abbrev gameCost : (D2SpecOf Dg E).Domain → ℕ := Common.queryCost2 (Dg := Dg) K.pad

/-- The cost of the adversary's queries (`Common.queryCost`). -/
abbrev advCost : (RSpecOf Dg E).Domain → ℕ :=
  Common.queryCost (Dg := Dg) (St := Common.SpState Dg E Common.KCap) K.pad

theorem isWeightBound_advEmbed {X : OracleComp (RSpecOf Dg E) α} {n : ℕ}
    (hX : Common.QueryCostAtMost X K.advCost n) :
    Common.QueryCostAtMost (simulateQ Common.advEmbed X) K.gameCost n := by
  refine isWeightBound_simulateQ' _ _ _ (fun t ↦ ?_) hX
  rcases t with k | m | q
  · exact Common.isWeightBound_query (spec := D2SpecOf Dg E) K.gameCost (.inl k)
  · exact Common.isWeightBound_query (spec := D2SpecOf Dg E) K.gameCost (.inr (.inl m))
  · exact Common.isWeightBound_query (spec := D2SpecOf Dg E) K.gameCost (.inr (.inr (.inl q)))

theorem isWeightBound_hfEmbed_toRHF {V : OracleComp (CallsOf D) β} {n : ℕ}
    (hV : Common.QueryCostAtMost V K.blocks n) :
    Common.QueryCostAtMost (simulateQ Common.hfEmbed (simulateQ K.toRHF V)) K.gameCost n := by
  rw [← QueryImpl.simulateQ_compose]
  refine isWeightBound_simulateQ' _ _ _ (fun t ↦ ?_) hV
  rcases t with m | x
  · simp only [QueryImpl.apply_compose, toRHF, simulateQ_map]
    refine Common.isWeightBound_map _ ?_
    simp only [Common.hQuery, hq_eq, simulateQ_spec_query]
    exact Common.isWeightBound_query (spec := D2SpecOf Dg E) K.gameCost (.inr (.inl m))
  · simp only [QueryImpl.apply_compose, toRHF, simulateQ_map]
    refine Common.isWeightBound_map _ ?_
    simp only [Common.fQuery, hq_eq, simulateQ_spec_query]
    exact Common.isWeightBound_query (spec := D2SpecOf Dg E) K.gameCost (.inr (.inr (.inr _)))

/-! ## The experiment and its game -/

/-- The adversary on split states, with its transcript. -/
def advRG (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    OracleComp (RSpecOf Dg E) (α × PermutationTranscript) :=
  (simulateQ K.logRel A).run []

/-- The computation on the adversary's output, its queries read on split states. -/
def postG (V : α → OracleComp (CallsOf D) β) (z : α × PermutationTranscript) :
    OracleComp (HFSpecOf Dg E) (α × β) :=
  (fun v ↦ (z.1, v)) <$> simulateQ K.toRHF (V z.1)

/-- **The transfer game** of `K.detRun A V`. -/
def gameG (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp (CallsOf D) β) : OracleComp (D2SpecOf Dg E) (α × β) :=
  Common.rpmGame2 (pure ()) (fun _ ↦ K.advRG A) (fun _ z ↦ K.postG V z)

/-- **The experiment is the real world of the transfer game.** -/
theorem detRun_evalDistEq (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp (CallsOf D) β) :
    K.detRun A V =ᵈ Common.realGame2 K.pad K.iv (K.gameG A V) := by
  rw [realGame2_eq, gameG, Common.rpmGame2]
  simp only [simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [postG, simulateQ_map, StateT.run_map, Functor.map_map, RR,
    QueryImpl.simulateQ_compose]
  have hadv := (K.adv_relabel A [] []).symm
  simp only [logMap, List.map_nil, QueryImpl.simulateQ_compose] at hadv
  rw [detRun, advRG]
  refine EvalDistEq.trans (EvalDistEq.bind_left hadv _) ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  have h := (K.post_relabel' (V p.1.1) p.2).symm.map fun v ↦ (p.1.1, v)
  simp only [StateT.run'_eq, Functor.map_map, QueryImpl.simulateQ_compose, logMap] at h
  simp only [StateT.run'_eq, bind_pure_comp, Functor.map_map]
  exact h

theorem duplex_postG (hK : K.Laws) (V : α → OracleComp (CallsOf D) β)
    (hV : ∀ a, DuplexVm (V a) []) (z : α × PermutationTranscript) :
    Common.Duplex K.iv K.NF (K.postG V z) [] :=
  K.duplex_map _ _ [] (K.duplex_toRHF hK _ [] (hV z.1))

theorem isWeightBound_advRG_cost {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {Q : ℕ} (hA : A.IsTotalQueryBound Q) : Common.QueryCostAtMost (K.advRG A) K.advCost Q := by
  refine Common.isWeightBound_run_simulateQ K.logRel (fun _ ↦ 1) _ (fun q T ↦ ?_)
    (isWeightBound_one_of_total hA) []
  simp only [logRel, StateT.run_mk, relP]
  exact Common.isWeightBound_map _ (Common.isWeightBound_map _
    (Common.isWeightBound_query K.advCost (.inr (.inr (mapQ K.state q)))))

/-- **The permutation calls of the transfer game**: the adversary's `Q`, then at most `QV` of the
computation. -/
theorem isWeightBound_gameG {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {V : α → OracleComp (CallsOf D) β} {Q QV : ℕ} (hA : A.IsTotalQueryBound Q)
    (hV : ∀ a, Common.QueryCostAtMost (V a) K.blocks QV) :
    Common.QueryCostAtMost (K.gameG A V) K.gameCost (Q + QV) := by
  rw [gameG, Common.rpmGame2, simulateQ_pure, pure_bind]
  refine (K.isWeightBound_advEmbed (K.isWeightBound_advRG_cost hA)).bind fun z ↦ ?_
  rw [postG, simulateQ_map]
  exact Common.isWeightBound_map _ (K.isWeightBound_hfEmbed_toRHF (hV _))

/-! ## The random-oracle side -/

variable [Common.XorCancel Dg] [Common.XorCancel E] [K.pad.Lawful]

/-- The random-oracle adversary of the transfer: the adversary with the indifferentiability
simulator, its oracle queries read on lanes, its transcript dropped. -/
noncomputable def romAdvG (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    OracleComp (CSpecOf D) α :=
  (fun z ↦ z.1) <$> simulateQ K.ofRHF (Common.advS2 K.pad K.iv (K.advRG A))

theorem isWeightBound_advRG {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) : Common.QueryCostAtMost (K.advRG A) oracleCalls Q := by
  refine Common.isWeightBound_run_simulateQ K.logRel (fun _ ↦ 1) oracleCalls (fun q T ↦ ?_)
    (isWeightBound_one_of_total hA) []
  simp only [logRel, StateT.run_mk, relP]
  exact Common.isWeightBound_map _ (Common.isWeightBound_map _
    (Common.isWeightBound_query (spec := RSpecOf Dg E) oracleCalls
      (.inr (.inr (mapQ K.state q)))))

/-- Each step of the adversary with the simulator makes at most one call of the split-state
random oracles, none for a coin. -/
theorem isWeightBound_advImpl2 (t : (RSpecOf Dg E).Domain)
    (s : Common.SimState Dg E Common.KCap) :
    Common.QueryCostAtMost ((Common.advImpl2 K.pad t).run s)
      (oracleCalls : (HFSpecOf Dg E).Domain → ℕ) (oracleCalls t) := by
  have hlift : ∀ {γ : Type} (p : ProbComp γ),
      Common.QueryCostAtMost (liftM p : OracleComp (HFSpecOf Dg E) γ) oracleCalls 0 :=
    fun p ↦ Common.isWeightBound_liftM_probComp oracleCalls (fun _ ↦ rfl) p
  rcases t with n | m | q
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact (hlift _).bind fun _ ↦ Common.isWeightBound_pure _ _ 0
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact (Common.isWeightBound_query (spec := HFSpecOf Dg E) oracleCalls (.inr (.inl m))).bind
      fun _ ↦ Common.isWeightBound_pure _ _ 0
  · cases q with
    | forward x =>
      simp only [Common.advImpl2, Common.simulator2, StateT.run_mk]
      split
      · trivial
      · split
        · refine (Common.QueryCostAtMost.bind (b := 0) ?_ fun _ ↦ Common.isWeightBound_pure _ _ 0)
          unfold Common.rootedAnswer2
          split
          · exact ((Common.isWeightBound_query (spec := HFSpecOf Dg E) oracleCalls
              (.inr (.inl _))).bind fun _ ↦
                (hlift _).bind fun _ ↦ Common.isWeightBound_pure _ _ 0)
          · exact Common.isWeightBound_query (spec := HFSpecOf Dg E) oracleCalls (.inr (.inr _))
        · exact (Common.isWeightBound_query (spec := HFSpecOf Dg E) oracleCalls
            (.inr (.inr _))).bind fun _ ↦ Common.isWeightBound_pure _ _ 0
    | inverse y =>
      simp only [Common.advImpl2, Common.simulator2, StateT.run_mk]
      split
      · trivial
      · exact ((hlift _).bind fun _ ↦ Common.isWeightBound_pure _ _ 0).mono (Nat.zero_le _)

theorem isWeightBound_simulateQ_ofRHF {Y : OracleComp (HFSpecOf Dg E) β} {Q : ℕ}
    (h : Common.QueryCostAtMost Y oracleCalls Q) :
    Common.QueryCostAtMost (simulateQ K.ofRHF Y) oracleCalls Q := by
  induction Y using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    have hstep : Common.QueryCostAtMost (K.ofRHF t) oracleCalls (oracleCalls t) := by
      rcases t with n | m | x
      · exact Common.isWeightBound_query (spec := CSpecOf D) oracleCalls (.inl n)
      · exact Common.isWeightBound_map _
          (Common.isWeightBound_query (spec := CSpecOf D) oracleCalls (.inr (.inl m)))
      · exact Common.isWeightBound_map _
          (Common.isWeightBound_query (spec := CSpecOf D) oracleCalls
            (.inr (.inr (K.state.symm x))))
    exact (hstep.bind fun u ↦ ih u (h.2 u)).mono (by omega)

/-- The random-oracle adversary makes at most one oracle query per query of the adversary to `π`
or `π⁻¹`. -/
theorem isWeightBound_romAdvG {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Common.QueryCostAtMost (K.romAdvG A) oracleCalls Q := by
  refine Common.isWeightBound_map _ (K.isWeightBound_simulateQ_ofRHF ?_)
  rw [Common.advS2, StateT.run'_eq]
  exact Common.isWeightBound_map _ (Common.isWeightBound_run_simulateQ _ oracleCalls oracleCalls
    K.isWeightBound_advImpl2 (K.isWeightBound_advRG hA) _)

/-- **The random-oracle game of the transfer is the random-oracle experiment of the transfer's
adversary**, with coins. -/
theorem romGameG_le (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp (CallsOf D) β) (Ev : α × β → Prop) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 K.pad K.iv ((fun _ ↦ K.advRG A) x) >>= fun a ↦
          (fun _ z ↦ K.postG V z) x a)}[Ev a] ≤
      Pr{let z ← (simulateQ (CallsOf D).romImpl (K.romAdvG A)).run ∅ >>= romStepOf V}[Ev z] := by
  set X := Common.advS2 K.pad K.iv (K.advRG A)
  set J := (simulateQ (HFSOf Dg E).romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 K.pad K.iv ((fun _ ↦ K.advRG A) x) >>= fun a ↦
        (fun _ z ↦ K.postG V z) x a) =
      J >>= fun p ↦ (simulateQ (HFSOf Dg E).romImpl (K.postG V p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : (simulateQ (CallsOf D).romImpl (K.romAdvG A)).run ∅ >>= romStepOf V =ᵈ
      J >>= fun p ↦ romStepOf V (p.1.1, K.cmap p.2) := by
    rw [romAdvG, simulateQ_map, StateT.run_map]
    have h := K.run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p _ ↦ le_of_eq ?_
  rw [postG, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map, romStepOf,
    prEvent_map]
  have h := (K.run'_toRHF (V p.1.1) p.2).prEvent_eq (fun v ↦ Ev (p.1.1, v))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  exact h

/-! ## The transfer -/

variable [DecidablePred K.NF]

/-- **The transfer's game in the random-oracle model**: every event of `K.detRun A V` has at most
the probability of the same event in the transfer's random-oracle game (the adversary with the
indifferentiability simulator against `common`'s two random oracles, then the computation), plus
`rpmError (Q + QV)`. -/
theorem detRun_le_romGame (hK : K.Laws)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp (CallsOf D) β) (hV : ∀ a, DuplexVm (V a) []) {Q QV : ℕ}
    (hA : A.IsTotalQueryBound Q) (hVw : ∀ a, Common.QueryCostAtMost (V a) K.blocks QV)
    (Ev : α × β → Prop) :
    Pr{let z ← K.detRun A V}[Ev z] ≤
      Pr{let z ← (simulateQ (HFSOf Dg E).romImpl
          (Common.advS2 K.pad K.iv (K.advRG A))).run ∅ >>= fun p ↦
            (simulateQ (HFSOf Dg E).romImpl (K.postG V p.1)).run' p.2}[Ev z] +
        rpmError (Q + QV) := by
  rw [(K.detRun_evalDistEq A V).prEvent_eq, gameG]
  obtain ⟨h1, -⟩ := Common.transfer2_pow508 K.pad K.iv K.NF hK.final K.card_state
    Common.card_kCap (pure ()) (fun _ ↦ K.advRG A) (fun _ z ↦ K.postG V z)
    (fun _ z ↦ K.duplex_postG hK V hV z) (Q + QV) (K.isWeightBound_gameG hA hVw) Ev
  refine h1.trans (add_le_add (le_of_eq ?_) le_rfl)
  simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, map_bind]

/-- **From the random-permutation model to the two-oracle random-oracle model.** For an adversary
`A` of at most `Q` queries to `π` and `π⁻¹`, and a computation `V` over the calls that follows the
duplex discipline with at most `QV` permutation calls, every event of `K.detRun A V` has
probability at most that of the random-oracle experiment of some adversary `A'` of at most `Q`
queries to the two random oracles, plus `rpmError (Q + QV)`. -/
theorem detRun_le_rom (hK : K.Laws) (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp (CallsOf D) β) (hV : ∀ a, DuplexVm (V a) []) {Q QV : ℕ}
    (hA : A.IsTotalQueryBound Q) (hVw : ∀ a, Common.QueryCostAtMost (V a) K.blocks QV)
    (Ev : α × β → Prop) :
    ∃ A' : OracleComp (CallsOf D) α, A'.IsTotalQueryBound Q ∧
      Pr{let z ← K.detRun A V}[Ev z] ≤
        Pr{let z ← (simulateQ (CallsOf D).randomOracle A').run ∅ >>= romStepOf V}[Ev z] +
          rpmError (Q + QV) := by
  obtain ⟨A', hA', hle⟩ := exists_det_ro (romStepOf V) Ev (K.romAdvG A) Q
    (K.isWeightBound_romAdvG hA) ∅
  refine ⟨A', hA', ?_⟩
  rw [(K.detRun_evalDistEq A V).prEvent_eq, gameG]
  obtain ⟨h1, -⟩ := Common.transfer2_pow508 K.pad K.iv K.NF hK.final K.card_state
    Common.card_kCap (pure ()) (fun _ ↦ K.advRG A) (fun _ z ↦ K.postG V z)
    (fun _ z ↦ K.duplex_postG hK V hV z) (Q + QV) (K.isWeightBound_gameG hA hVw) Ev
  exact h1.trans (add_le_add ((K.romGameG_le A V Ev).trans hle) le_rfl)

/-- **An honest computation in the two models**: for a computation `X` over the calls that follows
the duplex discipline with at most `N` permutation calls, every event has probabilities in the
random-permutation model and against the two random oracles within `rpmError N`. -/
theorem rpm_rom_close (hK : K.Laws) (X : OracleComp (CallsOf D) β) {N : ℕ}
    (hd : DuplexVm X []) (hN : Common.QueryCostAtMost X K.blocks N) (p : β → Prop) :
    Pr{let v ← (simulateQ K.real X).run' []}[p v] ≤
        Pr{let v ← (simulateQ (CallsOf D).randomOracle X).run' ∅}[p v] + rpmError N ∧
      Pr{let v ← (simulateQ (CallsOf D).randomOracle X).run' ∅}[p v] ≤
        Pr{let v ← (simulateQ K.real X).run' []}[p v] + rpmError N := by
  have hG : Common.QueryCostAtMost (K.honestGame X) K.gameCost N := by
    rw [honestGame, Common.rpmGame2, simulateQ_pure, pure_bind, simulateQ_pure, pure_bind]
    exact K.isWeightBound_hfEmbed_toRHF hN
  rw [(K.rpmHonest_evalDistEq _).prEvent_eq, honestGame]
  have h := Common.transfer2_pow508 K.pad K.iv K.NF hK.final K.card_state Common.card_kCap
    (pure ()) (fun _ ↦ (pure () : OracleComp (RSpecOf Dg E) Unit))
    (fun _ _ ↦ simulateQ K.toRHF X) (fun _ _ ↦ K.duplex_toRHF hK _ [] hd) N hG p
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 K.pad K.iv ((fun _ ↦ (pure () : OracleComp (RSpecOf Dg E) Unit)) x) >>=
        fun a ↦ (fun _ _ ↦ simulateQ K.toRHF X) x a) =
      (simulateQ (HFSOf Dg E).romImpl (simulateQ K.toRHF X)).run' ∅ := by
    simp [Common.romRun2, Common.advS2]
  rw [e1, (K.run'_toRHF _ _).prEvent_eq, cmap_empty] at h
  exact h

/-! ## The hash evaluations of a transcript -/

theorem mapQ_symm_apply (q : Common.PermutationQuery (Common.SpState Dg E Common.KCap)) :
    mapQ K.state (mapQ K.state.symm q) = q := by
  cases q <;> simp [mapQ]

theorem mapQ_apply_symm (q : Common.PermutationQuery KeccakState) :
    mapQ K.state.symm (mapQ K.state q) = q := by
  cases q <;> simp [mapQ]

/-- A transcript entry, on split states. -/
def entryTo (e : Common.PermutationQuery KeccakState × KeccakState) :
    Common.PermutationQuery (Common.SpState Dg E Common.KCap) ×
      Common.SpState Dg E Common.KCap :=
  (mapQ K.state e.1, K.state e.2)

/-- A transcript entry on split states, on lanes. -/
def entryOf (e : Common.PermutationQuery (Common.SpState Dg E Common.KCap) ×
    Common.SpState Dg E Common.KCap) : Common.PermutationQuery KeccakState × KeccakState :=
  (mapQ K.state.symm e.1, K.state.symm e.2)

theorem entryTo_entryOf (e : Common.PermutationQuery (Common.SpState Dg E Common.KCap) ×
    Common.SpState Dg E Common.KCap) : K.entryTo (K.entryOf e) = e := by
  simp [entryTo, entryOf, mapQ_symm_apply]

theorem entryOf_entryTo (e : Common.PermutationQuery KeccakState × KeccakState) :
    K.entryOf (K.entryTo e) = e := by
  simp [entryTo, entryOf, mapQ_apply_symm]

/-- **The hash evaluations a transcript of permutation queries holds**: the inputs whose whole
padded sponge path the transcript contains as a chain of forward queries from the initial state
(`Common.pathsOf`, on the transcript read on split states), each with the digest of the path's
last answer. -/
def evaluations (T : PermutationTranscript) : List (Bytes × D) :=
  (Common.pathsOf K.pad K.iv (T.map K.entryTo)).map fun p ↦ (p.1, K.digest.symm p.2)

/-- **The lane transcript is the split-state log**: the adversary recording its transcript on
lanes, with the simulator, is the adversary with the simulator logging the queries in its
state. -/
theorem advImpl2_logRel (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (T : PermutationTranscript) (σ : Common.SimState Dg E Common.KCap) :
    (fun x ↦ (x.1.1, (x.2, x.1.2.map K.entryTo))) <$>
        (simulateQ (Common.advImpl2 K.pad) ((simulateQ K.logRel A).run T)).run σ =
      (simulateQ (Common.advImplLog2 K.pad) (simulateQ K.relP A)).run (σ, T.map K.entryTo) := by
  induction A using OracleComp.inductionOn generalizing T σ with
  | pure a => simp
  | query_bind q k ih =>
    simp only [StateT.run_bind, OracleQuery.input_query, relP, logRel,
      StateT.run_mk, bind_map_left, simulateQ_bind, simulateQ_query,
      OracleQuery.cont_query, id_map, map_bind]
    have h1 : (Common.advImpl2 K.pad (.inr (.inr (mapQ K.state q)))).run σ =
        (Common.simulator2 (Msg := Bytes) K.pad (mapQ K.state q)).run σ := rfl
    have h2 : (Common.advImplLog2 K.pad (.inr (.inr (mapQ K.state q)))).run
        (σ, T.map K.entryTo) = (fun z ↦ (z.1, (z.2, T.map K.entryTo ++ [(mapQ K.state q, z.1)])))
          <$> (Common.simulator2 (Msg := Bytes) K.pad (mapQ K.state q)).run σ :=
      rfl
    rw [h1, h2, bind_map_left]
    refine bind_congr fun z ↦ ?_
    have e : T.map K.entryTo ++ [(mapQ K.state q, z.1)] =
        (T ++ [(q, K.state.symm z.1)]).map K.entryTo := by
      simp [entryTo]
    rw [e, ← ih]

/-- The transfer's adversary is the adversary with the simulator logging the queries, its log
read on lanes. -/
theorem advS2_advRG (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    Common.advS2 K.pad K.iv (K.advRG A) =
      (fun y ↦ (y.1, y.2.2.map K.entryOf)) <$>
        (simulateQ (Common.advImplLog2 K.pad) (simulateQ K.relP A)).run
          (Common.SimState.init K.iv, []) := by
  have h := K.advImpl2_logRel A [] (Common.SimState.init K.iv)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, advRG, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : K.entryOf ∘ K.entryTo = id := funext K.entryOf_entryTo
  rw [e, List.map_id]

/-- Every cached hash answer is an evaluation of the simulator's rooted paths. -/
def CacheInv (σ : Common.SimState Dg E Common.KCap) (c : (HFSOf Dg E).QueryCache) : Prop :=
  ∀ m d, c (.inl m) = some d → (m, d) ∈ Common.simPaths K.pad σ

/-- A new chain keeps the old rooted paths' evaluations. -/
theorem mem_simPaths_cons {σ : Common.SimState Dg E Common.KCap}
    {e : Common.PermutationEdges (Common.SpState Dg E Common.KCap)}
    {p : Common.SpState Dg E Common.KCap × List (Dg × E)} {md : Bytes × Dg}
    (h : md ∈ Common.simPaths K.pad σ) :
    md ∈ Common.simPaths K.pad (⟨e, p :: σ.chains⟩ : Common.SimState Dg E Common.KCap) := by
  simp only [Common.simPaths, List.filterMap_cons] at h ⊢
  split <;> simp_all

/-- **One step of the simulator keeps the invariant**: it queries `H m` only to answer a fresh
forward query completing a rooted path that pads `m`, which it books. -/
theorem cacheInv_step (q : Common.PermutationQuery (Common.SpState Dg E Common.KCap))
    (σ : Common.SimState Dg E Common.KCap) (c : (HFSOf Dg E).QueryCache) (h : K.CacheInv σ c)
    {v : (Common.SpState Dg E Common.KCap × Common.SimState Dg E Common.KCap) ×
      (HFSOf Dg E).QueryCache}
    (hv : v ∈ support ((simulateQ (HFSOf Dg E).romImpl
      ((Common.simulator2 (Msg := Bytes) K.pad q).run σ)).run c)) :
    K.CacheInv v.1.2 v.2 := by
  cases q with
  | inverse y =>
    simp only [Common.simulator2, StateT.run_mk] at hv
    split at hv
    · simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
          Set.mem_singleton_iff] at hv; subst hv; exact h
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, simulateQ_pure,
        StateT.run_pure, bind_map_left, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hv
      obtain ⟨_, -, rfl⟩ := hv
      exact h
  | forward x =>
    simp only [Common.simulator2, StateT.run_mk] at hv
    split at hv
    · simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
          Set.mem_singleton_iff] at hv; subst hv; exact h
    · split at hv
      · next s β hch =>
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases hm : K.pad.unpad (β ++ [Common.blockTo s x]) with _ | m
        · rw [Common.rootedAnswer2_run_none _ hm] at hw
          obtain ⟨-, -, hc⟩ := Common.roStep_support _ c hw
          intro m' d hd
          rw [hc _ (by simp)] at hd
          exact K.mem_simPaths_cons (h m' d hd)
        · rw [Common.rootedAnswer2_run_some _ hm] at hw
          simp only [mem_support_bind_iff, support_uniformSample, Set.mem_univ, true_and,
            support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨w', hw', ec, rfl⟩ := hw
          obtain ⟨-, hself, hc⟩ := Common.roStep_support _ c hw'
          intro m' d hd
          by_cases hmm : m' = m
          · subst hmm
            rw [hself, Option.some_inj] at hd
            subst hd
            simp [Common.simPaths, hm]
          · rw [hc _ (by simpa using hmm)] at hd
            exact K.mem_simPaths_cons (h m' d hd)
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          Common.fQuery_run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        obtain ⟨-, -, hc⟩ := Common.roStep_support _ c hw
        intro m' d hd
        rw [hc _ (by simp)] at hd
        exact h m' d hd

/-- **An invariant of the simulator's state along the adversary's run**: the adversary makes
permutation queries only, so an invariant of the simulator's bookkeeping, its transcript and the
hash cache that every permutation query keeps holds after the run. -/
theorem inv_run (I : Common.SimState Dg E Common.KCap →
      List (Common.PermutationQuery (Common.SpState Dg E Common.KCap) ×
        Common.SpState Dg E Common.KCap) → (HFSOf Dg E).QueryCache → Prop)
    (hstep : ∀ (q : Common.PermutationQuery (Common.SpState Dg E Common.KCap))
      (σ : Common.SimState Dg E Common.KCap) log (c : (HFSOf Dg E).QueryCache),
      I σ log c → ∀ v ∈ support ((simulateQ (HFSOf Dg E).romImpl
        ((Common.simulator2 (Msg := Bytes) K.pad q).run σ)).run c),
        I v.1.2 (log ++ [(q, v.1.1)]) v.2)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : (Common.SimState Dg E Common.KCap ×
      List (Common.PermutationQuery (Common.SpState Dg E Common.KCap) ×
        Common.SpState Dg E Common.KCap)) × (HFSOf Dg E).QueryCache)
    (hs : I s.1.1 s.1.2 s.2) :
    ∀ w ∈ support ((simulateQ (Common.foldRO
        (Common.advImplLog2 (Msg := Bytes) K.pad)) (simulateQ K.relP A)).run s),
      I w.2.1.1 w.2.1.2 w.2.2 := by
  induction A using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro w hw
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hs
  | query_bind q k ih =>
    intro w hw
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, relP, bind_map_left, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    refine ih _ v.2 ?_ w hw
    rw [Common.foldRO_run] at hv
    simp only [support_map, Set.mem_image] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    have e : (Common.advImplLog2 (Msg := Bytes) K.pad
        (.inr (.inr (mapQ K.state q)))).run s.1 =
        (fun z ↦ (z.1, (z.2, s.1.2 ++ [(mapQ K.state q, z.1)]))) <$>
          (Common.simulator2 (Msg := Bytes) K.pad (mapQ K.state q)).run s.1.1 := rfl
    rw [e, simulateQ_map, StateT.run_map, support_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact hstep _ _ _ _ hs _ hu

/-- **The transcript's hashes are the cache's**: on every outcome of the transfer's random-oracle
adversary from the empty cache, the hash evaluations of the adversary's transcript are the random
oracle's cached hash answers. -/
theorem evaluations_eq_cache (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) × (HFSOf Dg E).QueryCache}
    (hz : z ∈ support ((simulateQ (HFSOf Dg E).romImpl
      (Common.advS2 K.pad K.iv (K.advRG A))).run ∅)) :
    lookupEval (K.evaluations z.1.2) = fun m ↦ (z.2 (.inl m)).map K.digest.symm := by
  rw [advS2_advRG, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 K.pad K.iv (simulateQ K.relP A) hw
  have hinv := K.inv_run (fun σ _ c ↦ K.CacheInv σ c)
    (fun q σ _ c h _ hv ↦ K.cacheInv_step q σ c h hv) A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay K.iv w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) K.pad) (simulateQ K.relP A)
      (Common.SimState.init K.iv, []) (∅ : (HFSOf Dg E).QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ (HFSOf Dg E).romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) K.pad)
          (simulateQ K.relP A)).run (Common.SimState.init K.iv, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_rom hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf K.pad K.iv w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map K.entryOf).map K.entryTo = w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ K.entryTo_entryOf e
  funext m
  simp only [lookupEval, evaluations, eT, List.find?_map, Option.map_map]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf K.pad K.iv w.2.1.2).find?
        ((fun p : Bytes × D ↦ decide (p.1 = m)) ∘ fun p ↦ (p.1, K.digest.symm p.2)) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [Function.comp_apply, decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf K.pad K.iv w.2.1.2).find?
        ((fun p : Bytes × D ↦ decide (p.1 = m)) ∘ fun p ↦ (p.1, K.digest.symm p.2)) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [Function.comp_apply, decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']
    rfl

end SpongeKit

end LeanVM.RpmVcv

end
