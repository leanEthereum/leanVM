/-
  LeanVM.Protocol.Rpm.Kit

  A sponge hash over Keccak-f[1600] as the transfer reads it: the padding, the split of the state
  into digest part, rest of the rate and capacity, and the digest on lanes. The random oracles and
  the random permutation of `common`, on the split states, against those on lane states.
-/

module

public import LeanVM.Protocol.Rpm.Game
public import LeanVM.Protocol.Rpm.Discipline
import Common.RomComm
import VCVio.EvalDist.Monad.Basic

@[expose] public section

/-!
# The transfer's reading of a sponge hash

`common`'s two-oracle transfer (`Common.transfer2`) is stated on states split into a digest part
`Dg`, the rest of the rate `E` and the capacity, for a padding into blocks `Dg × E`. A verifier
hashes to digests `D` on lanes and permutes lane states (`HashCalls D`). A `SpongeKit D Dg E` holds
what relates the two: the padding, the bijections of the states and of the digests, the initial
state and the non-final blocks. leanVM's Keccak-256 is one (`keccakKit`, `RomRelabel.lean`), and
leanPCS's SHAKE256-320 with Keccak-256 another (`LeanPcs.pcsKit`).

For a kit `K`:

* `K.hashWith π`: the hash over a permutation `π` of the lane states, and `K.real`: the calls in
  the random-permutation model, the hash over the lazily sampled permutation;
* `K.toRHF`, `K.ofRHF`, `K.cmap`: the calls read on the split states, and back;
* `run'_toRHF`, `run_ofRHF`: the random oracles on either side give the same distributions;
* `post_relabel`, `adv_relabel`: so do the lazily sampled permutations, the hash being the sponge.
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-- **A sponge hash over Keccak-f[1600], as the transfer reads it**: for digests `D` on lanes, a
state split into a digest part `Dg`, the rest of the rate `E` and the capacity. -/
structure SpongeKit (D Dg E : Type) where
  /-- The padding of the hash's inputs into blocks. -/
  pad : Common.Padding Bytes (Dg × E)
  /-- A state on lanes as a split state. -/
  state : KeccakState ≃ Common.SpState Dg E Common.KCap
  /-- A digest on lanes as a digest part. -/
  digest : D ≃ Dg
  /-- The initial state of the sponge. -/
  iv : Common.SpState Dg E Common.KCap
  /-- The non-final blocks: those a duplexing absorbs. -/
  NF : Dg × E → Prop

/-- **The laws of a kit**: the initial state is the zero state, no padding ends with a non-final
block, and a state that keeps lanes `16..24` of another keeps its capacity and is a non-final
block away. -/
structure SpongeKit.Laws {D Dg E : Type} [XorOp Dg] [XorOp E] (K : SpongeKit D Dg E) : Prop where
  state_zero : K.state (Vector.replicate 25 0) = K.iv
  final : ∀ m β B, K.pad.pad m = β ++ [B] → ¬ K.NF B
  keep : ∀ x y : KeccakState, (∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) →
    (K.state x).2 = (K.state y).2 ∧ K.NF (Common.blockTo (K.state y) (K.state x))

/-- The adversary's oracles in `common` (coins, the hash, `π` and `π⁻¹`), on split states. -/
abbrev RSpecOf (Dg E : Type) := Common.dSpec Bytes Dg (Common.SpState Dg E Common.KCap)

/-- The two random oracles of `common`, on split states: the hash and the permutation calls. -/
abbrev HFSOf (Dg E : Type) := Common.hfSpec Bytes Dg (Common.SpState Dg E Common.KCap)

/-- The two random oracles of `common`, on split states, with coins. -/
abbrev HFSpecOf (Dg E : Type) := unifSpec + HFSOf Dg E

/-- The game's oracles in `common`'s two-oracle model, on split states. -/
abbrev D2SpecOf (Dg E : Type) := Common.dSpec2 Bytes Dg (Common.SpState Dg E Common.KCap)

/-- A verifier's calls, with coins. -/
abbrev CSpecOf (D : Type) := unifSpec + HashCalls D

/-! ## Costs, for any oracles -/

theorem hq_eq {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] (t : ι) :
    Common.hq (hs := hs) t = (liftM ((unifSpec + hs).query (.inr t)) : OracleComp _ _) := rfl

theorem isWeightBound_one_of_total {ι : Type} {spec : OracleSpec ι} {α : Type}
    {oa : OracleComp spec α} {Q : ℕ} (h : oa.IsTotalQueryBound Q) :
    Common.QueryCostAtMost oa (fun _ ↦ 1) Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [Common.isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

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

namespace SpongeKit

variable {D Dg E : Type} [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E]
  [Fintype Dg] [Fintype E] [SampleableType Dg] [SampleableType E] [SampleableType D]
  (K : SpongeKit D Dg E)

/-! ## The calls read on split states -/

/-- A permutation query of the adversary, read on split states. -/
def relP : QueryImpl (Common.permutationOracleSpec KeccakState) (OracleComp (RSpecOf Dg E)) :=
  fun q ↦ K.state.symm <$> (liftM ((RSpecOf Dg E).query (.inr (.inr (mapQ K.state q)))) :
    OracleComp (RSpecOf Dg E) (Common.SpState Dg E Common.KCap))

/-- A permutation query of the adversary, read on split states, recorded in the transcript. -/
def logRel : QueryImpl (Common.permutationOracleSpec KeccakState)
    (StateT PermutationTranscript (OracleComp (RSpecOf Dg E))) := fun q ↦
  StateT.mk fun T ↦ (fun a ↦ (a, T ++ [(q, a)])) <$> K.relP q

/-- The calls of a verifier, read on split states. -/
def toRHF : QueryImpl (HashCalls D) (OracleComp (HFSpecOf Dg E))
  | .inl m => K.digest.symm <$> Common.hQuery (E := E) (C := Common.KCap) m
  | .inr s => K.state.symm <$> Common.fQuery (Msg := Bytes) (K.state s)

/-- The transfer's oracles read on lanes: coins, the hash, the permutation. -/
def ofRHF : QueryImpl (HFSpecOf Dg E) (OracleComp (CSpecOf D))
  | .inl n => liftM ((CSpecOf D).query (.inl n))
  | .inr (.inl m) =>
    K.digest <$> (liftM ((CSpecOf D).query (.inr (.inl m))) : OracleComp (CSpecOf D) D)
  | .inr (.inr x) => K.state <$>
    (liftM ((CSpecOf D).query (.inr (.inr (K.state.symm x)))) : OracleComp (CSpecOf D) KeccakState)

/-- A cache of the oracles on split states, read on lanes. -/
def cmap (c : (HFSOf Dg E).QueryCache) : (HashCalls D).QueryCache :=
  QueryCache.ofFn fun
    | .inl m => (c (.inl m)).map K.digest.symm
    | .inr s => (c (.inr (K.state s))).map K.state.symm

/-! ## The random-permutation model -/

/-- **The kit's hash over a permutation `π` of the lane states**: the sponge of the kit's padding
over `π` read on split states, its digest read on lanes. -/
def hashWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (x : Bytes) : m D :=
  K.digest.symm <$> Common.spongeWith K.pad K.iv (fun y ↦ K.state <$> π (K.state.symm y)) x

/-- **A verifier's calls in the random-permutation model**: the hash is the kit's sponge over the
lazily sampled permutation, the permutation is itself. -/
noncomputable def real :
    QueryImpl (HashCalls D) (StateT (Common.PermutationEdges KeccakState) ProbComp)
  | .inl x => K.hashWith lazyPermutationForward x
  | .inr s => lazyPermutationForward s

/-- **The experiment of a deterministic adversary and a computation**: the adversary against the
lazily sampled permutation from no edge, then a computation `V` over the calls on its output, the
hash the kit's sponge over the same permutation. -/
noncomputable def detRun {α β : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp (HashCalls D) β) : ProbComp (α × β) := do
  let (z, perms, _) ← (simulateQ loggedPermDet A).run ([], [])
  let v ← (simulateQ K.real (V z)).run' perms
  return (z, v)

/-! ## Caches -/

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [Fintype Dg] [Fintype E]
  [SampleableType Dg] [SampleableType E] [SampleableType D] in
theorem cmap_empty : K.cmap ∅ = ∅ := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m | s <;> rfl

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [Fintype Dg] [Fintype E]
  [SampleableType Dg] [SampleableType E] [SampleableType D] in
@[simp] theorem cmap_inl (c : (HFSOf Dg E).QueryCache) (m : Bytes) :
    K.cmap c (.inl m) = (c (.inl m)).map K.digest.symm := rfl

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [Fintype Dg] [Fintype E]
  [SampleableType Dg] [SampleableType E] [SampleableType D] in
@[simp] theorem cmap_inr (c : (HFSOf Dg E).QueryCache) (s : KeccakState) :
    K.cmap c (.inr s) = (c (.inr (K.state s))).map K.state.symm := rfl

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] [SampleableType Dg] [SampleableType E]
  [SampleableType D] in
theorem cmap_cacheQuery_inl (c : (HFSOf Dg E).QueryCache) (m : Bytes) (u : Dg) :
    K.cmap (c.cacheQuery (.inl m) u) = (K.cmap c).cacheQuery (.inl m) (K.digest.symm u) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m' | s
  · by_cases h : m' = m
    · subst h; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h), cmap_inl, cmap_inl,
        QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp), cmap_inr, cmap_inr,
      QueryCache.cacheQuery_of_ne _ _ (by simp)]

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] [SampleableType Dg] [SampleableType E]
  [SampleableType D] in
theorem cmap_cacheQuery_inr (c : (HFSOf Dg E).QueryCache)
    (x u : Common.SpState Dg E Common.KCap) :
    K.cmap (c.cacheQuery (.inr x) u) =
      (K.cmap c).cacheQuery (.inr (K.state.symm x)) (K.state.symm u) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m | s
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp), cmap_inl, cmap_inl,
      QueryCache.cacheQuery_of_ne _ _ (by simp)]
  · by_cases h : s = K.state.symm x
    · subst h
      rw [cmap_inr, Equiv.apply_symm_apply, QueryCache.cacheQuery_self,
        QueryCache.cacheQuery_self]
      rfl
    · have h' : K.state s ≠ x := fun e ↦ h (by rw [← e, Equiv.symm_apply_apply])
      rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h), cmap_inr, cmap_inr,
        QueryCache.cacheQuery_of_ne _ _ (by simpa using h')]

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] [SampleableType Dg] [SampleableType E]
  [SampleableType D] in
theorem cmap_cacheQuery_inr' (c : (HFSOf Dg E).QueryCache) (x : KeccakState)
    (u : Common.SpState Dg E Common.KCap) :
    K.cmap (c.cacheQuery (.inr (K.state x)) u) =
      (K.cmap c).cacheQuery (.inr x) (K.state.symm u) := by
  have h := K.cmap_cacheQuery_inr c (K.state x) u
  rwa [Equiv.symm_apply_apply] at h

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [Fintype Dg] [Fintype E]
  [SampleableType Dg] [SampleableType E] [SampleableType D] in
theorem cmap_inr_symm (c : (HFSOf Dg E).QueryCache) (x : Common.SpState Dg E Common.KCap) :
    K.cmap c (.inr (K.state.symm x)) = (c (.inr x)).map K.state.symm := by
  rw [cmap_inr, Equiv.apply_symm_apply]

/-! ## The verifier's queries read on split states -/

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] in
theorem step_toRHF (t : (HashCalls D).Domain) (c : (HFSOf Dg E).QueryCache) :
    Prod.map id K.cmap <$> (((HFSOf Dg E).romImpl ∘ₛ K.toRHF) t).run c =ᵈ
      ((HashCalls D).randomOracle t).run (K.cmap c) := by
  rcases t with m | x
  · rw [QueryImpl.apply_compose]
    simp only [toRHF, simulateQ_map, StateT.run_map, Common.run_hq, Functor.map_map]
    rw [randomOracle.run_eq, cmap_inl]
    rcases h : c (.inl m) with _ | u
    · simp only [Common.roStep_of_none h, Option.map_none, map_bind, map_pure, Prod.map,
        id, cmap_cacheQuery_inl]
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_left
        (SampleableType.map_uniformSample_evalDistEq_of_bijective K.digest.symm.bijective)
        (fun d ↦ (pure (d, (K.cmap c).cacheQuery (.inl m) d) : ProbComp _)))
      rw [bind_map_left]
      exact EvalDistEq.rfl
    · simp only [Common.roStep_of_some h, Option.map_some, map_pure]
      exact EvalDistEq.rfl
  · rw [QueryImpl.apply_compose]
    simp only [toRHF, simulateQ_map, StateT.run_map, Common.run_hq, Functor.map_map]
    rw [randomOracle.run_eq, cmap_inr]
    rcases h : c (.inr (K.state x)) with _ | u
    · simp only [Common.roStep_of_none h, Option.map_none, map_bind, map_pure, Prod.map,
        id, cmap_cacheQuery_inr']
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_left
        (SampleableType.map_uniformSample_evalDistEq_of_bijective K.state.symm.bijective)
        (fun d ↦ (pure (d, (K.cmap c).cacheQuery (.inr x) d) : ProbComp _)))
      rw [bind_map_left]
      exact EvalDistEq.rfl
    · simp only [Common.roStep_of_some h, Option.map_some, map_pure]
      exact EvalDistEq.rfl

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] in
/-- **The verifier's queries read on split states**: against `common`'s two random oracles, the
outputs are those against the two random oracles of the calls, the caches related by `cmap`. -/
theorem run'_toRHF {β : Type} (V : OracleComp (HashCalls D) β) (c : (HFSOf Dg E).QueryCache) :
    (simulateQ (HFSOf Dg E).romImpl (simulateQ K.toRHF V)).run' c =ᵈ
      (simulateQ (HashCalls D).randomOracle V).run' (K.cmap c) := by
  rw [← QueryImpl.simulateQ_compose]
  exact Common.run'_simulateQ_evalDistEq_of_inv _ _ (fun _ ↦ True) K.cmap
    (fun _ _ _ _ _ ↦ trivial) (fun t c _ ↦ K.step_toRHF t c) V c trivial

/-! ## Computations on split states, read on lanes -/

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] in
theorem step_ofRHF (t : (HFSpecOf Dg E).Domain) (c : (HFSOf Dg E).QueryCache) :
    Prod.map id K.cmap <$> ((HFSOf Dg E).romImpl t).run c =ᵈ
      (((HashCalls D).romImpl ∘ₛ K.ofRHF) t).run (K.cmap c) := by
  rcases t with n | m | x
  · rw [QueryImpl.apply_compose]
    simp only [ofRHF, simulateQ_spec_query, roSim.run_apply_inl, Functor.map_map]
    exact EvalDistEq.rfl
  · rw [QueryImpl.apply_compose]
    simp only [ofRHF, simulateQ_map, simulateQ_spec_query, StateT.run_map,
      OracleSpec.romImpl_apply_inr, randomOracle.run_eq, cmap_inl]
    rcases h : c (.inl m) with _ | u
    · simp only [Option.map_none, map_bind, map_pure, Prod.map, id, cmap_cacheQuery_inl]
      refine EvalDistEq.symm (EvalDistEq.trans (EvalDistEq.bind_left
        (SampleableType.map_uniformSample_evalDistEq_of_bijective K.digest.symm.bijective).symm
        (fun d ↦ (pure (K.digest d, (K.cmap c).cacheQuery (.inl m) d) : ProbComp _))) ?_)
      rw [bind_map_left]
      simp only [Equiv.apply_symm_apply]
      exact EvalDistEq.rfl
    · simp only [Option.map_some, map_pure, Prod.map, id, Equiv.apply_symm_apply]
      exact EvalDistEq.rfl
  · rw [QueryImpl.apply_compose]
    simp only [ofRHF, simulateQ_map, simulateQ_spec_query, StateT.run_map,
      OracleSpec.romImpl_apply_inr, randomOracle.run_eq, cmap_inr_symm]
    rcases h : c (.inr x) with _ | u
    · simp only [Option.map_none, map_bind, map_pure, Prod.map, id, cmap_cacheQuery_inr]
      refine EvalDistEq.symm (EvalDistEq.trans (EvalDistEq.bind_left
        (SampleableType.map_uniformSample_evalDistEq_of_bijective K.state.symm.bijective).symm
        (fun d ↦ (pure (K.state d, (K.cmap c).cacheQuery (.inr (K.state.symm x)) d) :
          ProbComp _))) ?_)
      rw [bind_map_left]
      simp only [Equiv.apply_symm_apply]
      exact EvalDistEq.rfl
    · simp only [Option.map_some, map_pure, Prod.map, id, Equiv.apply_symm_apply]
      exact EvalDistEq.rfl

omit [XorOp Dg] [XorOp E] [Fintype Dg] [Fintype E] in
/-- **A computation on the split-state oracles, read on lanes**: against the random oracles of
the calls (with coins), it is the computation against `common`'s two random oracles, the final
cache read through `cmap`. -/
theorem run_ofRHF {α : Type} (X : OracleComp (HFSpecOf Dg E) α) (c : (HFSOf Dg E).QueryCache) :
    (simulateQ (HashCalls D).romImpl (simulateQ K.ofRHF X)).run (K.cmap c) =ᵈ
      Prod.map id K.cmap <$> (simulateQ (HFSOf Dg E).romImpl X).run c := by
  rw [← QueryImpl.simulateQ_compose]
  exact (Common.map_run_simulateQ_evalDistEq_of_inv _ _ (fun _ ↦ True) K.cmap
    (fun _ _ _ _ _ ↦ trivial) (fun t c _ ↦ K.step_ofRHF t c) X c trivial).symm

/-! ## The real world of the game -/

/-- The real world of `common`'s two-oracle model: `H` the sponge over the lazily sampled
permutation, `π`, `π⁻¹` and `F = π` the permutation. -/
noncomputable abbrev RR : QueryImpl (D2SpecOf Dg E)
    (StateT (Common.PermutationEdges (Common.SpState Dg E Common.KCap)) ProbComp) :=
  Common.realImpl K.pad K.iv ∘ₛ Common.toOne

omit [SampleableType D] in
theorem RR_advEmbed_perm (q : Common.PermutationQuery (Common.SpState Dg E Common.KCap)) :
    (K.RR ∘ₛ Common.advEmbed) (.inr (.inr q)) = Common.lazyRandomPermutation q := by
  simp [Common.advEmbed, Common.toOne, Common.realImpl]

omit [SampleableType D] in
theorem RR_hfEmbed_toRHF_F (x : KeccakState) :
    (K.RR ∘ₛ Common.hfEmbed ∘ₛ K.toRHF) (.inr x) =
      K.state.symm <$> Common.lazyRandomPermutation (.forward (K.state x)) := by
  simp [toRHF, hq_eq, Common.hfEmbed, Common.toOne, Common.realImpl]

omit [SampleableType D] in
theorem RR_hfEmbed_toRHF_H (m : Bytes) :
    (K.RR ∘ₛ Common.hfEmbed ∘ₛ K.toRHF) (.inl m) =
      K.digest.symm <$> Common.spongeWith K.pad K.iv
        (fun x ↦ Common.lazyRandomPermutation (.forward x)) m := by
  simp [toRHF, hq_eq, Common.hfEmbed, Common.toOne, Common.realImpl]

omit [SampleableType D] in
/-- **The verifier's queries on split states in the real world are the verifier's queries in the
random-permutation model**, the permutation's edges read on lanes. -/
theorem post_relabel {β : Type} (X : OracleComp (HashCalls D) β)
    (s : Common.PermutationEdges (Common.SpState Dg E Common.KCap)) :
    Prod.map id (logMap K.state.symm) <$>
        (simulateQ (K.RR ∘ₛ Common.hfEmbed ∘ₛ K.toRHF) X).run s =ᵈ
      (simulateQ K.real X).run (logMap K.state.symm s) := by
  refine Common.map_run_simulateQ_evalDistEq_of_inv _ _ (fun _ ↦ True) (logMap K.state.symm)
    (fun _ _ _ _ _ ↦ trivial) (fun t s' _ ↦ ?_) X s trivial
  rcases t with m | x
  · rw [RR_hfEmbed_toRHF_H]
    exact (StRel.map (StRel.map (absorbAll_rel _ _ (fun y ↦ fwd_rel_equiv K.state y) _ _) _) _) s'
  · rw [RR_hfEmbed_toRHF_F]
    change _ =ᵈ (Common.lazyRandomPermutation (.forward x)).run _
    have h := lazyPerm_relabel K.state (.forward x) s'
    simp only [mapQ] at h
    rw [StateT.run_map, Functor.map_map]
    exact h

omit [SampleableType D] in
theorem post_relabel' {β : Type} (X : OracleComp (HashCalls D) β)
    (s : Common.PermutationEdges (Common.SpState Dg E Common.KCap)) :
    (simulateQ (K.RR ∘ₛ Common.hfEmbed ∘ₛ K.toRHF) X).run' s =ᵈ
      (simulateQ K.real X).run' (logMap K.state.symm s) := by
  have h := (K.post_relabel X s).map Prod.fst
  simp only [Functor.map_map] at h
  simpa [StateT.run'_eq] using h

omit [SampleableType D] in
/-- **The adversary on split states with its transcript, in the real world, is the adversary of
the random-permutation model**, the permutation's edges read on lanes. -/
theorem adv_relabel {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : Common.PermutationEdges (Common.SpState Dg E Common.KCap)) (T : PermutationTranscript) :
    (fun p ↦ (p.1.1, (logMap K.state.symm p.2, p.1.2))) <$>
        (simulateQ (K.RR ∘ₛ Common.advEmbed) ((simulateQ K.logRel A).run T)).run s =ᵈ
      (simulateQ loggedPermDet A).run (logMap K.state.symm s, T) := by
  induction A using OracleComp.inductionOn generalizing s T with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl
  | query_bind q k ih =>
    have hrel : simulateQ (K.RR ∘ₛ Common.advEmbed) (K.relP q) =
        K.state.symm <$> Common.lazyRandomPermutation (mapQ K.state q) := by
      rw [relP, simulateQ_map, simulateQ_spec_query, RR_advEmbed_perm]
    simp only [StateT.run_bind, simulateQ_bind, simulateQ_spec_query, logRel, loggedPermDet,
      loggedRandomPermutationOracles, StateT.run_mk, hrel, bind_map_left, map_bind]
    calc _ =ᵈ ((Common.lazyRandomPermutation (mapQ K.state q)).run s >>= fun a ↦
            (simulateQ loggedPermDet (k (K.state.symm a.1))).run
              (logMap K.state.symm a.2, T ++ [(q, K.state.symm a.1)])) :=
          EvalDistEq.bind_right _ fun a ↦ ih _ _ _
      _ = ((Prod.map K.state.symm (logMap K.state.symm) <$>
              (Common.lazyRandomPermutation (mapQ K.state q)).run s) >>=
            fun a ↦ (simulateQ loggedPermDet (k a.1)).run (a.2, T ++ [(q, a.1)])) := by
          rw [bind_map_left]; rfl
      _ =ᵈ _ := EvalDistEq.bind_left (lazyPerm_relabel K.state q s) _

omit [SampleableType D] in
theorem realGame2_eq {δ : Type} (X : OracleComp (D2SpecOf Dg E) δ) :
    Common.realGame2 K.pad K.iv X = (simulateQ K.RR X).run' [] := by
  rw [Common.realGame2, Common.realGame, QueryImpl.simulateQ_compose]

/-- The game of an honest computation: nothing before, no adversary, then the computation with
the hash and the direct permutation calls. -/
def honestGame {β : Type} (X : OracleComp (HashCalls D) β) : OracleComp (D2SpecOf Dg E) β :=
  Common.rpmGame2 (pure ()) (fun _ ↦ (pure () : OracleComp (RSpecOf Dg E) Unit))
    (fun _ _ ↦ simulateQ K.toRHF X)

omit [SampleableType D] in
/-- **An honest computation in the random-permutation model is the real world of its game.** -/
theorem rpmHonest_evalDistEq {β : Type} (X : OracleComp (HashCalls D) β) :
    (simulateQ K.real X).run' [] =ᵈ Common.realGame2 K.pad K.iv (K.honestGame X) := by
  rw [realGame2_eq, honestGame, Common.rpmGame2]
  simp only [simulateQ_pure, pure_bind]
  have h := (K.post_relabel' X []).symm
  simp only [logMap, List.map_nil] at h
  refine h.trans ?_
  simp only [RR, QueryImpl.simulateQ_compose]
  exact EvalDistEq.rfl

end SpongeKit

end LeanVM.RpmVcv

end
