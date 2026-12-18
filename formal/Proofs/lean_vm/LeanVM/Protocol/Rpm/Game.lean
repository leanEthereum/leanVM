module

public import Security.LeanVmSoundness
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.Rom.Statement
public import Common.Lanes
public import Clean.Circuit.Explicit
import VCVio.EvalDist.Monad.Basic

/-!
# The random-permutation experiment as a transfer game

In order:

* adversaries with coins do no better than deterministic ones (`exists_det`, `exists_det_rpm`),
  and the random-permutation experiments bounded by deterministic ones (`rpmExperiment_le_det`);
* the experiment as a game of `common`'s two-oracle transfer (`game`, `romAdv`).
-/

namespace LeanVM.RpmVcv

@[expose] public section

/-!
## Adversaries with coins

Against an oracle that answers a coin uniformly, its state unchanged, and a query with a state
that the old state, the query and the answer determine, an adversary with coins does no better
than some deterministic adversary of as many oracle queries, coins not counted (`exists_det_of`):
at a coin, the best of the finitely many continuations; at an oracle query, the query followed by
the best continuation at each answer. Two instances:

* **the random oracles** (`exists_det`): the random-oracle adversary that the random-permutation
  transfer produces (`Common.advS2`: the adversary with the indifferentiability simulator) also
  flips coins, and the random-oracle bound is for adversaries querying the two oracles only;
* **the random permutation** (`exists_det_rpm`): the end statements of `Security/LeanVmSoundness.lean`
  quantify over adversaries with coins against `loggedRandomPermutationOracles`, the state the permutation's edges
  and the transcript the extractor reads. Each experiment is bounded by the experiment of a
  deterministic adversary (`DetAdversary`; `rpmExperiment_le_det`, `rpmRun_le_det`), against
  which the proofs run (`detExperiment`, `detRun`).
-/

section

open OracleComp OracleSpec
open scoped ENNReal
open LeanVM.Semantics LeanVM.Protocol.Compile

/-- Oracle calls, coins free. -/
def hashCalls : (unifSpec + KeccakCalls).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Oracle calls of any oracles beside coins, coins free. -/
def oracleCalls {ι : Type} : ℕ ⊕ ι → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem hashCalls_eq : hashCalls = oracleCalls := by
  funext t
  rcases t with n | t <;> rfl

section RandomOracle

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

theorem romImpl_inl_run (n : ℕ) (c : spec.QueryCache) :
    (spec.romImpl (.inl n)).run c = (fun x => (x, c)) <$> (unifSpec.query n : ProbComp _) := by
  simp [unifFwdImpl]

/-- The cache after a random-oracle step answering `u` at `t` from `c`. -/
def stepCache (c : spec.QueryCache) (t : spec.Domain) (u : spec.Range t) : spec.QueryCache :=
  match c t with
  | some _ => c
  | none => c.cacheQuery t u

theorem snd_eq_stepCache {c : spec.QueryCache} {t : spec.Domain}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c)) :
    z.2 = stepCache c t z.1 := by
  rw [randomOracle.run_eq] at hz
  unfold stepCache
  cases h : c t with
  | some u =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | none =>
    simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl

end RandomOracle

/-- **Derandomization**, for a stateful oracle that answers a coin uniformly, the state unchanged,
and a query with a new state that the old state, the query and the answer determine (`next`): an
adversary with coins does no better than some deterministic adversary of the same query budget,
coins not counted, for any continuation and any event. At a coin, the best of the finitely many
continuations; at an oracle query, the query followed by the best continuation at each answer. -/
theorem exists_det_of {ι σ α γ : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp)) (next : σ → (t : ι) → spec t → σ)
    (hcoin : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), z.2 = s)
    (hnext : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), z.2 = next s t z.1)
    (w : (unifSpec + spec).Domain → ℕ) (hw0 : ∀ n, w (.inl n) = 0) (hw1 : ∀ t, w (.inr t) = 1)
    (g : α × σ → ProbComp γ) (E : γ → Prop) (X : OracleComp (unifSpec + spec) α) :
    ∀ (Q : ℕ), Common.QueryCostAtMost X w Q → ∀ s : σ,
      ∃ A : OracleComp spec α, IsTotalQueryBound A Q ∧
        Pr{let y ← (simulateQ impl X).run s >>= g}[E y] ≤
          Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) A).run s >>= g}[E y] := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s
    exact ⟨pure a, trivial, by simp⟩
  | query_bind t k ih =>
    intro Q hX s
    rw [Common.isWeightBound_query_bind_iff] at hX
    obtain ⟨ht, hk⟩ := hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    rcases t with n | t
    · -- a coin: average below the best continuation
      have hk' : ∀ u, Common.QueryCostAtMost (k u) w Q := fun u ↦ by
        simpa [hw0] using hk u
      choose A hA hle using fun u ↦ ih u Q (hk' u) s
      let f : Fin (n + 1) → ℝ≥0∞ := fun u ↦
        Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) (A u)).run s >>= g}[E y]
      obtain ⟨u₀, hu₀⟩ := Finite.exists_max f
      refine ⟨A u₀, hA u₀, ?_⟩
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
      rw [hcoin n s z hz]
      exact (hle z.1).trans (hu₀ z.1)
    · -- an oracle query: query it, then follow the best continuation at each answer
      have hQ : 1 ≤ Q := hw1 t ▸ ht
      have hk' : ∀ u, Common.QueryCostAtMost (k u) w (Q - 1) := fun u ↦ hw1 t ▸ hk u
      choose A hA hle using fun u ↦ ih u (Q - 1) (hk' u) (next s t u)
      refine ⟨liftM (spec.query t) >>= A, ?_, ?_⟩
      · exact isTotalQueryBound_query_bind_iff.mpr ⟨by omega, hA⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
        rw [hnext t s z hz]
        exact hle z.1

/-- **Derandomization against random oracles**: an adversary with coins does no better than
some deterministic adversary of the same query budget, for any continuation and any event. -/
theorem exists_det_ro {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {α γ : Type}
    (g : α × spec.QueryCache → ProbComp γ) (E : γ → Prop)
    (X : OracleComp (unifSpec + spec) α) :
    ∀ (Q : ℕ), Common.QueryCostAtMost X oracleCalls Q → ∀ c : spec.QueryCache,
      ∃ A : OracleComp spec α, IsTotalQueryBound A Q ∧
        Pr{let y ← (simulateQ spec.romImpl X).run c >>= g}[E y] ≤
          Pr{let y ← (simulateQ spec.randomOracle A).run c >>= g}[E y] :=
  exists_det_of spec.romImpl stepCache
    (fun n c z hz ↦ by
      rw [romImpl_inl_run, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepCache hz) oracleCalls (fun _ ↦ rfl) (fun _ ↦ rfl) g E X

/-- **Derandomization against the random oracle**: an adversary with coins does no better than
some deterministic adversary of the same query budget, for any continuation and any event. -/
theorem exists_det {α γ : Type} (g : α × KeccakCalls.QueryCache → ProbComp γ) (E : γ → Prop)
    (X : OracleComp (unifSpec + KeccakCalls) α) :
    ∀ (Q : ℕ), Common.QueryCostAtMost X hashCalls Q → ∀ c : KeccakCalls.QueryCache,
      ∃ A : OracleComp KeccakCalls α, IsTotalQueryBound A Q ∧
        Pr{let y ← (simulateQ KeccakCalls.romImpl X).run c >>= g}[E y] ≤
          Pr{let y ← (simulateQ KeccakCalls.randomOracle A).run c >>= g}[E y] := by
  rw [hashCalls_eq]
  exact exists_det_ro g E X

/-- The random-oracle experiment (`LeanVM/Protocol/Rom/Statement.lean`) against an adversary that also has private coins. -/
noncomputable def experimentCoins (B : OracleComp (unifSpec + KeccakCalls) (ProgramAndInput × Proof)) :
    ProbComp Outcome := do
  let (z, adversaryCache) ← (simulateQ KeccakCalls.romImpl B).run ∅
  let (verdict, cache) ←
    (simulateQ KeccakCalls.randomOracle (verifierWithHash callKeccak256 callKeccakF1600 z.1.1 z.1.2 z.2)).run adversaryCache
  return ((z, verdict), cache, adversaryCache)

/-! ### The random-permutation experiments -/

/-- The oracle of a deterministic adversary: `loggedRandomPermutationOracles` (`Security/LeanVmSoundness.lean`) on `π` and
`π⁻¹`. -/
noncomputable def loggedPermDet : QueryImpl (Common.permutationOracleSpec KeccakState) (StateT (Common.PermutationEdges KeccakState × PermutationTranscript) ProbComp) :=
  fun q ↦ loggedRandomPermutationOracles (.inr q)

/-- A deterministic adversary in the random-permutation model: oracle access to `π` and `π⁻¹`,
no coins. -/
abbrev DetAdversary : Type := OracleComp (Common.permutationOracleSpec KeccakState) (ProgramAndInput × Proof)

/-- `knowledgeSoundnessExperimentVcv` (`LeanVM/Protocol/ExperimentVcv.lean`) for a deterministic
adversary. -/
noncomputable def detExperiment (A : DetAdversary) : ProbComp ExperimentOutcomeWithHash := do
  let (z, perms, transcript) ← (simulateQ loggedPermDet A).run ([], [])
  let verdict ← (simulateQ keccakCallsOverRandomPermutation (verifierWithHash callKeccak256 callKeccakF1600 z.1.1 z.1.2 z.2)).run' perms
  return ((z, verdict), transcript)

/-- `runAdversaryThen` (`Protocol/WithHash.lean`) for a deterministic adversary, without the transcript. -/
noncomputable def detRun {α β : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) : ProbComp (α × β) := do
  let (z, perms, _) ← (simulateQ loggedPermDet A).run ([], [])
  let v ← (simulateQ keccakCallsOverRandomPermutation (V z)).run' perms
  return (z, v)

/-- The edges after the lazily sampled permutation answers `a` to `q` from the edges `E`. -/
def stepLog (E : Common.PermutationEdges KeccakState) : (q : Common.PermutationQuery KeccakState) → KeccakState → (Common.PermutationEdges KeccakState)
  | .forward x, a => match Common.forwardLookup E x with
    | some _ => E
    | none => (x, a) :: E
  | .inverse y, a => match Common.inverseLookup E y with
    | some _ => E
    | none => (a, y) :: E

/-- The state after a query to `π` or `π⁻¹` is determined by its answer. -/
theorem snd_eq_stepLog {q : Common.PermutationQuery KeccakState} {s : (Common.PermutationEdges KeccakState) × PermutationTranscript}
    {z : KeccakState × (Common.PermutationEdges KeccakState × PermutationTranscript)} (hz : z ∈ support ((loggedRandomPermutationOracles (.inr q)).run s)) :
    z.2 = (stepLog s.1 q z.1, s.2 ++ [(q, z.1)]) := by
  simp only [loggedRandomPermutationOracles, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  cases q with
  | forward x =>
    simp only [Common.lazyRandomPermutation, StateT.run_mk] at hr
    rcases hx : Common.forwardLookup s.1 x with _ | y
    · rw [hx] at hr
      simp only [support_map, Set.mem_image] at hr
      obtain ⟨y, -, rfl⟩ := hr
      simp [stepLog, hx]
    · rw [hx] at hr
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp [stepLog, hx]
  | inverse y =>
    simp only [Common.lazyRandomPermutation, StateT.run_mk] at hr
    rcases hy : Common.inverseLookup s.1 y with _ | x
    · rw [hy] at hr
      simp only [support_map, Set.mem_image] at hr
      obtain ⟨x, -, rfl⟩ := hr
      simp [stepLog, hy]
    · rw [hy] at hr
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp [stepLog, hy]

/-- **Coins do not help in the random-permutation model**: against `loggedRandomPermutationOracles`, an adversary
with coins of at most `Q` queries to `π` and `π⁻¹` does no better than some deterministic
adversary of at most `Q` queries, for any continuation and any event. -/
theorem exists_det_rpm {α γ : Type} (g : α × (Common.PermutationEdges KeccakState × PermutationTranscript) → ProbComp γ) (E : γ → Prop)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) α} {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    ∃ A : OracleComp (Common.permutationOracleSpec KeccakState) α, A.IsTotalQueryBound Q ∧
      Pr{let y ← (simulateQ loggedRandomPermutationOracles B).run ([], []) >>= g}[E y] ≤
        Pr{let y ← (simulateQ loggedPermDet A).run ([], []) >>= g}[E y] :=
  exists_det_of loggedRandomPermutationOracles (fun s q a ↦ (stepLog s.1 q a, s.2 ++ [(q, a)]))
    (fun n s z hz ↦ by
      simp only [loggedRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepLog hz) Common.permutationCallCost (fun _ ↦ rfl) (fun _ ↦ rfl) g E B Q hB ([], [])

/-- **The experiment against an adversary with coins is bounded by a deterministic one's**:
for every event, some deterministic adversary of as many queries to `π` and `π⁻¹`. -/
theorem rpmExperiment_le_det {B : RandomPermutationAdversaryVcv} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (E : ExperimentOutcomeWithHash → Prop) :
    ∃ A : DetAdversary, A.IsTotalQueryBound Q ∧
      Pr{let z ← soundnessExperimentWithHash B}[E z] ≤ Pr{let z ← detExperiment A}[E z] :=
  exists_det_rpm _ E hB

/-- **`runAdversaryThen` against an adversary with coins is bounded by a deterministic one's**: for every
event of the outputs, some deterministic adversary of as many queries to `π` and `π⁻¹`. -/
theorem rpmRun_le_det {α β : Type} {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) α} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (V : α → OracleComp KeccakCalls β)
    (E : α × β → Prop) :
    ∃ A : OracleComp (Common.permutationOracleSpec KeccakState) α, A.IsTotalQueryBound Q ∧
      Pr{let z ← runAdversaryThen B V}[E z.1] ≤ Pr{let z ← detRun A V}[E z] := by
  obtain ⟨A, hA, hle⟩ := exists_det_rpm (fun p ↦ do
      let v ← (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1
      return ((p.1, v), p.2.2)) (fun z ↦ E z.1) hB
  refine ⟨A, hA, hle.trans (le_of_eq ?_)⟩
  have h : detRun A V = (fun z ↦ z.1) <$> ((simulateQ loggedPermDet A).run ([], []) >>= fun p ↦ do
      let v ← (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1
      return ((p.1, v), p.2.2)) := by
    simp only [detRun, map_bind, map_pure]
  rw [h, prEvent_map]

end

/-!
## The experiment as a transfer game

`common`'s two-oracle transfer (`Common.keccak256_transfer2`) is stated for games
`rpmGame2 pre A post` on byte states (`Common.KState`), with the hash returning 32 bytes
(`Common.DigestBytes`). Here:

* `relP`, `logRel`, `advR`: the adversary of `Security/LeanVmSoundness.lean`, its queries read on bytes
  (`permQueryToRpm`) and its answers on lanes (`KState.ofRpm`), recording its transcript;
* `toRHF`, `postR`: the verifier, its hash and permutation queries read on bytes;
* `game`: the transfer game (`pre` does nothing);
* `ofRHF`, `romAdv`: the random-oracle adversary of the transfer (`Common.advS2`, the adversary
  with the indifferentiability simulator), its queries read back on lanes, as an adversary with
  coins against the two oracles of `Statement.lean`;
* `cmap`: a cache of the byte oracles read on lanes.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec

/-- The adversary's oracles in `common` (coins, the hash, `π` and `π⁻¹`), on bytes. -/
abbrev RSpec := Common.dSpec Bytes Common.DigestBytes Common.KState

/-- The two random oracles of `common`, on bytes, with coins. -/
abbrev HFSpec := unifSpec + Common.hfSpec Bytes Common.DigestBytes Common.KState

/-- The game's oracles in `common`'s two-oracle model. -/
abbrev D2Spec := Common.dSpec2 Bytes Common.DigestBytes Common.KState

/-- The two random oracles of `common`, on bytes: the hash and the permutation calls. -/
abbrev HFS := Common.hfSpec Bytes Common.DigestBytes Common.KState

/-- The two oracles of `Statement.lean`, with coins. -/
abbrev CSpec := unifSpec + KeccakCalls

/-- A query on lanes, from a query on bytes. -/
def permQueryOfRpm : Common.PermutationQuery Common.KState → Common.PermutationQuery KeccakState
  | .forward x => .forward (KState.ofRpm x)
  | .inverse y => .inverse (KState.ofRpm y)

/-- A permutation query of the adversary, read on bytes. -/
def relP : QueryImpl (Common.permutationOracleSpec KeccakState) (OracleComp RSpec) := fun q ↦
  KState.ofRpm <$> (liftM (RSpec.query (.inr (.inr (permQueryToRpm q)))) :
    OracleComp RSpec Common.KState)

/-- A permutation query of the adversary, read on bytes, recorded in the transcript. -/
def logRel : QueryImpl (Common.permutationOracleSpec KeccakState) (StateT PermutationTranscript (OracleComp RSpec)) := fun q ↦
  StateT.mk fun T ↦ (fun a ↦ (a, T ++ [(q, a)])) <$> relP q

/-- The adversary of the transfer: the adversary on bytes, with its transcript. -/
def advR (A : DetAdversary) : OracleComp RSpec ((ProgramAndInput × Proof) × PermutationTranscript) :=
  (simulateQ logRel A).run []

/-- The two oracles of `Statement.lean`, read on bytes. -/
def toRHF : QueryImpl KeccakCalls (OracleComp HFSpec)
  | .inl m => Digest256.ofRpm <$> Common.hQuery (E := Common.KRest) (C := Common.KCap) m
  | .inr s => KState.ofRpm <$> Common.fQuery (Msg := Bytes) (KState.toRpm s)

/-- The verifier on the adversary's statement and proof, its queries read on bytes, with the
adversary's transcript. -/
def postR (z : (ProgramAndInput × Proof) × PermutationTranscript) : OracleComp HFSpec ExperimentOutcomeWithHash :=
  (fun v ↦ ((z.1, v), z.2)) <$> simulateQ toRHF (verifierWithHash callKeccak256 callKeccakF1600 z.1.1.1 z.1.1.2 z.1.2)

/-- **The transfer game** of the random-permutation experiment. -/
def game (A : DetAdversary) : OracleComp D2Spec ExperimentOutcomeWithHash :=
  Common.rpmGame2 (pure ()) (fun _ ↦ advR A) (fun _ z ↦ postR z)

/-- The transfer's oracles read on lanes: coins, the hash (its 32 bytes), the permutation. -/
def ofRHF : QueryImpl HFSpec (OracleComp CSpec)
  | .inl n => liftM (CSpec.query (.inl n))
  | .inr (.inl m) => Digest256.toRpm <$> (liftM (CSpec.query (.inr (.inl m))) : OracleComp CSpec Digest256)
  | .inr (.inr x) =>
    KState.toRpm <$> (liftM (CSpec.query (.inr (.inr (KState.ofRpm x)))) : OracleComp CSpec KeccakState)

/-- **The random-oracle adversary of the transfer**: the adversary with the indifferentiability
simulator (`Common.advS2`), its oracle queries read on lanes, its transcript dropped. -/
noncomputable def romAdv (A : DetAdversary) : OracleComp CSpec (ProgramAndInput × Proof) :=
  (fun z ↦ z.1) <$> simulateQ ofRHF
    (Common.advS2 Common.keccakPadding Common.KState.zero (advR A))

/-- A cache of the byte oracles, read on lanes. -/
def cmap (c : HFS.QueryCache) :
    KeccakCalls.QueryCache :=
  QueryCache.ofFn fun
    | .inl m => (c (.inl m)).map Digest256.ofRpm
    | .inr s => (c (.inr (KState.toRpm s))).map KState.ofRpm

end

end

end LeanVM.RpmVcv
