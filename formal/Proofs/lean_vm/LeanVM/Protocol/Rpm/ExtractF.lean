module

public import LeanVM.Protocol.Rpm.Game
import Common.Keccak
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.Rpm.Paths
public import Mathlib.CategoryTheory.Category.Basic
import Clean.Air.Verifier

/-!
# The transcript's answers are the simulator's cache

In the transfer's random-oracle world the adversary runs with the two-oracle simulator, which
answers from its cache. The extractor reads the transcript; these parts show it reads the cache:

* the transcript's hashes are the cached hash answers (`transcriptHashes_eq_of_mem_support`);
* the transcript's first forward answers are the cached `F` answers (`cacheF_fwdF0`).
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec

@[expose] public section

/-!
## The transcript's hashes are the adversary's cache

In the transfer's random-oracle world the adversary of `Security/LeanVmSoundness.lean` runs with the
two-oracle simulator of `common` (`Common.advS2`). It makes no hash query itself: the
simulator queries `H m` only when a fresh forward query completes a rooted sponge path that pads
`m`, and books the path. So the hash answers in the cache when the adversary returns are exactly
the Keccak-256 evaluations of its transcript (`lookupEvaluation (keccakEvaluationsOfTranscript T)`, which are those of
`Common.pathsOf` on the transcript's bytes, `hashesOf_transcriptPaths`):

* `advS2_advR`: the transcript the adversary records on lanes is the byte transcript `common`
  logs in the simulator's state (`Common.advImplLog2`), read on lanes;
* `Common.pathsOf_ideal2`: every evaluation of the transcript is cached;
* `cacheInv_run`: every cached hash answer is an evaluation of the simulator's rooted paths;
* `transcriptHashes_eq_of_mem_support`: hence the two agree.
-/

/-- The simulator's bookkeeping on Keccak states. -/
abbrev KSim := Common.SimState Common.DigestBytes Common.KRest Common.KCap

/-- A byte transcript. -/
abbrev RLog := List (Common.PermutationQuery Common.KState × Common.KState)

/-- A transcript entry, on bytes. -/
def entryToRpm (e : Common.PermutationQuery KeccakState × KeccakState) :
    Common.PermutationQuery Common.KState × Common.KState :=
  (permQueryToRpm e.1, KState.toRpm e.2)

/-- A byte transcript entry, on lanes. -/
def entryOfRpm (e : Common.PermutationQuery Common.KState × Common.KState) :
    Common.PermutationQuery KeccakState × KeccakState :=
  (permQueryOfRpm e.1, KState.ofRpm e.2)

theorem permQueryToRpm_ofRpm (q : Common.PermutationQuery Common.KState) :
    permQueryToRpm (permQueryOfRpm q) = q := by
  cases q <;> simp [permQueryToRpm, permQueryOfRpm, toRpm_ofRpm]

theorem permQueryOfRpm_toRpm (q : Common.PermutationQuery KeccakState) :
    permQueryOfRpm (permQueryToRpm q) = q := by
  cases q <;> simp [permQueryToRpm, permQueryOfRpm, ofRpm_toRpm]

theorem entryToRpm_ofRpm (e : Common.PermutationQuery Common.KState × Common.KState) :
    entryToRpm (entryOfRpm e) = e := by
  simp [entryToRpm, entryOfRpm, permQueryToRpm_ofRpm, toRpm_ofRpm]

theorem entryOfRpm_toRpm (e : Common.PermutationQuery KeccakState × KeccakState) :
    entryOfRpm (entryToRpm e) = e := by
  simp [entryToRpm, entryOfRpm, permQueryOfRpm_toRpm, ofRpm_toRpm]

/-! ### The two logs -/

/-- **The lane transcript is the byte log**: the adversary recording its transcript on lanes,
with the simulator, is the adversary with the simulator logging the byte queries in its state. -/
theorem advImpl2_logRel {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) (T : PermutationTranscript) (σ : KSim) :
    (fun x ↦ (x.1.1, (x.2, x.1.2.map entryToRpm))) <$>
        (simulateQ (Common.advImpl2 Common.keccakPadding) ((simulateQ logRel A).run T)).run σ =
      (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
        (σ, T.map entryToRpm) := by
  induction A using OracleComp.inductionOn generalizing T σ with
  | pure a => simp
  | query_bind q k ih =>
    simp only [StateT.run_bind, OracleQuery.input_query, relP, logRel,
      StateT.run_mk, bind_map_left, simulateQ_bind, simulateQ_query,
      OracleQuery.cont_query, id_map, map_bind]
    have h1 : (Common.advImpl2 Common.keccakPadding (.inr (.inr (permQueryToRpm q)))).run σ =
        (Common.simulator2 (Msg := Bytes) Common.keccakPadding (permQueryToRpm q)).run σ := rfl
    have h2 : (Common.advImplLog2 Common.keccakPadding (.inr (.inr (permQueryToRpm q)))).run
        (σ, T.map entryToRpm) = (fun z ↦ (z.1, (z.2, T.map entryToRpm ++ [(permQueryToRpm q, z.1)])))
          <$> (Common.simulator2 (Msg := Bytes) Common.keccakPadding (permQueryToRpm q)).run σ :=
      rfl
    rw [h1, h2, bind_map_left]
    refine bind_congr fun z ↦ ?_
    have e : T.map entryToRpm ++ [(permQueryToRpm q, z.1)] =
        (T ++ [(q, KState.ofRpm z.1)]).map entryToRpm := by
      simp [entryToRpm, toRpm_ofRpm]
    rw [e, ← ih]

/-- The transfer's adversary is the adversary with the simulator logging the byte queries, its
log read on lanes. -/
theorem advS2_advR (A : DetAdversary) :
    Common.advS2 Common.keccakPadding Common.KState.zero (advR A) =
      (fun y ↦ (y.1, y.2.2.map entryOfRpm)) <$>
        (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
          (Common.SimState.init Common.KState.zero, []) := by
  have h := advImpl2_logRel A [] (Common.SimState.init Common.KState.zero)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, advR, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : entryOfRpm ∘ entryToRpm = id := funext entryOfRpm_toRpm
  rw [e, List.map_id]

/-! ### The cache holds only the transcript's hashes -/

/-- Every cached hash answer is an evaluation of the simulator's rooted paths. -/
def CacheInv (σ : KSim) (c : HFS.QueryCache) : Prop :=
  ∀ m d, c (.inl m) = some d → (m, d) ∈ Common.simPaths Common.keccakPadding σ

/-- A new chain keeps the old rooted paths' evaluations. -/
theorem mem_simPaths_cons {σ : KSim} {e : Common.PermutationEdges Common.KState}
    {p : Common.KState × List Common.KBlock} {md : Bytes × Common.DigestBytes}
    (h : md ∈ Common.simPaths Common.keccakPadding σ) :
    md ∈ Common.simPaths Common.keccakPadding (⟨e, p :: σ.chains⟩ : KSim) := by
  simp only [Common.simPaths, List.filterMap_cons] at h ⊢
  split <;> simp_all

/-- **One step of the simulator keeps the invariant**: it queries `H m` only to answer a fresh
forward query completing a rooted path that pads `m`, which it books. -/
theorem cacheInv_step (q : Common.PermutationQuery Common.KState) (σ : KSim) (c : HFS.QueryCache)
    (h : CacheInv σ c) {v : (Common.KState × KSim) × HFS.QueryCache}
    (hv : v ∈ support ((simulateQ HFS.romImpl
      ((Common.simulator2 (Msg := Bytes) Common.keccakPadding q).run σ)).run c)) :
    CacheInv v.1.2 v.2 := by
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
        rcases hm : Common.keccakPadding.unpad (β ++ [Common.blockTo s x]) with _ | m
        · rw [Common.rootedAnswer2_run_none _ hm] at hw
          obtain ⟨-, -, hc⟩ := Common.roStep_support _ c hw
          intro m' d hd
          rw [hc _ (by simp)] at hd
          exact mem_simPaths_cons (h m' d hd)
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
            exact mem_simPaths_cons (h m' d hd)
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          Common.fQuery_run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        obtain ⟨-, -, hc⟩ := Common.roStep_support _ c hw
        intro m' d hd
        rw [hc _ (by simp)] at hd
        exact h m' d hd

/-- **An invariant of the simulator's state along the adversary's run**: the adversary makes
permutation queries only, so an invariant of the simulator's bookkeeping, its byte transcript and
the hash cache that every permutation query keeps holds after the run. -/
theorem inv_run (I : KSim → RLog → HFS.QueryCache → Prop)
    (hstep : ∀ (q : Common.PermutationQuery Common.KState) (σ : KSim) (log : RLog) (c : HFS.QueryCache),
      I σ log c → ∀ v ∈ support ((simulateQ HFS.romImpl
        ((Common.simulator2 (Msg := Bytes) Common.keccakPadding q).run σ)).run c),
        I v.1.2 (log ++ [(q, v.1.1)]) v.2)
    {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : (KSim × RLog) × HFS.QueryCache) (hs : I s.1.1 s.1.2 s.2) :
    ∀ w ∈ support ((simulateQ (Common.foldRO
        (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)) (simulateQ relP A)).run s),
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
    have e : (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding
        (.inr (.inr (permQueryToRpm q)))).run s.1 =
        (fun z ↦ (z.1, (z.2, s.1.2 ++ [(permQueryToRpm q, z.1)]))) <$>
          (Common.simulator2 (Msg := Bytes) Common.keccakPadding (permQueryToRpm q)).run
            s.1.1 := rfl
    rw [e, simulateQ_map, StateT.run_map, support_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact hstep _ _ _ _ hs _ hu

/-- **The invariant along the adversary's run**: the adversary makes permutation queries only, so
every cached hash answer is an evaluation of the simulator's rooted paths. -/
theorem cacheInv_run {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : (KSim × RLog) × HFS.QueryCache) (hs : CacheInv s.1.1 s.2) :
    ∀ w ∈ support ((simulateQ (Common.foldRO
        (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)) (simulateQ relP A)).run s),
      CacheInv w.2.1.1 w.2.2 :=
  inv_run (fun σ _ c ↦ CacheInv σ c) (fun q σ _ c h _ hv ↦ cacheInv_step q σ c h hv) A s hs

/-! ### The transcript's hashes -/

/-- On every reachable state of the transfer's ROM adversary (from the empty cache), the
Keccak-256 evaluations of the adversary's transcript are the random oracle's cached hash answers. -/
theorem transcriptHashes_eq_of_mem_support (A : DetAdversary)
    {z : ((ProgramAndInput × Proof) × PermutationTranscript) ×
      (Common.hfSpec Bytes Common.DigestBytes Common.KState).QueryCache}
    (hz : z ∈ support ((simulateQ (Common.hfSpec Bytes Common.DigestBytes Common.KState).romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advR A))).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.2) = fun m ↦ (z.2 (.inl m)).map Digest256.ofRpm := by
  rw [advS2_advR, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 Common.keccakPadding Common.KState.zero
    (simulateQ relP A) hw
  have hinv := cacheInv_run A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay Common.KState.zero w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding) (simulateQ relP A)
      (Common.SimState.init Common.KState.zero, []) (∅ : HFS.QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ HFS.romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)
          (simulateQ relP A)).run (Common.SimState.init Common.KState.zero, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_rom hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map entryOfRpm).map (fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) =
      w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e
  rw [hashesOf_transcriptPaths]
  funext m
  simp only [hashesOfB, transcriptPathsB, eT]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2).find?
        (·.1 = m) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf Common.keccakPadding Common.KState.zero
        w.2.1.2).find? (·.1 = m) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']
    rfl

/-!
## The transcript's `F` answers are the adversary's cached `F` answers

The two-oracle simulator (`Common.simulator2`) queries `F x` exactly at a forward query whose
input `x` no edge holds and completes no rooted path (the chain with `x`'s capacity, if any,
extended by the block to `x`, pads no message), and books the edge `(x, F x)`; it answers every
other query from an edge, from `H` or by sampling. Replaying the transcript, `answersByF` tells
those queries apart, and `fwdF0` keeps their answers. Along the adversary's run the simulator's
state is the log's replay and its cached `F` answers are the log's `fwdF0` (`F0Inv`, `f0Inv_step`,
`f0Inv_run`). Read on lanes: `cacheF_fwdF0`. The agreement-set extractor in the
random-permutation model reads its permutation there, so it runs on the inputs of the extractor
of the random-oracle model, which reads the cache.
-/

/-- The answer of the first forward query of a transcript at `x`. -/
def firstForward (T : PermutationTranscript) (x : KeccakState) : Option KeccakState :=
  (T.find? fun e ↦ decide (e.1 = .forward x)).map (·.2)

/-! ### The transcript's `F` answers -/

/-- **Whether the simulator answers a forward query at `x` with `F`**, in the replay `σ`: no edge
holds `x`, and the chain with `x`'s capacity, if any, extended by the block to `x`, pads no
message. -/
def answersByF (σ : TranscriptReplay) (x : KeccakState) : Bool :=
  (Common.forwardLookup σ.edges x).isNone &&
    match σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
    | some (s, bs) => (keccakUnpadded (bs ++ (List.range 17).flatMap fun i ↦
        wordBytes (Keccak.lane s i ^^^ Keccak.lane x i))).isNone
    | none => true

/-- One query: the replay's step, and a forward query the simulator answers with `F` booked with
its answer, newest first. -/
def fStep (a : TranscriptReplay × List (KeccakState × KeccakState)) :
    Common.PermutationQuery KeccakState × KeccakState →
      TranscriptReplay × List (KeccakState × KeccakState)
  | (.forward x, y) => (a.1.step (.forward x, y), if answersByF a.1 x then (x, y) :: a.2 else a.2)
  | (.inverse y, x) => (a.1.step (.inverse y, x), a.2)

/-- **The transcript's `F` answers**: at `x`, the answer of the forward query at `x` that the
simulator answers with `F`, if there is one. -/
def fwdF0 (T : PermutationTranscript) (x : KeccakState) : Option KeccakState :=
  ((T.foldl fStep (⟨[], [(Vector.replicate 25 0, [])]⟩, [])).2.find? (·.1 = x)).map (·.2)

/-- `answersByF` by the replay's branches: an edge at `x`, then the chain at `x`'s capacity. -/
theorem answersByF_eq (σ : TranscriptReplay) (x : KeccakState) :
    answersByF σ x =
      match Common.forwardLookup σ.edges x with
      | some _ => false
      | none =>
        match σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
        | some (s, bs) => (keccakUnpadded (bs ++ (List.range 17).flatMap fun i ↦
            wordBytes (Keccak.lane s i ^^^ Keccak.lane x i))).isNone
        | none => true := by
  unfold answersByF
  cases Common.forwardLookup σ.edges x <;> rfl

theorem fStep_fst (a : TranscriptReplay × List (KeccakState × KeccakState))
    (e : Common.PermutationQuery KeccakState × KeccakState) : (fStep a e).1 = a.1.step e := by
  obtain ⟨q, y⟩ := e
  cases q <;> rfl

/-- **The fold's replay is the transcript's replay.** -/
theorem foldl_fStep_fst (T : PermutationTranscript)
    (a : TranscriptReplay × List (KeccakState × KeccakState)) :
    (T.foldl fStep a).1 = T.foldl TranscriptReplay.step a.1 := by
  induction T generalizing a with
  | nil => rfl
  | cons e T ih => rw [List.foldl_cons, List.foldl_cons, ih, fStep_fst]

theorem fwdF0_append_forward (L : PermutationTranscript) (x y z : KeccakState) :
    fwdF0 (L ++ [(.forward x, y)]) z =
      if answersByF (L.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩) x &&
        decide (x = z) then some y else fwdF0 L z := by
  unfold fwdF0
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize hA : L.foldl fStep (⟨[], [(Vector.replicate 25 0, [])]⟩, []) = A
  have h1 : L.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩ = A.1 := by
    rw [← hA, foldl_fStep_fst]
  rw [h1]
  simp only [fStep]
  by_cases hb : answersByF A.1 x
  · by_cases hxz : x = z
    · subst hxz
      simp [hb]
    · simp [hb, hxz]
  · simp [hb]

theorem fwdF0_append_inverse (L : PermutationTranscript) (y x z : KeccakState) :
    fwdF0 (L ++ [(.inverse y, x)]) z = fwdF0 L z := by
  unfold fwdF0
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-! ### The padding test on the last block

A path's bytes are whole blocks (`spongePaths_length_mod`), so the chain extended by the block to
`x` pads a message exactly when that block alone does (`keccakUnpadded_append_block`):
`answersByF_block`. -/

/-- The block from `s` to `x` has `rate` bytes. -/
theorem length_block (s x : KeccakState) :
    ((List.range 17).flatMap fun i ↦ wordBytes (Keccak.lane s i ^^^ Keccak.lane x i)).length =
      rate := by
  have hw : ∀ w : UInt64, (wordBytes w).length = 8 := fun _ ↦ rfl
  rw [List.length_flatMap]
  simp only [hw]
  rfl

/-- **Whole blocks before a block do not change whether it pads a message.** -/
theorem keccakUnpadded_append_block {bs blk : Bytes} (hbs : bs.length % rate = 0)
    (hblk : blk.length = rate) :
    (keccakUnpadded (bs ++ blk)).isNone = (keccakUnpadded blk).isNone := by
  simp only [rate] at hbs hblk
  have key : (∃ m, keccakPadded m = bs ++ blk) ↔ ∃ m, keccakPadded m = blk := by
    constructor
    · rintro ⟨m, hm⟩
      have hl := length_padded m
      rw [hm, List.length_append, hblk] at hl
      have hk : 136 * (m.length / 136) = bs.length := by omega
      refine ⟨m.drop bs.length, ?_⟩
      have hm' := hm
      simp only [keccakPadded, rate, hk] at hm'
      have htl : (m.take bs.length).length = bs.length := by simp; omega
      have h2 := (List.append_inj hm' htl).2
      have h0 : (m.drop bs.length).length / 136 = 0 := by simp; omega
      simp only [keccakPadded, rate, h0, Nat.mul_zero, List.take_zero, List.drop_zero,
        List.nil_append]
      exact h2
    · rintro ⟨m, hm⟩
      have hl := length_padded m
      rw [hm, hblk] at hl
      have h0 : m.length / 136 = 0 := by omega
      refine ⟨bs ++ m, ?_⟩
      have hk : 136 * ((bs ++ m).length / 136) = bs.length := by simp; omega
      simp only [keccakPadded, rate, hk, List.take_left' rfl, List.drop_left' rfl]
      rw [← hm]
      simp only [keccakPadded, rate, h0, Nat.mul_zero, List.take_zero, List.drop_zero,
        List.nil_append]
  rcases h1 : keccakUnpadded (bs ++ blk) with _ | m1 <;>
    rcases h2 : keccakUnpadded blk with _ | m2
  · rfl
  · obtain ⟨m, hm⟩ := key.mpr ⟨m2, (unpad_eq_some_iff _ _).mp h2⟩
    rw [(unpad_eq_some_iff _ _).mpr hm] at h1
    cases h1
  · obtain ⟨m, hm⟩ := key.mp ⟨m1, (unpad_eq_some_iff _ _).mp h1⟩
    rw [(unpad_eq_some_iff _ _).mpr hm] at h2
    cases h2
  · rfl

/-- A step keeps every path's bytes whole blocks. -/
theorem step_spongePaths_length {σ : TranscriptReplay}
    (h : ∀ p ∈ σ.spongePaths, p.2.length % rate = 0)
    (e : Common.PermutationQuery KeccakState × KeccakState) :
    ∀ p ∈ (σ.step e).spongePaths, p.2.length % rate = 0 := by
  obtain ⟨q, y⟩ := e
  cases q with
  | forward x =>
    simp only [TranscriptReplay.step]
    split
    · exact h
    · split
      · next s bs hf =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [List.length_append, length_block, Nat.add_mod_right]
          exact h _ (List.mem_of_find?_eq_some hf)
        · exact h p hp
      · exact h
  | inverse z =>
    simp only [TranscriptReplay.step]
    split <;> exact h

/-- **A path's bytes are whole blocks.** -/
theorem spongePaths_length_mod (T : PermutationTranscript) :
    ∀ p ∈ (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩).spongePaths,
      p.2.length % rate = 0 := by
  suffices h : ∀ (T : PermutationTranscript) (σ : TranscriptReplay),
      (∀ p ∈ σ.spongePaths, p.2.length % rate = 0) →
        ∀ p ∈ (T.foldl TranscriptReplay.step σ).spongePaths, p.2.length % rate = 0 from
    h T _ fun p hp ↦ by simp at hp; simp [hp]
  intro T
  induction T with
  | nil => exact fun _ h ↦ h
  | cons e T ih => exact fun σ h ↦ ih _ (step_spongePaths_length h e)

/-- **`answersByF` with the padding tested on the last block**, where the paths' bytes are whole
blocks (as on every replay of a transcript, `spongePaths_length_mod`). -/
theorem answersByF_block {σ : TranscriptReplay} (h : ∀ p ∈ σ.spongePaths, p.2.length % rate = 0)
    (x : KeccakState) :
    answersByF σ x = ((Common.forwardLookup σ.edges x).isNone &&
      match σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
      | some (s, _) => (keccakUnpadded ((List.range 17).flatMap fun i ↦
          wordBytes (Keccak.lane s i ^^^ Keccak.lane x i))).isNone
      | none => true) := by
  unfold answersByF
  rcases hf : σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
    _ | ⟨s, bs⟩
  · simp only [hf]
  · simp only [hf]
    rw [keccakUnpadded_append_block (h _ (List.mem_of_find?_eq_some hf)) (length_block s x)]

/-! ### On bytes -/

/-- `answersByF` on the simulator's bookkeeping on bytes, by the simulator's branches. -/
def answersByFB (σ : KSim) (x : Common.KState) : Bool :=
  match Common.forwardLookup σ.edges x with
  | some _ => false
  | none =>
    match Common.chainOf σ.chains x with
    | some (s, β) => (Common.keccakUnpad (β ++ [Common.blockTo s x])).isNone
    | none => true

/-- **`answersByF` on lanes is `answersByFB` on bytes.** -/
theorem answersByF_replayOf (σ : KSim) (x : KeccakState) :
    answersByF (replayOf σ) x = answersByFB σ (KState.toRpm x) := by
  have hl := fwdLookup_logMap stateEquiv σ.edges x
  simp only [stateEquiv_apply] at hl
  rw [answersByF_eq]
  simp only [answersByFB, replayOf, projLog, hl]
  rcases hf : Common.forwardLookup σ.edges (KState.toRpm x) with _ | z
  · simp only [Option.map_none, List.find?_map]
    have hP : ((fun p : KeccakState × Bytes ↦ decide (p.1.toList.drop 17 = x.toList.drop 17)) ∘
        fun p : Common.KState × List Common.KBlock ↦
          (KState.ofRpm p.1, Common.blocksToBytes p.2)) =
          fun p ↦ decide (p.1.2 = (KState.toRpm x).2) := by
      funext p
      simp only [Function.comp_apply, decide_eq_decide]
      rw [← cap_toRpm_iff, toRpm_ofRpm]
    rw [hP]
    unfold Common.chainOf
    rcases hc : σ.chains.find? (fun p ↦ decide (p.1.2 = (KState.toRpm x).2)) with _ | ⟨s, β⟩
    · simp only [hc, Option.map_none]
    · simp only [hc, Option.map_some]
      rw [← toBytes_blockTo (KState.ofRpm s) x, toRpm_ofRpm, ← unpad_blocksToBytes]
      simp [Common.blocksToBytes]
  · rfl

/-- The lane replay of a byte log read on lanes is its byte replay, read on lanes. -/
theorem foldl_replay_map (log : RLog) :
    (log.map entryOfRpm).foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩ =
      replayOf (Common.replay Common.KState.zero log) := by
  rw [foldl_replay, List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id log]
  exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e

theorem fwdF0_map_forward (log : RLog) (x y : Common.KState) (z : KeccakState) :
    fwdF0 ((log ++ [(Common.PermutationQuery.forward x, y)]).map entryOfRpm) z =
      if answersByFB (Common.replay Common.KState.zero log) x && decide (KState.ofRpm x = z)
      then some (KState.ofRpm y) else fwdF0 (log.map entryOfRpm) z := by
  rw [List.map_append, List.map_singleton]
  change fwdF0 (log.map entryOfRpm ++ [(.forward (KState.ofRpm x), KState.ofRpm y)]) z = _
  rw [fwdF0_append_forward, foldl_replay_map, answersByF_replayOf, toRpm_ofRpm]

theorem fwdF0_map_inverse (log : RLog) (y x : Common.KState) (z : KeccakState) :
    fwdF0 ((log ++ [(Common.PermutationQuery.inverse y, x)]).map entryOfRpm) z =
      fwdF0 (log.map entryOfRpm) z := by
  rw [List.map_append, List.map_singleton]
  exact fwdF0_append_inverse _ _ _ z

/-! ### The simulator's cached `F` answers -/

/-- **The invariant**: the simulator's state is the log's replay, and its cached `F` answers are
the log's `F` answers. -/
def F0Inv (σ : KSim) (log : RLog) (c : HFS.QueryCache) : Prop :=
  σ = Common.replay Common.KState.zero log ∧
    ∀ x, c (.inr x) = (fwdF0 (log.map entryOfRpm) (KState.ofRpm x)).map KState.toRpm

theorem replay_append (log : RLog) (e : Common.PermutationQuery Common.KState × Common.KState) :
    Common.replay Common.KState.zero (log ++ [e]) =
      Common.replayStep (Common.replay Common.KState.zero log) e := by
  simp only [Common.replay, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A forward query keeps the invariant when the cache gains its answer exactly when the
simulator answers it with `F`. -/
theorem F0Inv.forward {σ : KSim} {log : RLog} {c : HFS.QueryCache} (h : F0Inv σ log c)
    (x y : Common.KState) {σ' : KSim} (hσ' : σ' = Common.replayStep σ (.forward x, y))
    {c' : HFS.QueryCache}
    (hc : ∀ x', c' (.inr x') =
      if answersByFB σ x && decide (x = x') then some y else c (.inr x')) :
    F0Inv σ' (log ++ [(.forward x, y)]) c' := by
  refine ⟨by rw [hσ', h.1, replay_append], fun x' ↦ ?_⟩
  rw [hc, fwdF0_map_forward, ← h.1]
  by_cases hb : answersByFB σ x
  · by_cases hx : x = x'
    · subst hx
      simp [hb, toRpm_ofRpm]
    · have hx' : KState.ofRpm x ≠ KState.ofRpm x' := fun e ↦ hx (by
        simpa [toRpm_ofRpm] using congrArg KState.toRpm e)
      simp [hb, hx, hx', h.2]
  · simp [hb, h.2]

/-- An inverse query keeps the invariant when the cache's `F` answers stay. -/
theorem F0Inv.inverse {σ : KSim} {log : RLog} {c : HFS.QueryCache} (h : F0Inv σ log c)
    (y x : Common.KState) {σ' : KSim} (hσ' : σ' = Common.replayStep σ (.inverse y, x))
    {c' : HFS.QueryCache} (hc : ∀ x', c' (.inr x') = c (.inr x')) :
    F0Inv σ' (log ++ [(.inverse y, x)]) c' :=
  ⟨by rw [hσ', h.1, replay_append], fun x' ↦ by rw [hc, fwdF0_map_inverse, h.2]⟩

/-- **One step of the simulator keeps the invariant.** -/
theorem f0Inv_step (q : Common.PermutationQuery Common.KState) (σ : KSim) (log : RLog)
    (c : HFS.QueryCache) (h : F0Inv σ log c) {v : (Common.KState × KSim) × HFS.QueryCache}
    (hv : v ∈ support ((simulateQ HFS.romImpl
      ((Common.simulator2 (Msg := Bytes) Common.keccakPadding q).run σ)).run c)) :
    F0Inv v.1.2 (log ++ [(q, v.1.1)]) v.2 := by
  have hσ := Common.simulator2_step_replay Common.keccakPadding q σ
    (Common.fst_mem_support_of_mem_support_rom hv)
  cases q with
  | inverse y =>
    refine h.inverse y v.1.1 hσ fun x' ↦ ?_
    simp only [Common.simulator2, StateT.run_mk] at hv
    split at hv
    · simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
          Set.mem_singleton_iff] at hv
      subst hv
      rfl
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, simulateQ_pure,
        StateT.run_pure, bind_map_left, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hv
      obtain ⟨_, -, rfl⟩ := hv
      rfl
  | forward x =>
    refine h.forward x v.1.1 hσ fun x' ↦ ?_
    simp only [Common.simulator2, StateT.run_mk] at hv
    split at hv
    · rename_i y hy
      simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
          Set.mem_singleton_iff] at hv
      subst hv
      simp [answersByFB, hy]
    · rename_i hy
      have hF : ∀ (w : Common.KState × HFS.QueryCache), w.2 (.inr x) = some w.1 →
          (∀ t, t ≠ .inr x → w.2 t = c t) → answersByFB σ x = true →
          w.2 (.inr x') =
            if answersByFB σ x && decide (x = x') then some w.1 else c (.inr x') := by
        intro w hself hc hb
        by_cases hx : x = x'
        · subst hx
          simp [hb, hself]
        · simp [hb, hx, hc (.inr x') (by simpa using Ne.symm hx)]
      split at hv
      · rename_i s β hch
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases hm : Common.keccakPadding.unpad (β ++ [Common.blockTo s x]) with _ | m
        · rw [Common.rootedAnswer2_run_none _ hm] at hw
          obtain ⟨-, hself, hc⟩ := Common.roStep_support _ c hw
          refine hF w hself hc ?_
          simp only [answersByFB, hy, hch]
          exact Option.isNone_iff_eq_none.mpr hm
        · rw [Common.rootedAnswer2_run_some _ hm] at hw
          simp only [mem_support_bind_iff, support_uniformSample, Set.mem_univ, true_and,
            support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨w', hw', ec, rfl⟩ := hw
          obtain ⟨-, -, hc⟩ := Common.roStep_support _ c hw'
          have hb : answersByFB σ x = false := by
            simp only [answersByFB, hy, hch]
            change (Common.keccakPadding.unpad (β ++ [Common.blockTo s x])).isNone = false
            rw [hm]
            rfl
          simp [hb, hc (.inr x') (by simp)]
      · rename_i hch
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          Common.fQuery_run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        obtain ⟨-, hself, hc⟩ := Common.roStep_support _ c hw
        exact hF w hself hc (by simp only [answersByFB, hy, hch])

/-- **The invariant along the adversary's run.** -/
theorem f0Inv_run {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : (KSim × RLog) × HFS.QueryCache) (hs : F0Inv s.1.1 s.1.2 s.2) :
    ∀ w ∈ support ((simulateQ (Common.foldRO
        (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)) (simulateQ relP A)).run s),
      F0Inv w.2.1.1 w.2.1.2 w.2.2 :=
  inv_run F0Inv (fun q σ log c h _ hv ↦ f0Inv_step q σ log c h hv) A s hs

/-- **The `F` answers the adversary's simulator cached are the transcript's `F` answers**, on
every reachable state of the transfer's random-oracle adversary. -/
theorem cacheF_fwdF0 (A : DetAdversary)
    {z : ((ProgramAndInput × Proof) × PermutationTranscript) ×
      (Common.hfSpec Bytes Common.DigestBytes Common.KState).QueryCache}
    (hz : z ∈ support ((simulateQ (Common.hfSpec Bytes Common.DigestBytes Common.KState).romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advR A))).run ∅))
    (s : KeccakState) : cmap z.2 (.inr s) = fwdF0 z.1.2 s := by
  rw [advS2_advR, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hinv := f0Inv_run A _ ⟨rfl, fun x ↦ by simp [fwdF0]⟩ w hw
  change (cmap w.2.2) (.inr s) = fwdF0 (w.2.1.2.map entryOfRpm) s
  simp only [cmap, QueryCache.ofFn_apply]
  rw [hinv.2, ofRpm_toRpm, Option.map_map]
  have e : KState.ofRpm ∘ KState.toRpm = id := funext ofRpm_toRpm
  rw [e, Option.map_id]
  rfl

end

end LeanVM.RpmVcv
