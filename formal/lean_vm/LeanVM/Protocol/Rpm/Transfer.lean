module

public import LeanVM.Protocol.ExperimentBridge
public import LeanVM.Protocol.Rpm.Duplex
public import LeanVM.Protocol.Rpm.Cost
public import EthLib.Cryptography.Proofs.Hash.Keccak.Verifier
public import EthLib.Cryptography.Proofs.Hash.Keccak.Unfold
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
public import EthLib.Cryptography.Proofs.RandomOracleRelabel
public import LeanVM.Protocol.Extraction.Extractor

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 lanes4BytesEquiv DIGEST_LEN_256
  keccak256ToLanesWith keccak256With keccak256Cost IsDuplexCall256 keccakDuplexToPerm keccak256Over
  transcriptPaths256)

@[expose] public section

/-!
# leanVM's two calls in EthLib's duplex games

EthLib moves a game from the random permutation to two random oracles, Keccak-256 on byte strings
and the duplexing calls (`Hash.Keccak.keccak256_prEvent_duplexGame_le`,
`Hash.Keccak.keccak256_exists_prEvent_duplexVerifierGame_le`). leanVM's verifier and honest prover
ask its own two calls (`KeccakCalls`: a hash of a list of bytes into four lanes, the permutation).
Here they are EthLib's calls read through a lens (`romLens`, `ethLens`): a message as its byte
array, the 32 bytes of a digest as four lanes (`lanes4BytesEquiv`). Over the lazy permutation the
lensed computation is leanVM's (`lazy_romLens`), its duplex discipline and its cost are leanVM's
(`duplexCallsRom_romLens`, `withinDuplexCost_romLens`), and over the random oracles it is leanVM's
random-oracle run (`romImpl_romLens_run`, EthLib's `romImpl_mapLens_relabel_run_evalDistEq`).

Completeness moves with `rpm_le_of_rom`. Soundness moves with `runAdversaryThen_le_rom`: leanVM's
adversary of the coins and the permutation is an adversary of EthLib's game (`advGame`), and a
computation on its output is EthLib's verifier (`verGame`). The real world of that game is
leanVM's experiment (`duplexRealRun_verifierGame`). EthLib's adversary of the random oracles reads
as an adversary of leanVM's calls (`kcLens`), with the same experiment
(`duplexRomExperiment_verGame`).
-/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open EthLib.Cryptography EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.LazyPermutation
open OracleComp OracleSpec
open scoped ENNReal

/-- EthLib's two random oracles of a duplex game on Keccak states: Keccak-256 on byte strings, and
the duplexing calls. -/
abbrev EthCalls : OracleSpec (ByteArray ⊕ State) :=
  DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State

/-- EthLib's two random oracles with coins. -/
abbrev EthRom : OracleSpec (ℕ ⊕ (ByteArray ⊕ State)) :=
  DuplexRomSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State

/-- **leanVM's two calls as EthLib's**: a hash of `x` asks Keccak-256 of the byte array of `x`
and reads its 32 bytes as four lanes; a permutation call is a duplexing call. -/
def ethLens : PFunctor.Lens KeccakCalls.toPFunctor EthCalls.toPFunctor where
  toFunA
    | .inl x => .inl ⟨x.toArray⟩
    | .inr s => .inr s
  toFunB
    | .inl _ => fun d ↦ Lanes4.read (EthLib.Base.packBytes d) 0
    | .inr _ => id

/-- leanVM's two calls as EthLib's, among the oracles with coins. -/
def romLens : PFunctor.Lens KeccakCalls.toPFunctor EthRom.toPFunctor :=
  PFunctor.Lens.comp ⟨Sum.inr, fun _ ↦ id⟩ ethLens

/-- Lifting a lensed computation among the oracles with coins is the lens with coins. -/
theorem liftComp_mapLens_ethLens {α : Type} (X : OracleComp KeccakCalls α) :
    liftComp (X.mapLens ethLens) EthRom = X.mapLens romLens := by
  rw [liftComp_add_right_eq_mapLens, mapLens_mapLens]
  rfl

/-! ## Over the lazy permutation -/

/-- **Unfolded over the permutation, the lensed computation is leanVM's over `π`**: Keccak-256 of
the byte array, its 32 bytes read as lanes, is EthLib's Keccak-256 into lanes. -/
theorem keccakDuplexToPerm_romLens {α : Type} (X : OracleComp KeccakCalls α) :
    simulateQ keccakDuplexToPerm (simulateQ duplexRomToGame (X.mapLens romLens)) =
      simulateQ keccakCallsOverQueryPermutation X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with x | s
    · simp only [mapLens_bind, mapLens_liftM_query, simulateQ_bind, simulateQ_map, ih]
      simp only [romLens, ethLens, ethQuery, Sum.map_inl, PFunctor.Lens.comp, Function.comp,
        duplexRomToGame, simulateQ_spec_query, keccakDuplexToPerm, Sponge.duplexToPerm,
        QueryImpl.apply_compose, Sponge.Duplex.toOne, gameToPerm, keccakCallsOverQueryPermutation]
      -- Keccak-256 read back as lanes is Keccak-256 into lanes.
      have key : ⇑lanes4BytesEquiv.symm <$>
          (Lanes4.bytes <$> keccak256ToLanesWith forward (⟨x.toArray⟩ : ByteArray)) =
            keccak256ToLanesWith forward ⟨x.toArray⟩ := by
        rw [Functor.map_map]
        exact (congrArg (· <$> _) lanes4BytesEquiv.symm_comp_self).trans (id_map _)
      exact congrArg (· >>= fun a ↦ simulateQ keccakCallsOverQueryPermutation (k a)) key
    · simp only [mapLens_bind, mapLens_liftM_query, simulateQ_bind, simulateQ_map, ih]
      simp only [romLens, ethLens, ethQuery, Sum.map_inr, PFunctor.Lens.comp, Function.comp,
        duplexRomToGame, simulateQ_spec_query, keccakDuplexToPerm, Sponge.duplexToPerm,
        QueryImpl.apply_compose, Sponge.Duplex.toOne, gameToPerm, keccakCallsOverQueryPermutation]
      rfl

/-- **Over the lazy permutation, the lensed computation is leanVM's**: the model's answers to its
two calls (`keccakCallsOverRandomPermutation`). -/
theorem lazy_romLens {α : Type} (X : OracleComp KeccakCalls α) :
    simulateQ lazyPermImpl
        (simulateQ keccakDuplexToPerm (simulateQ duplexRomToGame (X.mapLens romLens))) =
      simulateQ keccakCallsOverRandomPermutation X := by
  rw [keccakDuplexToPerm_romLens, simulateQ_lazy_keccakCallsOverQueryPermutation]

/-! ## The duplex discipline and the cost -/

/-- **The lensed computation follows EthLib's duplex discipline** when leanVM's does. -/
theorem duplexCallsRom_romLens {α : Type} (X : OracleComp KeccakCalls α) {hist : List State}
    (h : DuplexVm X hist) : DuplexCallsRom IsDuplexCall256 (X.mapLens romLens) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [duplexVm_query_bind] at h
    rcases t with x | s
    · exact fun u ↦ ih _ (h _)
    · exact ⟨h.1, fun y ↦ ih y (h.2 y)⟩

/-- **The lensed computation, as a game, costs what leanVM's computation costs**: a hash of `n`
bytes `⌊n / 136⌋ + 1` (`keccak256Cost`), a permutation call one (`hashBlocks`). -/
theorem withinDuplexCost_romLens {α : Type} {X : OracleComp KeccakCalls α} {N : ℕ}
    (h : Common.QueryCostAtMost X hashBlocks N) :
    WithinDuplexCost keccak256Cost (simulateQ duplexRomToGame (X.mapLens romLens)) N := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a => simp [WithinDuplexCost]
  | query_bind t k ih =>
    rw [Common.QueryCostAtMost, isQueryBound_query_bind_iff] at h
    rcases t with x | s
    · simp only [mapLens_bind, mapLens_liftM_query, simulateQ_bind, romLens, ethLens, ethQuery,
        Sum.map_inl, PFunctor.Lens.comp, Function.comp, duplexRomToGame, simulateQ_spec_query,
        bind_map_left]
      rw [WithinDuplexCost, isQueryBound_query_bind_iff]
      have hc : duplexQueryCost keccak256Cost
          (Sum.inl (Sum.inr (⟨x.toArray⟩ : ByteArray)) :
            (DuplexGameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)).Domain) =
          hashBlocks (.inl x) := by
        show EthLib.Cryptography.Hash.Keccak.blockCount 136 (⟨x.toArray⟩ : ByteArray).size =
          x.length / 136 + 1
        simp [EthLib.Cryptography.Hash.Keccak.blockCount, ByteArray.size]
      rw [hc]
      exact ⟨h.1, fun u ↦ ih _ (h.2 _)⟩
    · simp only [mapLens_bind, mapLens_liftM_query, simulateQ_bind, romLens, ethLens, ethQuery,
        Sum.map_inr, PFunctor.Lens.comp, Function.comp, duplexRomToGame, simulateQ_spec_query,
        bind_map_left]
      rw [WithinDuplexCost, isQueryBound_query_bind_iff]
      exact ⟨h.1, fun u ↦ ih _ (h.2 _)⟩

/-! ## Over the random oracles -/

/-- The lens with coins is EthLib's relabelling lens of leanVM's oracles. -/
theorem mapLens_relabelLens {α : Type} (X : OracleComp KeccakCalls α) :
    (liftComp X (unifSpec + KeccakCalls)).mapLens (relabelLens ethQuery ethAnswer) =
      X.mapLens romLens := by
  rw [liftComp_add_right_eq_mapLens, mapLens_mapLens]
  rfl

/-- **Over the random oracles, the lensed computation is leanVM's**, its cache read back. -/
theorem romImpl_romLens_run {α : Type} (X : OracleComp KeccakCalls α) (c : EthCalls.QueryCache) :
    (fun z ↦ (z.1, relabelCache ethQuery ethAnswer z.2)) <$>
        (simulateQ EthCalls.romImpl (X.mapLens romLens)).run c =ᵈ
      (simulateQ KeccakCalls.randomOracle X).run (relabelCache ethQuery ethAnswer c) := by
  have h := romImpl_mapLens_relabel_run_evalDistEq ethQuery ethQuery_injective ethAnswer
    (liftComp X (unifSpec + KeccakCalls)) c
  rwa [mapLens_relabelLens, QueryImpl.simulateQ_add_liftComp_right] at h

/-- From no answer, the lensed computation over the random oracles has the law of leanVM's. -/
theorem duplexRomRun_romLens {α : Type} (X : OracleComp KeccakCalls α) :
    duplexRomRun (X.mapLens romLens) =ᵈ (simulateQ KeccakCalls.randomOracle X).run' ∅ := by
  have h := (romImpl_romLens_run X ∅).map_congr Prod.fst
  rw [relabelCache_empty, Functor.map_map] at h
  simpa only [duplexRomRun, StateT.run'_eq] using h

/-! ## Honest parties -/

open LeanVM.Protocol.Rom (romExperiment)

/-- The verdict of a prover then a verifier against the random oracles is the random-oracle
experiment's. -/
theorem run'_bind_eq (X : OracleComp KeccakCalls Proof) (V : Proof → OracleComp KeccakCalls Bool) :
    (simulateQ KeccakCalls.randomOracle (X >>= V)).run' ∅ = (fun z ↦ z.1.2) <$> romExperiment X V := by
  simp only [romExperiment, simulateQ_map, StateT.run_map, map_bind, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind]
  refine bind_congr fun p ↦ ?_
  simp

/-- **From the random-oracle model to the random-permutation model, for a prover then a
verifier** (EthLib's `Hash.Keccak.keccak256_prEvent_duplexGame_le`): if they follow the duplex
discipline and make at most `N` permutation calls, the rejection probability over the lazy
permutation is at most the random-oracle experiment's plus `N^2 / 2^510 ≤ rpmError N`. -/
theorem rpm_le_of_rom (X : OracleComp KeccakCalls Proof) (V : Proof → OracleComp KeccakCalls Bool)
    {N : ℕ} (hd : DuplexVm (X >>= V) []) (hN : Common.QueryCostAtMost (X >>= V) hashBlocks N)
    {ε : ℝ≥0∞} (hrom : Pr{let z ← romExperiment X V}[z.1.2 = false] ≤ ε) :
    Pr{let v ← (simulateQ keccakCallsOverRandomPermutation (X >>= V)).run' []}[v = false] ≤
      ε + rpmError N := by
  set Y := X >>= V
  have hgame : duplexGame (S := State) (pure ())
      (fun _ ↦ (pure () : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) Unit))
      (fun _ _ ↦ Y.mapLens romLens) = simulateQ duplexRomToGame (Y.mapLens romLens) := by
    simp [duplexGame]
  obtain ⟨h1, -⟩ := EthLib.Cryptography.Hash.Keccak.keccak256_prEvent_duplexGame_le (pure ())
    (fun _ ↦ (pure () : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) Unit))
    (fun _ _ ↦ Y.mapLens romLens) (fun _ _ ↦ duplexCallsRom_romLens Y hd)
    (by rw [hgame]; exact withinDuplexCost_romLens hN) (· = false)
  rw [hgame] at h1
  -- The real world is leanVM's run over the lazy permutation.
  rw [((EthLib.Cryptography.Hash.Keccak.duplexRealRun_keccak256Over_evalDistEq_lazy _).trans
    (by rw [lazy_romLens])).prEvent_eq] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · -- The random-oracle world is leanVM's random-oracle experiment.
    have e : (do
        let x ← simulateQ (romToDuplexRom (S := State)) (pure () : OracleComp
          (RomSpec ByteArray (Vector UInt8 DIGEST_LEN_256)) Unit)
        let a ← duplexAdversary EthLib.Cryptography.Hash.Keccak.duplexSimulator256
          EthLib.Cryptography.Hash.Keccak.duplexSimInit256
          (pure () : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) Unit)
        (fun _ _ ↦ Y.mapLens romLens) x a) = Y.mapLens romLens := by
      simp [duplexAdversary]
    rw [e, (duplexRomRun_romLens Y).prEvent_eq]
    refine le_of_eq_of_le ?_ hrom
    rw [run'_bind_eq, prEvent_map]
  · unfold rpmError
    gcongr
    all_goals norm_num

/-! ## An adversary of the permutation, then a computation -/

/-- leanVM's adversary of the coins and the permutation, in EthLib's game: it asks no hash. -/
abbrev advGame {α : Type} (B : OracleComp Common.RandomPermutationOracles α) :
    OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α :=
  B.mapLens (PFunctor.Lens.inl (Q := (ByteArray →ₒ Vector UInt8 DIGEST_LEN_256).toPFunctor))

/-- A computation over leanVM's calls on the adversary's output, as EthLib's verifier: the output,
the computation's outcome and the transcript. -/
def verGame {α β : Type} (V : α → OracleComp KeccakCalls β) (z : α × List (PermEntry State)) :
    OracleComp EthCalls ((α × β) × PermutationTranscript) :=
  (fun v ↦ ((z.1, v), z.2)) <$> (V z.1).mapLens ethLens

/-- **The adversary in EthLib's game, unfolded over the lazy permutation**, is leanVM's adversary
against the lazy permutation with its permutation queries recorded. -/
theorem lazy_advGame {α : Type} (B : OracleComp Common.RandomPermutationOracles α) :
    ∀ (log : List (PermEntry State)) (c : PermCache State),
      (simulateQ lazyPermImpl (simulateQ keccakDuplexToPerm (simulateQ advToGame
          ((simulateQ logAdv (advGame B)).run log)))).run c =
        (fun p ↦ ((p.1, p.2.2), p.2.1)) <$>
          (simulateQ loggedRandomPermutationOracles B).run (c, log) := by
  induction B using OracleComp.inductionOn with
  | pure a => intro log c; simp
  | query_bind t k ih =>
    intro log c
    simp only [advGame] at ih ⊢
    rcases t with n | x | y <;>
    · simp [PFunctor.Lens.inl, logAdv, logReplyState, advToGame, keccakDuplexToPerm,
        Sponge.duplexToPerm, QueryImpl.apply_compose, Sponge.Duplex.toOne, gameToPerm,
        loggedRandomPermutationOracles]
      refine bind_congr fun a ↦ ?_
      simpa [PFunctor.Lens.inl, keccakDuplexToPerm, Sponge.duplexToPerm] using ih _ _ _


/-- **The real world of the verifier game is leanVM's experiment** (`Rpm.runAdversaryThen`). -/
theorem duplexRealRun_verifierGame {α β : Type} (B : OracleComp Common.RandomPermutationOracles α)
    (V : α → OracleComp KeccakCalls β) :
    duplexRealRun keccak256Over (duplexVerifierGame (advGame B) (verGame V)) =ᵈ
      Rpm.runAdversaryThen B V := by
  refine (EthLib.Cryptography.Hash.Keccak.duplexRealRun_keccak256Over_evalDistEq_lazy _).trans ?_
  have hV : ∀ z : α × List (PermEntry State),
      liftComp (verGame V z) EthRom = (fun v ↦ ((z.1, v), z.2)) <$> (V z.1).mapLens romLens := by
    intro z
    rw [verGame, liftComp_map, liftComp_mapLens_ethLens]
  simp only [duplexVerifierGame, duplexGame, simulateQ_pure, pure_bind, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, duplexLoggedAdversary, lazy_advGame, hV, simulateQ_map,
    lazy_romLens, Rpm.runAdversaryThen, bind_map_left, map_bind, StateT.run_map, Functor.map_map,
    bind_pure_comp]
  exact EvalDistEq.rfl


/-- A message of EthLib's calls as leanVM's: its list of bytes. -/
def kcQuery : ByteArray ⊕ State → Bytes ⊕ State := Sum.map (fun b ↦ b.data.toList) id

theorem kcQuery_injective : Function.Injective kcQuery :=
  Sum.map_injective.mpr ⟨fun _ _ h ↦ ByteArray.ext (Array.toList_inj.mp h), Function.injective_id⟩

/-- An answer of leanVM's calls read as EthLib's: four lanes as their 32 bytes. -/
def kcAnswer : ∀ t : ByteArray ⊕ State, KeccakCalls.Range (kcQuery t) ≃ EthCalls.Range t
  | .inl _ => lanes4BytesEquiv
  | .inr _ => Equiv.refl State

/-- **EthLib's two calls as leanVM's**: a hash of a byte array asks the hash of its bytes and
reads the four lanes as 32 bytes; a duplexing call is a permutation call. -/
def kcLens : PFunctor.Lens EthCalls.toPFunctor KeccakCalls.toPFunctor where
  toFunA := kcQuery
  toFunB t := kcAnswer t

/-- Among the oracles with coins, `kcLens` is EthLib's relabelling lens. -/
theorem liftComp_mapLens_kcLens {α : Type} (X : OracleComp EthCalls α) :
    liftComp (X.mapLens kcLens) (unifSpec + KeccakCalls) =
      (liftComp X (unifSpec + EthCalls)).mapLens (relabelLens kcQuery kcAnswer) := by
  rw [liftComp_add_right_eq_mapLens, liftComp_add_right_eq_mapLens, mapLens_mapLens,
    mapLens_mapLens]
  rfl

/-- From no answer, EthLib's run over the random oracles is the relabelled run, its cache read
back. -/
theorem randomOracle_kcLens_run {α : Type} (X : OracleComp EthCalls α) :
    (fun z ↦ (z.1, relabelCache kcQuery kcAnswer z.2)) <$>
        (simulateQ KeccakCalls.randomOracle (X.mapLens kcLens)).run ∅ =ᵈ
      (simulateQ EthCalls.randomOracle X).run ∅ := by
  have h := romImpl_mapLens_relabel_run_evalDistEq kcQuery kcQuery_injective kcAnswer
    (liftComp X (unifSpec + EthCalls)) ∅
  rwa [← liftComp_mapLens_kcLens, QueryImpl.simulateQ_add_liftComp_right,
    QueryImpl.simulateQ_add_liftComp_right, relabelCache_empty] at h

theorem mem_support_kcLens {α : Type} (X : OracleComp EthCalls α) {z}
    (hz : z ∈ support ((simulateQ KeccakCalls.randomOracle (X.mapLens kcLens)).run ∅)) :
    (z.1, relabelCache kcQuery kcAnswer z.2) ∈
      support ((simulateQ EthCalls.randomOracle X).run ∅) := by
  rw [← OracleComp.support_eq_of_evalDistEq (randomOracle_kcLens_run X), support_map]
  exact ⟨z, hz, rfl⟩

/-- Read on EthLib's calls and back, a cache of leanVM's calls is unchanged. -/
theorem relabelCache_kc (c : KeccakCalls.QueryCache) :
    relabelCache ethQuery ethAnswer (relabelCache kcQuery kcAnswer c) = c := by
  ext t : 1
  rcases t with x | s
  · simp only [relabelCache, ethQuery, kcQuery, ethAnswer, kcAnswer]
    simp
    rcases c.toFn (.inl x) with _ | l
    · rfl
    · exact congrArg some (lanes4BytesEquiv.symm_apply_apply l)
  · simp only [relabelCache, ethQuery, kcQuery, ethAnswer, kcAnswer]
    simp
    rcases c.toFn (.inr s) with _ | l <;> rfl


/-- **The random-oracle experiment of an adversary, then a computation**: the adversary over
leanVM's random oracles from no answer returns an output and a transcript, then the computation
on the output continues from the adversary's answers. -/
noncomputable def romThen {α β : Type} (A : OracleComp KeccakCalls (α × PermutationTranscript))
    (V : α → OracleComp KeccakCalls β) : ProbComp ((α × β) × PermutationTranscript) := do
  let p ← (simulateQ KeccakCalls.randomOracle A).run ∅
  let v ← (simulateQ KeccakCalls.randomOracle (V p.1.1)).run' p.2
  return ((p.1.1, v), p.1.2)

/-- The random-oracle experiment of EthLib's verifier game is leanVM's, through `kcLens`. -/
theorem duplexRomExperiment_verGame {α β : Type}
    (adv : OracleComp EthCalls (α × List (PermEntry State))) (V : α → OracleComp KeccakCalls β) :
    duplexRomExperiment adv (verGame V) =ᵈ romThen (adv.mapLens kcLens) V := by
  unfold duplexRomExperiment romThen
  refine (EvalDistEq.bind_left (randomOracle_kcLens_run adv).symm _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  have h := (romImpl_romLens_run (V z.1.1) (relabelCache kcQuery kcAnswer z.2)).map_congr
    fun r ↦ ((z.1.1, r.1), z.1.2)
  rw [relabelCache_kc, Functor.map_map, ← liftComp_mapLens_ethLens,
    QueryImpl.simulateQ_add_liftComp_right] at h
  simp only [verGame, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    bind_pure_comp]
  exact h

/-- **From the random-permutation model to the random-oracle model, for an adversary then a
computation** (EthLib's `Hash.Keccak.keccak256_exists_prEvent_duplexVerifierGame_le`).

The adversary `B` flips coins and makes at most `Q` permutation calls. The computation `V` follows
the duplex discipline and makes at most `Nv` permutation calls. Then an adversary `A` of leanVM's
random oracles, with at most `Q` queries, does as well up to `(Q + Nv)^2 / 2^510`. On each run of
`A`, the hashes of its transcript are the cached hashes, and each cached permutation answer is the
first forward answer of its transcript. -/
theorem runAdversaryThen_le_rom {α β : Type} (B : OracleComp Common.RandomPermutationOracles α)
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q)
    (V : α → OracleComp KeccakCalls β) (hV : ∀ a, DuplexVm (V a) []) {Nv : ℕ}
    (hVN : ∀ a, Common.QueryCostAtMost (V a) hashBlocks Nv)
    (E : (α × β) × PermutationTranscript → Prop) :
    ∃ A : OracleComp KeccakCalls (α × PermutationTranscript), A.IsTotalQueryBound Q ∧
      Pr{let z ← Rpm.runAdversaryThen B V}[E z] ≤
        Pr{let z ← romThen A V}[E z] + ((Q + Nv : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 510 ∧
      ∀ p ∈ support ((simulateQ KeccakCalls.randomOracle A).run ∅),
        (∀ x, lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) x = p.2 (.inl x)) ∧
        ∀ s y, p.2 (.inr s) = some y → Sponge.firstForward p.1.2 s = some y := by
  have hadv := isQueryBoundP_mapLens_inl_isRight (Msg := ByteArray)
    (Dg := Vector UInt8 DIGEST_LEN_256) B
  -- The adversary's calls cost what leanVM's cost: a permutation call one, a coin nothing.
  have hcost : ∀ (h : ByteArray → ℕ) (t : Common.RandomPermutationOracles.Domain),
      queryCost (A := State) h
        ((PFunctor.Lens.inl (P := Common.RandomPermutationOracles.toPFunctor)
          (Q := (ByteArray →ₒ Vector UInt8 DIGEST_LEN_256).toPFunctor)).toFunA t) =
        Common.permutationCallCost t := by
    intro h t
    rcases t with n | x <;> rfl
  have hQ1 : WithinCost (fun _ ↦ 1) (advGame B) Q := isQueryBound_mapLens_of_cost _ (hcost _) hB
  have hQk : WithinCost keccak256Cost (advGame B) Q := isQueryBound_mapLens_of_cost _ (hcost _) hB
  have hVg : ∀ z, liftComp (verGame V z) EthRom =
      (fun v ↦ ((z.1, v), z.2)) <$> (V z.1).mapLens romLens := by
    intro z
    rw [verGame, liftComp_map, liftComp_mapLens_ethLens]
  have hVd : ∀ z, DuplexCallsRom IsDuplexCall256 (liftComp (verGame V z) EthRom) [] := by
    intro z
    rw [hVg, ← mapLens_map]
    refine duplexCallsRom_romLens _ ?_
    rw [map_eq_bind_pure_comp]
    exact (hV z.1).bind fun _ ↦ trivial
  have hN : WithinDuplexCost keccak256Cost (duplexVerifierGame (advGame B) (verGame V)) (Q + Nv) := by
    have h := withinDuplexCost_duplexGame keccak256Cost (pre := pure ())
      (adv := fun _ ↦ duplexLoggedAdversary (advGame B))
      (post := fun _ z ↦ liftComp (verGame V z) EthRom) (Np := 0)
      (by simp [WithinDuplexCost])
      (fun _ _ ↦ isQueryBound_duplexLoggedAdversary _ hQk) (fun _ _ z _ ↦ by
        rw [hVg, simulateQ_map]
        exact isQueryBound_map_iff _ _ _ _ _ |>.mpr (withinDuplexCost_romLens (hVN z.1)))
    simpa [duplexVerifierGame] using h
  obtain ⟨adv', hadv', hle, hsim⟩ :=
    EthLib.Cryptography.Hash.Keccak.keccak256_exists_prEvent_duplexVerifierGame_le (advGame B) hQ1
      (verGame V) hVd hN E
  refine ⟨adv'.mapLens kcLens, IsQueryBound.mapLens _ hadv', ?_, fun p hp ↦ ?_⟩
  · rw [(duplexRealRun_verifierGame B V).prEvent_eq,
      (duplexRomExperiment_verGame adv' V).prEvent_eq] at hle
    simpa using hle
  · -- The run of `A` reads back as a run of EthLib's adversary, whose cache EthLib describes.
    have hp' := mem_support_kcLens adv' hp
    have hiff : ∀ (m : ByteArray) (d : Vector UInt8 DIGEST_LEN_256),
        (m, d) ∈ transcriptPaths256 p.1.2 ↔
          (p.2 (.inl m.data.toList)).map lanes4BytesEquiv = some d := fun m d ↦
      (EthLib.Cryptography.Hash.Keccak.keccak256_cache_eq_iff_mem_transcriptPaths256_of_mem_support
        (advGame B) hadv hsim hp').symm
    refine ⟨fun x ↦ ?_, fun s y hsy ↦
      EthLib.Cryptography.Hash.Keccak.keccak256_firstForward_eq_of_cache_eq_of_mem_support
        (advGame B) hsim hp' (x := s) (y := y) ?_⟩
    · -- The transcript's evaluations are functional, and hold every cached hash.
      unfold lookupEvaluation keccakEvaluationsOfTranscript
      rw [List.find?_map]
      rcases hf : (transcriptPaths256 p.1.2).find?
          ((fun q ↦ decide (q.1 = x)) ∘ fun q ↦ (q.1.data.toList, lanes4BytesEquiv.symm q.2))
        with _ | ⟨m, d⟩
      · simp only [hf, Option.map_none]
        rcases hc : p.2 (.inl x) with _ | l
        · rfl
        · have hm : ((⟨x.toArray⟩ : ByteArray), (l.bytes : Vector UInt8 DIGEST_LEN_256)) ∈
              transcriptPaths256 p.1.2 := by
            refine (hiff _ _).2 ?_
            show Option.map lanes4BytesEquiv (p.2 (.inl x.toArray.toList)) = some l.bytes
            rw [List.toList_toArray, hc]
            rfl
          have := List.find?_eq_none.mp hf _ hm
          exact absurd (decide_eq_true List.toList_toArray) this
      · simp only [hf, Option.map_some]
        have hx := List.find?_some hf
        simp only [Function.comp_apply, decide_eq_true_eq] at hx
        subst hx
        obtain ⟨l, hl, hld⟩ :=
          Option.map_eq_some_iff.mp ((hiff m d).mp (List.mem_of_find?_eq_some hf))
        rw [hl, ← hld]
        exact congrArg some (lanes4BytesEquiv.symm_apply_apply l)
    · show (p.2 (.inr s)).map (Equiv.refl State) = some y
      rw [hsy]
      rfl

end LeanVM.Rpm

end
