module

public import LeanVM.Pcs.Zk.Steps.MerkleFollows
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# `H1` and `H2` agree until a bad event

`merkleLazy_untilBad`: `romWorld` and the Merkle-lazy world `hybrid2` output `true` with
probabilities within that of the bad events `M1` or `M2` of the Merkle-lazy world's log.

The real game and the Merkle-lazy game are coupled (`Coupled.game`): the distinguisher, the coins
and every call of the permutation run alike on both sides (`Coupled.ofZ`); the commitment plants
the tree of level `0` beside the tree built (`Coupled.plantFirstTree`); and the opening
(`Coupled.prove`) records its leaves and walks the prover's script (`Coupled.walk`). The log
does not change what the Merkle-lazy world computes (`relTriple_runR_runL`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

/-- The out-of-domain points are a computation of `ZSpec`. -/
theorem isZ_oodPoints (shape : Shape) (root : Digest256) :
    IsZ (oodPointsWith lazyOps.perm shape root) :=
  ⟨oodPointsWith callPi shape root, by
    rw [lazyOps_perm]
    exact (oodPointsWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi shape root).symm⟩

/-- The seed of an opening is a computation of `ZSpec`. -/
theorem isZ_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    IsZ (claimSeedWith lazyOps.perm shape commitment claim) :=
  ⟨claimSeedWith callPi shape commitment claim, by
    rw [lazyOps_perm]
    exact (claimSeedWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi shape commitment
      claim).symm⟩

/-- The verifier's run is a computation of `ZSpec`. -/
theorem isZ_pcsRun {A : Type} (P : PcsProgram A) (st : VerifierProgramState) :
    IsZ (pcsRunWithHash lazyOps.hash lazyOps.perm P st) :=
  ⟨pcsRunWithHash callH callPi P st, by
    rw [lazyOps_hash, lazyOps_perm]
    exact (pcsRunWithHash_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callH callPi P
      st).symm⟩

/-- The out-of-domain points have `n` coordinates each. -/
theorem length_oodPoints {shape : Shape} {root : Digest256} {points : List E × List E}
    (h : points ∈ support (oodPointsWith lazyOps.perm shape root)) :
    points.1.length = shape.n ∧ points.2.length = shape.n := by
  simp only [oodPointsWith, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨by simpa using length_of_mem_support_mapM _ _ a ha,
    by simpa using length_of_mem_support_mapM _ _ b hb⟩

/-- **The opening beside the Merkle-lazy opening**, the coins of `prove` drawn first on both
sides, from caches related with the leaves of level `0` planted and held by the real cache: the
same proof, the caches related with the leaves recorded; or the log turns bad. -/
theorem Coupled.prove {shape : Shape} (hvalid : shape.Valid) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (words : Vector K (2 ^ shape.n)) {randomness : LaneRandomness K}
    (hr : randomness ∈ support (sampleCommitRandomness shape).toProbComp)
    (levels : Array (Array Digest256)) (commitment : Commitment) (point : Vector E shape.n) :
    Coupled []
      (lazyOps.lift (Rpm.liftCoins (sampleProveRandomness shape)) >>= fun coins ↦
        proveWithHash lazyOps.hash lazyOps.perm
          (⟨words, randomness, commitment, ⟨first.logDomain,
            encodeFirst first (levelLanes first words.toArray randomness), levels⟩⟩ :
              Committed shape) point coins proverFuel)
      (lazyProve lazyOps shape commitment
        ⟨point, multilinearEval (words.toList.map ofK) point.toList⟩ levels (some randomness)
        fun _ ↦ words)
      (fun c s ↦ CacheRel (leafContents first.logDomain
          (encodeFirst first (levelLanes first words.toArray randomness))) c s ∧
        LeavesIn c first.logDomain
          (encodeFirst first (levelLanes first words.toArray randomness)) levels)
      fun proof r c s ↦ proof = r.1 ∧ CacheRel [] c s := by
  simp only [proveWithHash, lazyProve, hl, Committed.claimAt, Option.mapM_some, bind_assoc,
    pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  generalize hW : encodeFirst first (levelLanes first words.toArray randomness) = firstWord
  have hmono : ∀ (c c' : RomCache) (l l' : List LazyEvent), c ≤ c' → l <+: l' →
      LeavesIn c first.logDomain firstWord levels → LeavesIn c' first.logDomain firstWord levels :=
    fun _ _ _ _ hc _ h ↦ h.mono hc
  -- the coins of `prove`
  refine Coupled.bind (e₁ := leafContents first.logDomain firstWord)
    (Coupled.coins _ _ _) (fun coins coins' ↦ ?_) fun _ ↦
      BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦
        BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦ badKeeps_note_bind _ _
  refine Coupled.of_pre (P := coins = coins' ∧
    coins ∈ support (sampleProveRandomness shape).toProbComp) (fun c s h ↦ ⟨h.1, h.2.1⟩) ?_
  rintro ⟨rfl, hcoins⟩
  -- the out-of-domain points
  refine Coupled.bind (e₁ := leafContents first.logDomain firstWord)
    (mid := fun o o' c s ↦ (o = o' ∧ CacheRel (leafContents first.logDomain firstWord) c s ∧
      LeavesIn c first.logDomain firstWord levels) ∧
      o' ∈ support (oodPointsWith lazyOps.perm shape commitment.root))
    ((((Coupled.ofZ (isZ_oodPoints shape commitment.root) _).frame (isZ_oodPoints _ _)
      (I := fun c _ ↦ LeavesIn c first.logDomain firstWord levels) hmono).mono
        (fun c s h ↦ h.2.2) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩).of_support)
    (fun o o' ↦ ?_) fun _ ↦
      BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦ badKeeps_note_bind _ _
  refine Coupled.of_pre (P := o = o' ∧
    o' ∈ support (oodPointsWith lazyOps.perm shape commitment.root)) (fun c s h ↦ ⟨h.1.1, h.2⟩) ?_
  rintro ⟨rfl, hood⟩
  -- the seed
  refine Coupled.bind (e₁ := leafContents first.logDomain firstWord)
    (mid := fun sd sd' c s ↦ sd = sd' ∧ CacheRel (leafContents first.logDomain firstWord) c s ∧
      LeavesIn c first.logDomain firstWord levels)
    (((Coupled.ofZ (isZ_claimSeed shape commitment _) _).frame (isZ_claimSeed _ _ _)
      (I := fun c _ ↦ LeavesIn c first.logDomain firstWord levels) hmono).mono
        (fun c s h ↦ h.1.2) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩)
    (fun sd sd' ↦ ?_) fun _ ↦ badKeeps_note_bind _ _
  refine Coupled.of_pre (P := sd = sd') (fun c s h ↦ h.1) ?_
  rintro rfl
  -- the leaves of level `0` recorded
  refine Coupled.bind_right (e₁ := [])
    (mid := fun _ c s ↦ CacheRel [] c s ∧
      TreesOK c s.2 [(⟨first.logDomain, firstWord, levels⟩, shape.lanes)])
    (Coupled.right_step (runL_note _) fun c s h ↦ Or.inr ⟨h.2.1.note, ?_⟩) (fun _ ↦ ?_)
    fun _ ↦ badKeeps (List.Sublist.refl _) _
  · intro t ht
    obtain rfl : t = _ := by simpa using ht
    exact ⟨h.2.2, by simp⟩
  -- the script's moves
  have hfollow := proveWhir_weakFollows hvalid hl words hr
    (inputClaims commitment ⟨point, multilinearEval (words.toList.map ofK) point.toList⟩ o)
    (by
      intro c hc
      simp only [inputClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simp
      · exact (length_oodPoints hood).1
      · exact (length_oodPoints hood).2) hcoins
  rw [hW] at hfollow
  refine Coupled.bind' (Coupled.walk proverFuel (expectedOpening (first :: rest)) _ _
    ⟨sd, [], none⟩ [(⟨first.logDomain, firstWord, levels⟩, shape.lanes)] [] [] [] hfollow)
    fun proof? r ↦ ?_
  refine Coupled.of_pre (P := r.2.proof = proof?) (fun c s h ↦ by simpa using h.2) fun hproof ↦ ?_
  rw [hproof]
  cases proof? with
  | none => exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
  | some proof =>
    refine Coupled.bind' ((Coupled.ofZ (isZ_pcsRun _ _) []).mono (fun c s h ↦ h.1)
      fun _ _ _ _ h ↦ h) fun res res' ↦ ?_
    refine Coupled.of_pre (P := res = res') (fun c s h ↦ h.1) ?_
    rintro rfl
    rcases res with _ | ⟨betas, st⟩
    · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.2⟩
    · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.2⟩

/-- The value of the logged side mapped. -/
theorem Coupled.map_right {α β δ : Type} {e : List Bytes} {X : OracleComp LSpec α}
    {Y : OracleComp LSpec β} {pre : RomCache → RomCache × List LazyEvent → Prop}
    {post : α → β → RomCache → RomCache × List LazyEvent → Prop} (h : Coupled e X Y pre post)
    (g : β → δ) {post' : α → δ → RomCache → RomCache × List LazyEvent → Prop}
    (hpost : ∀ a b c s, post a b c s → post' a (g b) c s) :
    Coupled e X (Y >>= fun b ↦ pure (g b)) pre post' := by
  have := Coupled.bind' h fun a b ↦
    Coupled.pure_pure (e := e) (a := a) (b := g b) (post := post') (hpost a b)
  rwa [bind_pure] at this

/-- **Planting the tree of level `0`** beside building it, its leaves not recorded: from related
caches, the trees have the same levels and the caches are related with the leaves planted, the
real cache holding the leaf digests; or the log is bad with the leaves planted. -/
theorem Coupled.plantFirstTree (height : ℕ) (word : Word) :
    Coupled (leafContents height word) (LeanVM.Prover.buildTreeWithHash lazyOps.hash height word)
      (plantLevels lazyOps height) (CacheRel [])
      fun tree levels c s ↦ tree = ⟨height, word, levels⟩ ∧
        CacheRel (leafContents height word) c s ∧ LeavesIn c height word levels := by
  intro σ c s hg
  rcases hg.plant_pre (L := leafContents height word) with hb | h
  · exact relTriple_of_bad (badKeeps (List.Sublist.refl _) (plantLevels lazyOps height) σ s hb)
  · exact Coupled.plantTree _ height word σ c s h

/-- The Merkle-lazy opening records the leaves of level `0`: a log that is bad with them planted
stays bad. -/
theorem badKeeps_lazyProve {shape : Shape} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) (commitment : Commitment)
    (claim : PcsClaim shape.n) (levels : Array (Array Digest256)) (randomness : LaneRandomness K)
    (words : Vector K (2 ^ shape.n)) :
    BadKeeps (leafContents first.logDomain
        (encodeFirst first (levelLanes first words.toArray randomness))) []
      (lazyProve lazyOps shape commitment claim levels (some randomness) fun _ ↦ words) := by
  simp only [lazyProve, hl, Option.mapM_some, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]
  exact BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦
    BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦
      BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦ badKeeps_note_bind _ _

/-- **The real game beside the Merkle-lazy game**: from related caches, the same bit; or the log
turns bad. -/
theorem Coupled.game (distinguisher : ZeroKnowledgeDistinguisher) :
    Coupled [] (realWorldWith lazyOps.hash lazyOps.perm lazyOps.lift distinguisher)
      (lazyWorldWith lazyOps false realPick distinguisher) (CacheRel [])
      fun b r _ _ ↦ b = r.1 := by
  simp only [realWorldWith, lazyWorldWith]
  refine Coupled.bind' (Coupled.ofZ (isZ_lift distinguisher) []) fun choice choice' ↦ ?_
  refine Coupled.of_pre (P := choice = choice') (fun c s h ↦ h.1) ?_
  rintro rfl
  by_cases hvalid : choice.shape.Valid
  · obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      cases levels with
      | nil => have := hfacts.three_le_length; simp at this
      | cons first rest => exact ⟨first, rest, rfl⟩
    simp only [hvalid, ↓reduceIte, commitWithHash, LeanPcs.Zk.plantFirst, firstRoot, hl,
      bind_assoc, pure_bind, Bool.false_eq_true, map_eq_bind_pure_comp, Function.comp_def]
    -- the coins of `commit`
    refine Coupled.bind' (Coupled.coins _ _ _) fun randomness randomness' ↦ ?_
    refine Coupled.of_pre (P := randomness = randomness' ∧
      randomness ∈ support (sampleCommitRandomness choice.shape).toProbComp)
      (fun c s h ↦ ⟨h.1, h.2.1⟩) ?_
    rintro ⟨rfl, hr⟩
    generalize hW : encodeFirst first (levelLanes first choice.words.toArray randomness) = firstWord
    have hbad : ∀ (commitment : Commitment) (claim : PcsClaim choice.shape.n)
        (levels : Array (Array Digest256)),
        BadKeeps (leafContents first.logDomain firstWord) []
          (lazyProve lazyOps choice.shape commitment claim levels (some randomness)
            fun _ ↦ choice.words) := fun commitment claim levels ↦
      hW ▸ badKeeps_lazyProve hl commitment claim levels randomness choice.words
    have hmono : ∀ (levels : Array (Array Digest256)) (c c' : RomCache) (l l' : List LazyEvent),
        c ≤ c' → l <+: l' → LeavesIn c first.logDomain firstWord levels →
          LeavesIn c' first.logDomain firstWord levels :=
      fun _ _ _ _ _ hc _ h ↦ h.mono hc
    -- the tree of level `0`
    refine Coupled.bind (e₁ := leafContents first.logDomain firstWord)
      ((Coupled.plantFirstTree first.logDomain firstWord).mono (fun c s h ↦ h.2.2.2)
        fun _ _ _ _ h ↦ h)
      (fun tree levels ↦ ?_) fun _ ↦
        BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦
          BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦
            BadKeeps.bind (hbad _ _ _) fun _ ↦ badKeeps (List.Sublist.refl _) _
    refine Coupled.of_pre (P := tree = ⟨first.logDomain, firstWord, levels⟩) (fun c s h ↦ h.1) ?_
    rintro rfl
    simp only [Tree.root]
    -- the out-of-domain points
    refine Coupled.bind (e₁ := leafContents first.logDomain firstWord)
      (mid := fun o o' c s ↦ o = o' ∧ CacheRel (leafContents first.logDomain firstWord) c s ∧
        LeavesIn c first.logDomain firstWord levels)
      (((Coupled.ofZ (isZ_oodPoints _ _) _).frame (isZ_oodPoints _ _)
        (I := fun c _ ↦ LeavesIn c first.logDomain firstWord levels) (hmono levels)).mono
          (fun c s h ↦ h.2) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩)
      (fun o o' ↦ ?_) fun _ ↦
        BadKeeps.bind (badKeeps (List.Sublist.refl _) _) fun _ ↦
          BadKeeps.bind (hbad _ _ _) fun _ ↦ badKeeps (List.Sublist.refl _) _
    refine Coupled.of_pre (P := o = o') (fun c s h ↦ h.1) ?_
    rintro rfl
    -- the distinguisher's point
    refine Coupled.bind (e₁ := leafContents first.logDomain firstWord)
      (mid := fun p p' c s ↦ p = p' ∧ CacheRel (leafContents first.logDomain firstWord) c s ∧
        LeavesIn c first.logDomain firstWord levels)
      (((Coupled.ofZ (isZ_lift _) _).frame (isZ_lift _)
        (I := fun c _ ↦ LeavesIn c first.logDomain firstWord levels) (hmono levels)).mono
          (fun c s h ↦ h.2) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩)
      (fun p p' ↦ ?_) fun _ ↦
        BadKeeps.bind (hbad _ _ _) fun _ ↦ badKeeps (List.Sublist.refl _) _
    refine Coupled.of_pre (P := p = p') (fun c s h ↦ h.1) ?_
    rintro rfl
    -- the opening
    have hprove := Coupled.prove hvalid hl choice.words hr levels
      ⟨(levels.getD first.logDomain #[]).getD 0 default,
        (multilinearEval (choice.words.toList.map ofK) o.1,
          multilinearEval (choice.words.toList.map ofK) o.2)⟩ p.1
    rw [hW] at hprove
    have h := Coupled.bind' (pre := fun c s ↦ p = p ∧
        CacheRel (leafContents first.logDomain firstWord) c s ∧
        LeavesIn c first.logDomain firstWord levels) (f := fun proof ↦ lazyOps.lift (p.2 proof))
      (g := fun r : Option Proof × ProveView ↦ lazyOps.lift (p.2 r.1) >>= fun bit ↦
        pure (bit, some (⟨(some (first :: rest)).getD [],
          decide ((multilinearEval (choice.words.toList.map ofK) r.2.oodPoints.1,
            multilinearEval (choice.words.toList.map ofK) r.2.oodPoints.2) =
            (multilinearEval (choice.words.toList.map ofK) o.1,
              multilinearEval (choice.words.toList.map ofK) o.2)), r.2.heard⟩ : TrimView)))
      (post := fun (b : Bool) (r : Bool × Option TrimView) (_ : RomCache)
        (_ : RomCache × List LazyEvent) ↦ b = r.1)
      (hprove.mono (fun c s h ↦ h.2) fun _ _ _ _ h ↦ h) fun proof r ↦ ?_
    · rw [bind_assoc] at h
      exact h
    · refine Coupled.of_pre (P := proof = r.1) (fun c s h ↦ h.1) ?_
      rintro rfl
      exact ((Coupled.ofZ (isZ_lift _) []).mono
        (pre' := fun c s ↦ r.1 = r.1 ∧ CacheRel [] c s) (fun c s h ↦ h.2)
        fun _ _ _ _ h ↦ h).map_right _ fun _ _ _ _ h ↦ h.1
  · simp only [hvalid, ↓reduceIte]
    exact Coupled.pure_pure fun _ _ _ ↦ rfl

/-! ## The log is not read -/

section Erase

variable {α : Type}

/-- A call of `ZSpec` in the real run: the indifferentiability simulator over the oracles. -/
theorem runR_query_inl (t : ZSpec.Domain) (σ : RomSim) (c : RomCache) :
    runR (liftM (LSpec.query (.inl t))) σ c =
      (simulateQ LeanVM.RpmVcv.HFS.romImpl
        ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run σ)).run c := by
  simp [runR, lazyImpl, plainBase]

/-- A programmed point in the real run: written in the cache of `H`. -/
theorem runR_program (data : Bytes) (digest : Digest256) (σ : RomSim) (c : RomCache) :
    runR (lazyOps.program data digest) σ c =
      pure (((), σ), c.cacheQuery (.inl data) (LeanVM.RpmVcv.Digest256.toRpm digest)) := by
  simp [runR, lazyOps, lazyImpl, plainBase]

/-- A record of planted leaves does nothing in the real run. -/
theorem runR_note (leaves : List Bytes) (σ : RomSim) (c : RomCache) :
    runR (lazyOps.note leaves) σ c = pure (((), σ), c) := by
  simp [runR, lazyOps, lazyImpl, plainBase]

/-- **The logged run is the real run with a log**: the two runs of a computation of the game,
from one cache, are coupled with the same value, state of the simulator and cache. -/
theorem relTriple_runR_runL (Y : OracleComp LSpec α) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    RelTriple (runR Y σ s.1) (runL Y σ s) fun z w ↦ z.1 = w.1 ∧ z.2 = w.2.1 := by
  induction Y using OracleComp.inductionOn generalizing σ s with
  | pure a =>
    rw [runR_pure, runL_pure]
    exact relTriple_pure_pure ⟨rfl, rfl⟩
  | query_bind t k ih =>
    rw [runR_bind, runL_bind]
    refine relTriple_bind (R := fun z w ↦ z.1 = w.1 ∧ z.2 = w.2.1) ?_ fun z w h ↦ ?_
    · rcases t with t | ⟨data, digest⟩ | leaves
      · show RelTriple (runR (liftM (LSpec.query (.inl t))) σ s.1)
          (runL (liftM (LSpec.query (.inl t))) σ s) _
        rw [runR_query_inl, runL_query_inl]
        exact relTriple_simulateQ_run _ _ (fun c s ↦ c = s.1) _ (fun t c s hcs ↦ by
          subst hcs
          rw [loggedBase_oracle_run]
          exact relTriple_map_right (relTriple_post_mono (relTriple_refl _) fun a b hab ↦ by
            cases hab; exact ⟨rfl, rfl⟩)) s.1 s rfl
      · show RelTriple (runR (lazyOps.program data digest) σ s.1)
          (runL (lazyOps.program data digest) σ s) _
        rw [runR_program, runL_program]
        exact relTriple_pure_pure ⟨rfl, rfl⟩
      · show RelTriple (runR (lazyOps.note leaves) σ s.1) (runL (lazyOps.note leaves) σ s) _
        rw [runR_note, runL_note]
        exact relTriple_pure_pure ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := h
      rw [h1, h2]
      exact ih _ _ _

end Erase

/-! ## The step -/

/-- The real world, read among the computations of `LSpec`, is the real world on the calls of the
Merkle-lazy game. -/
theorem embedZ_zkGame (distinguisher : ZeroKnowledgeDistinguisher) :
    embedZ (zkGame distinguisher) =
      realWorldWith lazyOps.hash lazyOps.perm lazyOps.lift distinguisher := by
  rw [zkGame, realWorldWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash,
    lazyOps_perm]
  have hL : (fun {α : Type} (c : Rpm.Comp α) ↦ embedZ (liftZ c)) =
      fun {α : Type} (c : Rpm.Comp α) ↦ lazyOps.lift c := by
    funext α c
    exact (lazyOps_lift c).symm
  rw [hL]

/-- The empty caches are related. -/
theorem cacheRel_empty : CacheRel [] (∅ : RomCache) (∅, []) where
  other _ := rfl
  same _ _ := rfl
  hidden _ _ := rfl
  touched _ h := absurd rfl h
  opened before after data h := by simp at h

/-- **`H1` and `H2` agree until a bad event** (`merkleLazy_untilBad`): `romWorld` and the
Merkle-lazy world output `true` with probabilities within that of `M1` or `M2` in the Merkle-lazy
world, both ways. -/
theorem merkleLazy_untilBad (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← hybrid2 distinguisher}[b = true] +
          Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] ∧
      Pr{let b ← hybrid2 distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] +
          Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] := by
  set σ₀ : RomSim := Common.SimState.init Common.KState.zero with hσ₀
  set R := realWorldWith lazyOps.hash lazyOps.perm lazyOps.lift distinguisher with hR
  set L := lazyWorldWith lazyOps false realPick distinguisher with hL
  have hrom : romWorld distinguisher = (fun z ↦ z.1.1) <$> runR R σ₀ ∅ := by
    rw [romWorld_eq, embedZ_zkGame]
    simp [runRom, runR, StateT.run'_eq, hσ₀, hR]
  have hhyb : hybrid2 distinguisher = (fun z ↦ z.1.1.1) <$> runR L σ₀ ∅ := by
    simp [hybrid2, lazyWorld, lazyGame, runRom, runR, StateT.run'_eq, hσ₀, hL]
  have hlog : lazyWorldLogged distinguisher =
      (fun w ↦ (w.1.1.1, w.2.2)) <$> runL L σ₀ (∅, []) := by
    simp [lazyWorldLogged, lazyGame, runL, StateT.run'_eq, hσ₀, hL]
  have hcoupled : RelTriple (runR R σ₀ ∅) (runL L σ₀ (∅, []))
      fun z w ↦ BadX [] w.2.2 ∨ (z.1.2 = w.1.2 ∧ z.1.1 = w.1.1.1) :=
    Coupled.game distinguisher σ₀ ∅ (∅, []) cacheRel_empty
  have herase : Pr{let z ← runR L σ₀ ∅}[z.1.1.1 = true] =
      Pr{let w ← runL L σ₀ (∅, [])}[w.1.1.1 = true] := by
    have h := relTriple_runR_runL L σ₀ (∅, [])
    refine le_antisymm (prEvent_le_of_relTriple h fun z w hzw hz ↦ by rw [← hzw.1]; exact hz)
      (prEvent_le_of_relTriple (relTriple_symm h) fun w z hzw hw ↦ by rw [hzw.1]; exact hw)
  rw [hrom, hhyb, hlog]
  simp only [prEvent_map]
  rw [herase]
  constructor
  · calc Pr{let z ← runR R σ₀ ∅}[z.1.1 = true]
        ≤ Pr{let w ← runL L σ₀ (∅, [])}[w.1.1.1 = true ∨ (M1 w.2.2 ∨ M2 w.2.2)] :=
          prEvent_le_of_relTriple hcoupled fun z w h hz ↦ by
            rcases h with hb | ⟨-, h⟩
            · exact Or.inr ((badX_nil _).mp hb)
            · exact Or.inl (h ▸ hz)
      _ ≤ _ := prEvent_or_le _ _ _
  · calc Pr{let w ← runL L σ₀ (∅, [])}[w.1.1.1 = true]
        ≤ Pr{let w ← runL L σ₀ (∅, [])}[M1 w.2.2 ∨ M2 w.2.2] +
            Pr{let w ← runL L σ₀ (∅, [])}[w.1.1.1 = true ∧ ¬ (M1 w.2.2 ∨ M2 w.2.2)] :=
          prEvent_le_prEvent_add_prEvent_and_not _ _ _
      _ ≤ Pr{let w ← runL L σ₀ (∅, [])}[M1 w.2.2 ∨ M2 w.2.2] +
            Pr{let z ← runR R σ₀ ∅}[z.1.1 = true] := by
          gcongr
          refine prEvent_le_of_relTriple (relTriple_symm hcoupled) fun w z h hw ↦ ?_
          rcases h with hb | ⟨-, h⟩
          · exact absurd ((badX_nil _).mp hb) hw.2
          · exact h ▸ hw.1
      _ = _ := add_comm _ _

end LeanPcs.Zk

end
