module

public import LeanVM.Pcs.Zk.Steps.MerkleBadImp

/-!
# The logged world, its planted trees apart

The first step from the logged Merkle-lazy world to the engine's form (`loggedLate_engine` of
`MerkleBadEngine.lean`). The logged oracles write one log; here the records of planted trees are
kept in a list of their own (`noteBase`), beside the log of the queries of `H` and of the
programmed points. Every computation of the game, run on the logged oracles and then read through
`quietOf` and `plantedOf`, is the same computation run on these (`run_noteBase`): each oracle
writes the log at its end and reads none. So the queries, programmed points and planted trees of
the logged world are those of the game run on `noteBase` (`loggedLate_notes`).

* **The runs as monad morphisms** (`nRun`, `cRun`, with `qRun_bind`): the quiet run, the run on
  `noteBase`, and the quiet run that carries the planted trees untouched.
* **Computations that record no leaves** (`NoNote`): the run on `noteBase` is the quiet run, the
  planted trees carried. A record of leaves is the only call that writes them (`nRun_note`), so
  every piece of the game but the two records is such a computation: the distinguisher's
  computations, the planted trees, the sponge's calls, the verifier's run and the game before
  the prover's coins (`noNote_preGame`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- The state of the oracles that keep the planted trees apart: the cache of the two random
oracles, the log of the queries of `H` and of the programmed points, and the planted trees. -/
abbrev NoteState : Type := (RomCache × List LazyEvent) × List (List Bytes)

/-- **The logged random oracles with the planted trees apart**: a query and a programmed point
are logged as in `loggedBase`, and the leaves of a planted tree join a list of their own. -/
noncomputable def noteBase : RomBase (StateT NoteState ProbComp) where
  oracle t := StateT.mk fun s ↦ (fun r ↦ (r.1, (r.2, s.2))) <$> (loggedBase.oracle t).run s.1
  program data digest := StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2))) <$> (loggedBase.program data digest).run s.1
  note leaves := StateT.mk fun s ↦ pure ((), (s.1, s.2 ++ [leaves]))

/-- A state of the logged oracles, its planted trees apart. -/
def splitLog (s : RomCache × List LazyEvent) : NoteState := ((s.1, quietOf s.2), plantedOf s.2)

theorem plantedOf_append (a b : List LazyEvent) :
    plantedOf (a ++ b) = plantedOf a ++ plantedOf b :=
  List.filterMap_append

theorem quietOf_hashedEvent (t : LeanVM.RpmVcv.HFSpec.Domain) :
    quietOf (hashedEvent t) = hashedEvent t := by
  rcases t with _ | _ | _ <;> rfl

theorem plantedOf_hashedEvent (t : LeanVM.RpmVcv.HFSpec.Domain) :
    plantedOf (hashedEvent t) = [] := by
  rcases t with _ | _ | _ <;> rfl

/-- A query of the two random oracles, logged, then read with the planted trees apart. -/
theorem oracle_noteBase (t : LeanVM.RpmVcv.HFSpec.Domain) (s : RomCache × List LazyEvent) :
    (fun r ↦ (r.1, splitLog r.2)) <$> (loggedBase.oracle t).run s =
      (noteBase.oracle t).run (splitLog s) := by
  simp only [noteBase, loggedBase, StateT.run_mk, Functor.map_map, splitLog, quietOf_append,
    plantedOf_append, quietOf_hashedEvent, plantedOf_hashedEvent, List.append_nil]

/-- A computation on the two random oracles, logged, then read with the planted trees apart. -/
theorem simulateQ_oracle_noteBase {α : Type} (Y : OracleComp LeanVM.RpmVcv.HFSpec α)
    (s : RomCache × List LazyEvent) :
    (fun r ↦ (r.1, splitLog r.2)) <$> (simulateQ loggedBase.oracle Y).run s =
      (simulateQ noteBase.oracle Y).run (splitLog s) := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, map_bind, ih, ← oracle_noteBase, bind_map_left]

/-- A query of the Merkle-lazy game, on the logged oracles, then read with the planted trees
apart. -/
theorem lazyImpl_noteBase (t : LSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    (fun r ↦ (r.1, splitLog r.2)) <$> ((lazyImpl loggedBase t).run σ).run s =
      ((lazyImpl noteBase t).run σ).run (splitLog s) := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · exact simulateQ_oracle_noteBase _ s
  · simp only [lazyImpl, noteBase, loggedBase, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run, StateT.mk, Functor.map_map, map_pure, splitLog]
    change (fun r ↦ _) <$> (pure _ : ProbComp _) = (pure _ : ProbComp _)
    rw [map_pure]
    congr 1
    simp [quietOf, plantedOf]
  · simp only [lazyImpl, noteBase, loggedBase, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run, StateT.mk, Functor.map_map, map_pure, splitLog]
    change (fun r ↦ _) <$> (pure _ : ProbComp _) = (pure _ : ProbComp _)
    rw [map_pure]
    congr 1
    simp [quietOf, plantedOf]

/-- **A computation of the Merkle-lazy game on the logged oracles, then read with the planted
trees apart, is the computation on `noteBase`.** -/
theorem run_noteBase {α : Type} (X : OracleComp LSpec α) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    (fun r ↦ (r.1, splitLog r.2)) <$> ((simulateQ (lazyImpl loggedBase) X).run σ).run s =
      ((simulateQ (lazyImpl noteBase) X).run σ).run (splitLog s) := by
  induction X using OracleComp.inductionOn generalizing σ s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, map_bind, ih, ← lazyImpl_noteBase, bind_map_left]

/-- **The queries of `H`, the programmed points and the planted trees of the logged world with
late coins** are those of the game run on `noteBase` from nothing. -/
theorem loggedLate_notes (distinguisher : ZeroKnowledgeDistinguisher) :
    (fun r ↦ (quietOf r.2, plantedOf r.2)) <$> loggedLate distinguisher =
      (fun r ↦ (r.2.1.2, r.2.2)) <$>
        ((simulateQ (lazyImpl noteBase) (lazyGame true realPick distinguisher)).run
          (Common.SimState.init Common.KState.zero)).run ((∅, []), []) := by
  have h := run_noteBase (lazyGame true realPick distinguisher)
    (Common.SimState.init Common.KState.zero) (∅, [])
  rw [show ((∅, []), []) = splitLog ((∅ : RomCache), ([] : List LazyEvent)) from rfl, ← h]
  simp only [loggedLate, StateT.run'_eq, StateT.run_map, Functor.map_map, splitLog]


/-! ## The quiet run -/

/-- A record of leaves does nothing in the quiet run. -/
theorem qRun_note (leaves : List Bytes) : qRun (lazyOps.note leaves) = pure () := by
  refine StateT.ext fun s ↦ ?_
  simp [qRun_run, lazyOps, lazyImpl, quietBase]

/-- **Coins of the game are VCVio's coins** in the quiet run, the state untouched. -/
theorem qRun_liftCoins {α : Type} (c : Rpm.Coins α) (s : QState) :
    (qRun (lazyOps.lift (Rpm.liftCoins c))).run s = (·, s) <$> c.toProbComp := by
  have h1 : lazyOps.lift (Rpm.liftCoins c) = c.interp fun n ↦ askL (.coin n) := by
    simp only [lazyOps, Rpm.liftCoins]
    rw [Rpm.Free.map_interp _ (fun x ↦ x.interp askL) (fun _ ↦ rfl)
      (fun x f ↦ Rpm.Free.interp_bind askL x f) c]
    simp only [Rpm.Free.interp_ask]
  have h : simulateQ (lazyImpl quietBase) (lazyOps.lift (Rpm.liftCoins c)) =
      simulateQ (lazyImpl loggedBase) (lazyOps.lift (Rpm.liftCoins c)) := by
    rw [h1, Rpm.Free.map_interp _ (fun x ↦ simulateQ (lazyImpl quietBase) x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f) c,
      Rpm.Free.map_interp _ (fun x ↦ simulateQ (lazyImpl loggedBase) x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f) c]
    rfl
  rw [qRun_run, h, coinFree_loggedBase c s.1 s.2, Functor.map_map]

/-! ## The run on `noteBase` -/

/-- The state of the run on `noteBase`: the quiet run's, and the planted trees. -/
abbrev NState : Type := QState × List (List Bytes)

/-- **The run of a computation of the Merkle-lazy game on `noteBase`**, from a state. -/
noncomputable def nRun {α : Type} (x : OracleComp LSpec α) : StateT NState ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, ((r.1.2, r.2.1), r.2.2))) <$>
    ((simulateQ (lazyImpl noteBase) x).run s.1.1).run (s.1.2, s.2)

/-- The run from a state, unfolded. -/
theorem nRun_run {α : Type} (x : OracleComp LSpec α) (s : NState) :
    (nRun x).run s = (fun r ↦ (r.1.1, ((r.1.2, r.2.1), r.2.2))) <$>
      ((simulateQ (lazyImpl noteBase) x).run s.1.1).run (s.1.2, s.2) :=
  rfl

/-- The run of a value. -/
theorem nRun_pure {α : Type} (a : α) : nRun (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [nRun_run, simulateQ_pure, StateT.run_pure, map_pure]

/-- The run of a sequence is the sequence of the runs. -/
theorem nRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    nRun (x >>= f) = nRun x >>= fun a ↦ nRun (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [nRun_run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

/-- The run of a mapped computation. -/
theorem nRun_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) :
    nRun (f <$> x) = f <$> nRun x := by
  rw [map_eq_bind_pure_comp, nRun_bind, map_eq_bind_pure_comp]
  exact congrArg _ (funext fun a ↦ nRun_pure _)

/-- **A record of leaves appends them to the planted trees**, and does nothing else. -/
theorem nRun_note (leaves : List Bytes) (s : NState) :
    (nRun (lazyOps.note leaves)).run s = pure ((), (s.1, s.2 ++ [leaves])) := by
  simp [nRun_run, lazyOps, lazyImpl, noteBase]

/-- **The quiet run of a computation of the game, the planted trees carried untouched.** -/
noncomputable def cRun {α : Type} (x : OracleComp LSpec α) : StateT NState ProbComp α :=
  fun s ↦ (fun r ↦ (r.1, (r.2, s.2))) <$> (qRun x).run s.1

/-- The run from a state, unfolded. -/
theorem cRun_run {α : Type} (x : OracleComp LSpec α) (s : NState) :
    (cRun x).run s = (fun r ↦ (r.1, (r.2, s.2))) <$> (qRun x).run s.1 :=
  rfl

/-- The run of a value. -/
theorem cRun_pure {α : Type} (a : α) : cRun (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [cRun_run, qRun_pure, StateT.run_pure, map_pure]

/-- The run of a sequence is the sequence of the runs. -/
theorem cRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    cRun (x >>= f) = cRun x >>= fun a ↦ cRun (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [cRun_run, qRun_bind, StateT.run_bind, map_bind, bind_map_left]

/-! ## Computations that record no leaves -/

/-- **A computation records no leaves**: its run on `noteBase` is its quiet run, the planted
trees carried untouched. -/
def NoNote {α : Type} (x : OracleComp LSpec α) : Prop := nRun x = cRun x

/-- The run on `noteBase` of a computation that records no leaves, from a state. -/
theorem NoNote.run {α : Type} {x : OracleComp LSpec α} (h : NoNote x) (s : NState) :
    (nRun x).run s = (fun r ↦ (r.1, (r.2, s.2))) <$> (qRun x).run s.1 := by
  rw [h, cRun_run]

/-- A value records no leaves. -/
theorem NoNote.pure {α : Type} (a : α) : NoNote (Pure.pure a : OracleComp LSpec α) :=
  (nRun_pure a).trans (cRun_pure a).symm

/-- A sequence of computations that record no leaves records none. -/
theorem NoNote.bind {α β : Type} {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    (hx : NoNote x) (hf : ∀ a, NoNote (f a)) : NoNote (x >>= f) := by
  unfold NoNote at hx hf ⊢
  rw [nRun_bind, cRun_bind, hx]
  exact congrArg _ (funext hf)

/-- A mapped computation that records no leaves records none. -/
theorem NoNote.map {α β : Type} {x : OracleComp LSpec α} (hx : NoNote x) (f : α → β) :
    NoNote (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun a ↦ .pure _

/-- The two random oracles on `noteBase` are the logged ones, the planted trees untouched. -/
theorem simulateQ_noteBase_oracle {α : Type} (Y : OracleComp LeanVM.RpmVcv.HFSpec α)
    (s : NoteState) :
    (simulateQ noteBase.oracle Y).run s =
      (fun r ↦ (r.1, (r.2, s.2))) <$> (simulateQ loggedBase.oracle Y).run s.1 := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    have h : (noteBase.oracle t).run s =
        (fun r ↦ (r.1, (r.2, s.2))) <$> (loggedBase.oracle t).run s.1 := rfl
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, map_bind, ih, h, bind_map_left]

/-- A query of `ZSpec` records no leaves. -/
theorem noNote_inl (t : ZSpec.Domain) :
    NoNote (liftM (LSpec.query (.inl t)) : OracleComp LSpec (LSpec.Range (.inl t))) := by
  refine StateT.ext fun s ↦ ?_
  have hn : (lazyImpl noteBase (.inl t)).run s.1.1 = simulateQ noteBase.oracle
      ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run s.1.1) := rfl
  have hq : (lazyImpl quietBase (.inl t)).run s.1.1 = simulateQ loggedBase.oracle
      ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run s.1.1) := rfl
  simp only [nRun_run, cRun_run, qRun_run, simulateQ_query, OracleQuery.cont_query,
    OracleQuery.input_query, id_map, hn, hq, simulateQ_noteBase_oracle, Functor.map_map]

/-- The programming of a point records no leaves. -/
theorem noNote_program (data : Bytes) (digest : Digest256) :
    NoNote (lazyOps.program data digest) := by
  refine StateT.ext fun s ↦ ?_
  have hn : (noteBase.program data (LeanVM.RpmVcv.Digest256.toRpm digest)).run (s.1.2, s.2) =
      (fun r ↦ (r.1, (r.2, s.2))) <$>
        (loggedBase.program data (LeanVM.RpmVcv.Digest256.toRpm digest)).run s.1.2 := rfl
  have hq : quietBase.program = loggedBase.program := rfl
  simp only [nRun_run, cRun_run, qRun_run, lazyOps, simulateQ_query, OracleQuery.cont_query,
    OracleQuery.input_query, id_map, lazyImpl, StateT.run_lift, StateT.run_bind, StateT.run_pure,
    hn, hq, bind_map_left, map_bind, map_pure]

/-- A call of the Merkle hash records no leaves. -/
theorem noNote_hash (data : Bytes) : NoNote (lazyOps.hash data) :=
  noNote_inl _

/-- A call of the permutation records no leaves. -/
theorem noNote_perm (x : KeccakState) : NoNote (lazyOps.perm x) :=
  noNote_inl _

/-- A computation of the statement's model records no leaves. -/
theorem noNote_lift {α : Type} (c : Rpm.Comp α) : NoNote (lazyOps.lift c) := by
  change nRun (c.interp askL) = cRun (c.interp askL)
  rw [Rpm.Free.map_interp askL (fun x ↦ nRun x) nRun_pure nRun_bind c,
    Rpm.Free.map_interp askL (fun x ↦ cRun x) cRun_pure cRun_bind c]
  have h : (fun q : Rpm.Query ↦ nRun (askL q)) = fun q ↦ cRun (askL q) :=
    funext fun q ↦ by rcases q with n | x | y <;> exact noNote_inl _
  rw [h]

/-- A list of computations that record no leaves, run for their effects, records none. -/
theorem noNote_forM {α : Type} (f : α → OracleComp LSpec PUnit) (hf : ∀ a, NoNote (f a)) :
    ∀ l : List α, NoNote (l.forM f)
  | [] => NoNote.pure _
  | a :: l => (hf a).bind fun _ ↦ noNote_forM f hf l

/-- An absorption records no leaves. -/
theorem noNote_absorb (sp : Sponge) (x : E) (t : Nat) : NoNote (absorb lazyOps.perm sp x t) := by
  unfold NoNote
  rw [absorb_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    absorb_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun F ↦ absorb F sp x t) (funext noNote_perm)

/-- A squeeze records no leaves. -/
theorem noNote_squeeze (sp : Sponge) : NoNote (squeeze lazyOps.perm sp) := by
  unfold NoNote
  rw [squeeze_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    squeeze_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun F ↦ squeeze F sp) (funext noNote_perm)

/-- A proof-of-work search records no leaves. -/
theorem noNote_findNonceM (bits : Nat) (sp : Sponge) (fuel : Nat) :
    NoNote (findNonceM lazyOps.perm bits sp fuel) := by
  unfold NoNote
  rw [findNonceM_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    findNonceM_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun F ↦ findNonceM F bits sp fuel) (funext noNote_perm)

/-- The absorption of a nonce records no leaves. -/
theorem noNote_absorbNonce (sp : Sponge) (x : E) : NoNote (absorbNonce lazyOps.perm sp x) := by
  unfold NoNote
  rw [absorbNonce_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    absorbNonce_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun F ↦ absorbNonce F sp x) (funext noNote_perm)

/-- An array of computations that record no leaves records none. -/
theorem noNote_arrayMapM {α β : Type} (f : α → OracleComp LSpec β) (hf : ∀ a, NoNote (f a))
    (arr : Array α) : NoNote (arr.mapM f) := by
  unfold NoNote
  rw [arrayMapM_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    arrayMapM_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun g ↦ arr.mapM g) (funext hf)

/-- The levels of a tree record no leaves. -/
theorem noNote_levelsWithHash (k : Nat) (level : Array Digest256) :
    NoNote (LeanVM.Prover.levelsWithHash lazyOps.hash k level) := by
  unfold NoNote
  rw [levelsWithHash_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    levelsWithHash_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun H ↦ LeanVM.Prover.levelsWithHash H k level) (funext noNote_hash)

/-- A planted tree's levels record no leaves. -/
theorem noNote_plantLevels (height : Nat) : NoNote (plantLevels lazyOps height) := by
  unfold plantLevels
  exact (noNote_arrayMapM _ (fun _ ↦ noNote_lift _) _).bind fun leaves ↦
    (noNote_levelsWithHash _ _).bind fun _ ↦ .pure _

/-- The lazy tree of level `0` records no leaves. -/
theorem noNote_plantFirst (shape : Shape) : NoNote (plantFirst lazyOps shape) := by
  unfold plantFirst
  split
  · exact noNote_plantLevels _
  · exact .pure _

/-- The out-of-domain points record no leaves. -/
theorem noNote_oodPointsWith (shape : Shape) (root : Digest256) :
    NoNote (oodPointsWith lazyOps.perm shape root) := by
  unfold NoNote
  rw [oodPointsWith_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    oodPointsWith_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun F ↦ oodPointsWith F shape root) (funext noNote_perm)

/-- The claim's seed records no leaves. -/
theorem noNote_claimSeedWith (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) : NoNote (claimSeedWith lazyOps.perm shape commitment claim) := by
  unfold NoNote
  rw [claimSeedWith_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    claimSeedWith_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg (fun F ↦ claimSeedWith F shape commitment claim) (funext noNote_perm)

/-- The verifier's run records no leaves. -/
theorem noNote_pcsRunWithHash {A : Type} (P : PcsProgram A) (s : VerifierProgramState) :
    NoNote (pcsRunWithHash lazyOps.hash lazyOps.perm P s) := by
  unfold NoNote
  rw [pcsRunWithHash_natural (fun x ↦ nRun x) nRun_pure nRun_bind,
    pcsRunWithHash_natural (fun x ↦ cRun x) cRun_pure cRun_bind]
  exact congrArg₂ (fun H F ↦ pcsRunWithHash H F P s) (funext noNote_hash) (funext noNote_perm)

/-- The end of an opening records no leaves. -/
theorem noNote_proveEnd (shape : Shape) (levels : List Level) (first : Level)
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (seed : KeccakState) (driver : LazyDriver (List (List E))) :
    NoNote (proveEnd shape levels first commitment claim oodPoints seed driver) := by
  unfold proveEnd
  split
  · exact .pure _
  · refine (noNote_pcsRunWithHash _ _).bind fun r ↦ ?_
    split <;> exact .pure _

/-- **The game before the prover's coins records no leaves.** -/
theorem noNote_preGame (distinguisher : ZeroKnowledgeDistinguisher) :
    NoNote (preGame distinguisher) := by
  unfold preGame
  refine (noNote_lift _).bind fun choice ↦ ?_
  split
  · exact (noNote_plantFirst _).bind fun _ ↦ (noNote_oodPointsWith _ _).bind fun _ ↦
      (noNote_lift _).bind fun _ ↦ (noNote_oodPointsWith _ _).bind fun _ ↦
        (noNote_claimSeedWith _ _ _).bind fun _ ↦ .pure _
  · exact .pure _

end LeanPcs.Zk

end
