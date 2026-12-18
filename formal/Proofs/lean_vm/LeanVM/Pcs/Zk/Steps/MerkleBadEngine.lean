module

public import LeanVM.Pcs.Zk.Steps.MerkleBadEngineMoves
public import LeanVM.Pcs.Zk.Steps.MerkleBadEngineFallback

/-!
# The logged world in the engine's form

`loggedLate_engine`: the queries of `H`, the programmed points and the planted trees of the
logged Merkle-lazy world with late coins have the law of `engineWorld`. The logged world is the
game run on `noteBase` (`loggedLate_notes`), and that run is the engine's form
(`noteGame_engine`):

* **The game as its two halves** (`lazyGame_unit`): the game before the prover's coins
  (`preGame`), then the opening and the decision (`tailGame`): the coins, the record of the
  leaves of level `0`, the script's moves in the Merkle-lazy environment, the verifier's run and
  the distinguisher's decision. A stopped run answers a query by the opening `(0, [])` there:
  the end reads the driver's proof alone, which no fallback opening changes
  (`interp_fallback`).
* **The second half on `noteBase`** (`tail_engine`): its moves are their trace in the quiet run
  with the leaves recorded along it (`nRun_interp`), the trace is that of the IOP view
  (`runTrace_toIop`), and the leaves are those read off the history (`notesAlong_eq`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## The game as its two halves -/

/-- The end of an opening does not read the driver's history. -/
theorem proveEnd_forget (shape : Shape) (levels : List Level) (first : Level)
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (seed : KeccakState) (driver : LazyDriver (List (List E))) :
    proveEnd shape levels first commitment claim oodPoints seed driver.forget =
      proveEnd shape levels first commitment claim oodPoints seed driver :=
  rfl

/-- **The script's moves of an opening** in the Merkle-lazy environment with the fallback opening
`fallback`, on the words and the coins, from the driver's first state. -/
def openMoves (shape : Shape) (first : Level) (rest : List Level) (commitment : Commitment)
    (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (oodPoints : List E × List E) (seed : KeccakState) (fallback : History → Nat × List Nat)
    (words : Vector K (2 ^ shape.n)) (coins : LaneRandomness K × List SwitchRandomness) :
    OracleComp LSpec (Unit × LazyDriver (List (List E))) :=
  (((proveWhir (first :: rest) (levelLanes first words.toArray coins.1)
      (inputClaims commitment claim oodPoints) coins.2).moves id
        [encodeFirst first (levelLanes first words.toArray coins.1)]).interp
    (driveLazy lazyOps proverFuel fallback)).run
      (startDriver shape (first :: rest) first commitment claim firstLevels oodPoints seed)

/-- **The Merkle-lazy opening with late coins, then a computation of its proof**: the
out-of-domain points and the seed, the coins, the record of the leaves of level `0`, the script's
moves, a stopped run answering a query by the opening `(0, [])`, and the verifier's run. -/
theorem lazyProve_bind {β : Type} (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (f : Option Proof → OracleComp LSpec β) :
    (lazyProve lazyOps shape commitment claim firstLevels none usedWords >>= fun pv ↦ f pv.1) =
      oodPointsWith lazyOps.perm shape commitment.root >>= fun oodPoints ↦
        claimSeedWith lazyOps.perm shape commitment claim >>= fun seed ↦
          lazyOps.lift (Rpm.liftCoins (proverCoins shape)) >>= fun coins ↦
            lazyOps.note (leafContents first.logDomain
              (encodeFirst first (levelLanes first (usedWords oodPoints).toArray coins.1))) >>=
              fun _ ↦ openMoves shape first rest commitment claim firstLevels oodPoints seed
                (fun _ ↦ (0, [])) (usedWords oodPoints) coins >>= fun r ↦
                proveEnd shape (first :: rest) first commitment claim oodPoints seed r.2 >>= f := by
  unfold lazyProve
  simp only [Option.mapM_none, pure_bind, hlevels, bind_assoc]
  refine bind_congr fun oodPoints ↦ bind_congr fun seed ↦ bind_congr fun coins ↦
    bind_congr fun _ ↦ ?_
  have key : ∀ fallback : History → Nat × List Nat,
      (openMoves shape first rest commitment claim firstLevels oodPoints seed fallback
          (usedWords oodPoints) coins >>= fun r ↦
        proveEnd shape (first :: rest) first commitment claim oodPoints seed r.2 >>= f) =
      ((fun r ↦ r.2.forget) <$> openMoves shape first rest commitment claim firstLevels oodPoints
          seed fallback (usedWords oodPoints) coins) >>= fun d ↦
        proveEnd shape (first :: rest) first commitment claim oodPoints seed d >>= f := by
    intro fallback
    rw [bind_map_left]
    rfl
  refine Eq.trans (bind_congr fun x ↦ ?_) ((key (expectedOpening (first :: rest))).trans
    ((congrArg (· >>= _) (interp_fallback lazyOps proverFuel _ (fun _ ↦ (0, [])) _ _ [])).trans
      (key _).symm))
  unfold proveEnd
  rcases x.2.proof with _ | proof
  · simp only [pure_bind]
  · simp only [bind_assoc]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | ⟨betas, _⟩ <;> simp only [pure_bind]

/-- **The opening and the decision, after the game before the prover's coins**: the coins, the
record of the leaves of level `0`, the script's moves in the Merkle-lazy environment, a stopped
run answering a query by the opening `(0, [])`, the verifier's run and the distinguisher's
decision. -/
def tailGame (o : Opening) (first : Level) (rest : List Level) : OracleComp LSpec Bool :=
  lazyOps.lift (Rpm.liftCoins (proverCoins o.shape)) >>= fun coins ↦
    lazyOps.note (leafContents first.logDomain
      (encodeFirst first (levelLanes first o.words.toArray coins.1))) >>= fun _ ↦
      openMoves o.shape first rest o.commitment o.claim o.firstLevels o.oodPoints o.seed
        (fun _ ↦ (0, [])) o.words coins >>= fun r ↦
        proveEnd o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.seed r.2 >>=
          fun proof ↦ lazyOps.lift (o.decide proof)

/-- **The Merkle-lazy game with late coins, its result dropped, as its two halves**: the game
before the prover's coins, then the opening and the decision. -/
theorem lazyGame_unit (distinguisher : ZeroKnowledgeDistinguisher) :
    (fun _ ↦ ()) <$> lazyGame true realPick distinguisher =
      preGame distinguisher >>= fun pre ↦
        match pre with
        | none => pure ()
        | some o =>
          match ladder o.shape.n o.shape.logInvRate with
          | some (first :: rest) => (fun _ ↦ ()) <$> tailGame o first rest
          | _ => pure () := by
  unfold lazyGame lazyWorldWith preGame
  simp only [map_bind, bind_assoc]
  refine bind_congr fun choice ↦ ?_
  by_cases hvalid : choice.shape.Valid
  · obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      rcases levels with _ | ⟨f, r⟩
      · have := hfacts.three_le_length
        simp at this
      · exact ⟨f, r, rfl⟩
    simp only [hvalid, ↓reduceIte, ↓reduceDIte, pure_bind, bind_assoc, map_bind, map_pure]
    refine bind_congr fun firstLevels ↦ bind_congr fun oodPoints ↦ bind_congr fun pd ↦ ?_
    refine (lazyProve_bind _ _ _ _ _ hl
      (fun proof ↦ lazyOps.lift (pd.2 proof) >>= fun _ ↦ pure ())).trans ?_
    refine bind_congr fun oodPoints' ↦ bind_congr fun seed ↦ ?_
    simp only [hl, tailGame, map_bind, bind_pure_comp]
    rfl
  · simp only [hvalid, ↓reduceIte, ↓reduceDIte, pure_bind, map_pure]

/-! ## The second half on `noteBase` -/

/-- **The opening and the decision on `noteBase` are the engine's**: the log and the planted
trees of `tailGame` run on `noteBase` from no planted tree have the law of `engineOut` of
`engineTriple`. -/
theorem tail_engine (o : Opening) (first : Level) (rest : List Level) (s : QState) :
    (fun r ↦ (r.2.1.2.2, r.2.2)) <$> (nRun ((fun _ ↦ ()) <$> tailGame o first rest)).run (s, []) =ᵈ
      engineOut o first rest s <$> engineTriple o first rest s := by
  unfold tailGame engineTriple enginePair engineEnd
  simp only [nRun_map, nRun_bind, StateT.run_map, StateT.run_bind, (noNote_lift _).run,
    (noNote_proveEnd _ _ _ _ _ _ _ _).run, qRun_liftCoins, nRun_note, openMoves, nRun_interp,
    qRun_bind, Functor.map_map, bind_map_left, map_bind, pure_bind, bind_assoc, map_pure,
    iopStrategy, runTrace_toIop, Opening.start, finalState_viewTrace]
  refine EvalDistEq.bind_right _ fun coins ↦ EvalDistEq.bind_congr_of_support _ fun y hy ↦ ?_
  rw [notesAlong_eq proverFuel (o.wordsOf first rest coins) _ _ _ (fun τ ↦ ⟨[], rfl⟩)
    (fun _ ↦ rfl) y hy]
  simp only [bind_pure_comp]
  exact EvalDistEq.rfl

/-- **The game on `noteBase` is the engine's form**: its queries of `H` and programmed points and
its planted trees have the law of `engineWorld`. A record of leaves is the only call that writes
the planted trees, and no other call reads them; the driver's trees are the script's matrices
until it stops, so the matrix it plants at a commitment is the one the honest prover commits
against the history's answers; and a stopped run writes nothing, whatever it answers. -/
theorem noteGame_engine (distinguisher : ZeroKnowledgeDistinguisher) :
    (fun r ↦ (r.2.1.2, r.2.2)) <$>
        ((simulateQ (lazyImpl noteBase) (lazyGame true realPick distinguisher)).run
          (Common.SimState.init Common.KState.zero)).run ((∅, []), []) =ᵈ
      engineWorld distinguisher := by
  have h1 : (fun r ↦ (r.2.1.2, r.2.2)) <$>
        ((simulateQ (lazyImpl noteBase) (lazyGame true realPick distinguisher)).run
          (Common.SimState.init Common.KState.zero)).run ((∅, []), []) =
      (fun r ↦ (r.2.1.2.2, r.2.2)) <$>
        (nRun ((fun _ ↦ ()) <$> lazyGame true realPick distinguisher)).run
          ((Common.SimState.init Common.KState.zero, (∅, [])), []) := by
    rw [nRun_map, StateT.run_map, Functor.map_map, nRun_run, Functor.map_map]
  rw [h1, lazyGame_unit, nRun_bind, StateT.run_bind, (noNote_preGame distinguisher).run,
    bind_map_left, map_bind]
  unfold engineWorld
  refine EvalDistEq.bind_right _ fun pre ↦ ?_
  obtain ⟨_ | o, s⟩ := pre
  · simp only [nRun_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl
  · obtain ⟨levels, hl, hfacts⟩ := ladder_facts o.valid
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      rcases levels with _ | ⟨f, r⟩
      · have := hfacts.three_le_length
        simp at this
      · exact ⟨f, r, rfl⟩
    simp only [hl]
    exact tail_engine o first rest s

/-- **The logged world with late coins is the engine's form**: its queries of `H` and programmed
points and its planted trees have the law of `engineWorld`. -/
theorem loggedLate_engine (distinguisher : ZeroKnowledgeDistinguisher) :
    (fun r ↦ (quietOf r.2, plantedOf r.2)) <$> loggedLate distinguisher =ᵈ
      engineWorld distinguisher := by
  rw [loggedLate_notes]
  exact noteGame_engine distinguisher

end LeanPcs.Zk

end
