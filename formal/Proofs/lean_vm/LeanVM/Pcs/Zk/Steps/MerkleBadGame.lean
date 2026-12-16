module

public import LeanVM.Pcs.Zk.Steps.MerkleBadHits
public import LeanVM.Pcs.Zk.Steps.MerkleBadSched
public import LeanVM.Pcs.Zk.Steps.MerkleBadCount
public import LeanVM.Pcs.Zk.Steps.MerkleBadCoins
public import LeanVM.Pcs.Zk.Steps.WordsUntilBad
public import LeanVM.Pcs.Ladder

/-!
# The Merkle-lazy world with its log, as a run of the prover's strategy

The game side of `merkleLazy_bad_le`: the definitions, and the statements that the final
theorem is assembled from.

* **Reading a log** (`hashedOf`, `plantedOf`, `quietOf`, `LogBad`): the bad events `M1` and `M2`
  read the log through its queries of `H` and its programmed points in order (`quietOf`) and its
  planted leaves (`plantedOf`), wherever the planted trees stand among the others
  (`logBad_of_M`).
* **The quiet run** (`quietBase`, `qRun`, `qEnv`): the two random oracles with the log of the
  queries of `H` and of the programmed points, a record of leaves doing nothing; and the
  Merkle-lazy environment of the prover's moves in the IOP view in it, a stopped run answering a
  query by the opening `(0, [])`, which opens nothing.
* **The engine's form** (`preGame`, `engineTriple`, `engineOut`, `engineWorld`): the game before
  the opening (`Opening`); then the prover's coins, its strategy in the environment with its
  trace, and the verifier's run and the distinguisher's decision. The planted leaves are read off
  the coins and the trace (`plantedAlong`): at a commitment that the driver takes at height `h`,
  the leaves of the matrix the honest prover commits against the history's answers
  (`wordsAlong`).
* **The hits** (`GuessHit`, `NewHit`, `StepHit`, `EndHit`): what a step of the run, or the end of
  the run, must meet for a bad event, each with the conditions on the history under which
  `row_unpredictable` bounds it.
* **The statements**: the coins drawn late (`logged_late`), the engine's form
  (`loggedLate_engine` of `MerkleBadEngine.lean`), the count of the queries of `H`
  (`loggedLate_hashed_le`), a bad log meets a hit (`bad_imp_hit`, in `MerkleBadImp.lean`), the
  hits are unlikely (`stepHit_le`, `endHit_le`), and the arithmetic (`hit_bound_le`).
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

/-! ## Reading a log -/

/-- The queries of `H` of a log, in order. -/
def hashedOf (log : List LazyEvent) : List Bytes :=
  log.filterMap fun
    | .hashed data => some data
    | _ => none

/-- The planted trees of a log, each the bytes of its leaves, in order. -/
def plantedOf (log : List LazyEvent) : List (List Bytes) :=
  log.filterMap fun
    | .planted leaves => some leaves
    | _ => none

/-- The queries of `H` and the programmed points of a log, in order. -/
def quietOf (log : List LazyEvent) : List LazyEvent :=
  log.filter fun
    | .planted _ => false
    | _ => true

/-- **A query of `H` hits a leaf**: the log queries `H` at one of the `leaves`, with no
programming of that point before. -/
def LeafHit (log : List LazyEvent) (leaves : List Bytes) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed data :: after ∧
    LazyEvent.opened data ∉ before ∧ data ∈ leaves

/-- **The bad events on the queries and programmed points of a log and on its planted trees**:
a query of `H` hits a planted leaf, or two planted leaves have the same bytes. -/
def LogBad (out : List LazyEvent × List (List Bytes)) : Prop :=
  LeafHit out.1 out.2.flatten ∨ ¬out.2.flatten.Nodup

theorem flatMap_leaves (log : List LazyEvent) :
    log.flatMap LazyEvent.leaves = (plantedOf log).flatten := by
  induction log with
  | nil => rfl
  | cons event log ih =>
    cases event <;> simp [plantedOf, LazyEvent.leaves] at ih ⊢ <;>
      simpa [plantedOf] using ih

theorem quietOf_append (a b : List LazyEvent) : quietOf (a ++ b) = quietOf a ++ quietOf b :=
  List.filter_append _ _

theorem hashedOf_append (a b : List LazyEvent) : hashedOf (a ++ b) = hashedOf a ++ hashedOf b :=
  List.filterMap_append

/-- The queries of `H` of a log are those of its queries and programmed points. -/
theorem hashedOf_quietOf (log : List LazyEvent) : hashedOf (quietOf log) = hashedOf log := by
  induction log with
  | nil => rfl
  | cons event log ih =>
    cases event <;> simp [hashedOf, quietOf] at ih ⊢ <;>
      simpa [hashedOf, quietOf] using ih

/-- The queries of `H` of a log are as many as its count. -/
theorem hashedOf_length (log : List LazyEvent) : (hashedOf log).length = hashedCount log := by
  induction log with
  | nil => rfl
  | cons event log ih =>
    cases event <;> simp_all [hashedOf, hashedCount]

/-- **`M1` and `M2` read a log through its queries and programmed points and its planted
trees.** -/
theorem logBad_of_M (log : List LazyEvent) (h : M1 log ∨ M2 log) :
    LogBad (quietOf log, plantedOf log) := by
  rcases h with ⟨data, before, after, hlog, hopen, event, hevent, hdata⟩ | h
  · refine .inl ⟨data, quietOf before, quietOf after, ?_, fun hmem ↦ hopen ?_, ?_⟩
    · rw [hlog, quietOf_append]
      rfl
    · exact (List.mem_filter.mp hmem).1
    · rw [← flatMap_leaves]
      exact List.mem_flatMap.mpr ⟨event, hevent, hdata⟩
  · refine .inr ?_
    rw [← flatMap_leaves]
    exact h

/-! ## The coins drawn late -/

/-- **The Merkle-lazy world with its log, the prover's coins drawn late**: `lazyWorldLogged` on
the game that draws the coins of `commit` and of `prove` together in `prove`. -/
noncomputable def loggedLate (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame true realPick distinguisher)).run'
      (Common.SimState.init Common.KState.zero)).run (∅, [])

/-- **Drawing the prover's coins late keeps the law of the bit and the log**
(`lazyWorldLogged_evalDistEq`). -/
theorem logged_late (distinguisher : ZeroKnowledgeDistinguisher)
    (p : Bool × List LazyEvent → Prop) :
    Pr{let r ← lazyWorldLogged distinguisher}[p r] =
      Pr{let r ← loggedLate distinguisher}[p r] :=
  (lazyWorldLogged_evalDistEq distinguisher).prEvent_eq p

/-! ## The quiet run -/

/-- **The two random oracles with the log of the queries of `H` and of the programmed points**:
`loggedBase` with the record of a planted tree's leaves doing nothing. -/
noncomputable def quietBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) :=
  { loggedBase with note := fun _ ↦ pure () }

/-- The state of the quiet run: the indifferentiability simulator's, the cache of the two random
oracles, and the log. -/
abbrev QState : Type := RomSim × (RomCache × List LazyEvent)

/-- **The quiet run of a computation of the Merkle-lazy game**, from a state. -/
noncomputable def qRun {α : Type} (x : OracleComp LSpec α) : StateT QState ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl quietBase) x).run s.1).run s.2

/-- A computation of the game with a state `D`, in the quiet run: its state `D` with the run's. -/
noncomputable def qFlat {D α : Type} (x : StateT D (OracleComp LSpec) α) :
    StateT (D × QState) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (qRun (x.run s.1)).run s.2

/-- **The environment of the prover's moves in the IOP view, in the quiet run**: `driveLazy`, a
commitment showing nothing, and a stopped run answering a query by the opening `(0, [])`. -/
noncomputable def qEnv (fuel : Nat) {A : Type} :
    (q : Move Unit) → StateT (LazyDriver A × QState) ProbComp q.Answer
  | .send x => qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.send x))
  | .sample => qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .sample)
  | .grind => qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .grind)
  | .commit _ => qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.commit fun _ ↦ []))
  | .query => qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .query)
  | .rows opened => qFlat (driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.rows opened))

/-! ## The engine's form -/

/-- **What an opening starts from**: the distinguisher's valid shape and words, the commitment,
the claim, the lazy tree of level `0`, the recomputed out-of-domain points, the seed, and the
distinguisher's decision. -/
structure Opening where
  shape : Shape
  valid : shape.Valid
  words : Vector K (2 ^ shape.n)
  commitment : Commitment
  claim : PcsClaim shape.n
  firstLevels : Array (Array Digest256)
  oodPoints : List E × List E
  seed : KeccakState
  decide : Option Proof → Rpm.Comp Bool

/-- **The Merkle-lazy game before the prover's coins**: the distinguisher's choice, the lazy tree
of level `0`, the commitment, the distinguisher's point, the out-of-domain points recomputed and
the seed. None at an invalid shape. -/
def preGame (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp LSpec (Option Opening) := do
  let choice ← lazyOps.lift distinguisher
  if h : choice.shape.Valid then
    let firstLevels ← plantFirst lazyOps choice.shape
    let root := firstRoot choice.shape firstLevels
    let oodPoints ← oodPointsWith lazyOps.perm choice.shape root
    let table := choice.words.toList.map ofK
    let commitment : Commitment :=
      ⟨root, (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2)⟩
    let (point, decide) ← lazyOps.lift (choice.choosePoint commitment)
    let claim : PcsClaim choice.shape.n := ⟨point, multilinearEval table point.toList⟩
    let oodPoints' ← oodPointsWith lazyOps.perm choice.shape commitment.root
    let seed ← claimSeedWith lazyOps.perm choice.shape commitment claim
    pure (some ⟨choice.shape, h, choice.words, commitment, claim, firstLevels, oodPoints', seed,
      decide⟩)
  else
    pure none

/-- The state of the environment in an opening: the driver's and the quiet run's. -/
abbrev EnvState : Type := LazyDriver (List (List E)) × QState

/-- The leaves that a step of the environment plants: at a commitment that the driver takes, at
the height the verifier's program asks, the leaves of matrix `trees.length` among the matrices
`wordsOf` gives for the history with the commitment. -/
def stepPlanted (wordsOf : History → List Word) : Move Unit → LazyDriver (List (List E)) →
    List (List Bytes)
  | .commit _, d => match d.stopped, d.awaiting, d.program with
    | false, false, .commit height _ _ _ =>
      [leafContents height
        ((wordsOf (d.heard ++ [⟨.commit (), ()⟩])).getD d.trees.length fun _ ↦ [])]
    | _, _, _ => []
  | _, _ => []

/-- **The leaves planted along a trace** from a state, in order (`stepPlanted`). -/
def plantedAlong (wordsOf : History → List Word) :
    EnvState → Trace (Move Unit) Move.Answer EnvState → List (List Bytes)
  | _, [] => []
  | s, x :: T => stepPlanted wordsOf x.1 s.1 ++ plantedAlong wordsOf x.2.2 T

section Engine

variable (o : Opening) (first : Level) (rest : List Level)

/-- The three claims of an opening. -/
def Opening.claims : List (List E × E) := inputClaims o.commitment o.claim o.oodPoints

/-- The matrices the honest prover commits on the coins `coins` against the answers of a
history. -/
def Opening.wordsOf (coins : LaneRandomness K × List SwitchRandomness) (history : History) :
    List Word :=
  wordsAlong (first :: rest) o.claims history (coinsInput o.words coins)

/-- The environment's first state in an opening, from a state of the quiet run. -/
def Opening.start (s : QState) : EnvState :=
  (startDriver o.shape (first :: rest) first o.commitment o.claim o.firstLevels o.oodPoints
    o.seed, s)

/-- **The prover's moves in the engine's form**: the prover's coins, and the trace of its strategy
in the environment `qEnv`. -/
noncomputable def enginePair (s : QState) :
    ProbComp ((LaneRandomness K × List SwitchRandomness) ×
      (Trace (Move Unit) Move.Answer EnvState × Unit)) := do
  let coins ← (proverCoins o.shape).toProbComp
  let y ← (iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
    coins).runTrace (qEnv proverFuel) (o.start first rest s)
  pure (coins, y)

/-- **The end of an opening in the quiet run**, after the trace `y` of the prover's moves: the
verifier's run and the distinguisher's decision, with the last state. -/
noncomputable def engineEnd (s : QState) (y : Trace (Move Unit) Move.Answer EnvState × Unit) :
    ProbComp (Bool × QState) :=
  (qRun (proveEnd o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.seed
      (Trace.finalState (o.start first rest s) y.1).1 >>= fun proof ↦
        lazyOps.lift (o.decide proof))).run (Trace.finalState (o.start first rest s) y.1).2

/-- **The opening and the decision in the engine's form**: the prover's moves (`enginePair`),
then the end of the opening (`engineEnd`). -/
noncomputable def engineTriple (s : QState) :
    ProbComp ((LaneRandomness K × List SwitchRandomness) ×
      (Trace (Move Unit) Move.Answer EnvState × Unit) × (Bool × QState)) := do
  let cy ← enginePair o first rest s
  let z ← engineEnd o first rest s cy.2
  pure (cy.1, cy.2, z)

/-- **The log and the planted trees of a run in the engine's form**: the last log, and the leaves
of the oracle of level `0` then those planted along the trace. -/
def engineOut (s : QState)
    (t : (LaneRandomness K × List SwitchRandomness) ×
      (Trace (Move Unit) Move.Answer EnvState × Unit) × (Bool × QState)) :
    List LazyEvent × List (List Bytes) :=
  (t.2.2.2.2.2,
    leafContents first.logDomain (encodeFirst first (levelLanes first o.words.toArray t.1.1)) ::
      plantedAlong (o.wordsOf first rest t.1) (o.start first rest s) t.2.1.1)

end Engine

/-- **The Merkle-lazy world in the engine's form**: the game before the prover's coins in the
quiet run, then the opening and the decision (`engineTriple`); the log and the planted trees. -/
noncomputable def engineWorld (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp (List LazyEvent × List (List Bytes)) := do
  let pre ← (qRun (preGame distinguisher)).run (Common.SimState.init Common.KState.zero, (∅, []))
  match pre.1 with
  | none => pure (pre.2.2.2, [])
  | some o =>
    match ladder o.shape.n o.shape.logInvRate with
    | some (first :: rest) => engineOut o first rest pre.2 <$> engineTriple o first rest pre.2
    | _ => pure (pre.2.2.2, [])

/-- **The logged world queries `H` at most `Q + 2^34` times**, for a distinguisher of at most `Q`
calls of `π` and `π⁻¹`: the indifferentiability simulator queries `H` at most once a call, and
the honest side makes at most `2^34` calls of `H` and of `π`. -/
theorem loggedLate_hashed_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    ∀ r ∈ support (loggedLate distinguisher), (hashedOf r.2).length ≤ Q + 2 ^ 34 := by
  intro r hr
  simp only [loggedLate, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map,
    Set.mem_image] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  have h := hashedCount_le_of_cost _ _ (lazyGame_hashCost true realPick distinguisher Q hD) _ _ z
    hz
  rw [hashedOf_length]
  simpa [hashedCount] using h

/-! ## The hits of a run -/

/-- The queries of `H` that a step from the log `log` to the log `log'` adds, among the first `N`
of the run. -/
def freshHashed (N : Nat) (log log' : List LazyEvent) : List Bytes :=
  ((hashedOf log').take N).drop (hashedOf log).length

/-- A step adds at most `N` of the first `N` queries of `H`. -/
theorem freshHashed_length_le (N : Nat) (log log' : List LazyEvent) :
    (freshHashed N log log').length ≤ N := by
  simp only [freshHashed, List.length_drop, List.length_take]
  omega

/-- A count of leaves times `leafBound`. -/
theorem natCast_mul_leafBound (k : Nat) :
    (k : ℝ≥0∞) * leafBound = ENNReal.ofReal ((k : ℝ) / 2 ^ 832) := by
  rw [leafBound, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    mul_one_div]

/-- The leaves of the matrices from matrix `k` on. -/
def tailSize (levels : List Level) (k : Nat) : Nat :=
  ((levels.drop k).map fun level ↦ 2 ^ level.logDomain).sum

theorem tailSize_eq (levels : List Level) (k : Nat) :
    tailSize levels k = domainOf levels k + tailSize levels (k + 1) := by
  rcases hk : levels[k]? with _ | level
  · have hlen : levels.length ≤ k := List.getElem?_eq_none_iff.mp hk
    simp [tailSize, domainOf, hk, List.drop_eq_nil_of_le hlen,
      List.drop_eq_nil_of_le (Nat.le_succ_of_le hlen)]
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    rw [tailSize, List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
    simp only [domainOf, hk, tailSize]

/-- The first matrix that is not yet new after a history: matrix `0` before any move, and the
matrix after those committed. -/
def startIdx (history : History) : Nat :=
  if history.isEmpty then 0 else commitsOf history + 1

/-- The commitments of a history with one more move. -/
theorem commitsOf_concat (history : History) (q : Move Unit) (r : q.Answer) :
    commitsOf (history ++ [⟨q, r⟩]) = commitsOf history +
      match q with
      | .commit _ => 1
      | _ => 0 := by
  cases q <;> simp [commitsOf, List.filter_append]

/-- **The matrices new at a move and those not yet new after it** are those not yet new before
it. -/
theorem newSize_add_tailSize (levels : List Level) (history : History) (q : Move Unit)
    (r : q.Answer) :
    newSize levels history q + tailSize levels (startIdx (history ++ [⟨q, r⟩])) =
      tailSize levels (startIdx history) := by
  have h0 : tailSize levels 0 = domainOf levels 0 + tailSize levels 1 := tailSize_eq levels 0
  have h1 : tailSize levels 1 = domainOf levels 1 + tailSize levels 2 := tailSize_eq levels 1
  have hc : tailSize levels (commitsOf history + 1) =
      domainOf levels (commitsOf history + 1) + tailSize levels (commitsOf history + 2) :=
    tailSize_eq levels (commitsOf history + 1)
  have hstart : startIdx (history ++ [⟨q, r⟩]) = commitsOf (history ++ [⟨q, r⟩]) + 1 := by
    simp [startIdx]
  rw [hstart, commitsOf_concat]
  rcases history with _ | ⟨x, history⟩
  · have hc0 : commitsOf ([] : History) = 0 := rfl
    cases q <;> simp [newSize, newAt, startIdx, hc0] <;> omega
  · have hs : startIdx (x :: history) = commitsOf (x :: history) + 1 := by simp [startIdx]
    rw [hs]
    cases q <;> simp [newSize, newAt, Nat.add_assoc]
    omega

/-- The logged oracles write the log at its end. -/
theorem oracle_log_append {α : Type} (Y : OracleComp LeanVM.RpmVcv.HFSpec α)
    (s : RomCache × List LazyEvent) :
    ∀ z ∈ support ((simulateQ loggedBase.oracle Y).run s), ∃ e, z.2.2 = s.2 ++ e := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp at hz
    subst hz
    exact ⟨[], by simp⟩
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    simp only [loggedBase, StateT.run_mk, support_map, Set.mem_image] at hp
    obtain ⟨r, -, rfl⟩ := hp
    obtain ⟨e, he⟩ := ih _ _ z hz
    exact ⟨hashedEvent t ++ e, by rw [he, List.append_assoc]⟩

/-- A query of the Merkle-lazy game writes the log of the quiet run at its end. -/
theorem quiet_step_log_append (t : LSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((lazyImpl quietBase t).run σ).run s), ∃ e, z.2.2 = s.2 ++ e := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · intro z hz
    have h : (lazyImpl quietBase (.inl t)).run σ = simulateQ loggedBase.oracle
        ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run σ) := rfl
    rw [h] at hz
    exact oracle_log_append _ s z hz
  · intro z hz
    simp only [lazyImpl, quietBase, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[.opened data], rfl⟩
  · intro z hz
    simp [lazyImpl, quietBase] at hz
    subst hz
    exact ⟨[], by simp⟩

/-- **The quiet run writes its log at its end**, and never reads it. -/
theorem quiet_log_append {α : Type} (X : OracleComp LSpec α) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((simulateQ (lazyImpl quietBase) X).run σ).run s), ∃ e, z.2.2 = s.2 ++ e := by
  induction X using OracleComp.inductionOn generalizing σ s with
  | pure a =>
    intro z hz
    simp at hz
    subst hz
    exact ⟨[], by simp⟩
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    obtain ⟨e₁, h₁⟩ := quiet_step_log_append t σ s p hp
    obtain ⟨e₂, h₂⟩ := ih p.1.1 p.1.2 p.2 z hz
    exact ⟨e₁ ++ e₂, by rw [h₂, h₁, List.append_assoc]⟩

/-- A computation of the game with a state, in the quiet run, writes the log at its end. -/
theorem qFlat_log_append {D α : Type} (x : StateT D (OracleComp LSpec) α) (s : D × QState) :
    ∀ z ∈ support ((qFlat x).run s), ∃ e, z.2.2.2.2 = s.2.2.2 ++ e := by
  intro z hz
  simp only [qFlat, qRun, StateT.run, support_map, Set.mem_image, Functor.map_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact quiet_log_append _ _ _ r hr

/-- **A step of the environment writes the log at its end.** -/
theorem qEnv_log_append (fuel : Nat) {A : Type} (q : Move Unit) (s : LazyDriver A × QState) :
    ∀ z ∈ support ((qEnv fuel q).run s), ∃ e, z.2.2.2.2 = s.2.2.2 ++ e := by
  intro z hz
  cases q <;> exact qFlat_log_append _ s z hz

/-- **A step of the environment only adds to the queries of `H` of the log.** -/
theorem qEnv_hashed_mono (fuel : Nat) {A : Type} (q : Move Unit) (s : LazyDriver A × QState) :
    ∀ z ∈ support ((qEnv fuel q).run s),
      (hashedOf s.2.2.2).length ≤ (hashedOf z.2.2.2.2).length := by
  intro z hz
  obtain ⟨e, he⟩ := qEnv_log_append fuel q s z hz
  rw [he, hashedOf_append, List.length_append]
  exact Nat.le_add_right _ _

section EngineHits

variable (o : Opening) (first : Level) (rest : List Level) (N : Nat)

/-- **A step of the run hits**: a query of `H` of the step, among the first `N`, hits an unopened
leaf (`GuessHit`), or a matrix new at the step hits one of the first `N` queries of `H` before
the step, itself, or an earlier matrix (`NewHit`). -/
def StepHit (coins : LaneRandomness K × List SwitchRandomness) (history : History)
    (q : Move Unit) (s : EnvState) (_ : q.Answer) (s' : EnvState) : Prop :=
  GuessHit (first :: rest) o.claims (coinsInput o.words coins) history
      (freshHashed N s.2.2.2 s'.2.2.2) ∨
    NewHit (first :: rest) o.claims (coinsInput o.words coins) history q
      ((hashedOf s.2.2.2).take N)

/-- **The end of the run hits**: a query of `H` after the prover's moves, among the first `N`,
hits a leaf that the whole history does not open. -/
def EndHit (s : QState) (coins : LaneRandomness K × List SwitchRandomness)
    (y : Trace (Move Unit) Move.Answer EnvState × Unit) (z : Bool × QState) : Prop :=
  GuessHit (first :: rest) o.claims (coinsInput o.words coins) (Trace.transcript y.1)
    (freshHashed N (Trace.finalState (o.start first rest s) y.1).2.2.2 z.2.2.2)

/-- **A step of the run hits with probability at most `2^31 (2 N + 2^31) / 2^832`**: the engine's
potential (`prEvent_any_le_potential`) with `row_unpredictable_reaches` at each guess and leaf,
`2^31` leaves in all. -/
theorem stepHit_le (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest))
    (s : QState) :
    Pr{let cy ← enginePair o first rest s}[
        Trace.Any (StepHit o first rest N cy.1) (o.start first rest s) cy.2.1] ≤
      ENNReal.ofReal (2 ^ 31 * (2 * N + 2 ^ 31) / 2 ^ 832) := by
  have hvalid := o.valid
  have hw : ∀ (τ : History) (q : Move Unit) (s₁ : EnvState) (r : q.Answer) (s₂ : EnvState),
      Pr{let c ← (proverCoins o.shape).toProbComp}[
          (iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
            c).Reaches τ q ∧ StepHit o first rest N c τ q s₁ r s₂] ≤
        ((newSize (first :: rest) τ q * (N + 2 ^ 31) +
            (freshHashed N s₁.2.2.2 s₂.2.2.2).length * 2 ^ 31 : Nat) : ℝ≥0∞) * leafBound *
          Pr{let c ← (proverCoins o.shape).toProbComp}[
            (iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
              c).Reaches τ q] := by
    intro τ q s₁ r s₂
    have hR : ∀ c c' : LaneRandomness K × List SwitchRandomness,
        (coinsInput o.words c).WellFormed (first :: rest) →
        (coinsInput o.words c').WellFormed (first :: rest) →
        iopMessages (first :: rest) o.claims (answersOf τ) (coinsInput o.words c) =
          iopMessages (first :: rest) o.claims (answersOf τ) (coinsInput o.words c') →
        ((iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
            c).Reaches τ q ↔
          (iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
            c').Reaches τ q) :=
      fun _ _ hc hc' hm ↦ reaches_iff_of_messages first rest _ hc hc' τ hm q
    have hA := guessHit_le hvalid hlevels o.claims o.words τ _ hR
      (freshHashed N s₁.2.2.2 s₂.2.2.2)
    have hB := newHit_le hvalid hlevels o.claims o.words τ _ hR q ((hashedOf s₁.2.2.2).take N)
    refine le_trans (prEvent_mono _ _ (fun c ↦
        ((iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
            c).Reaches τ q ∧
          GuessHit (first :: rest) o.claims (coinsInput o.words c) τ
            (freshHashed N s₁.2.2.2 s₂.2.2.2)) ∨
        ((iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints o.words
            c).Reaches τ q ∧
          NewHit (first :: rest) o.claims (coinsInput o.words c) τ q
            ((hashedOf s₁.2.2.2).take N))) fun c hc ↦ ?_) ?_
    · rcases hc.2 with h | h
      · exact .inl ⟨hc.1, h⟩
      · exact .inr ⟨hc.1, h⟩
    · refine (prEvent_or_le _ _ _).trans ((add_le_add hA hB).trans ?_)
      rw [← add_mul, ← add_mul]
      refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
      have hlen : ((hashedOf s₁.2.2.2).take N).length ≤ N := by
        rw [List.length_take]
        exact Nat.min_le_left _ _
      have := Nat.mul_le_mul_left (newSize (first :: rest) τ q) (Nat.add_le_add_right hlen (2 ^ 31))
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr ?_
      rw [Nat.add_comm]
      exact Nat.add_le_add_right this _
  have h := Common.Interactive.prEvent_any_le_potential (proverCoins o.shape).toProbComp
    (fun coins ↦ iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints
      o.words coins)
    (qEnv proverFuel) (StepHit o first rest N)
    (fun τ q s₁ _ s₂ ↦ ((newSize (first :: rest) τ q * (N + 2 ^ 31) +
      (freshHashed N s₁.2.2.2 s₂.2.2.2).length * 2 ^ 31 : Nat) : ℝ≥0∞) * leafBound)
    (fun τ s₁ ↦ ((tailSize (first :: rest) (startIdx τ) * (N + 2 ^ 31) +
      (N - min N (hashedOf s₁.2.2.2).length) * 2 ^ 31 : Nat) : ℝ≥0∞) * leafBound)
    hw (fun τ q s₁ z hz ↦ ?_) (o.start first rest s)
  · refine le_trans (le_of_eq ?_) (h.trans ?_)
    · simp only [enginePair, map_bind, bind_pure_comp, Functor.map_map]
    · have hT : tailSize (first :: rest) (startIdx []) ≤ 2 ^ 31 := by
        obtain ⟨levels', hl', hf⟩ := ladder_facts hvalid
        obtain rfl := Option.some.inj (hlevels.symm.trans hl')
        simpa [tailSize, startIdx] using hf.sum_domain_le
      have hu : N - min N (hashedOf (o.start first rest s).2.2.2).length ≤ N := Nat.sub_le _ _
      have h1 := Nat.mul_le_mul_right (N + 2 ^ 31) hT
      have h2 := Nat.mul_le_mul_right (2 ^ 31) hu
      have hnat : tailSize (first :: rest) (startIdx []) * (N + 2 ^ 31) +
          (N - min N (hashedOf (o.start first rest s).2.2.2).length) * 2 ^ 31 ≤
            2 ^ 31 * (2 * N + 2 ^ 31) := by nlinarith
      refine le_trans (mul_le_mul' (Nat.cast_le.mpr hnat) le_rfl) (le_of_eq ?_)
      rw [natCast_mul_leafBound]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  · rw [← add_mul]
    refine mul_le_mul' ?_ le_rfl
    have hT := newSize_add_tailSize (first :: rest) τ q z.1
    have hmono := qEnv_hashed_mono proverFuel q s₁ z hz
    have hfresh : (freshHashed N s₁.2.2.2 z.2.2.2.2).length +
        (N - min N (hashedOf z.2.2.2.2).length) ≤ N - min N (hashedOf s₁.2.2.2).length := by
      simp only [freshHashed, List.length_drop, List.length_take]
      omega
    have h2 := Nat.mul_le_mul_right (2 ^ 31) hfresh
    have hnat : newSize (first :: rest) τ q * (N + 2 ^ 31) +
        (freshHashed N s₁.2.2.2 z.2.2.2.2).length * 2 ^ 31 +
          (tailSize (first :: rest) (startIdx (τ ++ [⟨q, z.1⟩])) * (N + 2 ^ 31) +
            (N - min N (hashedOf z.2.2.2.2).length) * 2 ^ 31) ≤
        tailSize (first :: rest) (startIdx τ) * (N + 2 ^ 31) +
          (N - min N (hashedOf s₁.2.2.2).length) * 2 ^ 31 := by
      rw [← hT]
      nlinarith
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hnat

/-- **The end of the run hits with probability at most `N 2^31 / 2^832`**
(`secret_unpredictable_end` with `row_unpredictable_follows`). -/
theorem endHit_le (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest))
    (s : QState) :
    Pr{let t ← engineTriple o first rest s}[EndHit o first rest N s t.1 t.2.1 t.2.2] ≤
      ENNReal.ofReal (N * 2 ^ 31 / 2 ^ 832) := by
  have h := Common.Interactive.secret_unpredictable_end (proverCoins o.shape).toProbComp
    (fun coins ↦ iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints
      o.words coins)
    (qEnv proverFuel) (engineEnd o first rest s) (EndHit o first rest N s)
    (((N * 2 ^ 31 : Nat) : ℝ≥0∞) * leafBound) (fun y z _ ↦ ?_) (o.start first rest s)
  · refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · simp only [engineTriple, enginePair, bind_assoc, map_bind, bind_pure_comp,
        Functor.map_map, bind_map_left]
    · rw [natCast_mul_leafBound]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_trans (guessHit_le o.valid hlevels o.claims o.words (Trace.transcript y.1)
      (fun c ↦ (iopStrategy o.shape (first :: rest) first o.commitment o.claim o.oodPoints
        o.words c).Follows (Trace.transcript y.1) y.2)
      (fun _ _ hc hc' hm ↦ follows_iff_of_messages first rest _ hc hc' _ hm) _) ?_
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    exact_mod_cast Nat.mul_le_mul_right _ (freshHashed_length_le N _ _)

end EngineHits

/-- The two bounds on the hits, at `N = Q + 2^34`, are within `lazyError Q`. -/
theorem hit_bound_le (Q : Nat) :
    ENNReal.ofReal (2 ^ 31 * (2 * ((Q + 2 ^ 34 : Nat) : ℝ) + 2 ^ 31) / 2 ^ 832) +
        ENNReal.ofReal (((Q + 2 ^ 34 : Nat) : ℝ) * 2 ^ 31 / 2 ^ 832) ≤
      ENNReal.ofReal (lazyError Q) := by
  have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have e : ((lazyError Q : ℚ) : ℝ) = ((Q : ℝ) + 2 ^ 34) / 2 ^ 796 := by
    simp only [lazyError]
    push_cast
    rfl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), e]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨c, hc, hcpos⟩ : ∃ c : ℝ, c = 2 ^ 796 ∧ 0 < c := ⟨_, rfl, by positivity⟩
  have h832 : (2 : ℝ) ^ 832 = c * 2 ^ 36 := by rw [hc, ← pow_add]
  rw [h832, ← hc, ← add_div, div_le_div_iff₀ (by positivity) hcpos]
  have hQc : 0 ≤ (Q : ℝ) * c := mul_nonneg hQ hcpos.le
  have e1 : (2 ^ 31 * (2 * ((Q : ℝ) + 2 ^ 34) + 2 ^ 31) + ((Q : ℝ) + 2 ^ 34) * 2 ^ 31) * c =
      (2 ^ 32 + 2 ^ 31) * ((Q : ℝ) * c) + (2 ^ 66 + 2 ^ 62 + 2 ^ 65) * c := by ring
  have e2 : ((Q : ℝ) + 2 ^ 34) * (c * 2 ^ 36) = 2 ^ 36 * ((Q : ℝ) * c) + 2 ^ 70 * c := by ring
  rw [e1, e2]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hQc)
    (mul_le_mul_of_nonneg_right (by norm_num) hcpos.le)

end LeanPcs.Zk

end
