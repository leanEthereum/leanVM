module

public import Spec.Schemes.LeanPcsProver
public import Common.FieldLaws

/-!
# The IOP view of leanPCS's honest prover

The honest prover of leanPCS is the script `Prover.proveWhir`. This file runs a script against
answers fixed in advance (`Script.iopRun`): the challenges its samples receive and, for each of its
queries, the committed matrix and the positions that are opened. The messages of the run are the
scalars the script sends and the rows it opens. A commitment sends nothing.

* `ProverInput`: the words and the coins of the honest prover, with the componentwise sum, and
  the lengths the levels fix (`ProverInput.WellFormed`).
* `iopRun`, `iopMessages`, `iopTranscript`: the run of `proveWhir` on the prover's inputs against
  fixed answers (`Answers`), its messages, and the messages as a `Transcript`, a type with a
  componentwise sum in which a missing message is zero.
* `whirAnswers`: the answers of a stream of challenges, each opening at the positions the
  verifier's program derives from the challenges.
* `maskSum`, `roundTables`, `roundCoefficients`, `foldTables`, `oodValue`, `baseAnswer`, and the
  challenges of each step read off the stream (`roundChallenges`, `switchChallenges`,
  `baseChallenges`): the pieces of a level's messages. `Linear.lean` states each step of the
  program in them and proves that the transcript is additive in the inputs.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanPcs.Prover

/-! ## A script against fixed answers -/

/-- **A message of a script**: a scalar it sends, or the rows it opens at a query. -/
inductive Message where
  | scalar (value : E)
  | rows (opened : List (List K))

/-- **The answers a script receives**, fixed in advance: the challenges of its samples in order,
and for each of its queries in order the index of a committed matrix and the positions of the rows
to open. -/
structure Answers where
  challenges : List E
  openings : List (Nat × List Nat)

/-- **The state of a script's run against fixed answers**: the matrices committed so far, the
challenges and the openings not yet received, and the messages sent so far. -/
structure RunState where
  words : List Word
  challenges : List E
  openings : List (Nat × List Nat)
  messages : List Message

/-- The rows the next query opens: those of the matrix and at the positions of the next opening.
There are none if no opening is left, and a matrix not yet committed has empty rows. -/
def RunState.nextRows (s : RunState) : List (List K) :=
  (s.openings.headD (0, [])).2.map (s.words.getD (s.openings.headD (0, [])).1 fun _ ↦ [])

/-- **A script run against fixed answers** from a state. A scalar sent and the rows opened join the
messages, a sample receives the next challenge, zero if none is left, a proof of work passes, a
commitment adds its matrix, and a query receives the rows of the next opening
(`RunState.nextRows`). It returns the script's value and the last state. -/
def _root_.LeanVM.Prover.Script.iopRun {α : Type} : Script α → RunState → α × RunState
  | .ret a, s => (a, s)
  | .send x k, s => k.iopRun { s with messages := s.messages ++ [.scalar x] }
  | .sample k, s => (k (s.challenges.headD 0)).iopRun { s with challenges := s.challenges.tail }
  | .grind k, s => k.iopRun s
  | .commit word k, s => k.iopRun { s with words := s.words ++ [word] }
  | .query k, s =>
    (k s.nextRows).iopRun
      { s with openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }

/-! ## The transcript -/

/-- **A transcript**: entry `i` holds message `i` of a run, a scalar as itself beside zero rows,
and rows as zero beside word `c` of the row at the `q`-th position. An entry past the last message
is zero. The sum is entry by entry. -/
abbrev Transcript : Type := Nat → E × (Nat → Nat → K)

/-- The entry of a message in a transcript. -/
def Message.entry : Message → E × (Nat → Nat → K)
  | .scalar value => (value, 0)
  | .rows opened => (0, fun q c ↦ (opened.getD q []).getD c 0)

/-- The transcript of a list of messages. -/
def transcriptOf (messages : List Message) : Transcript :=
  fun i ↦ (messages[i]?.map Message.entry).getD 0

/-- **The shape of a message**: none for a scalar, the length of each row for rows. A list of
messages is its shapes and its transcript (`messages_eq_of_transcriptOf_eq`). -/
def Message.shape : Message → Option (List Nat)
  | .scalar _ => none
  | .rows opened => some (opened.map List.length)

/-! ## The prover's inputs -/

/-- The sum of two levels' coins, list by list and cell by cell. The two have the same lengths
when both are well formed (`LaneRandomness.WellFormed`). -/
instance {A : Type} [Add A] : Add (LaneRandomness A) :=
  ⟨fun a b ↦ ⟨List.zipWith (List.zipWith (· + ·)) a.seeds b.seeds,
    List.zipWith (List.zipWith (· + ·)) a.sigma b.sigma⟩⟩

/-- The sum of two code switches' coins, cell by cell. -/
instance : Add SwitchRandomness :=
  ⟨fun a b ↦ ⟨List.zipWith (· + ·) a.pad b.pad, a.nextRandomness + b.nextRandomness,
    List.zipWith (· + ·) a.baseCaseMask b.baseCaseMask⟩⟩

/-- **The coins of a level have its lengths**: `2^(ℓ_i)` seeds of `ω_i + 1` cells, and
`ℓ_i + 1` mask coefficients of `p_i` cells. -/
def _root_.LeanPcs.Prover.LaneRandomness.WellFormed {A : Type} (level : Level)
    (randomness : LaneRandomness A) : Prop :=
  randomness.seeds.length = 2 ^ level.fold ∧
    (∀ seed ∈ randomness.seeds, seed.length = level.seedLen) ∧
    randomness.sigma.length = level.fold + 1 ∧
    ∀ sigma ∈ randomness.sigma, sigma.length = level.maskLen

/-- **The coins of the code switch from `level` to `next` have its lengths**: `padLen` pad cells,
the coins of `next`, and a mask lane `g` of `next.laneLen` cells if `next` is the last level,
empty otherwise. -/
def _root_.LeanPcs.Prover.SwitchRandomness.WellFormed (level next : Level) (last : Bool)
    (randomness : SwitchRandomness) : Prop :=
  randomness.pad.length = level.padLen ∧ randomness.nextRandomness.WellFormed next ∧
    randomness.baseCaseMask.length = if last then next.laneLen else 0

/-- **The coins of the code switches of `levels` have their lengths**: one for each level before
the last, each well formed (`SwitchRandomness.WellFormed`). -/
def CoinsWellFormed : List Level → List SwitchRandomness → Prop
  | level :: next :: rest, randomness :: coins =>
    randomness.WellFormed level next rest.isEmpty ∧ CoinsWellFormed (next :: rest) coins
  | _ :: _ :: _, [] => False
  | _, _ :: _ => False
  | _, [] => True

/-- **The honest prover's inputs** on `2^n` words: the words, the coins of `commit` and the coins
of `prove`. -/
structure ProverInput (n : Nat) where
  words : Vector K (2 ^ n)
  randomness : LaneRandomness K
  coins : List SwitchRandomness

/-- The sum of two inputs: of the words, and of the coins cell by cell. -/
instance {n : Nat} : Add (ProverInput n) :=
  ⟨fun a b ↦ ⟨a.words + b.words, a.randomness + b.randomness,
    List.zipWith (· + ·) a.coins b.coins⟩⟩

/-- **An input has the lengths of `levels`**: the coins of `commit` those of the first level,
empty if there is no level, and the coins of `prove` those of the code switches. -/
def ProverInput.WellFormed {n : Nat} (levels : List Level) (input : ProverInput n) : Prop :=
  (match levels with
    | [] => input.randomness.seeds = [] ∧ input.randomness.sigma = []
    | first :: _ => input.randomness.WellFormed first) ∧
    CoinsWellFormed levels input.coins

/-! ## The honest prover against fixed answers -/

/-- **The run of the honest prover's program against fixed answers**: `proveWhir` on the lanes of
level `0`, with the oracle of level `0` as matrix `0`. The claims are those of `prove`, of which
the program reads the points only. -/
def iopRun {n : Nat} (levels : List Level) (claims : List (List E × E)) (answers : Answers)
    (input : ProverInput n) : RunState :=
  match levels with
  | [] => ⟨[], answers.challenges, answers.openings, []⟩
  | first :: _ =>
    let lanes := levelLanes first input.words.toArray input.randomness
    ((proveWhir levels lanes claims input.coins).iopRun
      ⟨[encodeFirst first lanes], answers.challenges, answers.openings, []⟩).2

/-- **The honest prover's messages against fixed answers**: for each level its mask sum and the
coefficients of its rounds, then at a code switch the out-of-domain value and the opened rows of
the level, and at the last level `μ*`, the disclosed lane `answer`, the coefficients of the last
rounds and the opened rows, which hold `P_g`. -/
def iopMessages {n : Nat} (levels : List Level) (claims : List (List E × E)) (answers : Answers)
    (input : ProverInput n) : List Message :=
  (iopRun levels claims answers input).messages

/-- **The honest prover's transcript against fixed answers**: its messages (`iopMessages`) in the
type with a sum. -/
def iopTranscript {n : Nat} (levels : List Level) (claims : List (List E × E)) (answers : Answers)
    (input : ProverInput n) : Transcript :=
  transcriptOf (iopMessages levels claims answers input)

/-! ## The pieces of a level's messages -/

/-- **The mask sum** `μ̃ = Σ_u ⟨sl_U(u, m), s_u⟩` of the lanes of a level, `s_u` the mask cells of
lane `u`. -/
def maskSum (level : Level) (lanes : List (List E)) : E :=
  sumE (lanes.zipIdx.map fun (lane, u) ↦
    dot (laneMaskWeight level u)
      ((lane.drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen))

/-- **The weights of the rounds of a level** at its `ε`: `ε W_u + sl_U(u, m)` on lane `u`, with
`sl_U(u, m)` zero outside the mask cells. -/
def roundWeights (level : Level) (weights : List (List E)) (epsilon : E) : List (List E) :=
  weights.zipIdx.map fun (weight, u) ↦
    List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
      (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
        List.replicate level.auxLen 0)

/-- **The tables of the rounds of a level** at its `ε`: the weights of the rounds and the lanes,
cell by cell (`cellMajor`). -/
def roundTables (level : Level) (lanes weights : List (List E)) (epsilon : E) :
    Array E × Array E :=
  (cellMajor (roundWeights level weights epsilon), cellMajor lanes)

/-- The weight table and the lane table after the fold rounds at `alphas`. -/
def foldTables (tables : Array E × Array E) (alphas : List E) : Array E × Array E :=
  alphas.foldl prodFold tables

/-- **The coefficients that the fold rounds at `alphas` send** from the weight table and the lane
table: for each round the constant and the quadratic coefficients of `prodRound` of the tables
folded so far. -/
def roundCoefficients : Array E × Array E → List E → List E
  | _, [] => []
  | tables, alpha :: alphas =>
    wire none (prodRound tables) ++ roundCoefficients (prodFold tables alpha) alphas

/-- The loop of `queryPositions`, as `sampleQueriesAux`. -/
def queryPositionsAux (depth : Nat) : Nat → Nat → List E → List Nat × List E
  | 0, _, challenges => ([], challenges)
  | fuel + 1, remaining, challenges =>
    if remaining = 0 then ([], challenges)
    else
      let bits := eToNat (challenges.headD 0)
      let n := min (192 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let rest := queryPositionsAux depth fuel (remaining - n) challenges.tail
      (chunk ++ rest.1, rest.2)

/-- **The query positions that `sampleQueries depth count` derives from the challenges**, and the
challenges it leaves. -/
def queryPositions (depth count : Nat) (challenges : List E) : List Nat × List E :=
  queryPositionsAux depth count count challenges

/-- The challenges of steps 1 to 3 of a level: `ε`, the fold challenges `α`, and the challenges
left. -/
structure RoundChallenges where
  epsilon : E
  alphas : List E
  rest : List E

/-- The challenges of steps 1 to 3 of a level, read off the stream. -/
def roundChallenges (level : Level) (challenges : List E) : RoundChallenges :=
  ⟨challenges.headD 0, challenges.tail.takeD level.fold 0, challenges.tail.drop level.fold⟩

/-- The challenges of a code switch: `oodPoint`, the pad weights `β`, the query positions, `λ`,
and the challenges left. -/
structure SwitchChallenges where
  oodPoint : List E
  betas : List E
  queries : List Nat
  lam : E
  rest : List E

/-- The challenges of the code switch of a level, read off the stream after its rounds. -/
def switchChallenges (level : Level) (challenges : List E) : SwitchChallenges :=
  let queries := queryPositions level.logDomain level.queries
    (challenges.drop (level.logLaneLen + level.padLen))
  ⟨challenges.takeD level.logLaneLen 0, (challenges.drop level.logLaneLen).takeD level.padLen 0,
    queries.1, queries.2.headD 0, queries.2.tail⟩

/-- The challenges of the base case: `γ*`, the query positions, the challenges of the last
rounds, and the challenges left. -/
structure BaseChallenges where
  gammaStar : E
  queries : List Nat
  tail : List E
  rest : List E

/-- The challenges of the base case of a level, read off the stream after its rounds. -/
def baseChallenges (level : Level) (challenges : List E) : BaseChallenges :=
  let queries := queryPositions level.logDomain level.queries challenges.tail
  ⟨challenges.headD 0, queries.1, queries.2.takeD level.mainVars 0,
    queries.2.drop level.mainVars⟩

/-- **The lanes of the next level at a code switch**, from the message `F`, then the pad, and the
coins of the next level. -/
def switchLanes (next : Level) (foldedLane : Array E) (randomness : SwitchRandomness) :
    List (List E) :=
  levelLanes next (foldedLane.toList ++ randomness.pad).toArray randomness.nextRandomness

/-- **The out-of-domain value of a code switch**, `Σ_e eq(oodPoint, e) F[e] + ⟨β, r_ood⟩`. -/
def oodValue (oodPoint betas : List E) (foldedLane : Array E) (pad : List E) : E :=
  dot (eqKernel oodPoint) foldedLane.toList + dot betas pad

/-- **The disclosed lane of the base case**, `answer = g + γ* F`. -/
def baseAnswer (gammaStar : E) (g : List E) (foldedLane : Array E) : List E :=
  List.zipWith (fun maskCell cell ↦ maskCell + gammaStar * cell) g foldedLane.toList

/-- **The openings of the verifier's program** on the levels from level `index`, read off the
challenges: level `i` is opened once, as matrix `i`, at the query positions of its code switch or
of its base case (`switchChallenges`, `baseChallenges`). -/
def whirOpenings : Nat → List Level → List E → List (Nat × List Nat)
  | _, [], _ => []
  | index, [level], challenges =>
    [(index, (baseChallenges level (roundChallenges level challenges).rest).queries)]
  | index, level :: next :: rest, challenges =>
    (index, (switchChallenges level (roundChallenges level challenges).rest).queries) ::
      whirOpenings (index + 1) (next :: rest)
        (switchChallenges level (roundChallenges level challenges).rest).rest

/-- **The answers of a stream of challenges** to the honest prover's program: the challenges, and
the openings of the verifier's program on them (`whirOpenings`). -/
def whirAnswers (levels : List Level) (challenges : List E) : Answers :=
  ⟨challenges, whirOpenings 0 levels challenges⟩

end LeanPcs

end
