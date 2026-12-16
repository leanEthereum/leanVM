module

public import LeanVM.Pcs.Zk.Iop
import LeanVM.Protocol.Compile.Prog
import LeanVM.Prover.Mle

/-!
# The honest prover's transcript is additive in its inputs

Against fixed answers, every message of leanPCS's honest prover is a sum of products of weights,
which the answers alone fix, with the prover's data: the words and the coins. So the transcript of
a sum of inputs is the sum of the transcripts (`iopTranscript_add`).

* **The steps of the program against fixed answers**, each message as a formula:
  `iopRun_sumcheckRounds`, `iopRun_codeSwitch`, `iopRun_baseCase`, with the levels chained by
  `iopRun_whirLevels_last` and `iopRun_whirLevels_cons`, and the opened rows by `extRow_encodeNext`
  and `encodeFirst_apply`.
* **The weights do not depend on the data**: `foldTables_fst`.
* **Additivity**: `iopRun_sum` relates the runs on `a + b`, `a` and `b` message by message
  (`RunSum`), from which `iopTranscript_add` and `iopMessages_shape` follow.
-/

@[expose] public section

namespace LeanVM.Prover.Script

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanPcs

variable {α β : Type}

/-! ## The moves of a script against fixed answers -/

/-- A script that returns sends nothing. -/
@[simp] theorem iopRun_pure (a : α) (s : RunState) : (pure a : Script α).iopRun s = (a, s) := rfl

/-- **Sequencing**: the second script runs from the state the first leaves. -/
theorem iopRun_bind' (S : Script α) (f : α → Script β) (s : RunState) :
    (S.bind f).iopRun s = (f (S.iopRun s).1).iopRun (S.iopRun s).2 := by
  induction S generalizing s with
  | ret a => rfl
  | send x k ih => exact ih _
  | sample k ih => exact ih _ _
  | grind k ih => exact ih _
  | commit w k ih => exact ih _
  | query k ih => exact ih _ _

/-- **Sequencing** in the monad's notation. -/
theorem iopRun_bind (S : Script α) (f : α → Script β) (s : RunState) :
    (S >>= f).iopRun s = (f (S.iopRun s).1).iopRun (S.iopRun s).2 :=
  iopRun_bind' S f s

/-- A script whose value is dropped runs as itself. -/
theorem iopRun_discard (S : Script α) (s : RunState) :
    (discard S).iopRun s = ((), (S.iopRun s).2) :=
  iopRun_bind' S _ s

/-- `sendE` adds its scalar to the messages. -/
theorem iopRun_sendE (x : E) (s : RunState) :
    (sendE x).iopRun s = ((), { s with messages := s.messages ++ [.scalar x] }) := rfl

/-- `sendList` adds its scalars to the messages, in order. -/
theorem iopRun_sendList (xs : List E) (s : RunState) :
    (sendList xs).iopRun s = ((), { s with messages := s.messages ++ xs.map .scalar }) := by
  induction xs generalizing s with
  | nil => simp [sendList, iopRun]
  | cons x xs ih => simp [sendList, iopRun, ih]

/-- `sampleE` receives the next challenge, zero if none is left. -/
theorem iopRun_sampleE (s : RunState) :
    sampleE.iopRun s = (s.challenges.headD 0, { s with challenges := s.challenges.tail }) := rfl

/-- `sampleN n` receives the next `n` challenges, zero where none is left. -/
theorem iopRun_sampleN (n : Nat) (s : RunState) :
    (sampleN n).iopRun s =
      (s.challenges.takeD n 0, { s with challenges := s.challenges.drop n }) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [sampleN, iopRun_bind, iopRun_sampleE, ih, iopRun_pure]
    cases hc : s.challenges <;> simp [List.takeD]

/-- A proof of work sends nothing and receives nothing. -/
theorem iopRun_grindBits (bits : Nat) (s : RunState) : (grindBits bits).iopRun s = ((), s) := by
  unfold grindBits
  split <;> rfl

/-- The loop of `sampleQueries`, followed by a program `f` on its positions. -/
private theorem iopRun_follow_sampleQueriesAux {γ : Type} [Inhabited γ] (depth : Nat) :
    ∀ (fuel remaining : Nat) (f : List Nat → VerifierProgram γ) (s : RunState),
      (follow (sampleQueriesAux depth fuel remaining >>= f)).iopRun s =
        (follow (f (queryPositionsAux depth fuel remaining s.challenges).1)).iopRun
          { s with challenges := (queryPositionsAux depth fuel remaining s.challenges).2 }
  | 0, _, _, _ => rfl
  | fuel + 1, remaining, f, s => by
    by_cases h : remaining = 0
    · simp only [sampleQueriesAux, queryPositionsAux, h, ↓reduceIte]
      rfl
    · simp only [sampleQueriesAux, queryPositionsAux, h, ↓reduceIte, bind_assoc, pure_bind]
      exact iopRun_follow_sampleQueriesAux depth fuel _ _ _

/-- `commitS` adds its matrix to the committed ones, and sends nothing. -/
theorem iopRun_commitS (word : Word) (s : RunState) :
    (commitS word).iopRun s = ((), { s with words := s.words ++ [word] }) := rfl

/-- `queryS` opens the rows of the next opening and adds them to the messages. -/
theorem iopRun_queryS (s : RunState) :
    queryS.iopRun s = (s.nextRows,
      { s with openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }) := rfl

/-- **The script that follows `sampleQueries`** derives the query positions from the challenges
(`queryPositions`), and sends nothing. -/
theorem iopRun_follow_sampleQueries (depth count : Nat) (s : RunState) :
    (follow (sampleQueries depth count)).iopRun s =
      ((queryPositions depth count s.challenges).1,
        { s with challenges := (queryPositions depth count s.challenges).2 }) := by
  have h := iopRun_follow_sampleQueriesAux depth count count pure s
  rwa [bind_pure] at h

end LeanVM.Prover.Script

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanPcs.Prover

/-! ## The steps of the program against fixed answers -/

/-- The stateful sumcheck of the fold rounds against fixed answers. -/
private theorem iopRun_sumcheckBy (k : Nat) : ∀ (tables : Array E × Array E) (s : RunState),
    (sumcheckBy prodRound prodFold (List.replicate k none) tables).iopRun s =
      ((s.challenges.takeD k 0, foldTables tables (s.challenges.takeD k 0)),
        { s with
          challenges := s.challenges.drop k
          messages := s.messages ++
            (roundCoefficients tables (s.challenges.takeD k 0)).map .scalar }) := by
  induction k with
  | zero => intro tables s; simp [sumcheckBy, foldTables, roundCoefficients, Script.iopRun]
  | succ k ih =>
    intro tables s
    simp only [List.replicate_succ, sumcheckBy, Script.iopRun_bind', Script.iopRun_sendList,
      Script.iopRun_sampleE, ih, Script.iopRun]
    cases hc : s.challenges <;>
      simp [List.takeD, foldTables, roundCoefficients, List.map_append]

/-- **`k` fold rounds against fixed answers**: the rounds send the coefficients
`roundCoefficients` at the next `k` challenges `α`, and leave the tables folded at them. -/
theorem iopRun_foldRoundsA (k : Nat) (w p : Array E) (s : RunState) :
    (foldRoundsA k w p).iopRun s =
      (foldTables (w, p) (s.challenges.takeD k 0),
        { s with
          challenges := s.challenges.drop k
          messages := s.messages ++
            (roundCoefficients (w, p) (s.challenges.takeD k 0)).map .scalar }) := by
  rw [foldRoundsA, Script.iopRun_bind', iopRun_sumcheckBy]
  rfl

/-- **Steps 1 to 3 against fixed answers.** The prover sends the mask sum `μ̃` (`maskSum`), then
the coefficients of the rounds on the weights `ε W_u + sl_U(u, m)` and the lanes (`roundTables`,
`roundCoefficients`), at the challenges `ε` and `α` of the stream (`roundChallenges`). It returns
the folded weight `W'` and the folded lane `F` (`foldTables`). -/
theorem iopRun_sumcheckRounds (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) (s : RunState) :
    (Prover.sumcheckRounds level lanes weightsOf).iopRun s =
      (foldTables
          (roundTables level lanes (weightsOf (roundChallenges level s.challenges).epsilon)
            (roundChallenges level s.challenges).epsilon)
          (roundChallenges level s.challenges).alphas,
        { s with
          challenges := (roundChallenges level s.challenges).rest
          messages := s.messages ++ .scalar (maskSum level lanes) ::
            (roundCoefficients
              (roundTables level lanes (weightsOf (roundChallenges level s.challenges).epsilon)
                (roundChallenges level s.challenges).epsilon)
              (roundChallenges level s.challenges).alphas).map .scalar }) := by
  simp only [Prover.sumcheckRounds, Script.iopRun_bind, Script.iopRun_sendE,
    Script.iopRun_sampleE, iopRun_foldRoundsA]
  rw [List.append_assoc s.messages]
  rfl

/-- **Step 4 against fixed answers.** The prover commits the oracle of the next level
(`encodeNext` of `switchLanes`), sends the out-of-domain value (`oodValue`) at the challenges
`oodPoint` and `β` of the stream (`switchChallenges`), and opens the rows of the next opening. It
returns the lanes of the next level and their weights, which the folded weight and the challenges
fix. -/
theorem iopRun_codeSwitch (level next : Level) (folded : Array E × Array E)
    (randomness : SwitchRandomness) (s : RunState) :
    (Prover.codeSwitch level next folded randomness).iopRun s =
      ((switchLanes next folded.2 randomness,
          laneWeights next (messageWeight level folded.1.toList
            (switchChallenges level s.challenges).oodPoint
            (switchChallenges level s.challenges).betas (switchChallenges level s.challenges).lam
            (switchChallenges level s.challenges).queries)),
        { words := s.words ++
            [encodeNext next (switchLanes next folded.2 randomness) randomness.baseCaseMask]
          challenges := (switchChallenges level s.challenges).rest
          openings := s.openings.tail
          messages := s.messages ++
            [.scalar (oodValue (switchChallenges level s.challenges).oodPoint
                (switchChallenges level s.challenges).betas folded.2 randomness.pad),
              .rows (RunState.nextRows { s with words := s.words ++
                [encodeNext next (switchLanes next folded.2 randomness)
                  randomness.baseCaseMask] })] }) := by
  obtain ⟨weight, foldedLane⟩ := folded
  simp only [Prover.codeSwitch, Script.iopRun_bind, Script.iopRun_commitS, Script.iopRun_sampleN,
    Script.iopRun_sendE, Script.iopRun_grindBits, Script.iopRun_follow_sampleQueries,
    Script.iopRun_sampleE, Script.iopRun_queryS, Script.iopRun_pure, List.drop_drop]
  rw [List.append_assoc s.messages]
  rfl

/-- **Step 5 against fixed answers.** The prover sends `μ* = ⟨W', g⟩`, the disclosed lane
`answer = g + γ* F` (`baseAnswer`) at the challenge `γ*` of the stream (`baseChallenges`), the
coefficients of the rounds on the main cells of `W'` and of `answer`, and opens the rows of the
next opening. -/
theorem iopRun_baseCase (level : Level) (folded : Array E × Array E) (g : List E)
    (s : RunState) :
    (Prover.baseCase level folded g).iopRun s =
      ((), { s with
        challenges := (baseChallenges level s.challenges).rest
        openings := s.openings.tail
        messages := s.messages ++ .scalar (dot folded.1.toList g) ::
          ((baseAnswer (baseChallenges level s.challenges).gammaStar g folded.2).map .scalar ++
            (roundCoefficients
              (folded.1.extract 0 (2 ^ level.mainVars),
                ((baseAnswer (baseChallenges level s.challenges).gammaStar g folded.2).take
                  (2 ^ level.mainVars)).toArray)
              (baseChallenges level s.challenges).tail).map .scalar ++
            [.rows s.nextRows]) }) := by
  obtain ⟨weight, foldedLane⟩ := folded
  simp only [Prover.baseCase, Script.iopRun_bind, Script.iopRun_sendE, Script.iopRun_sampleE,
    Script.iopRun_sendList, Script.iopRun_grindBits, Script.iopRun_follow_sampleQueries,
    iopRun_foldRoundsA, Script.iopRun_discard, Script.iopRun_queryS]
  simp [baseChallenges, baseAnswer, RunState.nextRows, List.append_assoc]

/-- The last level against fixed answers: the rounds, then the base case. -/
theorem iopRun_whirLevels_last (level : Level) (coins : List SwitchRandomness)
    (lanes : List (List E)) (g : List E) (weightsOf : E → List (List E)) (s : RunState) :
    (Prover.whirLevels [level] coins lanes g weightsOf).iopRun s =
      (Prover.baseCase level ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).1 g).iopRun
        ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).2 := by
  rw [Prover.whirLevels, Script.iopRun_bind]

/-- A level before the last against fixed answers: the rounds, the code switch, then the next
levels on the lanes and the weights the code switch returns. -/
theorem iopRun_whirLevels_cons (level next : Level) (rest : List Level)
    (randomness : SwitchRandomness) (coins : List SwitchRandomness) (lanes : List (List E))
    (g : List E) (weightsOf : E → List (List E)) (s : RunState) :
    (Prover.whirLevels (level :: next :: rest) (randomness :: coins) lanes g weightsOf).iopRun s =
      (Prover.whirLevels (next :: rest) coins
          ((Prover.codeSwitch level next ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).1
            randomness).iopRun ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).2).1.1
          randomness.baseCaseMask
          fun _ ↦ ((Prover.codeSwitch level next ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).1
            randomness).iopRun ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).2).1.2).iopRun
        ((Prover.codeSwitch level next ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).1
          randomness).iopRun ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).2).2 := by
  rw [Prover.whirLevels, Script.iopRun_bind, Script.iopRun_bind]

/-! ## The opened rows -/

/-- **An opened row of a later level**: the lanes' polynomials at the leaf, each the novel-basis
evaluation of the lane in the coefficient order, then that of the mask lane `g` if there is
one. -/
theorem extRow_encodeNext (level : Level) (lanes : List (List E)) (g : List E) {x : Nat}
    (hx : x < 2 ^ level.logDomain) :
    extRow (encodeNext level lanes g x) =
      (lanes ++ if g = [] then [] else [g]).map fun lane ↦
        novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x) := by
  sorry

/-- **An opened row of level `0`**: limb `0` of the lanes' polynomials at the leaf, each the
novel-basis evaluation of the lane in the coefficient order. -/
theorem encodeFirst_apply (level : Level) (lanes : List (List K)) {x : Nat}
    (hx : x < 2 ^ level.logDomain) :
    encodeFirst level lanes x =
      lanes.map fun lane ↦
        (novelEval (toCoefficientOrder level (lane.map ofK)) (subspaceAtLeaf level x)).c0 := by
  sorry

/-! ## The weights do not depend on the data -/

/-- **The folded weight does not depend on the lanes**: it is the weight table folded at the
challenges. -/
theorem foldTables_fst (w p : Array E) (alphas : List E) :
    (foldTables (w, p) alphas).1 = alphas.foldl (fun table alpha ↦ foldPairsA alpha table) w := by
  sorry

/-! ## Additivity -/

/-- Three lists of one length, related entry by entry. -/
inductive Forall₃ {A B C : Type} (R : A → B → C → Prop) : List A → List B → List C → Prop
  | nil : Forall₃ R [] [] []
  | cons {x : A} {a : B} {b : C} {l : List A} {la : List B} {lb : List C} :
    R x a b → Forall₃ R l la lb → Forall₃ R (x :: l) (a :: la) (b :: lb)

/-- **A list is the sum of two lists** of its length, entry by entry. -/
abbrev ListSum {A : Type} [Add A] : List A → List A → List A → Prop :=
  Forall₃ fun x a b ↦ x = a + b

/-- A matrix is the sum of two matrices, row by row. -/
def WordSum (w a b : Word) : Prop := ∀ x, ListSum (w x) (a x) (b x)

/-- A message is the sum of two messages of its shape. -/
def MessageSum : Message → Message → Message → Prop
  | .scalar x, .scalar a, .scalar b => x = a + b
  | .rows r, .rows a, .rows b => Forall₃ ListSum r a b
  | _, _, _ => False

/-- **A state of a run is the sum of two states**: the same answers left, and the matrices and
the messages summed. -/
structure RunSum (s a b : RunState) : Prop where
  words : Forall₃ WordSum s.words a.words b.words
  challenges_left : a.challenges = s.challenges
  challenges_right : b.challenges = s.challenges
  openings_left : a.openings = s.openings
  openings_right : b.openings = s.openings
  messages : Forall₃ MessageSum s.messages a.messages b.messages

/-- **The run on a sum of inputs is the sum of the runs**, message by message and matrix by
matrix, for inputs of the lengths of the levels. -/
theorem iopRun_sum {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) {a b : ProverInput n} (ha : a.WellFormed levels)
    (hb : b.WellFormed levels) :
    RunSum (iopRun levels claims answers (a + b)) (iopRun levels claims answers a)
      (iopRun levels claims answers b) := by
  sorry

/-- **The honest prover's transcript is additive**: against fixed answers, the transcript of a sum
of inputs of the lengths of the levels is the sum of their transcripts. -/
theorem iopTranscript_add {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) {a b : ProverInput n} (ha : a.WellFormed levels)
    (hb : b.WellFormed levels) :
    iopTranscript levels claims answers (a + b) =
      iopTranscript levels claims answers a + iopTranscript levels claims answers b := by
  sorry

/-- **The shapes of the honest prover's messages do not depend on the inputs**, for inputs of the
lengths of the levels. -/
theorem iopMessages_shape {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) {a b : ProverInput n} (ha : a.WellFormed levels)
    (hb : b.WellFormed levels) :
    (iopMessages levels claims answers a).map Message.shape =
      (iopMessages levels claims answers b).map Message.shape := by
  sorry

/-- **Messages of the same shapes and the same transcript are equal.** -/
theorem messages_eq_of_transcriptOf_eq {messages messages' : List Message}
    (hshape : messages.map Message.shape = messages'.map Message.shape)
    (h : transcriptOf messages = transcriptOf messages') : messages = messages' := by
  sorry

/-- **The honest prover's messages are its transcript**: two inputs of the lengths of the levels
with the same transcript send the same messages. -/
theorem iopMessages_eq_of_iopTranscript_eq {n : Nat} (levels : List Level)
    (claims : List (List E × E)) (answers : Answers) {a b : ProverInput n}
    (ha : a.WellFormed levels) (hb : b.WellFormed levels)
    (h : iopTranscript levels claims answers a = iopTranscript levels claims answers b) :
    iopMessages levels claims answers a = iopMessages levels claims answers b :=
  messages_eq_of_transcriptOf_eq (iopMessages_shape levels claims answers ha hb) h

end LeanPcs

end
