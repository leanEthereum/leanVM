module

public import LeanVM.Pcs.Zk.Iop
import LeanVM.Protocol.Compile.Prog
import LeanVM.Prover.Mle
import Mathlib.Algebra.CharP.Two

/-!
# The honest prover's transcript is additive in its inputs

Against fixed answers, every message of leanPCS's honest prover is a sum of products of weights,
which the answers alone fix, with the prover's data: the words and the coins. So the transcript of
a sum of inputs is the sum of the transcripts (`iopTranscript_add`).

* **The steps of the program against fixed answers**, each message as a formula:
  `iopRun_sumcheckRounds`, `iopRun_codeSwitch`, `iopRun_baseCase`, with the levels chained by
  `iopRun_whirLevels_last` and `iopRun_whirLevels_cons`, and the opened rows by `extRow_encodeNext`
  and `encodeFirst_apply`.
* **The weights do not depend on the data**: `foldTables_fst`, and the weights that
  `iopRun_codeSwitch` returns. The program reads the claims' points only (`iopRun_congr_claims`).
* **Additivity**: `iopRun_sum` relates the runs on `a + b`, `a` and `b` message by message
  (`RunSum`), from which `iopTranscript_add` and `iopMessages_shape` follow. Each piece of a step
  has its own lemma (`maskSum_add`, `roundCoefficients_sum`, `foldTables_snd_sum`, `oodValue_add`,
  `encodeNext_sum`, `baseAnswer_sum`, ...), on sums of lists of one length (`ListSum`).
* **The inputs**: the sum of two inputs of the lengths of the levels has them
  (`ProverInput.WellFormed.add`), and adding one twice changes nothing (`ProverInput.add_cancel`).
* **The messages from the transcript**: `iopMessages_eq_of_iopTranscript_eq`,
  `iopTranscript_eq_zero_iff`, `iopMessages_add_of_iopTranscript_eq_zero`.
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
          fun _ ↦ ((Prover.codeSwitch level next
            ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).1 randomness).iopRun
              ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).2).1.2).iopRun
        ((Prover.codeSwitch level next ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).1
          randomness).iopRun ((Prover.sumcheckRounds level lanes weightsOf).iopRun s).2).2 := by
  rw [Prover.whirLevels, Script.iopRun_bind, Script.iopRun_bind]

/-- The honest prover's run against fixed answers on levels with a first: the levels on the lanes
of level `0` in `E`, with no mask lane and the weights of the claims, from the oracle of level
`0`. -/
theorem iopRun_cons {n : Nat} (first : Level) (rest : List Level) (claims : List (List E × E))
    (answers : Answers) (input : ProverInput n) :
    iopRun (first :: rest) claims answers input =
      ((Prover.whirLevels (first :: rest) input.coins
          ((levelLanes first input.words.toArray input.randomness).map (·.map ofK)) []
          (inputWeights first claims)).iopRun
        ⟨[encodeFirst first (levelLanes first input.words.toArray input.randomness)],
          answers.challenges, answers.openings, []⟩).2 := rfl

/-- **The claim weights depend on the claims' points only.** -/
theorem inputWeights_congr (level : Level) {claims claims' : List (List E × E)}
    (h : claims.map (·.1) = claims'.map (·.1)) :
    inputWeights level claims = inputWeights level claims' := by
  have h₁ : claims.length = claims'.length := by simpa using congrArg List.length h
  have h₂ : claims.map (fun claim ↦ eqKernel claim.1) =
      claims'.map (fun claim ↦ eqKernel claim.1) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map eqKernel) h
  funext epsilon
  simp only [inputWeights, h₁, h₂]

/-- **The honest prover's run depends on the claims' points only**, not on their values. -/
theorem iopRun_congr_claims {n : Nat} (levels : List Level) {claims claims' : List (List E × E)}
    (h : claims.map (·.1) = claims'.map (·.1)) (answers : Answers) (input : ProverInput n) :
    iopRun levels claims answers input = iopRun levels claims' answers input := by
  cases levels with
  | nil => rfl
  | cons first rest => rw [iopRun_cons, iopRun_cons, inputWeights_congr first h]

/-- The openings of the verifier's program at the last level: one, at the query positions of
the base case. -/
theorem whirOpenings_last (index : Nat) (level : Level) (challenges : List E) :
    whirOpenings index [level] challenges =
      [(index, (baseChallenges level (roundChallenges level challenges).rest).queries)] := rfl

/-- The openings of the verifier's program from a level before the last: one at the query
positions of its code switch, then those of the next levels on the challenges left. -/
theorem whirOpenings_cons (index : Nat) (level next : Level) (rest : List Level)
    (challenges : List E) :
    whirOpenings index (level :: next :: rest) challenges =
      (index, (switchChallenges level (roundChallenges level challenges).rest).queries) ::
        whirOpenings (index + 1) (next :: rest)
          (switchChallenges level (roundChallenges level challenges).rest).rest := rfl

/-! ## The opened rows -/

/-- A codeword at a leaf of the domain is the lane's polynomial there, the novel-basis evaluation
of the lane in the coefficient order. It is zero past the domain. -/
theorem getD_encode (level : Level) (lane : List E) (x : Nat) :
    (encode level lane).getD x 0 =
      if x < 2 ^ level.logDomain then
        novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x)
      else 0 := by
  unfold encode
  split <;> simp [Array.getD_eq_getD_getElem?, *]

/-- **An opened row of a later level**: the lanes' polynomials at the leaf, each the novel-basis
evaluation of the lane in the coefficient order, then that of the mask lane `g` if there is
one. -/
theorem extRow_encodeNext (level : Level) (lanes : List (List E)) (g : List E) {x : Nat}
    (hx : x < 2 ^ level.logDomain) :
    extRow (encodeNext level lanes g x) =
      (lanes ++ if g = [] then [] else [g]).map fun lane ↦
        novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x) := by
  simp only [encodeNext, encodeNext.leavesOf]
  generalize lanes ++ (if g = [] then [] else [g]) = all
  induction all with
  | nil => rfl
  | cons lane all ih =>
    simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, extRow, ih,
      getD_encode, hx, ↓reduceIte]

/-- **An opened row of level `0`**: limb `0` of the lanes' polynomials at the leaf, each the
novel-basis evaluation of the lane in the coefficient order. -/
theorem encodeFirst_apply (level : Level) (lanes : List (List K)) {x : Nat}
    (hx : x < 2 ^ level.logDomain) :
    encodeFirst level lanes x =
      lanes.map fun lane ↦
        (novelEval (toCoefficientOrder level (lane.map ofK)) (subspaceAtLeaf level x)).c0 := by
  simp only [encodeFirst, encodeFirst.leavesOf, List.map_map]
  refine List.map_congr_left fun lane _ ↦ ?_
  simp only [Function.comp_apply, getD_encode, hx, ↓reduceIte]

/-! ## The weights do not depend on the data -/

/-- **The folded weight does not depend on the lanes**: it is the weight table folded at the
challenges. -/
theorem foldTables_fst (w p : Array E) (alphas : List E) :
    (foldTables (w, p) alphas).1 = alphas.foldl (fun table alpha ↦ foldPairsA alpha table) w := by
  induction alphas generalizing w p with
  | nil => rfl
  | cons alpha alphas ih => exact ih _ _

/-! ## Lists related entry by entry -/

/-- Three lists of one length, related entry by entry. -/
inductive Forall₃ {A B C : Type} (R : A → B → C → Prop) : List A → List B → List C → Prop
  | nil : Forall₃ R [] [] []
  | cons {x : A} {a : B} {b : C} {l : List A} {la : List B} {lb : List C} :
    R x a b → Forall₃ R l la lb → Forall₃ R (x :: l) (a :: la) (b :: lb)

namespace Forall₃

variable {A B C A' B' C' : Type} {R : A → B → C → Prop} {l : List A} {la : List B}
  {lb : List C}

theorem length_left (h : Forall₃ R l la lb) : l.length = la.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem length_right (h : Forall₃ R l la lb) : la.length = lb.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem map {S : A' → B' → C' → Prop} {f : A → A'} {g : B → B'} {k : C → C'}
    (h : Forall₃ R l la lb) (hS : ∀ x a b, R x a b → S (f x) (g a) (k b)) :
    Forall₃ S (l.map f) (la.map g) (lb.map k) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hS _ _ _ hx) ih

/-- Three maps of one list are related if the three functions are, at each entry. -/
theorem of_map {X : Type} (xs : List X) {f : X → A} {g : X → B} {k : X → C}
    (h : ∀ x ∈ xs, R (f x) (g x) (k x)) : Forall₃ R (xs.map f) (xs.map g) (xs.map k) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

/-- A list is related to itself by a relation that holds on the diagonal. -/
theorem same {R : A → A → A → Prop} (l : List A) (h : ∀ x, R x x x) : Forall₃ R l l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x) ih

theorem append {m : List A} {ma : List B} {mb : List C} (h : Forall₃ R l la lb)
    (h' : Forall₃ R m ma mb) : Forall₃ R (l ++ m) (la ++ ma) (lb ++ mb) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx ih

theorem drop (h : Forall₃ R l la lb) (n : Nat) :
    Forall₃ R (l.drop n) (la.drop n) (lb.drop n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons hx h ih =>
    cases n with
    | zero => exact .cons hx h
    | succ n => exact ih n

theorem take (h : Forall₃ R l la lb) (n : Nat) :
    Forall₃ R (l.take n) (la.take n) (lb.take n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons hx h ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons hx (ih n)

theorem getD (h : Forall₃ R l la lb) (i : Nat) {d : A} {da : B} {db : C} (hd : R d da db) :
    R (l.getD i d) (la.getD i da) (lb.getD i db) := by
  induction h generalizing i with
  | nil => simpa using hd
  | cons hx _ ih =>
    cases i with
    | zero => simpa using hx
    | succ i => simpa using ih i

theorem headD (h : Forall₃ R l la lb) {d : A} {da : B} {db : C} (hd : R d da db) :
    R (l.headD d) (la.headD da) (lb.headD db) := by
  cases h <;> assumption

/-- Entry `i` of three related lists: missing in all, or related. -/
theorem getElem? (h : Forall₃ R l la lb) (i : Nat) :
    (l[i]? = none ∧ la[i]? = none ∧ lb[i]? = none) ∨
      ∃ x a b, l[i]? = some x ∧ la[i]? = some a ∧ lb[i]? = some b ∧ R x a b := by
  induction h generalizing i with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | cons hx _ ih =>
    cases i with
    | zero => exact .inr ⟨_, _, _, rfl, rfl, rfl, hx⟩
    | succ i => simpa using ih i

theorem zipWith {A₂ B₂ C₂ : Type} {R' : A₂ → B₂ → C₂ → Prop} {S : A' → B' → C' → Prop}
    {f : A → A₂ → A'} {g : B → B₂ → B'} {k : C → C₂ → C'} {m : List A₂} {ma : List B₂}
    {mb : List C₂} (h : Forall₃ R l la lb) (h' : Forall₃ R' m ma mb)
    (hS : ∀ x a b y c d, R x a b → R' y c d → S (f x y) (g a c) (k b d)) :
    Forall₃ S (List.zipWith f l m) (List.zipWith g la ma) (List.zipWith k lb mb) := by
  induction h generalizing m ma mb with
  | nil => simpa using .nil
  | cons hx _ ih =>
    cases h' with
    | nil => exact .nil
    | cons hy h' => exact .cons (hS _ _ _ _ _ _ hx hy) (ih h')

theorem flatMap {S : A' → B' → C' → Prop} {f : A → List A'} {g : B → List B'}
    {k : C → List C'} (h : Forall₃ R l la lb)
    (hS : ∀ x a b, R x a b → Forall₃ S (f x) (g a) (k b)) :
    Forall₃ S (l.flatMap f) (la.flatMap g) (lb.flatMap k) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => simpa only [List.flatMap_cons] using (hS _ _ _ hx).append ih

/-- Three `flatMap`s of one list are related if the three functions are, at each entry. -/
theorem of_flatMap {X : Type} (xs : List X) {f : X → List A} {g : X → List B}
    {k : X → List C} (h : ∀ x, Forall₃ R (f x) (g x) (k x)) :
    Forall₃ R (xs.flatMap f) (xs.flatMap g) (xs.flatMap k) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => simpa only [List.flatMap_cons] using (h x).append ih

/-- A property of the entries of the first of three related lists, from the relation. -/
theorem forall_left {P : A → Prop} (h : Forall₃ R l la lb)
    (hP : ∀ x a b, R x a b → a ∈ la → P x) : ∀ x ∈ l, P x := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hP _ _ _ hx (by simp)
    · exact ih (fun x a b hR ha ↦ hP x a b hR (by simp [ha])) y hy

/-- Three related lists, each entry with its index. -/
theorem zipIdx (h : Forall₃ R l la lb) (n : Nat) :
    Forall₃ (fun x a b ↦ R x.1 a.1 b.1 ∧ a.2 = x.2 ∧ b.2 = x.2) (l.zipIdx n) (la.zipIdx n)
      (lb.zipIdx n) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons hx _ ih => exact .cons ⟨hx, rfl, rfl⟩ (ih (n + 1))

end Forall₃

/-! ## Sums of lists and arrays -/

/-- **A list is the sum of two lists** of its length, entry by entry. -/
abbrev ListSum {A : Type} [Add A] : List A → List A → List A → Prop :=
  Forall₃ fun x a b ↦ x = a + b

/-- **An array is the sum of two arrays** of its size, entry by entry. -/
def ArraySum {A : Type} [Add A] (t a b : Array A) : Prop := ListSum t.toList a.toList b.toList

variable {A : Type}

/-- The sum of two lists of one length, entry by entry, is their sum. -/
theorem listSum_zipWith [Add A] {a b : List A} (h : a.length = b.length) :
    ListSum (List.zipWith (· + ·) a b) a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => exact .cons rfl (ih (by simpa using h))

/-- A list is the sum of two lists if the lengths agree and each entry is the sum. -/
theorem listSum_of_getD [AddZeroClass A] {l a b : List A} (h₁ : l.length = a.length)
    (h₂ : a.length = b.length) (h : ∀ i < l.length, l.getD i 0 = a.getD i 0 + b.getD i 0) :
    ListSum l a b := by
  induction l generalizing a b with
  | nil =>
    cases a with
    | cons y a => simp at h₁
    | nil =>
      cases b with
      | nil => exact .nil
      | cons z b => simp at h₂
  | cons x l ih =>
    cases a with
    | nil => simp at h₁
    | cons y a =>
      cases b with
      | nil => simp at h₂
      | cons z b =>
        exact .cons (by simpa using h 0 (by simp))
          (ih (by simpa using h₁) (by simpa using h₂) fun i hi ↦ by
            simpa using h (i + 1) (by simpa using hi))

/-- Lists of lists of one length sum row by row. -/
theorem lanesSum_zipWith [Add A] {a b : List (List A)} {n : Nat} (h : a.length = b.length)
    (ha : ∀ row ∈ a, row.length = n) (hb : ∀ row ∈ b, row.length = n) :
    Forall₃ ListSum (List.zipWith (List.zipWith (· + ·)) a b) a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      exact .cons (listSum_zipWith (by rw [ha x (by simp), hb y (by simp)]))
        (ih (by simpa using h) (fun row hrow ↦ ha row (by simp [hrow]))
          fun row hrow ↦ hb row (by simp [hrow]))

theorem ArraySum.getD [AddZeroClass A] {t a b : Array A} (h : ArraySum t a b) (i : Nat) :
    t.getD i 0 = a.getD i 0 + b.getD i 0 := by
  simp only [getD_toList]
  exact Forall₃.getD h i (zero_add 0).symm

theorem ArraySum.size_left [Add A] {t a b : Array A} (h : ArraySum t a b) : t.size = a.size := by
  simpa using Forall₃.length_left h

theorem ArraySum.size_right [Add A] {t a b : Array A} (h : ArraySum t a b) :
    a.size = b.size := by
  simpa using Forall₃.length_right h

/-- An array is the sum of two arrays if the sizes agree and each entry is the sum. -/
theorem arraySum_of_getD [AddZeroClass A] {t a b : Array A} (h₁ : t.size = a.size)
    (h₂ : a.size = b.size) (h : ∀ i < t.size, t.getD i 0 = a.getD i 0 + b.getD i 0) :
    ArraySum t a b :=
  listSum_of_getD (by simpa using h₁) (by simpa using h₂) fun i hi ↦ by
    simpa only [getD_toList] using h i (by simpa using hi)

theorem ListSum.toArray [Add A] {l a b : List A} (h : ListSum l a b) :
    ArraySum l.toArray a.toArray b.toArray := h

/-! ## Sums of the pieces -/

private theorem sumE_eq_sum (l : List E) : sumE l = l.sum := by
  rw [sumE, List.sum_eq_foldl]

/-- `sumE` of a sum of lists. -/
theorem sumE_add {l a b : List E} (h : ListSum l a b) : sumE l = sumE a + sumE b := by
  simp only [sumE_eq_sum]
  induction h with
  | nil => simp
  | cons hx _ ih => rw [List.sum_cons, List.sum_cons, List.sum_cons, hx, ih, add_add_add_comm]

/-- `dot` with a fixed weight, of a sum of lists. -/
theorem dot_add_right (w : List E) {l a b : List E} (h : ListSum l a b) :
    dot w l = dot w a + dot w b :=
  sumE_add (l := List.zipWith (· * ·) w l) (a := List.zipWith (· * ·) w a)
    (b := List.zipWith (· * ·) w b)
    (Forall₃.zipWith (Forall₃.same (R := fun x a b ↦ a = x ∧ b = x) w fun _ ↦ ⟨rfl, rfl⟩) h
      fun x a b y c d hx hy ↦ by rw [hx.1, hx.2, hy, mul_add])

/-- `ofK` of a sum. -/
theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b :=
  E.ext_c (by simp) (by simp) (by simp)

/-- The mask sum of a sum of lanes. -/
theorem maskSum_add (level : Level) {L A B : List (List E)} (h : Forall₃ ListSum L A B) :
    maskSum level L = maskSum level A + maskSum level B := by
  refine sumE_add ((h.zipIdx 0).map ?_)
  rintro ⟨x, u⟩ ⟨a, ua⟩ ⟨b, ub⟩ ⟨hx, rfl, rfl⟩
  exact dot_add_right _ ((Forall₃.drop hx _).take _)

/-- The cells of the lanes side by side, as a list. -/
theorem toList_cellMajor (lanes : List (List E)) :
    (cellMajor lanes).toList =
      (List.range (lanes.headD []).length).flatMap fun e ↦ lanes.map (·.getD e 0) := by
  cases lanes <;> simp [cellMajor, Function.comp_def]

/-- The cells side by side of a sum of lanes. -/
theorem cellMajor_sum {L A B : List (List E)} (h : Forall₃ ListSum L A B) :
    ArraySum (cellMajor L) (cellMajor A) (cellMajor B) := by
  have h₁ : (A.headD []).length = (L.headD []).length :=
    (Forall₃.length_left (h.headD .nil)).symm
  have h₂ : (B.headD []).length = (L.headD []).length := by
    rw [← Forall₃.length_right (h.headD .nil), h₁]
  rw [ArraySum, toList_cellMajor, toList_cellMajor, toList_cellMajor, h₁, h₂]
  exact Forall₃.of_flatMap _ fun e ↦ h.map fun x a b hx ↦ Forall₃.getD hx e (zero_add 0).symm

/-- A fold of a sum of tables. -/
theorem foldPairsA_sum (r : E) {t a b : Array E} (h : ArraySum t a b) :
    ArraySum (foldPairsA r t) (foldPairsA r a) (foldPairsA r b) := by
  have h₁ := h.size_left
  have h₂ := h.size_right
  refine arraySum_of_getD (by simp [foldPairsA, h₁]) (by simp [foldPairsA, h₂]) fun i hi ↦ ?_
  have hi : i < t.size / 2 := by simpa [foldPairsA] using hi
  rw [getD_foldPairsA r t hi, getD_foldPairsA r a (h₁ ▸ hi),
    getD_foldPairsA r b (h₂ ▸ h₁ ▸ hi), h.getD, h.getD]
  ring

/-- The round polynomial of a weight table and a sum of lane tables. -/
theorem prodRound_sum (w : Array E) {p a b : Array E} (h : ArraySum p a b) :
    ListSum (prodRound (w, p)) (prodRound (w, a)) (prodRound (w, b)) := by
  refine listSum_of_getD (by simp [length_prodRound]) (by simp [length_prodRound])
    fun j hj ↦ ?_
  rw [length_prodRound] at hj
  rw [getD_prodRound, getD_prodRound, getD_prodRound, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [h.getD, h.getD]
  interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> ring

/-- The coefficients on the wire of a sum of round polynomials. -/
theorem wire_none_sum {c a b : List E} (h : ListSum c a b) :
    ListSum (wire none c) (wire none a) (wire none b) :=
  .cons (Forall₃.headD h (zero_add 0).symm) (Forall₃.drop h 2)

/-- The coefficients of the fold rounds on a weight table and a sum of lane tables. -/
theorem roundCoefficients_sum : ∀ (alphas : List E) (w : Array E) {p a b : Array E},
    ArraySum p a b →
      ListSum (roundCoefficients (w, p) alphas) (roundCoefficients (w, a) alphas)
        (roundCoefficients (w, b) alphas)
  | [], _, _, _, _, _ => .nil
  | alpha :: alphas, w, _, _, _, h =>
    (wire_none_sum (prodRound_sum w h)).append
      (roundCoefficients_sum alphas (foldPairsA alpha w) (foldPairsA_sum alpha h))

/-- The folded lane of a sum of lane tables. -/
theorem foldTables_snd_sum : ∀ (alphas : List E) (w : Array E) {p a b : Array E},
    ArraySum p a b →
      ArraySum (foldTables (w, p) alphas).2 (foldTables (w, a) alphas).2
        (foldTables (w, b) alphas).2
  | [], _, _, _, _, h => h
  | alpha :: alphas, w, _, _, _, h =>
    foldTables_snd_sum alphas (foldPairsA alpha w) (foldPairsA_sum alpha h)

/-- A sum of lanes in the coefficient order. -/
theorem toCoefficientOrder_sum [Add A] (level : Level) {l a b : List A} (h : ListSum l a b) :
    ListSum (toCoefficientOrder level l) (toCoefficientOrder level a)
      (toCoefficientOrder level b) :=
  (((Forall₃.drop h _).take _).append (Forall₃.take h _)).append (Forall₃.drop h _)

/-- The novel-basis evaluation of a sum of coefficient lists. -/
theorem novelEval_add {c a b : List E} (h : ListSum c a b) (what : List K) :
    novelEval c what = novelEval a what + novelEval b what := by
  unfold novelEval
  rw [show a.length = c.length from (Forall₃.length_left h).symm,
    show b.length = c.length by rw [← Forall₃.length_right h, Forall₃.length_left h]]
  exact sumE_add (Forall₃.zipWith h
    (Forall₃.same (R := fun x a b ↦ a = x ∧ b = x) _ fun _ ↦ ⟨rfl, rfl⟩)
    fun x a b y c d hx hy ↦ by rw [hx, hy.1, hy.2, add_mul])

/-- A codeword of a sum of lanes, at a leaf. -/
theorem getD_encode_add (level : Level) {l a b : List E} (h : ListSum l a b) (x : Nat) :
    (encode level l).getD x 0 = (encode level a).getD x 0 + (encode level b).getD x 0 := by
  simp only [getD_encode]
  split
  · exact novelEval_add (toCoefficientOrder_sum level h) _
  · exact (zero_add 0).symm

/-- A matrix is the sum of two matrices, row by row. -/
def WordSum (w a b : Word) : Prop := ∀ x, ListSum (w x) (a x) (b x)

/-- The oracle of a later level, of a sum of lanes and a sum of mask lanes. -/
theorem encodeNext_sum (level : Level) {L A B : List (List E)} (hl : Forall₃ ListSum L A B)
    {g ga gb : List E} (hg : ListSum g ga gb) :
    WordSum (encodeNext level L g) (encodeNext level A ga) (encodeNext level B gb) := by
  intro x
  have hg' : Forall₃ ListSum (if g = [] then [] else [g]) (if ga = [] then [] else [ga])
      (if gb = [] then [] else [gb]) := by
    cases hg with
    | nil => exact .nil
    | cons hx h => simpa using Forall₃.cons (R := ListSum) (.cons hx h) .nil
  simp only [encodeNext, encodeNext.leavesOf]
  refine Forall₃.flatMap (Forall₃.map
    (S := fun t ta tb : Array E ↦ t.getD x 0 = ta.getD x 0 + tb.getD x 0) (hl.append hg')
    fun l a b h ↦ getD_encode_add level h x) ?_
  intro t ta tb h
  exact .cons (by rw [h, E.c0_add]) (.cons (by rw [h, E.c1_add]) (.cons (by rw [h, E.c2_add]) .nil))

/-- The oracle of level `0`, of a sum of lanes. -/
theorem encodeFirst_sum (level : Level) {L A B : List (List K)} (hl : Forall₃ ListSum L A B) :
    WordSum (encodeFirst level L) (encodeFirst level A) (encodeFirst level B) := by
  intro x
  simp only [encodeFirst, encodeFirst.leavesOf, List.map_map]
  refine hl.map fun l a b h ↦ ?_
  simp only [Function.comp_apply]
  rw [getD_encode_add level (Forall₃.map h fun _ _ _ hx ↦ by rw [hx, ofK_add]) x, E.c0_add]

private theorem foldl_zipWith_sum [AddCommMonoid A] {σ σa σb : List (List A)}
    (h : Forall₃ ListSum σ σa σb) : ∀ (ts : List Nat) {m ma mb : List A}, ListSum m ma mb →
      ListSum (ts.foldl (fun mask t ↦ List.zipWith (· + ·) mask (σ.getD t [])) m)
        (ts.foldl (fun mask t ↦ List.zipWith (· + ·) mask (σa.getD t [])) ma)
        (ts.foldl (fun mask t ↦ List.zipWith (· + ·) mask (σb.getD t [])) mb)
  | [], _, _, _, hm => hm
  | t :: ts, _, _, _, hm =>
    foldl_zipWith_sum h ts (Forall₃.zipWith hm (Forall₃.getD h t .nil)
      fun _ _ _ _ _ _ hx hy ↦ by rw [hx, hy, add_add_add_comm])

/-- The mask of a lane, of a sum of mask coefficients. -/
theorem laneMask_sum [AddCommMonoid A] (fold u : Nat) {σ σa σb : List (List A)}
    (h : Forall₃ ListSum σ σa σb) :
    ListSum (laneMask fold u σ) (laneMask fold u σa) (laneMask fold u σb) :=
  foldl_zipWith_sum h _ (Forall₃.getD h fold .nil)

/-- The lanes of a level, of a sum of messages and a sum of seeds and masks. -/
theorem messageLanes_sum [AddCommMonoid A] (level : Level) {m ma mb : Array A}
    (hm : ArraySum m ma mb) {f fa fb : Nat → List A} (hf : ∀ u, ListSum (f u) (fa u) (fb u)) :
    Forall₃ ListSum (messageLanes level m f) (messageLanes level ma fa)
      (messageLanes level mb fb) :=
  Forall₃.of_map _ fun u _ ↦
    ((Forall₃.of_map _ fun _ _ ↦ hm.getD _).append (hf u)).append
      (Forall₃.of_map _ fun _ _ ↦ hm.getD _)

/-- The coins of a level are the sum of two levels' coins. -/
structure LaneRandomnessSum [Add A] (r a b : LaneRandomness A) : Prop where
  seeds : Forall₃ ListSum r.seeds a.seeds b.seeds
  sigma : Forall₃ ListSum r.sigma a.sigma b.sigma

/-- The lanes of a level, of a sum of messages and a sum of coins. -/
theorem levelLanes_sum [AddCommMonoid A] (level : Level) {m ma mb : Array A}
    (hm : ArraySum m ma mb) {r ra rb : LaneRandomness A} (hr : LaneRandomnessSum r ra rb) :
    Forall₃ ListSum (levelLanes level m r) (levelLanes level ma ra) (levelLanes level mb rb) :=
  messageLanes_sum level hm fun u ↦
    (Forall₃.getD hr.seeds u .nil).append (laneMask_sum level.fold u hr.sigma)

/-- The coins of a code switch are the sum of two code switches' coins. -/
structure SwitchSum (r a b : SwitchRandomness) : Prop where
  pad : ListSum r.pad a.pad b.pad
  nextRandomness : LaneRandomnessSum r.nextRandomness a.nextRandomness b.nextRandomness
  baseCaseMask : ListSum r.baseCaseMask a.baseCaseMask b.baseCaseMask

/-- The lanes of the next level, of a sum of folded lanes and a sum of coins. -/
theorem switchLanes_sum (next : Level) {F Fa Fb : Array E} (hF : ArraySum F Fa Fb)
    {r ra rb : SwitchRandomness} (hr : SwitchSum r ra rb) :
    Forall₃ ListSum (switchLanes next F r) (switchLanes next Fa ra) (switchLanes next Fb rb) :=
  levelLanes_sum next (ListSum.toArray (Forall₃.append hF hr.pad)) hr.nextRandomness

/-- The out-of-domain value of a sum of folded lanes and a sum of pads. -/
theorem oodValue_add (oodPoint betas : List E) {F Fa Fb : Array E} (hF : ArraySum F Fa Fb)
    {pad pa pb : List E} (hp : ListSum pad pa pb) :
    oodValue oodPoint betas F pad =
      oodValue oodPoint betas Fa pa + oodValue oodPoint betas Fb pb := by
  simp only [oodValue, dot_add_right _ hF, dot_add_right _ hp]
  exact add_add_add_comm _ _ _ _

/-- The disclosed lane of a sum of mask lanes and a sum of folded lanes. -/
theorem baseAnswer_sum (gammaStar : E) {g ga gb : List E} (hg : ListSum g ga gb)
    {F Fa Fb : Array E} (hF : ArraySum F Fa Fb) :
    ListSum (baseAnswer gammaStar g F) (baseAnswer gammaStar ga Fa)
      (baseAnswer gammaStar gb Fb) :=
  Forall₃.zipWith hg hF fun x a b y c d hx hy ↦ by rw [hx, hy]; ring

/-! ## Sums of runs -/

/-- A message is the sum of two messages of its shape. -/
def MessageSum : Message → Message → Message → Prop
  | .scalar x, .scalar a, .scalar b => x = a + b
  | .rows r, .rows a, .rows b => Forall₃ ListSum r a b
  | _, _, _ => False

/-- **A state of a run is the sum of two states**: the same answers left, and the matrices and
the messages summed. -/
structure RunSum (s a b : RunState) : Prop where
  words : Forall₃ WordSum s.words a.words b.words
  challenges_left : s.challenges = a.challenges
  challenges_right : s.challenges = b.challenges
  openings_left : s.openings = a.openings
  openings_right : s.openings = b.openings
  messages : Forall₃ MessageSum s.messages a.messages b.messages

theorem MessageSum.rows {r a b : List (List K)} (h : Forall₃ ListSum r a b) :
    MessageSum (.rows r) (.rows a) (.rows b) := h

theorem MessageSum.scalar {x a b : E} (h : x = a + b) :
    MessageSum (.scalar x) (.scalar a) (.scalar b) := h

/-- Scalars that sum, as messages. -/
theorem ListSum.scalars {l a b : List E} (h : ListSum l a b) :
    Forall₃ MessageSum (l.map .scalar) (a.map .scalar) (b.map .scalar) :=
  Forall₃.map h fun _ _ _ hx ↦ hx

/-- The rows the next query opens, of a sum of states. -/
theorem RunSum.nextRows {s a b : RunState} (h : RunSum s a b) :
    Forall₃ ListSum s.nextRows a.nextRows b.nextRows := by
  unfold RunState.nextRows
  rw [← h.openings_left, ← h.openings_right]
  exact Forall₃.of_map _ fun x _ ↦ Forall₃.getD h.words _ (fun _ ↦ .nil) x

/-- The tables of a level are the sum of two tables: the same weights, the lanes summed. -/
def TablesSum (t a b : Array E × Array E) : Prop :=
  a.1 = t.1 ∧ b.1 = t.1 ∧ ArraySum t.2 a.2 b.2

/-- **Steps 1 to 3 on a sum of lanes**: the same folded weight, and the folded lanes and the
messages summed. -/
theorem sumcheckRounds_sum (level : Level) (weightsOf : E → List (List E))
    {L A B : List (List E)} (hl : Forall₃ ListSum L A B) {s a b : RunState} (hs : RunSum s a b) :
    TablesSum ((Prover.sumcheckRounds level L weightsOf).iopRun s).1
        ((Prover.sumcheckRounds level A weightsOf).iopRun a).1
        ((Prover.sumcheckRounds level B weightsOf).iopRun b).1 ∧
      RunSum ((Prover.sumcheckRounds level L weightsOf).iopRun s).2
        ((Prover.sumcheckRounds level A weightsOf).iopRun a).2
        ((Prover.sumcheckRounds level B weightsOf).iopRun b).2 := by
  obtain ⟨ws, cs, os, ms⟩ := s
  obtain ⟨wa, ca, oa, ma⟩ := a
  obtain ⟨wb, cb, ob, mb⟩ := b
  obtain ⟨hw, rfl, rfl, rfl, rfl, hm⟩ := hs
  simp only [iopRun_sumcheckRounds]
  have ht := cellMajor_sum hl
  refine ⟨⟨?_, ?_, foldTables_snd_sum _ _ ht⟩, hw, rfl, rfl, rfl, rfl,
    hm.append (.cons (.scalar (maskSum_add level hl)) (roundCoefficients_sum _ _ ht).scalars)⟩ <;>
  simp only [roundTables, foldTables_fst]

/-- **Step 4 on a sum of folded lanes and a sum of coins**: the lanes of the next level, the
matrices and the messages summed, and the same weights. -/
theorem codeSwitch_sum (level next : Level) {f fa fb : Array E × Array E}
    (hf : TablesSum f fa fb) {r ra rb : SwitchRandomness} (hr : SwitchSum r ra rb)
    {s a b : RunState} (hs : RunSum s a b) :
    Forall₃ ListSum ((Prover.codeSwitch level next f r).iopRun s).1.1
        ((Prover.codeSwitch level next fa ra).iopRun a).1.1
        ((Prover.codeSwitch level next fb rb).iopRun b).1.1 ∧
      ((Prover.codeSwitch level next fa ra).iopRun a).1.2 =
        ((Prover.codeSwitch level next f r).iopRun s).1.2 ∧
      ((Prover.codeSwitch level next fb rb).iopRun b).1.2 =
        ((Prover.codeSwitch level next f r).iopRun s).1.2 ∧
      RunSum ((Prover.codeSwitch level next f r).iopRun s).2
        ((Prover.codeSwitch level next fa ra).iopRun a).2
        ((Prover.codeSwitch level next fb rb).iopRun b).2 := by
  obtain ⟨ws, cs, os, ms⟩ := s
  obtain ⟨wa, ca, oa, ma⟩ := a
  obtain ⟨wb, cb, ob, mb⟩ := b
  obtain ⟨hw, rfl, rfl, rfl, rfl, hm⟩ := hs
  obtain ⟨W, F⟩ := f
  obtain ⟨Wa, Fa⟩ := fa
  obtain ⟨Wb, Fb⟩ := fb
  obtain ⟨rfl, rfl, hF⟩ := hf
  rw [iopRun_codeSwitch, iopRun_codeSwitch, iopRun_codeSwitch]
  have hl := switchLanes_sum next hF hr
  have hw' := hw.append (.cons (encodeNext_sum next hl hr.baseCaseMask) .nil)
  exact ⟨hl, rfl, rfl, hw', rfl, rfl, rfl, rfl,
    hm.append (.cons (.scalar (oodValue_add _ _ hF hr.pad))
      (.cons (.rows (RunSum.nextRows ⟨hw', rfl, rfl, rfl, rfl, hm⟩)) .nil))⟩

/-- **Step 5 on a sum of folded lanes and a sum of mask lanes**: the messages summed. -/
theorem baseCase_sum (level : Level) {f fa fb : Array E × Array E} (hf : TablesSum f fa fb)
    {g ga gb : List E} (hg : ListSum g ga gb) {s a b : RunState} (hs : RunSum s a b) :
    RunSum ((Prover.baseCase level f g).iopRun s).2 ((Prover.baseCase level fa ga).iopRun a).2
      ((Prover.baseCase level fb gb).iopRun b).2 := by
  obtain ⟨ws, cs, os, ms⟩ := s
  obtain ⟨wa, ca, oa, ma⟩ := a
  obtain ⟨wb, cb, ob, mb⟩ := b
  obtain ⟨hw, rfl, rfl, rfl, rfl, hm⟩ := hs
  obtain ⟨W, F⟩ := f
  obtain ⟨Wa, Fa⟩ := fa
  obtain ⟨Wb, Fb⟩ := fb
  obtain ⟨rfl, rfl, hF⟩ := hf
  rw [iopRun_baseCase, iopRun_baseCase, iopRun_baseCase]
  have hanswer := baseAnswer_sum (baseChallenges level cs).gammaStar hg hF
  exact ⟨hw, rfl, rfl, rfl, rfl,
    hm.append (.cons (.scalar (dot_add_right _ hg))
      ((hanswer.scalars.append
        (roundCoefficients_sum _ _ (ListSum.toArray (Forall₃.take hanswer _))).scalars).append
        (.cons (.rows (RunSum.nextRows ⟨hw, rfl, rfl, rfl, rfl, hm⟩)) .nil)))⟩

/-- **The levels on a sum of lanes, of mask lanes and of coins**: the matrices and the messages
summed. -/
theorem whirLevels_sum : ∀ (levels : List Level) {coins ca cb : List SwitchRandomness},
    Forall₃ SwitchSum coins ca cb → ∀ {L A B : List (List E)}, Forall₃ ListSum L A B →
    ∀ {g ga gb : List E}, ListSum g ga gb → ∀ (weightsOf : E → List (List E))
      {s a b : RunState}, RunSum s a b →
    RunSum ((Prover.whirLevels levels coins L g weightsOf).iopRun s).2
      ((Prover.whirLevels levels ca A ga weightsOf).iopRun a).2
      ((Prover.whirLevels levels cb B gb weightsOf).iopRun b).2
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs => by
    simpa only [Prover.whirLevels, Script.iopRun_pure] using hs
  | [level], _, _, _, _, _, _, _, hl, _, _, _, hg, weightsOf, _, _, _, hs => by
    rw [iopRun_whirLevels_last, iopRun_whirLevels_last, iopRun_whirLevels_last]
    exact baseCase_sum level (sumcheckRounds_sum level weightsOf hl hs).1 hg
      (sumcheckRounds_sum level weightsOf hl hs).2
  | level :: next :: rest, _, _, _, hc, _, _, _, hl, _, _, _, _, weightsOf, _, _, _, hs => by
    cases hc with
    | nil => simpa only [Prover.whirLevels, Script.iopRun_pure] using hs
    | cons hr hc =>
      rw [iopRun_whirLevels_cons, iopRun_whirLevels_cons, iopRun_whirLevels_cons]
      have h₁ := sumcheckRounds_sum level weightsOf hl hs
      have h₂ := codeSwitch_sum level next h₁.1 hr h₁.2
      rw [h₂.2.1, h₂.2.2.1]
      exact whirLevels_sum (next :: rest) hc h₂.1 hr.baseCaseMask _ h₂.2.2.2

/-! ## The sum of two inputs -/

/-- The words of a sum of inputs. -/
theorem words_sum {n : Nat} (x y : Vector K n) :
    ArraySum (x + y).toArray x.toArray y.toArray := by
  refine arraySum_of_getD (by simp) (by simp) fun i hi ↦ ?_
  have hi : i < n := by simpa using hi
  simp [Array.getD_eq_getD_getElem?, hi]

/-- The sum of two levels' coins of the lengths of one level. -/
theorem laneRandomness_sum [Add A] {level : Level} {a b : LaneRandomness A}
    (ha : a.WellFormed level) (hb : b.WellFormed level) : LaneRandomnessSum (a + b) a b :=
  ⟨lanesSum_zipWith (by rw [ha.1, hb.1]) ha.2.1 hb.2.1,
    lanesSum_zipWith (by rw [ha.2.2.1, hb.2.2.1]) ha.2.2.2 hb.2.2.2⟩

/-- The sum of two code switches' coins of the lengths of one code switch. -/
theorem switchRandomness_sum {level next : Level} {last : Bool} {a b : SwitchRandomness}
    (ha : a.WellFormed level next last) (hb : b.WellFormed level next last) :
    SwitchSum (a + b) a b :=
  ⟨listSum_zipWith (by rw [ha.1, hb.1]), laneRandomness_sum ha.2.1 hb.2.1,
    listSum_zipWith (by rw [ha.2.2, hb.2.2])⟩

/-- The sum of two lists of code switches' coins of the lengths of the levels. -/
theorem coins_sum : ∀ (levels : List Level) {a b : List SwitchRandomness},
    CoinsWellFormed levels a → CoinsWellFormed levels b →
      Forall₃ SwitchSum (List.zipWith (· + ·) a b) a b
  | level :: next :: rest, ra :: a, rb :: b, ha, hb =>
    .cons (switchRandomness_sum ha.1 hb.1) (coins_sum (next :: rest) ha.2 hb.2)
  | _ :: _ :: _, [], _, ha, _ => by simp [CoinsWellFormed] at ha
  | _ :: _ :: _, _ :: _, [], _, hb => by simp [CoinsWellFormed] at hb
  | [], [], [], _, _ => .nil
  | [_], [], [], _, _ => .nil
  | [], _ :: _, _, ha, _ => by simp [CoinsWellFormed] at ha
  | [_], _ :: _, _, ha, _ => by simp [CoinsWellFormed] at ha
  | [], [], _ :: _, _, hb => by simp [CoinsWellFormed] at hb
  | [_], [], _ :: _, _, hb => by simp [CoinsWellFormed] at hb

/-- **The sum of two levels' coins of the lengths of a level has them.** -/
theorem _root_.LeanPcs.Prover.LaneRandomness.WellFormed.add [Add A] {level : Level}
    {a b : LaneRandomness A} (ha : a.WellFormed level) (hb : b.WellFormed level) :
    (a + b).WellFormed level := by
  obtain ⟨hs, hσ⟩ := laneRandomness_sum ha hb
  exact ⟨by rw [Forall₃.length_left hs, ha.1],
    hs.forall_left fun x y z hx hy ↦ by rw [Forall₃.length_left hx, ha.2.1 y hy],
    by rw [Forall₃.length_left hσ, ha.2.2.1],
    hσ.forall_left fun x y z hx hy ↦ by rw [Forall₃.length_left hx, ha.2.2.2 y hy]⟩

/-- **The sum of two code switches' coins of the lengths of a code switch has them.** -/
theorem _root_.LeanPcs.Prover.SwitchRandomness.WellFormed.add {level next : Level} {last : Bool}
    {a b : SwitchRandomness} (ha : a.WellFormed level next last)
    (hb : b.WellFormed level next last) : (a + b).WellFormed level next last := by
  obtain ⟨hp, -, hg⟩ := switchRandomness_sum ha hb
  exact ⟨by rw [Forall₃.length_left hp, ha.1], ha.2.1.add hb.2.1,
    by rw [Forall₃.length_left hg, ha.2.2]⟩

/-- **The sum of two lists of coins of the lengths of the levels has them.** -/
theorem CoinsWellFormed.add : ∀ (levels : List Level) {a b : List SwitchRandomness},
    CoinsWellFormed levels a → CoinsWellFormed levels b →
      CoinsWellFormed levels (List.zipWith (· + ·) a b)
  | level :: next :: rest, ra :: a, rb :: b, ha, hb =>
    ⟨ha.1.add hb.1, CoinsWellFormed.add (next :: rest) ha.2 hb.2⟩
  | _ :: _ :: _, [], _, ha, _ => by simp [CoinsWellFormed] at ha
  | _ :: _ :: _, _ :: _, [], _, hb => by simp [CoinsWellFormed] at hb
  | [], [], [], _, _ => trivial
  | [_], [], [], _, _ => trivial
  | [], _ :: _, _, ha, _ => by simp [CoinsWellFormed] at ha
  | [_], _ :: _, _, ha, _ => by simp [CoinsWellFormed] at ha
  | [], [], _ :: _, _, hb => by simp [CoinsWellFormed] at hb
  | [_], [], _ :: _, _, hb => by simp [CoinsWellFormed] at hb

/-- **The sum of two inputs of the lengths of the levels has them.** -/
theorem ProverInput.WellFormed.add {n : Nat} {levels : List Level} {a b : ProverInput n}
    (ha : a.WellFormed levels) (hb : b.WellFormed levels) : (a + b).WellFormed levels := by
  refine ⟨?_, CoinsWellFormed.add levels ha.2 hb.2⟩
  cases levels with
  | nil =>
    have h₁ := ha.1
    have h₂ := hb.1
    exact ⟨by show List.zipWith _ _ _ = _; rw [h₁.1, h₂.1]; rfl,
      by show List.zipWith _ _ _ = _; rw [h₁.2, h₂.2]; rfl⟩
  | cons first rest => exact LaneRandomness.WellFormed.add ha.1 hb.1

/-- In characteristic two, adding a list of the same length twice changes nothing. -/
theorem zipWith_add_cancel [AddCommGroup A] (h2 : ∀ x : A, x + x = 0) :
    ∀ {a b : List A}, a.length = b.length →
      List.zipWith (· + ·) (List.zipWith (· + ·) a b) b = a
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.zipWith_cons_cons, add_assoc, h2, add_zero, List.cons.injEq, true_and]
    exact zipWith_add_cancel h2 (by simpa using h)

/-- In characteristic two, adding rows of the same lengths twice changes nothing. -/
theorem zipWith_zipWith_add_cancel [AddCommGroup A] (h2 : ∀ x : A, x + x = 0) {n : Nat} :
    ∀ {a b : List (List A)}, a.length = b.length → (∀ row ∈ a, row.length = n) →
      (∀ row ∈ b, row.length = n) →
      List.zipWith (List.zipWith (· + ·)) (List.zipWith (List.zipWith (· + ·)) a b) b = a
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: a, y :: b, h, ha, hb => by
    simp only [List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨zipWith_add_cancel h2 (by rw [ha x (by simp), hb y (by simp)]),
      zipWith_zipWith_add_cancel h2 (by simpa using h) (fun row hrow ↦ ha row (by simp [hrow]))
        fun row hrow ↦ hb row (by simp [hrow])⟩

/-- **Adding a level's coins twice changes nothing**, in characteristic two. -/
theorem laneRandomness_add_cancel [AddCommGroup A] (h2 : ∀ x : A, x + x = 0) {level : Level}
    {a b : LaneRandomness A} (ha : a.WellFormed level) (hb : b.WellFormed level) :
    a + b + b = a := by
  obtain ⟨seeds, sigma⟩ := a
  show LaneRandomness.mk _ _ = _
  congr 1
  · exact zipWith_zipWith_add_cancel h2 (by rw [ha.1, hb.1]) ha.2.1 hb.2.1
  · exact zipWith_zipWith_add_cancel h2 (by rw [ha.2.2.1, hb.2.2.1]) ha.2.2.2 hb.2.2.2

/-- **Adding a code switch's coins twice changes nothing.** -/
theorem switchRandomness_add_cancel {level next : Level} {last : Bool} {a b : SwitchRandomness}
    (ha : a.WellFormed level next last) (hb : b.WellFormed level next last) : a + b + b = a := by
  obtain ⟨pad, nextRandomness, baseCaseMask⟩ := a
  show SwitchRandomness.mk _ _ _ = _
  congr 1
  · exact zipWith_add_cancel CharTwo.add_self_eq_zero (by rw [ha.1, hb.1])
  · exact laneRandomness_add_cancel CharTwo.add_self_eq_zero ha.2.1 hb.2.1
  · exact zipWith_add_cancel CharTwo.add_self_eq_zero (by rw [ha.2.2, hb.2.2])

/-- **Adding a list of coins twice changes nothing.** -/
theorem coins_add_cancel : ∀ (levels : List Level) {a b : List SwitchRandomness},
    CoinsWellFormed levels a → CoinsWellFormed levels b →
      List.zipWith (· + ·) (List.zipWith (· + ·) a b) b = a
  | level :: next :: rest, ra :: a, rb :: b, ha, hb => by
    simp only [List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨switchRandomness_add_cancel ha.1 hb.1, coins_add_cancel (next :: rest) ha.2 hb.2⟩
  | _ :: _ :: _, [], _, ha, _ => by simp [CoinsWellFormed] at ha
  | _ :: _ :: _, _ :: _, [], _, hb => by simp [CoinsWellFormed] at hb
  | [], [], [], _, _ => rfl
  | [_], [], [], _, _ => rfl
  | [], _ :: _, _, ha, _ => by simp [CoinsWellFormed] at ha
  | [_], _ :: _, _, ha, _ => by simp [CoinsWellFormed] at ha
  | [], [], _ :: _, _, hb => by simp [CoinsWellFormed] at hb
  | [_], [], _ :: _, _, hb => by simp [CoinsWellFormed] at hb

/-- **Adding an input twice changes nothing**: on the inputs of the lengths of the levels, the
sum with one of them is an involution. -/
theorem ProverInput.add_cancel {n : Nat} {levels : List Level} {a b : ProverInput n}
    (ha : a.WellFormed levels) (hb : b.WellFormed levels) : a + b + b = a := by
  obtain ⟨words, randomness, coins⟩ := a
  show ProverInput.mk _ _ _ = _
  congr 1
  · refine Vector.ext fun i hi ↦ ?_
    show (words + b.words + b.words)[i] = words[i]
    rw [Vector.getElem_add, Vector.getElem_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · cases levels with
    | nil =>
      obtain ⟨seeds, sigma⟩ := randomness
      obtain ⟨rfl, rfl⟩ : seeds = [] ∧ sigma = [] := ha.1
      rfl
    | cons first rest => exact laneRandomness_add_cancel CharTwo.add_self_eq_zero ha.1 hb.1
  · exact coins_add_cancel levels ha.2 hb.2

/-- **The run on a sum of inputs is the sum of the runs**, message by message and matrix by
matrix, for inputs of the lengths of the levels. -/
theorem iopRun_sum {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) {a b : ProverInput n} (ha : a.WellFormed levels)
    (hb : b.WellFormed levels) :
    RunSum (iopRun levels claims answers (a + b)) (iopRun levels claims answers a)
      (iopRun levels claims answers b) := by
  cases levels with
  | nil => exact ⟨.nil, rfl, rfl, rfl, rfl, .nil⟩
  | cons first rest =>
    have hl := levelLanes_sum first (words_sum a.words b.words) (laneRandomness_sum ha.1 hb.1)
    exact whirLevels_sum (first :: rest) (coins_sum (first :: rest) ha.2 hb.2)
      (hl.map fun _ _ _ h ↦ Forall₃.map h fun _ _ _ hx ↦ by rw [hx, ofK_add]) .nil _
      ⟨.cons (encodeFirst_sum first hl) .nil, rfl, rfl, rfl, rfl, .nil⟩

/-! ## The transcript -/

/-- The entry of a sum of messages. -/
theorem MessageSum.entry {m a b : Message} (h : MessageSum m a b) :
    m.entry = a.entry + b.entry := by
  cases m <;> cases a <;> cases b <;> simp only [MessageSum] at h
  · simp [Message.entry, h]
  · refine Prod.ext (by simp [Message.entry]) ?_
    funext q c
    exact Forall₃.getD (Forall₃.getD h q .nil) c (zero_add 0).symm

/-- The shape of a sum of messages. -/
theorem MessageSum.shape {m a b : Message} (h : MessageSum m a b) : a.shape = b.shape := by
  cases m <;> cases a <;> cases b <;> simp only [MessageSum] at h
  · rfl
  · simp only [Message.shape, Option.some.injEq]
    induction h with
    | nil => rfl
    | cons hx _ ih => simp [ih, Forall₃.length_right hx]

/-- The shapes of the messages of a sum. -/
theorem map_shape_eq {ms ma mb : List Message} (h : Forall₃ MessageSum ms ma mb) :
    ma.map Message.shape = mb.map Message.shape := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [List.map_cons, List.map_cons, hx.shape, ih]

/-- The transcript of a sum of messages. -/
theorem transcriptOf_add {ms ma mb : List Message} (h : Forall₃ MessageSum ms ma mb) :
    transcriptOf ms = transcriptOf ma + transcriptOf mb := by
  funext i
  rcases h.getElem? i with ⟨h₁, h₂, h₃⟩ | ⟨x, a, b, h₁, h₂, h₃, hx⟩
  · simp [transcriptOf, h₁, h₂, h₃]
  · simp [transcriptOf, h₁, h₂, h₃, hx.entry]

/-- **The honest prover's transcript is additive**: against fixed answers, the transcript of a sum
of inputs of the lengths of the levels is the sum of their transcripts. -/
theorem iopTranscript_add {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) {a b : ProverInput n} (ha : a.WellFormed levels)
    (hb : b.WellFormed levels) :
    iopTranscript levels claims answers (a + b) =
      iopTranscript levels claims answers a + iopTranscript levels claims answers b :=
  transcriptOf_add (iopRun_sum levels claims answers ha hb).messages

/-- **The shapes of the honest prover's messages do not depend on the inputs**, for inputs of the
lengths of the levels. -/
theorem iopMessages_shape {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) {a b : ProverInput n} (ha : a.WellFormed levels)
    (hb : b.WellFormed levels) :
    (iopMessages levels claims answers a).map Message.shape =
      (iopMessages levels claims answers b).map Message.shape := by
  exact map_shape_eq (iopRun_sum levels claims answers ha hb).messages

/-- A message is its shape and its entry. -/
theorem Message.ext_entry {m m' : Message} (hs : m.shape = m'.shape) (he : m.entry = m'.entry) :
    m = m' := by
  cases m with
  | scalar x =>
    cases m' with
    | scalar x' => simpa [Message.entry] using he
    | rows r' => simp [Message.shape] at hs
  | rows r =>
    cases m' with
    | scalar x' => simp [Message.shape] at hs
    | rows r' =>
      simp only [Message.shape, Option.some.injEq] at hs
      simp only [Message.entry, Prod.mk.injEq, true_and] at he
      congr 1
      refine List.ext_getElem (by simpa using congrArg List.length hs) fun q h₁ h₂ ↦ ?_
      have hlen : r[q].length = r'[q].length := by
        have := congrArg (·[q]?) hs
        simpa [h₁, h₂] using this
      refine List.ext_getElem hlen fun c h₃ h₄ ↦ ?_
      have := congrFun (congrFun he q) c
      simpa [List.getD_eq_getElem?_getD, h₁, h₂, h₃, h₄] using this

/-- **Messages of the same shapes and the same transcript are equal.** -/
theorem messages_eq_of_transcriptOf_eq {messages messages' : List Message}
    (hshape : messages.map Message.shape = messages'.map Message.shape)
    (h : transcriptOf messages = transcriptOf messages') : messages = messages' := by
  refine List.ext_getElem (by simpa using congrArg List.length hshape) fun i h₁ h₂ ↦ ?_
  refine Message.ext_entry ?_ ?_
  · have := congrArg (·[i]?) hshape
    simpa [h₁, h₂] using this
  · have := congrFun h i
    simpa [transcriptOf, h₁, h₂] using this

/-- A scalar's entry is zero if the scalar is. -/
theorem Message.entry_scalar_eq_zero {x : E} : (Message.scalar x).entry = 0 ↔ x = 0 := by
  simp [Message.entry, Prod.ext_iff]

/-- The entry of opened rows is zero if every word of every row is. -/
theorem Message.entry_rows_eq_zero {opened : List (List K)} :
    (Message.rows opened).entry = 0 ↔ ∀ row ∈ opened, ∀ x ∈ row, x = 0 := by
  constructor
  · intro h row hrow x hx
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hrow
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hx
    have := congrFun (congrFun (congrArg Prod.snd h) q) c
    simpa [Message.entry, List.getD_eq_getElem?_getD, hq, hc] using this
  · intro h
    refine Prod.ext rfl (funext fun q ↦ funext fun c ↦ ?_)
    show (opened.getD q []).getD c 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    cases hq : opened[q]? with
    | none => simp
    | some row =>
      cases hc : row[c]? with
      | none => simp [hc]
      | some x => simpa [hc] using h row (List.mem_of_getElem? hq) x (List.mem_of_getElem? hc)

/-- **A transcript is zero if every message is**: every scalar, and every word of every opened
row. -/
theorem transcriptOf_eq_zero_iff {messages : List Message} :
    transcriptOf messages = 0 ↔ ∀ m ∈ messages, m.entry = 0 := by
  constructor
  · intro h m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have := congrFun h i
    simpa [transcriptOf, hi] using this
  · intro h
    funext i
    cases hi : messages[i]? with
    | none => simp [transcriptOf, hi]
    | some m => simpa [transcriptOf, hi] using h m (List.mem_of_getElem? hi)

/-- **The honest prover's transcript is zero if each of its messages is.** -/
theorem iopTranscript_eq_zero_iff {n : Nat} (levels : List Level) (claims : List (List E × E))
    (answers : Answers) (input : ProverInput n) :
    iopTranscript levels claims answers input = 0 ↔
      ∀ m ∈ iopMessages levels claims answers input, m.entry = 0 :=
  transcriptOf_eq_zero_iff

/-- **The honest prover's messages are its transcript**: two inputs of the lengths of the levels
with the same transcript send the same messages. -/
theorem iopMessages_eq_of_iopTranscript_eq {n : Nat} (levels : List Level)
    (claims : List (List E × E)) (answers : Answers) {a b : ProverInput n}
    (ha : a.WellFormed levels) (hb : b.WellFormed levels)
    (h : iopTranscript levels claims answers a = iopTranscript levels claims answers b) :
    iopMessages levels claims answers a = iopMessages levels claims answers b :=
  messages_eq_of_transcriptOf_eq (iopMessages_shape levels claims answers ha hb) h

/-- **Adding an input whose transcript is zero changes no message**, for inputs of the lengths
of the levels. -/
theorem iopMessages_add_of_iopTranscript_eq_zero {n : Nat} (levels : List Level)
    (claims : List (List E × E)) (answers : Answers) {a d : ProverInput n}
    (ha : a.WellFormed levels) (hd : d.WellFormed levels)
    (h : iopTranscript levels claims answers d = 0) :
    iopMessages levels claims answers (a + d) = iopMessages levels claims answers a :=
  iopMessages_eq_of_iopTranscript_eq levels claims answers (ha.add hd) ha
    (by rw [iopTranscript_add levels claims answers ha hd, h, add_zero])

end LeanPcs

end
