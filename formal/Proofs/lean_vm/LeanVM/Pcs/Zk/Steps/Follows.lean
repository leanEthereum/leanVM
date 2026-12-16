module

public import LeanVM.Pcs.Zk.Steps.HistoryWhir
public import LeanVM.Pcs.Ladder

/-!
# The honest prover's moves along a history

The IOP view of leanPCS's honest prover (`inputStrategy`) asks its moves in an order that the
levels alone fix, which `fixedAnswer_equiv_proved` uses:

* `follows_congr`: two inputs of the levels' lengths that send the same messages against the
  answers of a stream that extends the challenges of a history with no bad prefix follow that
  history to the same results and reach the same moves after it.

The proof plays the strategy against the answerer `expectedAnswerer`, which gives the challenges
of the stream and, at a query, the opening the verifier's program asks next. It gives the answers
of every history with no bad prefix (`agrees_expectedAnswerer_of_good`), and the transcript of
the strategy against it is the history of the prover's program against the answers of the stream
(`play_inputStrategy`), which the levels and the messages fix (`inputHistory_congr`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- **The honest prover's strategy on an input**: the IOP view of `proveWhir` on the lanes of
level `0`, the oracle of level `0` its first matrix (`iopStrategy`, on a `ProverInput`). -/
def inputStrategy {n : Nat} (levels : List Level) (first : Level) (claims : List (List E × E))
    (input : ProverInput n) : Rpm.Free (Move Unit) Move.Answer Unit :=
  (Prover.proveWhir levels (Prover.levelLanes first input.words.toArray input.randomness) claims
    input.coins).toIop
      [Prover.encodeFirst first (Prover.levelLanes first input.words.toArray input.randomness)]

/-! ## The answerer of the expected openings -/

/-- **The answerer of a stream of challenges and of the expected openings**: a sample receives
the challenge of the stream after those of the history, zero if none is left, and a query the
opening that the verifier's program asks next (`expectedOpening`). -/
def expectedAnswerer (levels : List Level) (challenges : List E) :
    Rpm.Free.Answerer (Move Unit) Move.Answer :=
  fun history move ↦ match move with
    | .sample => challenges.getD (challengesOf history).length 0
    | .query => expectedOpening levels history
    | .send _ => ()
    | .grind => ()
    | .commit _ => ()
    | .rows _ => ()

/-- **The answerer gives the answers of a history with no bad prefix**, on a stream that extends
the history's challenges. -/
theorem agrees_expectedAnswerer_of_good (levels : List Level) (history : History) (ext : List E)
    (hgood : ¬Rpm.Free.EverBad (BadHistory levels) history) :
    Rpm.Free.Answerer.Agrees (expectedAnswerer levels (challengesOf history ++ ext)) history := by
  refine agrees_of_split fun before x after e ↦ ?_
  obtain ⟨q, r⟩ := x
  cases q with
  | sample =>
    change E at r
    have hc : challengesOf history = challengesOf before ++ r :: challengesOf after := by
      rw [e, challengesOf_append]
      rfl
    show (challengesOf history ++ ext).getD (challengesOf before).length 0 = r
    rw [hc, List.append_assoc, List.cons_append]
    exact getD_append_cons _ _ _ _
  | query =>
    change Nat × List Nat at r
    show expectedOpening levels before = r
    by_contra hne
    exact hgood ⟨before ++ [⟨.query, r⟩], ⟨after, by rw [e]; simp⟩,
      .inr ⟨before, r, rfl, fun h ↦ hne h.symm⟩⟩
  | send _ => rfl
  | grind => rfl
  | commit _ => rfl
  | rows _ => rfl

/-- **The answerer gives the answers of the history of a script with the moves of the levels**,
run against the challenges of a stream and the openings of the verifier's program on them: each
opening is read from the challenges received before it. -/
theorem agrees_expectedAnswerer_iopHist {α : Type} {levels : List Level} {n : Nat}
    (S : Script α) (s : RunState) (hkinds : S.kinds s = whirKinds levels n)
    (hopenings : s.openings = whirOpenings 0 levels s.challenges) :
    Rpm.Free.Answerer.Agrees (expectedAnswerer levels s.challenges) (S.iopHist s) := by
  refine agrees_of_split fun before x after e ↦ ?_
  obtain ⟨q, r⟩ := x
  have hc := challengesOf_iopHist S s
  have ho := openingsOf_iopHist S s
  rw [e, challengesOf_append] at hc
  rw [e, openingsOf_append] at ho
  cases q with
  | sample =>
    change E at r
    have hc' : s.challenges.takeD _ 0 = challengesOf before ++ r :: challengesOf after := hc.symm
    exact getD_of_takeD_eq hc'
  | query =>
    change Nat × List Nat at r
    have ho' : s.openings.takeD _ (0, []) = openingsOf before ++ r :: openingsOf after := ho.symm
    have hr := getD_of_takeD_eq ho'
    show expectedOpening levels before = r
    rw [← hr, hopenings, expectedOpening, length_openingsOf]
    refine getD_whirOpenings_congr levels n 0 (kindsOf before) (kindsOf after) ?_ _ _ ?_
    · rw [← hkinds, Script.kinds, e, kindsOf_append]
      rfl
    · rw [← length_challengesOf, takeD_length_self]
      exact (takeD_length_of_takeD_eq hc.symm).symm
  | send _ => rfl
  | grind => rfl
  | commit _ => rfl
  | rows _ => rfl

/-! ## The history of the honest prover -/

/-- **The history of the honest prover on an input** against the answers of a stream of
challenges (`whirAnswers`): the moves of `proveWhir` on the lanes of level `0`, from the oracle
of level `0`. -/
def inputHistory {n : Nat} (first : Level) (rest : List Level) (claims : List (List E × E))
    (challenges : List E) (input : ProverInput n) : History :=
  (Prover.proveWhir (first :: rest)
      (Prover.levelLanes first input.words.toArray input.randomness) claims input.coins).iopHist
    ⟨[Prover.encodeFirst first (Prover.levelLanes first input.words.toArray input.randomness)],
      challenges, whirOpenings 0 (first :: rest) challenges, []⟩

/-- The moves of the honest prover on an input of the levels' lengths have the kinds that the
levels fix. -/
theorem kindsOf_inputHistory {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (challenges : List E) {input : ProverInput n}
    (hwf : input.WellFormed (first :: rest)) :
    kindsOf (inputHistory first rest claims challenges input) = whirKinds (first :: rest) 0 :=
  kinds_whirLevels (first :: rest) input.coins _ [] _ 0 _ hwf.2 fun _ _ ↦ Nat.zero_min _

/-- The challenges of the honest prover's history are the first of the stream, as many as the
sample moves that the levels fix. -/
theorem challengesOf_inputHistory {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (challenges : List E) {input : ProverInput n}
    (hwf : input.WellFormed (first :: rest)) :
    challengesOf (inputHistory first rest claims challenges input) =
      challenges.takeD ((whirKinds (first :: rest) 0).count .sample) 0 := by
  rw [← kindsOf_inputHistory first rest claims challenges hwf]
  exact challengesOf_iopHist_kinds _ _

/-- The openings of the honest prover's history are the first of the verifier's program on the
stream, as many as the query moves that the levels fix. -/
theorem openingsOf_inputHistory {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (challenges : List E) {input : ProverInput n}
    (hwf : input.WellFormed (first :: rest)) :
    openingsOf (inputHistory first rest claims challenges input) =
      (whirOpenings 0 (first :: rest) challenges).takeD
        ((whirKinds (first :: rest) 0).count .query) (0, []) := by
  rw [← kindsOf_inputHistory first rest claims challenges hwf]
  exact openingsOf_iopHist_kinds _ _

/-- The messages of the honest prover's history are its messages against fixed answers. -/
theorem messagesOf_inputHistory {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (challenges : List E) (input : ProverInput n) :
    messagesOf (inputHistory first rest claims challenges input) =
      iopMessages (first :: rest) claims (whirAnswers (first :: rest) challenges) input := by
  have h := messages_iopRun
    (Prover.proveWhir (first :: rest)
      (Prover.levelLanes first input.words.toArray input.randomness) claims input.coins)
    ⟨[Prover.encodeFirst first (Prover.levelLanes first input.words.toArray input.randomness)],
      challenges, whirOpenings 0 (first :: rest) challenges, []⟩
  exact (List.nil_append _).symm.trans h.symm

/-- **The transcript of the honest prover's strategy against the answerer of the expected
openings** is its history against the answers of the stream. -/
theorem play_inputStrategy {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (challenges : List E) {input : ProverInput n}
    (hwf : input.WellFormed (first :: rest)) :
    ((inputStrategy (first :: rest) first claims input).play
        (expectedAnswerer (first :: rest) challenges)).1 =
      inputHistory first rest claims challenges input :=
  congrArg Prod.fst (Rpm.Free.play_eq_iff.mpr
    ⟨agrees_expectedAnswerer_iopHist _ _ (kindsOf_inputHistory first rest claims challenges hwf)
      rfl, follows_iopHist _ _⟩)

/-- **Inputs that send the same messages have the same history**: the levels fix the kinds of
the moves, the stream the challenges and the openings. -/
theorem inputHistory_congr {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (challenges : List E) {a b : ProverInput n}
    (ha : a.WellFormed (first :: rest)) (hb : b.WellFormed (first :: rest))
    (hmessages :
      iopMessages (first :: rest) claims (whirAnswers (first :: rest) challenges) a =
        iopMessages (first :: rest) claims (whirAnswers (first :: rest) challenges) b) :
    inputHistory first rest claims challenges a = inputHistory first rest claims challenges b := by
  have hka := kindsOf_inputHistory first rest claims challenges ha
  have hkb := kindsOf_inputHistory first rest claims challenges hb
  refine history_ext (hka.trans hkb.symm) ?_ ?_ ?_
  · rw [challengesOf_inputHistory first rest claims challenges ha,
      challengesOf_inputHistory first rest claims challenges hb]
  · rw [openingsOf_inputHistory first rest claims challenges ha,
      openingsOf_inputHistory first rest claims challenges hb]
  · rw [messagesOf_inputHistory, messagesOf_inputHistory, hmessages]

set_option linter.unusedVariables false in
/-- **Inputs that send the same messages follow the same histories.** At a valid shape, take two
inputs of the levels' lengths, a history with no bad prefix (`BadHistory`), and a stream of
challenges that extends the history's. If the two inputs send the same messages against the
answers of that stream (`whirAnswers`), their strategies follow the history to the same results
and reach the same moves after it: the honest prover asks its moves in an order that the levels
fix, and asks each opening once it has received the challenges that the opening is read from.
The proof does not use the shape's validity or that the levels are its ladder. -/
theorem follows_congr {shape : Shape} (hvalid : shape.Valid) {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (claims : List (List E × E)) {a b : ProverInput shape.n}
    (ha : a.WellFormed (first :: rest)) (hb : b.WellFormed (first :: rest)) (history : History)
    (hgood : ¬Rpm.Free.EverBad (BadHistory (first :: rest)) history) (ext : List E)
    (hmessages :
      iopMessages (first :: rest) claims
          (whirAnswers (first :: rest) (challengesOf history ++ ext)) a =
        iopMessages (first :: rest) claims
          (whirAnswers (first :: rest) (challengesOf history ++ ext)) b) :
    (∀ result, (inputStrategy (first :: rest) first claims a).Follows history result ↔
        (inputStrategy (first :: rest) first claims b).Follows history result) ∧
      ∀ move, (inputStrategy (first :: rest) first claims a).Reaches history move ↔
        (inputStrategy (first :: rest) first claims b).Reaches history move := by
  have hagree := agrees_expectedAnswerer_of_good (first :: rest) history ext hgood
  have hp : ((inputStrategy (first :: rest) first claims a).play
        (expectedAnswerer (first :: rest) (challengesOf history ++ ext))).1 =
      ((inputStrategy (first :: rest) first claims b).play
        (expectedAnswerer (first :: rest) (challengesOf history ++ ext))).1 := by
    rw [play_inputStrategy first rest claims _ ha, play_inputStrategy first rest claims _ hb,
      inputHistory_congr first rest claims _ ha hb hmessages]
  exact ⟨fun result ↦ ⟨(follows_reaches_of_play_eq hagree hp).1 result,
      (follows_reaches_of_play_eq hagree hp.symm).1 result⟩,
    fun move ↦ ⟨(follows_reaches_of_play_eq hagree hp).2 move,
      (follows_reaches_of_play_eq hagree hp.symm).2 move⟩⟩

end LeanPcs.Zk

end
