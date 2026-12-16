module

public import LeanVM.Pcs.Zk.Iop
public import Security.Probability

/-!
# A script as a strategy, and the run of the verifier's program against it

`Prover.runFrom` runs the prover's script beside the verifier's program by recursion on the
program. Here the script is a computation that asks its moves (`Script.moves`, in the free monad
`Rpm.Free`), and the run is that computation interpreted in an environment.

* `Move`, `Script.moves`: the moves of a script and the script as a computation asking them. A
  commitment shows the matrix (`Script.moves id`), or nothing: `Script.toIop`, the IOP view, whose
  moves are the scalars and the opened rows.
* `answerFixed`, `interp_moves_answerFixed`: against fixed answers, the moves of a script are its
  run `Script.iopRun`, so those of the honest prover are `iopMessages` (`interp_toIop_proveWhir`).
* `interp_moves_comap`: an environment that reads no committed matrix interprets the script as it
  interprets its IOP view.
* `drive`, `runFrom_eq_interp`: `Prover.runFrom` is the script's moves interpreted in the
  environment `drive`, which holds the verifier's program, the sponge, the Merkle trees and the
  proof's bytes. So the bytes and every state of the run are functions of the answers the run
  gave, of the script's messages at those answers, and of the Merkle trees.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanPcs.Prover

/-! ## The moves of a script -/

/-- **A move of a script.** A commitment shows a `W`: the matrix itself (`Word`), or nothing in
the IOP view (`Unit`). At a query the script asks which rows to open, then sends them. -/
inductive Move (W : Type) where
  | send (value : E)
  | sample
  | grind
  | commit (shown : W)
  | query
  | rows (opened : List (List K))

/-- The answer to a move: a challenge to `sample`, the index of a committed matrix and the
positions of its rows to `query`, nothing to the others. -/
def Move.Answer {W : Type} : Move W → Type
  | .sample => E
  | .query => Nat × List Nat
  | _ => Unit

/-- **A script as a computation that asks its moves**, from the matrices committed so far, a
commitment showing `shown` of its matrix. At a query it asks for the opening, sends the rows of
that matrix at those positions, and continues with them. -/
def _root_.LeanVM.Prover.Script.moves {W α : Type} (shown : Word → W) :
    Script α → List Word → Rpm.Free (Move W) Move.Answer α
  | .ret a, _ => .pure a
  | .send x k, words => .query (.send x) fun _ ↦ k.moves shown words
  | .sample k, words => .query .sample fun c ↦ (k c).moves shown words
  | .grind k, words => .query .grind fun _ ↦ k.moves shown words
  | .commit word k, words =>
    .query (.commit (shown word)) fun _ ↦ k.moves shown (words ++ [word])
  | .query k, words => .query .query fun opening ↦
    .query (.rows (opening.2.map (words.getD opening.1 fun _ ↦ []))) fun _ ↦
      (k (opening.2.map (words.getD opening.1 fun _ ↦ []))).moves shown words

/-- **The IOP view of a script**: its moves, a commitment showing nothing. The messages are the
scalars it sends and the rows it opens. -/
def _root_.LeanVM.Prover.Script.toIop {α : Type} (S : Script α) (words : List Word) :
    Rpm.Free (Move Unit) Move.Answer α :=
  S.moves (fun _ ↦ ()) words

/-- An environment of the moves that show a `W'`, as an environment of the moves that show a
`W`, each shown `W` read through `f`. -/
def Move.comap {W W' : Type} {m : Type → Type} (f : W → W')
    (answer : (q : Move W') → m q.Answer) : (q : Move W) → m q.Answer
  | .send x => answer (.send x)
  | .sample => answer .sample
  | .grind => answer .grind
  | .commit shown => answer (.commit (f shown))
  | .query => answer .query
  | .rows opened => answer (.rows opened)

/-- **An environment that reads the committed matrices through `shown`** interprets a script that
shows them whole as it interprets the script that shows `shown` of them. With `shown` constant,
the script is the IOP view (`Script.toIop`). -/
theorem interp_moves_comap {W α : Type} {m : Type → Type} [Monad m] (shown : Word → W)
    (answer : (q : Move W) → m q.Answer) (S : Script α) (words : List Word) :
    (S.moves id words).interp (Move.comap shown answer) = (S.moves shown words).interp answer := by
  induction S generalizing words with
  | ret a => rfl
  | send x k ih => exact congrArg (answer (.send x) >>= ·) (funext fun _ ↦ ih words)
  | sample k ih => exact congrArg (answer .sample >>= ·) (funext fun c ↦ ih c words)
  | grind k ih => exact congrArg (answer .grind >>= ·) (funext fun _ ↦ ih words)
  | commit word k ih =>
    exact congrArg (answer (.commit (shown word)) >>= ·) (funext fun _ ↦ ih _)
  | query k ih =>
    exact congrArg (answer .query >>= ·) (funext fun opening ↦
      congrArg (answer (.rows _) >>= ·) (funext fun _ ↦ ih _ words))

/-! ## Fixed answers as an environment -/

/-- The answers a script has not yet received and the messages it has sent. -/
structure Hearing where
  challenges : List E
  openings : List (Nat × List Nat)
  messages : List Message

/-- **Fixed answers as an environment** of a script's moves: a sample receives the next challenge,
zero if none is left, a query the next opening, and the scalars and the rows sent join the
messages. It reads no committed matrix. -/
def answerFixed {W : Type} : (q : Move W) → StateM Hearing q.Answer
  | .send x => fun h ↦ ((), { h with messages := h.messages ++ [.scalar x] })
  | .sample => fun h ↦ (h.challenges.headD 0, { h with challenges := h.challenges.tail })
  | .grind => fun h ↦ ((), h)
  | .commit _ => fun h ↦ ((), h)
  | .query => fun h ↦ (h.openings.headD (0, []), { h with openings := h.openings.tail })
  | .rows opened => fun h ↦ ((), { h with messages := h.messages ++ [.rows opened] })

/-- **Against fixed answers, the moves of a script are its run** (`Script.iopRun`): the same
value, answers left and messages. -/
theorem interp_moves_answerFixed {W α : Type} (shown : Word → W) (S : Script α)
    (words : List Word) (h : Hearing) :
    ((S.moves shown words).interp answerFixed).run h =
      ((S.iopRun ⟨words, h.challenges, h.openings, h.messages⟩).1,
        ⟨(S.iopRun ⟨words, h.challenges, h.openings, h.messages⟩).2.challenges,
          (S.iopRun ⟨words, h.challenges, h.openings, h.messages⟩).2.openings,
          (S.iopRun ⟨words, h.challenges, h.openings, h.messages⟩).2.messages⟩) := by
  induction S generalizing words h with
  | ret a => rfl
  | send x k ih => exact ih words _
  | sample k ih => exact ih _ words _
  | grind k ih => exact ih words _
  | commit word k ih => exact ih _ _
  | query k ih => exact ih _ words _

/-- **Against fixed answers, the IOP view of the honest prover sends `iopMessages`**: the moves
of `proveWhir` on the lanes of level `0`, from the oracle of level `0`. -/
theorem interp_toIop_proveWhir {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) (answers : Answers) (input : ProverInput n) :
    (Id.run ((((proveWhir (first :: rest) (levelLanes first input.words.toArray input.randomness)
        claims input.coins).toIop
          [encodeFirst first (levelLanes first input.words.toArray input.randomness)]).interp
        answerFixed).run ⟨answers.challenges, answers.openings, []⟩)).2.messages =
      iopMessages (first :: rest) claims answers input := by
  rw [Script.toIop, interp_moves_answerFixed]
  rfl

/-! ## The run of the verifier's program against a script's moves -/

section Driver

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState) (fuel : Nat)

/-- **The state of the verifier's program run against a script's moves**: the program left, the
sponge, the Merkle trees with their row widths, the proof's bytes so far, those the verifier reads
from the front and the openings it reads from the back, whether the script's moves count no more
(one was not the program's, or a grind found no nonce), and whether a grind found no nonce. -/
structure Driver (A : Type) where
  program : PcsProgram A
  sponge : Sponge
  trees : List (Tree × Nat)
  front : Bytes
  back : Bytes
  stopped : Bool
  failed : Bool

/-- The state from which the script's moves count no more. -/
def Driver.stop {A : Type} (d : Driver A) : Driver A := { d with stopped := true }

/-- **The environment of `Prover.runFrom`**, a move at a time. A move that is the program's next
step does what `runFrom` does there: absorb the scalar, squeeze the challenge, search the nonce,
build the Merkle tree of the matrix and absorb its root, or name the opened positions, the
proof's bytes growing. Any other move stops the script's moves from counting, as does an opening
of a missing commitment, and a grind that finds no nonce fails. The rows a script sends are not
read: the trees hold them. -/
def drive {A : Type} : (q : Move Word) → StateT (Driver A) M q.Answer
  | .send x => fun d ↦ match d.stopped, d.program with
    | false, .read k => do
      let sponge ← absorb π d.sponge x dsObserve
      pure ((), { d with program := k x, sponge := sponge, front := d.front ++ x.toBytes })
    | _, _ => pure ((), d.stop)
  | .sample => fun d ↦ match d.stopped, d.program with
    | false, .sample k => do
      let (challenge, sponge) ← squeeze π d.sponge
      pure (challenge, { d with program := k challenge, sponge := sponge })
    | _, _ => pure ((0 : E), d.stop)
  | .grind => fun d ↦ match d.stopped, d.program with
    | false, .grind bits k => do
      match ← findNonceM π bits d.sponge fuel with
      | none => pure ((), { d with stopped := true, failed := true })
      | some n => do
        let (_, sponge) ← absorbNonce π d.sponge n
        pure ((), { d with program := k, sponge := sponge, front := d.front ++ n.toBytes })
    | _, _ => pure ((), d.stop)
  | .commit word => fun d ↦ match d.stopped, d.program with
    | false, .commit height _ row k => do
      let tree ← buildTreeM π height word
      let sp0 ← absorb π d.sponge (digestHalves tree.root).1 dsObserve
      let sp1 ← absorb π sp0 (digestHalves tree.root).2 dsObserve
      pure ((), { d with
        program := k, sponge := sp1, trees := d.trees ++ [(tree, row)]
        front := d.front ++ digestBytes tree.root })
    | _, _ => pure ((), d.stop)
  | .query => fun d ↦ match d.stopped, d.program with
    | false, .query i ps _ k => match d.trees[i]? with
      | none => pure ((0, []), d.stop)
      | some (tree, row) =>
        pure ((i, ps.map (· % 2 ^ tree.height)), { d with
          program := k ((ps.map (· % 2 ^ tree.height)).map tree.word)
          back := Tree.openingBytes { tree with word := fun x ↦ (tree.word x).take row } row ps ++
            d.back })
    | _, _ => pure ((0, []), d.stop)
  | .rows _ => fun d ↦ pure ((), d)

/-- **The proof of a state**: none if a grind found no nonce, and otherwise the rest of the
program run with no script, between the bytes so far. -/
def Driver.finish {A : Type} (B : Type) (d : Driver A) : M (Option Bytes) :=
  if d.failed then pure none
  else do
    let rest ← Prover.runFrom π fuel d.program (none : Option (Script B)) d.sponge d.trees
    pure (rest.map fun bytes ↦ d.front ++ bytes ++ d.back)

/-- Whether a script's next move is the program's next step. -/
private def meets {A B : Type} : Script B → PcsProgram A → Bool
  | .send _ _, .read _ => true
  | .sample _, .sample _ => true
  | .grind _, .grind _ _ => true
  | .commit _ _, .commit _ _ _ _ => true
  | .query _, .query _ _ _ _ => true
  | _, _ => false

/-- A script whose next move is not the program's next step runs as no script. -/
private theorem runFrom_of_not_meets {A B : Type} (P : PcsProgram A) (S : Script B)
    (h : meets S P = false) (sponge : Sponge) (trees : List (Tree × Nat)) :
    Prover.runFrom π fuel P (some S) sponge trees =
      Prover.runFrom π fuel P (none : Option (Script B)) sponge trees := by
  cases S <;> cases P <;>
    first | rfl | (simp only [Prover.runFrom, Script.afterQuery]; done) | simp [meets] at h

/-- Once the script's moves count no more, a move changes nothing. -/
private theorem drive_stopped {A : Type} (q : Move Word) (d : Driver A) (h : d.stopped = true) :
    ∃ r, (drive π fuel q).run d = pure (r, d) := by
  obtain ⟨program, sponge, trees, front, back, stopped, failed⟩ := d
  subst h
  cases q <;> exact ⟨_, rfl⟩

/-- Once the script's moves count no more, the script changes nothing. -/
private theorem interp_stopped [LawfulMonad M] {A α : Type}
    (c : Rpm.Free (Move Word) Move.Answer α) (d : Driver A) (h : d.stopped = true) :
    ∃ a, (c.interp (drive π fuel)).run d = pure (a, d) := by
  induction c with
  | pure a => exact ⟨a, rfl⟩
  | query q k ih =>
    obtain ⟨r, hr⟩ := drive_stopped π fuel q d h
    obtain ⟨a, ha⟩ := ih r
    exact ⟨a, by rw [Rpm.Free.interp, StateT.run_bind, hr, pure_bind, ha]⟩

/-- A script whose first move stops its moves from counting ends in the stopped state. -/
private theorem run_of_first_stop [LawfulMonad M] {A α : Type} (B : Type) (q : Move Word)
    (k : q.Answer → Rpm.Free (Move Word) Move.Answer α) (d : Driver A) (r : q.Answer)
    (hq : (drive π fuel q).run d = pure (r, d.stop)) :
    (((Rpm.Free.query q k).interp (drive π fuel)).run d >>= fun r ↦ r.2.finish π fuel B) =
      d.stop.finish π fuel B := by
  obtain ⟨a, ha⟩ := interp_stopped π fuel (k r) d.stop rfl
  rw [Rpm.Free.interp, StateT.run_bind, hq, pure_bind, ha, pure_bind]

/-- A script whose next move is not the program's next step: the program runs with no script. -/
private theorem interp_of_not_meets [LawfulMonad M] {A B : Type} (S : Script B)
    (P : PcsProgram A) (h : meets S P = false) (words : List Word) (sponge : Sponge)
    (trees : List (Tree × Nat)) (front back : Bytes) :
    (((S.moves id words).interp (drive π fuel)).run ⟨P, sponge, trees, front, back, false, false⟩
        >>= fun r ↦ r.2.finish π fuel B) =
      Driver.finish π fuel B ⟨P, sponge, trees, front, back, false, false⟩ := by
  cases S with
  | ret a => exact pure_bind _ _
  | send x k =>
    exact run_of_first_stop π fuel B (.send x) _ _ ()
      (by cases P <;> first | rfl | simp [meets] at h)
  | sample k =>
    exact run_of_first_stop π fuel B .sample _ _ (0 : E)
      (by cases P <;> first | rfl | simp [meets] at h)
  | grind k =>
    exact run_of_first_stop π fuel B .grind _ _ ()
      (by cases P <;> first | rfl | simp [meets] at h)
  | commit word k =>
    exact run_of_first_stop π fuel B (.commit word) _ _ ()
      (by cases P <;> first | rfl | simp [meets] at h)
  | query k =>
    exact run_of_first_stop π fuel B .query _ _ ((0, []) : Nat × List Nat)
      (by cases P <;> first | rfl | simp [meets] at h)

private theorem drive_send {A : Type} (x : E) (k' : E → PcsProgram A) (sponge : Sponge)
    (trees : List (Tree × Nat)) (front back : Bytes) :
    (drive π fuel (.send x)).run ⟨.read k', sponge, trees, front, back, false, false⟩ =
      (absorb π sponge x dsObserve >>= fun sponge' ↦
        pure ((), ⟨k' x, sponge', trees, front ++ x.toBytes, back, false, false⟩) :
        M (Move.Answer (Move.send x : Move Word) × Driver A)) := rfl

private theorem drive_sample {A : Type} (k' : E → PcsProgram A) (sponge : Sponge)
    (trees : List (Tree × Nat)) (front back : Bytes) :
    (drive π fuel .sample).run ⟨.sample k', sponge, trees, front, back, false, false⟩ =
      (squeeze π sponge >>= fun p ↦
        pure (p.1, ⟨k' p.1, p.2, trees, front, back, false, false⟩) :
        M (Move.Answer (Move.sample : Move Word) × Driver A)) := rfl

private theorem drive_grind {A : Type} (bits : Nat) (k' : PcsProgram A) (sponge : Sponge)
    (trees : List (Tree × Nat)) (front back : Bytes) :
    (drive π fuel .grind).run ⟨.grind bits k', sponge, trees, front, back, false, false⟩ =
      (findNonceM π bits sponge fuel >>= fun r ↦ match r with
        | none => pure ((), ⟨.grind bits k', sponge, trees, front, back, true, true⟩)
        | some n => absorbNonce π sponge n >>= fun p ↦
          pure ((), ⟨k', p.2, trees, front ++ n.toBytes, back, false, false⟩) :
        M (Move.Answer (Move.grind : Move Word) × Driver A)) := rfl

private theorem drive_commit {A : Type} (word : Word) (height width row : Nat)
    (k' : PcsProgram A) (sponge : Sponge) (trees : List (Tree × Nat)) (front back : Bytes) :
    (drive π fuel (.commit word)).run
        ⟨.commit height width row k', sponge, trees, front, back, false, false⟩ =
      (buildTreeM π height word >>= fun tree ↦
        absorb π sponge (digestHalves tree.root).1 dsObserve >>= fun sp0 ↦
          absorb π sp0 (digestHalves tree.root).2 dsObserve >>= fun sp1 ↦
            pure ((), ⟨k', sp1, trees ++ [(tree, row)], front ++ digestBytes tree.root, back,
              false, false⟩) :
        M (Move.Answer (Move.commit word) × Driver A)) := rfl

private theorem drive_query {A : Type} (i : Nat) (ps : List Nat)
    (complete : Nat → List K → List K) (k' : List (List K) → PcsProgram A) (sponge : Sponge)
    (trees : List (Tree × Nat)) (front back : Bytes) :
    (drive π fuel .query).run ⟨.query i ps complete k', sponge, trees, front, back, false, false⟩ =
      (match trees[i]? with
      | none => pure ((0, []), ⟨.query i ps complete k', sponge, trees, front, back, true, false⟩)
      | some (tree, row) =>
        pure ((i, ps.map (· % 2 ^ tree.height)),
          ⟨k' ((ps.map (· % 2 ^ tree.height)).map tree.word), sponge, trees, front,
            Tree.openingBytes { tree with word := fun x ↦ (tree.word x).take row } row ps ++ back,
            false, false⟩) :
        M (Move.Answer (Move.query : Move Word) × Driver A)) := rfl

private theorem drive_rows {A : Type} (opened : List (List K)) (d : Driver A) :
    (drive π fuel (.rows opened)).run d =
      (pure ((), d) : M (Move.Answer (Move.rows opened : Move Word) × Driver A)) := rfl

/-- `runFrom_eq_interp` from any bytes so far. -/
private theorem runFrom_eq_interp_aux [LawfulMonad M] {A B : Type} (S : Script B) :
    ∀ (P : PcsProgram A) (sponge : Sponge) (trees : List (Tree × Nat)) (front back : Bytes),
      (Prover.runFrom π fuel P (some S) sponge trees >>= fun rest ↦
          pure (rest.map fun bytes ↦ front ++ bytes ++ back)) =
        ((S.moves id (trees.map (·.1.word))).interp (drive π fuel)).run
            ⟨P, sponge, trees, front, back, false, false⟩ >>=
          fun r ↦ r.2.finish π fuel B := by
  induction S with
  | ret a =>
    intro P sponge trees front back
    rw [runFrom_of_not_meets π fuel P _ rfl]
    exact (interp_of_not_meets π fuel _ P rfl _ sponge trees front back).symm
  | send x k ih =>
    intro P sponge trees front back
    by_cases h : meets (.send x k) P = false
    · rw [runFrom_of_not_meets π fuel P _ h]
      exact (interp_of_not_meets π fuel _ P h _ sponge trees front back).symm
    · cases P <;> try exact absurd rfl h
      rename_i k'
      simp only [Prover.runFrom, Script.msgOf, Script.afterSend, Script.moves, Rpm.Free.interp,
        StateT.run_bind, drive_send, bind_assoc, pure_bind]
      refine bind_congr fun sponge' ↦ ?_
      rw [← ih (k' x) sponge' trees (front ++ x.toBytes) back]
      simp only [Option.map_map, Function.comp_def, List.append_assoc]
  | sample k ih =>
    intro P sponge trees front back
    by_cases h : meets (.sample k) P = false
    · rw [runFrom_of_not_meets π fuel P _ h]
      exact (interp_of_not_meets π fuel _ P h _ sponge trees front back).symm
    · cases P <;> try exact absurd rfl h
      rename_i k'
      simp only [Prover.runFrom, Script.afterSample, Script.moves, Rpm.Free.interp,
        StateT.run_bind, drive_sample, bind_assoc, pure_bind]
      refine bind_congr fun p ↦ ?_
      exact ih p.1 (k' p.1) p.2 trees front back
  | grind k ih =>
    intro P sponge trees front back
    by_cases h : meets (.grind k) P = false
    · rw [runFrom_of_not_meets π fuel P _ h]
      exact (interp_of_not_meets π fuel _ P h _ sponge trees front back).symm
    · cases P <;> try exact absurd rfl h
      rename_i bits k'
      simp only [Prover.runFrom, Script.afterGrind, Script.moves, Rpm.Free.interp,
        StateT.run_bind, drive_grind, bind_assoc]
      refine bind_congr fun r ↦ ?_
      cases r with
      | none =>
        obtain ⟨a, ha⟩ := interp_stopped π fuel (k.moves id (trees.map (·.1.word)))
          (⟨.grind bits k', sponge, trees, front, back, true, true⟩ : Driver A) rfl
        simp only [pure_bind, ha, Driver.finish, Option.map_none, ↓reduceIte]
      | some n =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun p ↦ ?_
        rw [← ih k' p.2 trees (front ++ n.toBytes) back]
        simp only [Option.map_map, Function.comp_def, List.append_assoc]
  | commit word k ih =>
    intro P sponge trees front back
    by_cases h : meets (.commit word k) P = false
    · rw [runFrom_of_not_meets π fuel P _ h]
      exact (interp_of_not_meets π fuel _ P h _ sponge trees front back).symm
    · cases P <;> try exact absurd rfl h
      rename_i height width row k'
      simp only [Prover.runFrom, Script.wordOf, Script.afterCommit, Script.moves,
        Rpm.Free.interp, StateT.run_bind, drive_commit, buildTreeM, bind_assoc, pure_bind, id_eq]
      refine bind_congr fun leaves ↦ bind_congr fun levels ↦ bind_congr fun sp0 ↦
        bind_congr fun sp1 ↦ ?_
      have h' := ih k' sp1 (trees ++ [(⟨height, word, levels.toArray⟩, row)])
        (front ++ digestBytes (Tree.root ⟨height, word, levels.toArray⟩)) back
      simp only [List.map_append, List.map_cons, List.map_nil] at h'
      rw [← h']
      simp only [Option.map_map, Function.comp_def, List.append_assoc]
  | query k ih =>
    intro P sponge trees front back
    by_cases h : meets (.query k) P = false
    · rw [runFrom_of_not_meets π fuel P _ h]
      exact (interp_of_not_meets π fuel _ P h _ sponge trees front back).symm
    · cases P <;> try exact absurd rfl h
      rename_i i ps complete k'
      cases ht : trees[i]? with
      | none =>
        have hq : (drive π fuel .query).run
            ⟨.query i ps complete k', sponge, trees, front, back, false, false⟩ =
            pure ((0, []), Driver.stop
              ⟨.query i ps complete k', sponge, trees, front, back, false, false⟩) := by
          rw [drive_query, ht]
          rfl
        rw [show (Script.query k).moves id (trees.map (·.1.word)) = Rpm.Free.query .query _
          from rfl, run_of_first_stop π fuel B .query _ _ _ hq]
        simp only [Prover.runFrom, ht, Driver.finish, Driver.stop]
        rfl
      | some treeRow =>
        obtain ⟨tree, row⟩ := treeRow
        have hword : (trees.map (·.1.word)).getD i (fun _ ↦ []) = tree.word := by
          simp [List.getD_eq_getElem?_getD, ht]
        simp only [Prover.runFrom, ht, Script.afterQuery, Script.moves, Rpm.Free.interp,
          StateT.run_bind, drive_query, drive_rows, bind_assoc, pure_bind, hword, List.map_map,
          Function.comp_def]
        rw [← ih _ (k' (ps.map fun x ↦ tree.word (x % 2 ^ tree.height))) sponge trees front
          (Tree.openingBytes { tree with word := fun x ↦ (tree.word x).take row } row ps ++ back)]
        simp only [Option.map_map, Function.comp_def, List.append_assoc]

/-- **`Prover.runFrom` is the script's moves interpreted in `drive`**, from the program, the
sponge and the trees, the script holding the trees' matrices: the proof is that of the last state
(`Driver.finish`). The run reads the script through its moves alone, a scalar or a matrix at a
time, and each matrix through its Merkle tree and its opened rows. -/
theorem runFrom_eq_interp [LawfulMonad M] {A B : Type} (P : PcsProgram A) (S : Script B)
    (sponge : Sponge) (trees : List (Tree × Nat)) :
    Prover.runFrom π fuel P (some S) sponge trees =
      ((S.moves id (trees.map (·.1.word))).interp (drive π fuel)).run
          ⟨P, sponge, trees, [], [], false, false⟩ >>=
        fun r ↦ r.2.finish π fuel B := by
  rw [← runFrom_eq_interp_aux π fuel S P sponge trees [] []]
  simp

end Driver

end LeanPcs

end
