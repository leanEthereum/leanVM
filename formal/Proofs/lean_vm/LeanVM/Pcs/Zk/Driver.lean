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
  run `Script.iopRun`, so those of the honest prover are `iopMessages`.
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
  sorry -- TODO(WP6)

end Driver

end LeanPcs

end
