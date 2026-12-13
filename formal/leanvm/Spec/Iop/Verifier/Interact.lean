/-
  Spec.Iop.Verifier.Interact

  The interactive reading of the verifier language: histories, the program after a history, and the
  interactive run against a prover's script.
-/

module

public import Spec.Iop.Verifier.Script

/-!
# The interactive run of a verifier program

The verifier language (`VerifierProgram`, `Spec.Iop.Verifier.Program`) has a second,
interactive reading: a public-coin protocol in which the prover sends field elements and whole
matrices (`Word`s), and the verifier draws uniform challenges and reads rows of the matrices
directly. A run is a history (`List Ev`).

* `Ev`: an event of a run; `commits` the commitments of a history, `answer` the rows an opening
  reads from them (position `p` holds the row `word (p % 2^height)`, the reading the Merkle path
  gives a position). A word is of whole leaves; a commitment whose proofs carry `row` words of a
  leaf takes a word whose leaves are zero but for their last `row` words (`RowShaped`), and an
  opening reads positions below its commitment's `2^height` (`PositionsInRange`), as the compiled
  verifier reads them.
* `VerifierProgram.after p l`: the program after the history `l`, each event of the kind the
  program expects.
* `VerifierProgram.interact chal p S h`: the interactive run of `p` against a prover's script `S`
  (`Script.lean`) after the history `h`, the challenge drawn after a history
  `h'` being `chal h'`, every committed word shaped as its commitment's proofs carry it
  (`RowShaped`) and every opening in range (`PositionsInRange`); completeness statements
  quantify over every `chal`, and `VerifierProgram.AlwaysAccepts p S` says `S` makes `p` accept
  for every `chal`.

The round-by-round soundness contracts on this reading are `Theory/Iop/Verifier/RoundByRound.lean`'s.
-/

namespace Iop

open Common.Parameters

@[expose] public section

variable {α : Type}

/-! ## Histories -/

/-- Every row of a word has `width` entries. -/
def WellShaped (width : Nat) (word : Word) : Prop := ∀ p, (word p).length = width

/-- A word fits a commitment whose proofs carry `row` words of a leaf of `width`: the rows fit the
leaves, every leaf has `width` words, and its first `width - row` are zero, as the compiled
verifier rebuilds it. -/
structure RowShaped (width row : Nat) (word : Word) : Prop where
  le : row ≤ width
  wellShaped : WellShaped width word
  zeros : ∀ p, (word p).take (width - row) = List.replicate (width - row) 0

/-- An event of an interactive run. -/
inductive Ev where
  /-- The prover sent the scalar `x`. -/
  | read (x : E)
  /-- The verifier drew the challenge `c`. -/
  | sample (c : E)
  /-- The prover passed (or skipped) a proof of work of `bits` bits. -/
  | grind (bits : Nat)
  /-- The prover committed `word`, a matrix of `2^height` rows of `width` words. -/
  | commit (height width : Nat) (word : Word)
  /-- The verifier opened rows and read `rows`. -/
  | query (rows : List (List K))

/-- The commitments of a history, in order, with their shapes. -/
def commits : List Ev → List (Nat × Nat × Word)
  | [] => []
  | Ev.commit h w word :: es => (h, w, word) :: commits es
  | _ :: es => commits es

/-- The rows the `i`-th commitment of `h` holds at `positions`, if there is such a commitment. -/
def answer (h : List Ev) (i : Nat) (positions : List Nat) : Option (List (List K)) :=
  (commits h)[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)

/-- The positions are leaves of the `i`-th commitment of `h`: below its `2^height`. -/
def PositionsInRange (h : List Ev) (i : Nat) (positions : List Nat) : Prop :=
  ∀ c, (commits h)[i]? = some c → ∀ q ∈ positions, q < 2 ^ c.1

/-- The proof-of-work bits of the move that ends a history, `0` if it ends otherwise. -/
def grindBits (h : List Ev) : Nat :=
  match h.getLast? with
  | some (Ev.grind b) => b
  | _ => 0

/-! ## Local runs -/

namespace VerifierProgram

/-- The program after a history: follow the events, each of the kind the program expects. -/
def after : VerifierProgram α → List Ev → Option (VerifierProgram α)
  | p, [] => some p
  | read k, Ev.read x :: es => (k x).after es
  | sample k, Ev.sample c :: es => (k c).after es
  | grind b k, Ev.grind b' :: es => if b = b' then k.after es else none
  | commit h w _ k, Ev.commit h' w' _ :: es => if h = h' ∧ w = w' then k.after es else none
  | query _ _ k, Ev.query rows :: es => (k rows).after es
  | _, _ :: _ => none

open Classical in
/-- **The interactive run** of `p` against the prover's script `S` after the history `h`, the
verifier's challenge after a history `h'` being `chal h'`: a `read` meets a `send`, a `sample` a
`sample` (both receive `chal`), a proof of work a proof of work, a commitment a word of its shape
(`RowShaped`), an opening at positions in range the rows `answer` reads from the history. The
program's result, or `none` where the moves differ, a committed word is not of its shape, an
opening reads no commitment or a position out of range, or `p` fails. -/
noncomputable def interact {β : Type} (chal : List Ev → E) :
    VerifierProgram α → Iop.Prover.Script β → List Ev → Option α
  | ret a, _, _ => some a
  | read k, .send x S, h => interact chal (k x) S (h ++ [Ev.read x])
  | sample k, .sample S, h =>
    interact chal (k (chal h)) (S (chal h)) (h ++ [Ev.sample (chal h)])
  | grind b k, .grind _ S, h => interact chal k S (h ++ [Ev.grind b])
  | commit ht w r k, .commit word S, h =>
    if RowShaped w r word then interact chal k S (h ++ [Ev.commit ht w word]) else none
  | query i ps k, .query S, h =>
    match answer h i ps with
    | some rows =>
      if PositionsInRange h i ps then interact chal (k rows) (S rows) (h ++ [Ev.query rows])
      else none
    | none => none
  | _, _, _ => none

/-- **The script `S` always wins against `p`**: the interactive run of `p` against `S` from the
empty history accepts for every choice of the verifier's challenges, perfect interactive
completeness. -/
def AlwaysAccepts {β : Type} (p : VerifierProgram Bool) (S : Iop.Prover.Script β) : Prop :=
  ∀ chal : List Ev → E, p.interact chal S [] = some true

end VerifierProgram

end
end Iop
