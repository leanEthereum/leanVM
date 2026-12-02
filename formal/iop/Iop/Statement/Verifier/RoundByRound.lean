/-
  Iop.Statement.Verifier.RoundByRound

  The round-by-round vocabulary of the verifier language: interactive histories, local runs of a
  sub-program, and the invalid-state and potential specification of its soundness contracts.
-/

module

public import Iop.Statement.Verifier.Script
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Operations

/-!
# Round-by-round specifications of verifier programs

The verifier language (`VerifierProgram`, `Iop.Statement.Verifier.Program`) has a second,
interactive reading: a public-coin protocol in which the prover sends field elements and whole
matrices (`Word`s), and the verifier draws uniform challenges and reads rows of the matrices
directly. A run is a history (`List Ev`). This module states that reading and the form of a
round-by-round soundness contract on it.

* `Ev`: an event of a run; `commits` the commitments of a history, `answer` the rows an opening
  reads from them (position `p` holds the row `word (p % 2^height)`, the reading the Merkle path
  gives a position).
* `VerifierProgram.after p l`: the program after the history `l`, each event of the kind the
  program expects; `VerifierProgram.Reach p h₀ l`: `l` is a local run of `p` started after the
  history `h₀`, every opening answered from the words committed so far and every committed word
  well shaped (`WellShaped`).
* `VerifierProgram.interact chal p S h`: the interactive run of `p` against a prover's script `S`
  (`Script.lean`) after the history `h`, the challenge drawn after a history
  `h'` being `chal h'`; completeness statements quantify over every `chal`, and
  `VerifierProgram.AlwaysAccepts p S` says `S` makes `p` accept for every `chal`.
* `VerifierProgram.MayReturnFrom p l`: the round from `l` may return, some events with no prover move among them leading from `l` to a return.
* `Spec p Pre Post εmax L T`: a specification of the sub-program `p` run after any history `h₀`.
  It carries an invalid-state predicate `Invalid h₀ l` on the local history ("the prover has
  lost"), the state function of [CCHLRR19] read as a predicate, and an escape potential
  `V h₀ l ≤ 1`, an upper bound on the probability, over the challenges still to come in the
  current group (the maximal run of challenges between two prover moves), that the group ends in a
  valid state, including the entry error of whatever runs after `p` when `p` returns within the
  group. The state is invalid at the start under `Pre` and prover moves preserve the invalid
  state; the potential is a supermartingale over challenges (`sample`), does not grow at openings
  (`query`), is `1` wherever the state is valid at the end of a group or at a return (`moveEnd`,
  `retEnd`), covers the continuation error `T` (capped at `1`) at a return in an invalid state
  (`retInvalid`), and at every boundary in an invalid state, discounted by the proof of work just
  passed (`grindBits`), is at most `εmax` (`bound`). The entry error `L` bounds the potential at
  the start under `Pre`; `Post` holds where `p` returns in an invalid state.

This is round-by-round soundness ([CCHLRR19]) with the challenges between two prover messages
taken together. The error a protocol holds its messages to is its own (the deployed verifier's,
`εmsg`, is `Pcs.Statement.Parameters`').
-/

namespace Iop

open Common.Parameters

@[expose] public section

variable {α : Type}

/-! ## Histories -/

/-- Every row of a word has `width` entries. -/
def WellShaped (width : ℕ) (word : Word) : Prop := ∀ p, (word p).length = width

/-- An event of an interactive run. -/
inductive Ev where
  /-- The prover sent the scalar `x`. -/
  | read (x : E)
  /-- The verifier drew the challenge `c`. -/
  | sample (c : E)
  /-- The prover passed (or skipped) a proof of work of `bits` bits. -/
  | grind (bits : ℕ)
  /-- The prover committed `word`, a matrix of `2^height` rows of `width` words. -/
  | commit (height width : ℕ) (word : Word)
  /-- The verifier opened rows and read `rows`. -/
  | query (rows : List (List K))

/-- The commitments of a history, in order, with their shapes. -/
def commits : List Ev → List (ℕ × ℕ × Word)
  | [] => []
  | Ev.commit h w word :: es => (h, w, word) :: commits es
  | _ :: es => commits es

/-- The rows the `i`-th commitment of `h` holds at `positions`, if there is such a commitment. -/
def answer (h : List Ev) (i : ℕ) (positions : List ℕ) : Option (List (List K)) :=
  (commits h)[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)

/-- The proof-of-work bits of the move that ends a history, `0` if it ends otherwise. -/
def grindBits (h : List Ev) : ℕ :=
  match h.getLast? with
  | some (Ev.grind b) => b
  | _ => 0

/-- A local history ends with a prover move. -/
def EndsMove (l : List Ev) : Prop :=
  match l.getLast? with
  | some (Ev.read _) => True
  | some (Ev.grind _) => True
  | some (Ev.commit _ _ _) => True
  | _ => False

/-! ## Local runs -/

namespace VerifierProgram

/-- The program after a history: follow the events, each of the kind the program expects. -/
def after : VerifierProgram α → List Ev → Option (VerifierProgram α)
  | p, [] => some p
  | read k, Ev.read x :: es => (k x).after es
  | sample k, Ev.sample c :: es => (k c).after es
  | grind b k, Ev.grind b' :: es => if b = b' then k.after es else none
  | commit h w k, Ev.commit h' w' _ :: es => if h = h' ∧ w = w' then k.after es else none
  | query _ _ k, Ev.query rows :: es => (k rows).after es
  | _, _ :: _ => none

/-- The node is a prover move: a read, a proof of work or a commitment. -/
def IsMove : VerifierProgram α → Prop
  | read _ => True
  | grind _ _ => True
  | commit _ _ _ => True
  | _ => False

/-- The runs of `p` started after the history `h₀`: local histories, every opening answered from
the words committed in `h₀` and before it in the run. -/
inductive Reach (p : VerifierProgram α) (h₀ : List Ev) : List Ev → Prop where
  | nil : Reach p h₀ []
  | read {l k} (x : E) : Reach p h₀ l → p.after l = some (read k) →
      Reach p h₀ (l ++ [Ev.read x])
  | sample {l k} (c : E) : Reach p h₀ l → p.after l = some (sample k) →
      Reach p h₀ (l ++ [Ev.sample c])
  | grind {l b k} : Reach p h₀ l → p.after l = some (grind b k) →
      Reach p h₀ (l ++ [Ev.grind b])
  | commit {l ht w k} (word : Word) : Reach p h₀ l → p.after l = some (commit ht w k) →
      WellShaped w word → Reach p h₀ (l ++ [Ev.commit ht w word])
  | query {l i ps k rows} : Reach p h₀ l → p.after l = some (query i ps k) →
      answer (h₀ ++ l) i ps = some rows → Reach p h₀ (l ++ [Ev.query rows])

open Classical in
/-- **The interactive run** of `p` against the prover's script `S` after the history `h`, the
verifier's challenge after a history `h'` being `chal h'`: a `read` meets a `send`, a `sample` a
`sample` (both receive `chal`), a proof of work a proof of work, a commitment a well-shaped
commitment, an opening the rows `answer` reads from the history. The program's result, or `none`
where the moves differ, a committed word is not well shaped, an opening reads no commitment, or
`p` fails. -/
noncomputable def interact {β : Type} (chal : List Ev → E) :
    VerifierProgram α → Iop.Prover.Script β → List Ev → Option α
  | ret a, _, _ => some a
  | read k, .send x S, h => interact chal (k x) S (h ++ [Ev.read x])
  | sample k, .sample S, h =>
    interact chal (k (chal h)) (S (chal h)) (h ++ [Ev.sample (chal h)])
  | grind b k, .grind _ S, h => interact chal k S (h ++ [Ev.grind b])
  | commit ht w k, .commit word S, h =>
    if WellShaped w word then interact chal k S (h ++ [Ev.commit ht w word]) else none
  | query i ps k, .query S, h =>
    match answer h i ps with
    | some rows => interact chal (k rows) (S rows) (h ++ [Ev.query rows])
    | none => none
  | _, _, _ => none

/-- **The script `S` always wins against `p`**: the interactive run of `p` against `S` from the
empty history accepts for every choice of the verifier's challenges, perfect interactive
completeness. -/
def AlwaysAccepts {β : Type} (p : VerifierProgram Bool) (S : Iop.Prover.Script β) : Prop :=
  ∀ chal : List Ev → E, p.interact chal S [] = some true

/-- **The round from `l` may return**: some events after `l` with no prover move among them (only
challenges and openings) reach a return of `p`. -/
def MayReturnFrom (p : VerifierProgram α) (l : List Ev) : Prop :=
  ∃ m a, (∀ e ∈ m, ¬ EndsMove [e]) ∧ p.after (l ++ m) = some (.ret a)

end VerifierProgram

/-! ## Specifications -/

/-- A **specification** of the sub-program `p`: see the module docstring. -/
structure Spec (p : VerifierProgram α) (Pre : List Ev → Prop) (Post : α → List Ev → Prop)
    (εmax L T : ENNReal) where
  /-- The invalid-state predicate, on the local history after `h₀`. -/
  Invalid : List Ev → List Ev → Prop
  /-- The escape potential. -/
  V : List Ev → List Ev → ENNReal
  /-- The potential is a probability bound. -/
  le_one : ∀ h₀ l, V h₀ l ≤ 1
  /-- The state is invalid at the start. -/
  start_invalid : ∀ h₀, Pre h₀ → Invalid h₀ []
  /-- The entry error. -/
  start_V : ∀ h₀, Pre h₀ → V h₀ [] ≤ L
  /-- A scalar preserves the invalid state. -/
  read : ∀ {h₀ l k} (x : E), p.Reach h₀ l → p.after l = some (.read k) → Invalid h₀ l →
    Invalid h₀ (l ++ [Ev.read x])
  /-- A proof of work preserves the invalid state. -/
  grind : ∀ {h₀ l b k}, p.Reach h₀ l → p.after l = some (.grind b k) → Invalid h₀ l →
    Invalid h₀ (l ++ [Ev.grind b])
  /-- A well-shaped commitment preserves the invalid state. -/
  commit : ∀ {h₀ l ht w k} (word : Word), p.Reach h₀ l → p.after l = some (.commit ht w k) →
    WellShaped w word → Invalid h₀ l → Invalid h₀ (l ++ [Ev.commit ht w word])
  /-- The potential is a supermartingale over a challenge. -/
  sample : ∀ {h₀ l k}, p.Reach h₀ l → p.after l = some (.sample k) →
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, V h₀ (l ++ [Ev.sample c]) ≤ V h₀ l
  /-- An opening does not raise the potential. -/
  query : ∀ {h₀ l i ps k rows}, p.Reach h₀ l → p.after l = some (.query i ps k) →
    answer (h₀ ++ l) i ps = some rows → V h₀ (l ++ [Ev.query rows]) ≤ V h₀ l
  /-- Before a prover move in a valid state, the potential is `1`. -/
  moveEnd : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → q.IsMove → ¬ Invalid h₀ l → 1 ≤ V h₀ l
  /-- At a return in a valid state, the potential is `1`. -/
  retEnd : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → ¬ Invalid h₀ l → 1 ≤ V h₀ l
  /-- At a return in an invalid state, the potential covers the continuation error. -/
  retInvalid : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → Invalid h₀ l → min 1 T ≤ V h₀ l
  /-- Returning in an invalid state gives the postcondition. -/
  post : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → Invalid h₀ l → Post a (h₀ ++ l)
  /-- At a boundary in an invalid state, the discounted potential is at most `εmax`. -/
  bound : ∀ {h₀ l}, p.Reach h₀ l → l ≠ [] → EndsMove l → Invalid h₀ l →
    (2 : ENNReal)⁻¹ ^ grindBits l * V h₀ l ≤ εmax

end
end Iop
