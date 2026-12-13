/-
  Iop.RoundByRound.Strategy

  Interactive provers of verifier programs: the strategy's moves as functions of the history, the
  interactive run against challenges given as a function of the history, and its shapes.
-/

module

public import Spec.Iop.Verifier.Interact
public import Theory.Iop.Verifier.RoundByRound
public import Iop.RoundByRound.Prog

/-!
# Interactive strategies

An interactive prover is a `Strategy`: the scalar it sends and the word it commits, each a
function of the history so far. `Strategy.runFrom` is the interactive run against challenges given
as a function of the history, every opening answered from the committed words (`answer`);
`Strategy.ShapedFrom` says the run is shaped (each word it commits fits its commitment, `RowShaped`,
and each opening's positions are leaves, `PositionsInRange`), `Strategy.AcceptsFrom` that it wins
for every choice of the remaining challenges. The compiled honest prover that follows a
strategy through the Fiat-Shamir sponge is `Snark/Sponge/Prover.lean`'s.
-/

namespace Iop

open Common.Parameters

@[expose] public section

/-! ## The interactive honest prover -/

/-- An interactive prover: the scalar it sends at a `read` node and the word it commits at a
`commit` node, each from the history so far. -/
structure Strategy where
  /-- The scalar sent at a `read` node. -/
  msg : List Ev → E
  /-- The word committed at a `commit` node. -/
  word : List Ev → Word
  /-- Whether the proof of work at a `grind` node takes only a nonce whose challenge lies outside
  `K` (`nonceUsable`, `grind_sample`). -/
  outsideK : List Ev → Bool := fun _ ↦ false

namespace Strategy

/-- The interactive run of a program from a history, against the challenges `chal`: the
strategy's moves, the challenge at each `sample`, a passed proof of work at each `grind`, and the
rows the committed words give at each `query`; `none` on rejection or on an opening of a missing
commitment. -/
def runFrom (S : Strategy) (chal : List Ev → E) {α : Type} : VerifierProgram α → List Ev → Option α
  | .ret a, _ => some a
  | .fail, _ => none
  | .read k, h => S.runFrom chal (k (S.msg h)) (h ++ [Ev.read (S.msg h)])
  | .sample k, h => S.runFrom chal (k (chal h)) (h ++ [Ev.sample (chal h)])
  | .grind b k, h => S.runFrom chal k (h ++ [Ev.grind b])
  | .commit ht w _ k, h => S.runFrom chal k (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, h => match answer h i ps with
    | some rows => S.runFrom chal (k rows) (h ++ [Ev.query rows])
    | none => none

/-- The interactive run from a history, against the challenges `chal`, is shaped: each word the
strategy commits fits its `commit` node (`RowShaped`), and each opening's positions are leaves of
its commitment (`PositionsInRange`). -/
def ShapedFrom (S : Strategy) (chal : List Ev → E) {α : Type} : VerifierProgram α → List Ev → Prop
  | .ret _, _ => True
  | .fail, _ => True
  | .read k, h => S.ShapedFrom chal (k (S.msg h)) (h ++ [Ev.read (S.msg h)])
  | .sample k, h => S.ShapedFrom chal (k (chal h)) (h ++ [Ev.sample (chal h)])
  | .grind b k, h => S.ShapedFrom chal k (h ++ [Ev.grind b])
  | .commit ht w r k, h =>
    RowShaped w r (S.word h) ∧ S.ShapedFrom chal k (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, h => match answer h i ps with
    | some rows => PositionsInRange h i ps ∧ S.ShapedFrom chal (k rows) (h ++ [Ev.query rows])
    | none => True

/-- The strategy wins from a history for every choice of the remaining challenges: the
program accepts, every committed word fits its commitment, and every opening is answered, at
positions that are leaves. -/
def AcceptsFrom (S : Strategy) : VerifierProgram Bool → List Ev → Prop
  | .ret b, _ => b = true
  | .fail, _ => False
  | .read k, h => S.AcceptsFrom (k (S.msg h)) (h ++ [Ev.read (S.msg h)])
  | .sample k, h => ∀ c, S.AcceptsFrom (k c) (h ++ [Ev.sample c])
  | .grind b k, h => S.AcceptsFrom k (h ++ [Ev.grind b])
  | .commit ht w r k, h =>
    RowShaped w r (S.word h) ∧ S.AcceptsFrom k (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, h =>
    ∃ rows, answer h i ps = some rows ∧ PositionsInRange h i ps ∧
      S.AcceptsFrom (k rows) (h ++ [Ev.query rows])

end Strategy

/-- The interactive run of a program from the empty history. -/
def runI {α : Type} (P : VerifierProgram α) (S : Strategy) (chal : List Ev → E) : Option α :=
  S.runFrom chal P []

/-- The interactive run of a program is shaped (`Strategy.ShapedFrom`). -/
def shapedI {α : Type} (P : VerifierProgram α) (S : Strategy) (chal : List Ev → E) : Prop :=
  S.ShapedFrom chal P []

end
end Iop
