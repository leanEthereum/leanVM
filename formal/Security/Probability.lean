module

public import Spec.Keccak

/-!
# Probability in the random-permutation model

The model's computations and their probabilities, in Lean alone. A computation is a tree of
queries (`Free`): it returns a value, or asks a query and continues with the answer. The model's
queries (`Query`) are coins, `π` and `π⁻¹` on Keccak states, and its computations are `Comp`. A
game is run (`run`) against the lazily sampled random permutation (`lazyPermutation`), which leaves
a tree of coins (`Coins`), and the probability of an event (`Pr`) is computed on that tree, in
`Rat`, every answer of a coin equally likely. `QueryCostAtMost` bounds the cost of the queries a
computation makes on every path.
-/

@[expose] public section

namespace Rpm

open LeanVM.Semantics (KeccakState)

/-! ## Computations that ask queries -/

/-- **A computation asking queries `q : Q`, each answered in `A q`**, that returns an `α`: it
returns `a` (`pure a`), or asks `q` and continues with the answer `r` as `k r` (`query q k`). The
free monad of the queries. -/
inductive Free (Q : Type) (A : Q → Type) (α : Type) where
  /-- Return `a`. -/
  | pure (a : α)
  /-- Ask `q`, then continue with `k` on its answer. -/
  | query (q : Q) (k : A q → Free Q A α)

namespace Free

variable {Q : Type} {A : Q → Type} {α β : Type}

/-- Sequencing: run `c`, then `f` on its value. -/
def bind : Free Q A α → (α → Free Q A β) → Free Q A β
  | pure a, f => f a
  | query q k, f => query q fun r ↦ bind (k r) f

instance : Monad (Free Q A) where
  pure := pure
  bind := bind

/-- Ask the query `q` and return its answer. -/
def ask (q : Q) : Free Q A (A q) := query q pure

/-- **The computation run in a monad `m`** that answers each query `q` by `answer q`. -/
def interp {m : Type → Type} [Monad m] (answer : (q : Q) → m (A q)) : Free Q A α → m α
  | pure a => Pure.pure a
  | query q k => answer q >>= fun r ↦ interp answer (k r)

/-- **The computation makes queries of total cost at most `budget` on every path**: whatever the
answers, the costs of the queries it asks, a query `q` costing `cost q`, add up to at most
`budget`. A worst-case count, not an expected one. -/
def QueryCostAtMost (cost : Q → Nat) : Free Q A α → Nat → Prop
  | pure _, _ => True
  | query q k, budget => cost q ≤ budget ∧ ∀ r, QueryCostAtMost cost (k r) (budget - cost q)

/-- **A computation's query cost before its continuation**: on every path the queries cost at most
`budget`, and the value `a` it returns with `rest` of the budget left satisfies `next a rest`. It
charges a computation that returns another computation, to be run after it, with that one's
queries too. -/
def QueryCostWithin (cost : Q → Nat) : Free Q A α → Nat → (α → Nat → Prop) → Prop
  | pure a, budget, next => next a budget
  | query q k, budget, next =>
    cost q ≤ budget ∧ ∀ r, QueryCostWithin cost (k r) (budget - cost q) next

end Free

/-! ## Coins and probabilities -/

/-- **A computation that flips coins**: a coin of `n` answers one of `0, …, n`, an element of
`Fin (n + 1)`, each with probability `1 / (n + 1)`. -/
abbrev Coins := Free Nat fun n ↦ Fin (n + 1)

/-- A coin of `n`: an element of `Fin (n + 1)`, uniform. -/
def coin (n : Nat) : Coins (Fin (n + 1)) := Free.ask n

open Classical in
/-- **The probability that `c` returns a value satisfying `p`**, every answer of each coin equally
likely: `1` or `0` at a returned value, the mean over the answers at a coin. `p` is decided
classically. -/
noncomputable def Pr {α : Type} (c : Coins α) (p : α → Prop) : Rat :=
  match c with
  | .pure a => if p a then 1 else 0
  | .query n k => (List.ofFn fun i ↦ Pr (k i) p).sum / (n + 1)

/-- **A uniform element of a list**: its element at a coin over its positions; `otherwise` when the
list is empty. -/
def uniformElementOr {α : Type} (otherwise : Coins α) : List α → Coins α
  | [] => otherwise
  | x :: xs => (fun i ↦ (x :: xs).get i) <$> coin xs.length

/-! ## The oracles of the model -/

/-- **A call of the permutation**: `π x` or `π⁻¹ y`, answered by a state. -/
inductive PermutationQuery where
  /-- The permutation at `x`, `π x`. -/
  | forward (x : KeccakState)
  /-- The inverse permutation at `y`, `π⁻¹ y`. -/
  | inverse (y : KeccakState)

/-- **A query of the random-permutation model**: a coin of `n`, or a call of the permutation. -/
inductive Query where
  /-- A coin of `n`, answered in `Fin (n + 1)`. -/
  | coin (n : Nat)
  /-- A call of the permutation, answered by a state. -/
  | permutation (q : PermutationQuery)

/-- The answers to a query: `Fin (n + 1)` to a coin of `n`, a state to a call of the permutation. -/
@[reducible] def Query.Answer : Query → Type
  | .coin n => Fin (n + 1)
  | .permutation _ => KeccakState

/-- **A computation in the random-permutation model**: it asks coins, `π` and `π⁻¹`, and nothing
else. -/
abbrev Comp := Free Query Query.Answer

/-- **Coins flipped in the model**: a computation of coins (`Coins`) asked as coin queries. -/
def liftCoins {α : Type} (c : Coins α) : Comp α :=
  c.interp fun n ↦ Free.ask (Query.coin n)

/-- A call `π x` of the permutation. -/
def queryPermutation (x : KeccakState) : Comp KeccakState :=
  Free.ask (Query.permutation (.forward x))

/-- **A log of the model**: every query a computation asks of the model with its answer, oldest
first: a coin of `n` with its value in `Fin (n + 1)`, a call `π x` with `π x`, a call `π⁻¹ y`
with `π⁻¹ y`. -/
abbrev Log : Type := List ((q : Query) × q.Answer)

/-- **A query recorded**: asked of the model, then appended with its answer to the log. -/
def recordQuery (q : Query) : StateT Log Comp q.Answer := fun log ↦
  (fun answer ↦ (answer, log ++ [⟨q, answer⟩])) <$> Free.ask q

/-- **The cost that counts permutation calls**: a call of `π` or `π⁻¹` costs one, a coin nothing. -/
def permutationCallCost : Query → Nat
  | .coin _ => 0
  | .permutation _ => 1

/-! ## The lazily sampled random permutation -/

/-- **State number `n`**: lane `j` holds bits `64 j` to `64 j + 63` of `n`. -/
def stateOfNat (n : Nat) : KeccakState := Vector.ofFn fun j ↦ UInt64.ofNat (n / 2 ^ (64 * j.val))

/-- The number of states, `2^1600`. -/
def stateCount : Nat := 2 ^ 1600

/-- **Every state**, in the order of their numbers `0, …, 2^1600 - 1`. -/
noncomputable def allStates : List KeccakState := (List.range stateCount).map stateOfNat

/-- **A uniform state outside `used`**: the `i`-th state outside `used` (in `allStates`' order), at
a coin `i` over their number. When `used` lists every state, a uniform state; the lazily sampled
permutation never needs it, a full range being a full domain. -/
noncomputable def freshState (used : List KeccakState) : Coins KeccakState :=
  uniformElementOr ((stateOfNat ∘ Fin.val) <$> coin (stateCount - 1)) (allStates.filter (· ∉ used))

/-- The edges `(x, π x)` of the permutation fixed so far, newest first. -/
abbrev Edges := List (KeccakState × KeccakState)

/-- **The lazily sampled random permutation**, its state the edges fixed so far. A coin is flipped.
A recorded point is answered from the edges; a fresh `π x` is a uniform state outside the current
range (`freshState`), recorded as the edge `(x, π x)`; a fresh `π⁻¹ y` is a uniform state outside
the current domain, recorded as the edge `(π⁻¹ y, y)`. -/
noncomputable def lazyPermutation : (q : Query) → StateT Edges Coins q.Answer
  | .coin n => StateT.lift (coin n)
  | .permutation (.forward x) => fun E ↦
    match List.lookup x E with
    | some y => pure (y, E)
    | none => (fun y ↦ (y, (x, y) :: E)) <$> freshState (E.map Prod.snd)
  | .permutation (.inverse y) => fun E ↦
    match List.lookup y (E.map Prod.swap) with
    | some x => pure (x, E)
    | none => (fun x ↦ (x, (x, y) :: E)) <$> freshState (E.map Prod.fst)

/-- **A game run against the lazily sampled random permutation**, from no edge: the coins it
leaves. -/
noncomputable def run {α : Type} (game : Comp α) : Coins α :=
  (game.interp lazyPermutation).run' []

end Rpm
