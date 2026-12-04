/-
  Iop.Statement.Interface.ClaimReduction

  Claim reductions: scalar-only public-coin programs from a statement to the statement it reduces
  to, their round-by-round soundness between relations on an oracle, their completeness, and their
  composition.
-/

module

public import Iop.Statement.Stack
public import Iop.Statement.Verifier.Knowledge

/-!
# Claim reductions

A **claim reduction** (`ClaimReduction X Y`) is a scalar-only public-coin verifier program from a statement `x : X` to the statement `y : Y` it reduces to: it exchanges scalars, challenges and proofs of work only (`ScalarOnly`: no commitment and no opening). The oracle `o : O` the statements speak of is part of the instance (as in WHIR's Σ-IOP, §7.2); relations (`ClaimRel O X`) between statements and the oracle are not fields, since one program is sound for several pairs of relations.

* **Soundness** (`ClaimReduction.Sound R Ctx In Out L ε τ`): for every statement `x` and oracle `o`, run after any history satisfying the context `Ctx`, the program is round-by-round sound (`RbrSoundRel`) from `In x o` to `Out · o`, with error `L` on the round it starts and `ε` on every later round, and the continuation error `τ`; every proof of work has at most `64` bits; and every round that may return covers the continuation error (`ContinuationCovers`). The context is what the reduction may assume of the history before it; a generic reduction takes it true, and soundness under one context gives it under any stronger one.
* **Completeness** (`ClaimReduction.Complete R InH OutH P`): the honest script `P x o` makes the program return, after any history and for every choice of the challenges, a statement satisfying `OutH · o` wherever `InH x o` holds.
* **Combinators**: `comp` runs one reduction after the other, `pure f` reduces by the function `f` with no interaction, `frame` carries a second statement through unchanged.
* **Linear Σ-IOPs** (`LinearSigmaIop X`): claim reductions to stack claims (`StackClaims`), WHIR §7.2's linear Σ-IOP with the one oracle a stack committed first. The oracle is one stack `q : Column μ`, the values of a multilinear on the cube; a query is a weight `w`, answered by `Σ_x w(x)·q(x)`, and a `StackClaim` `(w, t)` is a query with its claimed answer `t`. A polynomial IOP on one committed stack is a `LinearSigmaIop Unit`.
-/

@[expose] public section

namespace Iop

open Common.Parameters
open Iop.Prover (Script)

/-- **A scalar-only program**: every node is a return, a rejection, a prover's scalar, a challenge
or a proof of work; it commits nothing and opens nothing. -/
inductive ScalarOnly {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : ScalarOnly (.ret a)
  | fail : ScalarOnly .fail
  | read {k : E → VerifierProgram α} : (∀ x, ScalarOnly (k x)) → ScalarOnly (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, ScalarOnly (k c)) → ScalarOnly (.sample k)
  | grind (bits : ℕ) {k : VerifierProgram α} : ScalarOnly k → ScalarOnly (.grind bits k)

/-- A sequence of scalar-only programs is scalar-only. -/
theorem ScalarOnly.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : ScalarOnly p) (hf : ∀ a, ScalarOnly (f a)) : ScalarOnly (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind bits _ ih => exact .grind bits ih

/-- A relation between statements `X` and an oracle `O`. -/
abbrev ClaimRel (O X : Type) : Type := X → O → Prop

/-- **A claim reduction**: a scalar-only public-coin program from a statement to the statement it
reduces to. -/
structure ClaimReduction (X Y : Type) where
  /-- The verifier's program on a statement, returning the reduced statement. -/
  prog : X → VerifierProgram Y
  /-- It commits nothing and opens nothing. -/
  scalarOnly : ∀ x, ScalarOnly (prog x)

namespace ClaimReduction

variable {X Y Z W O : Type}

/-- **The rounds that may return are charged the continuation error**: from the empty history or
a prover move, where the round may return, the continuation error `τ` (capped at `1`), discounted
by the round's proof of work, is within the round's error, `L` on the first round and `ε` on the
others. -/
def ContinuationCovers (R : ClaimReduction X Y) (L ε τ : ENNReal) : Prop :=
  ∀ x l, (l = [] ∨ EndsMove l) → (R.prog x).MayReturnFrom l →
    grindDiscount l * min 1 τ ≤ if l = [] then L else ε

/-- **Soundness** of `R` from `In` to `Out` in the context `Ctx`: for every statement `x` and
oracle `o`, run after any history satisfying `Ctx`, the program is round-by-round sound from
`In x o` to `Out · o` with error `L` on the round it starts and `ε` on every later one, for the
continuation error `τ`; every proof of work has at most `64` bits, and the rounds that may return
cover the continuation error. -/
structure Sound (R : ClaimReduction X Y) (Ctx : List Ev → Prop) (In : ClaimRel O X)
    (Out : ClaimRel O Y) (L ε τ : ENNReal) : Prop where
  /-- Every proof of work has at most `64` bits. -/
  grind64 : ∀ x l b k, (R.prog x).after l = some (.grind b k) → b ≤ 64
  /-- The rounds that may return cover the continuation error. -/
  continuation : R.ContinuationCovers L ε τ
  /-- Round-by-round soundness after every history in the context. -/
  rbr : ∀ x o h₀, Ctx h₀ →
    RbrSoundRel (R.prog x) h₀ (In x o) (Out · o) (fun l ↦ if l = [] then L else ε) τ

/-- **Completeness** of `R` for the honest relations `InH`, `OutH` and the honest script `P`:
wherever `InH x o` holds, after any history and whatever the challenges, the run against `P x o`
returns a statement satisfying `OutH · o`. -/
def Complete (R : ClaimReduction X Y) (InH : ClaimRel O X) (OutH : ClaimRel O Y)
    (P : X → O → Script Unit) : Prop :=
  ∀ x o, InH x o → ∀ (chal : List Ev → E) (h : List Ev),
    ∃ y, (R.prog x).interact chal (P x o) h = some y ∧ OutH y o

/-- **Composition**: `R₁`, then `R₂` on the statement `R₁` returns. -/
def comp (R₁ : ClaimReduction X Y) (R₂ : ClaimReduction Y Z) : ClaimReduction X Z where
  prog x := (R₁.prog x).bind R₂.prog
  scalarOnly x := (R₁.scalarOnly x).bind R₂.scalarOnly

/-- **A reduction by a function**, with no interaction. -/
def pure (f : X → Y) : ClaimReduction X Y where
  prog x := .ret (f x)
  scalarOnly _ := .ret _

/-- **Framing**: `R` on the first statement, the second carried through unchanged. -/
def frame (R : ClaimReduction X Y) (W : Type) : ClaimReduction (X × W) (Y × W) where
  prog xw := (R.prog xw.1).bind fun y ↦ .ret (y, xw.2)
  scalarOnly xw := (R.scalarOnly xw.1).bind fun _ ↦ .ret _

end ClaimReduction

/-- **Every stack claim holds** of the stack. -/
def StackClaims (μ : ℕ) : ClaimRel (Column μ) (List StackClaim) :=
  fun cs q ↦ ∀ c ∈ cs, StackClaim.Holds μ c q

/-- **A linear Σ-IOP** (WHIR §7.2) with one oracle, a stack committed first, and its queries
deferred: a claim reduction to stack claims. -/
abbrev LinearSigmaIop (X : Type) : Type := ClaimReduction X (List StackClaim)

end Iop

end
