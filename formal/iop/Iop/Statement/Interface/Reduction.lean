/-
  Iop.Statement.Interface.Reduction

  A polynomial IOP on one committed stack, as a scalar-only reduction to stack claims: its
  round-by-round knowledge soundness and its completeness.
-/

module

public import Iop.Statement.Verifier.RoundByRound
public import Iop.Statement.Stack

/-!
# Polynomial IOPs as reductions

The oracle is one stack `q : Column μ`, the values of a multilinear on the cube. A query is a weight `w`, answered by `Σ_x w(x)·q(x)`; a `StackClaim` `(w, t)` is a query with its claimed answer `t`. A polynomial IOP is given as a **reduction** (`Reduction`): a public-coin verifier program that exchanges scalars, challenges and proofs of work only (`ScalarOnly`: no commitment and no opening) and returns the claims its run reduces to; the ideal verifier accepts a run returning `cs` when every claim of `cs` holds of `q`.

* **Knowledge soundness** (`Reduction.Sound J μ Valid ε L τ`), round by round, relative to a relation `Valid` on stacks: for every set `S` of at most one stack, none valid, and every lead `T ≤ τ` of the program run after it, a specification (`Spec`) of the reduction from any history after a commitment, every group of challenges within `ε` after its grind, lead `L`, follower's lead `T`, ending in doom only with fewer than `J` claims, with multiaffine weights, some of them false of every stack of `S` (`Refutes`).
* **Completeness** (`Reduction.Complete J μ q S`): the honest script `S` makes the reduction return, after any history and for every choice of the challenges, fewer than `J` claims with multilinear weights, all holding of `q`.
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Prover (Script)

/-- **A scalar-only program**: every node is a return, a rejection, a prover's scalar, a challenge
or a proof of work; it commits nothing and opens nothing. -/
inductive ScalarOnly {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : ScalarOnly (.ret a)
  | fail : ScalarOnly .fail
  | read {k : E → VerifierProgram α} : (∀ x, ScalarOnly (k x)) → ScalarOnly (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, ScalarOnly (k c)) → ScalarOnly (.sample k)
  | grind (bits : ℕ) {k : VerifierProgram α} : ScalarOnly k → ScalarOnly (.grind bits k)

/-- **A polynomial IOP on one committed stack, as a reduction**: a scalar-only public-coin verifier
program returning the stack claims its run reduces to. -/
structure Reduction where
  /-- The verifier's program, returning the claims. -/
  prog : VerifierProgram (List StackClaim)
  /-- It reaches the stack only through the claims it returns. -/
  scalarOnly : ScalarOnly prog

/-- **Every stack of `S` violates one of the claims `cs`.** -/
def Refutes (μ : ℕ) (S : Set (Column μ)) (cs : List StackClaim) : Prop :=
  ∀ q ∈ S, ∃ c ∈ cs, ¬ StackClaim.Holds μ c q

/-- **The reduction is knowledge sound, round by round**, for the relation `Valid` on stacks of `μ`
variables: for every finite set `S` of at most one stack, none valid, and every lead `T ≤ τ` of
what follows, from any history after a commitment, every group of challenges escapes doom within
`ε` after its grind, with lead `L`, and where the reduction returns in doom its claims are fewer
than `J`, with multiaffine weights, some of them false of every stack of `S`. -/
def Reduction.Sound (P : Reduction) (J μ : ℕ) (Valid : Column μ → Prop) (ε L τ : ENNReal) :
    Prop :=
  ∀ S : Set (Column μ), S.Finite → S.ncard ≤ 1 → (∀ q ∈ S, ¬ Valid q) → ∀ T ≤ τ,
    Nonempty (Spec P.prog (fun h ↦ commits h ≠ [])
      (fun cs _ ↦ cs.length < J ∧ (∀ c ∈ cs, IsMultiaffine μ c.1) ∧ Refutes μ S cs) ε L T)

/-- **The reduction is complete** on the stack `q` with the honest script `S`: after any history
and whatever the challenges, the run returns fewer than `J` claims, with multilinear weights, all
holding of `q`. -/
def Reduction.Complete (P : Reduction) (J μ : ℕ) (q : Column μ) (S : Script Unit) : Prop :=
  ∀ (chal : List Ev → E) (h : List Ev), ∃ cs, P.prog.interact chal S h = some cs ∧
    cs.length < J ∧ ∀ c ∈ cs, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q

end LeanVM.Protocol.Compiler

end
