/-
  Snark.Statement.Compiler.PaperIop

  WHIR's compiler (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586, Construction 7.4 and
  Theorem 7.5) returning an interactive oracle proof: a linear Σ-IOP per statement, sound as a
  claim reduction, compiled with a polynomial commitment scheme in WHIR's sense to an `Iop`
  round-by-round knowledge sound with WHIR's extractor, and complete.
-/

module

public import Snark.Statement.Compiler.Paper
public import Iop.Statement.Interface.ClaimReduction
public import Iop.Statement.Interface.Iop

/-!
# The compiler, returning an IOP

**A linear PIOP** (`LinearPiop X W`) gives, per statement `x`, a linear Σ-IOP from no statement (`LinearSigmaIop Unit`, `Iop.Statement.Interface.ClaimReduction`) on a stack of `stackLog x` variables committed at rate `rate x`, the stacks it is sound for (`Valid x`), a decoder of witnesses from stacks and an encoder back, the honest script on a stack, and the relation.

**The compiled IOP** (`LinearPiop.compile P C`) has the verifier `compile C (P.lsi x).toReduction (stackLog x) (rate x)` (`Compiler/Iop.lean`: the root, its out-of-domain sample, the reduction, the opening), accepting where it returns; its prover is the compiled prover on the witness's stack (`compiledProver`), and its relation the PIOP's.

* `CompiledIopKnowledgeSound` (WHIR Theorem 7.5): for a scheme in WHIR's sense with the list decoder `dec` (`PolyCommitment.PaperSound`), admissible sizes, a linear Σ-IOP sound as a claim reduction from `Valid` to its stack claims holding (`ClaimReduction.Sound` after any history with a commitment, start error `L`, error `ε`, the opening's lead as allowance) returning fewer than `C.maxClaims` claims with multiaffine weights, `C.err ≤ ε`, an out-of-domain error below `1`, proofs of work of at most `64` bits, and every valid stack decoding to a witness, the compiled IOP is round-by-round knowledge sound (`Iop.KnowledgeSound`) with WHIR's extractor followed by the decoder and the errors `paperErrors` (`Compiler/Paper.lean`).
* `CompiledIopComplete`: for a complete scheme, if on every witness the linear Σ-IOP is complete from the witness's stack to fewer than `C.maxClaims` claims with multilinear weights holding of it, the compiled IOP is complete.
-/

@[expose] public section

namespace Snark

open LeanVM.Parameters Iop Iop.EndToEnd
open Iop.EndToEnd.Front (oodError)
open Iop.Prover (Script)

/-- **A linear PIOP**: per statement, a linear Σ-IOP on a stack of `stackLog x` variables at rate
`rate x`, the stacks it is sound for, a witness decoder and encoder, the honest script on a
stack, and the relation. -/
structure LinearPiop (X : Type) (W : X → Type) where
  /-- The stack's variables. -/
  stackLog : X → ℕ
  /-- The commitment's rate parameter. -/
  rate : X → ℕ
  /-- The linear Σ-IOP. -/
  lsi : X → LinearSigmaIop Unit
  /-- The stacks it is sound for. -/
  Valid : (x : X) → Column (stackLog x) → Prop
  /-- The witness of a stack. -/
  decode : (x : X) → Column (stackLog x) → Option (W x)
  /-- The stack of a witness. -/
  encode : (x : X) → W x → Column (stackLog x)
  /-- The honest script on a stack. -/
  script : (x : X) → Column (stackLog x) → Script Unit
  /-- The relation. -/
  rel : (x : X) → W x → Prop

namespace LinearPiop

variable {X : Type} {W : X → Type} (P : LinearPiop X W)

/-- **The compiled IOP** with the scheme `C`: the compiled verifier, accepting where it returns,
and the compiled prover on the witness's stack. -/
def compile (C : PolyCommitment) : Iop X W where
  verifier x := (Snark.compile C (P.lsi x).toReduction (P.stackLog x) (P.rate x)).bind
    fun _ ↦ .ret true
  prover x w := compiledProver C (P.lsi x).toReduction (P.stackLog x) (P.rate x) (P.encode x w)
    (P.script x (P.encode x w))
  rel := P.rel

end LinearPiop

/-- **The compiled IOP is round-by-round knowledge sound** (WHIR Theorem 7.5), for every scheme in
WHIR's sense: see the module docstring. -/
def CompiledIopKnowledgeSound : Prop :=
  ∀ {X : Type} {W : X → Type} (C : PolyCommitment) (dec : ListDecoder), C.PaperSound dec →
    ∀ (P : LinearPiop X W) (ε L : ENNReal), (∀ x, C.Admissible (P.stackLog x) (P.rate x)) →
      (∀ x, (P.lsi x).Sound (fun h ↦ commits h ≠ []) (fun _ q ↦ P.Valid x q)
        (StackClaims (P.stackLog x)) L ε (C.lead (P.stackLog x) (P.rate x) C.maxClaims)) →
      (∀ x l cs, ((P.lsi x).prog ()).after l = some (.ret cs) →
        cs.length < C.maxClaims ∧ ∀ c ∈ cs, IsMultiaffine (P.stackLog x) c.1) →
      C.err ≤ ε → (∀ x, oodError (C.listMax (P.stackLog x) (P.rate x)) (P.stackLog x) < 1) →
      (∀ x l b k, (Snark.compile C (P.lsi x).toReduction (P.stackLog x) (P.rate x)).after l =
        some (.grind b k) → b ≤ 64) →
      (∀ x q, P.Valid x q → ∃ w, P.decode x q = some w ∧ P.rel x w) →
      (P.compile C).KnowledgeSound (fun x ↦ paperErrors C (P.stackLog x) (P.rate x) L ε)
        fun x h ↦ (paperExtractor C dec (P.stackLog x) (P.rate x) h).bind (P.decode x)

/-- **The compiled IOP is complete**, for every complete scheme: see the module docstring. -/
def CompiledIopComplete : Prop :=
  ∀ {X : Type} {W : X → Type} (C : PolyCommitment), C.Complete → ∀ (P : LinearPiop X W),
    (∀ x, C.Admissible (P.stackLog x) (P.rate x)) →
    (∀ x w, P.rel x w → (P.lsi x).Complete (fun _ q ↦ q = P.encode x w)
      (fun cs q ↦ cs.length < C.maxClaims ∧
        ∀ c ∈ cs, IsMultilinearFn (P.stackLog x) c.1 ∧ StackClaim.Holds (P.stackLog x) c q)
      fun _ q ↦ P.script x q) →
    (P.compile C).Complete

end Snark

end
