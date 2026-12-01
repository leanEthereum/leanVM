/-
  Snark.Statement.Compiler.Iop

  The polynomial IOP compiler over any polynomial commitment scheme: a polynomial IOP on one
  committed stack, as a scalar-only reduction to stack claims (`Iop.Statement.Interface.Reduction`),
  compiled with the scheme's commitment, the root's out-of-domain sample and the scheme's opening;
  the compiled IOP's knowledge soundness and completeness from the scheme's contracts
  (`Iop.Statement.Interface.PolyCommitment`).
-/

module

public import Iop.Statement.Interface.PolyCommitment
public import Iop.Statement.Interface.Reduction

/-!
# Compiling a polynomial IOP with a polynomial commitment scheme

**The polynomial IOP** is a reduction on one committed stack (`Reduction`, `Iop.Statement.Interface.Reduction`), knowledge sound round by round (`Reduction.Sound J μ Valid ε L τ`) and complete (`Reduction.Complete J μ q S`). The bound `τ` of its soundness is the follower's: the compiled verifier runs the opening right after the reduction, whose batching may draw its first challenge in the reduction's last group, so the reduction's certificate carries the opening's lead (`PolyCommitment.lead`) under its last grind.

**The compiled IOP** (`compile C P μ R`, for a scheme `C` and a reduction `P`): the scheme's
commitment (`C.commit μ R`), the root's out-of-domain sample (`oodSample C.oodGrind μ`: a grind,
a point `z ∈ E^μ`, the prover's value `y`, the claim `oodClaim z y` of weight `eq(z, ·)`), the
reduction, then the scheme's opening (`C.opening μ R`) of the reduction's claims with the OOD
claim last (`openingClaims`). Its honest prover (`compiledProver`) commits the stack's word,
answers the OOD point with the stack's extension (`stackAt`), runs the reduction's script beside
the verifier (`Script.alongside`) and opens the claims (`C.honestOpening`).

**Knowledge soundness of the compiled IOP** is stated in WHIR's round-by-round terms (`PaperCompiledKnowledgeSound`, `Compiler/Paper.lean`), and for the IOP compiled after an announcement (`Compiler/PaperSnark.lean`). Its composed extractor (`compiledExtractor`) runs the scheme's extractor on the claims and the split of the run where the opening starts.

**Completeness of the compiled IOP** (`CompiledComplete`): for every complete scheme
(`PolyCommitment.Complete`), the compiled honest prover makes the compiled verifier accept for
every choice of the challenges, wherever the reduction's script is complete on the stack.

**Scope.** One committed stack and deferred queries: the reduction commits nothing, its queries
are its returned claims, and every claim is opened at the end. A polynomial IOP with several
adaptively committed oracles is not covered: the scheme's contract is for one root, the run's
first commitment (`OnlyRoot`), and each later oracle would need its own binding argument; several
polynomials committed at once are packed into one stack.
-/

open Iop Iop.EndToEnd

@[expose] public section

namespace Snark.EndToEnd.Front

open LeanVM.Parameters

/-- The stack's multilinear extension at `z`: `Σ_x eq(z, x)·q(x)` over the cube. -/
def stackAt {μ : ℕ} (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-- The claim of the root's OOD sample: weight `eq(z, ·)`, value `y`. -/
def oodClaim (z : List E) (y : E) : StackClaim := (fun x ↦ eqEval z x, y)

end Snark.EndToEnd.Front

namespace Snark

open LeanVM.Parameters
open Iop.EndToEnd.Front (firstWordC)
open Snark.EndToEnd.Front (stackAt oodClaim)
open Iop.Prover (Script)

/-! ## The compiled IOP -/

/-- **The root's out-of-domain sample**: a proof of work of `bits` bits, the point `z ∈ E^μ`, the
prover's value `y`; the claim `oodClaim z y`. -/
def oodSample (bits μ : ℕ) : VerifierProgram StackClaim := do
  VerifierProgram.grindProofOfWork bits
  let z ← VerifierProgram.sampleChallenges μ
  let y ← VerifierProgram.readScalar
  return oodClaim z y

/-- **The compiled verifier up to the opening**: the root, its OOD sample, the reduction; the
claims to open, the reduction's with the OOD claim last. -/
def openingClaims (C : PolyCommitment) (P : Reduction) (μ R : ℕ) :
    VerifierProgram (List StackClaim) := do
  C.commit μ R
  let ood ← oodSample C.oodGrind μ
  let cs ← P.prog
  return cs ++ [ood]

/-- **The compiled verifier**: `openingClaims`, then the scheme's opening of the claims. -/
def compile (C : PolyCommitment) (P : Reduction) (μ R : ℕ) : VerifierProgram Unit := do
  let claims ← openingClaims C P μ R
  C.opening μ R claims

/-- The honest answer to the OOD sample: the grind, the point `z`, the stack's extension at `z`;
the OOD claim. -/
def honestOod (bits μ : ℕ) (q : Column μ) : Script StackClaim := do
  Script.grindBits bits
  let z ← Script.sampleN μ
  Script.sendE (stackAt q z)
  return oodClaim z (stackAt q z)

/-- **The compiled honest prover** on the stack `q` with the reduction's script `S`: the stack's
word, the OOD answer, `S` beside the reduction (returning the reduction's claims), then the honest
opening of the claims with the OOD claim last. -/
def compiledProver (C : PolyCommitment) (P : Reduction) (μ R : ℕ) (q : Column μ) (S : Script Unit) :
    Script Unit := do
  C.honestCommit μ R q
  let ood ← honestOod C.oodGrind μ q
  let cs ← Script.alongside P.prog S
  C.honestOpening μ R q (cs ++ [ood])

open Classical in
/-- **The composed extractor**: on a history `h` that splits as `h₀ ++ l` where `openingClaims`
returned `claims` after `h₀` (the split is unique where it exists), the scheme's extractor on the
claims, `h₀` and the opening's transcript `l`. -/
noncomputable def compiledExtractor (C : PolyCommitment) (P : Reduction) (μ R : ℕ)
    (h : List Ev) : Option (Column μ) :=
  if hs : ∃ s : List StackClaim × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (openingClaims C P μ R).after s.2.1 = some (.ret s.1) then
    C.ext μ R hs.choose.1 hs.choose.2.1 hs.choose.2.2
  else none

/-- **The compiled IOP is complete**, for every complete polynomial commitment scheme: at
admissible sizes, for a reduction complete on the stack `q` with the script `S`, the compiled
honest prover makes the compiled verifier accept in the interactive run from the empty history,
whatever the challenges. -/
def CompiledComplete : Prop :=
  ∀ (C : PolyCommitment), C.Complete → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (P : Reduction) (q : Column μ) (S : Script Unit), P.Complete C.maxClaims μ q S →
    ∀ chal : List Ev → E, (compile C P μ R).interact chal (compiledProver C P μ R q S) [] = some ()

end Snark

end
