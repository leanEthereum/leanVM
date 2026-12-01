/-
  Snark.Statement.Compiler.Iop

  The polynomial IOP compiler over any polynomial commitment scheme: a polynomial IOP on one
  committed stack, as a linear Σ-IOP from no statement (`Iop.Statement.Interface.ClaimReduction`),
  compiled with the scheme's commitment, the root's out-of-domain sample and the scheme's opening;
  the compiled IOP's knowledge soundness and completeness from the scheme's contracts
  (`Iop.Statement.Interface.PolyCommitment`).
-/

module

public import Iop.Statement.Interface.PolyCommitment
public import Iop.Statement.Interface.ClaimReduction

/-!
# Compiling a polynomial IOP with a polynomial commitment scheme

**The polynomial IOP** is a linear Σ-IOP from no statement on one committed stack (`LinearSigmaIop Unit`, `Iop.Statement.Interface.ClaimReduction`): a scalar-only program returning the stack claims its run reduces to, knowledge sound round by round as a claim reduction from a relation `Valid` on stacks to every claim holding (`ClaimReduction.Sound`, after any history with a commitment) and complete (`ClaimReduction.Complete`). The follower's allowance `τ` of its soundness is the opening's lead: the compiled verifier runs the opening right after the reduction, whose batching may draw its first challenge in the reduction's last group, so the reduction's last grind covers the opening's lead (`PolyCommitment.lead`).

**The compiled IOP** (`compile C P μ R`, for a scheme `C` and a reduction `P`): the scheme's
commitment (`C.commit μ R`), the root's out-of-domain sample (`oodSample C.oodGrind μ`: a grind,
a point `z ∈ E^μ`, the prover's value `y`, the claim `oodClaim z y` of weight `eq(z, ·)`), the
reduction, then the scheme's opening (`C.opening μ R`) of the reduction's claims with the OOD
claim last (`openingClaims`). Its honest prover (`compiledProver`) commits the stack's word,
answers the OOD point with the stack's extension (`stackAt`), runs the reduction's script beside
the verifier (`Script.alongside`) and opens the claims (`C.honestOpening`).

**Knowledge soundness of the compiled IOP** is stated in WHIR's round-by-round terms (`WhirCompiledKnowledgeSound`, `Compiler/Whir.lean`), and for the IOP compiled after an announcement (`Compiler/SnarkIop.lean`). Its composed extractor (`compiledExtractor`) runs the scheme's extractor on the claims and the split of the run where the opening starts.

**Completeness of the compiled IOP** (`CompiledComplete`): for every complete scheme
(`PolyCommitment.Complete`), the compiled honest prover makes the compiled verifier accept for
every choice of the challenges, wherever the reduction's script is complete on the stack.

**Scope.** One committed stack and deferred queries: the reduction commits nothing, its queries
are its returned claims, and every claim is opened at the end. A polynomial IOP with several
adaptively committed oracles is not covered: the scheme's contract is for one root, the run's
first commitment (`OnlyRoot`), and each later oracle would need its own binding argument; several
polynomials committed at once are packed into one stack.
-/

open Iop

@[expose] public section

namespace Snark

open LeanVM.Parameters

/-- The stack's multilinear extension at `z`: `Σ_x eq(z, x)·q(x)` over the cube. -/
def stackAt {μ : ℕ} (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-- The claim of the root's OOD sample: weight `eq(z, ·)`, value `y`. -/
def oodClaim (z : List E) (y : E) : StackClaim := (fun x ↦ eqEval z x, y)

end Snark

namespace Snark

open LeanVM.Parameters
open Iop (firstWordC)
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
def openingClaims (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R : ℕ) :
    VerifierProgram (List StackClaim) := do
  C.commit μ R
  let ood ← oodSample C.oodGrind μ
  let cs ← P.prog ()
  return cs ++ [ood]

/-- **The compiled verifier**: `openingClaims`, then the scheme's opening of the claims. -/
def compile (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R : ℕ) : VerifierProgram Unit := do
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
def compiledProver (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R : ℕ) (q : Column μ)
    (S : Script Unit) : Script Unit := do
  C.honestCommit μ R q
  let ood ← honestOod C.oodGrind μ q
  let cs ← Script.alongside (P.prog ()) S
  C.honestOpening μ R q (cs ++ [ood])

open Classical in
/-- **The composed extractor**: on a history `h` that splits as `h₀ ++ l` where `openingClaims`
returned `claims` after `h₀` (the split is unique where it exists), the scheme's extractor on the
claims, `h₀` and the opening's transcript `l`. -/
noncomputable def compiledExtractor (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R : ℕ)
    (h : List Ev) : Option (Column μ) :=
  if hs : ∃ s : List StackClaim × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (openingClaims C P μ R).after s.2.1 = some (.ret s.1) then
    C.ext μ R hs.choose.1 hs.choose.2.1 hs.choose.2.2
  else none

/-- **The compiled IOP is complete**, for every complete polynomial commitment scheme: at
admissible sizes, for a linear Σ-IOP complete with the script `S` from the stack `q` to fewer than
`C.maxClaims` claims with multilinear weights, all holding of `q`, the compiled honest prover makes
the compiled verifier accept in the interactive run from the empty history, whatever the
challenges. -/
def CompiledComplete : Prop :=
  ∀ (C : PolyCommitment), C.Complete → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (P : LinearSigmaIop Unit) (q : Column μ) (S : Script Unit),
    P.Complete (fun _ q' ↦ q' = q)
      (fun cs q' ↦ cs.length < C.maxClaims ∧
        ∀ c ∈ cs, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q') (fun _ _ ↦ S) →
    ∀ chal : List Ev → E, (compile C P μ R).interact chal (compiledProver C P μ R q S) [] = some ()

end Snark

end
