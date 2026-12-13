/-
  Theory.Snark.Compiler.Iop

  The polynomial IOP compiler over any polynomial commitment scheme: a polynomial IOP on one
  committed stack, as a linear Σ-IOP from no statement (`Theory.Iop.Interface.ClaimReduction`),
  compiled with the scheme's commitment, the root's out-of-domain sample and the scheme's opening;
  the compiled IOP's knowledge soundness and completeness from the scheme's contracts
  (`Theory.Iop.Interface.PolyCommitment`).
-/

module

public import Theory.Iop.Interface.PolyCommitment
public import Theory.Iop.Interface.ClaimReduction

/-!
# Compiling a polynomial IOP with a polynomial commitment scheme

**The polynomial IOP** is a linear Σ-IOP from no statement on one committed stack (`LinearSigmaIop Unit`, `Theory.Iop.Interface.ClaimReduction`): a scalar-only program returning the stack claims its run reduces to, knowledge sound round by round as a claim reduction from a relation `Valid` on stacks to every claim holding (`ClaimReduction.Sound`, after any history with a commitment) and complete (`ClaimReduction.Complete`). The continuation error `τ` of its soundness is the opening's entry error: the compiled verifier runs the opening right after the reduction, whose batching may draw its first challenge in the reduction's last group, so the reduction's last grind covers the opening's entry error (`PolyCommitment.entryError`).

**The compiled IOP** (`compile C P μ R lanes`, for a scheme `C` and a reduction `P`): the
scheme's commitment of a stack that fits `lanes` (`C.commit μ R lanes`), the root's out-of-domain
sample (`oodSample C.oodGrind μ`: a grind, a point `z ∈ E^μ`, the prover's value `y`, the claim
`oodClaim z y` of weight `eq(z, ·)`), the reduction, then the scheme's opening (`C.opening μ R`)
of the reduction's claims with the OOD claim last (`openingClaims`). Its honest prover
(`compiledProver`) commits the stack's word, answers the OOD point with the stack's extension
(`stackAt`), runs the reduction's script beside the verifier (`Script.alongside`) and opens the
claims (`C.honestOpening`).

**Knowledge soundness of the compiled IOP** is stated in WHIR's round-by-round terms (`WhirCompiledKnowledgeSound`, `Compiler/Whir.lean`), and for the IOP compiled after an announcement (`Compiler/SnarkIop.lean`).

**Completeness of the compiled IOP** (`CompiledComplete`): for every complete scheme
(`PolyCommitment.Complete`), the compiled honest prover makes the compiled verifier accept for
every choice of the challenges, wherever the stack fits the lanes and the reduction's script is
complete on it.

**A check after the opening** (`compileChecked C P check μ R lanes`): the reduction `P` returns, beside its claims, data `D` the verifier checks with `check` after the opening (a deferred check of a public value, say). The compiled verifier is then the root, its out-of-domain sample, the reduction, the opening of its claims with the OOD claim last, then `check` on the data; its honest prover (`compiledCheckedProver`) is the compiled prover's. It is complete (`CompiledCheckedComplete`) where the reduction's script is complete on the stack to claims as for `CompiledComplete` and data that passes the check.

**Scope.** One committed stack and deferred queries: the reduction commits nothing, its queries
are its returned claims, and every claim is opened at the end. A polynomial IOP with several
adaptively committed oracles is not covered: the scheme's contract is for one root, the run's
first commitment (`OnlyRoot`), and each later oracle would need its own binding argument; several
polynomials committed at once are packed into one stack.
-/

open Iop

@[expose] public section

namespace Snark

open Common.Parameters

/-- The stack's multilinear extension at `z`: `Σ_x eq(z, x)·q(x)` over the cube. -/
def stackAt {μ : ℕ} (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-- The claim of the root's OOD sample: weight `eq(z, ·)`, value `y`. -/
def oodClaim (z : List E) (y : E) : StackClaim := (fun x ↦ eqEval z x, y)

end Snark

namespace Snark

open Common.Parameters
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

/-- **The compiled verifier up to the opening**: the root of a stack that fits `lanes`, its OOD
sample, the reduction; the claims to open, the reduction's with the OOD claim last. -/
def openingClaims (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R lanes : ℕ) :
    VerifierProgram (List StackClaim) := do
  C.commit μ R lanes
  let ood ← oodSample C.oodGrind μ
  let cs ← P.prog ()
  return cs ++ [ood]

/-- **The compiled verifier**: `openingClaims`, then the scheme's opening of the claims. -/
def compile (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R lanes : ℕ) :
    VerifierProgram Unit := do
  let claims ← openingClaims C P μ R lanes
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

/-- **The compiled IOP is complete**, for every complete polynomial commitment scheme: at
admissible sizes, for a stack `q` that fits `lanes` and a linear Σ-IOP complete with the script
`S` from `q` to fewer than `C.maxClaims` claims with multilinear weights, all holding of `q`, the
compiled honest prover makes the compiled verifier accept in the interactive run from the empty
history, whatever the challenges. -/
def CompiledComplete : Prop :=
  ∀ (C : PolyCommitment), C.Complete → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (P : LinearSigmaIop Unit) (lanes : ℕ) (q : Column μ) (S : Script Unit),
    C.FitsLanes μ lanes q → P.Complete (fun _ q' ↦ q' = q)
      (fun cs q' ↦ cs.length < C.maxClaims ∧
        ∀ c ∈ cs, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q') (fun _ _ ↦ S) →
    ∀ chal : List Ev → E,
      (compile C P μ R lanes).interact chal (compiledProver C P μ R q S) [] = some ()

/-! ## A check after the opening -/

/-- **The compiled verifier with a check after the opening**: the root of a stack that fits
`lanes`, its OOD sample, the reduction `P` returning its claims and data `D`, the scheme's opening
of the claims with the OOD claim last, then `check` on the data. -/
def compileChecked {D : Type} (C : PolyCommitment) (P : ClaimReduction Unit (List StackClaim × D))
    (check : D → VerifierProgram Unit) (μ R lanes : ℕ) : VerifierProgram Unit := do
  C.commit μ R lanes
  let ood ← oodSample C.oodGrind μ
  let r ← P.prog ()
  C.opening μ R (r.1 ++ [ood])
  check r.2

/-- **The compiled honest prover with a check after the opening**: `compiledProver`'s moves, the
reduction's script `S` beside `P`, whose claims it opens with the OOD claim last. The check reads
nothing. -/
def compiledCheckedProver {D : Type} [Inhabited D] (C : PolyCommitment)
    (P : ClaimReduction Unit (List StackClaim × D)) (μ R : ℕ) (q : Column μ) (S : Script Unit) :
    Script Unit := do
  C.honestCommit μ R q
  let ood ← honestOod C.oodGrind μ q
  let r ← Script.alongside (P.prog ()) S
  C.honestOpening μ R q (r.1 ++ [ood])

/-- **The compiled IOP with a check after the opening is complete**, for every complete scheme: at
admissible sizes, for a stack `q` that fits `lanes` and a reduction complete with the script `S`
from `q` to fewer than `C.maxClaims` claims with multilinear weights, all holding of `q`, and data
the check passes, the compiled honest prover makes the compiled verifier accept in the
interactive run from the empty history, whatever the challenges. -/
def CompiledCheckedComplete : Prop :=
  ∀ (C : PolyCommitment), C.Complete → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ {D : Type} [Inhabited D] (P : ClaimReduction Unit (List StackClaim × D))
    (check : D → VerifierProgram Unit) (lanes : ℕ) (q : Column μ) (S : Script Unit),
    C.FitsLanes μ lanes q → P.Complete (fun _ q' ↦ q' = q)
      (fun r q' ↦ r.1.length < C.maxClaims ∧
        (∀ c ∈ r.1, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q') ∧ check r.2 = .ret ())
      (fun _ _ ↦ S) →
    ∀ chal : List Ev → E,
      (compileChecked C P check μ R lanes).interact chal (compiledCheckedProver C P μ R q S) [] =
        some ()

end Snark

end
