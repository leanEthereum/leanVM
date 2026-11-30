module

public import Common.Statement.Multilinear
public import Common.Statement.Grinding
public import Common.Statement.Verifier.Transcript

/-!
# Sumcheck rounds

A round polynomial of `count` coefficients is sent with one coefficient left out, which the
verifier derives from the running claim: in plain mode (no equality factor)
`q(0) + q(1) = claim` fixes `c1`; in equality mode (equality factor `r`)
`(1 + r)·q(0) + r·q(1) = claim` fixes `c0`
(characteristic two). Each round's challenge follows a grind for the degree of the whole round
polynomial, the equality factor included: `grindingBits (count - 1 + [eq])`, zero bits at every
round the verifier runs (`count ≤ 5`).
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile

/-- Fail on `none`: lift a pure step that can fail into the verifier. -/
def liftOption {α : Type} : Option α → VerifierProgram α
  | none => VerifierProgram.fail
  | some a => VerifierProgram.ret a

/-- Read a round polynomial of `count` coefficients, deriving the one the claim fixes, then grind
for its degree; its coefficients, constant first. The last argument is the equality factor,
`none` in plain mode. -/
def sumcheckRoundPoly (count : ℕ) (claim : E) : Option E → VerifierProgram (List E)
  | none => do
    let constant ← VerifierProgram.readScalar
    let tail ← VerifierProgram.readScalars (count - 2)
    VerifierProgram.grindProofOfWork (grindingBits (count - 1))
    return constant :: (claim + sumE tail) :: tail
  | some eqFactor => do
    let tail ← VerifierProgram.readScalars (count - 1)
    VerifierProgram.grindProofOfWork (grindingBits (count - 1 + 1))
    return (claim + eqFactor * sumE tail) :: tail

/-- One round per entry of `equalities`, each reading its polynomial and sampling its challenge;
the challenges in order, and the final claim. -/
def sumcheck (claim : E) (count : ℕ) : List (Option E) → VerifierProgram (List E × E)
  | [] => return ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← VerifierProgram.sampleChallenge
    let (point, final) ← sumcheck (polyEval message challenge) count equalities
    return (challenge :: point, final)

end LeanVM.Protocol.Verifier

end
