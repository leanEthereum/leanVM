module

public import Spec.Zkvm.Verifier.Lib

/-!
# The leanISA guest program: the batching of the children's claims

A node folds its children's claims on the bytecode into the one claim it defers (`batch`): a
Fiat-Shamir transcript draws `λ`, whose powers weigh the claims, then a sumcheck reduces their
combination to one point. It is written once over any permutation (`batchWith`): `batch` runs it
over Keccak-f[1600], `BatchingSound` (`LeanVmGuest.lean`) over the model's `π`.

The guest program runs it in `aggregate_claims` (`guests/lean_ethereum.py`).
-/

@[expose] public section

/-! ## The claims -/

namespace LeanVM.Protocol.Verifier.BytecodeClaim

open Common.Parameters

def toWords (claim : BytecodeClaim) : List E :=
  claim.bytecodePoint ++ [claim.bytecodeValue]

end LeanVM.Protocol.Verifier.BytecodeClaim

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- What a node knows of one child. -/
structure ChildClaims where
  publicInput : Digest256
  /-- The claim the child's proof makes. -/
  freshClaim : BytecodeClaim
  /-- The claim the child's statement defers. -/
  carriedClaim : BytecodeClaim

def ChildClaims.toWords (child : ChildClaims) : List E :=
  digestCells child.publicInput ++ child.freshClaim.toWords ++ child.carriedClaim.toWords

/-- The prover's part of a batching (`bc_sumcheck_msgs`, `bc_star_hint`). -/
structure BatchingHints where
  /-- The nonce of the proof of work before `λ`. -/
  lambdaGrindNonce : E
  /-- Each round's message `(g(1), g(∞))`. -/
  sumcheckMessages : List (E × E)
  /-- The bytecode's value at the sumcheck's final point. -/
  finalBytecodeValue : E

def batchingLabel : List UInt8 := "leanvm/recursion-aggregation/v1".toUTF8.toList

end LeanVM.Node

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop LeanVM.Node Common.Grinding
  Common.Transcript

/-- The most children a node has. -/
def maxRecursions : Nat := 16

/-- The bits of the proof of work before `λ`, which weighs at most `2 · maxRecursions` claims:
`grindingBits (2 · maxRecursions - 1)`, `2`. Nonzero, so the hints always carry a nonce (the
guest skips it at zero bits). -/
def batchLambdaGrindBits : Nat := grindingBits (2 * maxRecursions - 1)

/-- The number of zeros that pad `wordCount` words to a whole rate. -/
def ratePadding (wordCount : Nat) : Nat := (rateScalars - wordCount % rateScalars) % rateScalars

def padToRate (words : List E) : List E :=
  words ++ List.replicate (ratePadding words.length) 0

def lambdaPowers (challenge : E) (childCount : Nat) : List (E × E) :=
  (List.range childCount).map fun i ↦ (challenge ^ (2 * i), challenge ^ (2 * i + 1))

def batchedClaim (children : List ChildClaims) (lambdas : List (E × E)) : E :=
  sumE (List.zipWith (fun child l ↦
    l.1 * child.freshClaim.bytecodeValue + l.2 * child.carriedClaim.bytecodeValue) children lambdas)

def batchedBytecodeWeight (children : List ChildClaims) (lambdas : List (E × E))
    (point : List E) : E :=
  sumE (List.zipWith (fun child l ↦
    l.1 * eqEval child.freshClaim.bytecodePoint point +
      l.2 * eqEval child.carriedClaim.bytecodePoint point) children lambdas)

/-- **A round's polynomial** `g` at `x`, of degree two, from the claim before the round and its
message `(g(1), g(∞))`, `g(∞)` the leading coefficient: `g(0) + g(1)` is the claim. -/
def sumcheckRoundPolynomial (claim : E) (g : E × E) (x : E) : E :=
  let g1 := g.1
  let gInf := g.2
  let g0 := claim + g1
  (gInf * x + (g0 + g1 + gInf)) * x + g0

/-! ## The transcript -/

section Transcript

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def observe (x : E) : StateT Sponge m Unit :=
  fun sp ↦ (fun sp' ↦ ((), sp')) <$> Common.Transcript.absorb π sp x dsObserve

def sample : StateT Sponge m E := Common.Transcript.squeeze π

/-- A proof of work of `bits ≥ 1` bits on `nonce` (`absorbNonce`): whether the permutation's third
lane has `bits` low zero bits. -/
def grind (bits : Nat) (nonce : E) : StateT Sponge m Bool :=
  fun sp ↦ (fun p ↦ (powOk bits p.1, p.2)) <$> Common.Transcript.absorbNonce π sp nonce

/-- The sumcheck's rounds from `claim`: each absorbs `g(1)` and `g(∞)`, squeezes `r`, and moves to
`g(r)` (a round grinds `grindingBits 2 = 0` bits). The challenges and the final claim. -/
def batchRounds : E → List (E × E) → StateT Sponge m (List E × E)
  | claim, [] => return ([], claim)
  | claim, (g1, gInf) :: rest => do
    observe (m := m) π g1
    observe (m := m) π gInf
    let r ← sample (m := m) π
    let (rs, final) ← batchRounds (sumcheckRoundPolynomial claim (g1, gInf) r) rest
    return (r :: rs, final)

/-- **The batching over `π`**, for points of `vars` coordinates: at most `maxRecursions` children
with claims of `vars` coordinates and hints of `vars` rounds, else nothing. From `π` of the label's
hash, absorb the count and the padded children, check the proof of work, squeeze `λ`, run the
sumcheck; the claim deferred at its challenges if the final check passes. -/
def batchWith (vars : Nat) (children : List ChildClaims) (h : BatchingHints) :
    m (Option BytecodeClaim) :=
  if children.length ≤ maxRecursions ∧ h.sumcheckMessages.length = vars ∧
      ∀ c ∈ children, c.freshClaim.bytecodePoint.length = vars ∧
        c.carriedClaim.bytecodePoint.length = vars then do
    let seed ← π (seedInput (← keccak256With π batchingLabel) (Vector.replicate 4 0))
    go.run' ⟨seed, [], none⟩
  else pure none
where
  go : StateT Sponge m (Option BytecodeClaim) := do
    for x in padToRate [gpow children.length] do observe (m := m) π x
    for c in children do
      for x in padToRate c.toWords do observe (m := m) π x
    if ← grind (m := m) π batchLambdaGrindBits h.lambdaGrindNonce then
      let lambdas := lambdaPowers (← sample (m := m) π) children.length
      let (r, final) ← batchRounds (m := m) π (batchedClaim children lambdas) h.sumcheckMessages
      if final = h.finalBytecodeValue * batchedBytecodeWeight children lambdas r then
        return some ⟨r, h.finalBytecodeValue⟩
      else return none
    else return none

end Transcript

def batch (vars : Nat) (children : List ChildClaims) (h : BatchingHints) :
    Option BytecodeClaim :=
  Id.run (batchWith keccakF1600 vars children h)

end LeanVM.Guest.Batch

end
