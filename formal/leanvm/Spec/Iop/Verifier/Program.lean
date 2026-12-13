module

public import Spec.Common.Verifier.Transcript

/-!
# The verifier language and its run

The verifier touches the proof through five operations: reading a scalar, sampling a challenge, checking a proof of work, reading a root as two scalars, and opening rows of a commitment. It computes everything else from their results; `VerifierProgram α` is the free monad over them, run (`run`, `runProof`) as the deployed non-interactive verifier: the challenges squeezed out of the duplex sponge, and the rows authenticated by pruned Merkle openings, which the sponge does not absorb (`Spec.Common.Verifier.Transcript`).

The proof (`Proof`) is bytes read at both ends, none left over: what the sponge absorbs from the front, the openings from the back.
-/

@[expose] public section

namespace Iop

open Common.Parameters Common Common.KeccakHash Common.Transcript

/-- The verifier language: a program returns a value of type `α` after reading scalars,
sampling challenges, checking proofs of work, reading commitments and opening rows, or fails. -/
inductive VerifierProgram (α : Type) : Type where
  | ret (a : α)
  | fail
  /-- Read the next prover scalar, absorbed into the sponge. -/
  | read (k : E → VerifierProgram α)
  /-- Sample a challenge, squeezed from the sponge. -/
  | sample (k : E → VerifierProgram α)
  /-- Check a proof of work of `bits` bits, the nonce read, absorbed and permuted. The programs
  build it with `bits ≥ 1` only (`grindProofOfWork`). -/
  | grind (bits : Nat) (k : VerifierProgram α)
  /-- Read a Merkle root as two scalars (`digestFromHalves`), the committed matrix being
  `2^height` leaves of `width` words, each `width - row` zeros then its row of `row` words. -/
  | commit (height width row : Nat) (k : VerifierProgram α)
  /-- Open the `i`-th commitment at `positions` (`openWith`); continue with the leaves. -/
  | query (i : Nat) (positions : List Nat) (k : List (List K) → VerifierProgram α)

namespace VerifierProgram

variable {α β γ : Type}

def bind : VerifierProgram α → (α → VerifierProgram β) → VerifierProgram β
  | ret a, f => f a
  | fail, _ => fail
  | read k, f => read fun x ↦ (k x).bind f
  | sample k, f => sample fun x ↦ (k x).bind f
  | grind b k, f => grind b (k.bind f)
  | commit h w r k, f => commit h w r (k.bind f)
  | query i ps k, f => query i ps fun r ↦ (k r).bind f

instance : Monad VerifierProgram where
  pure := ret
  bind := bind

def readScalar : VerifierProgram E := read ret

def readScalars : Nat → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← readScalar
    let xs ← readScalars n
    return x :: xs

def sampleChallenge : VerifierProgram E := sample ret

def sampleChallenges : Nat → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleChallenge
    let xs ← sampleChallenges n
    return x :: xs

/-- Check a proof of work of `bits` bits. A grind of zero bits is nothing: no nonce, no
permutation, no step of the program. -/
def grindProofOfWork (bits : Nat) : VerifierProgram Unit :=
  if bits = 0 then ret () else grind bits (ret ())

/-- Read a commitment to `2^height` leaves of `width` words, each zeros then a row of `row`. -/
def readCommitment (height width row : Nat) : VerifierProgram Unit :=
  commit height width row (ret ())

def queryOpenings (i : Nat) (positions : List Nat) : VerifierProgram (List (List K)) :=
  query i positions ret

def require (c : Prop) [Decidable c] : VerifierProgram Unit := if c then ret () else fail

end VerifierProgram

/-! ## Proofs and the run -/

/-- A proof: the bytes the verifier reads. -/
abbrev Proof : Type := Bytes

/-- What a run read of the proof, in order: every scalar, nonces and roots' halves included, and
for each opening, each query's. -/
structure Read where
  scalars : List E := []
  openings : List (List Opening) := []

/-- The compiled verifier's state: the sponge, the bytes not yet read, the roots read so far, each
with its tree's height, leaf width and row width, and what was read. -/
structure VerifierProgramState where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest256 × Nat × Nat × Nat)
  read : Read := {}

section Run

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The compiled reading of a program: run it on the state, every challenge squeezed out of the
sponge and every opening authenticated; `none` on rejection, the bytes running out included. What
absorbs (a read, a commitment's two halves, a proof of work's nonce) rejects while a grind's
challenge waits; a sample returns that challenge. A proof of work reads its nonce, unobserved,
absorbs it with its tag and permutes (`absorbNonce`), and checks the permutation's third lane
(`powOk`). A commitment's root is its two halves' digest (`digestFromHalves`). Every scalar read
and every opening is recorded (`Read`). -/
def run {α : Type} : VerifierProgram α → VerifierProgramState → m (Option (α ×
    VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb π s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      run (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    run (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then run k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest), none => match takeScalar rest with
      | some (x1, rest) => do
        let sponge ← absorb π s.sponge x0 dsObserve
        let sponge ← absorb π sponge x1 dsObserve
        let root := digestFromHalves (x0, x1)
        let read := { s.read with scalars := s.read.scalars ++ [x0, x1] }
        let roots := s.roots ++ [(root, height, width, row)]
        run k { s with sponge := sponge, proof := rest, roots := roots, read := read }
      | none => pure none
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWith π root height width row ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        run (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

/-- Run a program on a proof from a seed state, and accept when it returns `true` with every byte
read: the front and back reads meet. -/
def runProof (program : VerifierProgram Bool) (seed : KeccakState) (proof : Proof) : m Bool := do
  match ← run π program ⟨⟨seed, [], none⟩, proof, [], {}⟩ with
  | some (true, s) => pure s.proof.isEmpty
  | _ => pure false

end Run

end Iop

end
