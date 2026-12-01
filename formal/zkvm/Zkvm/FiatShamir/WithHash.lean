module

public import Snark.FiatShamir.WithHash
import Zkvm.Extraction.Extractor
public import Zkvm.FiatShamir.RunWithHash
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.Prover.Prove
public import CompPoly.Univariate.Basic

/-!
# leanVM's prover and verifier with the hash

leanVM's honest prover (`Prover.proveWithHash`, `proverWithHash`) and verifier (`verifierWithHash`)
with Keccak-256 and Keccak-f[1600] passed as functions, and the completeness experiment
(`verifierCompletenessExperimentWithHash`), over the generic runner of
`Snark/FiatShamir/WithHash.lean`.
-/

open Snark Snark.Prover

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile Iop

open LeanVM.Protocol.Verifier

/-- **leanVM's honest prover.** The proof of the execution `t` of `prog` on `input` at the rate
`2^-ρ`, trying `fuel` nonces per proof of work; `none` for a trace that is no valid execution
within the cap, an invalid rate, or a proof-of-work search that finds no nonce. -/
def proveWithHash {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState)
    (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) : m (Option
        Proof) :=
  match witness? prog input t with
  | none => pure none
  | some W =>
    if 1 ≤ ρ ∧ ρ ≤ 4 then do
      let seed ← seedWithHash H F (bytecodeWords prog) (publicInputDigest input)
      runScriptWithHash H F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (honestScript W ρ (publicInputDigest input)) seed fuel
    else pure none

end LeanVM.Prover

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol

open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

open OracleComp OracleSpec

open Common (permutationOracleSpec PermutationEdges)

open scoped ENNReal

/-- **The leanVM verifier**, for a hash function `H` and a permutation `F` in any monad `m`: does
`proof` show that `prog` runs on `input`? -/
def verifierWithHash {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState)
    (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  verifyWithHash H F (bytecodeWords prog) (publicInputDigest input) proof

/-- An honest prover: from a statement, an execution, the commitment's rate exponent `ρ` and a
fuel of nonces per proof of work, a proof, or `none` when it makes none, computed with calls to
Keccak-256 and Keccak-f[1600] (`KeccakCalls`), which the model answers. -/
abbrev HonestProverWithHash : Type :=
  (prog : LeanIsaProgram) → (input : PublicInput) → Execution prog → (ρ fuel : ℕ) →
    OracleComp KeccakCalls (Option Proof)

/-- **The honest prover**: `LeanVM.Prover.prove` (`Zkvm/Statement/Prover/Prove.lean`) with Keccak-256 and
Keccak-f[1600] the oracle calls. From the execution `t` it computes the witness (`witness?`, no
proof unless `t` is a valid execution within `2^30` committed cells), and, at a valid rate,
runs the honest script against the verifier's own program `leanVmVerifierProgram`, trying `fuel`
nonces per proof of work. -/
def proverWithHash : HonestProverWithHash :=
  fun prog input t ρ fuel ↦ Prover.proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel

/-- **The completeness experiment in the random-permutation model**: the honest prover's proof,
then the verifier's verdict on it, both with Keccak-256 the sponge over the lazily sampled
permutation and Keccak-f[1600] the permutation. -/
noncomputable def verifierCompletenessExperimentWithHash (proverWithHash : HonestProverWithHash)
    (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) : ProbComp Bool :=
  (simulateQ keccakCallsOverRandomPermutation (do
    match ← proverWithHash prog input t ρ fuel with
    | none => pure false
    | some proof => verifierWithHash callKeccak256 callKeccakF1600 prog input proof)).run' []

end LeanVM

end
