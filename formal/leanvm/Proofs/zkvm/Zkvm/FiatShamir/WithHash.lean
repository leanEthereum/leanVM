module

public import Snark.Sponge.WithHash
import Zkvm.Extraction.Extractor
public import Zkvm.FiatShamir.RunWithHash
public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.CompletenessChoice
public import CompPoly.Univariate.Basic

/-!
# leanVM's verifier with the hash

leanVM's verifier (`verifierWithHash`) with Keccak-256 and Keccak-f[1600] passed as functions, the
type of an honest prover making those calls (`HonestProverWithHash`), and the completeness
experiment of such a prover (`verifierCompletenessExperimentWithHash`), over the generic runner of
`Snark/Sponge/WithHash.lean`.
-/

open Snark Snark.Prover

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Common

open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Common.KeccakHash Common.Transcript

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
