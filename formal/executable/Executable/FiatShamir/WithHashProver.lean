module

public import Zkvm.FiatShamir.WithHashBridge
public import Executable.Statement.Prover.Prove
public import Snark.Sponge.ExperimentBridge
public import Snark.Rom.Bridge
public import Zkvm.Prover.Refine

/-!
# leanVM's executable prover with the hash

leanVM's honest prover with Keccak-256 and Keccak-f[1600] passed as functions
(`Prover.proveWithHash`, `proverWithHash`, an `HonestProverWithHash`): `LeanVM.Prover.prove` is its
form over a permutation (`Prover.prove_eq_withHash`), and its calls simulated it is the prover over
the simulated calls (`simulateQ_proveWithHash`).
-/

open Snark Snark.Prover

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile
  Iop Common Common.Transcript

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

theorem prove_eq_withHash {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) :
    prove F prog input t ρ fuel = proveWithHash (keccak256With F) F prog input t ρ fuel := by
  simp only [prove, proveWithHash, seedWith_eq_withHash, runScript_eq_withHash]; rfl

end LeanVM.Prover

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash

open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Snark.Rom

open OracleComp OracleSpec

/-- **The honest prover**: `LeanVM.Prover.prove` with Keccak-256 and Keccak-f[1600] the oracle
calls. From the execution `t` it computes the witness (`witness?`, no proof unless `t` is a valid
execution within `2^30` committed cells), and, at a valid rate, runs the honest script against
the verifier's own program `leanVmVerifierProgram`, trying `fuel` nonces per proof of work. -/
def proverWithHash : HonestProverWithHash :=
  fun prog input t ρ fuel ↦ Prover.proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

/-- The two-call prover commutes with simulation. -/
theorem simulateQ_proveWithHash (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) :
    simulateQ impl (Prover.proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel) =
      Prover.proveWithHash (implH impl) (implF impl) prog input t ρ fuel := by
  simp only [Prover.proveWithHash]
  split
  · simp
  · split
    · exact Prover.simulateQ_seedRunScript impl _ _ _ _ _
    · simp

end Commute

end LeanVM

end
