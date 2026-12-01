/-
  LeanVM.Guest.WithHash

  The guest's definitions with Keccak-256 a call or a function of its own, beside the permutation:
  the batching's run with a hash `H`, the deployed hashes as LeanDA's bytes and the schemes' bits,
  an honest proof with the deployed calls, and the batching's statement in the experiment with the
  two calls (`LeanVM.Protocol.WithHash`). The statement's are over the permutation alone
  (`Statement/LeanVmGuest.lean`); `LeanVM.Guest.WithHashBridge` proves them these.
-/

module

public import Statement.LeanVmGuest
public import LeanVM.Protocol.WithHash
public import Statement.LeanVmGuestCompleteness
public import LeanVM.Guest.Batch.Bounded

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanes)

@[expose] public section

open scoped ENNReal

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- Keccak-256 as LeanDA's hash: EthLib's `keccak256` of the bytes. -/
def keccak256Bytes (input : List UInt8) : Vector UInt8 32 :=
  EthLib.Cryptography.Hash.Keccak.keccak256 ⟨input.toArray⟩

end LeanVM.Da

namespace LeanVM.Protocol.Compile

/-- The seed's input state: the IV's and the public input's words, then zero lanes. -/
theorem seedInput_eq (iv publicInput : Lanes4) :
    seedInput iv publicInput = ⟨iv.w0, iv.w1, iv.w2, iv.w3, publicInput.w0, publicInput.w1,
      publicInput.w2, publicInput.w3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

end LeanVM.Protocol.Compile

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- **The batching transcript run**, for a hash function `H` and a permutation `F` in any monad:
from the seed `F(H(label) ‖ 0)` (`FiatShamirState::from_label`; the guest program bakes its
capacity, `AGG_SEED_*`, `crates/aggregation/src/placeholders.rs`), the program on the proof. -/
noncomputable def runBatchingWithHash {m : Type → Type} [Monad m] (H : Bytes → m Lanes4)
    (F : State → m State) (prog : VerifierProgram Bool) (proof : Proof) : m Bool := do
  let seed ← F (seedInput (← H batchingLabel) ⟨0, 0, 0, 0⟩)
  runProofWithHash H F prog seed proof

end LeanVM.Guest.Batch

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

namespace Budget

/-- Keccak-256 and Keccak-f[1600] answering the calls `KeccakCalls`. -/
def deployedKeccakCalls : QueryImpl KeccakCalls Id
  | .inl x => keccak256ToLanes ⟨x.toArray⟩
  | .inr s => keccakF s

open OracleComp in
/-- **An honest prover's proof with the deployed Keccak-256 and Keccak-f[1600].** -/
def honestProofWithDeployedKeccakWithHash (proverWithHash : HonestProverWithHash) (prog :
    LeanIsaProgram)
    (input : PublicInput)
    (t : Execution prog) (ρ fuel : ℕ) : Option Proof :=
  Id.run (simulateQ deployedKeccakCalls (proverWithHash prog input t ρ fuel))

end Budget

namespace Batch

open LeanVM.Rpm OracleComp OracleSpec in
/-- **The batching in the random-permutation model.** For a bytecode of power-of-two length and
a bound `M ≤ 2^64 - 1` on the children's count: an adversary of `QA` queries to `π` and `π⁻¹`
outputs a proof; the probability that the batching's verifier, Keccak-256 the sponge over `π` and
Keccak-f[1600] `π`, accepts it while its stream begins with fewer than `M` children of the
bytecode's shapes one of whose claims is false is at most
`(QA + QV + 1) · max(2M - 3, 8) · 2^-130 + 5 (QA + QV)² · 2^-256`, for the program's query bound
`QV = batchingQueryBound bytecode M ≤ 2^96`; the adversary's private coins are free
(`BatchingStreamSound` with the two calls). -/
def BatchingSoundWithHash : Prop :=
  ∀ (M : ℕ) (bytecode : List K), bytecode.length = 2 ^ Nat.log2 bytecode.length →
    M ≤ 2 ^ 64 - 1 → ∀ (A : OracleComp Common.RandomPermutationOracles (Unit × Proof)) (QA : ℕ),
    Common.QueryCostAtMost A Common.permutationCallCost QA →
    batchingQueryBound bytecode M ≤ 2 ^ 96 →
    Pr{let z ← runAdversaryThen A fun z ↦
         runBatchingWithHash callKeccak256 callKeccakF1600 (boundedBatchingProgram M bytecode) z.2}[
      z.1.2 = true ∧ StreamChildClaimFalse bytecode M z.1.1.2] ≤
      (((QA + batchingQueryBound bytecode M : ℕ) : ℝ≥0∞) + 1) * (max (2 * M - 3) 8 : ℕ) *
          (2 : ℝ≥0∞)⁻¹ ^ 130 +
        5 * ((QA + batchingQueryBound bytecode M : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

end Batch

end LeanVM.Guest

end
