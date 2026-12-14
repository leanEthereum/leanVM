/-
  LeanVM.Guest.WithHash

  The guest's definitions with Keccak-256 a call or a function of its own, beside the permutation:
  the batching's run with a hash `H` (the deployed hashes as LeanDA's bytes and the schemes' bits
  are in `LeanVM.Guest.KeccakBytes`), and the batching's statement in the experiment with the two
  calls (`LeanVM.Protocol.WithHash`). The statement's are over the permutation alone
  (`Security/LeanVmGuestSoundness.lean`); `LeanVM.Guest.WithHashBridge` proves them these.
-/

module

public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.Batch.Bounded
public import LeanVM.Guest.KeccakBytes

@[expose] public section

open scoped ENNReal

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- **The batching transcript run**, for a hash function `H` and a permutation `F` in any monad:
from the seed `F(H(label) ‖ 0)` (`FiatShamirState::from_label`; the guest program bakes its
capacity, `AGG_SEED_*`, `crates/aggregation/src/placeholders.rs`), the program on the proof. -/
noncomputable def runBatchingWithHash {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) (prog : VerifierProgram Bool) (proof : Proof) : m Bool := do
  let seed ← F (seedInput (← H batchingLabel) (Vector.replicate 4 0))
  runProofWithHash H F prog seed proof

end LeanVM.Guest.Batch

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

namespace Batch

open LeanVM.RpmVcv OracleComp OracleSpec in
/-- **The batching in the random-permutation model.** For a bytecode of power-of-two length and
a bound `M ≤ 2^64 - 1` on the children's count: an adversary of `QA` queries to `π` and `π⁻¹`
outputs a proof; the probability that the batching's verifier, Keccak-256 the sponge over `π` and
Keccak-f[1600] `π`, accepts it while its stream begins with fewer than `M` children of the
bytecode's shapes one of whose claims is false is at most
`(QA + QV + 1) · max(2M - 3, 2) · 2^-192 + (QA + QV + 1)² · 2^-255`, for the program's query bound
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
      (((QA + batchingQueryBound bytecode M : ℕ) : ℝ≥0∞) + 1) * (max (2 * M - 3) 2 : ℕ) *
          (2 : ℝ≥0∞)⁻¹ ^ 192 +
        (((QA + batchingQueryBound bytecode M : ℕ) : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255

end Batch

end LeanVM.Guest

end
