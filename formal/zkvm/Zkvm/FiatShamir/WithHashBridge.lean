module

public import Snark.FiatShamir.WithHashBridge
public import Zkvm.FiatShamir.WithHash

/-!
# leanVM's statement functions are their hash forms

leanVM's verifier, deferring verifier, seeding and prover are their forms with the hash
(`Zkvm/FiatShamir/WithHash.lean`, `Zkvm/FiatShamir/RunWithHash.lean`), by the generic bridges of
`Snark/FiatShamir/WithHashBridge.lean`.
-/

open Iop Snark Snark.Prover

@[expose] public section

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

namespace Compile

/-- The run with every permutation answered by `default` is the run with every hash and
permutation answered by `default`. -/
theorem runPure_eq_withHash {α : Type} (P : VerifierProgram α) (s : VerifierProgramState) :
    runPure P s =
      Id.run (runWithHash (m := Id) (fun _ ↦ default) (fun _ ↦ default) P s) := by
  have : keccak256With (m := Id) (fun _ ↦ (default : KeccakState)) = fun _ ↦ default :=
    funext keccak256With_default
  simp only [runPure, run_eq_withHash, this]

end Compile

namespace Verifier

open Compile

section Hash

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

theorem seedWith_eq_withHash (bytecode : List K) (publicInput : Digest256) :
    spongeSeedWith F bytecode publicInput = seedWithHash (keccak256With F) F bytecode
        publicInput := rfl

theorem verifyWith_eq_withHash (bytecode : List K) (publicInput : Digest256) (π : Proof) :
    verifyWith F bytecode publicInput π =
      verifyWithHash (keccak256With F) F bytecode publicInput π := by
  simp only [verifyWith, verifyWithHash, seedWith_eq_withHash, runProof_eq_withHash]

theorem verifyDeferredWith_eq_withHash (bytecode : List K) (iv publicInput : Digest256)
    (c : BytecodeClaim)
    (π : Proof) :
    verifyDeferredWith F bytecode iv publicInput c π =
      verifyDeferredWithHash (keccak256With F) F bytecode iv publicInput c π := by
  simp only [verifyDeferredWith, verifyDeferredWithHash, runProof_eq_withHash]

end Hash

/-- The deployed deferring verifier is the form with Keccak-256 and Keccak-f[1600]. -/
theorem verifyDeferred_eq_withHash (bytecode : List K) (iv publicInput : Digest256) (c : BytecodeClaim)
    (π : Proof) :
    verifyDeferred bytecode iv publicInput c π =
      Id.run (verifyDeferredWithHash (m := Id) keccak256 keccakF1600 bytecode iv publicInput c π) :=
        by
  rw [verifyDeferred, verifyDeferredWith_eq_withHash, keccak256With_keccakF1600]

end Verifier

end LeanVM.Protocol

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

namespace Prover

theorem prove_eq_withHash {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) :
    prove F prog input t ρ fuel = proveWithHash (keccak256With F) F prog input t ρ fuel := by
  simp only [prove, proveWithHash, seedWith_eq_withHash, runScript_eq_withHash]; rfl

end Prover

end LeanVM

end
