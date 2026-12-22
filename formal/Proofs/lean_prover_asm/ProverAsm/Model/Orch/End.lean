module

public import ProverAsm.Model.Orch.LayoutFacts

/-!
# The orchestration and the specification's prover

`cpu::prove`'s branches (`prove_invalidRate`, `prove_of_executed`, `proveExecution_of_fits`), and
`specProve_eq_runScript`: on an execution with a witness, at a rate the specification accepts, the
specification's prover `LeanVM.Prover.prove` is the run of `prove_execution`'s transcript
(`proveScript`) from the seed, given its stages' contracts.
-/

namespace ProverAsm.Model.Orch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction

@[expose] public section

variable {T : Types} (C : Callees T)

/-! ## `cpu::prove`'s branches -/

/-- A rate outside `1..=4` makes no proof. -/
theorem prove_invalidRate {program : T.Program} {hints : T.Hints} {publicInput : E × E} {ρ : Nat}
    (hρ : ¬(1 ≤ ρ ∧ ρ ≤ 4)) :
    prove C program hints publicInput ρ = .error (.invalidRate ρ) := by
  simp only [prove, hρ, not_false_eq_true, ↓reduceIte]

/-- At a rate in `1..=4`, a program that runs goes on to `prove_execution`. -/
theorem prove_of_executed {program : T.Program} {hints : T.Hints} {publicInput : E × E} {ρ : Nat}
    {exec : Execution T} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hexec : (C.executeWith program hints publicInput).1 = .ok exec) :
    prove C program hints publicInput ρ =
      proveExecution C program exec (C.executeWith program hints publicInput).2 publicInput ρ := by
  simp only [prove, hρ, not_true_eq_false, and_self, ↓reduceIte, hexec]

/-- A run with no unconstrained read and a stack of at most `2^maxLogStack` words gives its
transcript and its statistics. -/
theorem proveExecution_of_fits {program : T.Program} {exec : Execution T} {blocks : Blocks}
    {publicInput : E × E} {ρ : Nat} (hreads : exec.unconstrainedReads = [])
    (hmu : (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem)
      (C.rowCounts exec.trace)).shape.mu ≤ Whir.maxLogStack) :
    let w := C.build program exec (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem)
      (C.rowCounts exec.trace)) blocks
    proveExecution C program exec blocks publicInput ρ =
      .ok (proveScript C (C.logBytecode program) program w publicInput ρ,
        ⟨exec.cycles, w.layout.rows, C.committedSize w, exec.memUsed⟩) := by
  simp only [proveExecution, hreads, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Nat.not_lt.2 hmu]

/-! ## The specification's prover -/

/-- **The specification's prover runs `prove_execution`'s transcript.** On an execution `t` of
`prog` on `input` whose witness is `W`, at a rate the specification accepts, with every stage of
the orchestration computing its phase (`Contracts`), `LeanVM.Prover.prove` over any permutation is
the run of the orchestration's transcript `proveScript` from the sponge's seed: the proof
`ProverState::into_proof` returns, or `none` where a grind finds no nonce. -/
theorem specProve_eq_runScript {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {logBytecode : Nat} {program : T.Program} {w : Witness T}
    {busOf : BusResult → BusProof} (h : Contracts C logBytecode program w W ρ busOf) :
    LeanVM.Prover.prove F prog input t ρ =
      spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
        runScript F
          (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
          (proveScript C logBytecode program w (digestHalves (publicInputDigest input)) ρ) s := by
  rw [proveScript_eq_honestScript C h (layoutFacts_of_witness hW)]
  simp only [LeanVM.Prover.prove, hW, hρ, and_self, ↓reduceIte]

end

end ProverAsm.Model.Orch
