import Spec.LeanVmGuestProver
import Security.LeanVmGuest
import LeanVMTests.Spec.NodeVectors

/-!
# Tests: a claim's cells and the guest decoder's input

Witnesses for `Spec/LeanVmGuest.lean` and `Spec/LeanVmGuestProver.lean`:

* `LeanXmssClaim.cells` and `LeanSphincsClaim.cells` of the first claim of each list of the Rust
  vectors (`Spec/NodeVectors.lean`) are the Rust's (`lean_xmss_claim_input`,
  `lean_sphincs_claim_input`), decided in the kernel, and so are their bytes as five cells
  (`lean_xmss_claim_cells`, `lean_sphincs_claim_cells`); `Protocol/Typed.lean` checks the lists'
  digests;
* `encodeGuestWitnessDecoderInput` on an execution of one step: its numbers, and
  `CostMachine.decodeExecution` reading the execution back from the input after the program.
-/

namespace LeanVMTests.Guest.Inputs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.CostMachine
open LeanVMTests.Spec

/-! ## The claims' cells -/

/-- Guards `LeanXmssClaim.cells`: a claim's eight cells are the Rust's. -/
theorem xmss_cells : NodeVectors.xmss.head?.map (·.cells) = some NodeVectors.xmssCells := by
  decide +kernel

/-- Guards `LeanSphincsClaim.cells`: a claim's eight cells are the Rust's. -/
theorem sphincs_cells :
    NodeVectors.sphincs.head?.map (·.cells) = some NodeVectors.sphincsCells := by
  decide +kernel

/-- Guards `LeanXmssClaim.bytes`: a claim's five cells are the Rust's. -/
theorem xmss_claim :
    NodeVectors.xmss.head?.map (LeanVM.Guest.Prover.cellsOfBytes ·.bytes) = some NodeVectors.xmssClaim := by
  decide +kernel

/-- Guards `LeanSphincsClaim.bytes`: a claim's five cells are the Rust's. -/
theorem sphincs_claim :
    NodeVectors.sphincs.head?.map (LeanVM.Guest.Prover.cellsOfBytes ·.bytes) =
      some NodeVectors.sphincsClaim := by
  decide +kernel

/-! ## The decoder's input -/

def tinyProgram : LeanIsaProgram := ⟨0, by decide, ![.xor 1 1 1]⟩

/-- The word of limbs `l0`, `l1`, `l2`. -/
def w (l0 l1 l2 : UInt64) : E := E.ofLimbs (K.ofLane l0) (K.ofLane l1) (K.ofLane l2)

/-- Two words of memory, one step. -/
def tinyExecution : Execution tinyProgram :=
  ⟨1, fun i ↦ if i.val = 0 then w 1 2 3 else w 4 5 6, 1⟩

/-- The decoder's input after the program. -/
def executionInput : List Nat :=
  (encodeGuestWitnessDecoderInput tinyProgram tinyExecution).drop (encode tinyProgram).length

/-- Guards `encodeGuestWitnessDecoderInput`'s execution: the memory's log-size, its words' limbs,
the steps. -/
theorem input_encoded : executionInput = [1, 1, 2, 3, 4, 5, 6, 1] := by
  decide +kernel

/-- Guards `decodeExecution` against `encodeGuestWitnessDecoderInput`: the input after the
program decodes to the execution, its sizes and memory. -/
theorem decode_input :
    (decodeExecution tinyProgram executionInput).map
        (fun t ↦ (t.logMemorySize, List.ofFn t.memory, t.stepCount)) =
      some (1, List.ofFn tinyExecution.memory, 1) := by
  decide +kernel

end LeanVMTests.Guest.Inputs
