import Statement.LeanVmGuest
import LeanVMTests.Spec.NodeVectors
import LeanVMTests.Semantics.KeccakRows

/-!
# Tests: a claim's cells and the guest decoder's input

Witnesses for `Statement/LeanVmGuest.lean`:

* `LeanXmssClaim.cells` and `LeanSphincsClaim.cells` of the first claim of each list of the Rust
  vectors (`Spec/NodeVectors.lean`) are the Rust's (`lean_xmss_claim_input`,
  `lean_sphincs_packed_cells`), decided in the kernel; `Protocol/Typed.lean` checks the lists'
  digests;
* `SignatureClaimsHeld`'s other cells: no claim's cells are other cells (`NoneHas`), and a
  leanXMSS claim's cells with the first cell's low limb set are, holding a declared claim with no
  signature;
* `encodeGuestWitnessDecoderInput` on an execution of one `KECCAK` row: its table as twenty numbers
  a row, and `CostMachine.decodeExecution` reading the execution back from the input after the
  program.
-/

namespace LeanVMTests.Guest.Inputs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.CostMachine
open LeanVMTests.Spec LeanVMTests.Semantics.KeccakRows

/-! ## The claims' cells -/

/-- Guards `LeanXmssClaim.cells`: a claim's eight cells are the Rust's. -/
theorem xmss_cells : NodeVectors.xmss.head?.map (·.cells) = some NodeVectors.xmssCells := by
  decide +kernel

/-- Guards `LeanSphincsClaim.cells`: a claim's eight cells are the Rust's. -/
theorem sphincs_cells :
    NodeVectors.sphincs.head?.map (·.cells) = some NodeVectors.sphincsCells := by
  decide +kernel

/-! ## Other cells -/

/-- Guards `LeanXmssClaim.NoneHas`: a claim's own cells are never other cells. -/
theorem xmss_claim_cells_not_other (claim : LeanXmssClaim) : ¬ LeanXmssClaim.NoneHas claim.cells :=
  fun h ↦ h claim rfl

/-- Guards `LeanSphincsClaim.NoneHas`: a claim's own cells are never other cells. -/
theorem sphincs_claim_cells_not_other (claim : LeanSphincsClaim) :
    ¬ LeanSphincsClaim.NoneHas claim.cells :=
  fun h ↦ h claim rfl

/-- A leanXMSS claim's cells with its first cell's low limb, zero in every claim's, set to `1`. -/
def otherXmssCells : List E :=
  ⟨1, (NodeVectors.xmssCells.getD 0 0).c1⟩ :: NodeVectors.xmssCells.drop 1

theorem otherXmssCells_first : (otherXmssCells.getD 0 0).c0 = 1 := by decide +kernel

/-- Guards `LeanXmssClaim.NoneHas` against vacuity: cells a guest run may hash that no claim has. -/
theorem otherXmssCells_none : LeanXmssClaim.NoneHas otherXmssCells := by
  intro claim h
  have first : (claim.cells.getD 0 0).c0 = 0 := by
    simp [LeanXmssClaim.cells, packedClaimCells]
  rw [h, otherXmssCells_first] at first
  exact absurd first (by decide +kernel)

/-- Guards `SignatureClaimsHeld` against vacuity: a declared leanXMSS claim held by other cells
alone, the witness's other hypotheses holding too. -/
theorem other_cells_hold (deferred : LeanVM.Protocol.Verifier.BytecodeClaim)
    (hints : BatchingHints) :
    SignatureClaimsHeld ⟨⟨[cellsDigest otherXmssCells], [], zeroDigest⟩, deferred⟩
      { children := [], xmssSignatures := [], sphincsSignatures := [], daMatrix := none,
        batchingHints := hints, xmssOtherCells := [otherXmssCells] } := by
  refine ⟨by simp, by simp, by simpa using otherXmssCells_none, by simp, ?_, ?_⟩
  · exact ⟨_, List.Perm.refl _, by simp⟩
  · exact ⟨[], List.Perm.refl _, by simp⟩

/-! ## The decoder's input -/

def tinyProgram : LeanIsaProgram :=
  single (keccakAt 0 9 0 { odd := true, more := true, kp := true, start := true })

/-- Two words of memory, one step, one `KECCAK` row. -/
def tinyExecution : Execution tinyProgram :=
  ⟨1, fun i ↦ if i.val = 0 then w 1 2 else w 3 4, 1,
    [(⟨addressOfIndex 0, addr 7⟩, sampleValue 0)]⟩

/-- Guards `encodeGuestWitnessDecoderInput`'s table: its length, then a row's `pc`, `fp` and the
hinted value's `18` bytes. -/
theorem rows_encoded :
    encode tinyExecution.keccakRows =
      [1, 1, 128, 3, 20, 37, 54, 71, 88, 105, 122, 139, 156, 173, 190, 207, 224, 241, 2, 19,
        36] := by
  decide +kernel

/-- The decoder's input after the program. -/
def executionInput : List Nat :=
  (encodeGuestWitnessDecoderInput tinyProgram tinyExecution).drop (encode tinyProgram).length

/-- Guards `decodeExecution` against `encodeGuestWitnessDecoderInput`: the input after the
program decodes to the execution, its sizes, memory and table. -/
theorem decode_input :
    (decodeExecution tinyProgram executionInput).map (fun t ↦ (t.logMemorySize, t.stepCount)) =
        some (1, 1) ∧
      (decodeExecution tinyProgram executionInput).map
          (fun t ↦ (List.ofFn t.memory, t.keccakRows)) =
        some (List.ofFn tinyExecution.memory, tinyExecution.keccakRows) := by
  decide +kernel

end LeanVMTests.Guest.Inputs
