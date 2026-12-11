import Statement.LeanVmGuest
import LeanVMTests.Spec.NodeVectors

/-!
# Tests: a claim's cells and the guest decoder's input

Witnesses for `Statement/LeanVmGuest.lean`:

* `LeanXmssClaim.cells` and `LeanSphincsClaim.cells` of the first claim of each list of the Rust
  vectors (`Spec/NodeVectors.lean`) are the Rust's (`lean_xmss_claim_input`,
  `lean_sphincs_packed_cells`), decided in the kernel; `Protocol/Typed.lean` checks the lists'
  digests;
* the cells determine the claim: both schemes' claims of the vectors are read back from their cells
  (`recoverXmss`, `recoverSphincs`);
* `SignatureClaimsHeld`'s other cells: no claim's cells are other cells (`NoneHas`), and a
  leanXMSS claim's cells with the second cell's high limb set are, holding a declared claim with no
  signature;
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

/-! ## The cells name the claim

A statement names a claim by the digest of its cells, so a claim up to a collision of the cells
only if the cells determine the claim: both schemes' cells hold the key's and the message's bytes
whole (`recoverXmss`, `recoverSphincs`). -/

/-- Byte `i` of a claim's message digest block, read back from its cells (`packedClaimCells`): lanes
`2…7` are cells `2…4`, lanes `m…m + 5` cells `5…7`, two a cell, `m` even. -/
def blockByte (cells : List E) (m i : Nat) : UInt8 :=
  let l := i / 8
  let cell := if 2 ≤ l ∧ l < 8 then some (2 + (l - 2) / 2)
    else if m ≤ l ∧ l < m + 6 then some (5 + (l - m) / 2) else none
  match cell with
  | some c => (((cells.getD c 0).limb (if l % 2 = 0 then 0 else 1)).lane >>>
      (8 * (i % 8)).toUInt64).toUInt8
  | none => 0

/-- Bytes `start…start + n − 1` of a claim's message digest block, from its cells. -/
def blockBytes (cells : List E) (m start n : Nat) : List UInt8 :=
  (List.range n).map fun j ↦ blockByte cells m (start + j)

/-- A leanXMSS claim read back from its cells: `P` at byte `18` of the digest's input, the root at
`36`, the message after `M'`'s framing. -/
def recoverXmss (cells : List E) : LeanXmssClaim :=
  let root := HashSig.ofLittleEndianBytes 18 (blockBytes cells 10 36 18)
  let parameter := HashSig.ofLittleEndianBytes 18 (blockBytes cells 10 18 18)
  (LeanXmss.PublicKeyFields.toPublicKey ⟨root, parameter⟩,
    ⟨Vector.ofFn fun i ↦ (blockBytes cells 10 (56 + LeanXmss.context.length) 36).getD i 0⟩)

/-- A leanSPHINCS claim read back from its cells: the key `P ‖ root` at byte `18` of the digest's
input, the message after `M'`'s framing. -/
def recoverSphincs (cells : List E) : LeanSphincsClaim :=
  (⟨Vector.ofFn fun i ↦ (blockBytes cells 12 18 36).getD i 0⟩,
    ⟨Vector.ofFn fun i ↦ (blockBytes cells 12 (54 + Sphincs.messageFrame.length) 36).getD i 0⟩)

/-- Guards the claim's digest naming a leanXMSS claim: its cells give it back. -/
theorem xmss_recover : NodeVectors.xmss.all (fun c ↦ recoverXmss c.cells == c) = true := by
  decide +kernel

/-- Guards the claim's digest naming a leanSPHINCS claim: its cells give it back. -/
theorem sphincs_recover :
    NodeVectors.sphincs.all (fun c ↦ recoverSphincs c.cells == c) = true := by
  decide +kernel

/-! ## Other cells -/

/-- Guards `LeanXmssClaim.NoneHas`: a claim's own cells are never other cells. -/
theorem xmss_claim_cells_not_other (claim : LeanXmssClaim) : ¬ LeanXmssClaim.NoneHas claim.cells :=
  fun h ↦ h claim rfl

/-- Guards `LeanSphincsClaim.NoneHas`: a claim's own cells are never other cells. -/
theorem sphincs_claim_cells_not_other (claim : LeanSphincsClaim) :
    ¬ LeanSphincsClaim.NoneHas claim.cells :=
  fun h ↦ h claim rfl

/-- A leanXMSS claim's cells with its second cell's high limb, zero in every claim's, set to `1`. -/
def otherXmssCells : List E :=
  NodeVectors.xmssCells.take 1 ++
    ⟨(NodeVectors.xmssCells.getD 1 0).c0, 1⟩ :: NodeVectors.xmssCells.drop 2

theorem otherXmssCells_second : (otherXmssCells.getD 1 0).c1 = 1 := by decide +kernel

/-- Guards `LeanXmssClaim.NoneHas` against vacuity: cells a guest run may hash that no claim has. -/
theorem otherXmssCells_none : LeanXmssClaim.NoneHas otherXmssCells := by
  intro claim h
  have second : (claim.cells.getD 1 0).c1 = 0 := by
    simp [LeanXmssClaim.cells, packedClaimCells]
  rw [h, otherXmssCells_second] at second
  exact absurd second (by decide +kernel)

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

def tinyProgram : LeanIsaProgram := ⟨0, by decide, ![.xor 1 1 1]⟩

/-- The word of limbs `lo`, `hi`. -/
def w (lo hi : UInt64) : E := E.ofLimbs (K.ofLane lo) (K.ofLane hi)

/-- Two words of memory, one step. -/
def tinyExecution : Execution tinyProgram :=
  ⟨1, fun i ↦ if i.val = 0 then w 1 2 else w 3 4, 1⟩

/-- The decoder's input after the program. -/
def executionInput : List Nat :=
  (encodeGuestWitnessDecoderInput tinyProgram tinyExecution).drop (encode tinyProgram).length

/-- Guards `encodeGuestWitnessDecoderInput`'s execution: the memory's log-size, its words' limbs,
the steps. -/
theorem input_encoded : executionInput = [1, 1, 2, 3, 4, 1] := by
  decide +kernel

/-- Guards `decodeExecution` against `encodeGuestWitnessDecoderInput`: the input after the
program decodes to the execution, its sizes and memory. -/
theorem decode_input :
    (decodeExecution tinyProgram executionInput).map
        (fun t ↦ (t.logMemorySize, List.ofFn t.memory, t.stepCount)) =
      some (1, List.ofFn tinyExecution.memory, 1) := by
  decide +kernel

end LeanVMTests.Guest.Inputs
