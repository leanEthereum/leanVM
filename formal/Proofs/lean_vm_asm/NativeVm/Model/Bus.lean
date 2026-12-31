module

public import NativeVm.Model.Gkr

/-!
# Phase 3: the bus

Models `verifyBusBalance` (`Spec/Verifier/Bus.lean`, `Spec/Verifier/Lib.lean`, `bus.rs`),
with `inputLimbs`, `busLayout`, `fingerprints`, `blockForm` and `accumulateSide`.

**Takes** the layout and the public input's four words. **Reads** the slot point, whose `eqKernel` weighs the tuple slots, and `β`,
the GKR walk (`verifyGkrGrandProducts`, at the push side's depth), the memory's three limbs and
final counters, the bytecode's final counter, the bytecode's value at the bytecode point.
**Returns** `BusResultW`: the five framework column claims, the bytecode point and the value the
proof claims there (checked last, `Model.verifyExecution`), the GKR point, each table's form per
side (`forms[table][side]`, each `FormW`), and the three sides' totals.
-/
@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- A side's placements (`BusLayout`): its depth, the framework blocks', the table blocks'. -/
structure BusLayoutW where
  depth : Nat
  framework : Array Placement
  tables : Array Placement
  deriving Inhabited

/-- `bus_layout(framework_log_rows, blocks)`. -/
def busLayout (frameworkLogRows : Array Nat) (blocks : Array BusBlockW) : BusLayoutW :=
  let sizes := frameworkLogRows ++ blocks.map (·.logRows)
  let (offsets, depth) := stackOffsets sizes
  let placements := Array.zipWith (fun size offset ↦
    ({ variableCount := size, index := offset } : Placement)) sizes offsets
  ⟨depth, placements.extract 0 frameworkLogRows.size,
    placements.extract frameworkLogRows.size placements.size⟩

/-- `BusResult`. -/
structure BusResultW where
  claims : Array ColumnClaimW
  bytecodePoint : Array EW
  bytecodeValue : EW
  point : Array EW
  forms : Array (Array FormW)
  totals : Array EW
  deriving Inhabited

/-- `SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE`: `1`, `g`, `g²`. -/
def sepStateW : EW := 1
def sepMemW : EW := gen
def sepBytecodeW : EW := gpow 2

/-- `inputLimbs`: the value limbs of the public input's two reads at `z`, each the line through the
two halves' limbs, whose top one is zero. -/
def inputLimbs (publicInput : Vector UInt64 4) (z : EW) : Array EW :=
  let line (low high : UInt64) := multilinearEval #[EW.ofK low, EW.ofK high] #[z]
  #[line publicInput[0] publicInput[2], line publicInput[1] publicInput[3], 0]

/-- The boundary state's, public input reads', memory cell's and bytecode tuple's fingerprints at
evaluated indices. -/
def fingerprintsAtIndices (weights input memory : Array EW)
    (inputIndex memoryIndex bytecodeIndex bytecodeShare : EW)
    (pc inputCount memoryCount bytecodeCount : EW) : Array EW :=
  #[dot (weights.extract 0 3) #[sepStateW, pc, gpow 0],
    dot (weights.extract 0 6) (#[sepMemW, inputIndex, inputCount] ++ input),
    dot (weights.extract 0 6) (#[sepMemW, memoryIndex, memoryCount] ++ memory),
    dot (weights.extract 0 3) #[sepBytecodeW, bytecodeIndex, bytecodeCount] +
      bytecodeShare]

/-- The bus fingerprints, evaluating the index multilinears at their points. -/
def fingerprints (weights input inputLow memory memoryLow bytecodeLow : Array EW)
    (bytecodeShare : EW) (pc inputCount memoryCount bytecodeCount : EW) : Array EW :=
  fingerprintsAtIndices weights input memory (indexMle inputLow) (indexMle memoryLow)
    (indexMle bytecodeLow) bytecodeShare pc inputCount memoryCount bytecodeCount

/-- `blockForm`: `side_beta` plus the block's fingerprint, a tuple slot at a time. -/
def blockForm (block : BusBlockW) (sideWeights : Array EW) (sideBeta : EW) : FormW :=
  block.coordinates.zipIdx.foldl
    (fun form (coordinate, slot) ↦ form.addScaled coordinate (sideWeights.getD slot 0))
    (FormW.const sideBeta)

/-- `accumulateSide`: the forms with the side's table blocks added, and the side's total. -/
def accumulateSide (forms : Array (Array FormW)) (side : Nat) (blocks : Array BusBlockW)
    (sideLayout : BusLayoutW) (frameworkFingerprints sideWeights : Array EW) (sideBeta : EW)
    (point : Array EW) (treeValue : EW) : Array (Array FormW) × EW :=
  let frameworkSelectors := sideLayout.framework.map (eqAbove · point)
  let tableSelectors := sideLayout.tables.map (eqAbove · point)
  let known := dot frameworkSelectors (frameworkFingerprints.map (sideBeta + ·))
  let (forms, paddingRows) := (tableSelectors.zip blocks).foldl
    (fun (acc : Array (Array FormW) × EW) (selector, block) ↦
      let form := blockForm block sideWeights sideBeta
      let padding := (tablesW.getD block.owner default).padding
      (acc.1.modify block.owner fun row ↦ row.modify side fun f ↦ f.addScaled form selector,
        acc.2 + selector * paddingWeight (point.extract 0 block.logRows) block.rows *
          (form.evaluate padding + 1))) (forms, 0)
  let onesPadding := sumE (frameworkSelectors ++ tableSelectors) + 1
  (forms, treeValue + known + onesPadding + paddingRows)

/-- **Phase 3** (`verifyBusBalance`). -/
def verifyBusBalance (layout : LayoutW) (publicInput : Vector UInt64 4) : VM BusResultW := do
  let frameworkLogRows := #[0, 1, layout.logMemory, layout.logBytecode]
  let pushLayout := busLayout frameworkLogRows layout.push
  let pullLayout := busLayout frameworkLogRows layout.pull
  let countLayout := busLayout #[] layout.count
  let slotPoint ← sampleChallenges busBits
  let weights := eqKernel slotPoint
  let beta ← sampleChallenge
  let (countRoot, point, treeValues) ← verifyGkrGrandProducts pushLayout.depth
  require (countRoot != 0)
  let memoryLow := point.extract 0 layout.logMemory
  let bytecodeLow := point.extract 0 layout.logBytecode
  let memory ← readScalars 3
  let memoryFinal ← readScalar
  let bytecodeFinal ← readScalar
  let memoryClaims := Array.zipWith (fun column value ↦
    (⟨column, memoryLow, value⟩ : ColumnClaimW)) #[memory0, memory1, memory2] memory
  let claims := (memoryClaims.push ⟨memoryFinalCounters, memoryLow, memoryFinal⟩).push
    ⟨bytecodeFinalCounters, bytecodeLow, bytecodeFinal⟩
  let value ← readScalar
  let input := inputLimbs publicInput (point.getD 0 0)
  let fp := fingerprints weights input (point.extract 0 1) memory memoryLow bytecodeLow value
  let pcFinal := gpow (2 ^ layout.logBytecode - 1)
  let forms0 : Array (Array FormW) := tablesW.map fun _ ↦ #[#[], #[], #[]]
  let (forms1, total0) := accumulateSide forms0 0 layout.push pushLayout (fp (gpow 0) (gpow 1) 1 1)
    weights beta point (treeValues.getD 0 0)
  let (forms2, total1) := accumulateSide forms1 1 layout.pull pullLayout
    (fp pcFinal 1 memoryFinal bytecodeFinal) weights beta point (treeValues.getD 1 0)
  let (forms3, total2) := accumulateSide forms2 2 layout.count countLayout #[] #[1] 0 point
    (treeValues.getD 2 0)
  pure ⟨claims, bytecodeLow ++ slotPoint, value, point, forms3, #[total0, total1, total2]⟩

end NativeVm.Model
