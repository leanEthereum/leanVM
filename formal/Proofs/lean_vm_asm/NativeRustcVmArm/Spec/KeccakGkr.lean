module

public import Bridge.NativeRustcVmArm.Code.Vm.FirstClaim.Names
public import Bridge.NativeRustcVmArm.Code.Vm.InstanceWeights.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPi.Names
public import Bridge.NativeRustcVmArm.Code.Vm.LinearTranspose.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SlotWeights.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyKeccak.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyLayer.Names
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVm.KeccakGkr.Rep
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVm.Tables.Rep
public import NativeRustcVmArm.Rodata

/-!
# The contracts of `keccak_gkr.rs`'s functions on AArch64

Each function uses the stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its
precondition) and returns with the callee-saved registers and SP kept (`Saved`), no byte changed
outside the regions it writes and that stack (`Writes`). The regions it writes and the stack are
data memory, pairwise apart and apart from the regions it reads (`Areas`). The transcript's state
is `TStateAt` (`NativeRustcVm.Transcript`), a claim but its bit weights `ClaimAt`, the bit weights
`WeightsAt`, and `KeccakOutW` `KeccakOutAt` (`NativeRustcVm.KeccakGkr`).
Results are the model's (`NativeVm/Model/KeccakGkr.lean`); a `VM` step's `none` is the Rust's
`None` and on it the contract says nothing more than the frame. The read-only data are the word
windows and the Keccak round, rotation and field constants.

- `keccak_pi(i)` (X0, `i < 25`): `keccakPi i` in X0.
- `linear_transpose(w, g, columns, out)` (X0 to X3): `out` holds `keccakLinearTranspose` of the
  1600 elements at `w`; `g` and `columns` scratch.
- `instance_weights(out, s)` (X0, X1): the `Buf<EW, 16>` result at X0 holds
  `keccakInstanceWeights` of the element at X1.
- `slot_weights(segment, segmentLen, weights, slots, slotLen, row)` (X0 to X5):
  the 64 slice weights for the selected segment states.
- `keccak_open(t, inst, instLen, first, claim, committed, inputValue, scratch, out)`
  (X0 to X7, with `out` on the stack and pointers to the two scalar arguments):
  one opening batching the three claims on `q_keccak`.
- `first_claim(out, inst, instLen, segment, outputWeights, outputValue, committed, weights)`
  (X0 to X7, with pointers to both scalar arguments): `Some` of `keccakFirstClaim`
  (tag word `1`, the claim from byte `8`), with bit weights at `weights`.
- `verify_layer(t, logSteps, step, claim, scratch)` (X0 to X4; `step < 12`, the segment kernel
  exists): `verifyKeccakLayer logSteps step c`. It reads the first claim's bit weights at step zero
  and the running claim's thereafter, and writes the new running weights.
- `verify_keccak(t, logSteps, inst, instLen, values, valuesLen, scratch, out)` (X0 to X7):
  batch the table's word claims, then run `verifyKeccak`.
- `keccak_phase(t, logSteps, evals, scratch, out)` (X0 to X4; rustc passed the log-height
  by value and fixed the evaluations' slice to six entries): `keccakPhase layout evals`.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcVm.Transcript
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt KeccakOutAt rowsFlat claimBytes scratchBytes
  weightsBytes weightsOff rowsOff outBytes eqOff wordWeightsOff)
open NativeRustcVm (Region Disjoint InAny)

@[expose] public section

/-! ## Symbols -/


/-! ## Stacks -/

/-- `keccak_pi` uses no stack. -/
def keccakPiStack : Nat := 0
/-- The stack `linear_transpose` uses: its 80-byte frame (`keccak_pi` uses none). -/
def linearTransposeStack : Nat := 80 + keccakPiStack
/-- The `instance_weights` frame plus its `powers` call. -/
def instanceWeightsStack : Nat := 1040 + powersStack
/-- The `slot_weights` frame plus the largest of its callees' stacks. -/
def slotWeightsStack : Nat := 368 + max eqKernelStack ewMulStack
/-- The `keccak_open` frame plus the largest of its callees' stacks. -/
def keccakOpenStack : Nat :=
  448 + max (max squeezeStack (max sumcheckPlainStack readScalarsStack))
    (max (max eqKernelStack slotWeightsStack) (max (max mleStack eqEvalStack) (max dotStack ewMulStack)))
/-- The `first_claim` frame plus the largest of its callees' stacks. -/
def firstClaimStack : Nat := 1344 + max (max eqKernelStack ewMulStack) bufExtendStack
/-- The `verify_layer` frame plus the largest of its callees' stacks. -/
def verifyLayerStack : Nat :=
  3904 + max (max (max readScalarsStack (max squeezeStack instanceWeightsStack))
    (max (max sumcheckPlainStack sumcheckLayerStack)
      (max (max polyEvalStack eqKernelStack) (max dotStack linearTransposeStack)))) ewMulStack
/-- The `verify_keccak` frame plus the largest of its callees' stacks. -/
def verifyKeccakStack : Nat :=
  3648 + max (max squeezeStack (max sampleChallengesStack readScalarStack))
    (max (max (max firstClaimStack verifyLayerStack) keccakOpenStack) (max powersStack dotStack))
/-- `keccak_phase` tail-calls `verify_keccak` without its own frame. -/
def keccakPhaseStack : Nat := verifyKeccakStack

section
variable [Labels]

/-! ## Read-only data -/

/-- The address of `RMFE_PROJECT`. -/
def projectAddr : BitVec 64 := rodataAddr .rmfeProject

/-- The address of `KECCAK_RHO`. -/
def rhoAddr : BitVec 64 := rodataAddr .keccakRho

/-- `KECCAK_RHO`'s bytes: each offset a little-endian `u32` (`RodataAt`'s `.keccakRho` item). -/
def rhoBytes : List UInt8 := NativeRustcVm.Data.Item.bytes .keccakRho

/-- `RMFE_PROJECT` is at its label. -/
def ProjectAt (m : MachineData) : Prop :=
  NativeRustcVm.WordsAt m.dmem projectAddr rmfeProjectW.toList

/-- `KECCAK_RHO` is at its label. -/
def RhoAt (m : MachineData) : Prop := BytesAt m.dmem rhoAddr rhoBytes

/-- The round constants' region. -/
def rcRegion : Region := ⟨rcAddr, 192⟩
/-- `RMFE_PROJECT`'s region. -/
def projectRegion : Region := ⟨projectAddr, 128⟩
/-- `KECCAK_RHO`'s region. -/
def rhoRegion : Region := ⟨rhoAddr, 100⟩

/-- The embedding masks read by `instance_weights`. -/
def embedRegion : Region :=
  ⟨rodataAddr .rmfeEmbed, (NativeRustcVm.Data.Item.bytes .rmfeEmbed).length⟩

/-- The inverse of the extension generator read when building a layer challenge. -/
def yInvRegion : Region :=
  ⟨rodataAddr .yInv, (NativeRustcVm.Data.Item.bytes .yInv).length⟩

def EmbedAt (m : MachineData) : Prop :=
  BytesAt m.dmem embedRegion.addr (NativeRustcVm.Data.Item.bytes .rmfeEmbed)

/-- These two field constants are read only inside the layer reduction. -/
def LayerDataAt (m : MachineData) : Prop :=
  EmbedAt m ∧ BytesAt m.dmem yInvRegion.addr (NativeRustcVm.Data.Item.bytes .yInv)

/-- The output word windows. -/
def outputWindowsAddr : BitVec 64 := rodataAddr .keccakOutputWindows

/-- The input word windows. -/
def inputWindowsAddr : BitVec 64 := rodataAddr .keccakInputWindows

def OutputWindowsAt (m : MachineData) : Prop :=
  BytesAt m.dmem outputWindowsAddr (NativeRustcVm.Data.Item.bytes .keccakOutputWindows)

def InputWindowsAt (m : MachineData) : Prop :=
  BytesAt m.dmem inputWindowsAddr (NativeRustcVm.Data.Item.bytes .keccakInputWindows)

def outputWindowsRegion : Region :=
  ⟨outputWindowsAddr, (NativeRustcVm.Data.Item.bytes .keccakOutputWindows).length⟩

def inputWindowsRegion : Region :=
  ⟨inputWindowsAddr, (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length⟩

/-! ## Footprints -/

/-- The `n` bytes of stack below SP as a region. -/
def stackRegion (m : MachineData) (n : Nat) : Region := ⟨stackBelow m n, n⟩

/-- The regions a function using `n` bytes of stack writes (`ws`) and reads (`rs`): data memory,
not wrapping; the written ones and the stack pairwise apart, and apart from the read ones. -/
def Areas (m : MachineData) (n : Nat) (ws rs : List Region) : Prop :=
  (∀ r ∈ ws ++ rs, r.Ok m.dmem) ∧ Disjoint (stackRegion m n :: ws) ∧
    ∀ w ∈ stackRegion m n :: ws, ∀ r ∈ rs, Apart w.addr w.size r.addr r.size

/-- Memory changes only in the regions `ws` and the `n` bytes of stack below SP. -/
def Writes (m m' : MachineData) (n : Nat) (ws : List Region) : Prop :=
  SameOutside m.dmem m'.dmem (InAny (stackRegion m n :: ws))

/-- `n` elements of `E` from `a` as a region. -/
def ewsRegion (a : BitVec 64) (n : Nat) : Region := ⟨a, 24 * n⟩

/-- The segment kernel of a claim's point exists (`eq_kernel` into four elements): one or two
coordinates past the pack's. -/
def SegmentsFit (logSteps : Nat) (c : KeccakClaimW) : Prop :=
  logSteps - 4 < c.point.size ∧ c.point.size - (logSteps - 4) ≤ 2 ∧ 4 ≤ logSteps

/-! ## `keccak_pi` -/

/-- `keccak_pi`'s precondition. -/
def KeccakPiPre (m : MachineData) : Prop := m.regs.X0.toNat < 25

/-- `keccak_pi`'s postcondition. -/
def KeccakPiPost (m m' : MachineData) : Prop :=
  m'.regs.X0.toNat = keccakPi m.regs.X0.toNat ∧ m'.dmem = m.dmem ∧ Saved m m'

/-! ## `linear_transpose` -/

/-- `linear_transpose`'s precondition: the 1600 elements `ws` at `w` (X0); `g` (X1), `columns`
(X2), `out` (X3) written. -/
def LinearTransposePre (ws : Array EW) (m : MachineData) : Prop :=
  let w := m.regs.X0.toBitVec; let g := m.regs.X1.toBitVec; let col := m.regs.X2.toBitVec
  let out := m.regs.X3.toBitVec
  StackOk m linearTransposeStack ∧ RhoAt m ∧ ws.size = keccakBits ∧
    NativeRustcVm.EWsAt m.dmem w ws.toList ∧
    Areas m linearTransposeStack [⟨g, weightsBytes⟩, ewsRegion col (5 * 64), ⟨out, weightsBytes⟩]
      [⟨w, weightsBytes⟩, rhoRegion]

/-- `linear_transpose`'s postcondition. -/
def LinearTransposePost (ws : Array EW) (m m' : MachineData) : Prop :=
  let g := m.regs.X1.toBitVec; let col := m.regs.X2.toBitVec; let out := m.regs.X3.toBitVec
  NativeRustcVm.EWsAt m'.dmem out (keccakLinearTranspose ws).toList ∧
    Writes m m' linearTransposeStack [⟨g, weightsBytes⟩, ewsRegion col (5 * 64), ⟨out, weightsBytes⟩] ∧
    Saved m m'

/-! ## `instance_weights` -/

/-- The result's `Buf<EW, 16>` at X0 and the input scalar at X1. -/
def InstanceWeightsPre (m : MachineData) : Prop :=
  StackOk m instanceWeightsStack ∧ EmbedAt m ∧
    Areas m instanceWeightsStack [⟨m.regs.X0.toBitVec, 392⟩] [ewsRegion m.regs.X1.toBitVec 1, embedRegion]

/-- `instance_weights`'s postcondition. -/
def InstanceWeightsPost (m m' : MachineData) : Prop :=
  NativeRustcVm.BufEWAt m'.dmem m.regs.X0.toBitVec 16
      (keccakInstanceWeights (NativeRustcVm.ewOf m.dmem m.regs.X1.toBitVec)).toList ∧
    Writes m m' instanceWeightsStack [⟨m.regs.X0.toBitVec, 392⟩] ∧ Saved m m'

/-! ## `slot_weights` -/

/-- `slot_weights` receives a single segment coordinate, the bit weights, and one or two groups
of 25 slot weights. -/
def SlotWeightsPre (segment weights slots : Array EW) (m : MachineData) : Prop :=
  let seg := m.regs.X0.toBitVec; let w := m.regs.X2.toBitVec; let sl := m.regs.X3.toBitVec
  let row := m.regs.X5.toBitVec
  StackOk m slotWeightsStack ∧ segment.size = 1 ∧ m.regs.X1.toNat = 1 ∧
    weights.size = keccakBits ∧ slots.size = m.regs.X4.toNat ∧
    (slots.size = 25 ∨ slots.size = 50) ∧
    NativeRustcVm.EWsAt m.dmem seg segment.toList ∧
    NativeRustcVm.EWsAt m.dmem w weights.toList ∧
    NativeRustcVm.EWsAt m.dmem sl slots.toList ∧
    Areas m slotWeightsStack [ewsRegion row 64]
      [ewsRegion seg 1, ⟨w, weightsBytes⟩, ewsRegion sl slots.size]

/-- `slot_weights` returns the row and preserves all memory outside the row and frame. -/
def SlotWeightsPost (segment weights slots : Array EW) (m m' : MachineData) : Prop :=
  let row := m.regs.X5.toBitVec
  m'.regs.X0 = 1 ∧
    NativeRustcVm.EWsAt m'.dmem row (NativeRustcVm.KeccakGkr.slotRow segment weights slots).toList ∧
    Writes m m' slotWeightsStack [ewsRegion row 64] ∧ Saved m m'

/-! ## `keccak_open` -/

/-- `keccak_open` receives its two scalar arguments by reference. -/
def openCommitted (m : MachineData) : EW := NativeRustcVm.ewOf m.dmem m.regs.X5.toBitVec

def openInputValue (m : MachineData) : EW := NativeRustcVm.ewOf m.dmem m.regs.X6.toBitVec

def openScratch (m : MachineData) : BitVec 64 := m.regs.X7.toBitVec

/-- The ninth argument, the address of the opening result. -/
def openOut (m : MachineData) : BitVec 64 :=
  (NativeRustcVm.wordOf m.dmem m.regs.SP.toBitVec).toBitVec

/-- Only the 64 slot equality weights and two slice rows of the scratch are overwritten. -/
def openScratchWrites (scratch : BitVec 64) : List Region :=
  [ewsRegion (off scratch eqOff) 64, ewsRegion (off scratch rowsOff) (2 * 64)]

/-- `keccak_open` takes the initial and reduced claims with one segment coordinate each. -/
def KeccakOpenPre (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let ip := m.regs.X1.toBitVec; let sc := openScratch m
  let fp := m.regs.X3.toBitVec; let cp := m.regs.X4.toBitVec
  let iw := off sc (wordWeightsOff + 24 * keccakOutputWords)
  StackOk m keccakOpenStack ∧ RcAt m keccakOpenStack ∧ InputWindowsAt m ∧
    TStateAt m.dmem t a s ∧ inst.size = m.regs.X2.toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 ∧
    NativeRustcVm.EWsAt m.dmem ip inst.toList ∧
    ClaimAt m.dmem fp first ∧ ClaimAt m.dmem cp claim ∧ claim.mu.size = 16 ∧
    first.point.size = inst.size - 4 + 1 ∧ claim.point.size = inst.size - 4 + 1 ∧
    WeightsAt m.dmem sc first ∧ WeightsAt m.dmem (off sc weightsOff) claim ∧
    inputWeights.size = keccakInputWords ∧ NativeRustcVm.EWsAt m.dmem iw inputWeights.toList ∧
    Areas m keccakOpenStack ([⟨t, tstateBytes⟩, ⟨openOut m, outBytes⟩] ++ openScratchWrites sc)
      [a, ewsRegion ip inst.size, ⟨fp, claimBytes⟩, ⟨cp, claimBytes⟩, ⟨sc, weightsBytes⟩,
        ⟨off sc weightsOff, weightsBytes⟩, ewsRegion iw keccakInputWords, rcRegion,
        inputWindowsRegion, ewsRegion m.regs.X5.toBitVec 1, ewsRegion m.regs.X6.toBitVec 1,
        ⟨m.regs.SP.toBitVec, 8⟩]

/-- `keccak_open` returns the combined opening at `out` and frames its writes. -/
def KeccakOpenPost (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let out := openOut m
  let r := (keccakOpen inst.size inst first claim (openCommitted m)
    (inputWeights, openInputValue m)).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ point slices s', r = some ((point, slices), s') →
      TStateAt m'.dmem t a s' ∧ KeccakOutAt m'.dmem out point slices) ∧
    Writes m m' keccakOpenStack ([⟨t, tstateBytes⟩, ⟨out, outBytes⟩] ++
      openScratchWrites (openScratch m)) ∧ Saved m m'

/-! ## `first_claim` -/

/-- `first_claim` receives both scalar arguments by reference. -/
def firstOutputValue (m : MachineData) : EW := NativeRustcVm.ewOf m.dmem m.regs.X5.toBitVec

def firstCommitted (m : MachineData) : EW := NativeRustcVm.ewOf m.dmem m.regs.X6.toBitVec

def firstWeights (m : MachineData) : BitVec 64 := m.regs.X7.toBitVec

/-- `first_claim` takes the point, segment, and already batched output words. -/
def FirstClaimPre (inst segment outputWeights : Array EW) (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let ip := m.regs.X1.toBitVec
  let seg := m.regs.X3.toBitVec; let ow := m.regs.X4.toBitVec
  StackOk m firstClaimStack ∧ OutputWindowsAt m ∧
    inst.size = m.regs.X2.toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 ∧
    NativeRustcVm.EWsAt m.dmem ip inst.toList ∧ segment.size = keccakSegmentBits ∧
    NativeRustcVm.EWsAt m.dmem seg segment.toList ∧ outputWeights.size = keccakOutputWords ∧
    NativeRustcVm.EWsAt m.dmem ow outputWeights.toList ∧
    Areas m firstClaimStack [⟨out, 8 + claimBytes⟩, ⟨firstWeights m, weightsBytes⟩]
      [ewsRegion ip inst.size, ewsRegion seg keccakSegmentBits, ewsRegion ow keccakOutputWords,
        outputWindowsRegion, ewsRegion m.regs.X5.toBitVec 1, ewsRegion m.regs.X6.toBitVec 1]

/-- `first_claim` returns `Some` of the initial GKR claim and writes its bit weights. -/
def FirstClaimPost (inst segment outputWeights : Array EW) (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let c := keccakFirstClaim inst segment
    (keccakOutputWeights outputWeights, firstOutputValue m) (firstCommitted m)
  NativeRustcVm.WordAt m'.dmem out 1 ∧ ClaimAt m'.dmem (off out 8) c ∧
    WeightsAt m'.dmem (firstWeights m) c ∧
    Writes m m' firstClaimStack [⟨out, 8 + claimBytes⟩, ⟨firstWeights m, weightsBytes⟩] ∧
    Saved m m'

/-! ## `verify_layer` -/

/-- The part of the scratch `verify_layer` writes: the running claim's bit weights, the layer's
weights, `g`, the columns, the local equality kernel. -/
def layerRegion (scratch : BitVec 64) : Region := ⟨off scratch weightsOff, rowsOff - weightsOff⟩

/-- The bit-weight buffer read by a layer: the first claim at step zero, the running claim
thereafter. -/
def layerInputWeights (m : MachineData) : BitVec 64 :=
  if m.regs.X2.toNat = 0 then m.regs.X4.toBitVec else off m.regs.X4.toBitVec weightsOff

/-- `verify_layer` receives the transcript, log-height, step, claim and scratch. -/
def VerifyLayerPre (a : Region) (s : TState) (c : KeccakClaimW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let cp := m.regs.X3.toBitVec; let sc := m.regs.X4.toBitVec
  StackOk m verifyLayerStack ∧ RcAt m verifyLayerStack ∧ ProjectAt m ∧ RhoAt m ∧ LayerDataAt m ∧
    TStateAt m.dmem t a s ∧ ClaimAt m.dmem cp c ∧ WeightsAt m.dmem (layerInputWeights m) c ∧
    m.regs.X2.toNat < keccakDepth ∧ SegmentsFit m.regs.X1.toNat c ∧
    Areas m verifyLayerStack [⟨t, tstateBytes⟩, ⟨cp, claimBytes⟩, ⟨sc, scratchBytes⟩]
      [a, rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion]

/-- `verify_layer`'s postcondition. -/
def VerifyLayerPost (a : Region) (s : TState) (c : KeccakClaimW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let cp := m.regs.X3.toBitVec; let sc := m.regs.X4.toBitVec
  let r := (verifyKeccakLayer m.regs.X1.toNat m.regs.X2.toNat c).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ c' s', r = some (c', s') → TStateAt m'.dmem t a s' ∧ ClaimAt m'.dmem cp c' ∧
      WeightsAt m'.dmem (off sc weightsOff) c') ∧
    Writes m m' verifyLayerStack
      [⟨t, tstateBytes⟩, ⟨cp, claimBytes⟩, layerRegion sc] ∧ Saved m m'

/-! ## `verify_keccak` -/

/-- `verify_keccak`'s `KeccakOutW` argument. -/
def keccakOutArg (m : MachineData) : BitVec 64 := m.regs.X7.toBitVec

/-- The two contiguous runs of virtual word evaluations in the `KECCAK` table. -/
def KeccakWordValuesFit (values : Array EW) : Prop :=
  keccakOut + keccakOutputWords ≤ values.size ∧ keccakInw + keccakInputWords ≤ values.size

/-- The batched calls made by `verify_keccak`, before selecting the table entry in `keccak_phase`. -/
def verifyKeccakWords (logSteps : Nat) (inst values : Array EW) : VM (Array EW × Array EW) := do
  let (output, inputs) ← keccakClaims
    ((Array.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
    ((Array.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0)
  verifyKeccak logSteps inst output inputs

/-- `verify_keccak` gets both arrays by address and length, and the output address in X7. -/
def VerifyKeccakPre (a : Region) (s : TState) (inst values : Array EW) (m : MachineData) : Prop :=
  let ip := m.regs.X2.toBitVec; let vp := m.regs.X4.toBitVec
  StackOk m verifyKeccakStack ∧ RcAt m verifyKeccakStack ∧ ProjectAt m ∧ RhoAt m ∧ LayerDataAt m ∧
    OutputWindowsAt m ∧ InputWindowsAt m ∧ TStateAt m.dmem m.regs.X0.toBitVec a s ∧
    inst.size = m.regs.X3.toNat ∧ inst.size = m.regs.X1.toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 ∧
    NativeRustcVm.EWsAt m.dmem ip inst.toList ∧ values.size = m.regs.X5.toNat ∧
    KeccakWordValuesFit values ∧ NativeRustcVm.EWsAt m.dmem vp values.toList ∧
    Areas m verifyKeccakStack
      [⟨m.regs.X0.toBitVec, tstateBytes⟩, ⟨m.regs.X6.toBitVec, scratchBytes⟩, ⟨keccakOutArg m, outBytes⟩]
      [a, ewsRegion ip inst.size, ewsRegion vp values.size, rcRegion, projectRegion, rhoRegion,
        embedRegion, yInvRegion, outputWindowsRegion, inputWindowsRegion]

/-- `verify_keccak` returns the model's verdict and confines writes to its workspace. -/
def VerifyKeccakPost (a : Region) (s : TState) (inst values : Array EW) (m m' : MachineData) : Prop :=
  let r := (verifyKeccakWords m.regs.X1.toNat inst values).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ point slices s', r = some ((point, slices), s') →
      TStateAt m'.dmem m.regs.X0.toBitVec a s' ∧ KeccakOutAt m'.dmem (keccakOutArg m) point slices) ∧
    Writes m m' verifyKeccakStack
      [⟨m.regs.X0.toBitVec, tstateBytes⟩, ⟨m.regs.X6.toBitVec, scratchBytes⟩, ⟨keccakOutArg m, outBytes⟩] ∧
    Saved m m'

/-! ## `keccak_phase` -/

/-- The regions `keccak_phase` writes. The column claims are not modified. -/
def keccakPhaseOutputs (m : MachineData) : List Region :=
  [⟨m.regs.X0.toBitVec, tstateBytes⟩, ⟨m.regs.X3.toBitVec, scratchBytes⟩,
    ⟨m.regs.X4.toBitVec, outBytes⟩]

/-- The read-only regions of `keccak_phase`. -/
def keccakPhaseInputs (a : Region) (m : MachineData) : List Region :=
  [a, ⟨m.regs.X2.toBitVec, NativeRustcVm.Tables.tableEvalsBytes⟩, rcRegion, projectRegion,
    rhoRegion, embedRegion, yInvRegion, outputWindowsRegion, inputWindowsRegion]

/-- `keccak_phase` selects the `KECCAK` evaluation with the point and both word ranges present. -/
def KeccakPhasePre (a : Region) (s : TState) (layout : LayoutW)
    (evals : Array (Array EW × Array EW)) (m : MachineData) : Prop :=
  let entry := evals.getD opKeccak (#[], #[])
  StackOk m keccakPhaseStack ∧ RcAt m keccakPhaseStack ∧ ProjectAt m ∧ RhoAt m ∧ LayerDataAt m ∧
    OutputWindowsAt m ∧ InputWindowsAt m ∧ TStateAt m.dmem m.regs.X0.toBitVec a s ∧
    NativeRustcVm.Tables.TableEvalsAt m.dmem m.regs.X2.toBitVec evals ∧
    m.regs.X1.toNat = layout.tableLogHeights.getD opKeccak 0 ∧
    entry.1.size = m.regs.X1.toNat ∧ 4 ≤ entry.1.size ∧ KeccakWordValuesFit entry.2 ∧
    Areas m keccakPhaseStack (keccakPhaseOutputs m) (keccakPhaseInputs a m)

/-- `keccak_phase` returns the exact verdict and, on success, its transcript and opening. -/
def KeccakPhasePost (a : Region) (s : TState) (layout : LayoutW)
    (evals : Array (Array EW × Array EW)) (m m' : MachineData) : Prop :=
  let r := (keccakPhase layout evals).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ point slices s', r = some ((point, slices), s') →
      TStateAt m'.dmem m.regs.X0.toBitVec a s' ∧
        KeccakOutAt m'.dmem m.regs.X4.toBitVec point slices) ∧
    Writes m m' keccakPhaseStack (keccakPhaseOutputs m) ∧ Saved m m'

end

end

end NativeRustcVmArm
