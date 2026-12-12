module

public import NativeRustcVmArm.Code.Vm.FirstClaim.Names
public import NativeRustcVmArm.Code.Vm.InstanceWeights.Names
public import NativeRustcVmArm.Code.Vm.KeccakOpen.Names
public import NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import NativeRustcVmArm.Code.Vm.KeccakPi.Names
public import NativeRustcVmArm.Code.Vm.LinearTranspose.Names
public import NativeRustcVmArm.Code.Vm.Names
public import NativeRustcVmArm.Code.Vm.SlotWeights.Names
public import NativeRustcVmArm.Code.Vm.VerifyKeccak.Names
public import NativeRustcVmArm.Code.Vm.VerifyLayer.Names
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVm.KeccakGkr.Rep
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVm.Tables.Rep
public import NativeRustcVm.Rodata
public import NativeRustcVmArm.Spec.Layout
public import NativeRustcVmArm.Spec.Scaled

/-!
# The contracts of `keccak_gkr.rs`'s functions on AArch64 (phase 6)

Each function uses the stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its
precondition) and returns with the callee-saved registers and SP kept (`Saved`), no byte changed
outside the regions it writes and that stack (`Writes`). The regions it writes and the stack are
data memory, pairwise apart and apart from the regions it reads (`Areas`). The transcript's state
is `TStateAt` (`NativeRustcVm.Transcript`), a claim but its bit weights `ClaimAt`, the bit weights
`WeightsAt`, and `KeccakOutW` `KeccakOutAt` (`NativeRustcVm.KeccakGkr`).
Results are the model's (`NativeVm/Model/KeccakGkr.lean`); a `VM` step's `none` is the Rust's
`None` and on it the contract says nothing more than the frame. The read-only data are the word
windows and `RMFE_PROJECT`, `KECCAK_RHO`, `KECCAK_RC`. A `Scaled` argument is working space.

- `keccak_pi(i)` (X0, `i < 25`): `keccakPi i` in X0.
- `linear_transpose(w, g, columns, out)` (X0 to X3): `out` holds `keccakLinearTranspose` of the
  1600 elements at `w`; `g` and `columns` scratch.
- `instance_weights(out, s)` (X0; `s` in X1, X2; the `Buf<EW, 16>` result at X0): the `Buf` holds
  `keccakInstanceWeights s`.
- `slot_weights(segment, segmentLen, weights, slots, slotLen, row)` (X0 to X5):
  the 64 slice weights for the selected segment states.
- `keccak_open(t, inst, instLen, first, claim, committed, inputValue, scratch, out)`
  (X0 to X7, with the high limb of `inputValue`, `scratch`, and `out` on the stack):
  one opening batching the three claims on `q_keccak`.
- `first_claim(out, inst, instLen, segment, outputWeights, outputValue, committed, weights)`
  (X0 to X7, with the high limb of `committed` and `weights` on the stack): `Some` of
  `keccakFirstClaim` (tag word `1`, the claim from byte `8`), with bit weights at `weights`.
- `verify_layer(t, logSteps, step, claim, scratch, scaled)` (X0 to X5; `step < 12`, the segment kernel
  exists): `verifyKeccakLayer logSteps step c`, the claim at `claim`, its bit weights at
  `scratch.weights`; the first claim's bit weights and the slot weights kept.
- `verify_keccak(t, logSteps, inst, instLen, values, valuesLen, scratch, scaled, out)` (X0 to X7,
  `out` at SP): batch the table's word claims, then run `verifyKeccak`.
- `keccak_phase(t, logSteps, evals, scratch, scaled, out)` (X0 to X5; rustc passed the log-height
  by value and fixed the evaluations' slice to six entries): `keccakPhase layout evals`.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcVm.Transcript
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt KeccakOutAt rowsFlat claimBytes scratchBytes
  weightsBytes weightsOff rowsOff outBytes eqOff wordEqOff)
open NativeRustcVm (Region Disjoint InAny)
open NativeRustcVm.Field (scaledBytes)

@[expose] public section

/-! ## Symbols -/


/-! ## Stacks -/

/-- `keccak_pi` uses no stack. -/
def keccakPiStack : Nat := 0
/-- The stack `linear_transpose` uses: its 80-byte frame (`keccak_pi` uses none). -/
def linearTransposeStack : Nat := 80 + keccakPiStack
/-- The stack `instance_weights` uses: its 976-byte frame and `powers`'s (`memcpy` uses none). -/
def instanceWeightsStack : Nat := 976 + powersStack
/-- The stack `slot_weights` uses: its 208-byte frame and the larger of `eq_kernel` and `EW::mul`. -/
def slotWeightsStack : Nat := 208 + max eqKernelStack ewMulStack
/-- The stack `keccak_open` uses: its 272-byte frame and the largest of its callees'. -/
def keccakOpenStack : Nat :=
  272 + max (max (max grindStack squeezeStack) (max sumcheckPlainStack readScalarsStack))
    (max (max eqKernelStack slotWeightsStack) (max (max mleStack eqEvalStack) (max dotStack ewMulStack)))
/-- The stack `first_claim` uses: its 944-byte frame and the largest of its callees'. -/
def firstClaimStack : Nat := 944 + max (max eqKernelStack ewMulStack) bufExtendStack
/-- The stack `verify_layer` uses: its 2032-byte frame and the largest of its callees'. -/
def verifyLayerStack : Nat :=
  2032 + max (max (max (max readScalarsStack grindStack) (max squeezeStack instanceWeightsStack))
    (max (max sumcheckPlainStack sumcheckLayerStack)
      (max (max polyEvalStack eqKernelStack) (max dotStack linearTransposeStack))))
    (max eqKernelScaledStack (max scaledFillStack scaledMulStack))
/-- The stack `verify_keccak` uses: its 2576-byte frame and the largest of its callees'. -/
def verifyKeccakStack : Nat :=
  2576 + max (max (max grindStack sampleChallengesStack) readScalarStack)
    (max (max (max firstClaimStack verifyLayerStack) keccakOpenStack) (max eqKernelStack dotStack))
/-- The stack `keccak_phase` uses: its 32-byte frame and `verify_keccak`'s. -/
def keccakPhaseStack : Nat := 32 + verifyKeccakStack

section
variable [Labels]

/-! ## Read-only data -/

/-- The address of `RMFE_PROJECT`. -/
def projectAddr : BitVec 64 := (label NativeRustcVmArm.Vm.Symbols.rodata2Label).toBitVec

/-- The address of `KECCAK_RHO`. -/
def rhoAddr : BitVec 64 := (label NativeRustcVmArm.Vm.Symbols.rodata4Label).toBitVec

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

/-- The output word windows. -/
def outputWindowsAddr : BitVec 64 := (label NativeRustcVmArm.Vm.Symbols.rodata0Label).toBitVec

/-- The input word windows. -/
def inputWindowsAddr : BitVec 64 := (label NativeRustcVmArm.Vm.Symbols.rodata1Label).toBitVec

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
def ewsRegion (a : BitVec 64) (n : Nat) : Region := ⟨a, 16 * n⟩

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
    Areas m linearTransposeStack [⟨g, weightsBytes⟩, ⟨col, 5120⟩, ⟨out, weightsBytes⟩]
      [⟨w, weightsBytes⟩, rhoRegion]

/-- `linear_transpose`'s postcondition. -/
def LinearTransposePost (ws : Array EW) (m m' : MachineData) : Prop :=
  let g := m.regs.X1.toBitVec; let col := m.regs.X2.toBitVec; let out := m.regs.X3.toBitVec
  NativeRustcVm.EWsAt m'.dmem out (keccakLinearTranspose ws).toList ∧
    Writes m m' linearTransposeStack [⟨g, weightsBytes⟩, ⟨col, 5120⟩, ⟨out, weightsBytes⟩] ∧
    Saved m m'

/-! ## `instance_weights` -/

/-- `instance_weights`'s precondition: the result's `Buf<EW, 16>` (264 bytes) at X0. -/
def InstanceWeightsPre (m : MachineData) : Prop :=
  StackOk m instanceWeightsStack ∧ Areas m instanceWeightsStack [⟨m.regs.X0.toBitVec, 264⟩] []

/-- `instance_weights`'s postcondition. -/
def InstanceWeightsPost (m m' : MachineData) : Prop :=
  NativeRustcVm.BufEWAt m'.dmem m.regs.X0.toBitVec 16 (keccakInstanceWeights ⟨m.regs.X1, m.regs.X2⟩).toList ∧
    Writes m m' instanceWeightsStack [⟨m.regs.X0.toBitVec, 264⟩] ∧ Saved m m'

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

/-- The high limb of the input word claim and the two pointer arguments at SP. -/
def openInputValue (m : MachineData) : EW :=
  ⟨m.regs.X7, NativeRustcVm.wordOf m.dmem m.regs.SP.toBitVec⟩

def openScratch (m : MachineData) : BitVec 64 :=
  (NativeRustcVm.wordOf m.dmem (off m.regs.SP.toBitVec 8)).toBitVec

def openOut (m : MachineData) : BitVec 64 :=
  (NativeRustcVm.wordOf m.dmem (off m.regs.SP.toBitVec 16)).toBitVec

/-- Only the 64 slot equality weights and two slice rows of the scratch are overwritten. -/
def openScratchWrites (scratch : BitVec 64) : List Region :=
  [ewsRegion (off scratch eqOff) 64, ewsRegion (off scratch rowsOff) (2 * 64)]

/-- `keccak_open` takes the initial and reduced claims with one segment coordinate each. -/
def KeccakOpenPre (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let ip := m.regs.X1.toBitVec; let sc := openScratch m
  let fp := m.regs.X3.toBitVec; let cp := m.regs.X4.toBitVec
  let iw := off sc (wordEqOff + 16 * keccakInputBase)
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
        inputWindowsRegion, ⟨m.regs.SP.toBitVec, 24⟩]

/-- `keccak_open` returns the combined opening at `out` and frames its writes. -/
def KeccakOpenPost (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let out := openOut m
  let r := (keccakOpen inst.size inst first claim ⟨m.regs.X5, m.regs.X6⟩
    (inputWeights, openInputValue m)).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ point slices s', r = some ((point, slices), s') →
      TStateAt m'.dmem t a s' ∧ KeccakOutAt m'.dmem out point slices) ∧
    Writes m m' keccakOpenStack ([⟨t, tstateBytes⟩, ⟨out, outBytes⟩] ++
      openScratchWrites (openScratch m)) ∧ Saved m m'

/-! ## `first_claim` -/

/-- The high limb of the committed claim and the destination of the bit weights at SP. -/
def firstCommitted (m : MachineData) : EW :=
  ⟨m.regs.X7, NativeRustcVm.wordOf m.dmem m.regs.SP.toBitVec⟩

def firstWeights (m : MachineData) : BitVec 64 :=
  (NativeRustcVm.wordOf m.dmem (off m.regs.SP.toBitVec 8)).toBitVec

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
        outputWindowsRegion, ⟨m.regs.SP.toBitVec, 16⟩]

/-- `first_claim` returns `Some` of the initial GKR claim and writes its bit weights. -/
def FirstClaimPost (inst segment outputWeights : Array EW) (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let c := keccakFirstClaim inst segment
    (keccakOutputWeights outputWeights, ⟨m.regs.X5, m.regs.X6⟩) (firstCommitted m)
  NativeRustcVm.WordAt m'.dmem out 1 ∧ ClaimAt m'.dmem (off out 8) c ∧
    WeightsAt m'.dmem (firstWeights m) c ∧
    Writes m m' firstClaimStack [⟨out, 8 + claimBytes⟩, ⟨firstWeights m, weightsBytes⟩] ∧
    Saved m m'

/-! ## `verify_layer` -/

/-- The part of the scratch `verify_layer` writes: the running claim's bit weights, the layer's
weights, `g`, the columns, the local equality kernel. -/
def layerRegion (scratch : BitVec 64) : Region := ⟨off scratch weightsOff, rowsOff - weightsOff⟩

/-- `verify_layer`'s precondition: the `TState` at X0, `logSteps` (X1), `step < 12` (X2), the
claim `c` at X3, its bit weights at the scratch's (X4) `weights`; the `Scaled` (X5) written. -/
def VerifyLayerPre (a : Region) (s : TState) (c : KeccakClaimW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let cp := m.regs.X3.toBitVec; let sc := m.regs.X4.toBitVec
  let sd := m.regs.X5.toBitVec
  StackOk m verifyLayerStack ∧ RcAt m verifyLayerStack ∧ ProjectAt m ∧ RhoAt m ∧
    TStateAt m.dmem t a s ∧ ClaimAt m.dmem cp c ∧ WeightsAt m.dmem (off sc weightsOff) c ∧
    m.regs.X2.toNat < keccakDepth ∧ SegmentsFit m.regs.X1.toNat c ∧
    Areas m verifyLayerStack
      [⟨t, tstateBytes⟩, ⟨cp, claimBytes⟩, ⟨sc, scratchBytes⟩, ⟨sd, scaledBytes⟩]
      [a, rcRegion, projectRegion, rhoRegion]

/-- `verify_layer`'s postcondition. -/
def VerifyLayerPost (a : Region) (s : TState) (c : KeccakClaimW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let cp := m.regs.X3.toBitVec; let sc := m.regs.X4.toBitVec
  let sd := m.regs.X5.toBitVec
  let r := (verifyKeccakLayer m.regs.X1.toNat m.regs.X2.toNat c).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ c' s', r = some (c', s') → TStateAt m'.dmem t a s' ∧ ClaimAt m'.dmem cp c' ∧
      WeightsAt m'.dmem (off sc weightsOff) c') ∧
    Writes m m' verifyLayerStack
      [⟨t, tstateBytes⟩, ⟨cp, claimBytes⟩, layerRegion sc, ⟨sd, scaledBytes⟩] ∧ Saved m m'

/-! ## `verify_keccak` -/

/-- `verify_keccak`'s `KeccakOutW`: the word at SP. -/
def keccakOutArg (m : MachineData) : BitVec 64 :=
  (NativeRustcVm.wordOf m.dmem m.regs.SP.toBitVec).toBitVec

/-- The two contiguous runs of virtual word evaluations in the `KECCAK` table. -/
def KeccakWordValuesFit (values : Array EW) : Prop :=
  keccakOut + keccakOutputWords ≤ values.size ∧ keccakInw + keccakInputWords ≤ values.size

/-- The batched calls made by `verify_keccak`, before selecting the table entry in `keccak_phase`. -/
def verifyKeccakWords (logSteps : Nat) (inst values : Array EW) : VM (Array EW × Array EW) := do
  let (output, inputs) ← keccakClaims
    ((Array.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
    ((Array.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0)
  verifyKeccak logSteps inst output inputs

/-- `verify_keccak` gets both arrays by address and length, and the output address at SP. -/
def VerifyKeccakPre (a : Region) (s : TState) (inst values : Array EW) (m : MachineData) : Prop :=
  let ip := m.regs.X2.toBitVec; let vp := m.regs.X4.toBitVec
  StackOk m verifyKeccakStack ∧ RcAt m verifyKeccakStack ∧ ProjectAt m ∧ RhoAt m ∧
    OutputWindowsAt m ∧ InputWindowsAt m ∧ TStateAt m.dmem m.regs.X0.toBitVec a s ∧
    inst.size = m.regs.X3.toNat ∧ inst.size = m.regs.X1.toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 ∧
    NativeRustcVm.EWsAt m.dmem ip inst.toList ∧ values.size = m.regs.X5.toNat ∧
    KeccakWordValuesFit values ∧ NativeRustcVm.EWsAt m.dmem vp values.toList ∧
    Areas m verifyKeccakStack
      [⟨m.regs.X0.toBitVec, tstateBytes⟩, ⟨m.regs.X6.toBitVec, scratchBytes⟩,
        ⟨m.regs.X7.toBitVec, scaledBytes⟩, ⟨keccakOutArg m, outBytes⟩]
      [a, ewsRegion ip inst.size, ewsRegion vp values.size, rcRegion, projectRegion, rhoRegion,
        outputWindowsRegion, inputWindowsRegion, ⟨m.regs.SP.toBitVec, 8⟩]

/-- `verify_keccak` returns the model's verdict and confines writes to its workspace. -/
def VerifyKeccakPost (a : Region) (s : TState) (inst values : Array EW) (m m' : MachineData) : Prop :=
  let r := (verifyKeccakWords m.regs.X1.toNat inst values).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ point slices s', r = some ((point, slices), s') →
      TStateAt m'.dmem m.regs.X0.toBitVec a s' ∧ KeccakOutAt m'.dmem (keccakOutArg m) point slices) ∧
    Writes m m' verifyKeccakStack
      [⟨m.regs.X0.toBitVec, tstateBytes⟩, ⟨m.regs.X6.toBitVec, scratchBytes⟩,
        ⟨m.regs.X7.toBitVec, scaledBytes⟩, ⟨keccakOutArg m, outBytes⟩] ∧ Saved m m'

/-! ## `keccak_phase` -/

/-- The regions written by Phase 6. The column claims are not modified. -/
def keccakPhaseOutputs (m : MachineData) : List Region :=
  [⟨m.regs.X0.toBitVec, tstateBytes⟩, ⟨m.regs.X3.toBitVec, scratchBytes⟩,
    ⟨m.regs.X4.toBitVec, scaledBytes⟩, ⟨m.regs.X5.toBitVec, outBytes⟩]

/-- The read-only regions of Phase 6. -/
def keccakPhaseInputs (a : Region) (m : MachineData) : List Region :=
  [a, ⟨m.regs.X2.toBitVec, NativeRustcVm.Tables.tableEvalsBytes⟩, rcRegion, projectRegion,
    rhoRegion, outputWindowsRegion, inputWindowsRegion]

/-- `keccak_phase` selects the `KECCAK` evaluation with the point and both word ranges present. -/
def KeccakPhasePre (a : Region) (s : TState) (layout : LayoutW)
    (evals : Array (Array EW × Array EW)) (m : MachineData) : Prop :=
  let entry := evals.getD opKeccak (#[], #[])
  StackOk m keccakPhaseStack ∧ RcAt m keccakPhaseStack ∧ ProjectAt m ∧ RhoAt m ∧
    OutputWindowsAt m ∧ InputWindowsAt m ∧ TStateAt m.dmem m.regs.X0.toBitVec a s ∧
    NativeRustcVm.Tables.TableEvalsAt m.dmem m.regs.X2.toBitVec evals ∧
    m.regs.X1.toNat = layout.tableLogHeights.getD opKeccak 0 ∧
    entry.1.size = m.regs.X1.toNat ∧ 4 ≤ entry.1.size ∧ KeccakWordValuesFit entry.2 ∧
    Areas m keccakPhaseStack (keccakPhaseOutputs m) (keccakPhaseInputs a m)

/-- Phase 6 returns the exact verdict and, on success, its transcript and opening. -/
def KeccakPhasePost (a : Region) (s : TState) (layout : LayoutW)
    (evals : Array (Array EW × Array EW)) (m m' : MachineData) : Prop :=
  let r := (keccakPhase layout evals).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ point slices s', r = some ((point, slices), s') →
      TStateAt m'.dmem m.regs.X0.toBitVec a s' ∧
        KeccakOutAt m'.dmem m.regs.X5.toBitVec point slices) ∧
    Writes m m' keccakPhaseStack (keccakPhaseOutputs m) ∧ Saved m m'

end

end

end NativeRustcVmArm
