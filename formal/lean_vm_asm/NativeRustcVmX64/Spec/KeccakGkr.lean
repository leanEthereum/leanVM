module

public import NativeRustcVmX64.Spec.Sumcheck
public import NativeRustcVmX64.Spec.Layout
public import NativeRustcVmX64.Spec.Scaled
public import Elf.X64.Spec.Got
public import NativeRustcVm.KeccakGkr.Rep
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVm.Tables.Rep
public import NativeRustcVm.Rodata
public import NativeRustcVmX64.Code.Vm.FirstClaim.Names
public import NativeRustcVmX64.Code.Vm.InstanceWeights.Names
public import NativeRustcVmX64.Code.Vm.KeccakOpen.Names
public import NativeRustcVmX64.Code.Vm.KeccakPhase.Names
public import NativeRustcVmX64.Code.Vm.KeccakPi.Names
public import NativeRustcVmX64.Code.Vm.LinearTranspose.Names
public import NativeRustcVmX64.Code.Vm.Names
public import NativeRustcVmX64.Code.Vm.SlotWeights.Names
public import NativeRustcVmX64.Code.Vm.VerifyKeccak.Names
public import NativeRustcVmX64.Code.Vm.VerifyLayer.Names

/-!
# The contracts of `keccak_gkr.rs`'s functions on x86-64

The AArch64 contracts (`NativeRustcVmArm.Spec.KeccakGkr`) with the System V registers: arguments in
RDI, RSI, RDX, RCX, R8, R9, then on the stack above the return address (`stackArg`, mapped by
`ArgsOk`, a region the function reads); an `Option<()>` result in AL (`OkAl`). Each function uses
the stack below RSP (`<fn>Stack` bytes: its pushes, its frame, the stack arguments it pushes for a
call, its callees' return addresses and stacks; `StackOk` also maps its return address at RSP)
and returns with the callee-saved registers kept (and RSP 8 above, `Spec`), no byte changed
outside the regions it writes and that stack (`Writes`). The regions it writes and the stack with
the return address are data memory, pairwise apart and apart from the regions it reads (`Areas`).
Functions that call `memcpy`, directly or through transcript and sumcheck callees, additionally
require its actual loader slot bytes (`GotAt`). That read-only slot is protected from the same
caller areas, stack arguments and read-only tables; it is never a writable region. The GKR call
graph does not reach `memset`. Pure arithmetic and permutation helpers have no loader premise.
The transcript's state is `TStateAt`, a claim without its bit weights is `ClaimAt`, its bit
weights are `WeightsAt`, `KeccakOutW` is `KeccakOutAt`, and the tables' evaluations are
`TableEvalsAt`. Results follow `NativeVm/Model/KeccakGkr.lean`: the verifier functions return the
model's `Option` discriminant, and on `Some` they return its updated transcript and result.
The read-only data are the word windows, `RMFE_PROJECT`, `KECCAK_RHO` and `KECCAK_RC`.

The System V ABI passes slice pointers and lengths as separate words. In `verify_keccak` the
scratch, `Scaled` and output pointers are on the stack; `keccak_phase` takes its output in R9
and does not write column claims.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcVm.Transcript
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt KeccakOutAt claimBytes scratchBytes weightsBytes
  weightsOff eqOff rowsOff wordEqOff outBytes)
open NativeRustcVm (Region Disjoint InAny)
open NativeRustcVm.Field (scaledBytes)

@[expose] public section

/-! ## Stacks -/

/-- `keccak_pi` uses no stack. -/
def keccakPiStack : Nat := 0
/-- The stack `linear_transpose` uses: 7 pushes, `keccak_pi`'s return address and stack. -/
def linearTransposeStack : Nat := 56 + 8 + keccakPiStack
/-- The stack `instance_weights` uses: 6 pushes, its 984-byte frame, `powers`' return address
and stack (above `memcpy`'s). -/
def instanceWeightsStack : Nat := 48 + 984 + 8 + powersStack
/-- The stack `slot_weights` uses: six pushes, its 136-byte frame, and the callee's return
address and stack. -/
def slotWeightsStack : Nat := 48 + 136 + 8 + max eqKernelStack ewMulStack
/-- The stack `keccak_open` uses: six pushes, its 216-byte frame, and the callee's return address
and stack. The `sumcheck` count occupies a word in the frame. -/
def keccakOpenStack : Nat :=
  48 + 216 + 8 + max (max sumcheckPlainStack readScalarsStack)
    (max (max (max grindStack squeezeStack) (max bitLengthStack eqKernelStack))
      (max (max slotWeightsStack ewMulStack) (max mleStack (max eqEvalStack dotStack))))
/-- The stack `first_claim` uses: six pushes, its 840-byte frame, and the callee's return
address and stack (`memcpy` uses none). -/
def firstClaimStack : Nat := 48 + 840 + 8 + max eqKernelStack (max ewMulStack bufEWExtendStack)
/-- The stack `verify_layer` uses: 6 pushes, its 1944-byte frame, then the 16 bytes of stack
arguments (and padding) it pushes for the two `sumcheck`s, or none for the other callees, a
return address and the callee's stack (`memcpy` uses none). -/
def verifyLayerStack : Nat :=
  48 + 1944 + 8 + max (max (16 + max sumcheckPlainStack sumcheckLayerStack)
    (max (max (max readScalarsStack grindStack) (max squeezeStack instanceWeightsStack))
      (max (max (max polyEvalStack eqKernelStack) (max dotStack linearTransposeStack))
        (max (max sumEStack bitLengthStack) (max ewMulStack bufEWExtendStack)))))
      (max eqKernelScaledStack (max scaledFillStack scaledMulStack))
/-- The stack `verify_keccak` uses: six pushes, its 2488-byte frame, up to 48 bytes of outgoing
arguments, and the callee's return address and stack (`memcpy` uses none). -/
def verifyKeccakStack : Nat :=
  48 + 2488 + 8 + max (max (32 + firstClaimStack) (48 + keccakOpenStack))
    (max verifyLayerStack (max (max sampleChallengesStack eqKernelStack)
      (max dotStack (max (max grindStack bitLengthStack) readScalarStack))))
/-- The stack `keccak_phase` uses: three pushes, eight bytes of padding, 24 bytes of outgoing
arguments, and `verify_keccak`'s return address and stack. -/
def keccakPhaseStack : Nat := 64 + verifyKeccakStack

section
variable [Labels]

/-! ## Read-only data -/

/-- The address of `RMFE_PROJECT`. -/
def projectAddr : BitVec 64 := (label NativeRustcVmX64.Vm.Symbols.rodata2Label).toBitVec

/-- The address of `KECCAK_RHO`. -/
def rhoAddr : BitVec 64 := (label NativeRustcVmX64.Vm.Symbols.rodata4Label).toBitVec

/-- `KECCAK_RHO`'s bytes: each offset a little-endian `u32` (`RodataAt`'s `.keccakRho` item). -/
def rhoBytes : List UInt8 := NativeRustcVm.Data.Item.bytes .keccakRho

/-- `RMFE_PROJECT` is at its label. -/
def ProjectAt (m : MachineData) : Prop :=
  NativeRustcVm.WordsAt m.dmem projectAddr rmfeProjectW.toList

/-- `KECCAK_RHO` is at its label. -/
def RhoAt (m : MachineData) : Prop := NativeRustcVm.BytesAt m.dmem rhoAddr rhoBytes

/-- The round constants' region. -/
def rcRegion : Region := ⟨rcAddr, 192⟩
/-- `RMFE_PROJECT`'s region. -/
def projectRegion : Region := ⟨projectAddr, 128⟩
/-- `KECCAK_RHO`'s region. -/
def rhoRegion : Region := ⟨rhoAddr, 100⟩

/-- The output-word windows' region. -/
def outputWindowsRegion : Region :=
  ⟨(label NativeRustcVmX64.Vm.Symbols.rodata0Label).toBitVec, 64 * keccakOutputWords⟩

/-- The input-word windows' region. -/
def inputWindowsRegion : Region :=
  ⟨(label NativeRustcVmX64.Vm.Symbols.rodata1Label).toBitVec, 64 * keccakInputWords⟩

/-- The output-word windows at their code label. -/
def OutputWindowsAt (m : MachineData) : Prop :=
  NativeRustcVm.BytesAt m.dmem outputWindowsRegion.addr
    (NativeRustcVm.Data.Item.bytes .keccakOutputWindows)

/-- The input-word windows at their code label. -/
def InputWindowsAt (m : MachineData) : Prop :=
  NativeRustcVm.BytesAt m.dmem inputWindowsRegion.addr
    (NativeRustcVm.Data.Item.bytes .keccakInputWindows)

/-! ## Footprints -/

/-- The `n` bytes of stack below RSP and the return address at RSP as a region. -/
def stackRegion (m : MachineData) (n : Nat) : Region := ⟨stackBelow m n, n + 8⟩

/-- The `k` argument words on the stack above the return address as a region. -/
def argsRegion (m : MachineData) (k : Nat) : Region := ⟨rspOf m + 8#64, 8 * k⟩

/-- The regions a function using `n` bytes of stack writes (`ws`) and reads (`rs`): data memory,
not wrapping; the written ones and the stack (with the return address) pairwise apart, and apart
from the read ones. -/
def Areas (m : MachineData) (n : Nat) (ws rs : List Region) : Prop :=
  (∀ r ∈ ws ++ rs, r.Ok m.dmem) ∧ Disjoint (stackRegion m n :: ws) ∧
    ∀ w ∈ stackRegion m n :: ws, ∀ r ∈ rs, NativeRustcVm.Apart w.addr w.size r.addr r.size

/-- Memory changes only in the regions `ws` and the `n` bytes of stack below RSP. -/
def Writes (m m' : MachineData) (n : Nat) (ws : List Region) : Prop :=
  NativeRustcVm.SameOutside m.dmem m'.dmem (InAny (⟨stackBelow m n, n⟩ :: ws))

/-- `n` elements of `E` from `a` as a region. -/
def ewsRegion (a : BitVec 64) (n : Nat) : Region := ⟨a, 16 * n⟩

/-- The phase supplies at least the four low instance coordinates. The segment kernel
(`eq_kernel` into four elements) has one or two coordinates past the pack's. -/
def SegmentsFit (logSteps : Nat) (c : KeccakClaimW) : Prop :=
  logSteps - 4 < c.point.size ∧ c.point.size - (logSteps - 4) ≤ 2 ∧ 4 ≤ logSteps

/-! ## `keccak_pi` -/

/-- `keccak_pi`'s precondition. -/
def KeccakPiPre (m : MachineData) : Prop := StackOk m keccakPiStack ∧ (reg m .rdi).toNat < 25

/-- `keccak_pi`'s postcondition. -/
def KeccakPiPost (m m' : MachineData) : Prop :=
  (reg m' .rax).toNat = keccakPi (reg m .rdi).toNat ∧ m'.dmem = m.dmem ∧ Saved m m'

/-! ## `linear_transpose` -/

/-- `linear_transpose`'s precondition: the 1600 elements `ws` at `w` (RDI); `g` (RSI), `columns`
(RDX), `out` (RCX) written. -/
def LinearTransposePre (ws : Array EW) (m : MachineData) : Prop :=
  let w := reg m .rdi; let g := reg m .rsi; let col := reg m .rdx; let out := reg m .rcx
  StackOk m linearTransposeStack ∧ RhoAt m ∧ ws.size = keccakBits ∧
    NativeRustcVm.EWsAt m.dmem w ws.toList ∧
    Areas m linearTransposeStack [⟨g, weightsBytes⟩, ⟨col, 5120⟩, ⟨out, weightsBytes⟩]
      [⟨w, weightsBytes⟩, rhoRegion]

/-- `linear_transpose`'s postcondition. -/
def LinearTransposePost (ws : Array EW) (m m' : MachineData) : Prop :=
  let g := reg m .rsi; let col := reg m .rdx; let out := reg m .rcx
  NativeRustcVm.EWsAt m'.dmem out (keccakLinearTranspose ws).toList ∧
    Writes m m' linearTransposeStack [⟨g, weightsBytes⟩, ⟨col, 5120⟩, ⟨out, weightsBytes⟩] ∧
    Saved m m'

/-! ## `instance_weights` -/

/-- `instance_weights`'s precondition: the result's `Buf<EW, 16>` (264 bytes) at RDI. -/
def InstanceWeightsPre (m : MachineData) : Prop :=
  StackOk m instanceWeightsStack ∧ Areas m instanceWeightsStack [⟨reg m .rdi, 264⟩] [] ∧
    GotAt m instanceWeightsStack [(reg m .rdi, 264)] ["memcpy"]

/-- `instance_weights`'s postcondition. -/
def InstanceWeightsPost (m m' : MachineData) : Prop :=
  NativeRustcVm.BufEWAt m'.dmem (reg m .rdi) 16
      (keccakInstanceWeights (ewArg (reg m .rsi) (reg m .rdx))).toList ∧
    Writes m m' instanceWeightsStack [⟨reg m .rdi, 264⟩] ∧ Saved m m'

/-! ## `slot_weights` -/

/-- `slot_weights` reads segment coordinates (RDI, RSI), bit weights (RDX), and complete groups
of lane weights (RCX, R8), and writes one row (R9). -/
def SlotWeightsPre (segment weights slots : Array EW) (m : MachineData) : Prop :=
  let sp := reg m .rdi; let w := reg m .rdx; let sl := reg m .rcx; let row := reg m .r9
  StackOk m slotWeightsStack ∧
    segment.size = (reg m .rsi).toNat ∧ segment.size = keccakSegmentBits ∧
    weights.size = keccakBits ∧ slots.size = (reg m .r8).toNat ∧
    (slots.size = 25 ∨ slots.size = 50) ∧
    NativeRustcVm.EWsAt m.dmem sp segment.toList ∧
    NativeRustcVm.EWsAt m.dmem w weights.toList ∧
    NativeRustcVm.EWsAt m.dmem sl slots.toList ∧
    Areas m slotWeightsStack [ewsRegion row kBits]
      [ewsRegion sp segment.size, ⟨w, weightsBytes⟩, ewsRegion sl slots.size]

/-- `slot_weights` succeeds and writes exactly the slice row. -/
def SlotWeightsPost (segment weights slots : Array EW) (m m' : MachineData) : Prop :=
  let row := reg m .r9
  OkAl m' true ∧
    NativeRustcVm.EWsAt m'.dmem row (NativeRustcVm.KeccakGkr.slotRow segment weights slots).toList ∧
    Writes m m' slotWeightsStack [ewsRegion row kBits] ∧ Saved m m'

/-! ## `keccak_open` -/

/-- The opening's committed evaluation, passed in R9 and stack argument `0`. -/
def openCommitted (m : MachineData) : EW := ewArg (reg m .r9) (stackArg m 0)
/-- The input-word evaluation, passed in stack arguments `1` and `2`. -/
def openInputValue (m : MachineData) : EW := ewArg (stackArg m 1) (stackArg m 2)
/-- The scratch address, passed in stack argument `3`. -/
def openScratch (m : MachineData) : BitVec 64 := stackArg m 3
/-- The `KeccakOutW` address, passed in stack argument `4`. -/
def openOut (m : MachineData) : BitVec 64 := stackArg m 4

/-- The scratch areas written by the combined opening. -/
def openWrites (m : MachineData) : List Region :=
  [⟨reg m .rdi, tstateBytes⟩, ⟨openOut m, outBytes⟩,
    ewsRegion (off (openScratch m) eqOff) (2 ^ qkeccakSlotBits),
    ⟨off (openScratch m) rowsOff, NativeRustcVm.KeccakGkr.rowsBytes⟩]

/-- `keccak_open`'s precondition: the two claims and instance point, and the input-word equality
weights in the scratch. The segment point of each claim has one coordinate. -/
def KeccakOpenPre (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m : MachineData) : Prop :=
  let t := reg m .rdi; let ip := reg m .rsi; let fp := reg m .rcx; let cp := reg m .r8
  let sc := openScratch m
  let iw := off sc (wordEqOff + 16 * keccakInputBase)
  let rs := [a, ewsRegion ip inst.size, ⟨fp, claimBytes⟩, ⟨cp, claimBytes⟩,
    ⟨sc, weightsBytes⟩, ⟨off sc weightsOff, weightsBytes⟩, ewsRegion iw keccakInputWords,
    rcRegion, inputWindowsRegion, argsRegion m 5]
  StackOk m keccakOpenStack ∧ ArgsOk m 5 ∧ RcAt m keccakOpenStack ∧ InputWindowsAt m ∧
    TStateAt m.dmem t a s ∧ inst.size = (reg m .rdx).toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 ∧
    NativeRustcVm.EWsAt m.dmem ip inst.toList ∧
    ClaimAt m.dmem fp first ∧ ClaimAt m.dmem cp claim ∧
    first.point.size = inst.size - 4 + 1 ∧ claim.point.size = inst.size - 4 + 1 ∧
    WeightsAt m.dmem sc first ∧ WeightsAt m.dmem (off sc weightsOff) claim ∧
    inputWeights.size = keccakInputWords ∧ NativeRustcVm.EWsAt m.dmem iw inputWeights.toList ∧
    Areas m keccakOpenStack (openWrites m) rs ∧
    GotAt m keccakOpenStack ((openWrites m ++ rs).map fun r ↦ (r.addr, r.size)) ["memcpy"]

/-- `keccak_open` returns the combined opening's verdict, point and slices. -/
def KeccakOpenPost (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m m' : MachineData) : Prop :=
  let r := (keccakOpen inst.size inst first claim (openCommitted m)
    (inputWeights, openInputValue m)).run s
  OkAl m' r.isSome ∧
    (∀ pt sl s', r = some ((pt, sl), s') → TStateAt m'.dmem (reg m .rdi) a s' ∧
      KeccakOutAt m'.dmem (openOut m) pt sl) ∧
    Writes m m' keccakOpenStack (openWrites m) ∧ Saved m m'

/-! ## `first_claim` -/

/-- `first_claim`'s committed value: stack arguments `1` and `2`. -/
def firstCommitted (m : MachineData) : EW := ewArg (stackArg m 1) (stackArg m 2)
/-- `first_claim`'s bit weights' address: stack argument `3`. -/
def firstWeights (m : MachineData) : BitVec 64 := stackArg m 3
/-- `first_claim`'s batched output value: R9 and stack argument `0`. -/
def firstOutputValue (m : MachineData) : EW := ewArg (reg m .r9) (stackArg m 0)

/-- `first_claim`'s precondition: the instance point, segment point and word weights; the
result (RDI, 776 bytes) and bit weights at `firstWeights` are written. -/
def FirstClaimPre (inst segment outputWeights : Array EW) (m : MachineData) : Prop :=
  let out := reg m .rdi; let ip := reg m .rsi
  let ws := [⟨out, 8 + claimBytes⟩, ⟨firstWeights m, weightsBytes⟩]
  let rs := [ewsRegion ip inst.size, ewsRegion (reg m .rcx) keccakSegmentBits,
    ewsRegion (reg m .r8) keccakOutputWords, outputWindowsRegion, argsRegion m 4]
  StackOk m firstClaimStack ∧ ArgsOk m 4 ∧ OutputWindowsAt m ∧
    inst.size = (reg m .rdx).toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 ∧
    NativeRustcVm.EWsAt m.dmem ip inst.toList ∧
    segment.size = keccakSegmentBits ∧ NativeRustcVm.EWsAt m.dmem (reg m .rcx) segment.toList ∧
    outputWeights.size = keccakOutputWords ∧
    NativeRustcVm.EWsAt m.dmem (reg m .r8) outputWeights.toList ∧
    Areas m firstClaimStack ws rs ∧
    GotAt m firstClaimStack ((ws ++ rs).map fun r ↦ (r.addr, r.size)) ["memcpy"]

/-- `first_claim` succeeds and returns the initial claim and the output bit weights. -/
def FirstClaimPost (inst segment outputWeights : Array EW) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  let c := keccakFirstClaim inst segment (keccakOutputWeights outputWeights, firstOutputValue m)
    (firstCommitted m)
  NativeRustcVm.WordAt m'.dmem out 1 ∧ ClaimAt m'.dmem (off out 8) c ∧
    WeightsAt m'.dmem (firstWeights m) c ∧
    Writes m m' firstClaimStack [⟨out, 8 + claimBytes⟩, ⟨firstWeights m, weightsBytes⟩] ∧
    Saved m m'

/-! ## `verify_layer` -/

/-- The part of the scratch `verify_layer` writes: the running claim's bit weights, the layer's
weights, `g`, the columns, the local equality kernel. -/
def layerRegion (scratch : BitVec 64) : Region := ⟨off scratch weightsOff, rowsOff - weightsOff⟩

/-- `verify_layer`'s precondition: the `TState` at RDI, `logSteps` (RSI), `step < 12` (RDX), the
claim `c` at RCX, its bit weights at the scratch's (R8) `weights`; the `Scaled` (R9) written. -/
def VerifyLayerPre (a : Region) (s : TState) (c : KeccakClaimW) (m : MachineData) : Prop :=
  let t := reg m .rdi; let cp := reg m .rcx; let sc := reg m .r8; let sd := reg m .r9
  StackOk m verifyLayerStack ∧ RcAt m verifyLayerStack ∧ ProjectAt m ∧ RhoAt m ∧
    TStateAt m.dmem t a s ∧ ClaimAt m.dmem cp c ∧ WeightsAt m.dmem (off sc weightsOff) c ∧
    (reg m .rdx).toNat < keccakDepth ∧ SegmentsFit (reg m .rsi).toNat c ∧
    Areas m verifyLayerStack
      [⟨t, tstateBytes⟩, ⟨cp, claimBytes⟩, ⟨sc, scratchBytes⟩, ⟨sd, scaledBytes⟩]
      [a, rcRegion, projectRegion, rhoRegion] ∧
    GotAt m verifyLayerStack
      [(t, tstateBytes), (cp, claimBytes), (sc, scratchBytes), (sd, scaledBytes), (a.addr, a.size),
        (rcAddr, 192), (projectAddr, 128), (rhoAddr, 100)] ["memcpy"]

/-- `verify_layer`'s postcondition. -/
def VerifyLayerPost (a : Region) (s : TState) (c : KeccakClaimW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let cp := reg m .rcx; let sc := reg m .r8; let sd := reg m .r9
  let r := (verifyKeccakLayer (reg m .rsi).toNat (reg m .rdx).toNat c).run s
  OkAl m' r.isSome ∧
    (∀ c' s', r = some (c', s') → TStateAt m'.dmem t a s' ∧ ClaimAt m'.dmem cp c' ∧
      WeightsAt m'.dmem (off sc weightsOff) c') ∧
    Writes m m' verifyLayerStack
      [⟨t, tstateBytes⟩, ⟨cp, claimBytes⟩, layerRegion sc, ⟨sd, scaledBytes⟩] ∧ Saved m m'

/-! ## `verify_keccak` -/

/-- The scratch, `Scaled` and `KeccakOutW` are three stack arguments. -/
def keccakScratch (m : MachineData) : BitVec 64 := stackArg m 0
def keccakScaled (m : MachineData) : BitVec 64 := stackArg m 1
def keccakOutArg (m : MachineData) : BitVec 64 := stackArg m 2

/-- The updated transcript, scratch, `Scaled`, and combined opening. -/
def keccakWrites (t sc sd out : BitVec 64) : List Region :=
  [⟨t, tstateBytes⟩, ⟨sc, scratchBytes⟩, ⟨sd, scaledBytes⟩, ⟨out, outBytes⟩]

/-- The read-only data used by the GKR reduction. -/
def keccakTables : List Region :=
  [rcRegion, projectRegion, rhoRegion, outputWindowsRegion, inputWindowsRegion]

/-- The model's two word-evaluation slices, batched and reduced in assembly. -/
def verifyKeccakValues (logSteps : Nat) (inst values : Array EW) : VM (Array EW × Array EW) := do
  let (output, inputs) ← NativeVm.Model.keccakClaims
    ((Array.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
    ((Array.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0)
  verifyKeccak logSteps inst output inputs

/-- `verify_keccak` reads the instance point (RDX, RCX) and table evaluations (R8, R9).
The table phase supplies both full word-evaluation slices and between four and thirty
instance coordinates. -/
def VerifyKeccakPre (a : Region) (s : TState) (inst values : Array EW) (m : MachineData) : Prop :=
  let ip := reg m .rdx; let vp := reg m .r8
  let ws := keccakWrites (reg m .rdi) (keccakScratch m) (keccakScaled m) (keccakOutArg m)
  let rs := [a, ewsRegion ip inst.size, ewsRegion vp values.size] ++
    keccakTables ++ [argsRegion m 3]
  StackOk m verifyKeccakStack ∧ ArgsOk m 3 ∧ RcAt m verifyKeccakStack ∧ ProjectAt m ∧ RhoAt m ∧
    OutputWindowsAt m ∧ InputWindowsAt m ∧ TStateAt m.dmem (reg m .rdi) a s ∧
    inst.size = (reg m .rcx).toNat ∧ inst.size = (reg m .rsi).toNat ∧
    4 ≤ inst.size ∧ inst.size ≤ 30 ∧ NativeRustcVm.EWsAt m.dmem ip inst.toList ∧
    values.size = (reg m .r9).toNat ∧ keccakInw + keccakInputWords ≤ values.size ∧
    NativeRustcVm.EWsAt m.dmem vp values.toList ∧
    Areas m verifyKeccakStack ws rs ∧
    GotAt m verifyKeccakStack ((ws ++ rs).map fun r ↦ (r.addr, r.size)) ["memcpy"]

/-- `verify_keccak`'s verdict and, on success, its transcript and opening. -/
def VerifyKeccakPost (a : Region) (s : TState) (inst values : Array EW)
    (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let out := keccakOutArg m
  let r := (verifyKeccakValues (reg m .rsi).toNat inst values).run s
  OkAl m' r.isSome ∧
    (∀ pt sl s', r = some ((pt, sl), s') → TStateAt m'.dmem t a s' ∧ KeccakOutAt m'.dmem out pt sl) ∧
    Writes m m' verifyKeccakStack (keccakWrites t (keccakScratch m) (keccakScaled m) out) ∧
    Saved m m'

/-! ## `keccak_phase` -/

/-- The phase elides the layout pointer, taking KECCAK's log height in RSI; RDX is the
table evaluations. The phase does not write column claims. -/
def KeccakPhasePre (a : Region) (s : TState) (layout : LayoutW)
    (evals : Array (Array EW × Array EW)) (m : MachineData) : Prop :=
  let ev := reg m .rdx
  let ws := keccakWrites (reg m .rdi) (reg m .rcx) (reg m .r8) (reg m .r9)
  let rs := [a, ⟨ev, NativeRustcVm.Tables.tableEvalsBytes⟩] ++ keccakTables
  StackOk m keccakPhaseStack ∧ RcAt m keccakPhaseStack ∧ ProjectAt m ∧ RhoAt m ∧
    OutputWindowsAt m ∧ InputWindowsAt m ∧ TStateAt m.dmem (reg m .rdi) a s ∧
    NativeRustcVm.Tables.TableEvalsAt m.dmem ev evals ∧
    (reg m .rsi).toNat = layout.tableLogHeights.getD opKeccak 0 ∧
    (evals.getD opKeccak (#[], #[])).1.size = (reg m .rsi).toNat ∧
    4 ≤ (reg m .rsi).toNat ∧ keccakInw + keccakInputWords ≤ (evals.getD opKeccak (#[], #[])).2.size ∧
    Areas m keccakPhaseStack ws rs ∧
    GotAt m keccakPhaseStack ((ws ++ rs).map fun r ↦ (r.addr, r.size)) ["memcpy"]

/-- `keccak_phase`'s verdict and, on success, its transcript and opening. -/
def KeccakPhasePost (a : Region) (s : TState) (layout : LayoutW)
    (evals : Array (Array EW × Array EW)) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let out := reg m .r9
  let r := (keccakPhase layout evals).run s
  OkAl m' r.isSome ∧
    (∀ pt sl s', r = some ((pt, sl), s') → TStateAt m'.dmem t a s' ∧ KeccakOutAt m'.dmem out pt sl) ∧
    Writes m m' keccakPhaseStack
      (keccakWrites t (reg m .rcx) (reg m .r8) out) ∧ Saved m m'

end

end

end NativeRustcVmX64
