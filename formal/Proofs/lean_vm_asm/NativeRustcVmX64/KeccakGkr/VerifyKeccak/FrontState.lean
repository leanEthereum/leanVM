module

public import NativeRustcVmX64.Spec.KeccakGkr
public import NativeRustcVmX64.Layout.BuildFrame

/-! The 3624-byte body frame, plus the 32-byte outgoing argument area and the call
return slot at its base. All local offsets are relative to that base. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.KeccakGkr
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm (Region WordAt EWAt EWsAt)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)

@[expose] public section

abbrev frameSize : Nat := 3664
abbrev bodyOff : Nat := 40
abbrev callOff : Nat := 32

/-- The nonvolatile registers saved by the prologue. -/
def frontSlots : Slots :=
  [(3656, .rbp), (3648, .r15), (3640, .r14), (3632, .r13), (3624, .r12), (3616, .rbx)]

abbrev frontBase (m : MachineData) := stackBelow m frameSize
abbrev frontWrites (m : MachineData) :=
  keccakWrites (reg m .rdi) (keccakScratch m) (keccakOutArg m)

abbrev FrontBody (m : MachineData) (o : Nat) (d : MachineData) :=
  Bd m frameSize verifyKeccakStack frontSlots (NativeRustcVm.InAny (frontWrites m)) o d

abbrev runningOff : Nat := 176
abbrev firstOff : Nat := 1328
abbrev stageOff : Nat := 2472
abbrev logOff : Nat := 40
abbrev instOff : Nat := 48
abbrev segmentOff : Nat := 56
abbrev committedOff : Nat := 80
abbrev outputValueOff : Nat := 104
abbrev inputValueOff : Nat := 152
abbrev challengeOff : Nat := 128
abbrev inputWeightsOff : Nat := wordWeightsOff + 24 * keccakOutputWords

/-- The values the layer calls do not change. -/
structure LayerFixed (m : MachineData) (first : KeccakClaimW) (committed : EW)
    (inputs : Array EW × EW) (mem : DataMem) : Prop where
  initialClaim : ClaimAt mem (off (frontBase m) firstOff) first
  initialWeights : WeightsAt mem (keccakScratch m) first
  inputWeights : EWsAt mem (off (keccakScratch m) inputWeightsOff) inputs.1.toList
  inputWeightsLen : inputs.1.size = keccakInputWords
  log : WordAt mem (off (frontBase m) logOff) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt mem (off (frontBase m) instOff) (UInt64.ofBitVec (reg m .rdx))
  committedAt : EWAt mem (off (frontBase m) committedOff) committed
  inputAt : EWAt mem (off (frontBase m) inputValueOff) inputs.2

/-- Just before layer `j`, or before `keccak_open` when `j = 12`. Only the first layer reads
`first_weights`; every layer writes `weights`. -/
structure LayerCarry [Labels] (m : MachineData) (a : Region) (tr : TState) (first claim : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) (j : Nat) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  runningClaim : ClaimAt d.dmem (off (frontBase m) runningOff) claim
  runningWeights : WeightsAt d.dmem (off (keccakScratch m) (if j = 0 then firstWeightsOff else weightsOff)) claim
  fixed : LayerFixed m first committed inputs d.dmem
  pointLen : claim.point.size = first.point.size
  transcriptReg : reg d .rbx = reg m .rdi
  inputReg : reg d .rbp = off (frontBase m) inputValueOff
  scratchReg : reg d .r15 = keccakScratch m
  runningReg : reg d .r12 = off (frontBase m) runningOff

/-- The model from the first claim onward. -/
def afterFirst (logSteps : Nat) (inst : Array EW) (first : KeccakClaimW) (committed : EW)
    (inputs : Array EW × EW) : VM (Array EW × Array EW) := do
  let claim ← keccakLayers logSteps first
  keccakOpen logSteps inst first claim committed inputs

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
