module

public import NativeRustcVmX64.Spec.KeccakGkr
public import NativeRustcVmX64.Layout.BuildFrame

/-! The frame and the state passed from the Keccak word batching to the layer reduction. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.KeccakGkr
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm (Region WordAt)

@[expose] public section

/-- The frame includes the deepest outgoing stack arguments and return address. -/
abbrev frameSize : Nat := 2592

/-- RSP during the body, above the outgoing call area. -/
abbrev bodyOff : Nat := 56

/-- The six preserved registers, from the entry's pushes. -/
def frontSlots : Slots :=
  [(2584, .rbp), (2576, .r15), (2568, .r14), (2560, .r13), (2552, .r12), (2544, .rbx)]

abbrev frontBase (m : MachineData) := stackBelow m frameSize

abbrev frontWrites (m : MachineData) :=
  keccakWrites (reg m .rdi) (keccakScratch m) (keccakScaled m) (keccakOutArg m)

/-- A state in the function's frame, with writes confined to the declared results and stack. -/
abbrev FrontBody (m : MachineData) (o : Nat) (d : MachineData) :=
  Bd m frameSize verifyKeccakStack frontSlots (NativeRustcVm.InAny (frontWrites m)) o d

/-- The model from the first claim onward. -/
def afterFirst (logSteps : Nat) (inst : Array EW) (first : KeccakClaimW) (committed : EW)
    (inputs : Array EW × EW) : VM (Array EW × Array EW) := do
  let claim ← keccakLayers logSteps first
  keccakOpen logSteps inst first claim committed inputs

/-- After batching and copying the first claim, before setting up the call of layer zero. -/
structure LayerEntry [Labels] (m : MachineData) (a : Region) (tr : TState) (first : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  initialClaim : ClaimAt d.dmem (off (frontBase m) 1008) first
  runningClaim : ClaimAt d.dmem (off (frontBase m) 232) first
  initialWeights : WeightsAt d.dmem (keccakScratch m) first
  runningWeights : WeightsAt d.dmem (off (keccakScratch m) weightsOff) first
  inputWeights : NativeRustcVm.EWsAt d.dmem (off (keccakScratch m) 143104) inputs.1.toList
  inputWeightsLen : inputs.1.size = LeanVM.Protocol.Verifier.keccakInputWords
  log : WordAt d.dmem (off (frontBase m) 64) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt d.dmem (off (frontBase m) 80) (UInt64.ofBitVec (reg m .rdx))
  committedLo : WordAt d.dmem (off (frontBase m) 72) committed.c0
  committedHi : WordAt d.dmem (off (frontBase m) 88) committed.c1
  inputValueLo : WordAt d.dmem (off (frontBase m) 96) inputs.2.c0
  inputValueHi : reg d .rbp = inputs.2.c1.toBitVec
  transcriptReg : reg d .r12 = reg m .rdi
  runningReg : reg d .r14 = off (frontBase m) 232
  scaledReg : reg d .r15 = keccakScaled m

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
