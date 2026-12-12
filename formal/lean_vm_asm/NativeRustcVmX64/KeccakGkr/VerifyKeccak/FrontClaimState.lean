module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState

/-! The batched words, sampled segment, and commitment handed to `first_claim`. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (Region WordAt EWsAt)
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords keccakInputWords)

@[expose] public section

/-- The state before setting up the call to `first_claim`. -/
structure FirstEntry [Labels] (m : MachineData) (a : Region) (tr : TState)
    (segment outputWeights : Array EW) (outputValue committed : EW) (inputs : Array EW × EW)
    (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  segmentLen : segment.size = keccakSegmentBits
  segmentAt : EWsAt d.dmem (off (frontBase m) 104) segment.toList
  outputWeightsLen : outputWeights.size = keccakOutputWords
  outputWeightsAt : EWsAt d.dmem (off (keccakScratch m) 142336) outputWeights.toList
  committedAt : OptEWAt d.dmem (off (frontBase m) 232) (some committed)
  inputWeights : EWsAt d.dmem (off (keccakScratch m) 143104) inputs.1.toList
  inputWeightsLen : inputs.1.size = keccakInputWords
  log : WordAt d.dmem (off (frontBase m) 64) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt d.dmem (off (frontBase m) 80) (UInt64.ofBitVec (reg m .rdx))
  outputHi : WordAt d.dmem (off (frontBase m) 72) outputValue.c1
  outputLo : reg d .rbx = outputValue.c0.toBitVec
  outputReg : reg d .r13 = off (keccakScratch m) 142336
  transcriptReg : reg d .r12 = reg m .rdi
  inputLo : reg d .r15 = inputs.2.c0.toBitVec
  inputHi : reg d .rbp = inputs.2.c1.toBitVec

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
