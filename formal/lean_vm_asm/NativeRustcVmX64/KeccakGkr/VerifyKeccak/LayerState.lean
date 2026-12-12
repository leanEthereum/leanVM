module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState

/-! The two Keccak claims during the unrolled layer loop. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVm.KeccakGkr NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Transcript (TStateAt)

public section

/-- The layer calls can replace the running claim and its weights; these fields stay unchanged. -/
structure LayerFixed [Labels] (m : MachineData) (first : KeccakClaimW) (committed : EW)
    (inputs : Array EW × EW) (mem : DataMem) : Prop where
  initialClaim : ClaimAt mem (off (frontBase m) 1008) first
  initialWeights : WeightsAt mem (keccakScratch m) first
  inputWeights : NativeRustcVm.EWsAt mem (off (keccakScratch m) 143104) inputs.1.toList
  inputWeightsLen : inputs.1.size = LeanVM.Protocol.Verifier.keccakInputWords
  log : WordAt mem (off (frontBase m) 64) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt mem (off (frontBase m) 80) (UInt64.ofBitVec (reg m .rdx))
  committedLo : WordAt mem (off (frontBase m) 72) committed.c0
  committedHi : WordAt mem (off (frontBase m) 88) committed.c1
  inputValueLo : WordAt mem (off (frontBase m) 96) inputs.2.c0

/-- Between calls at the body RSP, with `j` layers completed. -/
structure LayerCarry [Labels] (m : MachineData) (a : Region) (tr : TState) (first claim : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) (j : Nat) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  runningClaim : ClaimAt d.dmem (off (frontBase m) 232) claim
  runningWeights : WeightsAt d.dmem (off (keccakScratch m) weightsOff) claim
  fixed : LayerFixed m first committed inputs d.dmem
  pointLen : claim.point.size = first.point.size
  inputValueHi : reg d .rbp = inputs.2.c1.toBitVec
  transcriptReg : reg d .r12 = reg m .rdi
  runningReg : reg d .r14 = off (frontBase m) 232
  scaledReg : reg d .r15 = keccakScaled m
  scratchReg : 0 < j → reg d .rbx = keccakScratch m

theorem LayerEntry.carry [Labels] {m : MachineData} {a : Region} {tr : TState} {first : KeccakClaimW}
    {committed : EW} {inputs : Array EW × EW} {d : MachineData}
    (h : LayerEntry m a tr first committed inputs d) : LayerCarry m a tr first first committed inputs 0 d :=
  ⟨h.frame, h.transcript, h.runningClaim, h.runningWeights,
    ⟨h.initialClaim, h.initialWeights, h.inputWeights, h.inputWeightsLen, h.log, h.instAddr,
      h.committedLo, h.committedHi, h.inputValueLo⟩,
    rfl, h.inputValueHi, h.transcriptReg, h.runningReg, h.scaledReg, fun h ↦ False.elim (Nat.lt_irrefl _ h)⟩

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
