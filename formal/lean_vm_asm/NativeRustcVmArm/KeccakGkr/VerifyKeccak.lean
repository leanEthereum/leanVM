module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.BatchDots
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunOpen

/-! Compose the word batching, first claim, twelve layers and combined opening of `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Vm.VerifyKeccak NativeRustcVm.Transcript
open NativeRustcVm (Region)

public section

variable [Host] {k : Nat}

/-- `verify_keccak`'s verdict and caller frame. -/
theorem verifyKeccak_spec (hp : Placed code k)
    (hcp : V6.Memcpy)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hbl : Spec (Labels.label NativeRustcVmArm.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hfc : ∀ inst seg ow, Spec (Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst seg ow) (FirstClaimPost inst seg ow))
    (hvl : V6.VerifyLayer)
    (hko : ∀ a s inst first claim iw, Spec (Labels.label NativeRustcVmArm.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim iw) (KeccakOpenPost a s inst first claim iw)) :
    ∀ a s inst values, Spec (Labels.label entryLabel)
      (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) := by
  intro a s inst values m0 hpre
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hlen : inst.size = m0.regs.X3.toNat := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hpre
    exact h
  refine sampleWords hp hpre hsc fun m xs sj hb hr hsample hx hxs hts ↦ ?_
  refine wordKernel hp hpre heq hb hr hx hxs hts fun m' hb' hr' h0 h27 he hts' ↦ ?_
  refine batchDots hp hpre hdot hb' hr' h0 h27 hsample hx he hts' fun _ _ _ _ _ dots ↦ ?_
  refine V6.runCommit hp hpre hbl hgr hsc hrs (hfc inst) dots fun _ _ _ _ hfirst hrun ↦ ?_
  refine V6.runLayers hp hpre hcp hvl hfirst hrun fun _ _ _ hlayers hrun' ↦ ?_
  have h20 := (congrArg UInt64.toNat hlayers.regs.x20).trans hlen.symm
  refine runOpen hp hpre hlayers.body hko hlayers.ts hlayers.firstAt hlayers.claimAt
    hlayers.muSize hlayers.firstSize hlayers.claimSize hlayers.firstWeights hlayers.claimWeights
    hlayers.inputSize hlayers.inputsAt hlayers.regs.x19 h20 hlayers.regs.x21 hlayers.regs.x22
    hlayers.regs.x24 hlayers.regs.x25 hlayers.regs.x26 hlayers.regs.x28 fun m' hf hv hs ↦ ?_
  refine runExit hp hpre.1 hf fun st hpc hsv hd' hr' ↦ ?_
  refine ⟨hpc, ?_⟩
  unfold VerifyKeccakPost
  rw [hrun']
  refine ⟨hr'.trans hv, ?_, ?_, hsv⟩
  · intro pt sl sf h
    rw [hd']
    exact hs pt sl sf h
  · intro q hq
    rw [hd']
    apply hf.same
    rintro (hh | ⟨r, hr, hh⟩)
    · exact hq ⟨stackRegion m0 verifyKeccakStack, List.mem_cons_self, hh⟩
    · exact hq ⟨r, List.mem_cons_of_mem _ hr, hh⟩

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
