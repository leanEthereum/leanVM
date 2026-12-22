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
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (heq : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hdot : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hfc : ∀ inst seg ow, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst seg ow) (FirstClaimPost inst seg ow))
    (hcp : V6.Memcpy)
    (hvl : V6.VerifyLayer)
    (hko : ∀ a s inst first claim iw, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim iw) (KeccakOpenPost a s inst first claim iw)) :
    ∀ a s inst values, Spec (Kraken.Labels.label! entryLabel)
      (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) := by
  intro a s inst values m0 hpre
  rw [show Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine sampleWords hp hpre hms hsc fun m xs sj hb hr hsample hx hxs hts ↦ ?_
  refine wordKernel hp hpre heq hb hr hx hxs hts fun m' hb' hr' h0 h26 he hts' ↦ ?_
  refine batchDots hp hpre hdot hb' hr' h0 h26 hsample hx he hts' fun _ _ _ _ _ dots ↦ ?_
  refine V6.runCommit hp hpre hsc hrs (hfc inst) dots fun _ _ _ _ hfirst hrun ↦ ?_
  refine V6.runLayers hp hpre hcp hvl hfirst hrun fun _ _ _ hlayers hrun' ↦ ?_
  refine runOpen hp hpre hko hlayers fun m' hf hv hs ↦ ?_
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
