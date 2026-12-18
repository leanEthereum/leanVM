module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Layer

/-! The three claim copies followed by the twelve unrolled reductions. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region)
open LeanVM.Protocol.Verifier (keccakDepth)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values : Array EW}
  {first : KeccakClaimW} {iw : Array EW} {inputValue committed : EW}

/-- The layer suffix starts at the first successful claim and ends at the combined opening. -/
theorem runLayers (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hcp : Memcpy) (hvl : VerifyLayer) (h : BeforeCopies a inst m0 m sj first iw inputValue committed)
    (hrun : (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
      (layersFrom inst.size 0 first >>= fun c ↦ keccakOpen inst.size inst first c committed (iw, inputValue)).run sj)
    (cont : ∀ m' sj' cj', AfterLayers a inst m0 m' sj' first cj' iw inputValue committed →
      (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
        (keccakOpen inst.size inst first cj' committed (iw, inputValue)).run sj' →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b41Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b14Offset)⟩ := by
  refine runCopies hp hpre hcp h fun m17 hl ↦ ?_
  refine stepLayer hp hpre hvl (j := 0) (by decide) (b17_in_code.trans hp.1 (by simp [b17]))
    e17 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b18_in_code.trans hp.1 (by simp [b18])) e18 ⟨rfl, rfl, by decide⟩ rfl
    testBit_ok hl hl.firstWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 1) (by decide) (b19_in_code.trans hp.1 (by simp [b19]))
    e19 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b20_in_code.trans hp.1 (by simp [b20])) e20 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 2) (by decide) (b21_in_code.trans hp.1 (by simp [b21]))
    e21 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b22_in_code.trans hp.1 (by simp [b22])) e22 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 3) (by decide) (b23_in_code.trans hp.1 (by simp [b23]))
    e23 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b24_in_code.trans hp.1 (by simp [b24])) e24 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 4) (by decide) (b25_in_code.trans hp.1 (by simp [b25]))
    e25 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b26_in_code.trans hp.1 (by simp [b26])) e26 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 5) (by decide) (b27_in_code.trans hp.1 (by simp [b27]))
    e27 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b28_in_code.trans hp.1 (by simp [b28])) e28 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 6) (by decide) (b29_in_code.trans hp.1 (by simp [b29]))
    e29 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b30_in_code.trans hp.1 (by simp [b30])) e30 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 7) (by decide) (b31_in_code.trans hp.1 (by simp [b31]))
    e31 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b32_in_code.trans hp.1 (by simp [b32])) e32 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 8) (by decide) (b33_in_code.trans hp.1 (by simp [b33]))
    e33 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b34_in_code.trans hp.1 (by simp [b34])) e34 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 9) (by decide) (b35_in_code.trans hp.1 (by simp [b35]))
    e35 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b36_in_code.trans hp.1 (by simp [b36])) e36 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 10) (by decide) (b37_in_code.trans hp.1 (by simp [b37]))
    e37 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b38_in_code.trans hp.1 (by simp [b38])) e38 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  refine stepLayer hp hpre hvl (j := 11) (by decide) (b39_in_code.trans hp.1 (by simp [b39]))
    e39 ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (b40_in_code.trans hp.1 (by simp [b40])) e40 ⟨rfl, rfl, by decide⟩ rfl
    testZero_ok hl.toLayerState hl.claimWeights hrun fun m' s' c' hl hrun ↦ ?_
  rw [show 11 + 1 = keccakDepth by decide, layersFrom_end] at hrun
  exact cont m' s' c' hl (hrun.trans (run_bind_some rfl))

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
