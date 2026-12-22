module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.ClaimExtend

/-! From the completed factored weights to the return with the new claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVmX64.Sumcheck (testAl_eq)

public section

variable [Host] {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {m : MachineData} {k : Nat} {pt lp t : Array EW} {ch beta : EW} {d : MachineData}

private theorem returnLayer (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hrun : runL s c m = some (newClaim ch pt lp t beta, s6))
    (live : TailOutputs m a ch pt lp t beta s6 d) (hok : OkAl d true)
    (hClaim : NativeRustcVm.KeccakGkr.ClaimAt d.dmem (cA m) (newClaim ch pt lp t beta)) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b77Offset)⟩ := by
  have g := geo_of h
  have wf := wf0 h.1 live.body (vars := fun _ ↦ 0) (ret := 0)
  refine Body.blk (o' := 8) g live.body wf (blk hp b77_in_code (by decide)) e77 nofun
    (pureBodyMatch live.body) (by decide +kernel) (hex0 (by decide +kernel)) fun st hm hpc hf _ ↦ ?_
  have hal : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (envB m d [] (fun _ ↦ 0) 0) = false := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [testAl_eq]
    exact show decide ((d.regs.get64 .rax).toNat % 256 = 0) = false by
      rw [show (d.regs.get64 .rax).toNat % 256 = 1 from hok]; rfl
  simp only [PcOk, hal, Bool.false_eq_true, ↓reduceIte] at hpc
  refine startAt (hpc.trans (by rw [Nat.add_assoc])) ?_
  have wf₁ := wf0 h.1 hf (vars := fun _ ↦ 0) (ret := 0)
  refine Body.blk (o' := 8) g hf wf₁ (blk hp b78_in_code (by decide)) e78 nofun
    (pureBodyMatch hf) (by decide +kernel) (hex0 (by decide +kernel)) fun st₁ hm₁ hpc₁ hf₁ _ ↦ ?_
  have hmem : st₁.data.dmem = d.dmem := (hm₁.dmem_eq wf₁ rfl).trans (hm.dmem_eq wf rfl)
  simp only [PcOk] at hpc₁
  refine startAt (hpc₁.trans (lbl hp b80_in_code rfl)) (exit40 hp h (fun _ h ↦ h) hf₁ ?_ ?_)
  · rw [hrun, show reg st₁.data .rbx = _ from hm₁.regs .rbx _ rfl]
    simp only [Sym.eval, Env.ofMachine_regs]
    exact NativeRustcVmX64.Arrays.merge_one_mod _
  · rw [hrun, hmem]
    intro c' s' h'
    cases h'
    exact ⟨live.tape, hClaim, live.weights⟩

/-- The placed transpose and claim writes return the complete result of the accepted model run. -/
theorem tail (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hlt : ∀ ws, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hext : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hpt : pt.size ≤ 30) (hrun : runL s c m = some (newClaim ch pt lp t beta, s6))
    (h : TailInput m a c ch pt lp t beta s6 d) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b72Offset)⟩ :=
  transpose hp hpre hlt h fun _ live hk ↦
    claim_value hp hpre hmul h live hk fun _ live hv hk ↦
      claim_copy hp hpre hmemcpy h live hv hk fun _ live hbx hv hmu hk ↦
        claim_extend hp hpre hext hpt h live hbx hv hmu hk fun _ live hok hClaim ↦
          returnLayer hp hpre hrun live hok hClaim

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
