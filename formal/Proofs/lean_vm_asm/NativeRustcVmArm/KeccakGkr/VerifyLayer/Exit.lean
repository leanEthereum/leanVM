module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Defs

/-! Return from `verify_layer`, restoring the caller's registers and confining writes. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt claimBytes off weightsOff)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- A placed block of `verify_layer`. -/
theorem blk {b : List Directive} {o : Nat} (hp : Placed code k) (h : b.IsInfixAt code o)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + o) := h.trans hp.1 hne

/-- The epilogue keeps the verdict and the stack/claim/scratch frame. -/
theorem exit (hp : Placed code k) (h : VerifyLayerPre a s c m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b76Offset)) (hb : Body m0 st.data)
    (hx : st.data.regs.X0 = okWord (runL s c m0).isSome)
    (hok : ∀ c' s', runL s c m0 = some (c', s') → TStateAt st.data.dmem (tA m0) a s' ∧
      ClaimAt st.data.dmem (cA m0) c' ∧ WeightsAt st.data.dmem (off (sA m0) weightsOff) c') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hwf := wf_fr h hb
  refine exec_at (blk hp b76_in_code (by simp [b76])) e76 hwf hpc (match_fr h hb)
    fun st' hm hpc' ↦ Eventually.done _ ?_
  obtain ⟨hret, hsv⟩ := Fr.exit hb hm hwf (by native_decide)
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf rfl
  have h0 : st'.data.regs.X0 = st.data.regs.X0 := UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  refine ⟨hpc'.trans hret, h0.trans hx, fun c' s' hr ↦ hd ▸ hok c' s' hr, ?_, hsv⟩
  unfold Writes
  rw [hd]
  refine NativeRustcVm.SameOutside.mono hb.same fun q hq ↦ ?_
  rcases hq with hq | ht | hc | hs
  · exact ⟨stackRegion m0 verifyLayerStack, List.mem_cons_self, hq⟩
  · exact ⟨⟨tA m0, tstateBytes⟩, by simp, ht⟩
  · exact ⟨⟨cA m0, claimBytes⟩, by simp, hc⟩
  · exact ⟨layerRegion (sA m0), by simp, hs⟩

/-- The failure block clears X0 and runs the same epilogue. -/
theorem reject (hp : Placed code k) (h : VerifyLayerPre a s c m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b75Offset)) (hb : Body m0 st.data) (hr : runL s c m0 = none) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hwf := wf_fr h hb
  refine exec_at (blk hp b75_in_code (by simp [b75])) e75 hwf hpc (match_fr h hb)
    fun st' hm hpc' ↦ ?_
  have hnext : b75Offset + b75.length = b76Offset := by native_decide
  simp only [PcOk, Nat.add_assoc, hnext] at hpc'
  refine exit hp h hpc' (hb.block h hm rfl (by native_decide)) ?_ fun _ _ he ↦ by rw [hr] at he; cases he
  rw [hr]
  exact UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
