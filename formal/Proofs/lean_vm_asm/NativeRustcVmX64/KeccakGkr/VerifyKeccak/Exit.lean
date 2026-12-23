module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public import NativeRustcVmX64.KeccakGkr.Common

/-! Return the combined opening's verdict, or zero when a verifier check rejects. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript
open NativeVm.Model

public section

abbrev run (s : TState) (inst values : Array EW) (m : MachineData) :=
  (verifyKeccakValues (reg m .rsi).toNat inst values).run s

abbrev Goal (a : Region) (s : TState) (inst values : Array EW) (m : MachineData)
    (f : MachineState) :=
  f.pc = retOf m ∧ rspOf f.data = rspOf m + 8#64 ∧ VerifyKeccakPost a s inst values m f.data


theorem front_slots_le : ∀ p ∈ frontSlots, p.1 + 8 ≤ frameSize := by
  intro p hp
  simp only [frontSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

theorem front_frame_le : frameSize ≤ verifyKeccakStack := by native_decide

variable [Host] {k : Nat} {m d : MachineData} {a : Region} {s : TState} {inst values : Array EW}
/-- The epilogue keeps RAX and restores all the x86-64 callee-saved registers. -/
theorem finish (hp : Placed code k) (hS : StackOk m verifyKeccakStack) (hb : FrontBody m bodyOff d)
    (hok : boolRet d = (okWord (run s inst values m).isSome).toNat)
    (hout : ∀ pt sl s', run s inst values m = some ((pt, sl), s') →
      TStateAt d.dmem (reg m .rdi) a s' ∧ NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (keccakOutArg m) pt sl) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b43Offset)⟩ := by
  let E := frameEnv m d frameSize [] (fun _ ↦ 0) 0
  have hwf : E.WF := fr_wf0 hb hS front_frame_le
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b43_in_code (by simp [b43]) hp) front_b43 hwf nofun rfl hm fun fin hfin hpc ↦ ?_
  obtain ⟨_, _, _, hepi, hmem, hrax⟩ := exit_frames
  obtain ⟨hSaved, hRsp⟩ := Frame.epilogue hb.fr hwf hfin (after_eq front_b43 ▸ hepi)
  have hd := hfin.dmem_eq hwf (after_eq front_b43 ▸ hmem)
  have hr : reg fin.data .rax = reg d .rax := keeps_reg hfin (after_eq front_b43 ▸ hrax) (by simp)
  simp only [PcOk, Sym.eval] at hpc
  refine .done _ ⟨hpc.trans (hb.fr.load_ret hS front_frame_le), hRsp, ?_, ?_, ?_, hSaved⟩
  · unfold OkAl boolRet
    rw [hr]
    exact hok
  · rw [hd]; exact hout
  · unfold Writes
    rw [hd]
    exact hb.same.mono fun q hq ↦ hq.elim
      (fun ⟨r, hr, hq⟩ ↦ ⟨r, List.mem_cons_of_mem _ hr, hq⟩)
      (fun hq ↦ ⟨_, List.mem_cons_self, hq⟩)

/-- The common rejecting branch zeroes RAX before the epilogue. -/
theorem fail (hp : Placed code k) (hS : StackOk m verifyKeccakStack) (hb : FrontBody m bodyOff d)
    (hnone : run s inst values m = none) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b42Offset)⟩ := by
  let E := frameEnv m d frameSize [] (fun _ ↦ 0) 0
  have hwf : E.WF := fr_wf0 hb hS front_frame_le
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b42_in_code (by simp [b42]) hp) front_b42 hwf nofun rfl hm fun st hm' hpc ↦ ?_
  obtain ⟨hmid, _, hzero, _, _, _⟩ := exit_frames
  have hb' : FrontBody m bodyOff st.data :=
    hb.of_block0 hS front_frame_le hm' (after_eq front_b42 ▸ hmid) front_slots_le
  simp only [PcOk, Nat.add_assoc, b42_next] at hpc
  obtain ⟨d', pc'⟩ := st
  simp only at hpc
  subst pc'
  refine finish hp hS hb' ?_ (by simp [hnone])
  have hz : reg d' .rax = 0#64 := hm'.regs .rax (.lit 0) (after_eq front_b42 ▸ hzero)
  rw [boolRet, hz, hnone]
  rfl

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak
