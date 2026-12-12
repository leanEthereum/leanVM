module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public import NativeRustcVmX64.KeccakGkr.Common

/-! Return the combined opening's verdict, or zero when a verifier check rejects. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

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
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem front_frame_le : frameSize ≤ verifyKeccakStack := by decide

private theorem trunc32_low8 (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 256 = x.toNat % 256 := by
  simp only [UnOp.apply, ext, BitVec.toNat_setWidth, toNat_low]
  show x.toNat % 2 ^ 32 % 2 ^ 64 % 256 = x.toNat % 256
  omega


variable [Host] {k : Nat} {m d : MachineData} {a : Region} {s : TState} {inst values : Array EW}
/-- The epilogue keeps AL from R14 and restores all the x86-64 callee-saved registers. -/
theorem finish (hp : Placed code k) (hS : StackOk m verifyKeccakStack) (hb : FrontBody m bodyOff d)
    (hok : (reg d .r14).toNat % 256 = (okWord (run s inst values m).isSome).toNat)
    (hout : ∀ pt sl s', run s inst values m = some ((pt, sl), s') →
      TStateAt d.dmem (reg m .rdi) a s' ∧ NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (keccakOutArg m) pt sl) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b47Offset)⟩ := by
  let E := frameEnv m d frameSize [] (fun _ ↦ 0) 0
  have hwf : E.WF := fr_wf0 hb hS front_frame_le
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b47_in_code (by simp [b47]) hp) front_b47 hwf nofun rfl hm fun fin hfin hpc ↦ ?_
  obtain ⟨hSaved, hRsp⟩ := Frame.epilogue hb.fr hwf hfin (by decide +kernel)
  have hd := hfin.dmem_eq hwf rfl
  have hr : reg fin.data .rax = UnOp.apply .trunc .W32 (reg d .r14) := hfin.regs .rax _ rfl
  simp only [PcOk, Sym.eval] at hpc
  refine .done _ ⟨hpc.trans (hb.fr.load_ret hS front_frame_le), hRsp, ?_, ?_, ?_, hSaved⟩
  · unfold OkAl boolRet
    rw [hr, trunc32_low8]
    exact hok
  · rw [hd]; exact hout
  · unfold Writes
    rw [hd]
    exact hb.same.mono fun q hq ↦ hq.elim
      (fun ⟨r, hr, hq⟩ ↦ ⟨r, List.mem_cons_of_mem _ hr, hq⟩)
      (fun hq ↦ ⟨_, List.mem_cons_self, hq⟩)

/-- A direct rejecting branch already put zero in R14. -/
theorem failDirect (hp : Placed code k) (hS : StackOk m verifyKeccakStack) (hb : FrontBody m bodyOff d)
    (hzero : reg d .r14 = 0#64) (hnone : run s inst values m = none) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b47Offset)⟩ :=
  finish hp hS hb (by rw [hzero, hnone]; rfl) (by simp [hnone])

/-- The common rejecting branch zeroes R14 before the epilogue. -/
theorem fail (hp : Placed code k) (hS : StackOk m verifyKeccakStack) (hb : FrontBody m bodyOff d)
    (hnone : run s inst values m = none) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b46Offset)⟩ := by
  let E := frameEnv m d frameSize [] (fun _ ↦ 0) 0
  have hwf : E.WF := fr_wf0 hb hS front_frame_le
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b46_in_code (by simp [b46]) hp) front_b46 hwf nofun rfl hm fun st hm' hpc ↦ ?_
  have hb' : FrontBody m bodyOff st.data := hb.of_block0 hS front_frame_le hm' (by decide +kernel) front_slots_le
  simp only [PcOk, Nat.add_assoc, b46_next] at hpc
  obtain ⟨d', pc'⟩ := st
  simp only at hpc
  subst pc'
  exact failDirect hp hS hb' (hm'.regs .r14 _ rfl) hnone

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
