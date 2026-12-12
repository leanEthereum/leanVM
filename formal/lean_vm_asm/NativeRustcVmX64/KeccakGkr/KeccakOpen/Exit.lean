module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecE

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.KeccakOpen

@[expose] public section

abbrev Returned (m0 : MachineData) (b : Bool) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ OkAl st.data b ∧
    Writes m0 st.data N (openWrites m0) ∧ Saved m0 st.data

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

public theorem mid_match {st : MachineData} (hb : Body m0 st) {ret : BitVec 64} :
    Match (frameEnv m0 st F [] (fun _ ↦ 0) ret) midS st :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial

/-- The epilogue keeps every byte, restores the registers, and returns the verdict in AL. -/
public theorem finish (hp : Placed code k) (hs : StackOk m0 N) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b21Offset)) (hb : Body m0 st.data) {b : Bool}
    (hv : (reg st.data .r12).toNat % 256 = b.toNat) :
    Eventually (step1 Host.exe) (fun u ↦ Returned m0 b u ∧ u.data.dmem = st.data.dmem) st := by
  have hwf := frame_only_wf hs hb.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) run_b21 hwf nofun hpc (mid_match hb)
    fun u hu hpu ↦ .done _ ?_
  obtain ⟨he, hmem, hax⟩ := after_eq run_b21 ▸ b21_ok
  obtain ⟨hsv, hsp⟩ := hb.fr.epilogue hwf hu he
  have hd := hu.dmem_eq hwf hmem
  have hp' : u.pc = retOf m0 := hpu.trans (hb.fr.load_ret hs (by decide))
  refine ⟨⟨hp', hsp, ?_, ?_, hsv⟩, hd⟩
  · have hax' : reg u.data .rax = _ := hu.regs .rax _ hax
    unfold OkAl boolRet
    rw [hax']
    change (UnOp.apply .trunc .W32 (reg st.data .r12)).toNat % 256 = (okWord b).toNat
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    rw [show (2 : Nat) ^ 64 = 256 * 72057594037927936 by decide, Nat.mod_mul_right_mod,
      show (2 : Nat) ^ 32 = 256 * 16777216 by decide, Nat.mod_mul_right_mod]
    cases b <;> exact hv
  · intro q hq
    rw [hd]
    exact hb.same q hq

/-- The early-failure block clears the verdict and falls through to the epilogue. -/
public theorem fail (hp : Placed code k) (hs : StackOk m0 N) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b20Offset)) (hb : Body m0 st.data) :
    Eventually (step1 Host.exe) (Returned m0 false) st := by
  have hwf := frame_only_wf hs hb.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b20_in_code (by simp [b20]) hp) run_b20 hwf nofun hpc (mid_match hb)
    fun u hu hpu ↦ ?_
  have hf : Body m0 u.data := hb.frameBlock hs hwf hu (by decide +kernel) (by decide +kernel)
  have hr : reg u.data .r12 = 0#64 := hu.regs .r12 (.lit 0) (by decide +kernel)
  apply Eventually.mono (finish hp hs _ hf (b := false) (by rw [hr]; decide)) (fun _ h ↦ h.1)
  simp only [PcOk] at hpu
  rw [hpu, Nat.add_assoc, b20_next]

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
