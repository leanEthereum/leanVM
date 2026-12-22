module

public import NativeRustcVmArm.Ring.Weight.Entry
public import NativeRustcVmArm.Ring.Weight.Exit

/-! When there are no powers, each coefficient is added directly to the sum. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat} {m0 : MachineData}

private theorem sumLoop (hp : Placed code k) (h : RingWeightPre m0) (hn : nR m0 = 0)
    {R : MachineState → Prop}
    (cont : ∀ m, WFr m0 m → total m = ringWeight (rL m0) (qL m0) (cL m0) →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b21Offset)⟩)
    (i : Nat) (m : MachineData) (hi : i < 64) (hf : WFr m0 m) (h20 : m.regs.X20 = m0.regs.X5)
    (h8 : m.regs.X8.toBitVec = BitVec.ofNat 64 (24*i)) (hv : total m = (Acc m0 i).1) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b20Offset)⟩ := by
  let rs := [(atA m0.regs.X5 i,24)]
  have hc := h.2.2.2.2.1
  have hwf : (Env.ofMachine m rs).WF := win_wf1 (arg_win hf hc.1 (by change 24*i+24 ≤ 24*64; omega) (by native_decide))
  have hm : Match (Env.ofMachine m rs) sumS m := match_ofMachine ⟨rfl,nofun,trivial⟩ rfl
    trivial trivial trivial ⟨by
      simp only [Sym.eval,eval_add,Env.ofMachine_regs]
      change m.regs.X20.toBitVec + m.regs.X8.toBitVec = atA m0.regs.X5 i + 0#64
      rw [h8,h20,BitVec.add_zero],trivial⟩
  refine exec_then (hb b20_in_code (by simp [b20]) hp) run_b20 hwf hm fun st hm' hpc ↦ ?_
  have hf' := hf.ofBlock hm hm' hwf rfl rfl rfl (fun _ hr ↦ False.elim (List.not_mem_nil hr))
  have h20' : st.data.regs.X20 = m0.regs.X5 := (reg_of hm' (r := .X20) (v := .reg .X20) rfl rfl).trans h20
  have hp0 : rs[0]? = some (atA m0.regs.X5 i,24) := rfl
  have hval := elem_c h hf hi
  have hl0 := load_c0 (m := m) hp0 0
  have hl1 := load_c1 (m := m) hp0 0
  have hl2 := load_c2 (m := m) hp0 0
  rw [NativeRustcVm.addr_add_zero,hval] at hl0 hl1 hl2
  simp only [Sym.eval] at hl0 hl1 hl2
  have hx24 : st.data.regs.X24 = ((cL m0).getD i 0).c0 ^^^ m.regs.X24 := by
    apply reg_of hm' (r := .X24) (v := .bin .eor .W64 (.load 0 0 8) (.reg .X24)) rfl
    simp only [Sym.eval,Env.ofMachine_regs,eval_xor,hl0]; rfl
  have hx26 : st.data.regs.X26 = ((cL m0).getD i 0).c1 ^^^ m.regs.X26 := by
    apply reg_of hm' (r := .X26) (v := .bin .eor .W64 (.load 0 8 8) (.reg .X26)) rfl
    simp only [Sym.eval,Env.ofMachine_regs,eval_xor,hl1]; rfl
  have hx23 : st.data.regs.X23 = ((cL m0).getD i 0).c2 ^^^ m.regs.X23 := by
    apply reg_of hm' (r := .X23) (v := .bin .eor .W64 (.load 0 16 8) (.reg .X23)) rfl
    simp only [Sym.eval,Env.ofMachine_regs,eval_xor,hl2]; rfl
  have hv' : total st.data = (Acc m0 (i+1)).1 := by
    have hnil := Array.eq_empty_of_size_eq_zero (size_p (m0 := m0) (i := i) |>.trans hn)
    rw [acc_succ hi, wStep_nil hnil, ← hv]
    change (⟨st.data.regs.X24,st.data.regs.X26,st.data.regs.X23⟩ : EW) =
      ⟨m.regs.X24 ^^^ ((cL m0).getD i 0).c0,m.regs.X26 ^^^ ((cL m0).getD i 0).c1,
        m.regs.X23 ^^^ ((cL m0).getD i 0).c2⟩
    rw [hx24,hx26,hx23,UInt64.xor_comm ((cL m0).getD i 0).c0,
      UInt64.xor_comm ((cL m0).getD i 0).c1,UInt64.xor_comm ((cL m0).getD i 0).c2]
  have ha : BitVec.ofNat 64 (24*i) + 24#64 = BitVec.ofNat 64 (24*(i+1)) := by
    rw [show 24#64 = BitVec.ofNat 64 24 from rfl,addNat]
    rfl
  have h8' : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (24*(i+1)) := by
    change (st.data.regs.getXReg .X8).toBitVec = _
    rw [hm'.regs .X8 _ rfl]
    simp only [Sym.eval,Env.ofMachine_regs,eval_add]
    change m.regs.X8.toBitVec + 24#64 = _
    rw [h8,ha]
  have hb' : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X8) (.lit 24)) (.lit 1536))).eval
      (Env.ofMachine m rs) = decide (i+1 ≠ 64) := by
    simp only [SBool.eval,CmpOp.apply,low_W64,Sym.eval,Env.ofMachine_regs,eval_add]
    change Bool.not ((m.regs.X8.toBitVec + 24#64) == BitVec.ofNat 64 1536) = _
    rw [h8,ha,beq_nat (by omega) (by native_decide)]
    by_cases he : i+1 = 64 <;> simp [he,show 24*(i+1)=1536 ↔ i+1=64 by omega]
  simp only [PcOk,hb',decide_eq_true_eq] at hpc
  by_cases hd : i+1 = 64
  · rw [ite_eq_right (not_not_intro hd),show k+b20Offset+b20.length = k+b21Offset by
      rw [Nat.add_assoc,b20_next]] at hpc
    exact at_pc hpc (cont _ hf' (by rw [hv',hd,acc_done]))
  · rw [ite_eq_left hd,hp.label (j := b20Offset) label_14_at] at hpc
    exact at_pc hpc (sumLoop hp h hn cont (i+1) st.data (by omega) hf' h20' h8' hv')
termination_by 64-i

/-- The empty-left branch starts the accumulator at zero. -/
theorem stepSum (hp : Placed code k) (h : RingWeightPre m0) {m : MachineData} (hB : Base m0 m)
    (hn : nR m0 = 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf (k+b19Offset)⟩ := by
  refine exec_then (hb b19_in_code (by simp [b19]) hp) run_b19 (Env.wf_nil m) (match_regs m) fun st hm' hpc ↦ ?_
  have hf := regs_fr hB.fr hm' rfl rfl
  have h20 : st.data.regs.X20 = m0.regs.X5 := (reg_of hm' (r := .X20) (v := .reg .X20) rfl rfl).trans hB.x20
  have h8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (24*0) := hm'.regs .X8 (.lit 0) rfl
  have h24 : st.data.regs.X24 = 0 := reg_of hm' (r := .X24) (v := .lit 0) rfl rfl
  have h26 : st.data.regs.X26 = 0 := reg_of hm' (r := .X26) (v := .lit 0) rfl rfl
  have h23 : st.data.regs.X23 = 0 := by
    have he : st.data.regs.X23 = m.regs.X23 := reg_of hm' (r := .X23) (v := .reg .X23) rfl rfl
    rw [he,hB.x23]
    apply UInt64.toNat_inj.mp; exact hn
  have hv : total st.data = (Acc m0 0).1 := by unfold total; rw [h24,h26,h23]; rfl
  simp only [PcOk] at hpc
  rw [show k+b19Offset+b19.length = k+b20Offset by rw [Nat.add_assoc,b19_next]] at hpc
  exact at_pc hpc (sumLoop hp h hn (fun _ hf hv ↦ stepExit hp h hf hv) 0 st.data (by native_decide) hf h20 h8 hv)

end

end NativeRustcVmArm.Ring.Weight
