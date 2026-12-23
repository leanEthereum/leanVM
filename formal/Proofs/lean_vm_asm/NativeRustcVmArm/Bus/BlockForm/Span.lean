module

public import NativeRustcVmArm.Bus.BlockForm.Common
public import Bridge.NativeRustcVmArm.Code.Vm.BlockForm.Names

namespace NativeRustcVmArm.Bus.BlockForm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.BlockForm
open NativeRustcVmArm.Layout (infix_of)
open NativeRustcVm.Bus NativeRustcVm.Layout

set_option linter.concreteInstances false
public section
variable [Host] {k : Nat}

/-- Read the tuple span and start the fold with the initialized constant. -/
theorem span (hp : Placed code k) {m : MachineData} (hpre : BlockFormPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hf : Frame m st.data) (ho : st.data.regs.getXReg .X19 = m.regs.X4)
    (hn : st.data.regs.getXReg .X20 = m.regs.X2)
    (hw : (st.data.regs.getXReg .X21).toBitVec = m.regs.X1.toBitVec)
    (hi : st.data.regs.getXReg .X22 = m.regs.X0)
    (hg : FormBufAt st.data.dmem (output m) (g m 0))
    {R : MachineState → Prop}
    (next : ∀ st', st'.pc = Host.addrOf (k + b9Offset) → Inv m 0 st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ⟨hS, hR, htu, _, _, _, _, _⟩ := hpre
  have hend := tsp_end htu
  have htu' : m.regs.X0.toNat < 161 := tuples_length ▸ htu
  have hR' : RodataAt st.data 0 := Bus.Fr.rodataAt hf hR hS.2.1 (by simpa using frame_le) (outs_rodata hpre)
  have hT := hR'.bytesAt .tuples
  have hTn := hR'.noWrap .tuples
  change NativeRustcVm.BytesAt st.data.dmem (NativeRustcVmArm.rodataAddr .tuples)
    (NativeRustcVm.Data.tuples.flatMap NativeRustcVm.Data.Span.bytes) at hT
  change NativeRustcVm.NoWrap _ (NativeRustcVm.Data.tuples.flatMap NativeRustcVm.Data.Span.bytes).length at hTn
  rw [length_tuples_bytes] at hTn
  have hTm := hT.mapped
  rw [length_tuples_bytes] at hTm
  let rs := [(NativeRustcVmArm.rodataAddr .tuples, 2576)]
  have hwf : (Env.ofMachine st.data rs).WF :=
    Env.wf_of ⟨⟨hTm, hTn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data rs) s3 st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial ⟨rfl, trivial⟩
      ⟨by show (st.data.regs.getXReg .X22).toBitVec.toNat < 161; rw [hi]; exact htu', trivial⟩ trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hf1 := Fr.ofBlock hf hm hm1 hwf rfl rfl rfl (ofBlock_keep (by native_decide))
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have K1 : KeepRegs [.X19, .X20, .X21] st.data st1.data := KeepRegs.of_block hm1 rfl
  obtain ⟨hws, hwl⟩ := tuples_words hT _ htu
  have hidx : (m.regs.X0.toBitVec <<< 4).toNat = 16 * m.regs.X0.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    show m.regs.X0.toNat * 2 ^ 4 % 2 ^ 64 = _
    omega
  have hls : (Env.ofMachine st.data rs).load 0 (0 + (m.regs.X0.toBitVec <<< 4).toNat) 8 =
      BitVec.ofNat 64 (tsp m).start := by
    rw [hidx, Nat.zero_add, tsp_eq htu]; exact load_word hws
  have hll : (Env.ofMachine st.data rs).load 0 (8 + (m.regs.X0.toBitVec <<< 4).toNat) 8 =
      BitVec.ofNat 64 (tsp m).len := by
    rw [hidx, Nat.add_comm, tsp_eq htu]
    refine load_word ?_
    rw [← NativeRustcVm.addr_add_add]; exact hwl
  have e8 := hm1.regs .X8 _ rfl
  have e23 := hm1.regs .X23 _ rfl
  sym_simp at e8 e23
  simp only [Env.ofMachine_regs, hi] at e8 e23
  rw [hls] at e8
  rw [hls, hll] at e23
  have h8 : (st1.data.regs.getXReg .X8).toNat = (tsp m).start := by
    rw [← UInt64.toNat_toBitVec, e8, BitVec.toNat_ofNat]; omega
  have h23 : (st1.data.regs.getXReg .X23).toNat = (tsp m).start + (tsp m).len := by
    rw [← UInt64.toNat_toBitVec, e23, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [PcOk] at hpc1
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 (Env.wf_nil _)
    (hpc1.trans (lbl_3 hp)) (match_nil _) fun st2 hm2 hpc2 ↦ ?_
  have hf2 := Fr.ofBlock hf1 (match_nil _) hm2 (Env.wf_nil _) rfl rfl rfl (ofBlock_keep (by native_decide))
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq (Env.wf_nil _) rfl
  have K2 : KeepRegs [.X19, .X20, .X21, .X23, .X8] st1.data st2.data := KeepRegs.of_block hm2 rfl
  have e24 := hm2.regs .X24 _ rfl
  have e25 := hm2.regs .X25 _ rfl
  sym_simp at e24 e25
  rw [ite_bool] at e25
  simp only [Env.ofMachine_regs, ult_toNat, UInt64.toNat_toBitVec, h8, h23] at e25
  rw [decide_eq_false (by omega), Bool.cond_false] at e25
  simp only [PcOk] at hpc2
  refine next st2 (hpc2.trans (lbl_6 hp)) ⟨hf2, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [K2 _ (by simp), K1 _ (by simp), ho]
  · rw [K2 _ (by simp), K1 _ (by simp), hn]
  · rw [K2 _ (by simp), K1 _ (by simp), hw]; simp
  · rw [K2 _ (by simp), h23]
  · rw [← UInt64.toNat_toBitVec, e24]; rfl
  · rw [← UInt64.toNat_toBitVec, e25, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, h8, h23]; omega),
      UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, h8, h23]; omega
  · rw [K2 _ (by simp), h8]; rfl
  · rw [hd2, hd1]; exact hg

/-- Restore the frame and return the comparison of the last attempted index with the span end. -/
theorem finish (hp : Placed code k) {m : MachineData} (hpre : BlockFormPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b13Offset)) (hf : Frame m st.data)
    (hres : if (g m (tsp m).len).size ≤ formCap then
        (st.data.regs.getXReg .X23).toNat ≤ (st.data.regs.getXReg .X22).toNat ∧
          FormBufAt st.data.dmem (output m) (g m (tsp m).len)
      else (st.data.regs.getXReg .X22).toNat < (st.data.regs.getXReg .X23).toNat) :
    Eventually (step1 Host.exe) (Post m) st := by
  have hwf := Bus.wf_frame hpre.1 frame_le hf.kept
  have hm := Bus.match_frame hpre.1 frame_le rfl hf.sp
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hret, hsaved⟩ := hf.exit hm' hwf (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have h0 := hm'.regs .X0 _ rfl
  sym_simp at h0
  simp only [Env.ofMachine_regs, ite_bool, ult_toNat, UInt64.toNat_toBitVec] at h0
  refine .done _ ⟨by simp only [PcOk] at hpc'; rw [hpc', hret], ?_, ?_, hsaved⟩
  · rw [blockForm_eq_bf _ hpre.2.2.1, ← tsp_eq hpre.2.2.1]
    split at hres
    · rename_i hle
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
      refine ⟨?_, by rw [hd]; exact hres.2⟩
      apply UInt64.toBitVec_inj.mp
      rw [show st'.data.regs.X0 = st'.data.regs.getXReg .X0 from rfl, h0, decide_eq_false (by omega)]
      rfl
    · rename_i hle
      rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
      apply UInt64.toBitVec_inj.mp
      rw [show st'.data.regs.X0 = st'.data.regs.getXReg .X0 from rfl, h0, decide_eq_true (by omega)]
      rfl
  · intro p hnot
    rw [hd]
    exact Bus.Fr.changes hf (fun _ h ↦ h) p hnot

end
end NativeRustcVmArm.Bus.BlockForm
