module

public import NativeRustcVmArm.Ring.Weight.Outer

/-! The two nonempty points contribute a product, then every power is squared for the next turn. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after calleeRegs mem_calleeRegs)

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat} {m0 : MachineData}

private def squares (hp : Placed code k) : SqCode .X22 .X19 (k+b10Offset) (k+b11Offset) label_8 where
  prep := b10
  store := b11
  prepAt := hb b10_in_code (by simp [b10]) hp
  storeAt := hb b11_in_code (by simp [b11]) hp
  next := by rw [Nat.add_assoc,b10_next]
  loop := hp.label (j := b10Offset) label_8_at
  hprep := run_b10
  hstore := run_b11
  ptr0 := rfl
  ptr1 := rfl
  temp := rfl
  keepP := rfl
  keepN := rfl
  prepMem := rfl
  prepSP := rfl
  storeSP := rfl
  ptrNext := rfl
  countNext := rfl
  writes := by native_decide
  w0 := by native_decide
  w1 := by native_decide
  w2 := by native_decide
  keep := by
    intro r hr hrp hrt hrN
    simp only [calleeRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl,rfl⟩ | exact (hrp rfl).elim | exact (hrt rfl).elim | exact (hrN rfl).elim

private theorem coeffLoop (hp : Placed code k) (h : RingWeightPre m0) (hmul : MulSpec) (hsq : SquareSpec)
    (hr : 0 < nR m0) (hq : 0 < nQ m0) (i : Nat) (m : MachineData) (hi : i < 64)
    (hI : Turn m0 .X28 i m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf (k+b6Offset)⟩ := by
  have hlim : 0 < limit m0 := Nat.lt_min.mpr ⟨hr,hq⟩
  refine loadCoef h (hb b6_in_code (by simp [b6]) hp)
    ⟨run_b6,rfl,by native_decide,by native_decide,by native_decide,by native_decide,rfl,rfl,rfl,rfl⟩ hi hI
    fun st hm hf ha ht hpow hcoef ↦ ?_
  rw [show k+b6Offset+b6.length = k+b7Offset by rw [Nat.add_assoc,b6_next]]
  have hx22 : st.regs.X22.toBitVec = slotA m0 0 := hm.regs .X22 (.ptr 0 40) rfl
  have hx27 : st.regs.X27.toBitVec = BitVec.ofNat 64 (limit m0-0) := by
    change (st.regs.getXReg .X27).toBitVec = _
    rw [hm.regs .X27 (.load 0 16 8) rfl]
    exact load_word (r := 0) (off := 16) hI.args.count
  have hx29 : st.regs.X29.toBitVec = atA m0.regs.X3 0 := by
    change (st.regs.getXReg .X29).toBitVec = _
    rw [hm.regs .X29 (.load 0 24 8) rfl]
    have hx := load_word (env := Env.ofMachine m [(fb m0,1088),(atA m0.regs.X5 i,24)]) (r := 0) (off := 24)
      (hI.fr.slots (24,.X3) (by simp [slots]))
    change (Env.ofMachine m [(fb m0,1088),(atA m0.regs.X5 i,24)]).load 0 24 8 = _
    rw [hx]; exact (BitVec.add_zero _).symm
  have hidx : st.regs.X28.toBitVec = BitVec.ofNat 64 (24*i) := (hm.regs .X28 (.reg .X28) rfl).trans hI.idx
  refine productLoop hp h hmul (P := (Acc m0 i).2) (c := (cL m0).getD i 0) size_p
    ⟨⟨hf,ha,hpow,hcoef,rfl,rfl⟩,hx22,hx29,hx27⟩ hlim fun m2 hP ↦ ?_
  have hm2 := match_frame h hP.fr
  have hwf := wf_frame h hP.fr
  refine exec_then (hb b9_in_code (by simp [b9]) hp) run_b9 hwf hm2 fun st3 hm3 hpc3 ↦ ?_
  have hf3 := hP.fr.ofBlock hm2 hm3 hwf rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hd3 : st3.data.dmem = m2.dmem := hm3.dmem_eq hwf rfl
  have hargs : Meta m0 st3.data := ⟨(reg_of hm3 (r := .X20) (v := .reg .X20) rfl rfl).trans hP.args.x20,
    hd3.symm ▸ hP.args.bytes,hd3.symm ▸ hP.args.count⟩
  have hp0 : st3.data.regs.X22.toBitVec = slotA m0 0 := hm3.regs .X22 (.ptr 0 40) rfl
  have hc : st3.data.regs.X25.toBitVec = BitVec.ofNat 64 (24*nR m0) := by
    change (st3.data.regs.getXReg .X25).toBitVec = _
    rw [hm3.regs .X25 (.load 0 32 8) rfl]
    exact load_word (r := 0) (off := 32) hP.args.bytes
  have prod : (⟨st3.data.regs.X27, st3.data.regs.X29, st3.data.regs.X21⟩ : EW) =
      prodOf (Acc m0 i).2 (qL m0) ((cL m0).getD i 0) := by
    let v := prodPart (Acc m0 i).2 (qL m0) ((cL m0).getD i 0) (limit m0)
    have hread : NativeRustcVm.ewOf m2.dmem (atF m0 904) = v := NativeRustcVm.ewOf_of_ewAt hP.coeff
    have e0 : st3.data.regs.X27 = v.c0 := reg_of hm3 (r := .X27) (v := .load 0 904 8) rfl (by
      rw [load_c0 (r := 0) rfl 904]; exact congrArg (UInt64.toBitVec ∘ EW.c0) hread)
    have e1 : st3.data.regs.X29 = v.c1 := reg_of hm3 (r := .X29) (v := .load 0 912 8) rfl (by
      change (Sym.load 0 (904+8) 8).eval _ = _
      rw [load_c1 (r := 0) rfl 904]; exact congrArg (UInt64.toBitVec ∘ EW.c1) hread)
    have e2 : st3.data.regs.X21 = v.c2 := reg_of hm3 (r := .X21) (v := .load 0 920 8) rfl (by
      change (Sym.load 0 (904+16) 8).eval _ = _
      rw [load_c2 (r := 0) rfl 904]; exact congrArg (UInt64.toBitVec ∘ EW.c2) hread)
    rw [e0,e1,e2]
    exact prod_end m0 i
  have sum3 : total st3.data = (Acc m0 i).1 := by
    have e23 : st3.data.regs.X23 = m2.regs.X23 := reg_of hm3 (r := .X23) (v := .reg .X23) rfl rfl
    have e24 : st3.data.regs.X24 = m2.regs.X24 := reg_of hm3 (r := .X24) (v := .reg .X24) rfl rfl
    have e26 : st3.data.regs.X26 = m2.regs.X26 := reg_of hm3 (r := .X26) (v := .reg .X26) rfl rfl
    unfold total; rw [e23,e24,e26]; exact hP.sum.trans ht
  have idx3 : st3.data.regs.X28.toBitVec = BitVec.ofNat 64 (24*i) := by
    have e28 : st3.data.regs.X28 = m2.regs.X28 := reg_of hm3 (r := .X28) (v := .reg .X28) rfl rfl
    rw [e28,hP.idx,hidx]
  simp only [PcOk] at hpc3
  rw [show k+b9Offset+b9.length = k+b10Offset by rw [Nat.add_assoc,b9_next]] at hpc3
  refine at_pc hpc3 (squareLoop h hsq rfl rfl (by native_decide) (by native_decide) (squares hp)
    hf3 hargs hr hp0 hc (hd3.symm ▸ hP.powers) ?_)
  intro m4 hf4 hm4 hs4 hp4
  change Eventually _ _ (⟨m4, Host.addrOf (k+b11Offset+b11.length)⟩ : MachineState)
  rw [show k+b11Offset+b11.length = k+b12Offset by rw [Nat.add_assoc,b11_next]]
  have same (r : XReg) (hcs : calleeSaved r = true) (hrp : r ≠ .X22) (hrt : r ≠ .X19) (hrn : r ≠ .X25) :=
    hs4 r (mem_calleeRegs hcs) hrp hrt hrn
  have idx4 : (m4.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 (24*i) :=
    (congrArg UInt64.toBitVec (same .X28 rfl (by native_decide) (by native_decide) (by native_decide))).trans idx3
  have sum4 : total m4 = (Acc m0 i).1 := by
    change (⟨m4.regs.getXReg .X24,m4.regs.getXReg .X26,m4.regs.getXReg .X23⟩ : EW) = _
    rw [same .X24 rfl (by native_decide) (by native_decide) (by native_decide),same .X26 rfl (by native_decide) (by native_decide) (by native_decide),
      same .X23 rfl (by native_decide) (by native_decide) (by native_decide)]
    exact sum3
  have prod4 : (⟨m4.regs.getXReg .X27,m4.regs.getXReg .X29,m4.regs.getXReg .X21⟩ : EW) =
      prodOf (Acc m0 i).2 (qL m0) ((cL m0).getD i 0) := by
    rw [same .X27 rfl (by native_decide) (by native_decide) (by native_decide),same .X29 rfl (by native_decide) (by native_decide) (by native_decide),
      same .X21 rfl (by native_decide) (by native_decide) (by native_decide)]
    exact prod
  refine addTurn (r := .X28) (a := .X27) (b := .X29) (c := .X21) (l := label_5)
    (hb b12_in_code (by simp [b12]) hp) ⟨run_b12,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    hi hf4 hm4 idx4 sum4 (fun j hj ↦ by simpa only [acc_pow hi hj] using hp4 j hj) prod4 ?_ ?_
  · intro m' h' hi'
    rw [hp.label (j := b6Offset) label_5_at]
    exact coeffLoop hp h hmul hsq hr hq (i+1) m' hi' h'
  · intro m' hf' hv
    rw [show k+b12Offset+b12.length = k+b13Offset by rw [Nat.add_assoc,b12_next]]
    exact jumpExit hp h hf' hv (hb b13_in_code (by simp [b13]) hp) run_b13 rfl rfl rfl rfl rfl
termination_by 64-i

/-- The nonempty-right branch initializes its coefficient offset in X28. -/
theorem stepNonempty (hp : Placed code k) (h : RingWeightPre m0) (hmul : MulSpec) (hsq : SquareSpec)
    {m : MachineData} (hC : Copied m0 m) (hr : 0 < nR m0) (hq : 0 < nQ m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf (k+b5Offset)⟩ := by
  refine exec_then (hb b5_in_code (by simp [b5]) hp) run_b5 (Env.wf_nil m) (match_regs m) fun st hm hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm.dmem_eq (Env.wf_nil m) rfl
  have hfr := regs_fr hC.fr hm rfl rfl
  have hz : total st.data = 0 := by
    have e23 : st.data.regs.X23 = m.regs.X23 := reg_of hm (r := .X23) (v := .reg .X23) rfl rfl
    have e24 : st.data.regs.X24 = m.regs.X24 := reg_of hm (r := .X24) (v := .reg .X24) rfl rfl
    have e26 : st.data.regs.X26 = m.regs.X26 := reg_of hm (r := .X26) (v := .reg .X26) rfl rfl
    unfold total; rw [e23,e24,e26]; exact hC.total0
  have hc : Copied m0 st.data := ⟨hfr,
    ⟨(reg_of hm (r := .X20) (v := .reg .X20) rfl rfl).trans hC.args.x20,
      hd.symm ▸ hC.args.bytes,hd.symm ▸ hC.args.count⟩,hd.symm ▸ hC.powers,hz,
    (reg_of hm (r := .X22) (v := .reg .X22) rfl rfl).trans hC.x22⟩
  simp only [PcOk] at hpc
  rw [show k+b5Offset+b5.length = k+b6Offset by rw [Nat.add_assoc,b5_next]] at hpc
  exact at_pc hpc (coeffLoop hp h hmul hsq hr hq 0 st.data (by native_decide) (turnStart hc (hm.regs .X28 (.lit 0) rfl)))

end

end NativeRustcVmArm.Ring.Weight
