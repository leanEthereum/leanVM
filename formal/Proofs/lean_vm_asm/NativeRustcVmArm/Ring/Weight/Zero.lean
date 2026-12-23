module

public import NativeRustcVmArm.Ring.Weight.Outer

/-! If the right point is empty, the product is the coefficient itself, but the powers
are still squared in each turn. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after calleeRegs mem_calleeRegs)

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat} {m0 : MachineData}

private def squares (hp : Placed code k) : SqCode .X21 .X29 (k+b15Offset) (k+b16Offset) label_11 where
  prep := b15
  store := b16
  prepAt := hb b15_in_code (by simp [b15]) hp
  storeAt := hb b16_in_code (by simp [b16]) hp
  next := by rw [Nat.add_assoc,b15_next]
  loop := hp.label (j := b15Offset) label_11_at
  hprep := run_b15
  hstore := run_b16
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

private theorem coeffLoop (hp : Placed code k) (h : RingWeightPre m0) (hsq : SquareSpec)
    (hr : 0 < nR m0) (hq : nQ m0 = 0) (i : Nat) (m : MachineData) (hi : i < 64)
    (hI : Turn m0 .X22 i m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf (k+b14Offset)⟩ := by
  refine loadCoef h (hb b14_in_code (by simp [b14]) hp)
    ⟨run_b14,rfl,by native_decide,by native_decide,by native_decide,by native_decide,rfl,rfl,rfl,rfl⟩ hi hI
    fun st hm hf ha ht hpow _ ↦ ?_
  rw [show k+b14Offset+b14.length = k+b15Offset by rw [Nat.add_assoc,b14_next]]
  have hp0 : st.regs.X21.toBitVec = slotA m0 0 := hm.regs .X21 (.ptr 0 40) rfl
  have hc : st.regs.X25.toBitVec = BitVec.ofNat 64 (24*nR m0) := by
    change (st.regs.getXReg .X25).toBitVec = _
    rw [hm.regs .X25 (.load 0 32 8) rfl]
    exact load_word (r := 0) (off := 32) hI.args.bytes
  have hc0 := elem_c h hI.fr hi
  have prod : (⟨st.regs.getXReg .X19, st.regs.getXReg .X27, st.regs.getXReg .X28⟩ : EW) =
      prodOf (Acc m0 i).2 (qL m0) ((cL m0).getD i 0) := by
    have e0 : st.regs.getXReg .X19 = ((cL m0).getD i 0).c0 := reg_of hm (v := .load 1 0 8) rfl (by
      rw [load_c0 (r := 1) rfl 0, NativeRustcVm.addr_add_zero, hc0])
    have e1 : st.regs.getXReg .X27 = ((cL m0).getD i 0).c1 := reg_of hm (v := .load 1 8 8) rfl (by
      change (Sym.load 1 (0+8) 8).eval _ = _
      rw [load_c1 (r := 1) rfl 0,NativeRustcVm.addr_add_zero,hc0])
    have e2 : st.regs.getXReg .X28 = ((cL m0).getD i 0).c2 := reg_of hm (v := .load 1 16 8) rfl (by
      change (Sym.load 1 (0+16) 8).eval _ = _
      rw [load_c2 (r := 1) rfl 0,NativeRustcVm.addr_add_zero,hc0])
    have hnil := Array.eq_empty_of_size_eq_zero (size_qL.trans hq)
    rw [e0,e1,e2,hnil,prodOf_nil]
  have hidx : (st.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (24*i) :=
    (hm.regs .X22 (.reg .X22) rfl).trans hI.idx
  refine squareLoop h hsq rfl rfl (by native_decide) (by native_decide) (squares hp) hf ha hr hp0 hc hpow ?_
  intro m2 hf2 hm2 hs hp2
  change Eventually _ _ (⟨m2, Host.addrOf (k+b16Offset+b16.length)⟩ : MachineState)
  rw [show k+b16Offset+b16.length = k+b17Offset by rw [Nat.add_assoc,b16_next]]
  have same (r : XReg) (hcs : calleeSaved r = true) (hrp : r ≠ .X21) (hrt : r ≠ .X29) (hrn : r ≠ .X25) :=
    hs r (mem_calleeRegs hcs) hrp hrt hrn
  have idx2 : (m2.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (24*i) :=
    (congrArg UInt64.toBitVec (same .X22 rfl (by native_decide) (by native_decide) (by native_decide))).trans hidx
  have sum2 : total m2 = (Acc m0 i).1 := by
    change (⟨m2.regs.getXReg .X24,m2.regs.getXReg .X26,m2.regs.getXReg .X23⟩ : EW) = _
    rw [same .X24 rfl (by native_decide) (by native_decide) (by native_decide),same .X26 rfl (by native_decide) (by native_decide) (by native_decide),
      same .X23 rfl (by native_decide) (by native_decide) (by native_decide)]
    exact ht
  have prod2 : (⟨m2.regs.getXReg .X19,m2.regs.getXReg .X27,m2.regs.getXReg .X28⟩ : EW) =
      prodOf (Acc m0 i).2 (qL m0) ((cL m0).getD i 0) := by
    rw [same .X19 rfl (by native_decide) (by native_decide) (by native_decide),same .X27 rfl (by native_decide) (by native_decide) (by native_decide),
      same .X28 rfl (by native_decide) (by native_decide) (by native_decide)]
    exact prod
  refine addTurn (r := .X22) (a := .X19) (b := .X27) (c := .X28) (l := label_10)
    (hb b17_in_code (by simp [b17]) hp) ⟨run_b17,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    hi hf2 hm2 idx2 sum2 (fun j hj ↦ by simpa only [acc_pow hi hj] using hp2 j hj) prod2 ?_ ?_
  · intro m' h' hi'
    rw [hp.label (j := b14Offset) label_10_at]
    exact coeffLoop hp h hsq hr hq (i+1) m' hi' h'
  · intro m' hf' hv
    rw [show k+b17Offset+b17.length = k+b18Offset by rw [Nat.add_assoc,b17_next]]
    exact jumpExit hp h hf' hv (hb b18_in_code (by simp [b18]) hp) run_b18 rfl rfl rfl rfl rfl
termination_by 64-i

/-- The empty-right branch uses the zero right-point length as its coefficient offset. -/
theorem stepEmptyRight (hp : Placed code k) (h : RingWeightPre m0) (hsq : SquareSpec)
    {m : MachineData} (hC : Copied m0 m) (hr : 0 < nR m0) (hq : nQ m0 = 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf (k+b14Offset)⟩ := by
  have h22 : m.regs.X22 = 0 := hC.x22.trans (UInt64.toNat_inj.mp hq)
  exact coeffLoop hp h hsq hr hq 0 m (by native_decide) (turnStart hC (congrArg UInt64.toBitVec h22))

end

end NativeRustcVmArm.Ring.Weight
