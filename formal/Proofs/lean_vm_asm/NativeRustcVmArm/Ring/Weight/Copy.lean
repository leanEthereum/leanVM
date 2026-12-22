module

public import NativeRustcVmArm.Ring.Weight.Entry

/-! Copy `r` into the power buffer, then set the common prefix length and clear the sum. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after)
open NativeRustcVm (EWAt WordAt)

set_option linter.concreteInstances false

@[expose] public section

/-- The state before choosing the coefficient loop's first turn. -/
structure Copied (m0 m : MachineData) : Prop where
  fr : WFr m0 m
  args : Meta m0 m
  powers : PowAt m0 m.dmem ((rL m0).getD · 0)
  total0 : total m = 0
  x22 : m.regs.X22 = m0.regs.X4

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

private structure CopyI (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  fr : WFr m0 m
  x20 : m.regs.X20 = m0.regs.X5
  x22 : m.regs.X22 = m0.regs.X4
  x23 : m.regs.X23 = m0.regs.X2
  x24 : m.regs.X24.toBitVec = atA m0.regs.X1 i
  x8 : m.regs.X8.toBitVec = slotA m0 i
  x9 : m.regs.X9.toBitVec = BitVec.ofNat 64 (nR m0-i)
  bytes : WordAt m.dmem (atF m0 32) (UInt64.ofNat (24*nR m0))
  done : ∀ j < i, EWAt m.dmem (slotA m0 j) ((rL m0).getD j 0)

omit [Host] in
private theorem slots_copy (p : Nat × XReg) (hp : p ∈ slots) : p.1 + 8 ≤ 40 ∨ 992 ≤ p.1 :=
  (by decide : ∀ p ∈ slots, p.1 + 8 ≤ 40 ∨ 992 ≤ p.1) p hp

private theorem copyLoop (hp : Placed code k) (h : RingWeightPre m0) {R : MachineState → Prop}
    (cont : ∀ m, CopyI m0 (nR m0) m → Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b4Offset)⟩)
    (i : Nat) (m : MachineData) (hi : i < nR m0) (hI : CopyI m0 i m) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b3Offset)⟩ := by
  have hn := n36 h
  have hrlen : i < m0.regs.X2.toNat := hi
  have hr := h.2.2.1
  let rs := [(slotA m0 i,24), (atA m0.regs.X1 i,24)]
  have hwf : (Env.ofMachine m rs).WF := win_wf2
    (frame_win h hI.fr (by omega) (by native_decide)) (arg_win hI.fr hr.1 (by omega) (by native_decide))
    (win_apart h hr.2 hr.1.2 (by omega) (by native_decide) (by omega)).symm
  have hm : Match (Env.ofMachine m rs) copyS m :=
    match_ofMachine ⟨rfl,nofun,rfl,nofun,trivial⟩ rfl
      ⟨by change m.regs.X8.toBitVec = slotA m0 i + 0#64; rw [BitVec.add_zero]; exact hI.x8,
       by change m.regs.X24.toBitVec = atA m0.regs.X1 i + 0#64; rw [BitVec.add_zero]; exact hI.x24,
       trivial⟩ trivial trivial trivial
  refine exec_then (hb b3_in_code (by simp [b3]) hp) run_b3 hwf hm fun st hm' hpc ↦ ?_
  have hW : ∀ w ∈ (after b3 copyS).mem, w.r = 0 ∧ w.off + w.n ≤ 24 := by native_decide
  have hf := blockFr h hI.fr hm hm' hwf rfl (r := 0) (lo := 40+24*i) rfl (by omega)
    (fun p hp ↦ (slots_copy p hp).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))) hW
  have hs := blockSame h hm' hwf (r := 0) (lo := 40+24*i) rfl (by omega) hW
  have hw : EWAt st.data.dmem (slotA m0 i) ((rL m0).getD i 0) := by
    have := ew_copy hm' (r := 0) (s := 1) (o := 0) (p := 0) rfl rfl (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
      (x := (rL m0).getD i 0) (by simpa only [NativeRustcVm.addr_add_zero] using elem_r h hI.fr hi)
    simpa only [NativeRustcVm.addr_add_zero] using this
  have hI' : CopyI m0 (i+1) st.data := by
    refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, hs.word hI.bytes (by native_decide) (.inl (by omega)), ?_⟩
    · exact (reg_of hm' (r := .X20) (v := .reg .X20) rfl rfl).trans hI.x20
    · exact (reg_of hm' (r := .X22) (v := .reg .X22) rfl rfl).trans hI.x22
    · exact (reg_of hm' (r := .X23) (v := .reg .X23) rfl rfl).trans hI.x23
    · exact (hm'.regs .X24 (.ptr 1 24) rfl).trans (arg_next _ _)
    · exact (hm'.regs .X8 (.ptr 0 24) rfl).trans (slot_next _)
    · change (st.data.regs.getXReg .X9).toBitVec = _
      rw [hm'.regs .X9 _ rfl]
      simp only [Sym.eval, Env.ofMachine_regs, eval_sub]
      change m.regs.X9.toBitVec - BitVec.ofNat 64 1 = _
      rw [hI.x9, subNat (by omega) (by omega), show nR m0-i-1 = nR m0-(i+1) by omega]
    · intro j hj
      by_cases hj' : j < i
      · exact hs.ew (hI.done j hj') (by omega) (.inl (by omega))
      · rw [show j = i by omega]; exact hw
  have hc : (SBool.not (.cmp .eq .W64 (.reg .X9) (.lit 1))).eval (Env.ofMachine m rs) =
      decide (i+1 ≠ nR m0) := by
    simp only [SBool.eval,CmpOp.apply,low_W64,Sym.eval,Env.ofMachine_regs]
    change Bool.not (m.regs.X9.toBitVec == BitVec.ofNat 64 1) = _
    rw [hI.x9, beq_nat (by omega) (by native_decide)]
    by_cases he : i+1 = nR m0 <;> simp [he, show nR m0-i = 1 ↔ i+1 = nR m0 by omega]
  simp only [PcOk,hc,decide_eq_true_eq] at hpc
  by_cases hd : i+1 = nR m0
  · rw [ite_eq_right (not_not_intro hd), show k+b3Offset+b3.length = k+b4Offset by
      rw [Nat.add_assoc,b3_next]] at hpc
    exact at_pc hpc (cont st.data (hd ▸ hI'))
  · rw [ite_eq_left hd, hp.label (j := b3Offset) label_2_at] at hpc
    exact at_pc hpc (copyLoop hp h cont (i+1) st.data (by omega) hI')
termination_by nR m0 - i

private def byteCount : Sym := .un (.ubfm 61 60) .W64
  (.bin .add .W64 (.reg .X23) (.un (.shift .LSL 1) .W64 (.reg .X23)))

private theorem count_eval (env : Env) : byteCount.eval env = BitVec.ofNat 64 (24*(env.regs .X23).toNat) := by
  simp only [byteCount, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftW]
  apply BitVec.eq_of_toNat_eq
  simp only [evalUBFM, show ¬ (60 % 64 ≥ 61 % 64) by native_decide, ite_false,
    BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    MemWidth.bits, RegWidth.bits]
  let n := (env.regs .X23).toNat
  change ((n + n*2 % 2^64) % 2^64 % 2^61 % 2^64 * 8) % 2^64 = 24*n % 2^64
  omega

private theorem copyFinish (hp : Placed code k) (h : RingWeightPre m0) {R : MachineState → Prop}
    {m : MachineData} (hI : CopyI m0 (nR m0) m)
    (empty : ∀ m, Copied m0 m → nQ m0 = 0 →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b14Offset)⟩)
    (nonempty : ∀ m, Copied m0 m → 0 < nQ m0 →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b5Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b4Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0,1088)]
  have hwf := wf_frame h hI.fr
  have hm := match_frame h hI.fr
  refine exec_then (hb b4_in_code (by simp [b4]) hp) run_b4 hwf hm fun st hm' hpc ↦ ?_
  have hW : ∀ w ∈ (after b4 frameS).mem, w.r = 0 ∧ w.off = 16 ∧ w.n = 8 := by native_decide
  have hs : FrameSame m0 m.dmem st.data.dmem 16 24 := by
    intro j hj hd
    refine hm'.get?_mem0 hwf ?_
    rintro ⟨w, hw, a, sz, ha, hlo, hhi⟩
    obtain ⟨hr,ho,hn⟩ := hW w hw
    rw [hr] at ha
    change some (fb m0,1088) = some (a,sz) at ha
    cases ha
    rw [frame_toNat h (by omega),fbN h] at hlo hhi
    omega
  have hf := hI.fr.ofBlockW hm hm' hwf rfl rfl (fun _ hr ↦ False.elim (List.not_mem_nil hr))
    rfl (by native_decide) (hN h) slots_le (by
      intro w hw
      obtain ⟨hr, ho, hn⟩ := hW w hw
      exact .inl ⟨hr, by omega, by rw [ho,hn]; decide⟩)
  let count : Sym := .ite (.cmp .ult .W64 (.reg .X22) (.reg .X23)) (.reg .X22) (.reg .X23)
  have hcount := hm'.bytesAt_write (r := 0) (o := 16) (n := 8) (v := count) rfl (by native_decide) (by native_decide)
  rw [wordBytes_reg] at hcount
  have ecount : count.eval env = (UInt64.ofNat (limit m0)).toBitVec := by
    simp only [count, Sym.eval,SBool.eval,CmpOp.apply,low_W64,BitVec.ult]
    change (if decide (m.regs.X22.toNat < m.regs.X23.toNat) then m.regs.X22.toBitVec else m.regs.X23.toBitVec) = _
    rw [hI.x22,hI.x23]
    apply BitVec.eq_of_toNat_eq
    by_cases hh : nQ m0 < nR m0
    · simp [hh, limit, Nat.min_eq_right (Nat.le_of_lt hh)]
    · simp [hh, limit, Nat.min_eq_left (by omega : nR m0 ≤ nQ m0)]
  rw [show count.eval env = _ from ecount, UInt64.ofBitVec_toBitVec] at hcount
  have hx22 : st.data.regs.X22 = m0.regs.X4 := (reg_of hm' (r := .X22) (v := .reg .X22) rfl rfl).trans hI.x22
  have hz : total st.data = 0 := by
    have h24 : st.data.regs.X24 = 0 := reg_of hm' (r := .X24) (v := .lit 0) rfl rfl
    have h26 : st.data.regs.X26 = 0 := reg_of hm' (r := .X26) (v := .lit 0) rfl rfl
    have h23 : st.data.regs.X23 = 0 := reg_of hm' (r := .X23) (v := .lit 0) rfl rfl
    unfold total; rw [h24,h26,h23]; rfl
  have hc' : Copied m0 st.data := ⟨hf, ⟨(reg_of hm' (r := .X20) (v := .reg .X20) rfl rfl).trans hI.x20,
    hs.word hI.bytes (by native_decide) (.inr (by native_decide)), hcount⟩,
    fun j hj ↦ hs.ew (hI.done j hj) (by have := n36 h; omega) (.inr (by omega)), hz, hx22⟩
  have hc : (SBool.cmp .eq .W64 (.reg .X22) (.lit 0)).eval env = decide (nQ m0 = 0) := by
    simp only [SBool.eval,CmpOp.apply,low_W64,Sym.eval]
    change (m.regs.X22.toBitVec == BitVec.ofNat 64 0) = _
    rw [hI.x22, show m0.regs.X4.toBitVec = BitVec.ofNat 64 (nQ m0) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X4.toNat_lt]; rfl]
    exact beq_nat m0.regs.X4.toNat_lt (by decide : 0 < 2 ^ 64)
  unfold env at hc
  simp only [PcOk,hc,decide_eq_true_eq] at hpc
  by_cases hd : nQ m0 = 0
  · rw [ite_eq_left hd, hp.label (j := b14Offset) label_10_at] at hpc
    exact at_pc hpc (empty _ hc' hd)
  · rw [ite_eq_right hd, show k+b4Offset+b4.length = k+b5Offset by rw [Nat.add_assoc,b4_next]] at hpc
    exact at_pc hpc (nonempty _ hc' (by omega))

/-- Initialize the copy loop and branch after the last power. -/
theorem stepCopy (hp : Placed code k) (h : RingWeightPre m0) {R : MachineState → Prop}
    {m : MachineData} (hB : Base m0 m) (hr : 0 < nR m0)
    (empty : ∀ m, Copied m0 m → nQ m0 = 0 →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b14Offset)⟩)
    (nonempty : ∀ m, Copied m0 m → 0 < nQ m0 →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b5Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b2Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0,1088)]
  have hwf := wf_frame h hB.fr
  have hm := match_frame h hB.fr
  refine exec_then (hb b2_in_code (by simp [b2]) hp) run_b2 hwf hm fun st hm' hpc ↦ ?_
  have hf := hB.fr.ofBlockW hm hm' hwf rfl rfl (fun _ hr ↦ False.elim (List.not_mem_nil hr))
    rfl (by native_decide) (hN h) slots_le (by
      intro w hw
      have hW : ∀ w ∈ (after b2 frameS).mem, w.r = 0 ∧ w.off = 32 ∧ w.n = 8 := by native_decide
      obtain ⟨hr,ho,hn⟩ := hW w hw
      exact .inl ⟨hr, by omega, by rw [ho,hn]; decide⟩)
  have hbytes := hm'.bytesAt_write (r := 0) (o := 32) (n := 8) (v := byteCount) rfl (by native_decide) (by native_decide)
  rw [wordBytes_reg, count_eval] at hbytes
  have he : (env.regs .X23).toNat = nR m0 := congrArg UInt64.toNat hB.x23
  have hbytes' : WordAt st.data.dmem (atF m0 32) (UInt64.ofNat (24 * nR m0)) := by
    rw [he] at hbytes; exact hbytes
  have h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 (nR m0-0) := by
    change (st.data.regs.getXReg .X9).toBitVec = _
    rw [hm'.regs .X9 (.reg .X23) rfl, Nat.sub_zero]
    simp only [Sym.eval, Env.ofMachine_regs]
    change m.regs.X23.toBitVec = _
    rw [hB.x23]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X2.toNat_lt]
    rfl
  have hI : CopyI m0 0 st.data := ⟨hf,
    (reg_of hm' (r := .X20) (v := .reg .X20) rfl rfl).trans hB.x20,
    (reg_of hm' (r := .X22) (v := .reg .X22) rfl rfl).trans hB.x22,
    (reg_of hm' (r := .X23) (v := .reg .X23) rfl rfl).trans hB.x23,
    by change (st.data.regs.getXReg .X24).toBitVec = _
       rw [hm'.regs .X24 (.reg .X24) rfl]
       change m.regs.X24.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 0
       rw [hB.x24,NativeRustcVm.addr_add_zero],
    hm'.regs .X8 (.ptr 0 40) rfl, h9, hbytes', fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  simp only [PcOk] at hpc
  rw [show k+b2Offset+b2.length = k+b3Offset by rw [Nat.add_assoc,b2_next]] at hpc
  exact at_pc hpc (copyLoop hp h (fun m hi ↦ copyFinish hp h hi empty nonempty) 0 st.data hr hI)

end

end NativeRustcVmArm.Ring.Weight
