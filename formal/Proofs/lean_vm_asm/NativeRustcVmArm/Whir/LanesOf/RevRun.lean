module

public import NativeRustcVmArm.Whir.LanesOf.Rev

/-! Reverse a level-zero row, four words at a time followed by the scalar tail. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

public section

variable [Host] {k : Nat}

section
variable (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0)
  (h0 : m0.regs.X0.toNat = 0)
include hp hpre h0

/-- **From the tail** (`b10`) to the return. -/
theorem from_rv_tail {e : Nat} {st : MachineData} (hT : RvTail m0 e st) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b10Offset)⟩ := by
  obtain ⟨hsz, hf⟩ := lanes_rev h0
  refine (rv_tail hp hT).bind fun s h ↦ goto h.2 ?_
  refine (run_loop (L := Rv1Loop m0) (lenOf m0) (fun _ _ h ↦ h.hi)
    (fun _ _ h ↦ rv1_step hp hpre h) h.1).bind fun s' h' ↦ goto h'.2 ?_
  exact ret13 hp h'.1.body h'.1.x2 hsz hf

/-- **From the four-lane turns** (`b8`) to the return. -/
theorem from_rv_loop {st : MachineData} (hL : RvLoop m0 0 st) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b8Offset)⟩ := by
  obtain ⟨hsz, hf⟩ := lanes_rev h0
  refine (run_loop (L := RvLoop m0) (qOf m0) (fun _ _ h ↦ h.hj)
    (fun _ _ h ↦ rv_step hp hpre h) hL).bind fun s h ↦ goto h.2 ?_
  obtain ⟨hb, hx2, hx10, hx11, hx8, hx9⟩ := h.1
  refine exec_then (inf hp b9_in_code (by simp [b9])) run_b9 (Env.wf_nil _) (match_nil _)
    fun s2 hm hpc ↦ ?_
  have hk := after_eq run_b9 ▸ b9_keeps
  have hb2 := hb.of_regsS hm hk.1 hk.2 rfl rfl rfl
  have kp : ∀ r ∈ [XReg.X2, .X8, .X9, .X10], s2.data.regs.getXReg r = s.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact reg_kept hm rfl
  have hc : (SBool.cmp .eq .W64 (.reg .X10) (.reg .X11)).eval (Env.ofMachine s.data []) =
      decide (lenOf m0 = 4 * qOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat]
    show decide (s.data.regs.X10.toNat = s.data.regs.X11.toNat) = _
    rw [hx10, hx11]
  by_cases hall : lenOf m0 = 4 * qOf m0
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hall])
    rw [hp.label (j := NativeRustcVmArm.Vm.LanesOf.b13Offset) NativeRustcVmArm.Vm.LanesOf.label_12_at] at hpc'
    refine goto hpc' (ret13 hp (n := lenOf m0) (by rw [hall]; exact hb2) ?_ hsz hf)
    rw [show s2.data.regs.X2 = s.data.regs.X2 from kp .X2 (by simp)]
    exact hx2
  · have hpc' := pc_fall hpc (by rw [hc]; simp [hall])
    refine goto hpc' (from_rv_tail hp hpre h0 ⟨hb2, ?_, ?_, ?_, by unfold qOf at hall ⊢; omega⟩)
    · rw [show s2.data.regs.X2 = s.data.regs.X2 from kp .X2 (by simp)]; exact hx2
    · rw [show s2.data.regs.X8 = s.data.regs.X8 from kp .X8 (by simp), hx8]
      congr 2
      omega
    · rw [show s2.data.regs.X9 = s.data.regs.X9 from kp .X9 (by simp)]; exact hx9

/-- Level zero enters the reversal with the raw row length. -/
theorem rev {st : MachineData} (hb : Body m0 (revL m0) 0 st) (hx2 : st.regs.X2 = m0.regs.X2) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b5Offset)⟩ := by
  obtain ⟨hsz, hf⟩ := lanes_rev h0
  have hl2 : (st.regs.getXReg .X2).toBitVec.toNat = lenOf m0 := congrArg UInt64.toNat hx2
  have hn := pre_len hpre
  refine exec_then (inf hp b5_in_code (by simp [b5])) run_b5 (Env.wf_nil _) (match_nil _)
    fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b5 ▸ b5_keeps
  have hb2 := hb.of_regsS hm2 hk2.1 hk2.2 rfl rfl rfl
  have e2 : s2.data.regs.X2 = st.regs.X2 := reg_kept hm2 (r := .X2) rfl
  have hc2 : (SBool.cmp .eq .W64 (.reg .X2) (.lit 0)).eval (Env.ofMachine st []) =
      decide (lenOf m0 = 0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, hl2, toNat_ofNat_lt (by native_decide)]
  by_cases hz : lenOf m0 = 0
  · have hpc' := pc_taken hpc2 (by rw [hc2]; simp [hz])
    rw [hp.label (j := b13Offset) label_12_at] at hpc'
    exact goto hpc' (ret13 hp (hz ▸ hb2) (by rw [e2]; exact hl2) hsz hf)
  refine goto (pc_fall hpc2 (by rw [hc2]; simp [hz])) ?_
  have hl2' : (s2.data.regs.getXReg .X2).toBitVec.toNat = lenOf m0 := by
    change s2.data.regs.X2.toNat = _
    rw [e2]; exact hl2
  refine exec_then (inf hp b6_in_code (by simp [b6])) run_b6 (Env.wf_nil _) (match_nil _)
    fun s3 hm3 hpc3 ↦ ?_
  have hk3 := after_eq run_b6 ▸ b6_keeps
  have hb3 := hb2.of_regsS hm3 hk3.1 hk3.2 rfl rfl rfl
  have x2 : s3.data.regs.X2.toNat = lenOf m0 := by
    rw [show s3.data.regs.X2 = s2.data.regs.X2 from reg_kept hm3 (r := .X2) rfl]; exact hl2'
  have x8 : s3.data.regs.X8.toBitVec = outOf m0 := (hm3.regs .X8 _ rfl).trans
    (congrArg UInt64.toBitVec hb2.x3)
  have x10 : s3.data.regs.X10.toBitVec = BitVec.ofNat 64 (8 * lenOf m0 - 8) := by
    have h := hm3.regs .X10 _ rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs] at h
    rw [lsl3, hl2', ofNat_sub_ofNat (c := 8) (by omega) (by omega)] at h
    exact h
  have x9 : s3.data.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * lenOf m0) := by
    have h := hm3.regs .X9 _ rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs] at h
    rw [lsl3, hl2', show s2.data.regs.getXReg .X1 = m0.regs.X1 from hb2.x1] at h
    exact h
  have x12 : (s3.data.regs.getXReg .X12).toBitVec = BitVec.ofNat 64 (8 * lenOf m0) := by
    have h : s3.data.regs.X12.toBitVec =
        UnOp.apply (.ubfm 61 60) .W64 (s2.data.regs.getXReg .X2).toBitVec := hm3.regs .X12 _ rfl
    rw [lsl3, hl2'] at h
    exact h
  have hc3 : (SBool.cmp .ult .W64
      (.bin .sub .W64 (.un (.ubfm 61 60) .W64 (.reg .X2)) (.lit 8)) (.lit 24)).eval
        (Env.ofMachine s2.data []) = decide (lenOf m0 < 4) := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      Env.ofMachine_regs]
    rw [lsl3, hl2', ofNat_sub_ofNat (c := 8) (by omega) (by omega), bv_ult_toNat,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by native_decide)]
    exact decide_eq_decide.mpr (by omega)
  by_cases hsmall : lenOf m0 < 4
  · have hpc' := pc_taken hpc3 (by rw [hc3]; simp [hsmall])
    rw [hp.label (j := b10Offset) label_9_at] at hpc'
    exact goto hpc' (from_rv_tail hp hpre h0 ⟨hb3, x2, by simpa using x8,
      by simpa using x9, by omega⟩)
  refine goto (pc_fall hpc3 (by rw [hc3]; simp [hsmall])) ?_
  refine exec_then (inf hp b7_in_code (by simp [b7])) run_b7 (Env.wf_nil _) (match_nil _)
    fun s4 hm4 hpc4 ↦ ?_
  have hk4 := after_eq run_b7 ▸ b7_keeps
  have hb4 := hb3.of_regsS hm4 hk4.1 hk4.2 rfl rfl rfl
  have hcount0 : UnOp.apply (.ubfm 3 63) .W64 s3.data.regs.X10.toBitVec + BitVec.ofNat 64 1 =
      BitVec.ofNat 64 (lenOf m0) := by
    rw [x10, lsr3, toNat_ofNat_lt (by omega), ← BitVec.ofNat_add]
    congr 1
    omega
  have hcount : (evalUBFM (w := .W64) (s3.data.regs.getXReg .X10).toBitVec 3 63 : BitVec 64) + 1#64 =
      BitVec.ofNat 64 (lenOf m0) := by
    change (evalUBFM (w := .W64) s3.data.regs.X10.toBitVec 3 63 : BitVec 64) + 1#64 = _
    simpa only [UnOp.apply, Sym.ext_W64, Sym.low_W64] using hcount0
  have hcountN : (BitVec.ofNat 64 (lenOf m0)).toNat = lenOf m0 := toNat_ofNat_lt (by omega)
  have hmask : BitVec.ofNat 64 (lenOf m0) &&& BitVec.ofNat 64 4611686018427387900 =
      BitVec.ofNat 64 (4 * qOf m0) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_mask4 _ (by omega), hcountN, toNat_ofNat_lt (by unfold qOf; omega)]
    rfl
  have hx11 : s4.data.regs.X11.toBitVec = BitVec.ofNat 64 (4 * qOf m0) := by
    have h := hm4.regs .X11 _ rfl
    sym_simp at h
    rw [Env.ofMachine_regs, hcount, hmask] at h
    exact h
  have x11N : (BitVec.ofNat 64 (4 * qOf m0)).toNat = 4 * qOf m0 :=
    toNat_ofNat_lt (by unfold qOf; omega)
  have hx3 : s3.data.regs.getXReg .X3 = m0.regs.X3 := hb3.x3
  have hx1 : s3.data.regs.getXReg .X1 = m0.regs.X1 := hb3.x1
  have hx9 : (s3.data.regs.getXReg .X9).toBitVec = _ := x9
  have hL : RvLoop m0 0 s4.data := by
    refine ⟨hb4, ?_, ?_, toNat_of_eq hx11 x11N, ?_, ?_, ?_, ?_, ?_, by unfold qOf; omega⟩
    · rw [show s4.data.regs.X2 = s3.data.regs.X2 from reg_kept hm4 (r := .X2) rfl]; exact x2
    · have h := hm4.regs .X10 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, hcount] at h
      exact toNat_of_eq h hcountN
    · have h := hm4.regs .X14 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, hcount, hmask] at h
      exact toNat_of_eq h x11N
    · have h := hm4.regs .X13 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, Env.ofMachine_regs, x12, hx1] at h
      change (s4.data.regs.getXReg .X13).toBitVec = _ + BitVec.ofNat 64 (8 * lenOf m0 - 16)
      rw [h, BitVec.add_comm (BitVec.ofNat 64 (8 * lenOf m0)), sub_ofNat _ (by omega)]
      rfl
    · have h := hm4.regs .X12 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, hx3] at h
      exact h
    · have h := hm4.regs .X8 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, Env.ofMachine_regs, hcount, hmask, hx3] at h
      change (s4.data.regs.getXReg .X8).toBitVec = _
      rw [h, ← BitVec.ofNat_mul, show 4 * qOf m0 * 24 = 96 * qOf m0 by omega,
        BitVec.add_comm]
      rfl
    · have h := hm4.regs .X9 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, Env.ofMachine_regs, hx9, hcount, hmask] at h
      change (s4.data.regs.getXReg .X9).toBitVec = _
      rw [h]
      have hn4 : 8 * (4 * qOf m0) ≤ 8 * lenOf m0 := by unfold qOf; omega
      have hsh : UnOp.apply (.shift .LSL 3) .W64 (BitVec.ofNat 64 (4 * qOf m0)) =
          BitVec.ofNat 64 (8 * (4 * qOf m0)) := by
        rw [shl_apply, x11N]
        rfl
      simp only [UnOp.apply, Sym.low_W64, Sym.ext_W64, shiftW] at hsh
      rw [hsh, sub_ofNat _ hn4]
      congr 2
      unfold qOf
      omega
  exact goto hpc4 (from_rv_loop hp hpre h0 hL)

end

end

end NativeRustcVmArm.Whir.LanesOf
