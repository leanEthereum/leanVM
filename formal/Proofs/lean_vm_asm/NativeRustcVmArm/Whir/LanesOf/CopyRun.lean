module

public import NativeRustcVmArm.Whir.LanesOf.Copy

/-! Level zero: the row's words, four a turn then one at a time, then zeros up to `LANE_CAP`. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

public section

variable [Host] {k : Nat}

section
variable (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0)
  (h0 : m0.regs.X0.toNat = 0)
include hp hpre h0

/-- **From the zero fill's entry** (`b15`) to the return. -/
theorem from_fill {st : MachineData} (hb : Body m0 (l0 m0) (lenOf m0) st)
    (hx2 : st.regs.X2.toNat = lenOf m0) (hlt : lenOf m0 < 64) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b15Offset)⟩ := by
  obtain ⟨hsz, hf⟩ := lanes_l0 h0 (by have := pre_len hpre; omega)
  refine exec_then (inf hp b15_in_code (by simp [b15])) run_b15 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ ?_
  have hk := after_eq run_b15 ▸ b15_keeps
  have hb' := hb.of_regsS hm hk.1 hk.2 rfl rfl rfl
  have key : ∀ n < 64, UnOp.apply (.ubfm 61 60) .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (UnOp.apply (.shift .LSL 1) .W64 (BitVec.ofNat 64 n))) = BitVec.ofNat 64 (24 * n) := by
    decide +kernel
  have hz : ZrLoop m0 (lenOf m0) s.data := by
    refine ⟨hb', ?_, ?_, le_rfl, hlt⟩
    · have h : s.data.regs.X0.toBitVec = BitVec.ofNat 64 64 := hm.regs .X0 _ rfl
      exact toNat_of_eq h rfl
    · have h : s.data.regs.X8.toBitVec = UnOp.apply (.ubfm 61 60) .W64
          (BinOp.apply .add .W64 st.regs.X2.toBitVec
            (UnOp.apply (.shift .LSL 1) .W64 st.regs.X2.toBitVec)) := hm.regs .X8 _ rfl
      rw [show st.regs.X2.toBitVec = BitVec.ofNat 64 (lenOf m0) from
        BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt (by omega)]; exact hx2)] at h
      exact h.trans (key _ hlt)
  refine goto hpc ((run_loop (L := ZrLoop m0) 64 (fun _ _ h ↦ h.hi)
    (fun _ _ h ↦ zr_step hp hpre h) hz).bind fun s' h' ↦ goto h'.2 ?_)
  exact ret17 hp h'.1.1 h'.1.2 hsz hf

/-- **After the row** (`b13`) to the return. -/
theorem from_len {st : MachineData} (hb : Body m0 (l0 m0) (lenOf m0) st)
    (hx2 : st.regs.X2.toNat = lenOf m0) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b13Offset)⟩ := by
  have hn := pre_len hpre
  obtain ⟨hsz, hf⟩ := lanes_l0 h0 (by omega)
  refine exec_then (inf hp b13_in_code (by simp [b13])) run_b13 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ ?_
  have hk := after_eq run_b13 ▸ b13_keeps
  have hb' := hb.of_regsS hm hk.1 hk.2 rfl rfl rfl
  have x2 : s.data.regs.X2.toNat = lenOf m0 := by
    rw [show s.data.regs.X2 = st.regs.X2 from reg_kept hm (r := .X2) rfl]; exact hx2
  have hc : ((SBool.cmp .eq .W64 (.reg .X2) (.lit 64)).not.eval (Env.ofMachine st [])) =
      decide (lenOf m0 ≠ 64) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, show (st.regs.getXReg .X2).toBitVec.toNat = lenOf m0 from hx2,
      toNat_ofNat_lt (by decide), decide_not]
  by_cases h64 : lenOf m0 = 64
  · refine goto (pc_fall hpc (by rw [hc]; simp [h64])) ?_
    rw [Nat.add_assoc, b13_next]
    refine exec_then (inf hp b14_in_code (by simp [b14])) run_b14 (Env.wf_nil _) (match_nil _)
      fun t ht hpt ↦ .done _ ?_
    have hkt := after_eq run_b14 ▸ b14_keeps
    have hfr := hb'.fr.of_regsS ht hkt.1 hkt.2
    have hd := ht.dmem_eq (Env.wf_nil _) hkt.2
    have h30 : t.data.regs.X30 = m0.regs.X30 := (reg_kept ht (r := .X30) rfl).trans hb'.x30
    simp only [PcOk] at hpt
    refine ⟨hpt.trans (retOf_eq h30), post_some hfr (hb'.lanes.of_dmem hd) (by rw [hsz, h64])
      (fun j h ↦ hf j h) ?_⟩
    have h : t.data.regs.X0.toBitVec = BitVec.ofNat 64 64 := ht.regs .X0 _ rfl
    rw [h64]
    exact toNat_of_eq h rfl
  · have hpc' := pc_taken hpc (by rw [hc]; simp [h64])
    rw [hp.label (j := b15Offset) label_14_at] at hpc'
    exact goto hpc' (from_fill hp hpre h0 hb' x2 (by omega))

/-- **From the tail's entry** (`b11`) to the return. -/
theorem from_tail {e : Nat} {st : MachineData} (hb : Body m0 (l0 m0) e st)
    (hx2 : st.regs.X2.toNat = lenOf m0) (hx8 : st.regs.X8.toNat = e) (he : e < lenOf m0) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b11Offset)⟩ := by
  have hn := pre_len hpre
  refine exec_then (inf hp b11_in_code (by simp [b11])) run_b11 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ ?_
  have hk := after_eq run_b11 ▸ b11_keeps
  have hb' := hb.of_regsS hm hk.1 hk.2 rfl rfl rfl
  have e8 : st.regs.X8.toBitVec = BitVec.ofNat 64 e :=
    BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt (by omega)]; exact hx8)
  have e2 : st.regs.X2.toBitVec = BitVec.ofNat 64 (lenOf m0) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt (by omega)]; exact hx2)
  have e1 : st.regs.X1.toBitVec = rowOf m0 := congrArg UInt64.toBitVec hb.x1
  have e3 : st.regs.X3.toBitVec = outOf m0 := congrArg UInt64.toBitVec hb.x3
  have hT : TlLoop m0 e s.data := by
    refine ⟨hb', ?_, ?_, ?_, ?_, he⟩
    · rw [show s.data.regs.X2 = st.regs.X2 from reg_kept hm (r := .X2) rfl]; exact hx2
    · have h := hm.regs .X8 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, Env.ofMachine_regs] at h
      change s.data.regs.X8.toBitVec = st.regs.X2.toBitVec - st.regs.X8.toBitVec at h
      rw [e2, e8, ofNat_sub_ofNat (by omega) (by omega)] at h
      exact toNat_of_eq h (toNat_ofNat_lt (by omega))
    · have h := hm.regs .X9 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, Env.ofMachine_regs] at h
      change s.data.regs.X9.toBitVec = _ at h
      rw [show st.regs.getXReg .X1 = st.regs.X1 from rfl,
        show st.regs.getXReg .X8 = st.regs.X8 from rfl, e1, e8] at h
      rw [h, BitVec.shiftLeft_eq_mul_twoPow,
        show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    · have h := hm.regs .X10 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, Env.ofMachine_regs] at h
      change s.data.regs.X10.toBitVec = _ at h
      rw [show st.regs.getXReg .X3 = st.regs.X3 from rfl,
        show st.regs.getXReg .X8 = st.regs.X8 from rfl, e3, e8] at h
      have key : ∀ n < 64, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) * 24#64 =
          BitVec.ofNat 64 (24 * n) := by decide +kernel
      rw [h, key e (by omega), BitVec.add_comm (BitVec.ofNat 64 (24 * e)), addr_add]
  refine goto hpc ((run_loop (L := TlLoop m0) (lenOf m0) (fun _ _ h ↦ h.hi)
    (fun _ _ h ↦ tl_step hp hpre h) hT).bind fun s' h' ↦ goto h'.2 ?_)
  exact from_len hp hpre h0 h'.1.1 h'.1.2

/-- **From the four-word turns** (`b9`) to the return. -/
theorem from_quads {st : MachineData} (hL : QdLoop m0 0 st) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b9Offset)⟩ := by
  refine (run_loop (L := QdLoop m0) (qOf m0) (fun _ _ h ↦ h.hj)
    (fun _ _ h ↦ qd_step hp hpre h) hL).bind fun s h ↦ goto h.2 ?_
  obtain ⟨hb, hx2, hx8⟩ := h.1
  refine exec_then (inf hp b10_in_code (by simp [b10])) run_b10 (Env.wf_nil _) (match_nil _)
    fun s2 hm hpc ↦ ?_
  have hk := after_eq run_b10 ▸ b10_keeps
  have hb2 := hb.of_regsS hm hk.1 hk.2 rfl rfl rfl
  have x2 : s2.data.regs.X2.toNat = lenOf m0 := by
    rw [show s2.data.regs.X2 = s.data.regs.X2 from reg_kept hm (r := .X2) rfl]; exact hx2
  have x8 : s2.data.regs.X8.toNat = 4 * qOf m0 := by
    rw [show s2.data.regs.X8 = s.data.regs.X8 from reg_kept hm (r := .X8) rfl]; exact hx8
  have hc : (SBool.cmp .eq .W64 (.reg .X2) (.reg .X8)).eval (Env.ofMachine s.data []) =
      decide (lenOf m0 = 4 * qOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat]
    show decide (s.data.regs.X2.toNat = s.data.regs.X8.toNat) = _
    rw [hx2, hx8]
  by_cases hall : lenOf m0 = 4 * qOf m0
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hall])
    rw [hp.label (j := b13Offset) label_12_at] at hpc'
    exact goto hpc' (from_len hp hpre h0 (by rw [← hall] at hb2; exact hb2) x2)
  · refine goto (pc_fall hpc (by rw [hc]; simp [hall])) ?_
    rw [Nat.add_assoc, b10_next]
    exact from_tail hp hpre h0 hb2 x2 x8 (by unfold qOf at hall ⊢; omega)

/-- Level zero from its entry, the row's length in X2. -/
theorem level0 {st : MachineData} (hb : Body m0 (l0 m0) 0 st) (hx2 : st.regs.X2 = m0.regs.X2) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b5Offset)⟩ := by
  have hl2 : (st.regs.getXReg .X2).toBitVec.toNat = lenOf m0 := congrArg UInt64.toNat hx2
  have hn := pre_len hpre
  refine exec_then (inf hp b5_in_code (by simp [b5])) run_b5 (Env.wf_nil _) (match_nil _)
    fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b5 ▸ b5_keeps
  have hb2 := hb.of_regsS hm2 hk2.1 hk2.2 rfl rfl rfl
  have e2 : s2.data.regs.X2 = st.regs.X2 := reg_kept hm2 (r := .X2) rfl
  have x2 : s2.data.regs.X2.toNat = lenOf m0 := by rw [e2]; exact hl2
  have hc2 : (SBool.cmp .eq .W64 (.reg .X2) (.lit 0)).eval (Env.ofMachine st []) =
      decide (lenOf m0 = 0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, hl2, toNat_ofNat_lt (by decide)]
  by_cases hz : lenOf m0 = 0
  · have hpc' := pc_taken hpc2 (by rw [hc2]; simp [hz])
    rw [hp.label (j := b15Offset) label_14_at] at hpc'
    exact goto hpc' (from_fill hp hpre h0 (by rw [hz]; exact hb2) x2 (by omega))
  refine goto (pc_fall hpc2 (by rw [hc2]; simp [hz])) ?_
  rw [Nat.add_assoc, b5_next]
  refine exec_then (inf hp b6_in_code (by simp [b6])) run_b6 (Env.wf_nil _) (match_nil _)
    fun s3 hm3 hpc3 ↦ ?_
  have hk3 := after_eq run_b6 ▸ b6_keeps
  have hb3 := hb2.of_regsS hm3 hk3.1 hk3.2 rfl rfl rfl
  have x23 : s3.data.regs.X2.toNat = lenOf m0 := by
    rw [show s3.data.regs.X2 = s2.data.regs.X2 from reg_kept hm3 (r := .X2) rfl]; exact x2
  have hl2' : (s2.data.regs.getXReg .X2).toBitVec.toNat = lenOf m0 := x2
  have hc3 : (SBool.cmp .ult .W64 (.reg .X2) (.lit 4)).not.eval (Env.ofMachine s2.data []) =
      decide (4 ≤ lenOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_ult_toNat, hl2', toNat_ofNat_lt (by decide), ← decide_not]
    exact decide_eq_decide.mpr Nat.not_lt
  by_cases hsmall : 4 ≤ lenOf m0
  swap
  · refine goto (pc_fall hpc3 (by rw [hc3]; simp [hsmall])) ?_
    rw [Nat.add_assoc, b6_next]
    refine exec_then (inf hp b7_in_code (by simp [b7])) run_b7 (Env.wf_nil _) (match_nil _)
      fun s4 hm4 hpc4 ↦ ?_
    have hk4 := after_eq run_b7 ▸ b7_keeps
    have hb4 := hb3.of_regsS hm4 hk4.1 hk4.2 rfl rfl rfl
    simp only [PcOk] at hpc4
    rw [hp.label (j := b11Offset) label_10_at] at hpc4
    refine goto hpc4 (from_tail hp hpre h0 (e := 0) hb4 ?_ ?_ (by omega))
    · rw [show s4.data.regs.X2 = s3.data.regs.X2 from reg_kept hm4 (r := .X2) rfl]; exact x23
    · have h : s4.data.regs.X8.toBitVec = BitVec.ofNat 64 0 := hm4.regs .X8 _ rfl
      exact toNat_of_eq h rfl
  have hpc' := pc_taken hpc3 (by rw [hc3]; simp [hsmall])
  rw [hp.label (j := b8Offset) label_7_at] at hpc'
  refine goto hpc' ?_
  refine exec_then (inf hp b8_in_code (by simp [b8])) run_b8 (Env.wf_nil _) (match_nil _)
    fun s4 hm4 hpc4 ↦ ?_
  have hk4 := after_eq run_b8 ▸ b8_keeps
  have hb4 := hb3.of_regsS hm4 hk4.1 hk4.2 rfl rfl rfl
  have hmask : BitVec.ofNat 64 (lenOf m0) &&& BitVec.ofNat 64 124 = BitVec.ofNat 64 (4 * qOf m0) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_mask4 _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by unfold qOf; omega)]
    rfl
  have e23 : s3.data.regs.X2.toBitVec = BitVec.ofNat 64 (lenOf m0) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt (by omega)]; exact x23)
  have hq : (BitVec.ofNat 64 (4 * qOf m0)).toNat = 4 * qOf m0 := toNat_ofNat_lt (by unfold qOf; omega)
  have hL : QdLoop m0 0 s4.data := by
    refine ⟨hb4, ?_, ?_, ?_, ?_, ?_, by unfold qOf; omega⟩
    · rw [show s4.data.regs.X2 = s3.data.regs.X2 from reg_kept hm4 (r := .X2) rfl]; exact x23
    · have h := hm4.regs .X8 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, show s3.data.regs.getXReg .X2 = s3.data.regs.X2 from rfl, e23,
        hmask] at h
      exact toNat_of_eq h hq
    · have h := hm4.regs .X11 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, show s3.data.regs.getXReg .X2 = s3.data.regs.X2 from rfl, e23,
        hmask] at h
      exact toNat_of_eq h hq
    · have h := hm4.regs .X9 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, show s3.data.regs.getXReg .X1 = s3.data.regs.X1 from rfl, hb3.x1] at h
      exact h
    · have h := hm4.regs .X10 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs, show s3.data.regs.getXReg .X3 = s3.data.regs.X3 from rfl, hb3.x3] at h
      exact h
  refine goto hpc4 ?_
  rw [Nat.add_assoc, b8_next]
  exact from_quads hp hpre h0 hL

end

end

end NativeRustcVmArm.Whir.LanesOf
