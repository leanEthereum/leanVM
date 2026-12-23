module

public import NativeRustcX64.SphincsVerify.Parse.Layer0

/-!
# The parse, part 4: the second layer (`b12` to `b17`, x86-64)

`b12` copies layer 1's big-endian counter (`sigPtr + 4664`, 4 bytes) to `8` and its chain values
(`sigPtr + 4668`, 800 bytes) to `1568`, and `memcpy`s them to `8344`. `b13` copies layer 1's path
(`sigPtr + 5468`, 100 bytes) to `268` and `memcpy`s the chain values on to `16088`; `b14` to `b17`
`memcpy` them through `9144`, `14488`, `768` to `13688`. Result: `LS2` at `b18`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b12`: layer 1's counter (big-endian) at `8`. -/
def L1c (r : Run) : List (Nat × Nat × List UInt8) := L1 r ++ [(8, 4, slice r.sigB 4664 4)]

/-- After `b13`: layer 1's path at `268`. -/
def L1p (r : Run) : List (Nat × Nat × List UInt8) := L1c r ++ [(268, 100, slice r.sigB 5468 100)]

/-- After the second layer (`b18`): also its chain values at `13688`. -/
def L2 (r : Run) : List (Nat × Nat × List UInt8) := L1p r ++ [(13688, 800, slice r.sigB 4668 800)]

/-- **At `b18`**: the second layer parsed; R14 `768`, R15 `14488`, RBX `9144`. -/
def LS2 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L2 r) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 768) ∧
    Run.RegIs m .r15 (r.off 14488) ∧ Run.RegIs m .rbx (r.off 9144)

end

public section

/-- Decides the second layer's facts' checks. -/
macro "facts_dec2" : tactic => `(tactic| (
  simp only [L2, L1p, L1c, L1, L0p, L0c, L0, base3, List.cons_append, List.nil_append,
    List.singleton_append, List.append_assoc]
  facts_dec))

variable (r : Run) [Host]

/-- **`b12`**: the counter at `8`, the chain values at `1568` and `8344`. -/
theorem layer1_b12 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1 r) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 768) ∧
      Run.RegIs m .r15 (r.off 16088)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b13Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1c r) ∧ BytesAt st.data.dmem (r.off 8344) (slice r.sigB 4668 800) ∧
      RB r st.data ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .r15 (r.off 16088) ∧
      Run.RegIs st.data .rbx (r.off 8344)) ⟨m, r.pc b12Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hrbx, hr13⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_block_sig r hp hpre hc b12_in_code (jn := b13Offset) (by native_decide) run_b12
    (by native_decide) rfl hF hbp ⟨h15, trivial⟩ (a := 8344) (s := 1568) (n := 800) (by native_decide)
    (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hc1 : BytesAt m₁.dmem (r.off 8) (slice r.sigB 4664 4) :=
    copy hm₁ (r := 0) (o := 8) (r' := 4) (o' := 4664) (n := 4) rfl (by native_decide) (by native_decide)
      (sig_len r (by native_decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4664) (n := 4) (by native_decide))
  have hst : BytesAt m₁.dmem (r.off 1568) (slice r.sigB 4668 800) :=
    copy hm₁ (r := 0) (o := 1568) (r' := 4) (o' := 4668) (n := 800) rfl (by native_decide) (by native_decide) hl
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4668) (n := 800) (by native_decide))
  have hL₁ : Facts r m₁.dmem (L1c r ++ [(1568, 800, slice r.sigB 4668 800)]) := by
    rw [facts_append]
    refine ⟨?_, ⟨hl, hst⟩, trivial⟩
    rw [L1c, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec2), ⟨sig_len r (by native_decide), hc1⟩, trivial⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec2)
  rw [facts_append] at hL₂
  have hB' : BytesAt m₂.dmem (r.off 8344) (slice r.sigB 4668 800) := by
    rwa [← hl, bytesOf_of_bytesAt hst] at hB
  exact .done _ ⟨rfl, hF₂, hL₂.1, hB',
    RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hrbx),
    regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans hr13),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)⟩

/-- **`b13`**: the path at `268`, the chain values on to `16088`. -/
theorem layer1_b13 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1c r) ∧ BytesAt m.dmem (r.off 8344) (slice r.sigB 4668 800) ∧
      RB r m ∧ Run.RegIs m .r14 (r.off 768) ∧ Run.RegIs m .r15 (r.off 16088) ∧
      Run.RegIs m .rbx (r.off 8344)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b14Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 16088) (slice r.sigB 4668 800) ∧
      RB r st.data ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .r15 (r.off 16088) ∧
      Run.RegIs st.data .rbx (r.off 8344)) ⟨m, r.pc b13Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_block_sig r hp hpre hc b13_in_code (jn := b14Offset) rfl run_b13 (by native_decide) rfl hF hbp
    ⟨hr13.trans (eval_base r rfl 16088).symm, hr14.trans (eval_base r rfl 8344).symm, h15, trivial⟩
    (a := 16088) (s := 8344) (n := 800) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hp1 : BytesAt m₁.dmem (r.off 268) (slice r.sigB 5468 100) :=
    copy hm₁ (r := 0) (o := 268) (r' := 4) (o' := 5468) (n := 100) rfl (by native_decide) (by native_decide)
      (sig_len r (by native_decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 5468) (n := 100) (by native_decide))
  have hL₁ : Facts r m₁.dmem (L1p r) := by
    rw [L1p, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec2), ⟨sig_len r (by native_decide), hp1⟩, trivial⟩
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 800) (by native_decide) hl.le (by native_decide)
  have hB' : BytesAt m₂.dmem (r.off 16088) (slice r.sigB 4668 800) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  exact .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec2),
    hB', RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hrbx),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)⟩

/-- **`b14`**: `memcpy(9144, 16088, 800)`. -/
theorem layer1_b14 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 16088) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .r15 (r.off 16088) ∧ Run.RegIs m .r14 (r.off 768)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b15Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 9144) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .r15 (r.off 16088) ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .rbx (r.off 9144))
      ⟨m, r.pc b14Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hrbx⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b14_in_code (jn := b15Offset) rfl run_b14 (by native_decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 16088).symm, h15, trivial⟩ hL (by facts_dec2) (a := 9144) (s := 16088) (n := 800) (by facts_dec2) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hrbx), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)⟩⟩

/-- **`b15`**: `memcpy(14488, 9144, 800)`. -/
theorem layer1_b15 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 9144) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 9144) ∧ Run.RegIs m .r14 (r.off 768)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b16Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 14488) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 9144) ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .r15 (r.off 14488))
      ⟨m, r.pc b15Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr14, hrbx⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b15_in_code (jn := b16Offset) rfl run_b15 (by native_decide) rfl hF
    ⟨hr14.trans (eval_base r rfl 9144).symm, h15, trivial⟩ hL (by facts_dec2) (a := 14488) (s := 9144) (n := 800) (by facts_dec2) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hrbx), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl)⟩⟩

/-- **`b16`**: `memcpy(768, 14488, 800)`. -/
theorem layer1_b16 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 14488) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 768) ∧ Run.RegIs m .r15 (r.off 14488) ∧ Run.RegIs m .rbx (r.off 9144)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b17Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 768) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .r15 (r.off 14488) ∧ Run.RegIs st.data .rbx (r.off 9144))
      ⟨m, r.pc b16Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b16_in_code (jn := b17Offset) rfl run_b16 (by native_decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 768).symm, hr13.trans (eval_base r rfl 14488).symm, h15, trivial⟩ hL (by facts_dec2) (a := 768) (s := 14488) (n := 800) (by facts_dec2) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hr14)⟩⟩

/-- **`b17`**: `memcpy(13688, 768, 800)`. -/
theorem layer1_b17 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 768) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 768) ∧ Run.RegIs m .r15 (r.off 14488) ∧ Run.RegIs m .rbx (r.off 9144)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b18Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 13688) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .r15 (r.off 14488) ∧ Run.RegIs st.data .rbx (r.off 9144))
      ⟨m, r.pc b17Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b17_in_code (jn := b18Offset) rfl run_b17 (by native_decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 768).symm, h15, trivial⟩ hL (by facts_dec2) (a := 13688) (s := 768) (n := 800) (by facts_dec2) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans hr13), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hr14)⟩⟩

/-- **The second layer**: from `LS1` at `b12` to `LS2` at `b18`. -/
theorem layer1_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS1 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b18Offset ∧ LS2 r st.data) ⟨m, r.pc b12Offset⟩ := by
  obtain ⟨hF, hL, hbp, h12, h15, hbx, h13, -⟩ := h
  refine Eventually.bind (layer1_b12 r hp hpre hc ⟨hF, hL, ⟨hbp, h12, h15⟩, hbx, h13⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_b13 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx, h13, h14⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_b14 r hp hpre hc ⟨hF, hL, hcv, hrb, h13, hbx⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h13, hbx, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_b15 r hp hpre hc ⟨hF, hL, hcv, hrb, h14, hbx⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h14, hbx, h13⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_b16 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx, h13, h14⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_b17 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx, h13, h14⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact .done _ ⟨rfl, hF, by
    rw [L2, facts_append]
    exact ⟨hL, ⟨sig_len r (by native_decide), hcv⟩, trivial⟩, hrb, hbx, h13, h14⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
