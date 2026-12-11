module

public import NativeRustcX64.SphincsVerify.Parse.Layer0

/-!
# The parse, part 4: the second layer (`b12` to `b17`, x86-64)

`b12` copies layer 1's big-endian counter (`sigPtr + 3928`, 4 bytes) to `8` and its chain values
(`sigPtr + 3932`, 648 bytes) to `120`, and `memcpy`s them to `1352`. `b13` copies layer 1's path
(`sigPtr + 4580`, 90 bytes) to `938` and `memcpy`s the chain values on to `7400`; `b14` to `b17`
`memcpy` them through `6752`, `5168`, `8048` to `13020`. Result: `LS2` at `b18`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b12`: layer 1's counter (big-endian) at `8`. -/
def L1c (r : Run) : List (Nat × Nat × List UInt8) := L1 r ++ [(8, 4, slice r.sigB 3928 4)]

/-- After `b13`: layer 1's path at `938`. -/
def L1p (r : Run) : List (Nat × Nat × List UInt8) := L1c r ++ [(938, 90, slice r.sigB 4580 90)]

/-- After the second layer (`b18`): also its chain values at `13020`. -/
def L2 (r : Run) : List (Nat × Nat × List UInt8) := L1p r ++ [(13020, 648, slice r.sigB 3932 648)]

/-- **At `b18`**: the second layer parsed; RBX `8048`, R13 `5168`, R14 `6752`. -/
def LS2 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L2 r) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 8048) ∧
    Run.RegIs m .r13 (r.off 5168) ∧ Run.RegIs m .r14 (r.off 6752)

end

public section

/-- Decides the second layer's facts' checks. -/
macro "facts_dec2" : tactic => `(tactic| (
  simp only [L2, L1p, L1c, L1, L0p, L0c, L0, base3, List.cons_append, List.nil_append,
    List.singleton_append, List.append_assoc]
  facts_dec))

variable (r : Run) [Host]

/-- **`b12`**: the counter at `8`, the chain values at `120` and `1352`. -/
theorem layer1_b12 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1 r) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 8048) ∧
      Run.RegIs m .r13 (r.off 7400)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b13Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1c r) ∧ BytesAt st.data.dmem (r.off 1352) (slice r.sigB 3932 648) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 8048) ∧ Run.RegIs st.data .r13 (r.off 7400) ∧
      Run.RegIs st.data .r14 (r.off 1352)) ⟨m, r.pc b12Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hrbx, hr13⟩ := h
  have hl : (slice r.sigB 3932 648).length = 648 := sig_len r (by decide)
  refine memcpy_block_sig r hp hpre hc b12_in_code (jn := b13Offset) (by decide +kernel) run_b12
    (by decide +kernel) rfl hF hbp ⟨h15, trivial⟩ (a := 1352) (s := 120) (n := 648) (by decide)
    (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hc1 : BytesAt m₁.dmem (r.off 8) (slice r.sigB 3928 4) :=
    copy hm₁ (r := 0) (o := 8) (r' := 4) (o' := 3928) (n := 4) rfl (by decide) (by decide)
      (sig_len r (by decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 3928) (n := 4) (by decide))
  have hst : BytesAt m₁.dmem (r.off 120) (slice r.sigB 3932 648) :=
    copy hm₁ (r := 0) (o := 120) (r' := 4) (o' := 3932) (n := 648) rfl (by decide) (by decide +kernel) hl
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 3932) (n := 648) (by decide))
  have hL₁ : Facts r m₁.dmem (L1c r ++ [(120, 648, slice r.sigB 3932 648)]) := by
    rw [facts_append]
    refine ⟨?_, ⟨hl, hst⟩, trivial⟩
    rw [L1c, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec2), ⟨sig_len r (by decide), hc1⟩, trivial⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec2)
  rw [facts_append] at hL₂
  have hB' : BytesAt m₂.dmem (r.off 1352) (slice r.sigB 3932 648) := by
    rwa [← hl, bytesOf_of_bytesAt hst] at hB
  exact .done _ ⟨rfl, hF₂, hL₂.1, hB',
    RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx),
    regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans hr13),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩

/-- **`b13`**: the path at `938`, the chain values on to `7400`. -/
theorem layer1_b13 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1c r) ∧ BytesAt m.dmem (r.off 1352) (slice r.sigB 3932 648) ∧
      RB r m ∧ Run.RegIs m .rbx (r.off 8048) ∧ Run.RegIs m .r13 (r.off 7400) ∧
      Run.RegIs m .r14 (r.off 1352)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b14Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 7400) (slice r.sigB 3932 648) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 8048) ∧ Run.RegIs st.data .r13 (r.off 7400) ∧
      Run.RegIs st.data .r14 (r.off 1352)) ⟨m, r.pc b13Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 3932 648).length = 648 := sig_len r (by decide)
  refine memcpy_block_sig r hp hpre hc b13_in_code (jn := b14Offset) rfl run_b13 (by decide) rfl hF hbp
    ⟨hr13.trans (eval_base r rfl 7400).symm, hr14.trans (eval_base r rfl 1352).symm, h15, trivial⟩
    (a := 7400) (s := 1352) (n := 648) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hp1 : BytesAt m₁.dmem (r.off 938) (slice r.sigB 4580 90) :=
    copy hm₁ (r := 0) (o := 938) (r' := 4) (o' := 4580) (n := 90) rfl (by decide) (by decide +kernel)
      (sig_len r (by decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4580) (n := 90) (by decide))
  have hL₁ : Facts r m₁.dmem (L1p r) := by
    rw [L1p, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec2), ⟨sig_len r (by decide), hp1⟩, trivial⟩
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 648) (by decide) hl.le (by decide)
  have hB' : BytesAt m₂.dmem (r.off 7400) (slice r.sigB 3932 648) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  exact .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec2),
    hB', RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩

/-- **`b14`**: `memcpy(6752, 7400, 648)`. -/
theorem layer1_b14 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 7400) (slice r.sigB 3932 648) ∧ RB r m ∧ Run.RegIs m .r13 (r.off 7400) ∧ Run.RegIs m .rbx (r.off 8048)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b15Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 6752) (slice r.sigB 3932 648) ∧ RB r st.data ∧ Run.RegIs st.data .r13 (r.off 7400) ∧ Run.RegIs st.data .rbx (r.off 8048) ∧ Run.RegIs st.data .r14 (r.off 6752))
      ⟨m, r.pc b14Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hrbx⟩ := h
  have hl : (slice r.sigB 3932 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b14_in_code (jn := b15Offset) rfl run_b14 (by decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 7400).symm, h15, trivial⟩ hL (by facts_dec2) (a := 6752) (s := 7400) (n := 648) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩⟩

/-- **`b15`**: `memcpy(5168, 6752, 648)`. -/
theorem layer1_b15 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 6752) (slice r.sigB 3932 648) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 6752) ∧ Run.RegIs m .rbx (r.off 8048)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b16Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 5168) (slice r.sigB 3932 648) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 6752) ∧ Run.RegIs st.data .rbx (r.off 8048) ∧ Run.RegIs st.data .r13 (r.off 5168))
      ⟨m, r.pc b15Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr14, hrbx⟩ := h
  have hl : (slice r.sigB 3932 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b15_in_code (jn := b16Offset) rfl run_b15 (by decide) rfl hF
    ⟨hr14.trans (eval_base r rfl 6752).symm, h15, trivial⟩ hL (by facts_dec2) (a := 5168) (s := 6752) (n := 648) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl)⟩⟩

/-- **`b16`**: `memcpy(8048, 5168, 648)`. -/
theorem layer1_b16 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 5168) (slice r.sigB 3932 648) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 8048) ∧ Run.RegIs m .r13 (r.off 5168) ∧ Run.RegIs m .r14 (r.off 6752)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b17Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 8048) (slice r.sigB 3932 648) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 8048) ∧ Run.RegIs st.data .r13 (r.off 5168) ∧ Run.RegIs st.data .r14 (r.off 6752))
      ⟨m, r.pc b16Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 3932 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b16_in_code (jn := b17Offset) rfl run_b16 (by decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 8048).symm, hr13.trans (eval_base r rfl 5168).symm, h15, trivial⟩ hL (by facts_dec2) (a := 8048) (s := 5168) (n := 648) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hr14)⟩⟩

/-- **`b17`**: `memcpy(13020, 8048, 648)`. -/
theorem layer1_b17 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 8048) (slice r.sigB 3932 648) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 8048) ∧ Run.RegIs m .r13 (r.off 5168) ∧ Run.RegIs m .r14 (r.off 6752)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b18Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 13020) (slice r.sigB 3932 648) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 8048) ∧ Run.RegIs st.data .r13 (r.off 5168) ∧ Run.RegIs st.data .r14 (r.off 6752))
      ⟨m, r.pc b17Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 3932 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b17_in_code (jn := b18Offset) rfl run_b17 (by decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 8048).symm, h15, trivial⟩ hL (by facts_dec2) (a := 13020) (s := 8048) (n := 648) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans hr13), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hr14)⟩⟩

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
    exact ⟨hL, ⟨sig_len r (by decide), hcv⟩, trivial⟩, hrb, hbx, h13, h14⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
