module

public import NativeRustcX64.SphincsVerify.Parse.Layer0

/-!
# The parse, part 4: the second layer (`b12` to `b17`, x86-64)

`b12` copies layer 1's big-endian counter (`sigPtr + 4664`, 4 bytes) to `8` and its chain values
(`sigPtr + 4668`, 800 bytes) to `2392`, and `memcpy`s them to `792`. `b13` copies layer 1's path
(`sigPtr + 5468`, 100 bytes) to `292` and `memcpy`s the chain values on to `1592`; `b14` to `b17`
`memcpy` them through `14856`, `15656`, `16456` to `14056`. Result: `LS2` at `b18`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b12`: layer 1's counter (big-endian) at `8`. -/
def L1c (r : Run) : List (Nat × Nat × List UInt8) := L1 r ++ [(8, 4, slice r.sigB 4664 4)]

/-- After `b13`: layer 1's path at `292`. -/
def L1p (r : Run) : List (Nat × Nat × List UInt8) := L1c r ++ [(292, 100, slice r.sigB 5468 100)]

/-- After the second layer (`b18`): also its chain values at `14056`. -/
def L2 (r : Run) : List (Nat × Nat × List UInt8) := L1p r ++ [(14056, 800, slice r.sigB 4668 800)]

/-- **At `b18`**: the second layer parsed; RBX `16456`, R13 `15656`, R14 `14856`. -/
def LS2 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L2 r) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 16456) ∧
    Run.RegIs m .r13 (r.off 15656) ∧ Run.RegIs m .r14 (r.off 14856)

end

public section

/-- Decides the second layer's facts' checks. -/
macro "facts_dec2" : tactic => `(tactic| (
  simp only [L2, L1p, L1c, L1, L0p, L0c, L0, base3, List.cons_append, List.nil_append,
    List.singleton_append, List.append_assoc]
  facts_dec))

variable (r : Run) [Host]

/-- **`b12`**: the counter at `8`, the chain values at `2392` and `792`. -/
theorem layer1_b12 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1 r) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 16456) ∧
      Run.RegIs m .r13 (r.off 1592)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b13Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1c r) ∧ BytesAt st.data.dmem (r.off 792) (slice r.sigB 4668 800) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 16456) ∧ Run.RegIs st.data .r13 (r.off 1592) ∧
      Run.RegIs st.data .r14 (r.off 792)) ⟨m, r.pc b12Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hrbx, hr13⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by decide)
  refine memcpy_block_sig r hp hpre hc b12_in_code (jn := b13Offset) (by decide +kernel) run_b12
    (by decide +kernel) rfl hF hbp ⟨h15, trivial⟩ (a := 792) (s := 2392) (n := 800) (by decide)
    (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hc1 : BytesAt m₁.dmem (r.off 8) (slice r.sigB 4664 4) :=
    copy hm₁ (r := 0) (o := 8) (r' := 4) (o' := 4664) (n := 4) rfl (by decide) (by decide)
      (sig_len r (by decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4664) (n := 4) (by decide))
  have hst : BytesAt m₁.dmem (r.off 2392) (slice r.sigB 4668 800) :=
    copy hm₁ (r := 0) (o := 2392) (r' := 4) (o' := 4668) (n := 800) rfl (by decide) (by decide +kernel) hl
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4668) (n := 800) (by decide))
  have hL₁ : Facts r m₁.dmem (L1c r ++ [(2392, 800, slice r.sigB 4668 800)]) := by
    rw [facts_append]
    refine ⟨?_, ⟨hl, hst⟩, trivial⟩
    rw [L1c, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec2), ⟨sig_len r (by decide), hc1⟩, trivial⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec2)
  rw [facts_append] at hL₂
  have hB' : BytesAt m₂.dmem (r.off 792) (slice r.sigB 4668 800) := by
    rwa [← hl, bytesOf_of_bytesAt hst] at hB
  exact .done _ ⟨rfl, hF₂, hL₂.1, hB',
    RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .rbp _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx),
    regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans hr13),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩

/-- **`b13`**: the path at `292`, the chain values on to `1592`. -/
theorem layer1_b13 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1c r) ∧ BytesAt m.dmem (r.off 792) (slice r.sigB 4668 800) ∧
      RB r m ∧ Run.RegIs m .rbx (r.off 16456) ∧ Run.RegIs m .r13 (r.off 1592) ∧
      Run.RegIs m .r14 (r.off 792)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b14Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 1592) (slice r.sigB 4668 800) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 16456) ∧ Run.RegIs st.data .r13 (r.off 1592) ∧
      Run.RegIs st.data .r14 (r.off 792)) ⟨m, r.pc b13Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by decide)
  refine memcpy_block_sig r hp hpre hc b13_in_code (jn := b14Offset) rfl run_b13 (by decide) rfl hF hbp
    ⟨hr13.trans (eval_base r rfl 1592).symm, hr14.trans (eval_base r rfl 792).symm, h15, trivial⟩
    (a := 1592) (s := 792) (n := 800) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hp1 : BytesAt m₁.dmem (r.off 292) (slice r.sigB 5468 100) :=
    copy hm₁ (r := 0) (o := 292) (r' := 4) (o' := 5468) (n := 100) rfl (by decide) (by decide +kernel)
      (sig_len r (by decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 5468) (n := 100) (by decide))
  have hL₁ : Facts r m₁.dmem (L1p r) := by
    rw [L1p, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec2), ⟨sig_len r (by decide), hp1⟩, trivial⟩
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 800) (by decide) hl.le (by decide)
  have hB' : BytesAt m₂.dmem (r.off 1592) (slice r.sigB 4668 800) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  exact .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec2),
    hB', RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .rbp _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩

/-- **`b14`**: `memcpy(14856, 1592, 800)`. -/
theorem layer1_b14 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 1592) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .r13 (r.off 1592) ∧ Run.RegIs m .rbx (r.off 16456)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b15Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 14856) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .r13 (r.off 1592) ∧ Run.RegIs st.data .rbx (r.off 16456) ∧ Run.RegIs st.data .r14 (r.off 14856))
      ⟨m, r.pc b14Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hrbx⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b14_in_code (jn := b15Offset) rfl run_b14 (by decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 1592).symm, h15, trivial⟩ hL (by facts_dec2) (a := 14856) (s := 1592) (n := 800) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .rbp _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩⟩

/-- **`b15`**: `memcpy(15656, 14856, 800)`. -/
theorem layer1_b15 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 14856) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 14856) ∧ Run.RegIs m .rbx (r.off 16456)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b16Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 15656) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 14856) ∧ Run.RegIs st.data .rbx (r.off 16456) ∧ Run.RegIs st.data .r13 (r.off 15656))
      ⟨m, r.pc b15Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr14, hrbx⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b15_in_code (jn := b16Offset) rfl run_b15 (by decide) rfl hF
    ⟨hr14.trans (eval_base r rfl 14856).symm, h15, trivial⟩ hL (by facts_dec2) (a := 15656) (s := 14856) (n := 800) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .rbp _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl)⟩⟩

/-- **`b16`**: `memcpy(16456, 15656, 800)`. -/
theorem layer1_b16 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 15656) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 16456) ∧ Run.RegIs m .r13 (r.off 15656) ∧ Run.RegIs m .r14 (r.off 14856)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b17Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 16456) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 16456) ∧ Run.RegIs st.data .r13 (r.off 15656) ∧ Run.RegIs st.data .r14 (r.off 14856))
      ⟨m, r.pc b16Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b16_in_code (jn := b17Offset) rfl run_b16 (by decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 16456).symm, hr13.trans (eval_base r rfl 15656).symm, h15, trivial⟩ hL (by facts_dec2) (a := 16456) (s := 15656) (n := 800) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .rbp _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hr14)⟩⟩

/-- **`b17`**: `memcpy(14056, 16456, 800)`. -/
theorem layer1_b17 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1p r) ∧ BytesAt m.dmem (r.off 16456) (slice r.sigB 4668 800) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 16456) ∧ Run.RegIs m .r13 (r.off 15656) ∧ Run.RegIs m .r14 (r.off 14856)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b18Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1p r) ∧ BytesAt st.data.dmem (r.off 14056) (slice r.sigB 4668 800) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 16456) ∧ Run.RegIs st.data .r13 (r.off 15656) ∧ Run.RegIs st.data .r14 (r.off 14856))
      ⟨m, r.pc b17Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b17_in_code (jn := b18Offset) rfl run_b17 (by decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 16456).symm, h15, trivial⟩ hL (by facts_dec2) (a := 14056) (s := 16456) (n := 800) (by facts_dec2) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .rbp _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans hr13), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hr14)⟩⟩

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
