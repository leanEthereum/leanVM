module

public import NativeRustcX64.SphincsVerify.Parse.LayerGlue
public import NativeRustcX64.SphincsVerify.Parse.OpenTurn

/-!
# The parse, part 3: the first layer (`b5` to `b11`, x86-64)

`b5` `memset`s the paths' scratch (`268`, 500 bytes). `b6` copies layer 0's big-endian counter
(`sigPtr + 3760`, 4 bytes) to `24` and its chain values (`sigPtr + 3764`, 800 bytes) to `1568`, and
`memcpy`s them to `8344`. `b7` copies layer 0's path (`sigPtr + 4564`, 100 bytes) to `168` and
`memcpy`s the chain values on to `16088`; `b8` to `b11` `memcpy` them through `9144`, `14488`, `768`
to `15288`. Result: `LS1` at `b12`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The 17 openings in rustc's layout. -/
def opens (r : Run) : List UInt8 := ((List.range 17).map (obytesB r.sigB)).flatten

/-- What the layers keep initially: `base3` and the 17 openings at `9944`. -/
def L0 (r : Run) : List (Nat × Nat × List UInt8) := base3 r ++ [(9944, 3740, opens r)]

/-- After `b6`: layer 0's counter (big-endian) at `24`. -/
def L0c (r : Run) : List (Nat × Nat × List UInt8) := L0 r ++ [(24, 4, slice r.sigB 3760 4)]

/-- After `b7`: layer 0's path at `168`. -/
def L0p (r : Run) : List (Nat × Nat × List UInt8) := L0c r ++ [(168, 100, slice r.sigB 4564 100)]

/-- After the first layer (`b12`): also its chain values at `15288`. -/
def L1 (r : Run) : List (Nat × Nat × List UInt8) := L0p r ++ [(15288, 800, slice r.sigB 3764 800)]

/-- **At `b12`**: the first layer parsed; R12 `sigPtr`, R13 `0`, RBP `memcpy`, R14 `768`, R15 `16088`,
RBX `14488`. -/
def LS1 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L1 r) ∧ Run.RegIs m .r12 r.sigPtr ∧ Run.RegIs m .r13 0 ∧
    Run.RegIs m .rbp (Labels.label "memcpy").toBitVec ∧ Run.RegIs m .r14 (r.off 768) ∧
    Run.RegIs m .r15 (r.off 16088) ∧ Run.RegIs m .rbx (r.off 14488)

end

public section

/-- Decides the first layer's facts' checks. -/
macro "facts_dec'" : tactic => `(tactic| (
  simp only [L1, L0p, L0c, L0, base3, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc]
  facts_dec))


/-- A slice of the raw signature has its length. -/
theorem sig_len (r : Run) {k n : Nat} (h : k + n ≤ 6772) : (slice r.sigB k n).length = n :=
  length_slice (by rw [r.hsig]; exact h)

variable (r : Run) [Host]

/-- **`b5`**: the scratch zeroed. -/
theorem layer0_b5 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : OS r 17 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b6Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0 r) ∧ Run.RegIs st.data .r12 r.sigPtr ∧ Run.RegIs st.data .r13 0)
      ⟨m, r.pc b5Offset⟩ := by
  obtain ⟨hF, hfa, hop, hbp, -, -, -⟩ := h
  have hL : Facts r m.dmem (L0 r) := by
    rw [L0, facts_append]
    exact ⟨hfa, ⟨by unfold opens; rw [length_openingsB r.hsig le_rfl], hop⟩, trivial⟩
  refine memset_block r hp hpre hc b5_in_code (jn := b6Offset) rfl run_b5 (by native_decide) rfl hF trivial
    (a := 268) (n := 500) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide), fun m₂ hF₂ hS hout hc₁ ↦ ?_⟩
  refine .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout
    (Facts.of_block r rfl hm₁ hL (by facts_dec')) (by facts_dec'),
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans hbp), regIs_saved hS rfl (hm₁.regs .r13 _ rfl)⟩


/-- **`b6`**: the counter at `24`, the chain values at `1568` and `8344`. -/
theorem layer0_b6 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0 r) ∧ Run.RegIs m .r12 r.sigPtr ∧ Run.RegIs m .r13 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b7Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0c r) ∧ BytesAt st.data.dmem (r.off 8344) (slice r.sigB 3764 800) ∧
      Run.RegIs st.data .r12 r.sigPtr ∧ Run.RegIs st.data .r13 0 ∧
      Run.RegIs st.data .rbp (Labels.label "memcpy").toBitVec ∧ Run.RegIs st.data .rbx (r.off 8344))
      ⟨m, r.pc b6Offset⟩ := by
  obtain ⟨hF, hL, hbp, h12⟩ := h
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_block_sig r hp hpre hc b6_in_code (jn := b7Offset) (by native_decide) run_b6 (by native_decide) rfl hF hbp
    trivial (a := 8344) (s := 1568) (n := 800) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hc0 : BytesAt m₁.dmem (r.off 24) (slice r.sigB 3760 4) :=
    copy hm₁ (r := 0) (o := 24) (r' := 4) (o' := 3760) (n := 4) rfl (by native_decide) (by native_decide)
      (sig_len r (by native_decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 3760) (n := 4) (by native_decide))
  have hst : BytesAt m₁.dmem (r.off 1568) (slice r.sigB 3764 800) :=
    copy hm₁ (r := 0) (o := 1568) (r' := 4) (o' := 3764) (n := 800) rfl (by native_decide) (by native_decide) hl
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 3764) (n := 800) (by native_decide))
  have hL₁ : Facts r m₁.dmem (L0c r ++ [(1568, 800, slice r.sigB 3764 800)]) := by
    rw [facts_append]
    refine ⟨?_, ⟨hl, hst⟩, trivial⟩
    rw [L0c, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec'), ⟨sig_len r (by native_decide), hc0⟩, trivial⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec')
  rw [facts_append] at hL₂
  have hB' : BytesAt m₂.dmem (r.off 8344) (slice r.sigB 3764 800) := by
    rwa [← hl, bytesOf_of_bytesAt hst] at hB
  exact .done _ ⟨rfl, hF₂, hL₂.1, hB', regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs])),
    regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans h12), regIs_saved hS rfl (hm₁.regs .rbp _ rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)⟩


/-- The registers every block of the layers keeps: R12 `sigPtr`, R13 `0`, RBP `memcpy`. -/
@[expose] def RB (r : Run) [Labels] (m : MachineData) : Prop :=
  Run.RegIs m .r12 r.sigPtr ∧ Run.RegIs m .r13 0 ∧ Run.RegIs m .rbp (Labels.label "memcpy").toBitVec

omit [Host] in
theorem RB.saved {r : Run} [Labels] {m₁ m₂ : MachineData} (hS : Saved m₁ m₂) (h : RB r m₁) :
    RB r m₂ := ⟨regIs_saved hS rfl h.1, regIs_saved hS rfl h.2.1, regIs_saved hS rfl h.2.2⟩

/-- **`b7`**: the path at `168`, the chain values on to `16088`. -/
theorem layer0_b7 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0c r) ∧ BytesAt m.dmem (r.off 8344) (slice r.sigB 3764 800) ∧
      RB r m ∧ Run.RegIs m .rbx (r.off 8344)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b8Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0p r) ∧ BytesAt st.data.dmem (r.off 16088) (slice r.sigB 3764 800) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 8344) ∧ Run.RegIs st.data .r15 (r.off 16088))
      ⟨m, r.pc b7Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hbx⟩ := h
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_block_sig r hp hpre hc b7_in_code (jn := b8Offset) rfl run_b7 (by native_decide) rfl hF hbp
    ⟨hbx.trans (eval_base r rfl 8344).symm, h15, trivial⟩ (a := 16088) (s := 8344) (n := 800)
    (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hp0 : BytesAt m₁.dmem (r.off 168) (slice r.sigB 4564 100) :=
    copy hm₁ (r := 0) (o := 168) (r' := 4) (o' := 4564) (n := 100) rfl (by native_decide) (by native_decide)
      (sig_len r (by native_decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4564) (n := 100) (by native_decide))
  have hL₁ : Facts r m₁.dmem (L0p r) := by
    rw [L0p, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec'), ⟨sig_len r (by native_decide), hp0⟩, trivial⟩
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 800) (by native_decide) hl.le (by native_decide)
  have hB' : BytesAt m₂.dmem (r.off 16088) (slice r.sigB 3764 800) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  exact .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec'),
    hB', RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩,
    regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans (eval_base r rfl 8344)),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl)⟩


/-- **`b8`**: `memcpy(9144, 16088, 800)`. -/
theorem layer0_b8 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0p r) ∧ BytesAt m.dmem (r.off 16088) (slice r.sigB 3764 800) ∧ RB r m ∧ Run.RegIs m .r15 (r.off 16088)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b9Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0p r) ∧ BytesAt st.data.dmem (r.off 9144) (slice r.sigB 3764 800) ∧ RB r st.data ∧ Run.RegIs st.data .r15 (r.off 16088) ∧ Run.RegIs st.data .r14 (r.off 9144))
      ⟨m, r.pc b8Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13⟩ := h
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b8_in_code (jn := b9Offset) rfl run_b8 (by native_decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 16088).symm, h15, trivial⟩ hL (by facts_dec') (a := 9144) (s := 16088) (n := 800) (by facts_dec') hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩⟩

/-- **`b9`**: `memcpy(14488, 9144, 800)`. -/
theorem layer0_b9 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0p r) ∧ BytesAt m.dmem (r.off 9144) (slice r.sigB 3764 800) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 9144) ∧ Run.RegIs m .r15 (r.off 16088)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b10Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0p r) ∧ BytesAt st.data.dmem (r.off 14488) (slice r.sigB 3764 800) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 9144) ∧ Run.RegIs st.data .r15 (r.off 16088) ∧ Run.RegIs st.data .rbx (r.off 14488))
      ⟨m, r.pc b9Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13⟩ := h
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b9_in_code (jn := b10Offset) rfl run_b9 (by native_decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 9144).symm, h15, trivial⟩ hL (by facts_dec') (a := 14488) (s := 9144) (n := 800) (by facts_dec') hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans hr13), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)⟩⟩

/-- **`b10`**: `memcpy(768, 14488, 800)`. -/
theorem layer0_b10 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0p r) ∧ BytesAt m.dmem (r.off 14488) (slice r.sigB 3764 800) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 14488) ∧ Run.RegIs m .r15 (r.off 16088)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b11Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0p r) ∧ BytesAt st.data.dmem (r.off 768) (slice r.sigB 3764 800) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 14488) ∧ Run.RegIs st.data .r15 (r.off 16088) ∧ Run.RegIs st.data .r14 (r.off 768))
      ⟨m, r.pc b10Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr14, hr13⟩ := h
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b10_in_code (jn := b11Offset) rfl run_b10 (by native_decide) rfl hF
    ⟨hr14.trans (eval_base r rfl 14488).symm, h15, trivial⟩ hL (by facts_dec') (a := 768) (s := 14488) (n := 800) (by facts_dec') hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans hr13), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)⟩⟩

/-- **`b11`**: `memcpy(15288, 768, 800)`. -/
theorem layer0_b11 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0p r) ∧ BytesAt m.dmem (r.off 768) (slice r.sigB 3764 800) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 768) ∧ Run.RegIs m .r15 (r.off 16088) ∧ Run.RegIs m .rbx (r.off 14488)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b12Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0p r) ∧ BytesAt st.data.dmem (r.off 15288) (slice r.sigB 3764 800) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 768) ∧ Run.RegIs st.data .r15 (r.off 16088) ∧ Run.RegIs st.data .rbx (r.off 14488))
      ⟨m, r.pc b11Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hr13, hr14⟩ := h
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b11_in_code (jn := b12Offset) rfl run_b11 (by native_decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 768).symm, h15, trivial⟩ hL (by facts_dec') (a := 15288) (s := 768) (n := 800) (by facts_dec') hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans hr13), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hr14)⟩⟩

/-- **The first layer**: from `OS 17` at `b5` to `LS1` at `b12`. -/
theorem layer0_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : OS r 17 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b12Offset ∧ LS1 r st.data) ⟨m, r.pc b5Offset⟩ := by
  refine Eventually.bind (layer0_b5 r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hbp, h12⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_b6 r hp hpre hc ⟨hF, hL, hbp, h12⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hbp, h12, h15, hbx⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_b7 r hp hpre hc ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hbx⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_b8 r hp hpre hc ⟨hF, hL, hcv, hrb, h13⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h13, hbx⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_b9 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx, h13⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_b10 r hp hpre hc ⟨hF, hL, hcv, hrb, h14, h13⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h14, h13, hbx⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_b11 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx, h13, h14⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact .done _ ⟨rfl, hF, by
    rw [L1, facts_append]
    exact ⟨hL, ⟨sig_len r (by native_decide), hcv⟩, trivial⟩,
    hrb.1, hrb.2.1, hrb.2.2, hbx, h13, h14⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
