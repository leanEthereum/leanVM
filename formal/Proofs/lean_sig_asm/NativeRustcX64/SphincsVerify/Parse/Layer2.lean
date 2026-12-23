module

public import NativeRustcX64.SphincsVerify.Parse.Layer1

/-!
# The parse, part 5: the third layer (`b18` to `b22`, x86-64)

`b18` copies layer 2's big-endian counter (`sigPtr + 5568`, 4 bytes) to `16` and its chain values
(`sigPtr + 5572`, 800 bytes) to `1568`, and `memcpy`s them to `8344`. `b19` copies layer 2's path
(`sigPtr + 6372`, 400 bytes) to `368`, byte-swaps layer 1's and layer 2's counters in place
(`8`, `16`) and layer 0's (`24`) into EBX, and `memcpy`s the chain values on to `16088`; `b20` to
`b22` `memcpy` them through `9144`, `14488` to `768`. Result: `LS3` at `b23`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b18`: layer 2's counter (big-endian) at `16`. -/
def L2c (r : Run) : List (Nat × Nat × List UInt8) := L2 r ++ [(16, 4, slice r.sigB 5568 4)]

/-- What `b19` keeps: the facts but the counters at `8` and `16`. -/
def Lk (r : Run) : List (Nat × Nat × List UInt8) :=
  base3 r ++ [(9944, 3740, opens r), (24, 4, slice r.sigB 3760 4), (168, 100, slice r.sigB 4564 100),
    (15288, 800, slice r.sigB 3764 800), (268, 100, slice r.sigB 5468 100),
    (13688, 800, slice r.sigB 4668 800)]

/-- After `b19`: layer 2's path at `368`, layers 1's and 2's counters little-endian at `8`, `16`. -/
def L3a (r : Run) : List (Nat × Nat × List UInt8) :=
  Lk r ++ [(368, 400, slice r.sigB 6372 400), (8, 4, (slice r.sigB 4664 4).reverse),
    (16, 4, (slice r.sigB 5568 4).reverse)]

/-- After the third layer (`b23`): also its chain values at `768`. -/
def L3 (r : Run) : List (Nat × Nat × List UInt8) := L3a r ++ [(768, 800, slice r.sigB 5572 800)]

/-- **At `b23`**: three layers parsed; EBX layer 0's counter little-endian. -/
def LS3 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L3 r) ∧ RB r m ∧ Low4 (reg m .rbx) (slice r.sigB 3760 4).reverse

end

public section

/-- Decides the third layer's facts' checks. -/
macro "facts_dec3" : tactic => `(tactic| (
  simp only [L3, L3a, Lk, L2c, L2, L1p, L1c, L1, L0p, L0c, L0, base3, List.cons_append,
    List.nil_append, List.singleton_append, List.append_assoc]
  facts_dec))

theorem l2c_split (r : Run) [Labels] {d : DataMem} (h : Facts r d (L2c r)) :
    Facts r d (Lk r) ∧ BytesAt d (r.off 8) (slice r.sigB 4664 4) ∧
      BytesAt d (r.off 16) (slice r.sigB 5568 4) := by
  simp only [L2c, L2, L1p, L1c, L1, L0p, L0c, L0, Lk, base3, List.cons_append, List.nil_append,
    Facts] at h ⊢
  grind

variable (r : Run) [Host]

/-- **`b18`**: the counter at `16`, the chain values at `1568` and `8344`. -/
theorem layer2_b18 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b19Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L2c r) ∧ BytesAt st.data.dmem (r.off 8344) (slice r.sigB 5572 800) ∧
      RB r st.data) ⟨m, r.pc b18Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, -, -, -⟩ := h
  have hl : (slice r.sigB 5572 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_block_sig r hp hpre hc b18_in_code (jn := b19Offset) (by native_decide) run_b18
    (by native_decide) rfl hF hbp ⟨h15, trivial⟩ (a := 8344) (s := 1568) (n := 800) (by native_decide)
    (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hc2 : BytesAt m₁.dmem (r.off 16) (slice r.sigB 5568 4) :=
    copy hm₁ (r := 0) (o := 16) (r' := 4) (o' := 5568) (n := 4) rfl (by native_decide) (by native_decide)
      (sig_len r (by native_decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 5568) (n := 4) (by native_decide))
  have hst : BytesAt m₁.dmem (r.off 1568) (slice r.sigB 5572 800) :=
    copy hm₁ (r := 0) (o := 1568) (r' := 4) (o' := 5572) (n := 800) rfl (by native_decide) (by native_decide) hl
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 5572) (n := 800) (by native_decide))
  have hL₁ : Facts r m₁.dmem (L2c r ++ [(1568, 800, slice r.sigB 5572 800)]) := by
    rw [facts_append]
    refine ⟨?_, ⟨hl, hst⟩, trivial⟩
    rw [L2c, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec3), ⟨sig_len r (by native_decide), hc2⟩, trivial⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec3)
  rw [facts_append] at hL₂
  have hB' : BytesAt m₂.dmem (r.off 8344) (slice r.sigB 5572 800) := by
    rwa [← hl, bytesOf_of_bytesAt hst] at hB
  exact .done _ ⟨rfl, hF₂, hL₂.1, hB',
    RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩⟩

/-- **`b19`**: the path at `368`, the counters byte-swapped, the chain values on to `16088`. -/
theorem layer2_b19 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L2c r) ∧ BytesAt m.dmem (r.off 8344) (slice r.sigB 5572 800) ∧
      RB r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b20Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 16088) (slice r.sigB 5572 800) ∧
      RB r st.data ∧ Run.RegIs st.data .r15 (r.off 16088) ∧
      Low4 (reg st.data .rbx) (slice r.sigB 3760 4).reverse) ⟨m, r.pc b19Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩⟩ := h
  have hl : (slice r.sigB 5572 800).length = 800 := sig_len r (by native_decide)
  have hl4 : ∀ k, k + 4 ≤ 6772 → (slice r.sigB k 4).length = 4 := fun k hk ↦
    length_slice (by rw [r.hsig]; exact hk)
  obtain ⟨hLk, hm8, hm16⟩ := l2c_split r hL
  have hm24 : BytesAt m.dmem (r.off 24) (slice r.sigB 3760 4) :=
    hLk.get (o := 24) (n := 4) (by simp [Lk])
  refine memcpy_block_sig r hp hpre hc b19_in_code (jn := b20Offset) (by native_decide) run_b19
    (by native_decide) rfl hF hbp ⟨h15, trivial⟩
    (a := 16088) (s := 8344) (n := 800) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hp2 : BytesAt m₁.dmem (r.off 368) (slice r.sigB 6372 400) :=
    copy hm₁ (r := 0) (o := 368) (r' := 4) (o' := 6372) (n := 400) rfl (by native_decide)
      (by native_decide) (sig_len r (by native_decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 6372) (n := 400) (by native_decide))
  have hc1 : BytesAt m₁.dmem (r.off 8) (slice r.sigB 4664 4).reverse :=
    bytesAt_low hm₁ (r := 0) (o := 8) (sz := 16944)
      (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 8 4))) rfl (by native_decide) (by native_decide)
      (((Low4.load (hl4 4664 (by native_decide)) hm8).bswap).trunc)
  have hc2 : BytesAt m₁.dmem (r.off 16) (slice r.sigB 5568 4).reverse :=
    bytesAt_low hm₁ (r := 0) (o := 16) (sz := 16944)
      (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 16 4))) rfl (by native_decide) (by native_decide)
      (((Low4.load (hl4 5568 (by native_decide)) hm16).bswap).trunc)
  have hlow : Low4 (reg m₁ .rbx) (slice r.sigB 3760 4).reverse :=
    ((Low4.load (hl4 3760 (by native_decide)) hm24).bswap).of_eq
      (hm₁.regs .rbx _ rfl)
  have hL₁ : Facts r m₁.dmem (L3a r) := by
    rw [L3a, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hLk (by facts_dec3), ⟨sig_len r (by native_decide), hp2⟩,
      ⟨by rw [List.length_reverse]; exact hl4 _ (by native_decide), hc1⟩,
      ⟨by rw [List.length_reverse]; exact hl4 _ (by native_decide), hc2⟩, trivial⟩
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 800) (by native_decide) hl.le (by native_decide)
  have hB' : BytesAt m₂.dmem (r.off 16088) (slice r.sigB 5572 800) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  exact .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec3),
    hB', RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩,
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl),
    low4_saved hS rfl hlow⟩

/-- **`b20`**: `memcpy(9144, 16088, 800)`. -/
theorem layer2_b20 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3a r) ∧ BytesAt m.dmem (r.off 16088) (slice r.sigB 5572 800) ∧ RB r m ∧ Run.RegIs m .r15 (r.off 16088) ∧ Low4 (reg m .rbx) ((slice r.sigB 3760 4).reverse)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b21Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 9144) (slice r.sigB 5572 800) ∧ RB r st.data ∧ Run.RegIs st.data .r15 (r.off 16088) ∧ Run.RegIs st.data .r14 (r.off 9144) ∧ Low4 (reg st.data .rbx) ((slice r.sigB 3760 4).reverse))
      ⟨m, r.pc b20Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hlow⟩ := h
  have hl : (slice r.sigB 5572 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b20_in_code (jn := b21Offset) rfl run_b20 (by native_decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 16088).symm, h15, trivial⟩ hL (by facts_dec3) (a := 9144) (s := 16088) (n := 800) (by facts_dec3) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), low4_saved hS rfl (hlow.of_eq (hm₁.regs .rbx _ rfl))⟩⟩

/-- **`b21`**: `memcpy(14488, 9144, 800)`. -/
theorem layer2_b21 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3a r) ∧ BytesAt m.dmem (r.off 9144) (slice r.sigB 5572 800) ∧ RB r m ∧ Run.RegIs m .r14 (r.off 9144) ∧ Low4 (reg m .rbx) ((slice r.sigB 3760 4).reverse)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b22Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 14488) (slice r.sigB 5572 800) ∧ RB r st.data ∧ Run.RegIs st.data .r14 (r.off 9144) ∧ Run.RegIs st.data .r15 (r.off 14488) ∧ Low4 (reg st.data .rbx) ((slice r.sigB 3760 4).reverse))
      ⟨m, r.pc b21Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hlow⟩ := h
  have hl : (slice r.sigB 5572 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b21_in_code (jn := b22Offset) rfl run_b21 (by native_decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 9144).symm, h15, trivial⟩ hL (by facts_dec3) (a := 14488) (s := 9144) (n := 800) (by facts_dec3) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl), low4_saved hS rfl (hlow.of_eq (hm₁.regs .rbx _ rfl))⟩⟩

/-- **`b22`**: `memcpy(768, 14488, 800)`. -/
theorem layer2_b22 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3a r) ∧ BytesAt m.dmem (r.off 14488) (slice r.sigB 5572 800) ∧ RB r m ∧ Run.RegIs m .r15 (r.off 14488) ∧ Run.RegIs m .r14 (r.off 9144) ∧ Low4 (reg m .rbx) ((slice r.sigB 3760 4).reverse)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b23Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 768) (slice r.sigB 5572 800) ∧ RB r st.data ∧ Run.RegIs st.data .r15 (r.off 14488) ∧ Run.RegIs st.data .r14 (r.off 9144) ∧ Low4 (reg st.data .rbx) ((slice r.sigB 3760 4).reverse))
      ⟨m, r.pc b22Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hrbx, hlow⟩ := h
  have hl : (slice r.sigB 5572 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b22_in_code (jn := b23Offset) rfl run_b22 (by native_decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 14488).symm, h15, trivial⟩ hL (by facts_dec3) (a := 768) (s := 14488) (n := 800) (by facts_dec3) hcv hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl), regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hrbx), low4_saved hS rfl (hlow.of_eq (hm₁.regs .rbx _ rfl))⟩⟩

/-- **The third layer**: from `LS2` at `b18` to `LS3` at `b23`. -/
theorem layer2_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b23Offset ∧ LS3 r st.data) ⟨m, r.pc b18Offset⟩ := by
  refine Eventually.bind (layer2_b18 r hp hpre hc h)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_b19 r hp hpre hc ⟨hF, hL, hcv, hrb⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h13, hlow⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_b20 r hp hpre hc ⟨hF, hL, hcv, hrb, h13, hlow⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h13, hbx, hlow⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_b21 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx, hlow⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, hlow⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_b22 r hp hpre hc ⟨hF, hL, hcv, hrb, h13, hbx, hlow⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, h13, hbx, hlow⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact .done _ ⟨rfl, hF, by
    rw [L3, facts_append]
    exact ⟨hL, ⟨sig_len r (by native_decide), hcv⟩, trivial⟩, hrb, hlow⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
