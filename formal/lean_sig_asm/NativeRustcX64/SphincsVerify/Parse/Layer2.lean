module

public import NativeRustcX64.SphincsVerify.Parse.Layer1

/-!
# The parse, part 5: the third layer (`b18` to `b22`, x86-64)

`b18` copies layer 2's big-endian counter (`sigPtr + 4670`, 4 bytes) to `16` and its chain values
(`sigPtr + 4674`, 648 bytes) to `120`, and `memcpy`s them to `1352`. `b19` copies layer 2's path
(`sigPtr + 5322`, 324 bytes) to `1028`, byte-swaps layer 1's and layer 2's counters in place
(`8`, `16`) and layer 0's (`24`) into R14D, and `memcpy`s the chain values on to `7400`; `b20` to
`b22` `memcpy` them through `6752`, `5168` to `8048`. Result: `LS3` at `b23`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b18`: layer 2's counter (big-endian) at `16`. -/
def L2c (r : Run) : List (Nat × Nat × List UInt8) := L2 r ++ [(16, 4, slice r.sigB 4670 4)]

/-- What `b19` keeps: the facts but the counters at `8` and `16`. -/
def Lk (r : Run) : List (Nat × Nat × List UInt8) :=
  base3 r ++ [(2000, 3168, opens r), (24, 4, slice r.sigB 3186 4), (848, 90, slice r.sigB 3838 90),
    (5816, 648, slice r.sigB 3190 648), (938, 90, slice r.sigB 4580 90),
    (13020, 648, slice r.sigB 3932 648)]

/-- After `b19`: layer 2's path at `1028`, layers 1's and 2's counters little-endian at `8`, `16`. -/
def L3a (r : Run) : List (Nat × Nat × List UInt8) :=
  Lk r ++ [(1028, 324, slice r.sigB 5322 324), (8, 4, (slice r.sigB 3928 4).reverse),
    (16, 4, (slice r.sigB 4670 4).reverse)]

/-- After the third layer (`b23`): also its chain values at `8048`. -/
def L3 (r : Run) : List (Nat × Nat × List UInt8) := L3a r ++ [(8048, 648, slice r.sigB 4674 648)]

/-- **At `b23`**: three layers parsed; R14D layer 0's counter little-endian. -/
def LS3 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L3 r) ∧ RB r m ∧ Low4 (reg m .r14) (slice r.sigB 3186 4).reverse

end

public section

/-- Decides the third layer's facts' checks. -/
macro "facts_dec3" : tactic => `(tactic| (
  simp only [L3, L3a, Lk, L2c, L2, L1p, L1c, L1, L0p, L0c, L0, base3, List.cons_append,
    List.nil_append, List.singleton_append, List.append_assoc]
  facts_dec))

theorem l2c_split (r : Run) [Labels] {d : DataMem} (h : Facts r d (L2c r)) :
    Facts r d (Lk r) ∧ BytesAt d (r.off 8) (slice r.sigB 3928 4) ∧
      BytesAt d (r.off 16) (slice r.sigB 4670 4) := by
  simp only [L2c, L2, L1p, L1c, L1, L0p, L0c, L0, Lk, base3, List.cons_append, List.nil_append,
    Facts] at h ⊢
  grind

variable (r : Run) [Host]

/-- **`b18`**: the counter at `16`, the chain values at `120` and `1352`. -/
theorem layer2_b18 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b19Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L2c r) ∧ BytesAt st.data.dmem (r.off 1352) (slice r.sigB 4674 648) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 1352) ∧ Run.RegIs st.data .r13 (r.off 5168) ∧
      Run.RegIs st.data .r14 (r.off 6752)) ⟨m, r.pc b18Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, -, hr13, hr14⟩ := h
  have hl : (slice r.sigB 4674 648).length = 648 := sig_len r (by decide)
  refine memcpy_block_sig r hp hpre hc b18_in_code (jn := b19Offset) (by decide +kernel) run_b18
    (by decide +kernel) rfl hF hbp ⟨h15, trivial⟩ (a := 1352) (s := 120) (n := 648) (by decide)
    (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hc2 : BytesAt m₁.dmem (r.off 16) (slice r.sigB 4670 4) :=
    copy hm₁ (r := 0) (o := 16) (r' := 4) (o' := 4670) (n := 4) rfl (by decide) (by decide)
      (sig_len r (by decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4670) (n := 4) (by decide))
  have hst : BytesAt m₁.dmem (r.off 120) (slice r.sigB 4674 648) :=
    copy hm₁ (r := 0) (o := 120) (r' := 4) (o' := 4674) (n := 648) rfl (by decide) (by decide +kernel) hl
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 4674) (n := 648) (by decide))
  have hL₁ : Facts r m₁.dmem (L2c r ++ [(120, 648, slice r.sigB 4674 648)]) := by
    rw [facts_append]
    refine ⟨?_, ⟨hl, hst⟩, trivial⟩
    rw [L2c, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec3), ⟨sig_len r (by decide), hc2⟩, trivial⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec3)
  rw [facts_append] at hL₂
  have hB' : BytesAt m₂.dmem (r.off 1352) (slice r.sigB 4674 648) := by
    rwa [← hl, bytesOf_of_bytesAt hst] at hB
  exact .done _ ⟨rfl, hF₂, hL₂.1, hB',
    RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl),
    regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans hr13),
    regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans hr14)⟩

/-- **`b19`**: the path at `1028`, the counters byte-swapped, the chain values on to `7400`. -/
theorem layer2_b19 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L2c r) ∧ BytesAt m.dmem (r.off 1352) (slice r.sigB 4674 648) ∧
      RB r m ∧ Run.RegIs m .rbx (r.off 1352)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b20Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 7400) (slice r.sigB 4674 648) ∧
      RB r st.data ∧ Run.RegIs st.data .rbx (r.off 1352) ∧ Run.RegIs st.data .r13 (r.off 7400) ∧
      Low4 (reg st.data .r14) (slice r.sigB 3186 4).reverse) ⟨m, r.pc b19Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx⟩ := h
  have hl : (slice r.sigB 4674 648).length = 648 := sig_len r (by decide)
  have hl4 : ∀ k, k + 4 ≤ 5646 → (slice r.sigB k 4).length = 4 := fun k hk ↦
    length_slice (by rw [r.hsig]; exact hk)
  obtain ⟨hLk, hm8, hm16⟩ := l2c_split r hL
  have hm24 : BytesAt m.dmem (r.off 24) (slice r.sigB 3186 4) :=
    hLk.get (o := 24) (n := 4) (by simp [Lk])
  refine memcpy_block_sig r hp hpre hc b19_in_code (jn := b20Offset) (by decide +kernel) run_b19
    (by decide +kernel) rfl hF hbp ⟨hrbx.trans (eval_base r rfl 1352).symm, h15, trivial⟩
    (a := 7400) (s := 1352) (n := 648) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hp2 : BytesAt m₁.dmem (r.off 1028) (slice r.sigB 5322 324) :=
    copy hm₁ (r := 0) (o := 1028) (r' := 4) (o' := 5322) (n := 324) rfl (by decide)
      (by decide +kernel) (sig_len r (by decide)) (by
        simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 5322) (n := 324) (by decide))
  have hc1 : BytesAt m₁.dmem (r.off 8) (slice r.sigB 3928 4).reverse :=
    bytesAt_low hm₁ (r := 0) (o := 8) (sz := 14400)
      (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 8 4))) rfl (by decide) (by decide)
      (((Low4.load (hl4 3928 (by decide)) hm8).bswap).trunc)
  have hc2 : BytesAt m₁.dmem (r.off 16) (slice r.sigB 4670 4).reverse :=
    bytesAt_low hm₁ (r := 0) (o := 16) (sz := 14400)
      (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 16 4))) rfl (by decide) (by decide)
      (((Low4.load (hl4 4670 (by decide)) hm16).bswap).trunc)
  have hlow : Low4 (reg m₁ .r14) (slice r.sigB 3186 4).reverse :=
    ((Low4.load (hl4 3186 (by decide)) hm24).bswap).of_eq
      (hm₁.regs .r14 _ rfl)
  have hL₁ : Facts r m₁.dmem (L3a r) := by
    rw [L3a, facts_append]
    exact ⟨Facts.of_block r rfl hm₁ hLk (by facts_dec3), ⟨sig_len r (by decide), hp2⟩,
      ⟨by rw [List.length_reverse]; exact hl4 _ (by decide), hc1⟩,
      ⟨by rw [List.length_reverse]; exact hl4 _ (by decide), hc2⟩, trivial⟩
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 648) (by decide) hl.le (by decide)
  have hB' : BytesAt m₂.dmem (r.off 7400) (slice r.sigB 4674 648) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  exact .done _ ⟨rfl, hF₂, Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec3),
    hB', RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl),
    low4_saved hS rfl hlow⟩

/-- **`b20`**: `memcpy(6752, 7400, 648)`. -/
theorem layer2_b20 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3a r) ∧ BytesAt m.dmem (r.off 7400) (slice r.sigB 4674 648) ∧ RB r m ∧ Run.RegIs m .r13 (r.off 7400) ∧ Low4 (reg m .r14) ((slice r.sigB 3186 4).reverse)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b21Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 6752) (slice r.sigB 4674 648) ∧ RB r st.data ∧ Run.RegIs st.data .r13 (r.off 7400) ∧ Run.RegIs st.data .rbx (r.off 6752) ∧ Low4 (reg st.data .r14) ((slice r.sigB 3186 4).reverse))
      ⟨m, r.pc b20Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hlow⟩ := h
  have hl : (slice r.sigB 4674 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b20_in_code (jn := b21Offset) rfl run_b20 (by decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 7400).symm, h15, trivial⟩ hL (by facts_dec3) (a := 6752) (s := 7400) (n := 648) (by facts_dec3) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), low4_saved hS rfl (hlow.of_eq (hm₁.regs .r14 _ rfl))⟩⟩

/-- **`b21`**: `memcpy(5168, 6752, 648)`. -/
theorem layer2_b21 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3a r) ∧ BytesAt m.dmem (r.off 6752) (slice r.sigB 4674 648) ∧ RB r m ∧ Run.RegIs m .rbx (r.off 6752) ∧ Low4 (reg m .r14) ((slice r.sigB 3186 4).reverse)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b22Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 5168) (slice r.sigB 4674 648) ∧ RB r st.data ∧ Run.RegIs st.data .rbx (r.off 6752) ∧ Run.RegIs st.data .r13 (r.off 5168) ∧ Low4 (reg st.data .r14) ((slice r.sigB 3186 4).reverse))
      ⟨m, r.pc b21Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hrbx, hlow⟩ := h
  have hl : (slice r.sigB 4674 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b21_in_code (jn := b22Offset) rfl run_b21 (by decide) rfl hF
    ⟨hrbx.trans (eval_base r rfl 6752).symm, h15, trivial⟩ hL (by facts_dec3) (a := 5168) (s := 6752) (n := 648) (by facts_dec3) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), low4_saved hS rfl (hlow.of_eq (hm₁.regs .r14 _ rfl))⟩⟩

/-- **`b22`**: `memcpy(8048, 5168, 648)`. -/
theorem layer2_b22 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3a r) ∧ BytesAt m.dmem (r.off 5168) (slice r.sigB 4674 648) ∧ RB r m ∧ Run.RegIs m .r13 (r.off 5168) ∧ Run.RegIs m .rbx (r.off 6752) ∧ Low4 (reg m .r14) ((slice r.sigB 3186 4).reverse)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b23Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L3a r) ∧ BytesAt st.data.dmem (r.off 8048) (slice r.sigB 4674 648) ∧ RB r st.data ∧ Run.RegIs st.data .r13 (r.off 5168) ∧ Run.RegIs st.data .rbx (r.off 6752) ∧ Low4 (reg st.data .r14) ((slice r.sigB 3186 4).reverse))
      ⟨m, r.pc b22Offset⟩ := by
  obtain ⟨hF, hL, hcv, ⟨hbp, h12, h15⟩, hr13, hrbx, hlow⟩ := h
  have hl : (slice r.sigB 4674 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b22_in_code (jn := b23Offset) rfl run_b22 (by decide) rfl hF
    ⟨hr13.trans (eval_base r rfl 5168).symm, h15, trivial⟩ hL (by facts_dec3) (a := 8048) (s := 5168) (n := 648) (by facts_dec3) hcv hl
    (by decide) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, hL₂, hB,
        RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl), regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hrbx), low4_saved hS rfl (hlow.of_eq (hm₁.regs .r14 _ rfl))⟩⟩

/-- **The third layer**: from `LS2` at `b18` to `LS3` at `b23`. -/
theorem layer2_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b23Offset ∧ LS3 r st.data) ⟨m, r.pc b18Offset⟩ := by
  refine Eventually.bind (layer2_b18 r hp hpre hc h)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, h14⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_b19 r hp hpre hc ⟨hF, hL, hcv, hrb, hbx⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hcv, hrb, hbx, h13, hlow⟩ ↦ ?_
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
    exact ⟨hL, ⟨sig_len r (by decide), hcv⟩, trivial⟩, hrb, hlow⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
