module

public import NativeRustcX64.SphincsVerify.Parse.Layer0

/-!
# The parse, part 4: the second layer (`b14` to `b21`, x86-64)

`b14` loads layer 1's big-endian counter into EBP; `b15` copies its chain values (`sigPtr + 7010`,
1296 bytes) to `14508`; `b16` `memcpy`s them to `10112`; `b17` copies layer 1's path
(`sigPtr + 8306`, 144 bytes) to `352` and `memcpy`s the chain values to `1976`; `b18` to `b21`
`memcpy` them through `24440`, `13208`, `680`, to `11912`. Result: `LS2` at `b22`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b17`: layer 1's path at `352`. -/
def L1p (r : Run) : List (Nat × Nat × List UInt8) := L1 r ++ [(352, 144, slice r.sigB 8306 144)]

/-- After the second layer (`b22`): its path at `352`, its chain values at `11912`. -/
def L2 (r : Run) : List (Nat × Nat × List UInt8) :=
  L1 r ++ [(352, 144, slice r.sigB 8306 144), (11912, 1296, slice r.sigB 7010 1296)]

/-- **At `b22`**: two layers parsed; R15 `sigPtr`, R14 `memcpy`, EBP layer 1's counter bytes
(big-endian). -/
def LS2 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L2 r) ∧ Run.RegIs m .r15 r.sigPtr ∧
    Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧ Low4 (reg m .rbp) (slice r.sigB 7006 4)

end

public section

/-- Decides the second layer's facts' checks. -/
macro "facts_dec2" : tactic => `(tactic| (
  simp only [L2, L1p, L1, L0c, L0, base3, List.cons_append, List.nil_append, List.singleton_append]
  facts_dec))

variable (r : Run) [Host]

/-- **`b14` to `b16`**: layer 1's counter in EBP, its chain values at `10112`. -/
theorem layer1_a (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS1 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b17Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L1 r) ∧
      BytesAt st.data.dmem (r.off 10112) (slice r.sigB 7010 1296) ∧
      Run.RegIs st.data .r15 r.sigPtr ∧ Run.RegIs st.data .rbx (r.off 352) ∧
      Run.RegIs st.data .r12 (r.off 10112) ∧
      Run.RegIs st.data .r14 (Labels.label "memcpy").toBitVec ∧
      Low4 (reg st.data .rbp) (slice r.sigB 7006 4)) ⟨m, r.pc b14Offset⟩ := by
  obtain ⟨hF, hL, h15, hbx, h14⟩ := h
  -- `b14`: load layer 1's counter into EBP, zero RAX
  have hk : b14.IsInfixAt (Host.prog) (r.k + b14Offset) := b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := wfSig r hpre hF.2.2.2 hF.2.2.1 (fun _ ↦ 0) 0
  have hm₀ := match_sig r hpre hF h15 (k := []) (vars := fun _ ↦ 0) (ret := 0) trivial
  refine exec_then_ro hk run_b14 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq_ro hwf rfl
  have hreg := keepsRegs_regs (rs := [.rsp, .r15, .rbx, .r14]) hm₀ hm' (by decide)
  have hF₁ : r.Frame st.data := frame_of_block r hpre hF rfl rfl hm' hwf rfl (by decide)
  have hbp : Low4 (reg st.data .rbp) (slice r.sigB 7006 4) :=
    (low4_sig_counter r hpre hF.2.2.1 (off := 7006) (by decide)).of_eq (hm'.regs .rbp _ rfl)
  have hax : Run.RegIs st.data .rax 0 := (hm'.regs .rax _ rfl).trans rfl
  have hpc' : st.pc = r.pc b15Offset := pc_next r hpc rfl
  obtain ⟨m₁, pc⟩ := st
  simp only at hpc'
  subst hpc'
  simp only at hF₁ hd hreg hbp hax
  -- `b15`: copy 1296 chain bytes from `sigPtr + 7010` to `14508(%rsp)`
  refine Eventually.bind (sig_loop r hp hpre b15_in_code (jn := b16Offset) rfl (hp.label label_5_at)
    .rax 7010 (by decide) run_b15 rfl (by decide) (by decide)
    (rs := [.rsp, .r15, .rbx, .r14, .rbp]) (by decide) (by simp) (by simp) (L := L1 r) (by facts_dec2)
    (P := fun m ↦ Run.RegIs m .rbx (r.off 352) ∧ Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
      Low4 (reg m .rbp) (slice r.sigB 7006 4))
    (fun m m' he ⟨h1, h2, h3⟩ ↦ ⟨(he .rbx (by simp)).trans h1, (he .r14 (by simp)).trans h2,
      h3.of_eq (he .rbp (by simp))⟩)
    ⟨hF₁, hd ▸ hL, (hreg .r15 (by simp)).trans h15, hax, (hreg .rbx (by simp)).trans hbx,
      (hreg .r14 (by simp)).trans h14, hbp⟩)
    fun ⟨m₂, pc⟩ ⟨hpc, hF₂, hL₂, hcv, h15₂, hbx₂, h14₂, hbp₂⟩ ↦ ?_
  simp only at hpc
  subst hpc
  -- `b16`: memcpy(10112, 14508, 1296)
  refine memcpy_pure r hp hpre hc b16_in_code (jn := b17Offset) rfl run_b16 (by decide) rfl hF₂
    ⟨h14₂, trivial⟩ hL₂ (by facts_dec2) (a := 10112) (s := 14508) (n := 1296) (by facts_dec2) hcv
    (length_slice (by rw [r.hsig]; decide)) (by decide) (by decide) (by decide) (by decide)
    fun m₃ hm₃ ↦ ⟨regIs_ptr0 r rfl hm₃ rfl, regIs_ptr0 r rfl hm₃ rfl, rdx_lit hm₃ rfl (by decide),
      fun m₄ hF₄ hS hL₄ hB ↦ .done _ ⟨rfl, hF₄, hL₄, hB,
        regIs_saved hS rfl ((hm₃.regs .r15 _ rfl).trans h15₂),
        regIs_saved hS rfl ((hm₃.regs .rbx _ rfl).trans hbx₂),
        regIs_saved hS rfl (regIs_ptr0 r rfl hm₃ (y := .r12) rfl),
        regIs_saved hS rfl (hm₃.regs .r14 _ rfl),
        low4_saved hS rfl (hbp₂.of_eq (hm₃.regs .rbp _ rfl))⟩⟩

/-- **`b17` to `b21`**: layer 1's path at `352`, its chain values at `11912`. -/
theorem layer1_b (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L1 r) ∧
      BytesAt m.dmem (r.off 10112) (slice r.sigB 7010 1296) ∧
      Run.RegIs m .r15 r.sigPtr ∧ Run.RegIs m .rbx (r.off 352) ∧
      Run.RegIs m .r12 (r.off 10112) ∧ Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
      Low4 (reg m .rbp) (slice r.sigB 7006 4)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b22Offset ∧ LS2 r st.data) ⟨m, r.pc b17Offset⟩ := by
  obtain ⟨hF, hL, hcv, h15, hbx, h12, h14, hbp⟩ := h
  have hl : (slice r.sigB 7010 1296).length = 1296 := length_slice (by rw [r.hsig]; decide)
  -- `b17`: path to `352`, chain values to `1976`
  refine memcpy_block_sig r hp hpre hc b17_in_code (jn := b18Offset) rfl run_b17 (by decide) rfl hF h15
    ⟨hbx.trans (eval_base r rfl 352).symm, h12.trans (eval_base r rfl 10112).symm, h14, trivial⟩
    (a := 1976) (s := 10112) (n := 1296)
    (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hpath : BytesAt m₁.dmem (r.off 352) (slice r.sigB 8306 144) :=
    copy hm₁ (r := 0) (o := 352) (r' := 4) (o' := 8306) (n := 144) rfl (by decide) (by decide)
      (length_slice (by rw [r.hsig]; decide))
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 8306) (n := 144) (by decide))
  have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec2)
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 1296) (by decide) hl.le (by decide)
  have hL₂ : Facts r m₂.dmem (L1p r) := by
    rw [L1p, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec2),
      ⟨length_slice (by rw [r.hsig]; decide), r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout
        (by rw [length_slice (by rw [r.hsig]; decide)]; decide)
        (by left; rw [length_slice (by rw [r.hsig]; decide)]; decide) hpath⟩, trivial⟩
  have hB' : BytesAt m₂.dmem (r.off 1976) (slice r.sigB 7010 1296) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  have h15₂ := regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]) : Run.RegIs m₁ .r15 r.sigPtr)
  have h14₂ := regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec)
  have h12₂ := regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r12) rfl)
  have hbx₂ := regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)
  have hbp₂ := low4_saved hS rfl (hbp.of_eq (hm₁.regs .rbp _ rfl))
  -- `b18`: to `24440`
  refine memcpy_pure r hp hpre hc b18_in_code (jn := b19Offset) rfl run_b18 (by decide) rfl hF₂
    ⟨hbx₂.trans (eval_base r rfl 1976).symm, h14₂, trivial⟩ hL₂ (by facts_dec2) (a := 24440) (s := 1976)
    (n := 1296) (by facts_dec2) hB' hl (by decide) (by decide) (by decide) (by decide)
    fun m₃ hm₃ ↦ ⟨regIs_ptr0 r rfl hm₃ rfl, regIs_ptr0 r rfl hm₃ rfl, rdx_lit hm₃ rfl (by decide),
      fun m₄ hF₄ hS₄ hL₄ hB₄ ↦ ?_⟩
  have h15₄ := regIs_saved hS₄ rfl ((hm₃.regs .r15 _ rfl).trans h15₂)
  have h14₄ := regIs_saved hS₄ rfl (hm₃.regs .r14 _ rfl : Run.RegIs m₃ .r14 (Labels.label "memcpy").toBitVec)
  have h12₄ := regIs_saved hS₄ rfl (regIs_ptr0 r rfl hm₃ (y := .r12) rfl)
  have hbp₄ := low4_saved hS₄ rfl (hbp₂.of_eq (hm₃.regs .rbp _ rfl))
  -- `b19`: to `13208`
  refine memcpy_pure r hp hpre hc b19_in_code (jn := b20Offset) rfl run_b19 (by decide) rfl hF₄
    ⟨h12₄.trans (eval_base r rfl 24440).symm, h14₄, trivial⟩ hL₄ (by facts_dec2) (a := 13208) (s := 24440)
    (n := 1296) (by facts_dec2) hB₄ hl (by decide) (by decide) (by decide) (by decide)
    fun m₅ hm₅ ↦ ⟨regIs_ptr0 r rfl hm₅ rfl, regIs_ptr0 r rfl hm₅ rfl, rdx_lit hm₅ rfl (by decide),
      fun m₆ hF₆ hS₆ hL₆ hB₆ ↦ ?_⟩
  have h15₆ := regIs_saved hS₆ rfl ((hm₅.regs .r15 _ rfl).trans h15₄)
  have h14₆ := regIs_saved hS₆ rfl (hm₅.regs .r14 _ rfl : Run.RegIs m₅ .r14 (Labels.label "memcpy").toBitVec)
  have hbx₆ := regIs_saved hS₆ rfl (regIs_ptr0 r rfl hm₅ (y := .rbx) rfl)
  have hbp₆ := low4_saved hS₆ rfl (hbp₄.of_eq (hm₅.regs .rbp _ rfl))
  -- `b20`: to `680`
  refine memcpy_pure r hp hpre hc b20_in_code (jn := b21Offset) rfl run_b20 (by decide) rfl hF₆
    ⟨hbx₆.trans (eval_base r rfl 13208).symm, h14₆, trivial⟩ hL₆ (by facts_dec2) (a := 680) (s := 13208)
    (n := 1296) (by facts_dec2) hB₆ hl (by decide) (by decide) (by decide) (by decide)
    fun m₇ hm₇ ↦ ⟨regIs_ptr0 r rfl hm₇ rfl, regIs_ptr0 r rfl hm₇ rfl, rdx_lit hm₇ rfl (by decide),
      fun m₈ hF₈ hS₈ hL₈ hB₈ ↦ ?_⟩
  have h15₈ := regIs_saved hS₈ rfl ((hm₇.regs .r15 _ rfl).trans h15₆)
  have h14₈ := regIs_saved hS₈ rfl (hm₇.regs .r14 _ rfl : Run.RegIs m₇ .r14 (Labels.label "memcpy").toBitVec)
  have h12₈ := regIs_saved hS₈ rfl (regIs_ptr0 r rfl hm₇ (y := .r12) rfl)
  have hbp₈ := low4_saved hS₈ rfl (hbp₆.of_eq (hm₇.regs .rbp _ rfl))
  -- `b21`: to `11912`
  refine memcpy_pure r hp hpre hc b21_in_code (jn := b22Offset) rfl run_b21 (by decide) rfl hF₈
    ⟨h12₈.trans (eval_base r rfl 680).symm, h14₈, trivial⟩ hL₈ (by facts_dec2) (a := 11912) (s := 680)
    (n := 1296) (by facts_dec2) hB₈ hl (by decide) (by decide) (by decide) (by decide)
    fun m₉ hm₉ ↦ ⟨regIs_ptr0 r rfl hm₉ rfl, regIs_ptr0 r rfl hm₉ rfl, rdx_lit hm₉ rfl (by decide),
      fun m₁₀ hF₁₀ hS₁₀ hL₁₀ hB₁₀ ↦ .done _ ⟨rfl, hF₁₀, ?_,
        regIs_saved hS₁₀ rfl ((hm₉.regs .r15 _ rfl).trans h15₈),
        regIs_saved hS₁₀ rfl (hm₉.regs .r14 _ rfl),
        low4_saved hS₁₀ rfl (hbp₈.of_eq (hm₉.regs .rbp _ rfl))⟩⟩
  rw [L2, ← List.singleton_append, ← List.append_assoc, facts_append]
  exact ⟨hL₁₀, ⟨hl, hB₁₀⟩, trivial⟩

/-- **The second layer**: from `LS1` at `b14` to `LS2` at `b22`. -/
theorem layer1_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS1 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b22Offset ∧ LS2 r st.data) ⟨m, r.pc b14Offset⟩ :=
  Eventually.bind (layer1_a r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ by
    simp only at hpc
    subst hpc
    exact layer1_b r hp hpre hc h

end

end NativeRustcX64.SphincsVerifyProof.Parse
