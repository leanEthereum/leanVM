module

public import NativeRustcX64.SphincsVerify.Parse.Layer1

/-!
# The parse, part 5: the third layer (`b22` to `b28`, x86-64)

`b22` loads layer 2's counter bytes (`sigPtr + 8450`) into R12D; `b23` copies layer 2's chain
values (`sigPtr + 8454`, 1296 bytes) to `14508`; `b24` `memcpy`s them to `10112`; `b25` copies layer
2's path (`sigPtr + 9750`, 180 bytes) to `496`, byte-swaps layer 1's counter into `56`, loads and
byte-swaps layer 0's counter from `64` into R13D, byte-swaps layer 2's counter into EBP, and
`memcpy`s the chain values to `1976`; `b26` to `b28` `memcpy` them through `24440` and `13208` to
`680`. Result: `LS3` at `b29`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b25`: layer 2's path at `496`, layer 1's counter (little-endian) at `56`. -/
def L2p (r : Run) : List (Nat × Nat × List UInt8) :=
  L2 r ++ [(496, 180, slice r.sigB 9750 180), (56, 4, (slice r.sigB 7006 4).reverse)]

/-- After the third layer (`b29`): also layer 2's chain values at `680`. -/
def L3 (r : Run) : List (Nat × Nat × List UInt8) :=
  L2p r ++ [(680, 1296, slice r.sigB 8454 1296)]

/-- **At `b29`**: three layers parsed; R15 `sigPtr`, R14 `memcpy`, RBX `680`, R13D and EBP layer 0's
and layer 2's counters little-endian. -/
def LS3 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L3 r) ∧ Run.RegIs m .r15 r.sigPtr ∧
    Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧ Run.RegIs m .rbx (r.off 680) ∧
    Low4 (reg m .r13) (slice r.sigB 5562 4).reverse ∧
    Low4 (reg m .rbp) (slice r.sigB 8450 4).reverse

end

public section

/-- Decides the third layer's facts' checks. -/
macro "facts_dec3" : tactic => `(tactic| (
  simp only [L3, L2p, L2, L1, L0c, L0, base3, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc]
  facts_dec))

variable (r : Run) [Host]

/-- **`b22` to `b24`**: layer 2's counter in R12D, its chain values at `10112`. -/
theorem layer2_a (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b25Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L2 r) ∧
      BytesAt st.data.dmem (r.off 10112) (slice r.sigB 8454 1296) ∧
      Run.RegIs st.data .r15 r.sigPtr ∧ Run.RegIs st.data .r14 (Labels.label "memcpy").toBitVec ∧
      Run.RegIs st.data .rbx (r.off 10112) ∧
      Low4 (reg st.data .rbp) (slice r.sigB 7006 4) ∧
      Low4 (reg st.data .r12) (slice r.sigB 8450 4)) ⟨m, r.pc b22Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbp⟩ := h
  -- `b22`: load layer 2's counter into R12D, zero RAX
  have hk : b22.IsInfixAt (Host.prog) (r.k + b22Offset) := b22_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := wfSig r hpre hF.2.2.2 hF.2.2.1 (fun _ ↦ 0) 0
  have hm₀ := match_sig r hpre hF h15 (k := []) (vars := fun _ ↦ 0) (ret := 0) trivial
  refine exec_then_ro hk run_b22 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq_ro hwf rfl
  have hreg := keepsRegs_regs (rs := [.rsp, .r15, .r14, .rbp]) hm₀ hm' (by decide)
  have hF₁ : r.Frame st.data := frame_of_block r hpre hF rfl rfl hm' hwf rfl (by decide)
  have h12 : Low4 (reg st.data .r12) (slice r.sigB 8450 4) :=
    (low4_sig_counter r hpre hF.2.2.1 (off := 8450) (by decide)).of_eq (hm'.regs .r12 _ rfl)
  have hax : Run.RegIs st.data .rax 0 := (hm'.regs .rax _ rfl).trans rfl
  have hpc' : st.pc = r.pc b23Offset := pc_next r hpc rfl
  obtain ⟨m₁, pc⟩ := st
  simp only at hpc'
  subst hpc'
  simp only at hF₁ hd hreg h12 hax
  -- `b23`: copy 1296 chain bytes from `sigPtr + 8454` to `14508(%rsp)`
  refine Eventually.bind (sig_loop r hp hpre b23_in_code (jn := b24Offset) rfl (hp.label label_7_at)
    .rax 8454 (by decide) run_b23 rfl (by decide) (by decide)
    (rs := [.rsp, .r15, .r14, .rbp, .r12]) (by decide) (by simp) (by simp) (L := L2 r) (by facts_dec3)
    (P := fun m ↦ Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
      Low4 (reg m .rbp) (slice r.sigB 7006 4) ∧ Low4 (reg m .r12) (slice r.sigB 8450 4))
    (fun m m' he ⟨h1, h2, h3⟩ ↦ ⟨(he .r14 (by simp)).trans h1, h2.of_eq (he .rbp (by simp)),
      h3.of_eq (he .r12 (by simp))⟩)
    ⟨hF₁, hd ▸ hL, (hreg .r15 (by simp)).trans h15, hax, (hreg .r14 (by simp)).trans h14,
      hbp.of_eq (hreg .rbp (by simp)), h12⟩)
    fun ⟨m₂, pc⟩ ⟨hpc, hF₂, hL₂, hcv, h15₂, h14₂, hbp₂, h12₂⟩ ↦ ?_
  simp only at hpc
  subst hpc
  -- `b24`: memcpy(10112, 14508, 1296)
  refine memcpy_pure r hp hpre hc b24_in_code (jn := b25Offset) rfl run_b24 (by decide) rfl hF₂
    ⟨h14₂, trivial⟩ hL₂ (by facts_dec3) (a := 10112) (s := 14508) (n := 1296) (by facts_dec3) hcv
    (length_slice (by rw [r.hsig]; decide)) (by decide) (by decide) (by decide) (by decide)
    fun m₃ hm₃ ↦ ⟨regIs_ptr0 r rfl hm₃ rfl, regIs_ptr0 r rfl hm₃ rfl, rdx_lit hm₃ rfl (by decide),
      fun m₄ hF₄ hS hL₄ hB ↦ .done _ ⟨rfl, hF₄, hL₄, hB,
        regIs_saved hS rfl ((hm₃.regs .r15 _ rfl).trans h15₂),
        regIs_saved hS rfl (hm₃.regs .r14 _ rfl),
        regIs_saved hS rfl (regIs_ptr0 r rfl hm₃ (y := .rbx) rfl),
        low4_saved hS rfl (hbp₂.of_eq (hm₃.regs .rbp _ rfl)),
        low4_saved hS rfl (h12₂.of_eq (hm₃.regs .r12 _ rfl))⟩⟩

/-- **`b25` to `b28`**: layer 2's path at `496`, counters byte-swapped, chain values at `680`. -/
theorem layer2_b (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L2 r) ∧
      BytesAt m.dmem (r.off 10112) (slice r.sigB 8454 1296) ∧
      Run.RegIs m .r15 r.sigPtr ∧ Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
      Run.RegIs m .rbx (r.off 10112) ∧
      Low4 (reg m .rbp) (slice r.sigB 7006 4) ∧ Low4 (reg m .r12) (slice r.sigB 8450 4)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b29Offset ∧ LS3 r st.data) ⟨m, r.pc b25Offset⟩ := by
  obtain ⟨hF, hL, hcv, h15, h14, hbx, hbp, h12⟩ := h
  have hl : (slice r.sigB 8454 1296).length = 1296 := length_slice (by rw [r.hsig]; decide)
  have hl4 : ∀ k, k + 4 ≤ 9930 → (slice r.sigB k 4).reverse.length = 4 := fun k hk ↦ by
    rw [List.length_reverse, length_slice (by rw [r.hsig]; omega)]
  -- `b25`: path to `496`, swap counters, chain values to `1976`
  refine memcpy_block_sig r hp hpre hc b25_in_code (jn := b26Offset) rfl run_b25 (by decide) rfl hF h15
    ⟨hbx.trans (eval_base r rfl 10112).symm, h14, trivial⟩
    (a := 1976) (s := 10112) (n := 1296) (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hpath : BytesAt m₁.dmem (r.off 496) (slice r.sigB 9750 180) :=
    copy hm₁ (r := 0) (o := 496) (r' := 4) (o' := 9750) (n := 180) rfl (by decide) (by decide)
      (length_slice (by rw [r.hsig]))
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 9750) (n := 180) (by decide))
  have hc1 : BytesAt m₁.dmem (r.off 56) (slice r.sigB 7006 4).reverse :=
    bytesAt_low hm₁ (r := 0) (o := 56) (sz := 25792)
      (v := .un .trunc .W32 (.un .bswap .W32 (.reg .rbp))) rfl (by decide) (by decide)
      hbp.bswap.trunc
  have hc0_mem : BytesAt m.dmem (r.off 64) (slice r.sigB 5562 4) :=
    hL.get (o := 64) (n := 4) (by simp [L2, L1, L0c])
  have hc0_load : Low4 ((envExt m (regsSig r) (fun _ ↦ 0) (r.pc b26Offset).toBitVec).load 0 64 4)
      (slice r.sigB 5562 4) :=
    Low4.load (length_slice (by rw [r.hsig]; decide)) (by simpa [Run.off, Env.base, regsSig, Run.frameRegs] using hc0_mem)
  have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec3)
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 1296) (by decide) hl.le (by decide)
  have hL₂ : Facts r m₂.dmem (L2p r) := by
    rw [L2p, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec3),
      ⟨length_slice (by rw [r.hsig]), r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout
        (by rw [length_slice (by rw [r.hsig])]; decide)
        (by left; rw [length_slice (by rw [r.hsig])]; decide) hpath⟩,
      ⟨hl4 7006 (by decide), r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout
        (by rw [hl4 7006 (by decide)]; decide)
        (by left; rw [hl4 7006 (by decide)]; decide) hc1⟩, trivial⟩
  have hB' : BytesAt m₂.dmem (r.off 1976) (slice r.sigB 8454 1296) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  have h15₂ := regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]) : Run.RegIs m₁ .r15 r.sigPtr)
  have h14₂ := regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec)
  have h13₂ := low4_saved hS rfl (hc0_load.bswap.of_eq (hm₁.regs .r13 _ rfl))
  have hbp₂ := low4_saved hS rfl (h12.bswap.trunc.of_eq (hm₁.regs .rbp _ rfl))
  have h12₂ := regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r12) rfl)
  -- `b26`: to `24440`
  refine memcpy_pure r hp hpre hc b26_in_code (jn := b27Offset) rfl run_b26 (by decide) rfl hF₂
    ⟨h12₂.trans (eval_base r rfl 1976).symm, h14₂, trivial⟩ hL₂ (by facts_dec3) (a := 24440) (s := 1976)
    (n := 1296) (by facts_dec3) hB' hl (by decide) (by decide) (by decide) (by decide)
    fun m₃ hm₃ ↦ ⟨regIs_ptr0 r rfl hm₃ rfl, regIs_ptr0 r rfl hm₃ rfl, rdx_lit hm₃ rfl (by decide),
      fun m₄ hF₄ hS₄ hL₄ hB₄ ↦ ?_⟩
  have h15₄ := regIs_saved hS₄ rfl ((hm₃.regs .r15 _ rfl).trans h15₂)
  have h14₄ := regIs_saved hS₄ rfl (hm₃.regs .r14 _ rfl : Run.RegIs m₃ .r14 (Labels.label "memcpy").toBitVec)
  have h13₄ := low4_saved hS₄ rfl (h13₂.of_eq (hm₃.regs .r13 _ rfl))
  have hbp₄ := low4_saved hS₄ rfl (hbp₂.of_eq (hm₃.regs .rbp _ rfl))
  have hbx₄ := regIs_saved hS₄ rfl (regIs_ptr0 r rfl hm₃ (y := .rbx) rfl)
  -- `b27`: to `13208`
  refine memcpy_pure r hp hpre hc b27_in_code (jn := b28Offset) rfl run_b27 (by decide) rfl hF₄
    ⟨hbx₄.trans (eval_base r rfl 24440).symm, h14₄, trivial⟩ hL₄ (by facts_dec3) (a := 13208) (s := 24440)
    (n := 1296) (by facts_dec3) hB₄ hl (by decide) (by decide) (by decide) (by decide)
    fun m₅ hm₅ ↦ ⟨regIs_ptr0 r rfl hm₅ rfl, regIs_ptr0 r rfl hm₅ rfl, rdx_lit hm₅ rfl (by decide),
      fun m₆ hF₆ hS₆ hL₆ hB₆ ↦ ?_⟩
  have h15₆ := regIs_saved hS₆ rfl ((hm₅.regs .r15 _ rfl).trans h15₄)
  have h14₆ := regIs_saved hS₆ rfl (hm₅.regs .r14 _ rfl : Run.RegIs m₅ .r14 (Labels.label "memcpy").toBitVec)
  have h13₆ := low4_saved hS₆ rfl (h13₄.of_eq (hm₅.regs .r13 _ rfl))
  have hbp₆ := low4_saved hS₆ rfl (hbp₄.of_eq (hm₅.regs .rbp _ rfl))
  have h12₆ := regIs_saved hS₆ rfl (regIs_ptr0 r rfl hm₅ (y := .r12) rfl)
  -- `b28`: to `680`
  refine memcpy_pure r hp hpre hc b28_in_code (jn := b29Offset) rfl run_b28 (by decide) rfl hF₆
    ⟨h12₆.trans (eval_base r rfl 13208).symm, h14₆, trivial⟩ hL₆ (by facts_dec3) (a := 680) (s := 13208)
    (n := 1296) (by facts_dec3) hB₆ hl (by decide) (by decide) (by decide) (by decide)
    fun m₇ hm₇ ↦ ⟨regIs_ptr0 r rfl hm₇ rfl, regIs_ptr0 r rfl hm₇ rfl, rdx_lit hm₇ rfl (by decide),
      fun m₈ hF₈ hS₈ hL₈ hB₈ ↦ .done _ ⟨rfl, hF₈, ?_,
        regIs_saved hS₈ rfl ((hm₇.regs .r15 _ rfl).trans h15₆),
        regIs_saved hS₈ rfl (hm₇.regs .r14 _ rfl),
        regIs_saved hS₈ rfl (regIs_ptr0 r rfl hm₇ (y := .rbx) rfl),
        low4_saved hS₈ rfl (h13₆.of_eq (hm₇.regs .r13 _ rfl)),
        low4_saved hS₈ rfl (hbp₆.of_eq (hm₇.regs .rbp _ rfl))⟩⟩
  rw [L3, facts_append]
  exact ⟨hL₈, ⟨hl, hB₈⟩, trivial⟩

/-- **The third layer**: from `LS2` at `b22` to `LS3` at `b29`. -/
theorem layer2_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b29Offset ∧ LS3 r st.data) ⟨m, r.pc b22Offset⟩ :=
  Eventually.bind (layer2_a r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ by
    simp only at hpc
    subst hpc
    exact layer2_b r hp hpre hc h

end

end NativeRustcX64.SphincsVerifyProof.Parse
