module

public import NativeRustcX64.SphincsVerify.Parse.LayerGlue
public import NativeRustcX64.SphincsVerify.Parse.OpenTurn

/-!
# The parse, part 3: the first layer (`b5` to `b13`, x86-64)

`b5` `memset`s the paths' scratch (`352`, 324 bytes); `b6` copies layer 0's big-endian counter
(`sigPtr + 5562`, 4 bytes) to `64`; `b7` copies layer 0's chain values (`sigPtr + 5566`, 1296
bytes) to `14508`; `b8` `memcpy`s them to `10112`; `b9` copies layer 0's path (`sigPtr + 6862`,
144 bytes) to `208` and `memcpy`s the chain values to `1976`; `b10` to `b13` `memcpy` them through
`24440`, `13208`, `680`, to `8816`. Result: `LS1` at `b14`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The 28 openings in rustc's layout. -/
def opens (r : Run) : List UInt8 := ((List.range 28).map (obytesB r.sigB)).flatten

/-- What the layers keep initially: `base3` and the 28 openings at `3272`. -/
def L0 (r : Run) : List (Nat × Nat × List UInt8) := base3 r ++ [(3272, 5544, opens r)]

/-- After `b6`: layer 0's counter (big-endian) spilled at `64`. -/
def L0c (r : Run) : List (Nat × Nat × List UInt8) := L0 r ++ [(64, 4, slice r.sigB 5562 4)]

/-- After `b9`: layer 0's path at `208`. -/
def L0p (r : Run) : List (Nat × Nat × List UInt8) := L0c r ++ [(208, 144, slice r.sigB 6862 144)]

/-- After the first layer (`b14`): its path at `208`, its chain values at `8816`. -/
def L1 (r : Run) : List (Nat × Nat × List UInt8) :=
  L0c r ++ [(208, 144, slice r.sigB 6862 144), (8816, 1296, slice r.sigB 5566 1296)]

/-- **At `b14`**: the first layer parsed; R15 `sigPtr`, RBX `352`, R14 `memcpy`. -/
def LS1 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m.dmem (L1 r) ∧ Run.RegIs m .r15 r.sigPtr ∧ Run.RegIs m .rbx (r.off 352) ∧
    Run.RegIs m .r14 (Labels.label "memcpy").toBitVec

end

public section

/-- Decides the first layer's facts' checks. -/
macro "facts_dec'" : tactic => `(tactic| (
  simp only [L1, L0p, L0c, L0, base3, List.cons_append, List.nil_append, List.singleton_append]
  facts_dec))

theorem regIs_saved {m₁ m₂ : MachineData} (hS : Saved m₁ m₂) {x : Reg64}
    (hx : calleeSaved x = true) {v : BitVec 64} (h : Run.RegIs m₁ x v) : Run.RegIs m₂ x v :=
  (hS.1 x hx).trans h

theorem low4_saved {m₁ m₂ : MachineData} (hS : Saved m₁ m₂) {x : Reg64}
    (hx : calleeSaved x = true) {bs : List UInt8} (h : Low4 (reg m₁ x) bs) : Low4 (reg m₂ x) bs :=
  h.of_eq (hS.1 x hx)

variable (r : Run) [Host]

/-- Layer `l`'s counter bytes loaded from region 4 (`sigPtr`). -/
theorem low4_sig_counter {m : MachineData} (hpre : r.Pre) (hS : SameOutside r.m0.dmem m.dmem r.StackArea)
    {off : Nat} (hoff : off + 4 ≤ 9930) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    Low4 ((envExt m (regsSig r) vars ret).load 4 off 4) (slice r.sigB off 4) := by
  refine Low4.load (length_slice (by rw [r.hsig]; omega)) ?_
  simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hS hoff

/-- **`b5` to `b8`**: scratch zeroed, counter 0 spilled at `64`, chain values at `10112`. -/
theorem layer0_a (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : OS r 28 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b9Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L0c r) ∧
      BytesAt st.data.dmem (r.off 10112) (slice r.sigB 5566 1296) ∧
      Run.RegIs st.data .r15 r.sigPtr ∧ Run.RegIs st.data .rbx (r.off 352) ∧
      Run.RegIs st.data .r12 (r.off 10112) ∧
      Run.RegIs st.data .r14 (Labels.label "memcpy").toBitVec) ⟨m, r.pc b5Offset⟩ := by
  obtain ⟨hF, hfa, hop, h15, -, -, -, -⟩ := h
  have hL : Facts r m.dmem (L0 r) := by
    rw [L0, facts_append]
    exact ⟨hfa, ⟨by unfold opens; rw [length_openingsB r.hsig le_rfl], hop⟩, trivial⟩
  -- `b5`: memset(352, 0, 324)
  refine memset_block r hp hpre hc b5_in_code (jn := b6Offset) rfl run_b5 (by decide) rfl hF trivial
    (a := 352) (n := 324) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide), fun m₂ hF₂ hS hout hc₁ ↦ ?_⟩
  have hL₂ := Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout
    (Facts.of_block r rfl hm₁ hL (by facts_dec')) (by facts_dec')
  have h15₂ := regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15)
  have hbx₂ := regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)
  have h14₂ := regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans rfl : Run.RegIs m₁ .r14 0)
  -- `b6`: spill counter 0 from `5562(%r15)` to `64(%rsp)`
  have hk6 : b6.IsInfixAt (Host.prog) (r.k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := wfSig r hpre hF₂.2.2.2 hF₂.2.2.1 (fun _ ↦ 0) 0
  have hm₀ := match_sig r hpre hF₂ h15₂ (k := []) (vars := fun _ ↦ 0) (ret := 0) trivial
  refine exec_then_ro hk6 run_b6 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hreg := keepsRegs_regs (rs := [.rsp, .r15, .rbx, .r14]) hm₀ hm' (by decide)
  have hF₃ : r.Frame st.data := frame_of_block r hpre hF₂ rfl rfl hm' hwf rfl (by decide)
  have hc0 : BytesAt st.data.dmem (r.off 64) (slice r.sigB 5562 4) :=
    copy hm' (r := 0) (o := 64) (r' := 4) (o' := 5562) (n := 4) rfl (by decide) (by decide)
      (length_slice (by rw [r.hsig]; decide))
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF₂.2.2.1 (k := 5562) (n := 4) (by decide))
  have hL₃ : Facts r st.data.dmem (L0c r) := by
    rw [L0c, facts_append]
    exact ⟨Facts.of_block r rfl hm' hL₂ (by facts_dec'), ⟨length_slice (by rw [r.hsig]; decide), hc0⟩, trivial⟩
  have hpc' : st.pc = r.pc b7Offset := pc_next r hpc rfl
  obtain ⟨m₃, pc⟩ := st
  simp only at hpc'
  subst hpc'
  simp only at hF₃ hL₃ hreg
  -- `b7`: copy 1296 chain bytes from `sigPtr + 5566` to `14508(%rsp)`
  refine Eventually.bind (sig_loop r hp hpre b7_in_code (jn := b8Offset) rfl (hp.label label_3_at)
    .r14 5566 (by decide) run_b7 rfl (by decide) (by decide)
    (rs := [.rsp, .r15, .rbx]) (by decide) (by simp) (by simp) (L := L0c r) (by facts_dec')
    (P := fun m ↦ Run.RegIs m .rbx (r.off 352))
    (fun m m' he h1 ↦ (he .rbx (by simp)).trans h1)
    ⟨hF₃, hL₃, (hreg .r15 (by simp)).trans h15₂, (hreg .r14 (by simp)).trans h14₂,
      (hreg .rbx (by simp)).trans hbx₂⟩)
    fun ⟨m₄, pc⟩ ⟨hpc, hF₄, hL₄, hcv, h15₄, hbx₄⟩ ↦ ?_
  simp only at hpc
  subst hpc
  -- `b8`: memcpy(10112, 14508, 1296)
  refine memcpy_pure r hp hpre hc b8_in_code (jn := b9Offset) rfl run_b8 (by decide) rfl hF₄ trivial
    hL₄ (by facts_dec') (a := 10112) (s := 14508) (n := 1296) (by facts_dec') hcv
    (length_slice (by rw [r.hsig]; decide)) (by decide) (by decide) (by decide) (by decide)
    fun m₅ hm₅ ↦ ⟨regIs_ptr0 r rfl hm₅ rfl, regIs_ptr0 r rfl hm₅ rfl, rdx_lit hm₅ rfl (by decide),
      fun m₆ hF₆ hS hL₆ hB ↦ .done _ ⟨rfl, hF₆, hL₆, hB,
        regIs_saved hS rfl ((hm₅.regs .r15 _ rfl).trans h15₄),
        regIs_saved hS rfl ((hm₅.regs .rbx _ rfl).trans hbx₄),
        regIs_saved hS rfl (regIs_ptr0 r rfl hm₅ (y := .r12) rfl),
        regIs_saved hS rfl (hm₅.regs .r14 _ rfl)⟩⟩

/-- **`b9` to `b13`**: layer 0's path at `208`, its chain values at `8816`. -/
theorem layer0_b (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L0c r) ∧
      BytesAt m.dmem (r.off 10112) (slice r.sigB 5566 1296) ∧
      Run.RegIs m .r15 r.sigPtr ∧ Run.RegIs m .rbx (r.off 352) ∧
      Run.RegIs m .r12 (r.off 10112) ∧ Run.RegIs m .r14 (Labels.label "memcpy").toBitVec) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b14Offset ∧ LS1 r st.data) ⟨m, r.pc b9Offset⟩ := by
  obtain ⟨hF, hL, hcv, h15, hbx, h12, h14⟩ := h
  have hl : (slice r.sigB 5566 1296).length = 1296 := length_slice (by rw [r.hsig]; decide)
  -- `b9`: path to `208`, chain values to `1976`
  refine memcpy_block_sig r hp hpre hc b9_in_code (jn := b10Offset) rfl run_b9 (by decide) rfl hF h15
    ⟨h12.trans (eval_base r rfl 10112).symm, h14, trivial⟩ (a := 1976) (s := 10112) (n := 1296)
    (by decide) (by decide) (by decide) fun m₁ hm₁ ↦
    ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hpath : BytesAt m₁.dmem (r.off 208) (slice r.sigB 6862 144) :=
    copy hm₁ (r := 0) (o := 208) (r' := 4) (o' := 6862) (n := 144) rfl (by decide) (by decide)
      (length_slice (by rw [r.hsig]; decide))
      (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 6862) (n := 144) (by decide))
  have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec')
  have hcv₁ := bytesAt_of_block r rfl hm₁ hcv (N := 1296) (by decide) hl.le (by decide)
  have hL₂ : Facts r m₂.dmem (L0p r) := by
    rw [L0p, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec'),
      ⟨length_slice (by rw [r.hsig]; decide), r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout
        (by rw [length_slice (by rw [r.hsig]; decide)]; decide)
        (by left; rw [length_slice (by rw [r.hsig]; decide)]; decide) hpath⟩, trivial⟩
  have hB' : BytesAt m₂.dmem (r.off 1976) (slice r.sigB 5566 1296) := by
    rwa [← hl, bytesOf_of_bytesAt hcv₁] at hB
  have h15₂ := regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]) : Run.RegIs m₁ .r15 r.sigPtr)
  have hbx₂ := regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hbx)
  have h14₂ := regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec)
  have h12₂ := regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r12) rfl)
  have h13₂ := regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r13) rfl)
  -- `b10`: to `24440`
  refine memcpy_pure r hp hpre hc b10_in_code (jn := b11Offset) rfl run_b10 (by decide) rfl hF₂
    ⟨h13₂.trans (eval_base r rfl 1976).symm, h14₂, trivial⟩ hL₂ (by facts_dec') (a := 24440) (s := 1976)
    (n := 1296) (by facts_dec') hB' hl (by decide) (by decide) (by decide) (by decide)
    fun m₃ hm₃ ↦ ⟨regIs_ptr0 r rfl hm₃ rfl, regIs_ptr0 r rfl hm₃ rfl, rdx_lit hm₃ rfl (by decide),
      fun m₄ hF₄ hS₄ hL₄ hB₄ ↦ ?_⟩
  have h15₄ := regIs_saved hS₄ rfl ((hm₃.regs .r15 _ rfl).trans h15₂)
  have hbx₄ := regIs_saved hS₄ rfl ((hm₃.regs .rbx _ rfl).trans hbx₂)
  have h14₄ := regIs_saved hS₄ rfl (hm₃.regs .r14 _ rfl : Run.RegIs m₃ .r14 (Labels.label "memcpy").toBitVec)
  have h12₄ := regIs_saved hS₄ rfl (regIs_ptr0 r rfl hm₃ (y := .r12) rfl)
  -- `b11`: to `13208`
  refine memcpy_pure r hp hpre hc b11_in_code (jn := b12Offset) rfl run_b11 (by decide) rfl hF₄
    ⟨h12₄.trans (eval_base r rfl 24440).symm, h14₄, trivial⟩ hL₄ (by facts_dec') (a := 13208) (s := 24440)
    (n := 1296) (by facts_dec') hB₄ hl (by decide) (by decide) (by decide) (by decide)
    fun m₅ hm₅ ↦ ⟨regIs_ptr0 r rfl hm₅ rfl, regIs_ptr0 r rfl hm₅ rfl, rdx_lit hm₅ rfl (by decide),
      fun m₆ hF₆ hS₆ hL₆ hB₆ ↦ ?_⟩
  have h15₆ := regIs_saved hS₆ rfl ((hm₅.regs .r15 _ rfl).trans h15₄)
  have hbx₆ := regIs_saved hS₆ rfl ((hm₅.regs .rbx _ rfl).trans hbx₄)
  have h14₆ := regIs_saved hS₆ rfl (hm₅.regs .r14 _ rfl : Run.RegIs m₅ .r14 (Labels.label "memcpy").toBitVec)
  have h13₆ := regIs_saved hS₆ rfl (regIs_ptr0 r rfl hm₅ (y := .r13) rfl)
  -- `b12`: to `680`
  refine memcpy_pure r hp hpre hc b12_in_code (jn := b13Offset) rfl run_b12 (by decide) rfl hF₆
    ⟨h13₆.trans (eval_base r rfl 13208).symm, h14₆, trivial⟩ hL₆ (by facts_dec') (a := 680) (s := 13208)
    (n := 1296) (by facts_dec') hB₆ hl (by decide) (by decide) (by decide) (by decide)
    fun m₇ hm₇ ↦ ⟨regIs_ptr0 r rfl hm₇ rfl, regIs_ptr0 r rfl hm₇ rfl, rdx_lit hm₇ rfl (by decide),
      fun m₈ hF₈ hS₈ hL₈ hB₈ ↦ ?_⟩
  have h15₈ := regIs_saved hS₈ rfl ((hm₇.regs .r15 _ rfl).trans h15₆)
  have hbx₈ := regIs_saved hS₈ rfl ((hm₇.regs .rbx _ rfl).trans hbx₆)
  have h14₈ := regIs_saved hS₈ rfl (hm₇.regs .r14 _ rfl : Run.RegIs m₇ .r14 (Labels.label "memcpy").toBitVec)
  have h12₈ := regIs_saved hS₈ rfl (regIs_ptr0 r rfl hm₇ (y := .r12) rfl)
  -- `b13`: to `8816`
  refine memcpy_pure r hp hpre hc b13_in_code (jn := b14Offset) rfl run_b13 (by decide) rfl hF₈
    ⟨h12₈.trans (eval_base r rfl 680).symm, h14₈, trivial⟩ hL₈ (by facts_dec') (a := 8816) (s := 680)
    (n := 1296) (by facts_dec') hB₈ hl (by decide) (by decide) (by decide) (by decide)
    fun m₉ hm₉ ↦ ⟨regIs_ptr0 r rfl hm₉ rfl, regIs_ptr0 r rfl hm₉ rfl, rdx_lit hm₉ rfl (by decide),
      fun m₁₀ hF₁₀ hS₁₀ hL₁₀ hB₁₀ ↦ .done _ ⟨rfl, hF₁₀, ?_,
        regIs_saved hS₁₀ rfl ((hm₉.regs .r15 _ rfl).trans h15₈),
        regIs_saved hS₁₀ rfl ((hm₉.regs .rbx _ rfl).trans hbx₈),
        regIs_saved hS₁₀ rfl (hm₉.regs .r14 _ rfl)⟩⟩
  rw [L1, ← List.singleton_append, ← List.append_assoc, facts_append]
  exact ⟨hL₁₀, ⟨hl, hB₁₀⟩, trivial⟩

/-- **The first layer**: from `OS 28` at `b5` to `LS1` at `b14`. -/
theorem layer0_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : OS r 28 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b14Offset ∧ LS1 r st.data) ⟨m, r.pc b5Offset⟩ :=
  Eventually.bind (layer0_a r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ by
    simp only at hpc
    subst hpc
    exact layer0_b r hp hpre hc h

end

end NativeRustcX64.SphincsVerifyProof.Parse
