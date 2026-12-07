module

public import NativeRustcX64.XmssVerify.Parse.Loop
public import NativeRustcX64.Code.Common.Memcpy.Names

/-!
# The parse, part 3: the parsed signature assembled (`b2`, `b3`, x86-64)

`b2` copies the 32 path nodes (the signature's `1044`, RSI and RAX) to `280`, stores the leaf
index (R13's low 4 bytes) at `4364`, RBX `4348`, copies the randomizer (the signature's `4`) to
`4348`, loads `memcpy` into R15 and calls `memcpy(2812, 1776, 1024)`: the chain values
(`assemble_chains`, `LS3` at `b3`). `b3` calls `memcpy(3836, 280, 512)`: the path
(`assemble_path`, `LS4` at `b4`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- What the parse keeps from `b2`'s call on: `Keep`, the randomizer at `4348`, the leaf index at
`4364`. -/
def Keep2 (r : Run) (d : DataMem) : Prop :=
  Keep r d ∧ BytesAt d (r.off 4348) (slice r.sigB 4 16) ∧ BytesAt d (r.off 4364) (u32Bytes r.e)

/-- **At `b3`**: the chain values at `2812`, the path at `280`; R13 the leaf index, RBP `96`,
RBX `4348`, R15 `memcpy`. -/
def LS3 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Keep2 r m.dmem ∧ BytesAt m.dmem (r.off 2812) (slice r.sigB 20 1024) ∧
    BytesAt m.dmem (r.off 280) (slice r.sigB 1044 512) ∧ Run.RegIs m .r13 r.eReg ∧
    Run.RegIs m .rbp (r.off 96) ∧ Run.RegIs m .rbx (r.off 4348) ∧
    Run.RegIs m .r15 (Labels.label "memcpy").toBitVec

/-- **At `b4`**: the chain values at `2812`, the path at `3836`; the registers of `LS3`. -/
def LS4 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Keep2 r m.dmem ∧ BytesAt m.dmem (r.off 2812) (slice r.sigB 20 1024) ∧
    BytesAt m.dmem (r.off 3836) (slice r.sigB 1044 512) ∧ Run.RegIs m .r13 r.eReg ∧
    Run.RegIs m .rbp (r.off 96) ∧ Run.RegIs m .rbx (r.off 4348) ∧
    Run.RegIs m .r15 (Labels.label "memcpy").toBitVec

end

public section

/-- `b2` ends where `b3` starts. -/
theorem b2_end : b2Offset + b2.length = b3Offset := by decide +kernel

variable (r : Run) [Host]

/-- **`b2`**: the path to `280`, the leaf index and the randomizer to `4348`, then
`memcpy(2812, 1776, 1024)`: `LS3` at `b3`. -/
theorem assemble_chains (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b3Offset ∧ LS3 r st.data)
      ⟨m, r.pc b2Offset⟩ := by
  obtain ⟨hF, ⟨h8, h80⟩, hch, hsi, hax, hdx, h13, hbp⟩ := h
  have hl : ∀ {o n : Nat}, o + n ≤ 1556 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hsig : ∀ o n, o + n ≤ 1556 →
      BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 o) (slice r.sigB o n) :=
    fun o n h ↦ bytesAt_slice (r.sig_at hpre hF.2.2.1) o n (by rw [r.hsig]; exact h)
  have hk : b2.IsInfixAt Host.prog (r.k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := wfIn r hpre hF.2.2.2 hF.2.2.1 (fun _ ↦ 0) (r.pc b3Offset).toBitVec
  have hm := match_sig r hpre hF (vars := fun _ ↦ 0) (ret := (r.pc b3Offset).toBitVec)
    (k := [(.rsi, .ptr 5 1044), (.rax, .ptr 5 980), (.rdx, .ptr 5 0)])
    ⟨hsi.trans (by rw [eval_ptr rfl]; rfl), hax.trans (by rw [eval_ptr rfl]; rfl),
      hdx.trans (by rw [eval_ptr rfl]; simp), trivial⟩
  refine exec_then_ro hk run_b2 hwf (fun _ _ ↦ by rw [Nat.add_assoc, b2_end]; rfl) hm
    fun st hm₁ hpc ↦ ?_
  have hc₁ := atCall_of_block r hpre hF rfl rfl hm₁ hwf rfl (by decide)
  -- the bytes after the block
  have h8₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by rw [length_wordBytes]; omega) h8
    (by rw [length_wordBytes]; decide)
  have h80₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by rw [r.hpk]; omega) h80
    (by rw [r.hpk]; decide)
  have hch₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by rw [hl (by omega)]; omega) hch
    (by rw [hl (by omega)]; decide)
  have hpath₁ : BytesAt st.data.dmem (r.off 280) (slice r.sigB 1044 512) :=
    copy hm₁ (r := 0) (o := 280) (r' := 5) (o' := 1044) (n := 512) rfl (by decide)
      (by decide +kernel) (hl (by omega)) (hsig 1044 512 (by omega))
  have hrand₁ : BytesAt st.data.dmem (r.off 4348) (slice r.sigB 4 16) :=
    copy hm₁ (r := 0) (o := 4348) (r' := 5) (o' := 4) (n := 16) rfl (by decide)
      (by decide) (hl (by omega)) (hsig 4 16 (by omega))
  have he₁ : BytesAt st.data.dmem (r.off 4364) (u32Bytes r.e) := by
    have := bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) (o := 4364) (n := 4)
      rfl
      (by decide) (v := .un .trunc .W32 (.reg .r13)) (by decide)
    rwa [show (Sym.un .trunc .W32 (.reg .r13)).eval (envIn r m (fun _ ↦ 0)
        (r.pc b3Offset).toBitVec) = UnOp.apply .trunc .W32 r.eReg from
      congrArg (UnOp.apply .trunc .W32) h13, Run.eReg, bytes_trunc] at this
  -- the call
  have h0 : Run.RegIs st.data .rdi (r.off 2812) := (hm₁.regs .rdi _ rfl).trans (eval_base r rfl _)
  have h1 : Run.RegIs st.data .rsi (r.off 1776) := (hm₁.regs .rsi _ rfl).trans (eval_base r rfl _)
  have h2 : (reg st.data .rdx).toNat = 1024 := toNat_of_lit hm₁ rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hc₁ h0 h1 h2 (by omega) (by omega) (by omega))
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 →
      (o + bs.length ≤ 2812 ∨ 2812 + 1024 ≤ o) → BytesAt st.data.dmem (r.off o) bs →
      BytesAt m₂.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hc₁ (by omega) (Nat.zero_le _) hout ho hd h
  have hcv := bytesOf_of_bytesAt hch₁
  rw [hl (by omega)] at hcv
  rw [hcv] at hB
  refine .done _ ⟨by rw [Nat.add_assoc, b2_end]; rfl,
    r.frame_of_call hpre hc₁ hS hsp₂ (by omega) (Nat.zero_le _) hout,
    ⟨⟨keep (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; omega) h8₁,
      keep (by rw [r.hpk]; omega) (by rw [r.hpk]; omega) h80₁⟩,
      keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hrand₁,
      keep (by rw [length_u32Bytes]; omega) (by rw [length_u32Bytes]; omega) he₁⟩,
    hB, keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hpath₁,
    RegIs.of_saved hS rfl ((hm₁.regs .r13 _ rfl).trans h13),
    RegIs.of_saved hS rfl ((hm₁.regs .rbp _ rfl).trans hbp),
    RegIs.of_saved hS rfl ((hm₁.regs .rbx _ rfl).trans (eval_base r rfl _)),
    RegIs.of_saved hS rfl (regIs_label hm₁ rfl)⟩

/-- **`b3`**: `memcpy(3836, 280, 512)`: `LS4` at `b4`. -/
theorem assemble_path (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS3 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b4Offset ∧ LS4 r st.data)
      ⟨m, r.pc b3Offset⟩ := by
  obtain ⟨hF, ⟨⟨h8, h80⟩, hrand, he⟩, hch, hpath, h13, hbp, hbx, h15⟩ := h
  have hl : ∀ {o n : Nat}, o + n ≤ 1556 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hk : b3.IsInfixAt Host.prog (r.k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b4Offset).toBitVec
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := (r.pc b4Offset).toBitVec)
    (known := [(.r15, .label "memcpy")]) (labels := []) (bounds := []) (aliases := [])
    ⟨h15, trivial⟩ trivial trivial trivial
  refine exec_then hk run_b3 hwf (fun _ _ ↦ by simp only [Run.pc, Nat.add_assoc]; rfl) hm
    fun st hm₁ hpc ↦ ?_
  have hc₁ := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by decide)
  have kept : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 → BytesAt m.dmem (r.off o) bs →
      Run.noWriteIn _ o bs.length = true → BytesAt st.data.dmem (r.off o) bs :=
    fun ho h hn ↦ r.bytesAt_kept hpre hm₁ hwf ho h hn
  have hpath₁ := kept (by rw [hl (by omega)]; omega) hpath (by rw [hl (by omega)]; decide)
  have h0 : Run.RegIs st.data .rdi (r.off 3836) := regIs_ptr hm₁ rfl
  have h1 : Run.RegIs st.data .rsi (r.off 280) := regIs_ptr hm₁ rfl
  have h2 : (reg st.data .rdx).toNat = 512 := toNat_of_lit hm₁ rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hc₁ h0 h1 h2 (by omega) (by omega) (by omega))
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 →
      (o + bs.length ≤ 3836 ∨ 3836 + 512 ≤ o) → BytesAt m.dmem (r.off o) bs →
      Run.noWriteIn _ o bs.length = true → BytesAt m₂.dmem (r.off o) bs :=
    fun ho hd h hn ↦ r.bytesAt_of_call hpre hc₁ (by omega) (Nat.zero_le _) hout ho hd (kept ho h hn)
  have hpv := bytesOf_of_bytesAt hpath₁
  rw [hl (by omega)] at hpv
  rw [hpv] at hB
  refine .done _ ⟨by simp only [Run.pc, Nat.add_assoc]; rfl,
    r.frame_of_call hpre hc₁ hS hsp₂ (by omega) (Nat.zero_le _) hout,
    ⟨⟨keep (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; omega) h8
        (by rw [length_wordBytes]; decide),
      keep (by rw [r.hpk]; omega) (by rw [r.hpk]; omega) h80 (by rw [r.hpk]; decide)⟩,
      keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hrand
        (by rw [hl (by omega)]; decide),
      keep (by rw [length_u32Bytes]; omega) (by rw [length_u32Bytes]; omega) he
        (by rw [length_u32Bytes]; decide)⟩,
    keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hch
      (by rw [hl (by omega)]; decide), hB,
    RegIs.of_saved hS rfl (regIs_reg hm₁ rfl h13), RegIs.of_saved hS rfl (regIs_reg hm₁ rfl hbp),
    RegIs.of_saved hS rfl (regIs_reg hm₁ rfl hbx), RegIs.of_saved hS rfl (regIs_label hm₁ rfl)⟩

end

end NativeRustcX64.XmssVerifyProof.Parse
