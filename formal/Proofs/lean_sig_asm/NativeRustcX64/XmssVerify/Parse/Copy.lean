module

public import NativeRustcX64.XmssVerify.Parse.Loop
public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names

/-!
# The parse, part 3: the parsed signature assembled (`b2`, `b3`, x86-64)

`b2` copies the 32 path nodes (the signature's `1624`, RDX and RAX) to `1136`, loads `be32(e)`
from `12` into RBP, stores it byte-swapped, `e`'s little-endian bytes, at `276` and `6576`, copies
the randomizer (the signature's `4`, R13) to `6580`, loads `memcpy` into R14 and calls
`memcpy(4976, 2736, 1600)`: the chain values (`assemble_chains`, `LS3` at `b3`). `b3` calls `memcpy(4336, 1136, 640)`: the path (`assemble_path`, `LS4` at `b4`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- What the parse keeps from `b2`'s call on: `Keep`, the leaf index at `6576`, the randomizer
at `6580`, the leaf index again at `276`. -/
def Keep2 (r : Run) (d : DataMem) : Prop :=
  Keep r d ∧ BytesAt d (r.off 6576) (u32Bytes r.e) ∧ BytesAt d (r.off 6580) (slice r.sigB 4 20) ∧
    BytesAt d (r.off 276) (u32Bytes r.e)

/-- **At `b3`**: the chain values at `4976`, the path at `1136`; the registers `Regs`, RBP
`be32(e)`, R14 `memcpy`. -/
def LS3 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Keep2 r m.dmem ∧ BytesAt m.dmem (r.off 4976) (slice r.sigB 24 1600) ∧
    BytesAt m.dmem (r.off 1136) (slice r.sigB 1624 640) ∧ Regs r m ∧ Run.RegIs m .rbp r.beReg ∧
    Run.RegIs m .r14 (Labels.label "memcpy").toBitVec

/-- **At `b4`**: the chain values at `4976`, the path at `4336`; the registers of `LS3`. -/
def LS4 (r : Run) [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ Keep2 r m.dmem ∧ BytesAt m.dmem (r.off 4976) (slice r.sigB 24 1600) ∧
    BytesAt m.dmem (r.off 4336) (slice r.sigB 1624 640) ∧ Regs r m ∧ Run.RegIs m .rbp r.beReg ∧
    Run.RegIs m .r14 (Labels.label "memcpy").toBitVec

end

public section

/-- **`be32(e)` in RBP**: `movl 12(%rsp), %ebp` loads `r.beReg`. -/
theorem load_beReg (r : Run) [Labels] {m : MachineData}
    (h : BytesAt m.dmem (r.off 12) (be32 r.e)) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Sym.load 0 12 4).eval (envIn r m vars ret) = r.beReg := by
  show Env.load _ 0 12 4 = _
  rw [Env.load_of_bytesAt (by simp [be32, length_u32Bytes]) h, ofBytes_natCast, BitVec.ofInt_natCast,
    natOfBytes_eq_leNat]
  rfl

/-- `b2` ends where `b3` starts. -/
theorem b2_end : b2Offset + b2.length = b3Offset := by native_decide

variable (r : Run) [Host]

/-- **`b2`**: the path to `1136`, the leaf index to `6576`, the randomizer to `6580`, then
`memcpy(4976, 2736, 1600)`: `LS3` at `b3`. -/
theorem assemble_chains (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS2 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b3Offset ∧ LS3 r st.data)
      ⟨m, r.pc b2Offset⟩ := by
  obtain ⟨hF, ⟨h160, h12e, h16⟩, hch, hax, hdx, h13, h12, hbx, h15⟩ := h
  have hl : ∀ {o n : Nat}, o + n ≤ 2264 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hsig : ∀ o n, o + n ≤ 2264 →
      BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 o) (slice r.sigB o n) :=
    fun o n h ↦ bytesAt_slice (r.sig_at hpre hF.2.2.1) o n (by rw [r.hsig]; exact h)
  have hk : b2.IsInfixAt Host.prog (r.k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := wfIn r hpre hF.2.2.2 hF.2.2.1 (fun _ ↦ 0) (r.pc b3Offset).toBitVec
  have hm := match_sig r hpre hF (vars := fun _ ↦ 0) (ret := (r.pc b3Offset).toBitVec)
    (k := [(.rax, .ptr 5 1544), (.rdx, .ptr 5 1624), (.r13, .ptr 5 0)])
    ⟨hax.trans (by rw [eval_ptr rfl]; simp), hdx.trans (by rw [eval_ptr rfl]; simp),
      h13.trans (by rw [eval_ptr rfl]; simp), trivial⟩
  refine exec_then_ro hk run_b2 hwf (fun _ _ ↦ by rw [Nat.add_assoc, b2_end]; rfl) hm
    fun st hm₁ hpc ↦ ?_
  have hc₁ := atCall_of_block r hpre hF rfl rfl hm₁ hwf rfl (by native_decide)
  -- the bytes after the block
  have h160₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by rw [length_keyMem]; omega) h160
    (by rw [length_keyMem]; native_decide)
  have h12₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by simp [be32, length_u32Bytes]) h12e
    (by simp only [be32, List.length_reverse, length_u32Bytes]; native_decide)
  have h16₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by rw [length_wordBytes]; omega) h16
    (by rw [length_wordBytes]; native_decide)
  have hch₁ := bytesAt_of_block r hpre rfl rfl hm₁ hwf (by rw [hl (by omega)]; omega) hch
    (by rw [hl (by omega)]; native_decide)
  have hpath₁ : BytesAt st.data.dmem (r.off 1136) (slice r.sigB 1624 640) :=
    bytesAt_copiesLoads hm₁ (r := 0) (o := 1136) (r' := 5) (o' := 1624) (n := 640) rfl (by native_decide)
      (by native_decide) (hl (by omega)) (hsig 1624 640 (by omega))
  have hrand₁ : BytesAt st.data.dmem (r.off 6580) (slice r.sigB 4 20) :=
    bytesAt_copiesLoads hm₁ (r := 0) (o := 6580) (r' := 5) (o' := 4) (n := 20) rfl (by native_decide)
      (by native_decide) (hl (by omega)) (hsig 4 20 (by omega))
  have hbe : (List.range 4).map (byteOf ((Sym.load 0 12 4).eval
      (envIn r m (fun _ ↦ 0) (r.pc b3Offset).toBitVec))) = be32 r.e := by
    apply List.ext_getElem (by simp [be32, length_u32Bytes])
    intro t ht _
    simp only [List.length_map, List.length_range] at ht
    simp only [List.getElem_map, List.getElem_range]
    show byteOf (Env.load _ 0 12 4) t = _
    rw [byteOf_load ht (by native_decide)]
    show (m.dmem.get? (r.off (12 + t))).getD 0 = _
    rw [← Run.off_add, h12e t (by simp [be32, length_u32Bytes, ht])]
    rfl
  have he : ∀ {o}, BytesAt st.data.dmem (r.base + BitVec.ofNat 64 o) ((List.range 4).map (byteOf
      ((Sym.un .trunc .W32 (.un .bswap .W32 (.load 0 12 4))).eval
        (envIn r m (fun _ ↦ 0) (r.pc b3Offset).toBitVec)))) →
      BytesAt st.data.dmem (r.off o) (u32Bytes r.e) := fun h ↦ by
    rwa [show (Sym.un .trunc .W32 (.un .bswap .W32 (.load 0 12 4))).eval _ =
        UnOp.apply .trunc .W32 (bswapW .W32 ((Sym.load 0 12 4).eval
          (envIn r m (fun _ ↦ 0) (r.pc b3Offset).toBitVec))) from rfl,
      bswap_reverse, hbe, be32, List.reverse_reverse] at h
  have he₁ := he (bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) (o := 6576)
    (n := 4) rfl (by native_decide) (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 12 4))) (by native_decide))
  have h276₁ := he (bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) (o := 276)
    (n := 4) rfl (by native_decide) (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 12 4))) (by native_decide))
  -- the call
  have h0 : Run.RegIs st.data .rdi (r.off 4976) := (hm₁.regs .rdi _ rfl).trans (eval_base r rfl _)
  have h1 : Run.RegIs st.data .rsi (r.off 2736) := (hm₁.regs .rsi _ rfl).trans (eval_base r rfl _)
  have h2 : (reg st.data .rdx).toNat = 1600 := toNat_of_lit hm₁ rfl (by native_decide)
  refine call_then hpc hc.memcpy (r.memcpy_pre hpre hc₁ h0 h1 h2 (by omega) (by omega) (by omega))
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6648 →
      (o + bs.length ≤ 4976 ∨ 4976 + 1600 ≤ o) → BytesAt st.data.dmem (r.off o) bs →
      BytesAt m₂.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hc₁ (by omega) (Nat.zero_le _) hout ho hd h
  have hcv := bytesOf_of_bytesAt hch₁
  rw [hl (by omega)] at hcv
  rw [hcv] at hB
  have saved : ∀ {y : Reg64} {v : BitVec 64}, calleeSaved y = true → Run.RegIs st.data y v →
      Run.RegIs m₂ y v := fun hy h ↦ RegIs.of_saved hS hy h
  refine .done _ ⟨by rw [Nat.add_assoc, b2_end]; rfl,
    r.frame_of_call hpre hc₁ hS hsp₂ (by omega) (Nat.zero_le _) hout,
    ⟨⟨keep (by rw [length_keyMem]; omega) (by rw [length_keyMem]; omega) h160₁,
        keep (by simp [be32, length_u32Bytes]) (by simp [be32, length_u32Bytes]) h12₁,
        keep (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; omega) h16₁⟩,
      keep (by rw [length_u32Bytes]; omega) (by rw [length_u32Bytes]; omega) he₁,
      keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hrand₁,
      keep (by rw [length_u32Bytes]; omega) (by rw [length_u32Bytes]; omega) h276₁⟩,
    hB, keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hpath₁,
    ⟨saved rfl ((hm₁.regs .r13 _ rfl).trans (by rw [eval_ptr rfl]; simp)),
      saved rfl ((hm₁.regs .r12 _ rfl).trans h12), saved rfl ((hm₁.regs .rbx _ rfl).trans hbx),
      saved rfl ((hm₁.regs .r15 _ rfl).trans h15)⟩,
    saved rfl ((hm₁.regs .rbp _ rfl).trans (load_beReg r h12e)),
    saved rfl (regIs_label hm₁ rfl)⟩

/-- **`b3`**: `memcpy(4336, 1136, 640)`: `LS4` at `b4`. -/
theorem assemble_path (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS3 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b4Offset ∧ LS4 r st.data)
      ⟨m, r.pc b3Offset⟩ := by
  obtain ⟨hF, ⟨⟨h160, h12e, h16⟩, he, hrand, h276⟩, hch, hpath, ⟨h13, h12, hbx, h15⟩, hbp, h14⟩ := h
  have hl : ∀ {o n : Nat}, o + n ≤ 2264 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hk : b3.IsInfixAt Host.prog (r.k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b4Offset).toBitVec
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := (r.pc b4Offset).toBitVec)
    (known := [(.r14, .label "memcpy")]) (labels := []) (bounds := []) (aliases := [])
    ⟨h14, trivial⟩ trivial trivial trivial
  refine exec_then hk run_b3 hwf (fun _ _ ↦ by simp only [Run.pc, Nat.add_assoc]; rfl) hm
    fun st hm₁ hpc ↦ ?_
  have hc₁ := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by native_decide)
  have kept : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6648 → BytesAt m.dmem (r.off o) bs →
      Run.noWriteIn _ o bs.length = true → BytesAt st.data.dmem (r.off o) bs :=
    fun ho h hn ↦ r.bytesAt_kept hpre hm₁ hwf ho h hn
  have hpath₁ := kept (by rw [hl (by omega)]; omega) hpath (by rw [hl (by omega)]; native_decide)
  have h0 : Run.RegIs st.data .rdi (r.off 4336) := regIs_ptr hm₁ rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1136) := regIs_ptr hm₁ rfl
  have h2 : (reg st.data .rdx).toNat = 640 := toNat_of_lit hm₁ rfl (by native_decide)
  refine call_then hpc hc.memcpy (r.memcpy_pre hpre hc₁ h0 h1 h2 (by omega) (by omega) (by omega))
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6648 →
      (o + bs.length ≤ 4336 ∨ 4336 + 640 ≤ o) → BytesAt m.dmem (r.off o) bs →
      Run.noWriteIn _ o bs.length = true → BytesAt m₂.dmem (r.off o) bs :=
    fun ho hd h hn ↦ r.bytesAt_of_call hpre hc₁ (by omega) (Nat.zero_le _) hout ho hd (kept ho h hn)
  have hpv := bytesOf_of_bytesAt hpath₁
  rw [hl (by omega)] at hpv
  rw [hpv] at hB
  refine .done _ ⟨by simp only [Run.pc, Nat.add_assoc]; rfl,
    r.frame_of_call hpre hc₁ hS hsp₂ (by omega) (Nat.zero_le _) hout,
    ⟨⟨keep (by rw [length_keyMem]; omega) (by rw [length_keyMem]; omega) h160
          (by rw [length_keyMem]; native_decide),
        keep (by simp [be32, length_u32Bytes]) (by simp [be32, length_u32Bytes]) h12e
          (by simp only [be32, List.length_reverse, length_u32Bytes]; native_decide),
        keep (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; omega) h16
          (by rw [length_wordBytes]; native_decide)⟩,
      keep (by rw [length_u32Bytes]; omega) (by rw [length_u32Bytes]; omega) he
        (by rw [length_u32Bytes]; native_decide),
      keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hrand
        (by rw [hl (by omega)]; native_decide),
      keep (by rw [length_u32Bytes]; omega) (by rw [length_u32Bytes]; omega) h276
        (by rw [length_u32Bytes]; native_decide)⟩,
    keep (by rw [hl (by omega)]; omega) (by rw [hl (by omega)]; omega) hch
      (by rw [hl (by omega)]; native_decide), hB,
    ⟨RegIs.of_saved hS rfl (regIs_reg hm₁ rfl h13), RegIs.of_saved hS rfl (regIs_reg hm₁ rfl h12),
      RegIs.of_saved hS rfl (regIs_reg hm₁ rfl hbx),
      RegIs.of_saved hS rfl (regIs_reg hm₁ rfl h15)⟩,
    RegIs.of_saved hS rfl (regIs_reg hm₁ rfl hbp),
    RegIs.of_saved hS rfl (regIs_label hm₁ rfl)⟩

end

end NativeRustcX64.XmssVerifyProof.Parse
