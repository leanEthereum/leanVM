module

public import NativeRustcX64.XmssVerify.Digest.Env
public import NativeRustcX64.XmssVerify.Digest.Exec

/-!
# Region 2, the digest: `DigestSpec` (x86-64)

From `AtDigest` at `b4` to `AtCodeword` at `b6`. `b4` builds `R | P | root | FRAME | M` (118 bytes)
at `704` from the input buffers and the framed context's immediates, byte-swaps the leaf index and
`memcpy`s the 118 bytes to `2104`; `b5` stores `be32(e)` after them and at `68` and calls
`keccak256::hash` of the 122 bytes at `2104` into `360`: `message_digest`.
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

public section

section
variable {r : Run} [Labels]

/-- A register `b4` keeps. -/
theorem keep_in {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envIn r m ret) S m') {y : Reg64} (h : S.reg y = some (.reg y)) {v : BitVec 64}
    (hv : Run.RegIs m y v) : Run.RegIs m' y v :=
  (hm.regs y _ h).trans hv

/-- **Bytes `b4` copied by loads** from region `k`. -/
theorem copy_in {m m₁ : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envIn r m ret) S m₁) {o k o' n : Nat} (ho : o + n ≤ frameRegion)
    (hc : copiesLoads S.mem 0 o k o' n = true) {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt m.dmem ((envIn r m ret).base k + BitVec.ofNat 64 o') bs) :
    BytesAt m₁.dmem (r.off o) bs :=
  bytesAt_copiesLoads hm rfl ho hc hl h

omit [Labels] in
/-- The randomizer's 18 bytes. -/
theorem length_randomizer (r : Run) : r.sig.randomizer.length = 18 := by
  simp [Run.sig, Signature.fromBytes, slice, r.hsig]

omit [Labels] in
/-- The key's root, 18 bytes. -/
theorem length_root (r : Run) : r.pk.merkleRoot.length = 18 := by
  simp [Run.pk, PublicKey.fromBytes, r.hpk]

/-- The digest's 118-byte input before `be32(e)`. -/
abbrev input (r : Run) : List UInt8 :=
  r.sig.randomizer ++ r.pp ++ r.pk.merkleRoot ++ frame ++ r.msgB

omit [Labels] in
/-- The digest's input before `be32(e)`: 118 bytes. -/
theorem length_input (r : Run) : (input r).length = 118 := by
  simp [input, length_randomizer, length_pp, length_root, r.hmsg, frame, context]

end

/-- **Region 2, the digest** (x86-64). -/
theorem spec [Host] : DigestSpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, hbx, h12, h13, h14, hbp, h15, hmp⟩ := hA
  have e45 : b4Offset + b4.length = b5Offset := by decide +kernel
  have e56 : b5Offset + b5.length = b6Offset := by decide +kernel
  -- b4: the input at `704`, `memcpy` of it to `2104`
  have hwf := wfIn r hpre hF (r.pc b5Offset).toBitVec
  refine exec_then_ro (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b4 hwf
    (fun _ _ ↦ by show (r.pc b5Offset).toBitVec = _; rw [Run.pc, Nat.add_assoc, e45])
    (match_in r hpre hF _ h12 hbx h13 hmp)
    fun st₁ hm₁ hpc₁ ↦ ?_
  have hc₁ := atCall_in r hpre hF hm₁ hwf rfl rfl
  have hI₁ : r.Inputs st₁.data :=
    ⟨bytesAt_in r hpre hm₁ hwf (by rw [r.hpk]; decide) hI.1 (by rw [r.hpk]; rfl),
      bytesAt_in r hpre hm₁ hwf (by rw [length_sigMem]; decide) hI.2 (by rw [length_sigMem]; rfl)⟩
  have hR : BytesAt st₁.data.dmem (r.off 704) r.sig.randomizer :=
    copy_in hm₁ (k := 5) (o' := 4) (by decide) (by decide +kernel) (length_randomizer r)
      (BytesAt.slice (r.sig_at hpre hF.2.2.1) 4 18)
  have hP : BytesAt st₁.data.dmem (r.off 722) r.pp := by
    have := BytesAt.slice (r.pk_at hpre hF.2.2.1) 18 18
    rw [List.take_of_length_le (by simp [r.hpk])] at this
    exact copy_in hm₁ (k := 4) (o' := 18) (by decide) (by decide +kernel) (length_pp r) this
  have hroot : BytesAt st₁.data.dmem (r.off 740) r.pk.merkleRoot :=
    copy_in hm₁ (k := 4) (o' := 0) (by decide) (by decide +kernel) (length_root r)
      (BytesAt.slice (r.pk_at hpre hF.2.2.1) 0 18)
  have hfr : BytesAt st₁.data.dmem (r.off 758) frame := by
    have w1 := bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) rfl
      (o := 758) (n := 8) (by decide) (v := .lit 5573325903463455232) (by decide +kernel)
    have w2 := bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) rfl
      (o := 766) (n := 8) (by decide) (v := .lit 7510377113547592531) (by decide +kernel)
    have w3 := bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) rfl
      (o := 774) (n := 8) (by decide) (v := .lit 3618490793326162483) (by decide +kernel)
    have w4 := bytesAt_write_val hm₁ (r := 0) (b := r.base) (sz := frameRegion) rfl
      (o := 782) (n := 4) (by decide) (v := .lit 926167380) (by decide +kernel)
    rw [← frame_lits]
    exact BytesAt.cat (BytesAt.cat (BytesAt.cat w1 w2 (by simp)) w3 (by simp)) w4 (by simp)
  have hmsg : BytesAt st₁.data.dmem (r.off 786) r.msgB := by
    have := BytesAt.slice (r.msg_at hpre hF.2.2.1) 0 36
    rw [List.drop_zero, List.take_of_length_le (by simp [r.hmsg])] at this
    exact copy_in hm₁ (k := 6) (o' := 0) (by decide) (by decide +kernel) r.hmsg this
  have hin₁ : BytesAt st₁.data.dmem (r.off 704) (input r) :=
    BytesAt.cat (BytesAt.cat (BytesAt.cat (BytesAt.cat hR hP (by simp [length_randomizer]))
      hroot (by simp [length_randomizer, length_pp])) hfr
      (by simp [length_randomizer, length_pp, length_root])) hmsg
      (by simp [length_randomizer, length_pp, length_root, frame, context])
  have r0 := regIs_in r hm₁ (y := .rdi) (o := 2104) rfl
  have r1 := regIs_in r hm₁ (y := .rsi) (o := 704) rfl
  have r2 : (reg st₁.data .rdx).toNat = 118 := toNat_of_lit hm₁ rfl (by decide)
  have g14 : Run.RegIs st₁.data .r14 (bswapW .W32 r.eReg) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .r14 _ rfl]
    show bswapW .W32 (reg m .r14) = _
    rw [show reg m .r14 = r.eReg from h14]
  refine call_then hpc₁ hc.1 (r.memcpy_pre hpre hc₁ r0 r1 r2 (by decide) (by decide) (by decide))
    fun st₂ hpc₂ hsp₂ hQ₂ ↦ ?_
  obtain ⟨hB₂, hout₂, hS₂⟩ := r.memcpy_out r0 r1 r2 hQ₂
  rw [← length_input r, bytesOf_of_bytesAt hin₁] at hB₂
  have hF₂ := r.frame_of_call hpre hc₁ hS₂ hsp₂ (by decide) (Nat.zero_le _) hout₂
  have kc₂ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5688 →
      (o + bs.length ≤ 2104 ∨ 2222 ≤ o) → BytesAt st₁.data.dmem (r.off o) bs →
      BytesAt st₂.data.dmem (r.off o) bs := fun ho hd h ↦
    r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout₂ ho hd h
  have hI₂ : r.Inputs st₂.data :=
    ⟨kc₂ (by rw [r.hpk]; decide) (by rw [r.hpk]; decide) hI₁.1,
      kc₂ (by rw [length_sigMem]; decide) (by rw [length_sigMem]; decide) hI₁.2⟩
  have g14 := RegIs.of_saved hS₂ rfl g14
  have gbx := RegIs.of_saved hS₂ rfl (regIs_in r hm₁ (y := .rbx) (o := 2104) rfl)
  have g13 := RegIs.of_saved hS₂ rfl (regIs_label hm₁ (y := .r13) rfl)
  have gbp := RegIs.of_saved hS₂ rfl (keep_in hm₁ (y := .rbp) rfl hbp)
  have g15 := RegIs.of_saved hS₂ rfl (keep_in hm₁ (y := .r15) rfl h15)
  -- b5: `be32(e)` at `2222` and `68`, `keccak256::hash` of the 122 bytes at `2104`
  refine pc_at (hpc₂.trans (by rw [Nat.add_assoc, e45])) ?_
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) (r.pc b6Offset).toBitVec
  refine blk r hp b5_in_code (List.cons_ne_nil _ _) run_b5 hwf₂ (fun _ _ ↦ by rw [e56]; rfl)
    (r.match_frame hpre hF₂ ⟨known_ptr gbx, trivial⟩ trivial trivial trivial)
    fun st₃ hm₃ hpc₃ ↦ ?_
  have hc₃ := Run.AtCall.of_match r hpre hF₂ hm₃ hwf₂ rfl rfl
  have hev : (Sym.un .trunc .W32 (.reg .r14)).eval
      (r.env st₂.data (fun _ ↦ 0) (r.pc b6Offset).toBitVec) =
      UnOp.apply .trunc .W32 (bswapW .W32 (BitVec.ofNat 64 r.e.toNat)) := by
    show UnOp.apply .trunc .W32 (reg st₂.data .r14) = _
    rw [show reg st₂.data .r14 = _ from g14]
    rfl
  have b68 := frame_write_val hm₃ (o := 68) (n := 4) (by decide)
    (v := .un .trunc .W32 (.reg .r14)) (by decide +kernel)
  have b2222 := frame_write_val hm₃ (o := 2222) (n := 4) (by decide)
    (v := .un .trunc .W32 (.reg .r14)) (by decide +kernel)
  rw [hev, be32_bswap] at b68 b2222
  have hin₃ : BytesAt st₃.data.dmem (r.off 2104) (input r ++ be32 r.e) :=
    BytesAt.cat (r.bytesAt_kept hpre hm₃ hwf₂ (by rw [length_input]; decide) hB₂
      (by rw [length_input]; decide +kernel))
      b2222 (by rw [length_input])
  have hI₃ : r.Inputs st₃.data :=
    ⟨r.bytesAt_kept hpre hm₃ hwf₂ (by rw [r.hpk]; decide) hI₂.1 (by rw [r.hpk]; decide +kernel),
      r.bytesAt_kept hpre hm₃ hwf₂ (by rw [length_sigMem]; decide) hI₂.2
        (by rw [length_sigMem]; decide +kernel)⟩
  have r0 := regIs_ptr hm₃ (y := .rdi) (o := 360) rfl
  have r1 := regIs_ptr hm₃ (y := .rsi) (o := 2104) rfl
  have r2 : (reg st₃.data .rdx).toNat = 122 := toNat_of_lit hm₃ rfl (by decide)
  have g13 := regIs_reg hm₃ rfl g13
  have gbp := regIs_reg hm₃ rfl gbp
  have g15 := regIs_reg hm₃ rfl g15
  refine call_then hpc₃ hc.2.2.2.2.1
    (r.hash_pre hpre hc₃ r0 r1 r2 (by decide) (by decide) (by decide) (by decide))
    fun st₄ hpc₄ hsp₄ hQ₄ ↦ ?_
  obtain ⟨hD, hout₄, hS₄⟩ := r.hash_out r0 r1 r2 hQ₄
  have hbl : (be32 r.e).length = 4 := by simp [be32, u32Bytes, leBytes]
  have hl : (input r ++ be32 r.e).length = 122 := by rw [List.length_append, length_input, hbl]
  rw [← hl, bytesOf_of_bytesAt hin₃] at hD
  have hN : hashStack ≤ finalizeStack := by decide
  have kc₄ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5688 →
      (o + bs.length ≤ 360 ∨ 392 ≤ o) → BytesAt st₃.data.dmem (r.off o) bs →
      BytesAt st₄.data.dmem (r.off o) bs := fun ho hd h ↦
    r.bytesAt_of_call hpre hc₃ (by decide) hN hout₄ ho hd h
  exact .done _ ⟨by rw [hpc₄, e56], r.frame_of_call hpre hc₃ hS₄ hsp₄ (by decide) hN hout₄,
    ⟨kc₄ (by rw [r.hpk]; decide) (by rw [r.hpk]; decide) hI₃.1,
      kc₄ (by rw [length_sigMem]; decide) (by rw [length_sigMem]; decide) hI₃.2⟩,
    hD, kc₄ (by rw [hbl]; decide) (by rw [hbl]; decide) b68, RegIs.of_saved hS₄ rfl g13,
    RegIs.of_saved hS₄ rfl gbp, RegIs.of_saved hS₄ rfl g15⟩

end

end NativeRustcX64.XmssVerifyProof.Digest

namespace NativeRustcX64.XmssVerifyProof

/-- **Region 2, the digest** (x86-64): from `b4` to `AtCodeword` at `b6`. -/
public theorem digest_spec [Host] : DigestSpec := Digest.spec

end NativeRustcX64.XmssVerifyProof
