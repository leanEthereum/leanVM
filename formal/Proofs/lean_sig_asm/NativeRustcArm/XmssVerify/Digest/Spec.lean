module

public import NativeRustcArm.XmssVerify.Digest.Glue

/-!
# Region 2, the message digest: `b4`

`b4` builds the digest's input `R | P | root | FRAME | M | BE32(e)` in two steps (`Exec.lean`):
the first 118 bytes at `1968` from the raw signature, the key, `FRAME` and the message (`p1` to
`p4`), then copied to `3336` with `BE32(e)` after them (`p5`); it calls `keccak256::hash` of the
122 bytes into `4744`: the digest (`digest_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify Digest
  LeanVM.Protocol.KeccakHash

public section

namespace Digest

/-- The input's first 54 bytes as `p1` and `p2` store them at `1968`: the raw signature's bytes
`4 .. 20` and `20 .. 22` (`R`), the key's `18 .. 36` (`P`) and `0 .. 18` (the root). -/
@[expose] def pre54 (r : Run) : List UInt8 :=
  slice r.sigB 4 16 ++ (slice r.sigB 20 2 ++ (slice r.pkB 18 18 ++ slice r.pkB 0 18))

/-- Then `FRAME`'s first 16 bytes (`p3`). -/
@[expose] def pre70 (r : Run) : List UInt8 := pre54 r ++ slice (frame.take 24) 0 16

/-- The input's first 118 bytes at `1968`: then `FRAME`'s bytes `16 .. 24` (`p4`), `T147` (`p3`)
and the message (`p4`). -/
@[expose] def pre118 (r : Run) : List UInt8 :=
  pre70 r ++ (slice (frame.take 24) 16 8 ++
    ((List.range 4).map (byteOf (BitVec.ofNat 64 926167380)) ++ slice r.msgB 0 36))

theorem length_pre54 (r : Run) : (pre54 r).length = 54 := by
  simp only [pre54, List.length_append, length_slice (show 4 + 16 ≤ r.sigB.length by
    rw [r.hsig]; omega), length_slice (show 20 + 2 ≤ r.sigB.length by rw [r.hsig]; omega),
    length_slice (show 18 + 18 ≤ r.pkB.length by rw [r.hpk]),
    length_slice (show 0 + 18 ≤ r.pkB.length by rw [r.hpk]; omega)]

theorem length_pre70 (r : Run) : (pre70 r).length = 70 := by
  rw [pre70, List.length_append, length_pre54]
  rfl

theorem length_pre118 (r : Run) : (pre118 r).length = 118 := by
  rw [pre118, List.length_append, length_pre70]
  simp [slice, r.hmsg, frame, context]

/-- `FRAME`: its bytes `0 .. 16` and `16 .. 24` from rustc's data, then `T147`. -/
theorem frame_eq : slice (frame.take 24) 0 16 ++ (slice (frame.take 24) 16 8 ++
    (List.range 4).map (byteOf (BitVec.ofNat 64 926167380))) = frame := by
  decide

/-- **The digest's input**: the 118 bytes at `1968`, then `BE32(e)`. -/
theorem pre118_eq (r : Run) :
    pre118 r ++ be32 r.e = digestInput r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB := by
  have hR : r.sig.randomizer = slice r.sigB 4 16 ++ slice r.sigB 20 2 :=
    (slice_append r.sigB (a := 4) (b := 16) (c := 2) rfl rfl).symm
  have hP : r.pp = slice r.pkB 18 18 :=
    (List.take_of_length_le (by simp [Run.pp, Run.pk, PublicKey.fromBytes, r.hpk])).symm
  have hT : r.pk.merkleRoot = slice r.pkB 0 18 := by simp [slice, Run.pk, PublicKey.fromBytes]
  rw [digestInput, hR, hP, hT, ← frame_eq, ← slice_all r.hmsg]
  simp only [pre118, pre70, pre54, List.append_assoc]

/-- `BE32(e)` as `REV` of X25 stores it. -/
theorem be32_rev (e : UInt32) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 e.toUInt64.toBitVec)) = be32 e := by
  rw [rev_bytes]
  congr 1
  apply UInt32.toNat_inj.mp
  simp

theorem p1_in : p1.IsInfixAt Xmss.XmssVerify.code b4Offset := infix_take b4_in_code
theorem p2_in : p2.IsInfixAt Xmss.XmssVerify.code (b4Offset + 9) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p3_in : p3.IsInfixAt Xmss.XmssVerify.code (b4Offset + 22) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p4_in : p4.IsInfixAt Xmss.XmssVerify.code (b4Offset + 29) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p5_in : p5.IsInfixAt Xmss.XmssVerify.code (b4Offset + 42) :=
  infix_drop b4_in_code (by decide)

end Digest

variable [NativeRustcArm.Host]

/-- **The message digest**: from `b4`, the machine reaches `b5` with the digest at `4744`. -/
theorem digest_spec : DigestSpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, h19, h20, h21, h24, h25, h22, h23, h28, h8⟩ := hA
  obtain ⟨hsigB, hsigW, hsigA⟩ := r.pre_sig hpre
  obtain ⟨hpkB, hpkW, hpkA⟩ := r.pre_pk hpre
  obtain ⟨hmsgB, hmsgW, hmsgA⟩ := r.pre_msg hpre
  obtain ⟨hctxB, hctxW, hctxA⟩ := r.pre_framedContext hpre
  -- p1: the randomizer's first 16 bytes to `1968`; X10 its last 2; the call's arguments
  have hsig := r.sig_bytesAt hpre hF
  have hwf₁ := wf_piece hpre hF hsig r.hsig (r.hsig ▸ hsigW) (r.hsig ▸ hsigA)
  refine Run.piece r hp hpre p1_in (List.cons_ne_nil _ _) run_p1 rfl rfl hwf₁
    (match_piece hpre hF ⟨h21.trans (by simp [Sym.eval, penv]), trivial⟩ trivial h22 h28) hF
    fun m₁ hm₁ hF₁ hS₁ ↦ ?_
  have hA₁ : BytesAt m₁.dmem (r.off 1968) (slice r.sigB 4 16) :=
    copy0 hm₁ (r' := 1) (o' := 4) (by decide) rfl (length_slice (by rw [r.hsig]; omega))
      (BytesAt.slice hsig 4 16)
  have hX10 := carry hm₁ (x := .X10) (r := 1) (o := 20) (n := 2) rfl (BytesAt.slice hsig 20 2)
    (length_slice (by rw [r.hsig]; omega)) (by decide)
  have h0₁ : Run.RegIs m₁ .X0 (r.off 4744) := regIs_ptr' hm₁ 4744 rfl
  have h1₁ : Run.RegIs m₁ .X1 (r.off 3336) := regIs_ptr' hm₁ 3336 rfl
  have h2₁ : Run.RegIs m₁ .X2 (BitVec.ofNat 64 122) := regIs_lit hm₁ rfl
  have hI₁ := Inputs.of_piece hpre hm₁ hwf₁ rfl rfl hI
  have h8₁ := kept hpre hm₁ hwf₁ rfl (length_wordBytes _) (by decide) h8 rfl
  -- p2: the randomizer's last 2 bytes to `1984`, `P` to `1986`, the root to `2004`
  have hpk := r.pk_bytesAt hpre hF₁
  have hwf₂ := wf_piece hpre hF₁ hpk r.hpk hpkW hpkA
  refine Run.piece r hp hpre p2_in (List.cons_ne_nil _ _) run_p2 rfl rfl hwf₂
    (match_piece hpre hF₁ ⟨(RegIs.of_saved hS₁ rfl h24).trans (by simp [Sym.eval, penv]),
      (RegIs.of_saved hS₁ rfl h20).trans (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_saved hS₁ rfl h22) (RegIs.of_saved hS₁ rfl h28)) hF₁
    fun m₂ hm₂ hF₂ hS₂ ↦ ?_
  have hB₂ : BytesAt m₂.dmem (r.off 1984) (slice r.sigB 20 2) := by
    have := write_val hm₂ (o := 1984) (n := 2) (v := .reg .X10) (by decide) rfl
    rwa [show (Sym.reg .X10).eval (penv r m₁ [(r.pkPtr, 36)]) =
      (m₁.regs.getXReg .X10).toBitVec from rfl, hX10] at this
  have hC₂ : BytesAt m₂.dmem (r.off 1986) (slice r.pkB 18 18) :=
    copy0 hm₂ (r' := 1) (o' := 18) (by decide) rfl (length_slice (by rw [r.hpk]))
      (BytesAt.slice hpk 18 18)
  have hD₂ : BytesAt m₂.dmem (r.off 2004) (slice r.pkB 0 18) :=
    copy0 hm₂ (r' := 1) (o' := 0) (by decide) rfl (length_slice (by rw [r.hpk]; omega))
      (BytesAt.slice hpk 0 18)
  have h54 : BytesAt m₂.dmem (r.off 1968) (pre54 r) :=
    BytesAt.cat (kept hpre hm₂ hwf₂ rfl (length_slice (by rw [r.hsig]; omega)) (by decide)
      hA₁ rfl) (BytesAt.cat hB₂ (BytesAt.cat hC₂ hD₂ (by rw [length_slice (by rw [r.hpk])]))
        (by rw [length_slice (by rw [r.hsig]; omega)]))
      (by rw [length_slice (by rw [r.hsig]; omega)])
  have h0₂ := regIs_keep hm₂ rfl h0₁
  have h1₂ := regIs_keep hm₂ rfl h1₁
  have h2₂ := regIs_keep hm₂ rfl h2₁
  have hI₂ := Inputs.of_piece hpre hm₂ hwf₂ rfl rfl hI₁
  have h8₂ := kept hpre hm₂ hwf₂ rfl (length_wordBytes _) (by decide) h8₁ rfl
  have hS₂' := hS₁.trans hS₂
  -- p3: `FRAME`'s first 16 bytes to `2022`, `T147` to `2046`; X10 its bytes `16 .. 24`
  have hctx := r.framedContext_bytesAt hpre hF₂
  have hwf₃ := wf_piece hpre hF₂ hctx rfl hctxW hctxA
  refine Run.piece r hp hpre p3_in (List.cons_ne_nil _ _) run_p3 rfl rfl hwf₃
    (match_piece hpre hF₂ ⟨hm₂.regs .X8 _ rfl, trivial⟩ ⟨rfl, trivial⟩
      (RegIs.of_saved hS₂' rfl h22) (RegIs.of_saved hS₂' rfl h28)) hF₂
    fun m₃ hm₃ hF₃ hS₃ ↦ ?_
  have hE₃ : BytesAt m₃.dmem (r.off 2022) (slice (frame.take 24) 0 16) :=
    copy0 hm₃ (r' := 1) (o' := 0) (by decide) rfl rfl (BytesAt.slice hctx 0 16)
  have hG₃ := write_val hm₃ (o := 2046) (n := 4) (v := .lit 926167380) (by decide) rfl
  have hX10₃ := carry hm₃ (x := .X10) (r := 1) (o := 16) (n := 8) rfl (BytesAt.slice hctx 16 8)
    rfl (by decide)
  have h70 : BytesAt m₃.dmem (r.off 1968) (pre70 r) :=
    BytesAt.cat (kept hpre hm₃ hwf₃ rfl (length_pre54 r) (by decide) h54 rfl) hE₃
      (by rw [length_pre54])
  have h0₃ := regIs_keep hm₃ rfl h0₂
  have h1₃ := regIs_keep hm₃ rfl h1₂
  have h2₃ := regIs_keep hm₃ rfl h2₂
  have hI₃ := Inputs.of_piece hpre hm₃ hwf₃ rfl rfl hI₂
  have h8₃ := kept hpre hm₃ hwf₃ rfl (length_wordBytes _) (by decide) h8₂ rfl
  have hS₃' := hS₂'.trans hS₃
  -- p4: `FRAME`'s bytes `16 .. 24` to `2038`, the message to `2050`, the input's bytes
  -- `16 .. 24` to `3352`; X9, X10 its bytes `24 .. 32` and `48 .. 56`
  have hmsg := r.msg_bytesAt hpre hF₃
  have hwf₄ := wf_piece hpre hF₃ hmsg r.hmsg hmsgW hmsgA
  refine Run.piece r hp hpre p4_in (List.cons_ne_nil _ _) run_p4 rfl rfl hwf₄
    (match_piece hpre hF₃ ⟨(RegIs.of_saved hS₃' rfl h19).trans (by simp [Sym.eval, penv]),
      trivial⟩ trivial (RegIs.of_saved hS₃' rfl h22) (RegIs.of_saved hS₃' rfl h28)) hF₃
    fun m₄ hm₄ hF₄ hS₄ ↦ ?_
  have hF4₄ : BytesAt m₄.dmem (r.off 2038) (slice (frame.take 24) 16 8) := by
    have := write_val hm₄ (o := 2038) (n := 8) (v := .reg .X10) (by decide) rfl
    rwa [show (Sym.reg .X10).eval (penv r m₃ [(r.msgPtr, 36)]) =
      (m₃.regs.getXReg .X10).toBitVec from rfl, hX10₃] at this
  have hH₄ : BytesAt m₄.dmem (r.off 2050) (slice r.msgB 0 36) :=
    copy0 hm₄ (r' := 1) (o' := 0) (by decide) rfl (length_slice (by rw [r.hmsg]))
      (BytesAt.slice hmsg 0 36)
  have h70₄ := kept hpre hm₄ hwf₄ rfl (length_pre70 r) (by decide) h70 rfl
  have h118 : BytesAt m₄.dmem (r.off 1968) (pre118 r) :=
    BytesAt.cat h70₄ (BytesAt.cat hF4₄ (BytesAt.cat
      (kept hpre hm₄ hwf₄ rfl (n := 4) (by simp) (by decide) hG₃ rfl) hH₄ (by simp)) rfl)
      (by rw [length_pre70])
  have hsl : ∀ {d : DataMem} {l : List UInt8}, BytesAt d (r.off 1968) l → ∀ c k,
      BytesAt d (r.off (1968 + c)) (slice l c k) := fun h c k ↦ by
    rw [← r.off_add]
    exact BytesAt.slice h c k
  have h3352 : BytesAt m₄.dmem (r.off 3352) (slice (pre70 r) 16 8) :=
    copy0 hm₄ (r' := 0) (o' := 1984) (by decide) rfl
      (length_slice (by rw [length_pre70]; omega)) (hsl h70 16 8)
  have hload : ∀ c, c + 8 ≤ 70 → ∀ x, (m₄.regs.getXReg x).toBitVec =
      (penv r m₃ [(r.msgPtr, 36)]).load 0 (1968 + c) 8 →
      (m₄.regs.getXReg x).toBitVec = (Sym.load 0 (1968 + c) 8).eval (r.env m₄) := by
    intro c hc x hx
    have hl := length_slice (show c + 8 ≤ (pre70 r).length by rw [length_pre70]; omega)
    rw [hx]
    show _ = (r.env m₄).load 0 (1968 + c) 8
    rw [Env.load_of_bytesAt hl (hsl h70 c 8), Env.load_of_bytesAt hl (hsl h70₄ c 8)]
  have h0₄ := regIs_keep hm₄ rfl h0₃
  have h1₄ := regIs_keep hm₄ rfl h1₃
  have h2₄ := regIs_keep hm₄ rfl h2₃
  have hI₄ := Inputs.of_piece hpre hm₄ hwf₄ rfl rfl hI₃
  have h8₄ := kept hpre hm₄ hwf₄ rfl (length_wordBytes _) (by decide) h8₃ rfl
  have hS₄' := hS₃'.trans hS₄
  -- p5: the input's other bytes to `3336`, `BE32(e)` to `3454` and `28`; `keccak256::hash`
  have hwf₅ : (penv r m₄ []).WF := r.frame_wf hpre hF₄ _
  have hm₅₀ : Match (penv r m₄ []) s5 m₄ :=
    r.match_frame hpre hF₄ ⟨hload 24 (by omega) .X9 (hm₄.regs .X9 _ rfl),
      hload 48 (by omega) .X10 (hm₄.regs .X10 _ rfl),
      regIs_ptr0 (o := 1968) (RegIs.of_saved hS₄' rfl h22),
      regIs_ptr0 (o := 3264) (RegIs.of_saved hS₄' rfl h28), regIs_ptr0 (o := 5088) hF₄.2.1,
      trivial⟩ trivial trivial trivial
  refine Run.callStep r hp p5_in (j' := b5Offset) rfl hwf₅ run_p5 hm₅₀ hc.hash
    fun m₅ hm₅ ↦ ?_
  obtain ⟨hF₅, hS₅⟩ := Frame.of_piece hpre hwf₅ hm₅₀ hm₅ rfl rfl hF₄
  have h0₅ := regIs_keep hm₅ rfl h0₄
  have h1₅ := regIs_keep hm₅ rfl h1₄
  have hx2 : m₅.regs.X2.toNat = 122 := by
    show (m₅.regs.getXReg .X2).toBitVec.toNat = 122
    rw [regIs_keep hm₅ rfl h2₄]
    rfl
  have hrev : (Sym.un .rev .W32 (.reg .X25)).eval (penv r m₄ []) =
      UnOp.apply .rev .W32 r.e.toUInt64.toBitVec := by
    show UnOp.apply .rev .W32 (m₄.regs.getXReg .X25).toBitVec = _
    rw [RegIs.of_saved hS₄' rfl h25]
  have hE₅ : BytesAt m₅.dmem (r.off 3454) (be32 r.e) := by
    have := write_val hm₅ (o := 3454) (n := 4) (v := .un .rev .W32 (.reg .X25)) (by decide) rfl
    rwa [hrev, be32_rev] at this
  have h28₅ : BytesAt m₅.dmem (r.off 28) (be32 r.e) := by
    have := write_val hm₅ (o := 28) (n := 4) (v := .un .rev .W32 (.reg .X25)) (by decide) rfl
    rwa [hrev, be32_rev] at this
  have hl118 := length_pre118 r
  have hIn : BytesAt m₅.dmem (r.off 3336) (pre118 r ++ be32 r.e) := by
    have hA := copy0 hm₅ (r' := 0) (o' := 1968) (o := 3336) (by decide) rfl
      (length_slice (by simp [hl118])) (hsl h118 0 16)
    have hB := kept hpre hm₅ hwf₅ rfl (length_slice (by simp [length_pre70])) (by decide)
      h3352 rfl
    have hC := copy0 hm₅ (r' := 0) (o' := 1992) (o := 3360) (by decide) rfl
      (length_slice (by simp [hl118])) (hsl h118 24 94)
    have hY : slice (pre70 r) 16 8 = slice (pre118 r) 16 8 :=
      (slice_append_left (by simp [length_pre70])).symm
    have := BytesAt.cat hA (BytesAt.cat hB (BytesAt.cat hC hE₅
      (by rw [length_slice (by simp [hl118])])) (by rw [length_slice (by simp [length_pre70])]))
      (by rw [length_slice (by simp [hl118])])
    rwa [hY, ← List.append_assoc, ← List.append_assoc,
      slice_append _ (a := 0) (b := 16) (c := 8) (d := 16) (e := 24) rfl rfl,
      slice_append _ (a := 0) (b := 24) (c := 94) (d := 24) (e := 118) rfl rfl,
      slice_all hl118] at this
  refine ⟨r.hash_pre hpre hF₅ h0₅ h1₅ hx2 (by decide) (by decide) (by decide), fun m₆ hQ ↦ ?_⟩
  obtain ⟨hD, hout, hS₆⟩ := r.hash_out h0₅ h1₅ hx2 hQ
  have hlen : (pre118 r ++ be32 r.e).length = 122 := by
    rw [List.length_append, hl118, length_be32]
  rw [← hlen, bytesOf_of_bytesAt hIn, pre118_eq] at hD
  have hS := hS₄'.trans (hS₅.trans hS₆)
  have hI₅ := Inputs.of_piece hpre hm₅ hwf₅ rfl rfl hI₄
  have h8₅ := kept hpre hm₅ hwf₅ rfl (length_wordBytes _) (by decide) h8₄ rfl
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4744 →
      BytesAt m₅.dmem (r.off o) bs → BytesAt m₆.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hF₅ (a := 4744) (n := 32) (by decide) le_rfl hout (by omega)
      (.inl ho) h
  exact .done _ ⟨rfl, r.frame_of_call hpre hF₅ hS₆ (by decide) le_rfl hout,
    ⟨hk (by simp [length_pkB]) hI₅.1, hk (by simp [length_sigMem']) hI₅.2⟩, hD,
    RegIs.of_saved hS rfl h25, RegIs.of_saved hS rfl h23, RegIs.of_saved hS rfl h28,
    hk (by simp [length_wordBytes]) h8₅, hk (by simp [length_be32]) h28₅⟩

end

end NativeRustcArm.XmssVerifyProof
