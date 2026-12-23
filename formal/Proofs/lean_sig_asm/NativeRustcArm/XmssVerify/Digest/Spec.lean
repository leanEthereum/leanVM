module

public import NativeRustcArm.XmssVerify.Digest.Glue

/-!
# Region 2, the message digest: `b4`

`b4` builds the digest's input `R | P | root | FRAME | M | BE32(e)` in two steps (`Exec.lean`):
the first 80 bytes at `2856` from the raw signature (its bytes `4 .. 24`), the key and `FRAME`'s
first 16 bytes and the immediate `1\0\0\0` (`p1` to `p8`; the message goes there too), then copied
to `4456`, where the message and `BE32(e)` (X25) follow them (`p5`, `p7`, `p9`); it calls
`keccak256::hash` of the 124 bytes into `6168`: the digest (`digest_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify Digest
  LeanVM.Protocol.KeccakHash

public section

namespace Digest

/-- The input's first 80 bytes as `p1` to `p8` store them at `2856`: `R` (the signature's bytes
`4 .. 24`), `P` (the key's `0 .. 20`), the root (the key's `20 .. 40`) and `FRAME`. -/
@[expose] def pre80 (r : Run) : List UInt8 :=
  slice r.sigB 4 20 ++ (slice r.pkB 0 20 ++ (slice r.pkB 20 20 ++ frame))

/-- The input as `p9` leaves it at `4456`: the 80 bytes, the message, `BE32(e)`. -/
@[expose] def input124 (r : Run) : List UInt8 := pre80 r ++ (slice r.msgB 0 40 ++ be32 r.e)

theorem length_pre80 (r : Run) : (pre80 r).length = 80 := by
  simp only [pre80, List.length_append, length_slice (show 4 + 20 ≤ r.sigB.length by
    rw [r.hsig]; omega), length_slice (show 20 + 20 ≤ r.pkB.length by rw [r.hpk]),
    length_slice (show 0 + 20 ≤ r.pkB.length by rw [r.hpk]; omega)]
  rfl

theorem length_input124 (r : Run) : (input124 r).length = 124 := by
  rw [input124, List.length_append, length_pre80, List.length_append, length_slice
    (show 0 + 40 ≤ r.msgB.length by rw [r.hmsg]), length_be32]

theorem len_pk (r : Run) {a b : Nat} (h : a + b ≤ 40) : (slice r.pkB a b).length = b :=
  length_slice (by rw [r.hpk]; exact h)

theorem len_msg (r : Run) {a b : Nat} (h : a + b ≤ 40) : (slice r.msgB a b).length = b :=
  length_slice (by rw [r.hmsg]; exact h)

theorem len_sig (r : Run) {a b : Nat} (h : a + b ≤ 2264) : (slice r.sigB a b).length = b :=
  length_slice (by rw [r.hsig]; exact h)

/-- `FRAME`: its bytes `0 .. 16` from rustc's data, then `1\0\0\0`. -/
theorem frame_eq : slice (frame.take 16) 0 16 ++
    (List.range 4).map (byteOf (BitVec.ofNat 64 49)) = frame := by
  native_decide

/-- **The digest's input**: the 124 bytes at `4456`. -/
theorem input124_eq (r : Run) :
    input124 r = digestInput r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB := by
  have hR : r.sig.randomizer = slice r.sigB 4 20 := by
    simp [slice, Run.sig, Signature.fromBytes]
  have hP : r.pp = slice r.pkB 0 20 := by simp [slice, Run.pp, Run.pk, PublicKey.fromBytes]
  have hT : r.pk.merkleRoot = slice r.pkB 20 20 := by
    simp [slice, Run.pk, PublicKey.fromBytes, r.hpk]
  rw [digestInput, hR, hP, hT, ← slice_all r.hmsg]
  simp only [input124, pre80, List.append_assoc]

/-- `BE32(e)` as X25 holds it, read little-endian, stores it. -/
theorem be32_x25 (e : UInt32) :
    (List.range 4).map (byteOf (BitVec.ofNat 64 (u32Of (be32 e)).toNat)) = be32 e := by
  rw [bytes_u32, u32Bytes_u32Of (length_be32 e)]

/-- The frame's bytes below the inputs that the regions after the digest read: the leaf index at
`8`, the chain values' address at `448`, `BE32(e)` at `468`. -/
@[expose] def Low (r : Run) (m : MachineData) : Prop :=
  r.Word32At m 8 r.e ∧ r.WordAt m 448 (r.addr 1152) ∧ BytesAt m.dmem (r.off 468) (be32 r.e)

theorem p1_in : p1.IsInfixAt Xmss.XmssVerify.code b4Offset := infix_take b4_in_code
theorem p2_in : p2.IsInfixAt Xmss.XmssVerify.code (b4Offset + 3) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p3_in : p3.IsInfixAt Xmss.XmssVerify.code (b4Offset + 7) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p4_in : p4.IsInfixAt Xmss.XmssVerify.code (b4Offset + 17) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p5_in : p5.IsInfixAt Xmss.XmssVerify.code (b4Offset + 19) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p6_in : p6.IsInfixAt Xmss.XmssVerify.code (b4Offset + 23) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p7_in : p7.IsInfixAt Xmss.XmssVerify.code (b4Offset + 24) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p8_in : p8.IsInfixAt Xmss.XmssVerify.code (b4Offset + 31) :=
  infix_take (infix_drop b4_in_code (by native_decide))
theorem p9_in : p9.IsInfixAt Xmss.XmssVerify.code (b4Offset + 34) :=
  infix_drop b4_in_code (by native_decide)

end Digest

attribute [local simp] Digest.len_pk Digest.len_msg Digest.len_sig

variable [NativeRustcArm.Host]

/-- **A register a piece keeps**: the bytes it held. -/
theorem bytes_keep {r : Run} {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (penv r m rs) S m') {y : XReg} (h : S.reg y = some (.reg y)) {n : Nat}
    {bs : List UInt8} (hc : (List.range n).map (byteOf (m.regs.getXReg y).toBitVec) = bs) :
    (List.range n).map (byteOf (m'.regs.getXReg y).toBitVec) = bs := by
  have := regIs_keep hm h (v := (m.regs.getXReg y).toBitVec) rfl
  unfold Run.RegIs at this
  rw [this]
  exact hc

/-- **`Low` through a piece** that does not write below the inputs. -/
theorem Low.of_piece {r : Run} (hpre : r.Pre) {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (penv r m rs) S m') (hwf : (penv r m rs).WF)
    (hfw : Run.frameWrites S = true) (hn : Run.noWriteIn S 8 464 = true) (h : Low r m) :
    Low r m' :=
  ⟨kept hpre hm hwf hfw (length_wordBytes _) (by native_decide) h.1 (noWriteIn_mono hn le_rfl (by native_decide)),
    kept hpre hm hwf hfw (length_wordBytes _) (by native_decide) h.2.1
      (noWriteIn_mono hn (by native_decide) (by native_decide)),
    kept hpre hm hwf hfw (length_be32 _) (by native_decide) h.2.2
      (noWriteIn_mono hn (by native_decide) (by native_decide))⟩

/-- **The message digest**: from `b4`, the machine reaches `b5` with the digest at `6168`. -/
theorem digest_spec : DigestSpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, h19, h20, h21, h22, h23, h24, h25, h26, hW8, hW448, hBE⟩ := hA
  have hL : Low r m := ⟨hW8, hW448, hBE⟩
  obtain ⟨hpkB, hpkW, hpkA⟩ := r.pre_pk hpre
  obtain ⟨hmsgB, hmsgW, hmsgA⟩ := r.pre_msg hpre
  obtain ⟨hsigB, hsigW, hsigA⟩ := r.pre_sig hpre
  obtain ⟨hctxB, hctxW, hctxA⟩ := r.pre_framedContext hpre
  -- p1: `R`'s bytes `0 .. 16` loaded (X8, X9); X0 `4096`
  have hsig₁ := r.sig_bytesAt hpre hF
  have hwf₁ := wf_piece hpre hF hsig₁ r.hsig hsigW hsigA
  refine Run.piece r hp hpre p1_in (List.cons_ne_nil _ _) run_p1 rfl rfl hwf₁
    (match_piece hpre hF ⟨h21.trans (by simp [Sym.eval, penv]), trivial⟩ trivial h26) hF
    fun m₁ hm₁ hF₁ hS₁ ↦ ?_
  have hX8₁ : (List.range 8).map (byteOf (m₁.regs.getXReg .X8).toBitVec) = slice r.sigB 4 8 :=
    carry hm₁ (x := .X8) (r := 1) (o := 4) (n := 8) rfl (BytesAt.slice hsig₁ 4 8) (by simp)
      (by native_decide)
  have hX9₁ : (List.range 8).map (byteOf (m₁.regs.getXReg .X9).toBitVec) = slice r.sigB 12 8 :=
    carry hm₁ (x := .X9) (r := 1) (o := 12) (n := 8) rfl (BytesAt.slice hsig₁ 12 8) (by simp)
      (by native_decide)
  have h0₁ : Run.RegIs m₁ .X0 (r.off 4096) := regIs_ptr' hm₁ 4096 rfl
  have h19₁ := regIs_keep hm₁ rfl h19
  have hI₁ := Inputs.of_piece hpre hm₁ hwf₁ rfl rfl hI
  have hL₁ := Low.of_piece hpre hm₁ hwf₁ rfl rfl hL
  -- p2: the message's bytes `0 .. 8` loaded (X12), `R`'s bytes `0 .. 8` to `2856`; X0 `6168`,
  -- X1 `4096`
  have hmsg₂ := r.msg_bytesAt hpre hF₁
  have hwf₂ := wf_piece hpre hF₁ hmsg₂ r.hmsg hmsgW hmsgA
  refine Run.piece r hp hpre p2_in (List.cons_ne_nil _ _) run_p2 rfl rfl hwf₂
    (match_piece hpre hF₁ ⟨h19₁.trans (by simp [Sym.eval, penv]), regIs_ptr0 (o := 4096) h0₁,
      trivial⟩ trivial (RegIs.of_savedBut hS₁ rfl (by native_decide) h26)) hF₁
    fun m₂ hm₂ hF₂ hS₂ ↦ ?_
  have hX12₂ : (List.range 8).map (byteOf (m₂.regs.getXReg .X12).toBitVec) = slice r.msgB 0 8 :=
    carry hm₂ (x := .X12) (r := 1) (o := 0) (n := 8) rfl (BytesAt.slice hmsg₂ 0 8) (by simp)
      (by native_decide)
  have hA₂ : BytesAt m₂.dmem (r.off 2856) (slice r.sigB 4 8) :=
    write_reg hm₂ (o := 2856) (n := 8) (by native_decide) rfl hX8₁
  have h0₂ : Run.RegIs m₂ .X0 (r.off 6168) := regIs_ptr' hm₂ 6168 rfl
  have h1₂ : Run.RegIs m₂ .X1 (r.off 4096) := regIs_ptr' hm₂ 4096 rfl
  have h19₂ : Run.RegIs m₂ .X19 r.msgPtr := (hm₂.regs .X19 _ rfl).trans (by simp [Sym.eval, penv])
  have hX9₂ := bytes_keep hm₂ rfl hX9₁
  have hI₂ := Inputs.of_piece hpre hm₂ hwf₂ rfl rfl hI₁
  have hL₂ := Low.of_piece hpre hm₂ hwf₂ rfl rfl hL₁
  have hS₂' := hS₁.trans hS₂
  -- p3: `P`'s bytes `0 .. 16` and `16 .. 20` loaded, `R`'s bytes `8 .. 16` to `2864`, `P`'s bytes
  -- `0 .. 16` to `2876`; X9 `FRAME`'s address, X1 `4456`, X2 `124`
  have hpk₃ := r.pk_bytesAt hpre hF₂
  have hwf₃ := wf_piece hpre hF₂ hpk₃ r.hpk hpkW hpkA
  refine Run.piece r hp hpre p3_in (List.cons_ne_nil _ _) run_p3 rfl rfl hwf₃
    (match_piece hpre hF₂ ⟨(RegIs.of_savedBut hS₂' rfl (by native_decide) h20).trans
      (by simp [Sym.eval, penv]), regIs_ptr0 (o := 4096) h1₂, trivial⟩ trivial
      (RegIs.of_savedBut hS₂' rfl (by native_decide) h26)) hF₂
    fun m₃ hm₃ hF₃ hS₃ ↦ ?_
  have hX8₃ : (List.range 4).map (byteOf (m₃.regs.getXReg .X8).toBitVec) = slice r.pkB 16 4 :=
    carry hm₃ (x := .X8) (r := 1) (o := 16) (n := 4) rfl (BytesAt.slice hpk₃ 16 4) (by simp)
      (by native_decide)
  have hB₃ : BytesAt m₃.dmem (r.off 2864) (slice r.sigB 12 8) :=
    write_reg hm₃ (o := 2864) (n := 8) (by native_decide) rfl hX9₂
  have hP₃ : BytesAt m₃.dmem (r.off 2876) (slice r.pkB 0 16) := by
    have h1 : BytesAt m₃.dmem (r.off 2876) (slice r.pkB 0 8) :=
      copy0 hm₃ (r' := 1) (o' := 0) (n := 8) (by native_decide) rfl (by simp) (BytesAt.slice hpk₃ 0 8)
    have h2 : BytesAt m₃.dmem (r.off 2884) (slice r.pkB 8 8) :=
      copy0 hm₃ (r' := 1) (o' := 8) (n := 8) (by native_decide) rfl (by simp) (BytesAt.slice hpk₃ 8 8)
    have := BytesAt.cat h1 h2 (by simp)
    rwa [slice_append _ (a := 0) (b := 8) (c := 8) (d := 8) (e := 16) rfl rfl] at this
  have hA₃ := kept hpre hm₃ hwf₃ rfl (n := 8) (by simp) (by native_decide) hA₂ rfl
  have hX9₃ : Run.RegIs m₃ .X9 (Labels.label framedContextLabel).toBitVec := hm₃.regs .X9 _ rfl
  have h1₃ : Run.RegIs m₃ .X1 (r.off 4456) := regIs_ptr' hm₃ 4456 rfl
  have h2₃ : Run.RegIs m₃ .X2 (BitVec.ofNat 64 124) := regIs_lit hm₃ rfl
  have h0₃ := regIs_keep hm₃ rfl h0₂
  have h19₃ := regIs_keep hm₃ rfl h19₂
  have hX12₃ := bytes_keep hm₃ rfl hX12₂
  have hI₃ := Inputs.of_piece hpre hm₃ hwf₃ rfl rfl hI₂
  have hL₃ := Low.of_piece hpre hm₃ hwf₃ rfl rfl hL₂
  have hS₃' := hS₂'.trans hS₃
  -- p4: `R`'s bytes `16 .. 20` loaded (X10), `P`'s bytes `16 .. 20` to `2892`
  have hsig₄ := r.sig_bytesAt hpre hF₃
  have hwf₄ := wf_piece hpre hF₃ hsig₄ r.hsig hsigW hsigA
  refine Run.piece r hp hpre p4_in (List.cons_ne_nil _ _) run_p4 rfl rfl hwf₄
    (match_piece hpre hF₃ ⟨(RegIs.of_savedBut hS₃' rfl (by native_decide) h21).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₃' rfl (by native_decide) h26)) hF₃
    fun m₄ hm₄ hF₄ hS₄ ↦ ?_
  have hX10₄ : (List.range 4).map (byteOf (m₄.regs.getXReg .X10).toBitVec) = slice r.sigB 20 4 :=
    carry hm₄ (x := .X10) (r := 1) (o := 20) (n := 4) rfl (BytesAt.slice hsig₄ 20 4) (by simp)
      (by native_decide)
  have hP₄ : BytesAt m₄.dmem (r.off 2876) (slice r.pkB 0 20) := by
    have h1 := kept hpre hm₄ hwf₄ rfl (n := 16) (by simp) (by native_decide) hP₃ rfl
    have h2 := write_reg hm₄ (o := 2892) (n := 4) (by native_decide) rfl hX8₃
    have := BytesAt.cat h1 h2 (by simp)
    rwa [slice_append _ (a := 0) (b := 16) (c := 4) (d := 16) (e := 20) rfl rfl] at this
  have hA₄ := kept hpre hm₄ hwf₄ rfl (n := 8) (by simp) (by native_decide) hA₃ rfl
  have hB₄ := kept hpre hm₄ hwf₄ rfl (n := 8) (by simp) (by native_decide) hB₃ rfl
  have hX9₄ := regIs_keep hm₄ rfl hX9₃
  have h0₄ := regIs_keep hm₄ rfl h0₃
  have h1₄ := regIs_keep hm₄ rfl h1₃
  have h2₄ := regIs_keep hm₄ rfl h2₃
  have h19₄ := regIs_keep hm₄ rfl h19₃
  have hX12₄ := bytes_keep hm₄ rfl hX12₃
  have hI₄ := Inputs.of_piece hpre hm₄ hwf₄ rfl rfl hI₃
  have hL₄ := Low.of_piece hpre hm₄ hwf₄ rfl rfl hL₃
  have hS₄' := hS₃'.trans hS₄
  -- p5: the root's bytes `0 .. 16` loaded (X11, X8), `R`'s bytes `16 .. 20` to `2872`, the
  -- message's bytes `0 .. 8` to `4536`, the root's bytes `8 .. 16` to `2904`
  have hpk₅ := r.pk_bytesAt hpre hF₄
  have hwf₅ := wf_piece hpre hF₄ hpk₅ r.hpk hpkW hpkA
  refine Run.piece r hp hpre p5_in (List.cons_ne_nil _ _) run_p5 rfl rfl hwf₅
    (match_piece hpre hF₄ ⟨(RegIs.of_savedBut hS₄' rfl (by native_decide) h22).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₄' rfl (by native_decide) h26)) hF₄
    fun m₅ hm₅ hF₅ hS₅ ↦ ?_
  have hX11₅ : (List.range 8).map (byteOf (m₅.regs.getXReg .X11).toBitVec) = slice r.pkB 20 8 :=
    carry hm₅ (x := .X11) (r := 1) (o := 20) (n := 8) rfl (BytesAt.slice hpk₅ 20 8) (by simp)
      (by native_decide)
  have hT₅ : BytesAt m₅.dmem (r.off 2904) (slice r.pkB 28 8) :=
    copy0 hm₅ (r' := 1) (o' := 28) (n := 8) (by native_decide) rfl (by simp) (BytesAt.slice hpk₅ 28 8)
  have hM₅ : BytesAt m₅.dmem (r.off 4536) (slice r.msgB 0 8) :=
    write_reg hm₅ (o := 4536) (n := 8) (by native_decide) rfl hX12₄
  -- `R | P` at `2856`
  have hRP₅ : BytesAt m₅.dmem (r.off 2856) (slice r.sigB 4 20 ++ slice r.pkB 0 20) := by
    have hA := kept hpre hm₅ hwf₅ rfl (n := 8) (by simp) (by native_decide) hA₄ rfl
    have hB := kept hpre hm₅ hwf₅ rfl (n := 8) (by simp) (by native_decide) hB₄ rfl
    have hE := write_reg hm₅ (o := 2872) (n := 4) (by native_decide) rfl hX10₄
    have hP := kept hpre hm₅ hwf₅ rfl (n := 20) (by simp) (by native_decide) hP₄ rfl
    have hR := BytesAt.cat (BytesAt.cat hA hB (by simp)) hE (by simp)
    rw [slice_append _ (a := 4) (b := 8) (c := 8) (d := 12) (e := 16) rfl rfl,
      slice_append _ (a := 4) (b := 16) (c := 4) (d := 20) (e := 20) rfl rfl] at hR
    exact BytesAt.cat hR hP (by simp)
  have hX9₅ := regIs_keep hm₅ rfl hX9₄
  have h0₅ := regIs_keep hm₅ rfl h0₄
  have h1₅ := regIs_keep hm₅ rfl h1₄
  have h2₅ := regIs_keep hm₅ rfl h2₄
  have h19₅ := regIs_keep hm₅ rfl h19₄
  have hI₅ := Inputs.of_piece hpre hm₅ hwf₅ rfl rfl hI₄
  have hL₅ := Low.of_piece hpre hm₅ hwf₅ rfl rfl hL₄
  have hS₅' := hS₄'.trans hS₅
  -- p6: `FRAME`'s bytes `0 .. 16` loaded (X8, X10)
  have hctx := r.framedContext_bytesAt hpre hF₅
  have hwf₆ := wf_piece hpre hF₅ hctx (by decide : (frame.take 16).length = 16) hctxW hctxA
  refine Run.piece r hp hpre p6_in (List.cons_ne_nil _ _) run_p6 rfl rfl hwf₆
    (match_piece hpre hF₅ ⟨hX9₅, trivial⟩ ⟨rfl, trivial⟩
      (RegIs.of_savedBut hS₅' rfl (by native_decide) h26)) hF₅
    fun m₆ hm₆ hF₆ hS₆ ↦ ?_
  have hX8₆ : (List.range 8).map (byteOf (m₆.regs.getXReg .X8).toBitVec) =
      slice (frame.take 16) 0 8 :=
    carry hm₆ (x := .X8) (r := 1) (o := 0) (n := 8) rfl (BytesAt.slice hctx 0 8) rfl (by native_decide)
  have hX10₆ : (List.range 8).map (byteOf (m₆.regs.getXReg .X10).toBitVec) =
      slice (frame.take 16) 8 8 :=
    carry hm₆ (x := .X10) (r := 1) (o := 8) (n := 8) rfl (BytesAt.slice hctx 8 8) rfl (by native_decide)
  have hX11₆ := bytes_keep hm₆ rfl hX11₅
  have hRP₆ := kept hpre hm₆ hwf₆ rfl (n := 40) (by simp) (by native_decide) hRP₅ rfl
  have hT₆ := kept hpre hm₆ hwf₆ rfl (n := 8) (by simp) (by native_decide) hT₅ rfl
  have hM₆ := kept hpre hm₆ hwf₆ rfl (n := 8) (by simp) (by native_decide) hM₅ rfl
  have h0₆ := regIs_keep hm₆ rfl h0₅
  have h1₆ := regIs_keep hm₆ rfl h1₅
  have h2₆ := regIs_keep hm₆ rfl h2₅
  have h19₆ := regIs_keep hm₆ rfl h19₅
  have hI₆ := Inputs.of_piece hpre hm₆ hwf₆ rfl rfl hI₅
  have hL₆ := Low.of_piece hpre hm₆ hwf₆ rfl rfl hL₅
  have hS₆' := hS₅'.trans hS₆
  -- p7: the root's bytes `16 .. 20` to `2912`, its bytes `0 .. 8` to `2896`, `BE32(e)` to `4576`,
  -- `FRAME`'s bytes `0 .. 16` to `2916`; X8 `1\0\0\0`
  have hpk₇ := r.pk_bytesAt hpre hF₆
  have hwf₇ := wf_piece hpre hF₆ hpk₇ r.hpk hpkW hpkA
  refine Run.piece r hp hpre p7_in (List.cons_ne_nil _ _) run_p7 rfl rfl hwf₇
    (match_piece hpre hF₆ ⟨(RegIs.of_savedBut hS₆' rfl (by native_decide) h22).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₆' rfl (by native_decide) h26)) hF₆
    fun m₇ hm₇ hF₇ hS₇ ↦ ?_
  -- the root at `2896`
  have hRt₇ : BytesAt m₇.dmem (r.off 2896) (slice r.pkB 20 20) := by
    have h1 := write_reg hm₇ (o := 2896) (n := 8) (by native_decide) rfl hX11₆
    have h2 := kept hpre hm₇ hwf₇ rfl (n := 8) (by simp) (by native_decide) hT₆ rfl
    have h3 : BytesAt m₇.dmem (r.off 2912) (slice r.pkB 36 4) :=
      copy0 hm₇ (r' := 1) (o' := 36) (n := 4) (by native_decide) rfl (by simp) (BytesAt.slice hpk₇ 36 4)
    have := BytesAt.cat h1 (BytesAt.cat h2 h3 (by simp)) (by simp)
    rwa [slice_append _ (a := 28) (b := 8) (c := 4) (d := 36) (e := 12) rfl rfl,
      slice_append _ (a := 20) (b := 8) (c := 12) (d := 28) (e := 20) rfl rfl] at this
  have hFr₇ : BytesAt m₇.dmem (r.off 2916) (slice (frame.take 16) 0 16) := by
    have h1 := write_reg hm₇ (o := 2916) (n := 8) (by native_decide) rfl hX8₆
    have h2 := write_reg hm₇ (o := 2924) (n := 8) (by native_decide) rfl hX10₆
    have := BytesAt.cat h1 h2 rfl
    rwa [slice_append _ (a := 0) (b := 8) (c := 8) (d := 8) (e := 16) rfl rfl] at this
  have hE₇ : BytesAt m₇.dmem (r.off 4576) (be32 r.e) :=
    write_reg hm₇ (o := 4576) (n := 4) (by native_decide) rfl
      (by rw [RegIs.of_savedBut hS₆' rfl (by native_decide) h25]; exact be32_x25 r.e)
  have hX8₇ : Run.RegIs m₇ .X8 (BitVec.ofNat 64 49) := regIs_lit hm₇ rfl
  have hRP₇ := kept hpre hm₇ hwf₇ rfl (n := 40) (by simp) (by native_decide) hRP₆ rfl
  have hM₇ := kept hpre hm₇ hwf₇ rfl (n := 8) (by simp) (by native_decide) hM₆ rfl
  have h0₇ := regIs_keep hm₇ rfl h0₆
  have h1₇ := regIs_keep hm₇ rfl h1₆
  have h2₇ := regIs_keep hm₇ rfl h2₆
  have h19₇ := regIs_keep hm₇ rfl h19₆
  have hI₇ := Inputs.of_piece hpre hm₇ hwf₇ rfl rfl hI₆
  have hL₇ := Low.of_piece hpre hm₇ hwf₇ rfl rfl hL₆
  have hS₇' := hS₆'.trans hS₇
  -- p8: the message's bytes `8 .. 40` loaded (X11, X9, X8, X10), `1\0\0\0` to `2932`
  have hmsg₈ := r.msg_bytesAt hpre hF₇
  have hwf₈ := wf_piece hpre hF₇ hmsg₈ r.hmsg hmsgW hmsgA
  refine Run.piece r hp hpre p8_in (List.cons_ne_nil _ _) run_p8 rfl rfl hwf₈
    (match_piece hpre hF₇ ⟨h19₇.trans (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₇' rfl (by native_decide) h26)) hF₇
    fun m₈ hm₈ hF₈ hS₈ ↦ ?_
  have hX11₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X11).toBitVec) = slice r.msgB 8 8 :=
    carry hm₈ (x := .X11) (r := 1) (o := 8) (n := 8) rfl (BytesAt.slice hmsg₈ 8 8) (by simp)
      (by native_decide)
  have hX9₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X9).toBitVec) = slice r.msgB 16 8 :=
    carry hm₈ (x := .X9) (r := 1) (o := 16) (n := 8) rfl (BytesAt.slice hmsg₈ 16 8) (by simp)
      (by native_decide)
  have hX8₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X8).toBitVec) = slice r.msgB 24 8 :=
    carry hm₈ (x := .X8) (r := 1) (o := 24) (n := 8) rfl (BytesAt.slice hmsg₈ 24 8) (by simp)
      (by native_decide)
  have hX10₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X10).toBitVec) = slice r.msgB 32 8 :=
    carry hm₈ (x := .X10) (r := 1) (o := 32) (n := 8) rfl (BytesAt.slice hmsg₈ 32 8) (by simp)
      (by native_decide)
  -- `pre80` at `2856`
  have h80 : BytesAt m₈.dmem (r.off 2856) (pre80 r) := by
    have hRP := kept hpre hm₈ hwf₈ rfl (n := 40) (by simp) (by native_decide) hRP₇ rfl
    have hRt := kept hpre hm₈ hwf₈ rfl (n := 20) (by simp) (by native_decide) hRt₇ rfl
    have hFr := kept hpre hm₈ hwf₈ rfl rfl (by native_decide) hFr₇ rfl
    have hG := write_reg hm₈ (o := 2932) (n := 4) (by native_decide) rfl (by rw [hX8₇])
    have hFrame := BytesAt.cat hFr hG rfl
    rw [frame_eq] at hFrame
    have := BytesAt.cat hRP (BytesAt.cat hRt hFrame (by simp)) (by simp)
    simpa only [pre80, List.append_assoc] using this
  have hM₈ := kept hpre hm₈ hwf₈ rfl (n := 8) (by simp) (by native_decide) hM₇ rfl
  have hE₈ := kept hpre hm₈ hwf₈ rfl (length_be32 _) (by native_decide) hE₇ rfl
  have h0₈ := regIs_keep hm₈ rfl h0₇
  have h1₈ := regIs_keep hm₈ rfl h1₇
  have h2₈ := regIs_keep hm₈ rfl h2₇
  have hI₈ := Inputs.of_piece hpre hm₈ hwf₈ rfl rfl hI₇
  have hL₈ := Low.of_piece hpre hm₈ hwf₈ rfl rfl hL₇
  have hS₈' := hS₇'.trans hS₈
  -- p9: X19 `6168`, the message's bytes `8 .. 40` to `4544`, the 80 bytes copied to `4456`;
  -- `keccak256::hash`
  have hwf₉ : (penv r m₈ []).WF := r.frame_wf hpre hF₈ _
  have hm₉₀ : Match (penv r m₈ []) s9 m₈ :=
    r.match_frame hpre hF₈ ⟨regIs_ptr0 (o := 6168) h0₈, regIs_ptr0 (o := 4456) h1₈,
      h2₈, regIs_ptr0 (o := 2856) (RegIs.of_savedBut hS₈' rfl (by native_decide) h26),
      regIs_ptr0 (o := 6512) hF₈.2.1, trivial⟩ trivial trivial trivial
  refine Run.callStep r hp p9_in (j' := b5Offset) rfl hwf₉ run_p9 hm₉₀ hc.hash
    fun m₉ hm₉ ↦ ?_
  obtain ⟨hF₉, hS₉⟩ := Frame.of_piece hpre hwf₉ hm₉₀ hm₉ rfl rfl hF₈
  have h0₉ : Run.RegIs m₉ .X0 (r.off 6168) := regIs_ptr' hm₉ 6168 rfl
  have h1₉ : Run.RegIs m₉ .X1 (r.off 4456) := regIs_ptr' hm₉ 4456 rfl
  have h19₉ : Run.RegIs m₉ .X19 (r.off 6168) := regIs_ptr' hm₉ 6168 rfl
  have hx2 : m₉.regs.X2.toNat = 124 := by
    show (m₉.regs.getXReg .X2).toBitVec.toNat = 124
    rw [regIs_lit hm₉ rfl]
    rfl
  -- the message at `4536`
  have hMg : BytesAt m₉.dmem (r.off 4536) (slice r.msgB 0 40) := by
    have h0 := kept hpre hm₉ hwf₉ rfl (n := 8) (by simp) (by native_decide) hM₈ rfl
    have h1 := write_reg hm₉ (o := 4544) (n := 8) (by native_decide) rfl hX11₈
    have h2 := write_reg hm₉ (o := 4552) (n := 8) (by native_decide) rfl hX9₈
    have h3 := write_reg hm₉ (o := 4560) (n := 8) (by native_decide) rfl hX8₈
    have h4 := write_reg hm₉ (o := 4568) (n := 8) (by native_decide) rfl hX10₈
    have h34 := BytesAt.cat h3 h4 (by simp)
    rw [slice_append _ (a := 24) (b := 8) (c := 8) (d := 32) (e := 16) rfl rfl] at h34
    have h234 := BytesAt.cat h2 h34 (by simp)
    rw [slice_append _ (a := 16) (b := 8) (c := 16) (d := 24) (e := 24) rfl rfl] at h234
    have h1234 := BytesAt.cat h1 h234 (by simp)
    rw [slice_append _ (a := 8) (b := 8) (c := 24) (d := 16) (e := 32) rfl rfl] at h1234
    have h := BytesAt.cat h0 h1234 (by simp)
    rwa [slice_append _ (a := 0) (b := 8) (c := 32) (d := 8) (e := 40) rfl rfl] at h
  have hIn : BytesAt m₉.dmem (r.off 4456) (input124 r) := by
    have hA := copy0 hm₉ (r' := 0) (o' := 2856) (o := 4456) (by native_decide) rfl (length_pre80 r) h80
    have hE := kept hpre hm₉ hwf₉ rfl (length_be32 _) (by native_decide) hE₈ rfl
    exact BytesAt.cat hA (BytesAt.cat hMg hE (by simp)) (by rw [length_pre80])
  refine ⟨r.hash_pre hpre hF₉ h0₉ h1₉ hx2 (by native_decide) (by native_decide) (by native_decide), fun m₁₀ hQ ↦ ?_⟩
  obtain ⟨hD, hout, hS₁₀⟩ := r.hash_out h0₉ h1₉ hx2 hQ
  have hlen : (input124 r).length = 124 := length_input124 r
  rw [← hlen, bytesOf_of_bytesAt hIn, input124_eq] at hD
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6168 →
      BytesAt m₉.dmem (r.off o) bs → BytesAt m₁₀.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hF₉ (a := 6168) (n := 32) (by native_decide) le_rfl hout (by omega)
      (.inl ho) h
  have hI₉ := Inputs.of_piece hpre hm₉ hwf₉ rfl rfl hI₈
  have hL₉ := Low.of_piece hpre hm₉ hwf₉ rfl rfl hL₈
  have hSall := (hS₈'.trans hS₉).trans (Digest.Saved.butX hS₁₀)
  refine .done _ ⟨rfl, r.frame_of_call hpre hF₉ hS₁₀ (by native_decide) le_rfl hout,
    ⟨hk (by simp [length_keyMem]) hI₉.1, hk (by simp [length_sigMem']) hI₉.2⟩, hD,
    RegIs.of_saved hS₁₀ rfl h19₉, RegIs.of_savedBut hSall rfl (by native_decide) h23,
    RegIs.of_savedBut hSall rfl (by native_decide) h24, RegIs.of_savedBut hSall rfl (by native_decide) h26,
    hk (by simp [length_wordBytes]) hL₉.1, hk (by simp [length_wordBytes]) hL₉.2.1,
    hk (by simp [length_be32]) hL₉.2.2⟩

end

end NativeRustcArm.XmssVerifyProof
