module

public import NativeRustcArm.XmssVerify.Digest.Glue

/-!
# Region 2, the message digest: `b4`

`b4` builds the digest's input `R | P | root | FRAME | M | BE32(e)` in two steps (`Exec.lean`):
the first 80 bytes at `2856` from the raw signature, the key and `FRAME`'s first 16 bytes and the
immediate `T160` (`p1` to `p8`; the message goes there too), then copied to `4456` with the
message and `BE32(e)` after them (`p9`); it calls `keccak256::hash` of the 124 bytes into
`6168`: the digest (`digest_spec`). It stores `e` at `12` and `BE32(e)` at `468`.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify Digest
  LeanVM.Protocol.KeccakHash

public section

namespace Digest

/-- The input's first 80 bytes as `p1` to `p8` store them at `2856`: `R` (the signature's bytes
`0 .. 20`), `P` (the key's `20 .. 40`), the root (the key's `0 .. 20`) and `FRAME`. -/
@[expose] def pre80 (r : Run) : List UInt8 :=
  slice r.sigB 0 20 ++ (slice r.pkB 20 20 ++ (slice r.pkB 0 20 ++ frame))

/-- The input as `p9` stores it at `4456`: the 80 bytes, the message, `BE32(e)`. -/
@[expose] def input124 (r : Run) : List UInt8 := pre80 r ++ (slice r.msgB 0 40 ++ be32 r.e)

theorem length_pre80 (r : Run) : (pre80 r).length = 80 := by
  simp only [pre80, List.length_append, length_slice (show 0 + 20 ≤ r.sigB.length by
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

theorem len_sig (r : Run) {a b : Nat} (h : a + b ≤ 2260) : (slice r.sigB a b).length = b :=
  length_slice (by rw [r.hsig]; exact h)

/-- `FRAME`: its bytes `0 .. 16` from rustc's data, then `T160`. -/
theorem frame_eq : slice (frame.take 16) 0 16 ++
    (List.range 4).map (byteOf (BitVec.ofNat 64 808857940)) = frame := by
  decide

/-- **The digest's input**: the 124 bytes at `4456`. -/
theorem input124_eq (r : Run) :
    input124 r = digestInput r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB := by
  have hR : r.sig.randomizer = slice r.sigB 0 20 := by
    simp [slice, Run.sig, Signature.fromBytes]
  have hP : r.pp = slice r.pkB 20 20 := by
    simp [slice, Run.pp, Run.pk, PublicKey.fromBytes, r.hpk]
  have hT : r.pk.merkleRoot = slice r.pkB 0 20 := by simp [slice, Run.pk, PublicKey.fromBytes]
  rw [digestInput, hR, hP, hT, ← slice_all r.hmsg]
  simp only [input124, pre80, List.append_assoc]

/-- The low 4 bytes of the zero-extended leaf index are its little-endian bytes. -/
theorem u32_low (e : UInt32) :
    (List.range 4).map (byteOf e.toUInt64.toBitVec) = u32Bytes e := by
  apply List.ext_getElem (by simp [u32Bytes, leBytes])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, u32Bytes, leBytes]
  rw [byteOf, show e.toUInt64.toBitVec.toNat = e.toNat by simp, Nat.pow_mul]

/-- `BE32(e)` as `REV` of X25 stores it. -/
theorem be32_rev (e : UInt32) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 e.toUInt64.toBitVec)) = be32 e := by
  rw [rev_bytes]
  congr 1
  apply UInt32.toNat_inj.mp
  simp

theorem p1_in : p1.IsInfixAt Xmss.XmssVerify.code b4Offset := infix_take b4_in_code
theorem p2_in : p2.IsInfixAt Xmss.XmssVerify.code (b4Offset + 2) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p3_in : p3.IsInfixAt Xmss.XmssVerify.code (b4Offset + 4) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p4_in : p4.IsInfixAt Xmss.XmssVerify.code (b4Offset + 8) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p5_in : p5.IsInfixAt Xmss.XmssVerify.code (b4Offset + 14) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p6_in : p6.IsInfixAt Xmss.XmssVerify.code (b4Offset + 17) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p7_in : p7.IsInfixAt Xmss.XmssVerify.code (b4Offset + 21) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p8_in : p8.IsInfixAt Xmss.XmssVerify.code (b4Offset + 29) :=
  infix_take (infix_drop b4_in_code (by decide))
theorem p9_in : p9.IsInfixAt Xmss.XmssVerify.code (b4Offset + 33) :=
  infix_drop b4_in_code (by decide)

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

/-- **The message digest**: from `b4`, the machine reaches `b5` with the digest at `6168`. -/
theorem digest_spec : DigestSpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, h19, h20, h21, h22, h23, h24, h25, h27, h8⟩ := hA
  obtain ⟨hpkB, hpkW, hpkA⟩ := r.pre_pk hpre
  obtain ⟨hmsgB, hmsgW, hmsgA⟩ := r.pre_msg hpre
  obtain ⟨hsigB, hsigW, hsigA⟩ := r.pre_sig hpre
  obtain ⟨hctxB, hctxW, hctxA⟩ := r.pre_framedContext hpre
  -- p1: `P`'s bytes `0 .. 16` loaded (X10, X11); X0 `4096`
  have hpk := r.pk_bytesAt hpre hF
  have hwf₁ := wf_piece hpre hF hpk r.hpk hpkW hpkA
  refine Run.piece r hp hpre p1_in (List.cons_ne_nil _ _) run_p1 rfl rfl hwf₁
    (match_piece hpre hF ⟨h19.trans (by simp [Sym.eval, penv]), trivial⟩ trivial h27) hF
    fun m₁ hm₁ hF₁ hS₁ ↦ ?_
  have hX10 : (List.range 8).map (byteOf (m₁.regs.getXReg .X10).toBitVec) = slice r.pkB 20 8 :=
    carry hm₁ (x := .X10) (r := 1) (o := 20) (n := 8) rfl (BytesAt.slice hpk 20 8)
      (length_slice (by simp [r.hpk])) (by decide)
  have hX11 : (List.range 8).map (byteOf (m₁.regs.getXReg .X11).toBitVec) = slice r.pkB 28 8 :=
    carry hm₁ (x := .X11) (r := 1) (o := 28) (n := 8) rfl (BytesAt.slice hpk 28 8)
      (length_slice (by simp [r.hpk])) (by decide)
  have h0₁ : Run.RegIs m₁ .X0 (r.off 4096) := regIs_ptr' hm₁ 4096 rfl
  have h19₁ : Run.RegIs m₁ .X19 (r.pkPtr + 20) :=
    (hm₁.regs .X19 _ rfl).trans (by simp [Sym.eval, penv])
  have hI₁ := Inputs.of_piece hpre hm₁ hwf₁ rfl rfl hI
  have h8₁ := kept hpre hm₁ hwf₁ rfl (length_wordBytes _) (by decide) h8 rfl
  -- p2: `R`'s bytes `0 .. 16` loaded (X8, X9); X1 `4096`
  have hsig := r.sig_bytesAt hpre hF₁
  have hwf₂ := wf_piece hpre hF₁ hsig r.hsig hsigW hsigA
  refine Run.piece r hp hpre p2_in (List.cons_ne_nil _ _) run_p2 rfl rfl hwf₂
    (match_piece hpre hF₁ ⟨(RegIs.of_savedBut hS₁ rfl (by decide) h22).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₁ rfl (by decide) h27)) hF₁
    fun m₂ hm₂ hF₂ hS₂ ↦ ?_
  have hX8 : (List.range 8).map (byteOf (m₂.regs.getXReg .X8).toBitVec) = slice r.sigB 0 8 :=
    carry hm₂ (x := .X8) (r := 1) (o := 0) (n := 8) rfl (BytesAt.slice hsig 0 8)
      (length_slice (by simp [r.hsig])) (by decide)
  have hX9 : (List.range 8).map (byteOf (m₂.regs.getXReg .X9).toBitVec) = slice r.sigB 8 8 :=
    carry hm₂ (x := .X9) (r := 1) (o := 8) (n := 8) rfl (BytesAt.slice hsig 8 8)
      (length_slice (by simp [r.hsig])) (by decide)
  have h1₂ : Run.RegIs m₂ .X1 (r.off 4096) := regIs_ptr' hm₂ 4096 rfl
  have h0₂ := regIs_keep hm₂ rfl h0₁
  have h19₂ := regIs_keep hm₂ rfl h19₁
  have hX10₂ := bytes_keep hm₂ rfl hX10
  have hX11₂ := bytes_keep hm₂ rfl hX11
  have hI₂ := Inputs.of_piece hpre hm₂ hwf₂ rfl rfl hI₁
  have h8₂ := kept hpre hm₂ hwf₂ rfl (length_wordBytes _) (by decide) h8₁ rfl
  have hS₂' := hS₁.trans hS₂
  -- p3: the message's bytes `0 .. 8` loaded (X12), `P`'s bytes `0 .. 8` to `2876`; X0 `6168`,
  -- X1 `4456`
  have hmsg := r.msg_bytesAt hpre hF₂
  have hwf₃ := wf_piece hpre hF₂ hmsg r.hmsg hmsgW hmsgA
  refine Run.piece r hp hpre p3_in (List.cons_ne_nil _ _) run_p3 rfl rfl hwf₃
    (match_piece hpre hF₂ ⟨(RegIs.of_savedBut hS₂' rfl (by decide) h20).trans
      (by simp [Sym.eval, penv]), regIs_ptr0 (o := 4096) h0₂, regIs_ptr0 (o := 4096) h1₂,
      trivial⟩ trivial (RegIs.of_savedBut hS₂' rfl (by decide) h27)) hF₂
    fun m₃ hm₃ hF₃ hS₃ ↦ ?_
  have hX12 : (List.range 8).map (byteOf (m₃.regs.getXReg .X12).toBitVec) = slice r.msgB 0 8 :=
    carry hm₃ (x := .X12) (r := 1) (o := 0) (n := 8) rfl (BytesAt.slice hmsg 0 8)
      (length_slice (by simp [r.hmsg])) (by decide)
  have h0₃ : Run.RegIs m₃ .X0 (r.off 6168) := regIs_ptr' hm₃ 6168 rfl
  have h1₃ : Run.RegIs m₃ .X1 (r.off 4456) := regIs_ptr' hm₃ 4456 rfl
  have hC₃ : BytesAt m₃.dmem (r.off 2876) (slice r.pkB 20 8) := by
    have := write_val hm₃ (o := 2876) (n := 8) (v := .reg .X10) (by decide) rfl
    rwa [show (Sym.reg .X10).eval (penv r m₂ [(r.msgPtr, 40)]) =
      (m₂.regs.getXReg .X10).toBitVec from rfl, hX10₂] at this
  have h19₃ := regIs_keep hm₃ rfl h19₂
  have hX8₃ := bytes_keep hm₃ rfl hX8
  have hX9₃ := bytes_keep hm₃ rfl hX9
  have hX10₃ := bytes_keep hm₃ rfl hX10₂
  have hX11₃ := bytes_keep hm₃ rfl hX11₂
  have hI₃ := Inputs.of_piece hpre hm₃ hwf₃ rfl rfl hI₂
  have h8₃ := kept hpre hm₃ hwf₃ rfl (length_wordBytes _) (by decide) h8₂ rfl
  have hS₃' := hS₂'.trans hS₃
  -- p4: `P`'s bytes `16 .. 20` loaded (X10), `R`'s bytes `0 .. 16` to `2856`; X2 `124`, X8
  -- `FRAME`'s address
  have hpk₄ := r.pk_bytesAt hpre hF₃
  have hwf₄ := wf_piece hpre hF₃ hpk₄ r.hpk hpkW hpkA
  refine Run.piece r hp hpre p4_in (List.cons_ne_nil _ _) run_p4 rfl rfl hwf₄
    (match_piece hpre hF₃ ⟨h19₃.trans (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₃' rfl (by decide) h27)) hF₃
    fun m₄ hm₄ hF₄ hS₄ ↦ ?_
  have hX10₄ : (List.range 4).map (byteOf (m₄.regs.getXReg .X10).toBitVec) = slice r.pkB 36 4 :=
    carry hm₄ (x := .X10) (r := 1) (o := 36) (n := 4) rfl (BytesAt.slice hpk₄ 36 4)
      (length_slice (by simp [r.hpk])) (by decide)
  have h2₄ : Run.RegIs m₄ .X2 (BitVec.ofNat 64 124) := regIs_lit hm₄ rfl
  have hX8₄ : Run.RegIs m₄ .X8 (Labels.label framedContextLabel).toBitVec := hm₄.regs .X8 _ rfl
  have hR₄ : BytesAt m₄.dmem (r.off 2856) (slice r.sigB 0 16) := by
    have h1 := write_val hm₄ (o := 2856) (n := 8) (v := .reg .X8) (by decide) rfl
    have h2 := write_val hm₄ (o := 2864) (n := 8) (v := .reg .X9) (by decide) rfl
    rw [show (Sym.reg .X8).eval (penv r m₃ [(r.pkPtr, 40)]) = (m₃.regs.getXReg .X8).toBitVec
      from rfl, hX8₃] at h1
    rw [show (Sym.reg .X9).eval (penv r m₃ [(r.pkPtr, 40)]) = (m₃.regs.getXReg .X9).toBitVec
      from rfl, hX9₃] at h2
    have := BytesAt.cat h1 h2 (by rw [length_slice (by simp [r.hsig])])
    rwa [slice_append _ (a := 0) (b := 8) (c := 8) (d := 8) (e := 16) rfl rfl] at this
  have h0₄ := regIs_keep hm₄ rfl h0₃
  have h1₄ := regIs_keep hm₄ rfl h1₃
  have hX12₄ := bytes_keep hm₄ rfl hX12
  have hX11₄ := bytes_keep hm₄ rfl hX11₃
  have hC₄ := kept hpre hm₄ hwf₄ rfl (length_slice (by simp [r.hpk])) (by decide) hC₃ rfl
  have hI₄ := Inputs.of_piece hpre hm₄ hwf₄ rfl rfl hI₃
  have h8₄ := kept hpre hm₄ hwf₄ rfl (length_wordBytes _) (by decide) h8₃ rfl
  have hS₄' := hS₃'.trans hS₄
  -- p5: `R`'s bytes `16 .. 20` loaded (X9), `P`'s bytes `16 .. 20` to `2892`; X19 `4096`
  have hsig₅ := r.sig_bytesAt hpre hF₄
  have hwf₅ := wf_piece hpre hF₄ hsig₅ r.hsig hsigW hsigA
  refine Run.piece r hp hpre p5_in (List.cons_ne_nil _ _) run_p5 rfl rfl hwf₅
    (match_piece hpre hF₄ ⟨(RegIs.of_savedBut hS₄' rfl (by decide) h22).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₄' rfl (by decide) h27)) hF₄
    fun m₅ hm₅ hF₅ hS₅ ↦ ?_
  have hX9₅ : (List.range 4).map (byteOf (m₅.regs.getXReg .X9).toBitVec) = slice r.sigB 16 4 :=
    carry hm₅ (x := .X9) (r := 1) (o := 16) (n := 4) rfl (BytesAt.slice hsig₅ 16 4)
      (length_slice (by simp [r.hsig])) (by decide)
  have h19₅ : Run.RegIs m₅ .X19 (r.off 4096) := regIs_ptr' hm₅ 4096 rfl
  have hD₅ : BytesAt m₅.dmem (r.off 2892) (slice r.pkB 36 4) := by
    have := write_val hm₅ (o := 2892) (n := 4) (v := .reg .X10) (by decide) rfl
    rwa [show (Sym.reg .X10).eval (penv r m₄ [(r.sigPtr, 2260)]) =
      (m₄.regs.getXReg .X10).toBitVec from rfl, hX10₄] at this
  have h0₅ := regIs_keep hm₅ rfl h0₄
  have h1₅ := regIs_keep hm₅ rfl h1₄
  have hX8₅ := regIs_keep hm₅ rfl hX8₄
  have hX10₅ := bytes_keep hm₅ rfl hX10₄
  have hX11₅ := bytes_keep hm₅ rfl hX11₄
  have hX12₅ := bytes_keep hm₅ rfl hX12₄
  have h2₅ := regIs_keep hm₅ rfl h2₄
  have hR₅ := kept hpre hm₅ hwf₅ rfl (length_slice (by simp [r.hsig])) (by decide) hR₄ rfl
  have hC₅ := kept hpre hm₅ hwf₅ rfl (length_slice (by simp [r.hpk])) (by decide) hC₄ rfl
  have hI₅ := Inputs.of_piece hpre hm₅ hwf₅ rfl rfl hI₄
  have h8₅ := kept hpre hm₅ hwf₅ rfl (length_wordBytes _) (by decide) h8₄ rfl
  have hS₅' := hS₄'.trans hS₅
  -- p6: `FRAME`'s bytes `0 .. 16` loaded (X8, X10), `P`'s bytes `8 .. 16` to `2884`, `R`'s bytes
  -- `16 .. 20` to `2872`; X19 `6168`
  have hctx := r.framedContext_bytesAt hpre hF₅
  have hwf₆ := wf_piece hpre hF₅ hctx (by decide : (frame.take 16).length = 16) hctxW hctxA
  refine Run.piece r hp hpre p6_in (List.cons_ne_nil _ _) run_p6 rfl rfl hwf₆
    (match_piece hpre hF₅ ⟨hX8₅, regIs_ptr0 (o := 4096) h19₅, trivial⟩ ⟨rfl, trivial⟩
      (RegIs.of_savedBut hS₅' rfl (by decide) h27)) hF₅
    fun m₆ hm₆ hF₆ hS₆ ↦ ?_
  have hX8₆ : (List.range 8).map (byteOf (m₆.regs.getXReg .X8).toBitVec) = slice (frame.take 16) 0 8 :=
    carry hm₆ (x := .X8) (r := 1) (o := 0) (n := 8) rfl (BytesAt.slice hctx 0 8)
      (rfl) (by decide)
  have hX10₆ : (List.range 8).map (byteOf (m₆.regs.getXReg .X10).toBitVec) = slice (frame.take 16) 8 8 :=
    carry hm₆ (x := .X10) (r := 1) (o := 8) (n := 8) rfl (BytesAt.slice hctx 8 8)
      (rfl) (by decide)
  have h19₆ : Run.RegIs m₆ .X19 (r.off 6168) := regIs_ptr' hm₆ 6168 rfl
  have hE₆ : BytesAt m₆.dmem (r.off 2872) (slice r.sigB 16 4) := by
    have := write_val hm₆ (o := 2872) (n := 4) (v := .reg .X9) (by decide) rfl
    rwa [show (Sym.reg .X9).eval (penv r m₅ [(framedContextAddr, 16)]) =
      (m₅.regs.getXReg .X9).toBitVec from rfl, hX9₅] at this
  have hF₆' : BytesAt m₆.dmem (r.off 2884) (slice r.pkB 28 8) := by
    have := write_val hm₆ (o := 2884) (n := 8) (v := .reg .X11) (by decide) rfl
    rwa [show (Sym.reg .X11).eval (penv r m₅ [(framedContextAddr, 16)]) =
      (m₅.regs.getXReg .X11).toBitVec from rfl, hX11₅] at this
  have h0₆ := regIs_keep hm₆ rfl h0₅
  have h1₆ := regIs_keep hm₆ rfl h1₅
  have hX12₆ := bytes_keep hm₆ rfl hX12₅
  have h2₆ := regIs_keep hm₆ rfl h2₅
  have hR₆ := kept hpre hm₆ hwf₆ rfl (length_slice (by simp [r.hsig])) (by decide) hR₅ rfl
  have hC₆ := kept hpre hm₆ hwf₆ rfl (length_slice (by simp [r.hpk])) (by decide) hC₅ rfl
  have hD₆ := kept hpre hm₆ hwf₆ rfl (length_slice (by simp [r.hpk])) (by decide) hD₅ rfl
  -- `R | P` at `2856`
  have hA₆ : BytesAt m₆.dmem (r.off 2856) (slice r.sigB 0 20 ++ slice r.pkB 20 20) := by
    have h1 := BytesAt.cat hR₆ hE₆ (by rw [length_slice (by simp [r.hsig])])
    have h2 := BytesAt.cat hC₆ hF₆' (by rw [length_slice (by simp [r.hpk])])
    have h3 := BytesAt.cat h2 hD₆ (by simp)
    have h4 := BytesAt.cat h1 h3 (by simp)
    rwa [slice_append _ (a := 0) (b := 16) (c := 4) (d := 16) (e := 20) rfl rfl,
      slice_append _ (a := 20) (b := 8) (c := 8) (d := 28) (e := 16) rfl rfl,
      slice_append _ (a := 20) (b := 16) (c := 4) (d := 36) (e := 20) rfl rfl] at h4
  have hI₆ := Inputs.of_piece hpre hm₆ hwf₆ rfl rfl hI₅
  have h8₆ := kept hpre hm₆ hwf₆ rfl (length_wordBytes _) (by decide) h8₅ rfl
  have hS₆' := hS₅'.trans hS₆
  -- p7: the root's bytes `0 .. 16` and `16 .. 20` loaded (X11, X9), `FRAME`'s bytes `0 .. 16` to
  -- `2916`, `T160` to `2932`, the root's bytes `8 .. 16` to `2904`
  have hpk₇ := r.pk_bytesAt hpre hF₆
  have hwf₇ := wf_piece hpre hF₆ hpk₇ r.hpk hpkW hpkA
  refine Run.piece r hp hpre p7_in (List.cons_ne_nil _ _) run_p7 rfl rfl hwf₇
    (match_piece hpre hF₆ ⟨(RegIs.of_savedBut hS₆' rfl (by decide) h21).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₆' rfl (by decide) h27)) hF₆
    fun m₇ hm₇ hF₇ hS₇ ↦ ?_
  have hX11₇ : (List.range 8).map (byteOf (m₇.regs.getXReg .X11).toBitVec) = slice r.pkB 0 8 :=
    carry hm₇ (x := .X11) (r := 1) (o := 0) (n := 8) rfl (BytesAt.slice hpk₇ 0 8)
      (length_slice (by simp [r.hpk])) (by decide)
  have hX9₇ : (List.range 4).map (byteOf (m₇.regs.getXReg .X9).toBitVec) = slice r.pkB 16 4 :=
    carry hm₇ (x := .X9) (r := 1) (o := 16) (n := 4) rfl (BytesAt.slice hpk₇ 16 4)
      (length_slice (by simp [r.hpk])) (by decide)
  have hG₇ : BytesAt m₇.dmem (r.off 2932) ((List.range 4).map (byteOf (BitVec.ofNat 64 808857940))) :=
    write_val hm₇ (o := 2932) (n := 4) (v := .lit 808857940) (by decide) rfl
  have hH₇ : BytesAt m₇.dmem (r.off 2904) (slice r.pkB 8 8) :=
    copy0 hm₇ (r' := 1) (o' := 8) (by decide) rfl (length_slice (by simp [r.hpk]))
      (BytesAt.slice hpk₇ 8 8)
  have hJ₇ : BytesAt m₇.dmem (r.off 2916) (slice (frame.take 16) 0 8) := by
    have := write_val hm₇ (o := 2916) (n := 8) (v := .reg .X8) (by decide) rfl
    rwa [show (Sym.reg .X8).eval (penv r m₆ [(r.pkPtr, 40)]) = (m₆.regs.getXReg .X8).toBitVec
      from rfl, hX8₆] at this
  have hK₇ : BytesAt m₇.dmem (r.off 2924) (slice (frame.take 16) 8 8) := by
    have := write_val hm₇ (o := 2924) (n := 8) (v := .reg .X10) (by decide) rfl
    rwa [show (Sym.reg .X10).eval (penv r m₆ [(r.pkPtr, 40)]) = (m₆.regs.getXReg .X10).toBitVec
      from rfl, hX10₆] at this
  -- `FRAME` at `2916`
  have hFr₇ : BytesAt m₇.dmem (r.off 2916) frame := by
    have h1 := BytesAt.cat hJ₇ hK₇ rfl
    have h2 := BytesAt.cat h1 hG₇ rfl
    rwa [slice_append _ (a := 0) (b := 8) (c := 8) (d := 8) (e := 16) rfl rfl, frame_eq] at h2
  have h0₇ := regIs_keep hm₇ rfl h0₆
  have h1₇ := regIs_keep hm₇ rfl h1₆
  have h19₇ := regIs_keep hm₇ rfl h19₆
  have hX12₇ := bytes_keep hm₇ rfl hX12₆
  have h2₇ := regIs_keep hm₇ rfl h2₆
  have hA₇ := kept hpre hm₇ hwf₇ rfl (n := 40) (by simp) (by decide) hA₆ rfl
  have hI₇ := Inputs.of_piece hpre hm₇ hwf₇ rfl rfl hI₆
  have h8₇ := kept hpre hm₇ hwf₇ rfl (length_wordBytes _) (by decide) h8₆ rfl
  have hS₇' := hS₆'.trans hS₇
  -- p8: the message's bytes `8 .. 40` loaded (X11, X9, X8, X10), the root's bytes `0 .. 8` and
  -- `16 .. 20` to `2896` and `2912`
  have hmsg₈ := r.msg_bytesAt hpre hF₇
  have hwf₈ := wf_piece hpre hF₇ hmsg₈ r.hmsg hmsgW hmsgA
  refine Run.piece r hp hpre p8_in (List.cons_ne_nil _ _) run_p8 rfl rfl hwf₈
    (match_piece hpre hF₇ ⟨(RegIs.of_savedBut hS₇' rfl (by decide) h20).trans
      (by simp [Sym.eval, penv]), trivial⟩ trivial
      (RegIs.of_savedBut hS₇' rfl (by decide) h27)) hF₇
    fun m₈ hm₈ hF₈ hS₈ ↦ ?_
  have hX11₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X11).toBitVec) = slice r.msgB 8 8 :=
    carry hm₈ (x := .X11) (r := 1) (o := 8) (n := 8) rfl (BytesAt.slice hmsg₈ 8 8)
      (length_slice (by simp [r.hmsg])) (by decide)
  have hX9₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X9).toBitVec) = slice r.msgB 16 8 :=
    carry hm₈ (x := .X9) (r := 1) (o := 16) (n := 8) rfl (BytesAt.slice hmsg₈ 16 8)
      (length_slice (by simp [r.hmsg])) (by decide)
  have hX8₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X8).toBitVec) = slice r.msgB 24 8 :=
    carry hm₈ (x := .X8) (r := 1) (o := 24) (n := 8) rfl (BytesAt.slice hmsg₈ 24 8)
      (length_slice (by simp [r.hmsg])) (by decide)
  have hX10₈ : (List.range 8).map (byteOf (m₈.regs.getXReg .X10).toBitVec) = slice r.msgB 32 8 :=
    carry hm₈ (x := .X10) (r := 1) (o := 32) (n := 8) rfl (BytesAt.slice hmsg₈ 32 8)
      (length_slice (by simp [r.hmsg])) (by decide)
  have hL₈ : BytesAt m₈.dmem (r.off 2896) (slice r.pkB 0 8) := by
    have := write_val hm₈ (o := 2896) (n := 8) (v := .reg .X11) (by decide) rfl
    rwa [show (Sym.reg .X11).eval (penv r m₇ [(r.msgPtr, 40)]) =
      (m₇.regs.getXReg .X11).toBitVec from rfl, hX11₇] at this
  have hM₈ : BytesAt m₈.dmem (r.off 2912) (slice r.pkB 16 4) := by
    have := write_val hm₈ (o := 2912) (n := 4) (v := .reg .X9) (by decide) rfl
    rwa [show (Sym.reg .X9).eval (penv r m₇ [(r.msgPtr, 40)]) =
      (m₇.regs.getXReg .X9).toBitVec from rfl, hX9₇] at this
  have h0₈ := regIs_keep hm₈ rfl h0₇
  have h1₈ := regIs_keep hm₈ rfl h1₇
  have h19₈ := regIs_keep hm₈ rfl h19₇
  have hX12₈ := bytes_keep hm₈ rfl hX12₇
  have h2₈ := regIs_keep hm₈ rfl h2₇
  have hH₈ := kept hpre hm₈ hwf₈ rfl (length_slice (by simp [r.hpk])) (by decide) hH₇ rfl
  have hFr₈ := kept hpre hm₈ hwf₈ rfl (n := 20) rfl (by decide) hFr₇ rfl
  have hA₈ := kept hpre hm₈ hwf₈ rfl (n := 40) (by simp) (by decide) hA₇ rfl
  -- `pre80` at `2856`
  have h80 : BytesAt m₈.dmem (r.off 2856) (pre80 r) := by
    have h1 := BytesAt.cat hL₈ hH₈ (by rw [length_slice (by simp [r.hpk])])
    have h2 := BytesAt.cat h1 hM₈ (by simp)
    have h3 := BytesAt.cat h2 hFr₈ (by simp)
    have h4 := BytesAt.cat hA₈ h3 (by simp)
    rw [slice_append _ (a := 0) (b := 8) (c := 8) (d := 8) (e := 16) rfl rfl,
      slice_append _ (a := 0) (b := 16) (c := 4) (d := 16) (e := 20) rfl rfl] at h4
    simpa only [pre80, List.append_assoc] using h4
  have hI₈ := Inputs.of_piece hpre hm₈ hwf₈ rfl rfl hI₇
  have h8₈ := kept hpre hm₈ hwf₈ rfl (length_wordBytes _) (by decide) h8₇ rfl
  have hS₈' := hS₇'.trans hS₈
  -- p9: the message to `4536`, the 80 bytes copied to `4456`, `e` to `12`, `BE32(e)` to `468`
  -- and `4576`; `keccak256::hash`
  have hwf₉ : (penv r m₈ []).WF := r.frame_wf hpre hF₈ _
  have hm₉₀ : Match (penv r m₈ []) s9 m₈ :=
    r.match_frame hpre hF₈ ⟨regIs_ptr0 (o := 6168) h0₈, regIs_ptr0 (o := 4456) h1₈,
      h2₈, regIs_ptr0 (o := 2856) (RegIs.of_savedBut hS₈' rfl (by decide) h27),
      regIs_ptr0 (o := 6512) hF₈.2.1, trivial⟩ trivial trivial trivial
  refine Run.callStep r hp p9_in (j' := b5Offset) rfl hwf₉ run_p9 hm₉₀ hc.hash
    fun m₉ hm₉ ↦ ?_
  obtain ⟨hF₉, hS₉⟩ := Frame.of_piece hpre hwf₉ hm₉₀ hm₉ rfl rfl hF₈
  have h0₉ : Run.RegIs m₉ .X0 (r.off 6168) := regIs_ptr' hm₉ 6168 rfl
  have h1₉ : Run.RegIs m₉ .X1 (r.off 4456) := regIs_ptr' hm₉ 4456 rfl
  have hx2 : m₉.regs.X2.toNat = 124 := by
    show (m₉.regs.getXReg .X2).toBitVec.toNat = 124
    rw [regIs_lit hm₉ rfl]
    rfl
  have hX11₉ := hX11₈
  have h25₈ := RegIs.of_savedBut hS₈' rfl (by decide) h25
  have hrev : (Sym.un .rev .W32 (.reg .X25)).eval (penv r m₈ []) =
      UnOp.apply .rev .W32 r.e.toUInt64.toBitVec := by
    show UnOp.apply .rev .W32 (m₈.regs.getXReg .X25).toBitVec = _
    rw [h25₈]
  have hE₉ : BytesAt m₉.dmem (r.off 4576) (be32 r.e) := by
    have := write_val hm₉ (o := 4576) (n := 4) (v := .un .rev .W32 (.reg .X25)) (by decide) rfl
    rwa [hrev, be32_rev] at this
  have hB₉ : BytesAt m₉.dmem (r.off 468) (be32 r.e) := by
    have := write_val hm₉ (o := 468) (n := 4) (v := .un .rev .W32 (.reg .X25)) (by decide) rfl
    rwa [hrev, be32_rev] at this
  have hW₉ : BytesAt m₉.dmem (r.off 12) ((List.range 4).map (byteOf r.e.toUInt64.toBitVec)) := by
    have := write_val hm₉ (o := 12) (n := 4) (v := .reg .X25) (by decide) rfl
    rwa [show (Sym.reg .X25).eval (penv r m₈ []) = (m₈.regs.getXReg .X25).toBitVec from rfl,
      h25₈] at this
  -- the message from the registers
  have hMg : BytesAt m₉.dmem (r.off 4536) (slice r.msgB 0 40) := by
    have h1 := write_val hm₉ (o := 4536) (n := 8) (v := .reg .X12) (by decide) rfl
    have h2 := write_val hm₉ (o := 4544) (n := 8) (v := .reg .X11) (by decide) rfl
    have h3 := write_val hm₉ (o := 4552) (n := 8) (v := .reg .X9) (by decide) rfl
    have h4 := write_val hm₉ (o := 4560) (n := 8) (v := .reg .X8) (by decide) rfl
    have h5 := write_val hm₉ (o := 4568) (n := 8) (v := .reg .X10) (by decide) rfl
    rw [show (Sym.reg .X12).eval (penv r m₈ []) = (m₈.regs.getXReg .X12).toBitVec from rfl,
      hX12₈] at h1
    rw [show (Sym.reg .X11).eval (penv r m₈ []) = (m₈.regs.getXReg .X11).toBitVec from rfl,
      hX11₈] at h2
    rw [show (Sym.reg .X9).eval (penv r m₈ []) = (m₈.regs.getXReg .X9).toBitVec from rfl,
      hX9₈] at h3
    rw [show (Sym.reg .X8).eval (penv r m₈ []) = (m₈.regs.getXReg .X8).toBitVec from rfl,
      hX8₈] at h4
    rw [show (Sym.reg .X10).eval (penv r m₈ []) = (m₈.regs.getXReg .X10).toBitVec from rfl,
      hX10₈] at h5
    have l : ∀ a, a + 8 ≤ 40 → (slice r.msgB a 8).length = 8 := fun a ha ↦
      length_slice (by rw [r.hmsg]; exact ha)
    have h12 := BytesAt.cat h1 h2 (by rw [l 0 (by omega)])
    have h34 := BytesAt.cat h3 h4 (by rw [l 16 (by omega)])
    have h345 := BytesAt.cat h34 h5 (by simp [l 16 (by omega), l 24 (by omega)])
    have h := BytesAt.cat h12 h345 (by simp [l 0 (by omega), l 8 (by omega)])
    rwa [slice_append _ (a := 16) (b := 8) (c := 8) (d := 24) (e := 16) rfl rfl,
      slice_append _ (a := 16) (b := 16) (c := 8) (d := 32) (e := 24) rfl rfl,
      slice_append _ (a := 0) (b := 8) (c := 8) (d := 8) (e := 16) rfl rfl,
      slice_append _ (a := 0) (b := 16) (c := 24) (d := 16) (e := 40) rfl rfl] at h
  have hIn : BytesAt m₉.dmem (r.off 4456) (input124 r) := by
    have hA := copy0 hm₉ (r' := 0) (o' := 2856) (o := 4456) (by decide) rfl (length_pre80 r) h80
    have := BytesAt.cat hA (BytesAt.cat hMg hE₉ (by rw [length_slice (by rw [r.hmsg])]))
      (by rw [length_pre80])
    exact this
  refine ⟨r.hash_pre hpre hF₉ h0₉ h1₉ hx2 (by decide) (by decide) (by decide), fun m₁₀ hQ ↦ ?_⟩
  obtain ⟨hD, hout, hS₁₀⟩ := r.hash_out h0₉ h1₉ hx2 hQ
  have hlen : (input124 r).length = 124 := length_input124 r
  rw [← hlen, bytesOf_of_bytesAt hIn, input124_eq] at hD
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6168 →
      BytesAt m₉.dmem (r.off o) bs → BytesAt m₁₀.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hF₉ (a := 6168) (n := 32) (by decide) le_rfl hout (by omega)
      (.inl ho) h
  have hI₉ := Inputs.of_piece hpre hm₉ hwf₉ rfl rfl hI₈
  have h19₉ := regIs_keep hm₉ rfl h19₈
  have hSall := (hS₈'.trans hS₉).trans (Digest.Saved.butX hS₁₀)
  have hW' : BytesAt m₉.dmem (r.off 12) (u32Bytes r.e) := by
    rw [← u32_low]
    exact hW₉
  refine .done _ ⟨rfl, r.frame_of_call hpre hF₉ hS₁₀ (by decide) le_rfl hout,
    ⟨hk (by simp [length_pkB]) hI₉.1, hk (by simp [length_sigMem']) hI₉.2⟩, hD,
    RegIs.of_saved hS₁₀ rfl h19₉, RegIs.of_savedBut hSall rfl (by decide) h23,
    RegIs.of_savedBut hSall rfl (by decide) h24, RegIs.of_savedBut hSall rfl (by decide) h27,
    hk (by simp [length_u32Bytes]) hW',
    hk (by simp [length_wordBytes])
      (kept hpre hm₉ hwf₉ rfl (length_wordBytes _) (by decide) h8₈ rfl),
    hk (by simp [length_be32]) hB₉⟩

end

end NativeRustcArm.XmssVerifyProof
