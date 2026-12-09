module

public import NativeRustcArm.SphincsVerify.Digest.Idx

/-!
# The index words and the leaves' copy: `b44` and `b45`

`b44` reads the digest's bytes `35 .. 38`, stores the tree's word at `8` and the index at `23840`,
and copies the 28 leaves' words from `10520` to `23848`; `b45` stores the index's words at `0`, `16`,
`24`, `32` and the tree's big-endian bytes at `48`, and sets the FORS loop's registers (`AtFors`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

theorem Run.leaves_eq (r : Run) : leavesBytes r.dg 28 = wordsBytes (r.leaves.map Nat.toUInt64) := by
  unfold leavesBytes leafOf Run.leaves Run.digest messageDigest digestFields
  simp only [List.map_map]
  rfl

/-- **After `b44` and its `memcpy`**: what the digest keeps, the registers `b45` reads, the word
at `8`, the leaves at `23848`. -/
@[expose] def Copied (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X19 (r.off 10520) ∧ Run.RegIs m .X20 r.w0.toBitVec ∧
    Run.RegIs m .X21 (r.off 22544) ∧ Run.RegIs m .X22 r.leaf0.toBitVec ∧
    Run.RegIs m .X24 (r.off 23848) ∧ r.WordAt m 8 r.w8 ∧
    BytesAt m.dmem (r.off 23848) (wordsBytes (r.leaves.map Nat.toUInt64))

variable [NativeRustcArm.Host]

/-- **`b44`**: the tree's word at `8`, the leaves copied. -/
theorem copy_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : AfterLoop r r.dg m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b45Offset ∧ Copied r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b44Offset⟩ := by
  obtain ⟨hK, h20, h21, hD, hL⟩ := hA
  have hlen : r.dg.length = 64 := by
    rw [Run.dg_eq, List.length_append, Run.length_d1, Run.length_d2]
  have hLl : (leavesBytes r.dg 28).length = 224 := by rw [length_leavesBytes]
  have hE := envF_ofMachine r m [] (fun _ ↦ 0)
  have lb := fun (k : Nat) (hk : k < 39) ↦ load_digest_byte hE hD (k := k) (by simp [hlen]; omega)
  have l35 : (r.env m).load 0 22579 1 = BitVec.ofNat 64 (r.dg.getD 35 0).toNat := by
    have := lb 35 (by omega)
    rwa [getD_take39 _ (by omega)] at this
  have l36 : (r.env m).load 0 22580 1 = BitVec.ofNat 64 (r.dg.getD 36 0).toNat := by
    have := lb 36 (by omega)
    rwa [getD_take39 _ (by omega)] at this
  have l37 : (r.env m).load 0 22581 1 = BitVec.ofNat 64 (r.dg.getD 37 0).toNat := by
    have := lb 37 (by omega)
    rwa [getD_take39 _ (by omega)] at this
  have l38 : (r.env m).load 0 22582 1 = BitVec.ofNat 64 (r.dg.getD 38 0).toNat := by
    have := lb 38 (by omega)
    rwa [getD_take39 _ (by omega)] at this
  refine Run.memcpyCallD r hp hpre hc Sphincs.SphincsVerify.b44_in_code
    (j' := Sphincs.SphincsVerify.b45Offset) (by decide) run_b44 (by decide) hK
    (knownOK_ptr h21 (knownOK_nil m)) (a := 23848) (b := 10520) (n := 224) rfl rfl rfl
    ⟨by decide, by decide⟩ (by decide) (by decide) (bs := leavesBytes r.dg 28) hLl
    fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e20 : Run.RegIs m₁ .X20 r.w0.toBitVec := by
    have h := hm₁.regs .X20 _ rfl
    unfold Run.RegIs
    rw [h]
    exact (x20_eval (r.env m) _ _ _ l35 l36 l37).trans rfl
  have e22 : Run.RegIs m₁ .X22 r.leaf0.toBitVec := by
    have h := hm₁.regs .X22 _ rfl
    unfold Run.RegIs
    rw [h]
    show Env.load _ 0 22582 1 = _
    rw [l38, Run.leaf0, UInt8.toBitVec_toUInt64, ofNat_toNat_u8']
  have e19 := regIs_ptr hm₁ (y := .X19) (o := 10520) rfl
  have e21 := regIs_ptr hm₁ (y := .X21) (o := 22544) rfl
  have e24 := regIs_ptr hm₁ (y := .X24) (o := 23848) rfl
  have w8 : BytesAt m₁.dmem (r.off 8) (wordBytes r.w8) := by
    have := hm₁.bytesAt_write (r := 0) (o := 8) (n := 8) (b := r.base) (sz := 25776) rfl
      (by omega) (v := _) (fun i hi ↦ findWrite_head hi)
    rw [w8_eval (r.env m) _ _ _ l35 l36 l37, bytes_word] at this
    exact this
  refine ⟨hkb 10520 _ (by omega) (by rw [hLl]; decide) hL, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ .done _ ⟨rfl,
    hK₂, regIs_of_saved hS₂ rfl e19, regIs_of_saved hS₂ rfl e20, regIs_of_saved hS₂ rfl e21,
    regIs_of_saved hS₂ rfl e22, regIs_of_saved hS₂ rfl e24,
    hkc₂ 8 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; omega) w8, ?_⟩⟩
  rw [← Run.leaves_eq]
  exact hB₂

omit [NativeRustcArm.Host] in
theorem wordBytes_eq_map (x : UInt64) : wordBytes x = (List.range 8).map (byteOf x.toBitVec) :=
  (bytes_word x.toBitVec).symm

omit [NativeRustcArm.Host] in
theorem Run.leaf0_bv (r : Run) : r.leaf0.toBitVec = BitVec.ofNat 64 (r.dg.getD 38 0).toNat := by
  rw [Run.leaf0, UInt8.toBitVec_toUInt64, ofNat_toNat_u8']

/-- **`b45`**: the index's words, the tree's big-endian bytes and the FORS loop's registers. -/
theorem words_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hC : Copied r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b46Offset ∧ r.AtFors st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b45Offset⟩ := by
  obtain ⟨hK, h19, h20, h21, h22, h24, h8, hLv⟩ := hC
  have hl : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 224 := by
    rw [← Run.leaves_eq, length_leavesBytes]
  refine Run.frameFallD r hp hpre Sphincs.SphincsVerify.b45_in_code
    (j' := Sphincs.SphincsVerify.b46Offset) (by decide) (by decide) run_b45 (by decide) hK
    (knownOK_nil m) fun m₁ hm₁ hK₁ hkb ↦ ?_
  have x20 : ((Sym.reg .X20).eval (r.env m)) = r.w0.toBitVec := h20
  have x22 : ((Sym.reg .X22).eval (r.env m)) = r.leaf0.toBitVec := h22
  have x24 : ((Sym.reg .X24).eval (r.env m)) = r.off 23848 := h24
  have t0 : UnOp.apply (.ubfm 8 25) .W64 r.w0.toBitVec = r.tree0.toBitVec := tree_apply _
  have w0 : r.WordAt m₁ 0 r.w0 := by
    have := hm₁.bytesAt_write (r := 0) (o := 0) (n := 8) (b := r.base) (sz := 25776) rfl
      (by omega) (v := .reg .X20) (by decide)
    rw [x20, bytes_word] at this
    exact this
  have w16 : r.WordAt m₁ 16 r.tree0 := by
    have := hm₁.bytesAt_write (r := 0) (o := 16) (n := 8) (b := r.base) (sz := 25776) rfl
      (by omega) (v := .un (.ubfm 8 25) .W64 (.reg .X20)) (by decide)
    simp only [Sym.eval] at this
    rw [show (r.env m).regs .X20 = r.w0.toBitVec from h20, t0, bytes_word] at this
    exact this
  have w24 : r.WordAt m₁ 24 r.leaf0 := by
    have := hm₁.bytesAt_write (r := 0) (o := 24) (n := 8) (b := r.base) (sz := 25776) rfl
      (by omega) (v := .reg .X22) (by decide)
    rw [x22, bytes_word] at this
    exact this
  have w32 : r.WordAt m₁ 32 (r.addr 23848) := by
    have := hm₁.bytesAt_write (r := 0) (o := 32) (n := 8) (b := r.base) (sz := 25776) rfl
      (by omega) (v := .reg .X24) (by decide)
    rw [x24, bytes_word] at this
    exact this
  have w48 : BytesAt m₁.dmem (r.off 48) (be64 r.tree0) := by
    have := hm₁.bytesAt_write (r := 0) (o := 48) (n := 8) (b := r.base) (sz := 25776) rfl
      (by omega) (v := .un .rev .W64 (.un (.ubfm 8 25) .W64 (.reg .X20))) (by decide)
    simp only [Sym.eval] at this
    rw [show (r.env m).regs .X20 = r.w0.toBitVec from h20, t0, bytes_rev64] at this
    exact this
  have x8 : wordBytes (m₁.regs.getXReg .X8) = be64 r.tree0 := by
    have h := hm₁.regs .X8 _ rfl
    rw [wordBytes_eq_map, h]
    simp only [Sym.eval]
    rw [show (r.env m).regs .X20 = r.w0.toBitVec from h20, t0, bytes_rev64]
  have x20' : Run.RegIs m₁ .X20 (r.off 10720) := by
    have h := hm₁.regs .X20 _ rfl
    unfold Run.RegIs
    rw [h]
    sym_simp
    rw [show (r.env m).regs .X19 = r.off 10520 from h19, Run.off_add]
  have x26 : Run.RegIs m₁ .X26 (r.leaf0 <<< 24).toBitVec := by
    have h := hm₁.regs .X26 _ rfl
    unfold Run.RegIs
    rw [h]
    simp only [Sym.eval]
    rw [show (r.env m).regs .X22 = r.leaf0.toBitVec from h22, Run.leaf0_bv, leaf_apply]
    rfl
  refine .done _ ⟨rfl, hK₁.1, hK₁.2, ⟨w0, ?_, w16, w24⟩, ⟨x8, regIs_lit hm₁ (y := .X9) (c := 198) rfl,
    regIs_ptr hm₁ (y := .X10) (o := 92) rfl, regIs_lit hm₁ (y := .X11) (c := 3) rfl, x20',
    regIs_keep hm₁ rfl h21, regIs_keep hm₁ rfl h24, regIs_lit hm₁ (y := .X25) (c := 136) rfl, x26,
    regIs_lit hm₁ (y := .X28) (c := 0) rfl⟩, ?_, w32, w48⟩
  · exact hkb 8 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h8
  · exact hkb 23848 _ (by omega) (by rw [hl]; decide) hLv

end

end NativeRustcArm.SphincsVerifyProof.Digest
