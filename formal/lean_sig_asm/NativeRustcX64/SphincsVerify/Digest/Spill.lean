module

public import NativeRustcX64.SphincsVerify.Digest.Index

/-!
# The FORS loop's registers and the index's words (x86-64)

`b43` stores the tree's word (`160`, shifted: `144`), the leaf's byte (`152`), the tree's
big-endian bytes (`168`) and the leaf's (`132`), and sets the FORS loop's registers: `AtFors` at
`b44` (`spill_spec`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

public section

variable [Host]

/-- **`b43`**: the index's words and the FORS loop's registers. -/
theorem spill_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hI : Indexed r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b44Offset ∧ r.AtFors st.data)
      ⟨m, r.pc b43Offset⟩ := by
  obtain ⟨hK, hrbx, hr14, hr15, ⟨w, hw136, hw⟩, hidx, hL⟩ := hI
  have hl := length_hDigest r
  have hH : (hDigest r).length = 39 := hl
  refine Run.frameFall r hp hpre b43_in_code (j' := b44Offset) (by decide) (by decide) run_b43
    (by decide) rfl hK (knownOK_nil m _) fun m₁ hm₁ hK₁ hkb₁ ↦ ?_
  have hlow : r.idx &&& (255 : UInt64) = ((hDigest r).getD 38 0).toUInt64 := by
    rw [idx_eq r, low_eq]
  have hrbx' : reg m .rbx = (digestInt [(hDigest r).getD 35 0, (hDigest r).getD 36 0,
      (hDigest r).getD 37 0] 18 <<< 8).toBitVec := by
    rw [hrbx, idx_eq r, tree_eq]
  have hshr : BinOp.apply .shr .W32 (reg m .rbx) (BitVec.ofNat 64 8) =
      (r.idx >>> (8 : UInt64)).toBitVec := by
    rw [hrbx', shr_eq, ← idx_eq r]
  have hr14' : reg m .r14 = ((hDigest r).getD 38 0).toUInt64.toBitVec := by
    rw [hr14, hlow]
  have htrunc : UnOp.apply .trunc .W32 (reg m .r14) = ((hDigest r).getD 38 0).toUInt64.toBitVec := by
    rw [hr14', trunc32_byte]
  have hy : (((hDigest r).getD 38 0).toUInt64.toBitVec).toNat < 256 := by
    simp only [UInt64.toNat_toBitVec, UInt8.toNat_toUInt64]
    exact UInt8.toNat_lt _
  have hv : ((r.key 0).leaf).toNat = (((hDigest r).getD 38 0).toUInt64.toBitVec).toNat := by
    rw [Run.key, key0_leaf, hlow]
    simp
  have htree : (r.key 0).tree = r.idx >>> (8 : UInt64) := by rw [Run.key, key0_tree]
  have e12 : reg m₁ .r12 = UnOp.apply .bswap .W64 (r.idx >>> (8 : UInt64)).toBitVec := by
    have h := hm₁.regs .r12 _ rfl
    simp only [Sym.eval, Env.ofMachine_regs] at h
    exact h.trans (congrArg (UnOp.apply .bswap .W64) hshr)
  have ebp : reg m₁ .rbp = BinOp.apply .shl .W32 (((hDigest r).getD 38 0).toUInt64.toBitVec)
      (BitVec.ofNat 64 24) := by
    have h := hm₁.regs .rbp _ rfl
    simp only [Sym.eval, Env.ofMachine_regs] at h
    exact h.trans (congrArg (fun y ↦ BinOp.apply .shl .W32 y (BitVec.ofNat 64 24)) htrunc)
  have w168 : BytesAt m₁.dmem (r.off 168) (be64 (r.key 0).tree) := by
    have := hm₁.bytesAt_write (r := 0) (o := 168) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .un .bswap .W64 (.bin .shr .W32 (.reg .rbx) (.lit 8))) (by decide)
    simp only [Sym.eval, Env.ofMachine_regs] at this
    rw [hshr, bytes_bswap64, UInt64.ofBitVec_toBitVec] at this
    rw [htree]
    exact this
  have w132 : BytesAt m₁.dmem (r.off 132) (be32 (r.key 0).leaf) := by
    have := hm₁.bytesAt_write (r := 0) (o := 132) (n := 4) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .bin .shl .W32 (.un .trunc .W32 (.reg .r14)) (.lit 24)) (by decide)
    simp only [Sym.eval, Env.ofMachine_regs] at this
    rw [htrunc, bytes_leafWord4 _ _ hy hv] at this
    exact this
  have w160 : r.WordAt m₁ 160 (r.idx >>> (8 : UInt64)) := by
    have := hm₁.bytesAt_write (r := 0) (o := 160) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .bin .shr .W32 (.reg .rbx) (.lit 8)) (by decide)
    simp only [Sym.eval, Env.ofMachine_regs] at this
    rw [hshr, bytes_word, UInt64.ofBitVec_toBitVec] at this
    exact this
  have w152 : r.WordAt m₁ 152 (r.idx &&& (255 : UInt64)) := by
    have := hm₁.bytesAt_write (r := 0) (o := 152) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .reg .r14) (by decide)
    simp only [Sym.eval, Env.ofMachine_regs] at this
    rw [show m.regs.get64 .r14 = (r.idx &&& (255 : UInt64)).toBitVec from hr14, bytes_word,
      UInt64.ofBitVec_toBitVec] at this
    exact this
  have w144 : r.WordAt m₁ 144 ((r.idx >>> (8 : UInt64)) <<< (8 : UInt64)) := by
    have := hm₁.bytesAt_write (r := 0) (o := 144) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .reg .rbx) (by decide)
    simp only [Sym.eval, Env.ofMachine_regs] at this
    rw [show m.regs.get64 .rbx = ((r.idx >>> (8 : UInt64)) <<< (8 : UInt64)).toBitVec from hrbx,
      bytes_word, UInt64.ofBitVec_toBitVec] at this
    exact this
  have hw8 := NativeRustc.length_wordBytes
  refine .done _ ⟨rfl, hK₁.1, hK₁.2, regIs_lit hm₁ (y := .r13) (c := 0) rfl,
    regIs_ptr hm₁ (y := .rbx) (o := 16) rfl, hm₁.regs .rcx _ rfl, hm₁.regs .r14 _ rfl,
    regIs_keep hm₁ rfl hr15, ?_, ?_, w168, w132,
    hkb₁ 10112 _ (by rw [hw8]; omega) (by rw [hw8]; decide) hidx,
    hkb₁ 10120 _ (by rw [leaves_bytes, length_leavesBytes]; omega) (by rw [leaves_bytes, length_leavesBytes]; decide) hL,
    w160, w152, w144, ⟨w, hkb₁ 136 _ (by rw [hw8]; omega) (by rw [hw8]; decide) hw136, hw⟩⟩
  · rw [e12, ← bytes_word, bytes_bswap64, UInt64.ofBitVec_toBitVec, htree]
  · rw [ebp, bytes_leafWord _ _ hy hv]

end

end NativeRustcX64.SphincsVerifyProof.Digest
