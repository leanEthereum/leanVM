module

public import NativeRustcX64.SphincsVerify.Digest.Fields
public import NativeRustcX64.SphincsVerify.Digest.Exec
public import NativeRustcX64.SphincsVerify.Spec
import Mathlib.Tactic.IntervalCases

/-!
# `digest_fields`' index and the copy of the leaves (x86-64)

`b32` stores the index's words (`112`, `16088`), keeps the tree in RBX and the leaf in RBP and
`memcpy`s the 17 leaves from `9944` to `16096` (`fields_step`); `b33` stores the tree's word
(`120`), its big-endian bytes (`128`), the leaf's four bytes (`108`) and its key pair word (`92`),
and sets the FORS loop's registers: `AtFors` at `b34` (`setup_step`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **After `b32` and its `memcpy`**: what the digest keeps, the index's word at `112`, the 17
leaves at `16096`, RBX the tree (`idx >> 5`), RBP the leaf (`idx & 31`), R12 `9944`. -/
def Fielded (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ r.WordAt m 112 r.idx ∧
    BytesAt m.dmem (r.off 16096) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    reg m .rbx = (r.idx >>> (5 : UInt64)).toBitVec ∧ reg m .rbp = (r.idx &&& (31 : UInt64)).toBitVec ∧
    Run.RegIs m .r12 (r.off 9944)

end

public section

theorem ofBytes_four (a b c d : UInt8) : BitVec.ofInt 64 (Int.ofBytes [a, b, c, d]) =
    (BitVec.setWidth 64 a.toBitVec ||| BitVec.setWidth 64 b.toBitVec <<< 8 |||
      BitVec.setWidth 64 c.toBitVec <<< 16 ||| BitVec.setWidth 64 d.toBitVec <<< 24) := by
  have h : Int.ofBytes [a, b, c, d] =
      ((a.toNat + (b.toNat * 2 ^ 8 + (c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24)) : Nat) : Int) := by
    simp [Int.ofBytes]
    omega
  rw [h, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    UInt8.toNat_toBitVec, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : d.toNat * 2 ^ 24 < 2 ^ 64),
    lor_eq_add (n := 8) ha (Dvd.intro_left _ rfl),
    lor_eq_add (n := 16) (by omega) (Dvd.intro_left _ rfl),
    lor_eq_add (n := 24) (by omega) (Dvd.intro_left _ rfl), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A byte of a value cut to 32 bits. -/
theorem byteOf_trunc32 (x : BitVec 64) {t : Nat} (ht : t < 4) :
    byteOf (UnOp.apply .trunc .W32 x) t = byteOf x t := by
  have h : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
    simp [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    omega
  rw [byteOf_mod, byteOf_mod, h]
  congr 1
  exact div_mod_256_of_mod (N := 32) (by omega)

/-- A stored 32-bit value: the low four bytes of its word. -/
theorem bytes_trunc32 (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 x)) = (wordBytes (UInt64.ofBitVec x)).take 4 := by
  rw [← bytes_word, ← List.map_take, List.take_range]
  simp only [Nat.reduceLeDiff, Nat.min_def, ↓reduceIte]
  exact List.map_congr_left fun t ht ↦ byteOf_trunc32 x (List.mem_range.mp ht)

section
variable [Labels] {r : Run} {m : MachineData} {ret : BitVec 64} {H : List UInt8}

/-- A byte of the digest at `768`, loaded. -/
theorem digest_load_byte (h : BytesAt m.dmem (r.off 768) H) {k o' : Nat} (hk : k < H.length)
    (ho : 768 + k = o') :
    (r.env m (fun _ ↦ 0) ret).load 0 o' 1 = BitVec.setWidth 64 (H.getD k 0).toBitVec := by
  subst ho
  rw [Env.load_of_bytesAt (n := 1) (bs := [H.getD k 0]) rfl ?_]
  · apply BitVec.eq_of_toNat_eq
    simp [Int.ofBytes]
  · intro i hi
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
    subst hi
    have := h k hk
    rw [Run.off_add] at this
    simpa [Run.off, List.getD_eq_getElem?_getD, hk] using this

/-- Four bytes of the digest at `790`, loaded. -/
theorem digest_load_four (h : BytesAt m.dmem (r.off 768) H) (hk : 26 ≤ H.length) :
    (r.env m (fun _ ↦ 0) ret).load 0 790 4 =
      (BitVec.setWidth 64 (H.getD 22 0).toBitVec ||| BitVec.setWidth 64 (H.getD 23 0).toBitVec <<< 8 |||
        BitVec.setWidth 64 (H.getD 24 0).toBitVec <<< 16 |||
        BitVec.setWidth 64 (H.getD 25 0).toBitVec <<< 24) := by
  rw [Env.load_of_bytesAt (n := 4) (bs := [H.getD 22 0, H.getD 23 0, H.getD 24 0, H.getD 25 0]) rfl ?_,
    ofBytes_four]
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have e : ∀ j : Nat, j < 4 → r.base + BitVec.ofNat 64 790 + BitVec.ofNat 64 j =
      r.off 768 + BitVec.ofNat 64 (22 + j) := fun j _ ↦ by
    simp only [Run.off, BitVec.add_assoc, BitVec.ofNat_add]
    bv_omega
  interval_cases i
  · show m.dmem.get? (r.base + BitVec.ofNat 64 790 + BitVec.ofNat 64 0) = some (H.getD 22 0)
    rw [e 0 (by native_decide), h 22 (by omega)]
    simp [List.getD_eq_getElem?_getD, show 22 < H.length by omega]
  · show m.dmem.get? (r.base + BitVec.ofNat 64 790 + BitVec.ofNat 64 1) = some (H.getD 23 0)
    rw [e 1 (by native_decide), h 23 (by omega)]
    simp [List.getD_eq_getElem?_getD, show 23 < H.length by omega]
  · show m.dmem.get? (r.base + BitVec.ofNat 64 790 + BitVec.ofNat 64 2) = some (H.getD 24 0)
    rw [e 2 (by native_decide), h 24 (by omega)]
    simp [List.getD_eq_getElem?_getD, show 24 < H.length by omega]
  · show m.dmem.get? (r.base + BitVec.ofNat 64 790 + BitVec.ofNat 64 3) = some (H.getD 25 0)
    rw [e 3 (by native_decide), h 25 (by omega)]
    simp [List.getD_eq_getElem?_getD, show 25 < H.length by omega]

end

variable [Host]

/-- **`b32` and its `memcpy`**: the index's word, the leaves copied, the tree and the leaf in
RBX and RBP. -/
theorem fields_step (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hL : AfterLoop r (hdigest r) m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b33Offset ∧ Fielded r st.data)
      ⟨m, r.pc b32Offset⟩ := by
  obtain ⟨hK, hD, hLv⟩ := hL
  refine Run.frameCall r hp hpre b32_in_code (j' := b33Offset) b32_next run_b32 (by native_decide) rfl
    hK (knownOK_nil m _) hc.1 fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ (y := .rdi) (o := 16096) rfl
  have r1 := regIs_ptr hm₁ (y := .rsi) (o := 9944) rfl
  have r2 := rdx_lit hm₁ (c := 136) rfl (by native_decide)
  have hl := length_hdigest r
  have hlv : (leavesBytes (hdigest r) 17).length = 136 := length_leavesBytes _ _
  have hLv₁ : BytesAt m₁.dmem (r.off 9944) (leavesBytes (hdigest r) 17) :=
    hkb 9944 _ (by rw [hlv]; omega) (by rw [hlv]; native_decide) hLv
  have lA := digest_load_four (r := r) (m := m) (ret := (r.pc b33Offset).toBitVec) hD (by omega)
  have lE := digest_load_byte (r := r) (m := m) (ret := (r.pc b33Offset).toBitVec) hD (k := 26)
    (o' := 794) (by omega) rfl
  have hI := idx_eq r
  have hshr := idx_shr ((hdigest r).getD 22 0) ((hdigest r).getD 23 0) ((hdigest r).getD 24 0)
    ((hdigest r).getD 25 0) ((hdigest r).getD 26 0)
  have hand := idx_and ((hdigest r).getD 22 0) ((hdigest r).getD 23 0) ((hdigest r).getD 24 0)
    ((hdigest r).getD 25 0) ((hdigest r).getD 26 0)
  rw [← hI] at hshr hand
  have ht := tree_eval _ _ _ _ _ lA
  have hl5 := leaf32_eval _ _ lE
  have hidx := idx_eval _ _ _ _ _ _ lA lE
  have w112 : r.WordAt m₁ 112 r.idx := by
    have := hm₁.bytesAt_write (r := 0) (o := 112) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by native_decide) (v := idxSym) (by native_decide)
    rw [hidx, bytes_word, UInt64.ofBitVec_toBitVec, ← hI] at this
    exact this
  refine ⟨r.memcpy_pre hpre hc₁ r0 r1 r2 (by native_decide) (by native_decide) (by native_decide), fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  have hK₂ := Keep.of_call hpre hc₁ hI₁ hS hsp (a := 16096) (n := 136) (N := 0)
    (by unfold Scratch; omega) (Nat.zero_le _) hout
  have e : bytesOf m₁.dmem (r.off 9944) 136 = leavesBytes (hdigest r) 17 := by
    have := bytesOf_of_bytesAt hLv₁
    rwa [hlv] at this
  rw [e, ← leaves_bytes] at hB
  have w112' := r.bytesAt_of_call hpre hc₁ (a := 16096) (n := 136) (by native_decide) (Nat.zero_le _) hout
    (by rw [length_wordBytes]; native_decide) (by left; rw [length_wordBytes]; native_decide) w112
  have hrbx : reg m₁ .rbx = treeSym.eval (r.env m (fun _ ↦ 0) (r.pc b33Offset).toBitVec) :=
    hm₁.regs .rbx _ rfl
  have hrbp : reg m₁ .rbp = leafSym32.eval (r.env m (fun _ ↦ 0) (r.pc b33Offset).toBitVec) :=
    hm₁.regs .rbp _ rfl
  refine .done _ ⟨rfl, hK₂, w112', hB, ?_, ?_, regIs_of_saved hS rfl (regIs_ptr hm₁ (y := .r12) rfl)⟩
  · rw [show reg m₂ .rbx = reg m₁ .rbx from hS.1 .rbx rfl, hrbx, ht, hshr]
  · rw [show reg m₂ .rbp = reg m₁ .rbp from hS.1 .rbp rfl, hrbp, hl5, hand]

/-- **`b33`**: the tree's and the leaf's words, the FORS loop's registers: `AtFors` at `b34`. -/
theorem setup_step (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hFd : Fielded r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b34Offset ∧ r.AtFors st.data)
      ⟨m, r.pc b33Offset⟩ := by
  obtain ⟨hK, w112, hLv, hrbx, hrbp, h12⟩ := hFd
  refine Run.frameFall r hp hpre b33_in_code (j' := b34Offset) b33_next (by native_decide) run_b33
    (by native_decide) rfl hK (knownOK_nil m _) fun m₁ hm₁ hK₁ hkb ↦ ?_
  have ev : ∀ y : Reg64, (Sym.reg y).eval (r.env m (fun _ ↦ 0) 0) = reg m y := fun _ ↦ rfl
  have ev' : ∀ y : Reg64, (r.env m (fun _ ↦ 0) 0).regs y = reg m y := fun _ ↦ rfl
  have htree : (r.key 0).tree = r.idx >>> (5 : UInt64) := by rw [Run.key, key0_tree]
  have hy : (r.idx &&& (31 : UInt64)).toBitVec.toNat < 256 := by
    have : (r.idx &&& (31 : UInt64)).toNat < 32 := by
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by native_decide)
    simpa using (show (r.idx &&& (31 : UInt64)).toNat < 256 by omega)
  have hv : ((r.key 0).leaf).toNat = (r.idx &&& (31 : UInt64)).toBitVec.toNat := by
    rw [Run.key, key0_leaf, UInt64.toNat_toUInt32]
    have : (r.idx &&& (31 : UInt64)).toNat < 32 := by
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by native_decide)
    simp only [UInt64.toNat_toBitVec]
    omega
  have w120 : r.WordAt m₁ 120 (r.idx >>> (5 : UInt64)) := by
    have := hm₁.bytesAt_write (r := 0) (o := 120) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by native_decide) (v := .reg .rbx) (by native_decide)
    rw [ev, hrbx, bytes_word, UInt64.ofBitVec_toBitVec] at this
    exact this
  have w128 : BytesAt m₁.dmem (r.off 128) (be64 (r.key 0).tree) := by
    have := hm₁.bytesAt_write (r := 0) (o := 128) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by native_decide) (v := .un .bswap .W64 (.reg .rbx)) (by native_decide)
    simp only [Sym.eval] at this
    rw [ev', hrbx, bytes_bswap64, UInt64.ofBitVec_toBitVec, ← htree] at this
    exact this
  have w108 : BytesAt m₁.dmem (r.off 108) ((wordBytes (r.idx &&& (31 : UInt64))).take 4) := by
    have := hm₁.bytesAt_write (r := 0) (o := 108) (n := 4) (b := r.base) (sz := frameRegion) rfl
      (by native_decide) (v := .un .trunc .W32 (.reg .rbp)) (by native_decide)
    simp only [Sym.eval] at this
    rw [ev', hrbp, bytes_trunc32, UInt64.ofBitVec_toBitVec] at this
    exact this
  have w92 : BytesAt m₁.dmem (r.off 92) (be32 (r.key 0).leaf) := by
    have := hm₁.bytesAt_write (r := 0) (o := 92) (n := 4) (b := r.base) (sz := frameRegion) rfl
      (by native_decide) (v := .bin .shl .W32 (.un .trunc .W32 (.reg .rbp)) (.lit 24)) (by native_decide)
    simp only [Sym.eval] at this
    rw [ev', hrbp, trunc32_small _ hy, bytes_leafWord4 _ _ hy hv] at this
    exact this
  have w112₁ : r.WordAt m₁ 112 r.idx := hkb 112 _ (by rw [length_wordBytes]; native_decide)
    (by rw [length_wordBytes]; native_decide) w112
  have hLv₁ : BytesAt m₁.dmem (r.off 16096) (wordsBytes (r.leaves.map Nat.toUInt64)) := by
    have hl : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 136 := by
      rw [leaves_bytes, length_leavesBytes]
    exact hkb 16096 _ (by rw [hl]; native_decide) (by rw [hl]; native_decide) hLv
  refine .done _ ⟨rfl, hK₁.1, hK₁.2, regIs_lit hm₁ (y := .r13) (c := 0) rfl,
    regIs_keep hm₁ rfl h12, regIs_ptr hm₁ (y := .rbx) (o := 40) rfl, hm₁.regs .r15 _ rfl,
    hm₁.regs .rbp _ rfl, ?_, ?_, w128, w92, hLv₁, w112₁, w120, w108⟩
  · have h := hm₁.regs .r14 (.un .bswap .W64 (.reg .rbx)) rfl
    simp only [Sym.eval] at h
    change reg m₁ .r14 = _ at h
    rw [h, ev', hrbx, ← bytes_word, bytes_bswap64, UInt64.ofBitVec_toBitVec, ← htree]
  · have h := hm₁.regs .r10 (.bin .shl .W32 (.un .trunc .W32 (.reg .rbp)) (.lit 24)) rfl
    simp only [Sym.eval] at h
    change reg m₁ .r10 = _ at h
    rw [h, ev', hrbp, trunc32_small _ hy, bytes_leafWord _ _ hy hv]

end

end NativeRustcX64.SphincsVerifyProof.Digest
