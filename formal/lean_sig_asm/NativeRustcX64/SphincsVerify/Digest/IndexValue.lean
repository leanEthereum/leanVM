module

public import NativeRustcX64.SphincsVerify.Digest.Keep
public import NativeRustcX64.SphincsVerify.Bswap
import Mathlib.Tactic.IntervalCases

/-!
# The index's registers (x86-64)

`b42` reads the digest's bytes `35 .. 38` (`a`, `b`, `c`, `d`): `RBX` is the tree's 18 bits shifted
left by a byte (`ebxSym`), `R14` the leaf's byte, the word stored at `10112` their sum (`idxSym`,
`digestFields`' index), the word at `136` the three bytes shifted by a byte (`wordSym`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A byte of the digest, zero-extended (`movzbl`). -/
abbrev zb (o : Nat) : Sym := .un (.zext .W8) .W32 (.load 0 o 1)

/-- The three bytes `35 .. 37` as a number. -/
def uSym : Sym :=
  .bin .or .W32 (.bin .or .W32 (.bin .shl .W32 (zb 716) (.lit 8)) (.bin .shl .W32 (zb 715) (.lit 16)))
    (zb 717)

/-- The word at `136`: the three bytes shifted left by a byte. -/
def wordSym : Sym := .bin .shl .W32 uSym (.lit 8)

/-- `RBX`: the tree's 18 bits, shifted left by a byte. -/
def ebxSym : Sym := .bin .and .W32 wordSym (.lit 67108608)

/-- The index: the tree's bits shifted left by a byte plus the leaf's byte. -/
def idxSym : Sym := .bin .add .W64 ebxSym (zb 718)

end

public section

/-- **The index.** -/
theorem idxSym_eval [Labels] (env : Env) (a b c d : UInt8)
    (ha : env.load 0 715 1 = BitVec.setWidth 64 a.toBitVec)
    (hb : env.load 0 716 1 = BitVec.setWidth 64 b.toBitVec)
    (hc : env.load 0 717 1 = BitVec.setWidth 64 c.toBitVec)
    (hd : env.load 0 718 1 = BitVec.setWidth 64 d.toBitVec) :
    idxSym.eval env = (digestInt [a, b, c] 18 <<< 8 ||| digestInt [d] 8).toBitVec := by
  simp only [idxSym, ebxSym, wordSym, uSym, zb]
  sym_simp
  rw [ha, hb, hc, hd]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, shiftCount, shiftMask,
    low, ext, Width.bits]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    interval_cases i <;> simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    interval_cases i <;> simp


/-- **`RBX`.** -/
theorem ebx_eval [Labels] (env : Env) (a b c : UInt8)
    (ha : env.load 0 715 1 = BitVec.setWidth 64 a.toBitVec)
    (hb : env.load 0 716 1 = BitVec.setWidth 64 b.toBitVec)
    (hc : env.load 0 717 1 = BitVec.setWidth 64 c.toBitVec) :
    ebxSym.eval env = (digestInt [a, b, c] 18 <<< 8).toBitVec := by
  simp only [ebxSym, wordSym, uSym, zb]
  sym_simp
  rw [ha, hb, hc]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, shiftCount, shiftMask,
    low, ext, Width.bits]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- **The word at `136`**: its bits `16 .. 25` are the index's. -/
theorem word_eval [Labels] (env : Env) (a b c d : UInt8)
    (ha : env.load 0 715 1 = BitVec.setWidth 64 a.toBitVec)
    (hb : env.load 0 716 1 = BitVec.setWidth 64 b.toBitVec)
    (hc : env.load 0 717 1 = BitVec.setWidth 64 c.toBitVec) :
    (UInt64.ofBitVec (wordSym.eval env) >>> (16 : UInt64)) &&& (1023 : UInt64) =
      ((digestInt [a, b, c] 18 <<< 8 ||| digestInt [d] 8) >>> (16 : UInt64)) &&& (1023 : UInt64) := by
  simp only [wordSym, uSym, zb]
  sym_simp
  rw [ha, hb, hc]
  apply UInt64.eq_of_toBitVec_eq
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, shiftCount, shiftMask, low, ext, Width.bits]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- The tree's word is the index's bits above the leaf. -/
theorem tree_eq (a b c d : UInt8) :
    ((digestInt [a, b, c] 18 <<< 8 ||| digestInt [d] 8) >>> (8 : UInt64)) <<< (8 : UInt64) =
      digestInt [a, b, c] 18 <<< 8 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- The leaf's byte is the index's low byte. -/
theorem low_eq (a b c d : UInt8) :
    (digestInt [a, b, c] 18 <<< 8 ||| digestInt [d] 8) &&& 255 = d.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp


/-- `shrl $8` of the tree's word. -/
theorem shr_eq (a b c d : UInt8) :
    BinOp.apply .shr .W32 (digestInt [a, b, c] 18 <<< 8).toBitVec (BitVec.ofNat 64 8) =
      ((digestInt [a, b, c] 18 <<< 8 ||| digestInt [d] 8) >>> (8 : UInt64)).toBitVec := by
  simp only [BinOp.apply, digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, shiftCount, shiftMask, low, ext, Width.bits]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- `movl` of a byte keeps it. -/
theorem trunc32_byte (d : UInt8) :
    UnOp.apply .trunc .W32 d.toUInt64.toBitVec = d.toUInt64.toBitVec := by
  simp only [UnOp.apply, ext, low, Width.bits]
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt8.toBitVec_toUInt64]

/-- `shll $24` of a byte: its bytes. -/
theorem shl24_toNat (y : BitVec 64) (hy : y.toNat < 256) :
    (BinOp.apply .shl .W32 y (BitVec.ofNat 64 24)).toNat = y.toNat * 16777216 := by
  simp only [BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [show ((24#64).toNat % 2 ^ 8 &&& 31) = 24 by decide]
  omega

/-- The key pair's word: a byte `b` shifted to the top of the low 32 bits. -/
theorem bytes_leafWord (y : BitVec 64) (v : UInt32) (hy : y.toNat < 256) (hv : v.toNat = y.toNat) :
    wordBytes (UInt64.ofBitVec (BinOp.apply .shl .W32 y (BitVec.ofNat 64 24))) =
      be32 v ++ [0, 0, 0, 0] := by
  have h := shl24_toNat y hy
  generalize BinOp.apply .shl .W32 y (BitVec.ofNat 64 24) = z at h
  simp only [wordBytes, be32, List.map_cons, List.map_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append]
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.length_cons, List.length_nil] at h1
  apply UInt8.toNat.inj
  interval_cases i <;> simp [UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, h, hv] <;> omega

/-- The key pair's word stored (`movl`): its four bytes. -/
theorem bytes_leafWord4 (y : BitVec 64) (v : UInt32) (hy : y.toNat < 256) (hv : v.toNat = y.toNat) :
    (List.range 4).map (byteOf (BinOp.apply .shl .W32 y (BitVec.ofNat 64 24))) = be32 v := by
  have h := bytes_leafWord y v hy hv
  rw [← bytes_word] at h
  have := congrArg (List.take 4) h
  rw [← List.map_take, List.take_range] at this
  simpa [be32] using this

theorem key0_leaf' (idx : UInt64) : (OtsKey.ofIndex 0 idx).leaf = (idx &&& 255).toUInt32 := by
  simp only [OtsKey.ofIndex, layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  rfl

theorem key0_leaf (idx : UInt64) : ((OtsKey.ofIndex 0 idx).leaf).toNat = (idx &&& 255).toNat := by
  rw [key0_leaf', UInt64.toNat_toUInt32]
  have : (idx &&& 255).toNat < 256 := by
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

theorem key0_tree (idx : UInt64) : (OtsKey.ofIndex 0 idx).tree = idx >>> 8 := by
  simp only [OtsKey.ofIndex, layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  rfl


/-- `movzbl` of a byte. -/
theorem zext_byte (d : UInt8) :
    UnOp.apply (.zext .W8) .W32 (BitVec.setWidth 64 d.toBitVec) = d.toUInt64.toBitVec := by
  simp only [UnOp.apply, ext, low, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt8.toBitVec_toUInt64]

end

end NativeRustcX64.SphincsVerifyProof.Digest
