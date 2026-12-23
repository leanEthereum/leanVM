module

public import Elf.X64.Sym.Basic
public import NativeRustcX64.SphincsVerify.Bswap
import Mathlib.Tactic.IntervalCases

/-!
# The index's registers (x86-64)

`b32` reads the digest's bytes `22 .. 25` (`a`, `b`, `c`, `d`) as a word at `790` and its byte `26`
(`e`) at `794`: the tree is the word with the bits above the tree's 25 cleared, byte-swapped
(`treeSym`: `RBX`, then the word at `120`, byte-swapped again into R14 and at `128`); the leaf is
`e` cut to 5 bits (`leafSym32`: `RBP`, then its four bytes at `108`); the index is the tree shifted
by 5, or the leaf (`idxSym`, the words at `112` and `16088`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A byte of the digest, zero-extended (`movzbl`). -/
abbrev zb (o : Nat) : Sym := .un (.zext .W8) .W32 (.load 0 o 1)

/-- The tree: the word `a b c d` with the top 7 bits of `a` cleared (`andl $-255`), byte-swapped. -/
def treeSym : Sym := .un .bswap .W32 (.bin .and .W32 (.lit 4294967041) (.load 0 790 4))

/-- The leaf: the digest's byte `e` cut to 5 bits. -/
def leafSym32 : Sym := .bin .and .W32 (zb 794) (.lit 31)

/-- The index: the tree shifted by 5, or the leaf. -/
def idxSym : Sym := .bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 treeSym) (.lit 5)) leafSym32

end

public section

variable [Labels]

/-- **The tree**: `treeSym` is the tree's 25 bits. -/
theorem tree_eval (env : Env) (a b c d : UInt8)
    (hw : env.load 0 790 4 = (BitVec.setWidth 64 a.toBitVec ||| BitVec.setWidth 64 b.toBitVec <<< 8 |||
      BitVec.setWidth 64 c.toBitVec <<< 16 ||| BitVec.setWidth 64 d.toBitVec <<< 24)) :
    treeSym.eval env = (digestInt [a, b, c, d] 25).toBitVec := by
  simp only [treeSym]
  sym_simp
  rw [hw]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, low, ext, Width.bits,
    bswapW]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · rw [bswap32_getLsbD _ _ h32]
    simp
    interval_cases i <;> simp
  · have : 32 ≤ i := by omega
    interval_cases i <;> simp

/-- **The leaf**: the byte `e` cut to 5 bits. -/
theorem leaf32_eval (env : Env) (e : UInt8) (he : env.load 0 794 1 = BitVec.setWidth 64 e.toBitVec) :
    leafSym32.eval env = (digestInt [e] 5).toBitVec := by
  simp only [leafSym32, zb]
  sym_simp
  rw [he]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, low, ext, Width.bits]
  generalize e.toBitVec = ve
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- **The index.** -/
theorem idx_eval (env : Env) (a b c d e : UInt8)
    (hw : env.load 0 790 4 = (BitVec.setWidth 64 a.toBitVec ||| BitVec.setWidth 64 b.toBitVec <<< 8 |||
      BitVec.setWidth 64 c.toBitVec <<< 16 ||| BitVec.setWidth 64 d.toBitVec <<< 24))
    (he : env.load 0 794 1 = BitVec.setWidth 64 e.toBitVec) :
    idxSym.eval env = (digestInt [a, b, c, d] 25 <<< 5 ||| digestInt [e] 5).toBitVec := by
  have ht := tree_eval env a b c d hw
  have hl := leaf32_eval env e he
  simp only [idxSym, Sym.eval]
  rw [ht, hl]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, shiftCount, shiftMask,
    low, ext, Width.bits, BinOp.apply, UnOp.apply]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  generalize e.toBitVec = ve
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

end

public section

theorem idx_shr (a b c d e : UInt8) :
    (digestInt [a, b, c, d] 25 <<< (5 : UInt64) ||| digestInt [e] 5) >>> (5 : UInt64) =
      digestInt [a, b, c, d] 25 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  generalize e.toBitVec = ve
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

theorem idx_and (a b c d e : UInt8) :
    (digestInt [a, b, c, d] 25 <<< (5 : UInt64) ||| digestInt [e] 5) &&& (31 : UInt64) =
      digestInt [e] 5 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  generalize e.toBitVec = ve
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

theorem digestInt_leaf_lt (d : UInt8) : (digestInt [d] 5).toNat < 32 := by
  have h : digestInt [d] 5 = d.toUInt64 &&& 31 := by
    apply UInt64.eq_of_toBitVec_eq
    simp [digestInt, UInt8.toBitVec_toUInt64]
  rw [h, UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by native_decide)

/-- A byte truncated to 32 bits is itself (`movl %ebp, %r10d` of the leaf byte). -/
theorem trunc32_small (y : BitVec 64) (hy : y.toNat < 256) : UnOp.apply .trunc .W32 y = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  have := y.isLt
  omega

/-- `shll $24` of a byte: its bytes. -/
theorem shl24_toNat (y : BitVec 64) (hy : y.toNat < 256) :
    (BinOp.apply .shl .W32 y (BitVec.ofNat 64 24)).toNat = y.toNat * 16777216 := by
  simp only [BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [show ((24#64).toNat % 2 ^ 8 &&& 31) = 24 by native_decide]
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

theorem key0_leaf (idx : UInt64) : (OtsKey.ofIndex 0 idx).leaf = (idx &&& 31).toUInt32 := by
  simp only [OtsKey.ofIndex, layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  rfl

theorem key0_tree (idx : UInt64) : (OtsKey.ofIndex 0 idx).tree = idx >>> 5 := by
  simp only [OtsKey.ofIndex, layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  rfl

end

end NativeRustcX64.SphincsVerifyProof.Digest
