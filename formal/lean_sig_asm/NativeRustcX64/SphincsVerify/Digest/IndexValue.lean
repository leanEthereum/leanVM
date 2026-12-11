module

public import Elf.X64.Sym.Basic
public import NativeRustcX64.SphincsVerify.Bswap
import Mathlib.Tactic.IntervalCases

/-!
# The index's registers (x86-64)

`b31` reads the digest's bytes `20 .. 23` (`a`, `b`, `c`, `d`) at `1372 .. 1375`: the tree's word
is the three bytes with the top bit of `a` cleared, shifted to the top of a register (`treeSym`:
`RBX` and the word at `816`), swapped to the tree itself (`808`, shifted by 5 at `792`); the leaf
is `d` cut to 5 bits (`leafSym31`: `RDX` and the word at `800`); the index is their sum (`idxSym`,
`8048`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A byte of the digest, zero-extended (`movzbl`). -/
abbrev zb (o : Nat) : Sym := .un (.zext .W8) .W32 (.load 0 o 1)

/-- The tree's bytes `a b c` with the top bit of `a` cleared (`andl $16777087`), in the top three
bytes of a register (`shlq $40`). -/
def treeSym : Sym :=
  .bin .shl .W64 (.bin .and .W32 (.bin .or .W32 (.un (.zext .W16) .W32 (.load 0 1372 2))
    (.bin .shl .W32 (zb 1374) (.lit 16))) (.lit 16777087)) (.lit 40)

/-- The leaf: the digest's byte `d` cut to 5 bits. -/
def leafSym31 : Sym := .bin .and .W32 (zb 1375) (.lit 31)

/-- The index: the leaf plus the tree shifted by 5. -/
def idxSym : Sym :=
  .bin .add .W64 leafSym31 (.bin .shl .W32 (.un .bswap .W64 treeSym) (.lit 5))

end

public section

/-- `BSWAP` twice is the identity. -/
theorem bswap_bswap (x : BitVec 64) :
    UnOp.apply .bswap .W64 (UnOp.apply .bswap .W64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UnOp.apply, bswapW, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [bswap64_getLsbD _ _ hi, bswap64_getLsbD _ _ (by omega)]
  congr 1
  omega

variable [Labels]

/-- **The tree**: `treeSym` swapped is the tree's 23 bits. -/
theorem tree_eval (env : Env) (a b c : UInt8)
    (hw : env.load 0 1372 2 = (BitVec.setWidth 64 a.toBitVec ||| BitVec.setWidth 64 b.toBitVec <<< 8))
    (hc : env.load 0 1374 1 = BitVec.setWidth 64 c.toBitVec) :
    UnOp.apply .bswap .W64 (treeSym.eval env) = (digestInt [a, b, c] 23).toBitVec := by
  simp only [treeSym, zb]
  sym_simp
  rw [hw, hc]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, shiftCount, shiftMask,
    low, ext, Width.bits]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bswapW, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [bswap64_getLsbD _ _ hi]
  simp
  interval_cases i <;> simp

/-- **The leaf**: the byte `d` cut to 5 bits. -/
theorem leaf31_eval (env : Env) (d : UInt8) (hd : env.load 0 1375 1 = BitVec.setWidth 64 d.toBitVec) :
    leafSym31.eval env = (digestInt [d] 5).toBitVec := by
  simp only [leafSym31, zb]
  sym_simp
  rw [hd]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, low, ext, Width.bits]
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- **The index.** -/
theorem idx_eval (env : Env) (a b c d : UInt8)
    (hw : env.load 0 1372 2 = (BitVec.setWidth 64 a.toBitVec ||| BitVec.setWidth 64 b.toBitVec <<< 8))
    (hc : env.load 0 1374 1 = BitVec.setWidth 64 c.toBitVec)
    (hd : env.load 0 1375 1 = BitVec.setWidth 64 d.toBitVec) :
    idxSym.eval env = (digestInt [a, b, c] 23 <<< 5 ||| digestInt [d] 5).toBitVec := by
  have ht := tree_eval env a b c hw hc
  have hl := leaf31_eval env d hd
  simp only [idxSym, Sym.eval]
  rw [ht, hl]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, shiftCount, shiftMask,
    low, ext, Width.bits, BinOp.apply]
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

end

public section

/-- **The tree shifted by 5** (`shll $5`): the swapped tree is below `2 ^ 23`. -/
theorem shl5_eval (a b c : UInt8) :
    BinOp.apply .shl .W32 (digestInt [a, b, c] 23).toBitVec (BitVec.ofNat 64 5) =
      (digestInt [a, b, c] 23 <<< 5).toBitVec := by
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, shiftCount, shiftMask,
    low, ext, Width.bits, BinOp.apply]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp


theorem idx_shr (a b c d : UInt8) :
    (digestInt [a, b, c] 23 <<< (5 : UInt64) ||| digestInt [d] 5) >>> (5 : UInt64) =
      digestInt [a, b, c] 23 := by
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

theorem idx_and (a b c d : UInt8) :
    (digestInt [a, b, c] 23 <<< (5 : UInt64) ||| digestInt [d] 5) &&& (31 : UInt64) =
      digestInt [d] 5 := by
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

theorem digestInt_leaf_lt (d : UInt8) : (digestInt [d] 5).toNat < 32 := by
  have h : digestInt [d] 5 = d.toUInt64 &&& 31 := by
    apply UInt64.eq_of_toBitVec_eq
    simp [digestInt, UInt8.toBitVec_toUInt64]
  rw [h, UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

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

theorem key0_leaf (idx : UInt64) : (OtsKey.ofIndex 0 idx).leaf = (idx &&& 31).toUInt32 := by
  simp only [OtsKey.ofIndex, layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  rfl

theorem key0_tree (idx : UInt64) : (OtsKey.ofIndex 0 idx).tree = idx >>> 5 := by
  simp only [OtsKey.ofIndex, layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  rfl

end

end NativeRustcX64.SphincsVerifyProof.Digest
