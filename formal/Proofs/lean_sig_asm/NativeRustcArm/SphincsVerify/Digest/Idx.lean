module

public import NativeRustcArm.SphincsVerify.Digest.Loop
public import NativeRustcArm.SphincsVerify.Rev
public import NativeRustc.Sphincs.Digest
import Mathlib.Tactic.IntervalCases

/-!
# The index words' values

What `b31` computes from the digest bytes `20 .. 23`: the tree's big-endian word (`treeT`, its `REV`
the tree `digestInt [a, b, c] 23`), the leaf (`digestInt [d] 5`), the index (`bfm` of both), and the
load of two of those bytes (`ofBytes_two`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

section
variable [Labels]

omit [Labels] in
theorem ofNat_toNat_u8' (a : UInt8) : BitVec.ofNat 64 a.toNat = a.toBitVec.setWidth 64 := by
  rw [← BitVec.ofNat_toNat]
  rfl

/-- The tree's bytes `20 .. 22` as `b31` assembles them: byte `20` at bit `40`, `21` at `48`, `22` at
`56`, bit `47` cleared. -/
abbrev treeT : Sym :=
  .bin .and .W64 (.bin .orr .W64 (.un (.ubfm 24 23) .W64 (.load 0 12892 2))
    (.un (.shift .LSL 56) .W64 (.load 0 12894 1))) (.lit 18446603336221196287)

/-- **The tree**: `REV` of `treeT` is `digestInt [a, b, c] 23`, the digest bytes `20 .. 22`
big-endian cut to 23 bits. -/
theorem rev_tree_eval (env : Env) (a b c : UInt8)
    (h2 : env.load 0 12892 2 = BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat <<< 8)
    (hc : env.load 0 12894 1 = BitVec.ofNat 64 c.toNat) :
    (Sym.un .rev .W64 treeT).eval env = (digestInt [a, b, c] 23).toBitVec := by
  unfold treeT
  sym_simp
  rw [h2, hc]
  simp only [ofNat_toNat_u8', digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  simp only [evalUBFM, BitVec.take, RegWidth.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

omit [Labels] in
/-- `REV` is an involution. -/
theorem rev_rev (x : BitVec 64) : UnOp.apply .rev .W64 (UnOp.apply .rev .W64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [revW64_getLsbD _ _ hi, revW64_getLsbD _ _ (by omega)]
  congr 1
  omega

/-- **The tree's big-endian word** `treeT`. -/
theorem tree_eval (env : Env) (a b c : UInt8)
    (h2 : env.load 0 12892 2 = BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat <<< 8)
    (hc : env.load 0 12894 1 = BitVec.ofNat 64 c.toNat) :
    treeT.eval env = UnOp.apply .rev .W64 (digestInt [a, b, c] 23).toBitVec := by
  have h := rev_tree_eval env a b c h2 hc
  simp only [Sym.eval] at h
  rw [← h, rev_rev]
  rfl

/-- **The leaf**: the digest byte `23` cut to 5 bits. -/
theorem leaf_eval (env : Env) (d : UInt8) (hd : env.load 0 12895 1 = BitVec.ofNat 64 d.toNat) :
    (Sym.bin .and .W64 (.load 0 12895 1) (.lit 31)).eval env = (digestInt [d] 5).toBitVec := by
  sym_simp
  rw [hd]
  simp only [ofNat_toNat_u8', digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- **The leaf shifted by 24** (the key pair of the nodes' addresses, in a 32-bit register). -/
theorem leaf24_eval (env : Env) (d : UInt8) (hd : env.load 0 12895 1 = BitVec.ofNat 64 d.toNat) :
    (Sym.un (.ubfm 8 7) .W32 (.bin .and .W64 (.load 0 12895 1) (.lit 31))).eval env =
      (digestInt [d] 5 <<< 24).toBitVec := by
  have h := leaf_eval env d hd
  simp only [Sym.eval] at h ⊢
  rw [h]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UnOp.apply]
  generalize d.toUInt64.toBitVec = vd
  simp only [evalUBFM, BitVec.take, RegWidth.bits, ext_W32, low_W32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- **The tree shifted into the index.** -/
theorem treeHi_eval (env : Env) (a b c : UInt8)
    (h2 : env.load 0 12892 2 = BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat <<< 8)
    (hc : env.load 0 12894 1 = BitVec.ofNat 64 c.toNat) :
    (Sym.un (.ubfm 59 58) .W64 (.un .rev .W64 treeT)).eval env =
      (digestInt [a, b, c] 23 <<< 5).toBitVec := by
  simp only [Sym.eval]
  have h := rev_tree_eval env a b c h2 hc
  simp only [Sym.eval] at h
  rw [h]
  simp only [UnOp.apply, UInt64.toBitVec_shiftLeft]
  generalize (digestInt [a, b, c] 23).toBitVec = v
  simp only [evalUBFM, BitVec.take, RegWidth.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- **The index**: the tree shifted by 5 with the leaf inserted. -/
theorem index_eval (env : Env) (a b c d : UInt8)
    (h2 : env.load 0 12892 2 = BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat <<< 8)
    (hc : env.load 0 12894 1 = BitVec.ofNat 64 c.toNat)
    (hd : env.load 0 12895 1 = BitVec.ofNat 64 d.toNat) :
    (Sym.bin (.bfm 59 58) .W64 (.load 0 12895 1) (.un .rev .W64 treeT)).eval env =
      (digestInt [a, b, c] 23 <<< 5 ||| digestInt [d] 5).toBitVec := by
  have h := rev_tree_eval env a b c h2 hc
  have hl := leaf_eval env d hd
  simp only [Sym.eval] at h hl ⊢
  rw [h, hd]
  rw [hd] at hl
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft]
  rw [← hl]
  generalize (digestInt [a, b, c] 23).toBitVec = v
  generalize BitVec.ofNat 64 d.toNat = x
  simp only [BinOp.apply, evalBFM, maskOfLen, RegWidth.bits, MemWidth.bits, low_W64, ext_W64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

end

/-- Two bytes loaded, little-endian. -/
theorem ofBytes_two (a b : UInt8) :
    BitVec.ofInt 64 (Int.ofBytes [a, b]) = BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat <<< 8 := by
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [show (b.toNat : Int) * 256 + a.toNat = ((b.toNat * 256 + a.toNat : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    lor_eq_add (n := 8) ha (Dvd.intro_left _ rfl)]
  omega

theorem slice_digest (H : List UInt8) (hH : H.length = 32) (o n : Nat) (ho : o + n ≤ 32) :
    slice H o n = (List.range n).map fun i ↦ H.getD (o + i) 0 := by
  have hl : (slice H o n).length = n := by
    simp only [slice, List.length_take, List.length_drop, hH]
    omega
  apply List.ext_getElem (by rw [hl, List.length_map, List.length_range])
  intro i h1 h2
  rw [hl] at h1
  simp only [slice, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- **The leaf shifted by 24**, as the four bytes of its 32-bit register: its big-endian bytes. -/
theorem be32_leaf (x : UInt64) (hx : x.toNat < 32) :
    (List.range 4).map (byteOf (x <<< 24).toBitVec) = be32 x.toUInt32 := by
  have : x = UInt64.ofNat x.toNat := by simp
  generalize x.toNat = k at *
  subst this
  revert hx
  revert k
  decide +kernel

/-- **The tree and leaf of `digest_fields`** from the digest bytes `20 .. 23`. -/
theorem tree0_eq (r : Run) : r.tree0 = digestInt [r.dg.getD 20 0, r.dg.getD 21 0, r.dg.getD 22 0] 23 := by
  rw [Run.tree0, slice_digest r.dg (Run.length_dg r) 20 3 (by omega)]
  rfl

theorem leaf0_eq (r : Run) : r.leaf0 = digestInt [r.dg.getD 23 0] 5 := by
  rw [Run.leaf0, slice_digest r.dg (Run.length_dg r) 23 1 (by omega)]
  rfl

theorem leaf0_lt (r : Run) : r.leaf0.toNat < 32 := by
  rw [leaf0_eq, digestInt_toNat _ (by simp) (by omega)]
  exact Nat.mod_lt _ (by positivity)

theorem idx_eq_digest (r : Run) :
    r.idx = digestInt [r.dg.getD 20 0, r.dg.getD 21 0, r.dg.getD 22 0] 23 <<< 5 |||
      digestInt [r.dg.getD 23 0] 5 := by
  rw [← tree0_eq, ← leaf0_eq]
  rfl

end

end NativeRustcArm.SphincsVerifyProof.Digest
