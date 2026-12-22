module

public import NativeRustcArm.SphincsVerify.Digest.Loop
public import NativeRustcArm.SphincsVerify.Rev
public import NativeRustc.Sphincs.Digest
public import NativeRustcArm.SphincsVerify.KeyLayers
import Mathlib.Tactic.IntervalCases

/-!
# The index words' values

What `b31` and `b32` compute from the digest bytes `22 .. 26`: the tree (`treeV`, the `REV` of the
bytes `22 .. 25` loaded with bit `1 .. 7` of byte `22` cleared: `digestInt [a, b, c, d] 25`), the
leaf (`leafV`, `digestInt [e] 5`), the index (`idxV`), the tree again from the index
(`tree_of_idx`) and the leaf shifted by 24 (`leaf24_eval`); a load of four bytes
(`ofBytes_four`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

/-- The tree as `b31` computes it from the digest bytes `22 .. 25` at `15278`. -/
abbrev treeV : Sym := .un .rev .W32 (.bin .and .W32 (.load 0 15278 4) (.lit 4294967041))

/-- The leaf as `b31` computes it from the digest byte `26` at `15282`. -/
abbrev leafV : Sym := .bin .and .W32 (.load 0 15282 1) (.lit 31)

/-- The index as `b31` computes it. -/
abbrev idxV : Sym := .bin .orr .W32 leafV (.un (.shift .LSL 5) .W32 treeV)

end

public section

theorem ofNat_toNat_u8' (a : UInt8) : BitVec.ofNat 64 a.toNat = a.toBitVec.setWidth 64 := by
  rw [← BitVec.ofNat_toNat]
  rfl

/-- Four bytes loaded, little-endian. -/
theorem ofBytes_four (a b c d : UInt8) : BitVec.ofInt 64 (Int.ofBytes [a, b, c, d]) =
    a.toBitVec.setWidth 64 ||| b.toBitVec.setWidth 64 <<< 8 ||| c.toBitVec.setWidth 64 <<< 16 |||
      d.toBitVec.setWidth 64 <<< 24 := by
  have e : Int.ofBytes [a, b, c, d] =
      ((2 ^ 8 * (2 ^ 8 * (2 ^ 8 * d.toNat + c.toNat) + b.toNat) + a.toNat : Nat) : Int) := by
    simp [Int.ofBytes]; ring
  rw [e, BitVec.ofInt_natCast]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hc]
  simp only [← UInt8.toNat_toBitVec, BitVec.testBit_toNat]
  interval_cases i <;> simp

section
variable [Kraken.Labels]

/-- **The tree**: `digestInt [a, b, c, d] 25`, the digest bytes `22 .. 25` big-endian cut to 25
bits. -/
theorem tree_eval (env : Env) (a b c d : UInt8)
    (h4 : env.load 0 15278 4 = BitVec.ofInt 64 (Int.ofBytes [a, b, c, d])) :
    treeV.eval env = (digestInt [a, b, c, d] 25).toBitVec := by
  sym_simp
  rw [h4, ofBytes_four]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- **The leaf**: the digest byte `26` cut to 5 bits. -/
theorem leaf_eval (env : Env) (e : UInt8) (he : env.load 0 15282 1 = BitVec.ofNat 64 e.toNat) :
    leafV.eval env = (digestInt [e] 5).toBitVec := by
  sym_simp
  rw [he]
  simp only [ofNat_toNat_u8', digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize e.toBitVec = ve
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- **The index**: the tree shifted by 5 with the leaf below it. -/
theorem idx_eval (env : Env) (a b c d e : UInt8)
    (h4 : env.load 0 15278 4 = BitVec.ofInt 64 (Int.ofBytes [a, b, c, d]))
    (he : env.load 0 15282 1 = BitVec.ofNat 64 e.toNat) :
    idxV.eval env = (digestInt [a, b, c, d] 25 <<< 5 ||| digestInt [e] 5).toBitVec := by
  sym_simp
  rw [h4, he, ofBytes_four]
  simp only [ofNat_toNat_u8', digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  generalize d.toBitVec = vd
  generalize e.toBitVec = ve
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- **The leaf shifted by 24** (the key pair of the nodes' addresses, in a 32-bit register). -/
theorem leaf24_eval (env : Env) (e : UInt8)
    (hx : env.regs .X23 = (digestInt [e] 5).toBitVec) :
    (Sym.un (.ubfm 8 7) .W32 (.reg .X23)).eval env = (digestInt [e] 5 <<< 24).toBitVec := by
  sym_simp
  rw [hx]
  simp only [digestInt, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_and,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize e.toBitVec = ve
  simp only [evalUBFM, BitVec.take, RegWidth.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

end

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

/-- **The tree and leaf of `digest_fields`** from the digest bytes `22 .. 26`. -/
theorem tree0_eq (r : Run) : r.tree0 =
    digestInt [r.dg.getD 22 0, r.dg.getD 23 0, r.dg.getD 24 0, r.dg.getD 25 0] 25 := by
  rw [Run.tree0, slice_digest r.dg (Run.length_dg r) 22 4 (by omega)]
  rfl

theorem leaf0_eq (r : Run) : r.leaf0 = digestInt [r.dg.getD 26 0] 5 := by
  rw [Run.leaf0, slice_digest r.dg (Run.length_dg r) 26 1 (by omega)]
  rfl

theorem idx_eq_digest (r : Run) :
    r.idx = digestInt [r.dg.getD 22 0, r.dg.getD 23 0, r.dg.getD 24 0, r.dg.getD 25 0] 25 <<< 5 |||
      digestInt [r.dg.getD 26 0] 5 := by
  rw [← tree0_eq, ← leaf0_eq]
  rfl

/-- **The tree from the index**: the index shifted right by 5. -/
theorem tree_of_idx [Kraken.Labels] (r : Run) (env : Env) (hx : env.regs .X22 = r.idx.toBitVec) :
    (Sym.un (.ubfm 5 63) .W64 (.reg .X22)).eval env = r.tree0.toBitVec := by
  have e := r.idx_toNat_eq
  have h1 := r.tree0_toNat_lt
  have h2 := r.leaf0_toNat_lt
  sym_simp
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp [MemWidth.bits, BitVec.take, Nat.shiftRight_eq_div_pow]
  omega

end

end NativeRustcArm.SphincsVerifyProof.Digest
