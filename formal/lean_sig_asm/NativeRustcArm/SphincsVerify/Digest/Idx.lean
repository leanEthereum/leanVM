module

public import NativeRustcArm.SphincsVerify.Digest.Loop
import Mathlib.Tactic.IntervalCases

/-!
# The index words' values

What `b44` and `b45` compute from the digest bytes `35 .. 38`.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

theorem ofNat_toNat_u8' (a : UInt8) : BitVec.ofNat 64 a.toNat = a.toBitVec.setWidth 64 := by
  rw [← BitVec.ofNat_toNat]
  rfl

variable [Labels]

/-- The tree's word shifted: `b44`'s X20. -/
theorem x20_eval (env : Env) (a b c : UInt8)
    (ha : env.load 0 22579 1 = BitVec.ofNat 64 a.toNat)
    (hb : env.load 0 22580 1 = BitVec.ofNat 64 b.toNat)
    (hc : env.load 0 22581 1 = BitVec.ofNat 64 c.toNat) :
    (Sym.un (.ubfm 56 55) .W64 (Sym.bin .orr .W64
      (Sym.bin .orr .W64 (Sym.un (.ubfm 56 55) .W64 (.load 0 22580 1))
        (Sym.un (.shift .LSL 16) .W64 (.load 0 22579 1))) (.load 0 22581 1))).eval env =
    ((((a.toUInt64 <<< 16) ||| (b.toUInt64 <<< 8)) ||| c.toUInt64) <<< 8).toBitVec := by
  sym_simp
  rw [ha, hb, hc]
  simp only [ofNat_toNat_u8', UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  simp only [evalUBFM, BitVec.take, RegWidth.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

/-- The tree's bits cut: `b44`'s word at `8`. -/
theorem w8_eval (env : Env) (a b c : UInt8)
    (ha : env.load 0 22579 1 = BitVec.ofNat 64 a.toNat)
    (hb : env.load 0 22580 1 = BitVec.ofNat 64 b.toNat)
    (hc : env.load 0 22581 1 = BitVec.ofNat 64 c.toNat) :
    (Sym.bin .and .W64 (Sym.un (.ubfm 56 55) .W64 (Sym.bin .orr .W64
      (Sym.bin .orr .W64 (Sym.un (.ubfm 56 55) .W64 (.load 0 22580 1))
        (Sym.un (.shift .LSL 16) .W64 (.load 0 22579 1))) (.load 0 22581 1))) (.lit 67108608)).eval env =
    ((((((a.toUInt64 <<< 16) ||| (b.toUInt64 <<< 8)) ||| c.toUInt64) <<< 8)) &&& 0x3ffff00).toBitVec := by
  sym_simp
  rw [ha, hb, hc]
  simp only [ofNat_toNat_u8', UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64]
  generalize a.toBitVec = va
  generalize b.toBitVec = vb
  generalize c.toBitVec = vc
  simp only [evalUBFM, BitVec.take, RegWidth.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

omit [Labels] in
/-- The tree: bits `8 .. 25` of the shifted word. -/
theorem tree_apply (x : BitVec 64) :
    UnOp.apply (.ubfm 8 25) .W64 x = ((UInt64.ofBitVec x >>> 8) &&& 0x3ffff).toBitVec := by
  simp only [UnOp.apply, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight]
  simp only [evalUBFM, BitVec.take, RegWidth.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

omit [Labels] in
/-- The leaf byte shifted by 24, as a 32-bit shift. -/
theorem leaf_apply (b : UInt8) :
    UnOp.apply (.ubfm 8 7) .W32 (BitVec.ofNat 64 b.toNat) = (b.toUInt64 <<< 24).toBitVec := by
  simp only [UnOp.apply, ofNat_toNat_u8', UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  generalize b.toBitVec = vb
  simp only [evalUBFM, BitVec.take, RegWidth.bits, ext_W32, low_W32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  interval_cases i <;> simp

omit [Labels] in
/-- **A digest byte loaded**: byte `k` of `D`, at `22544`, in an environment with the frame as
region 0. -/
theorem load_digest_byte {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env)
    {D : List UInt8} (h : BytesAt m.dmem (r.off 22544) D) {k : Nat} (hk : k < D.length) :
    env.load 0 (22544 + k) 1 = BitVec.ofNat 64 (D.getD k 0).toNat := by
  rw [Env.load_of_bytesAt (n := 1) (bs := [D.getD k 0]) rfl ?_]
  · simp [Int.ofBytes]
  · intro i hi
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
    subst hi
    have := h k hk
    rw [Run.off_add] at this
    rw [hE.1, Env.base_eq hE.2]
    simpa [Run.off, List.getD_eq_getElem?_getD, hk] using this

end

end NativeRustcArm.SphincsVerifyProof.Digest
