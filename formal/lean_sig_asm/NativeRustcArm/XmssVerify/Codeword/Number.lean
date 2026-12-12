module

public import NativeRustcArm.XmssVerify.Codeword.Exec
public import NativeRustc.Digest

/-!
# The digest's lanes, the loop's byte address

The message digest is 32 bytes (`length_digest`); the executor's loads of its bytes are their
little-endian numbers (`toNat_load_digest`), so `valueLanes` of the digest are the words `b5`
loads, the third its 16 bits at `4760` (`valueLanes_digest`). `b6`'s `(base + 3264) | 3` is the
frame's `3267`, the base 16-byte aligned (`eval_orr_3264`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym Native.Keccak

public section

/-- A loaded word's value: the little-endian number of its bytes. -/
theorem toNat_ofInt_ofBytes_le {bs : List UInt8} (hn : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = leNat bs := by
  have := Sym.toNat_ofInt_ofBytes bs hn
  rw [Sym.ofBytes_natCast, natOfBytes_eq_leNat] at this ⊢
  exact_mod_cast this

/-- The message digest's 32 bytes. -/
theorem length_digest (r : Run) : r.digest.length = 32 := by
  rw [Run.digest, messageDigest, length_hashBytes]

/-- **A load of the digest's bytes** `o .. o + n`: their little-endian number. -/
theorem toNat_load_digest (r : Run) {m : MachineData} (h : BytesAt m.dmem (r.off 4744) r.digest)
    {o n : Nat} (hn : n ≤ 8) (ho : o + n ≤ 32) :
    ((r.env m).load 0 (4744 + o) n).toNat = leNat ((r.digest.drop o).take n) := by
  have hl := length_digest r
  have hb : BytesAt m.dmem (r.off (4744 + o)) ((r.digest.drop o).take n) := by
    have := BytesAt.slice h o n
    rwa [r.off_add] at this
  rw [Env.load_of_bytesAt (by simp [hl]; omega) hb, toNat_ofInt_ofBytes_le (by simp; omega)]

/-- **The digest's lanes** are the words `b5` loads: `4744`, `4752`, and the 16 bits at `4760`. -/
theorem valueLanes_digest (r : Run) {m : MachineData} (h : BytesAt m.dmem (r.off 4744) r.digest) :
    valueLanes r.digest = [.ofBitVec ((r.env m).load 0 4744 8),
      .ofBitVec ((r.env m).load 0 4752 8), .ofBitVec ((r.env m).load 0 4760 2)] := by
  have hl := length_digest r
  have lane : ∀ o n, n ≤ 8 → o + n ≤ 32 → (leNat ((r.digest.drop o).take n)).toUInt64 =
      .ofBitVec ((r.env m).load 0 (4744 + o) n) := by
    intro o n hn ho
    have hlt : leNat ((r.digest.drop o).take n) < 2 ^ 64 :=
      lt_of_lt_of_le (leNat_lt _) (by
        rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
        exact Nat.pow_le_pow_right (by omega) (by simp; omega))
    apply UInt64.toNat_inj.mp
    show (leNat _).toUInt64.toNat = ((r.env m).load 0 (4744 + o) n).toNat
    rw [toNat_load_digest r h hn ho, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hz : leNat (List.replicate 6 (0 : UInt8)) = 0 := rfl
  have h0 : ((r.digest.take 18 ++ List.replicate 6 0).drop 0).take 8 = (r.digest.drop 0).take 8 := by
    rw [List.drop_zero, List.drop_zero, List.take_append_of_le_length (by simp [hl]),
      List.take_take]
    rfl
  have h1 : ((r.digest.take 18 ++ List.replicate 6 0).drop 8).take 8 = (r.digest.drop 8).take 8 := by
    rw [List.drop_append_of_le_length (by simp [hl]), List.drop_take,
      List.take_append_of_le_length (by simp [hl]), List.take_take]
    rfl
  have h2 : ((r.digest.take 18 ++ List.replicate 6 0).drop 16).take 8 =
      (r.digest.drop 16).take 2 ++ List.replicate 6 0 := by
    rw [List.drop_append_of_le_length (by simp [hl]), List.drop_take,
      List.take_of_length_le (by simp [hl])]
  simp only [valueLanes, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.reduceMul]
  rw [h0, h1, h2, leNat_append, hz, Nat.mul_zero, Nat.add_zero, lane 0 8 (by omega) (by omega),
    lane 8 8 (by omega) (by omega), lane 16 2 (by omega) (by omega)]

variable [Labels]

/-- **`(base + 3264) | 3`** is the frame's `3267`, the base 16-byte aligned. -/
theorem eval_orr_3264 (r : Run) (hpre : r.Pre) (m : MachineData) :
    (Sym.bin .orr .W64 (.ptr 0 3264) (.lit 3)).eval (r.env m) = r.off 3267 := by
  have hb := r.base_aligned hpre
  have ht := r.off_toNat hpre (a := 3264) (by omega)
  have hand : r.off 3264 &&& BitVec.ofNat 64 3 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ht, show (BitVec.ofNat 64 3).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  rw [← r.off_add 3264 3, BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  simp only [Sym.eval, BinOp.apply, ext_W64, low_W64, Run.env_base, BitVec.ofInt_ofNat]
  rfl

end

end NativeRustcArm.XmssVerifyProof.Codeword
