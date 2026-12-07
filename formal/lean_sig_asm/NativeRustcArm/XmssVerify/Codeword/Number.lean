module

public import NativeRustcArm.XmssVerify.Codeword.Loop
public import NativeRustc.Digest

/-!
# The digest as a number, the loop's byte address

The message digest is 16 bytes (`length_digest`); its little-endian number is `2⁶⁴ hi + lo` of the
two words `b11` loads (`leNat_digest`). `b12`'s `(base + 2640) | 1` is the frame's `2641`, the
base 16-byte aligned (`eval_orr_2640`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym Native.Keccak

public section

theorem natOfBytes_eq_leNat : ∀ bs : List UInt8, Nat.ofBytes bs = leNat bs
  | [] => rfl
  | b :: bs => by
    show Nat.ofBytes bs * 256 + b.toNat = b.toNat + 256 * leNat bs
    rw [natOfBytes_eq_leNat bs]
    omega

/-- A loaded word's value: the little-endian number of its bytes. -/
theorem toNat_ofInt_ofBytes_le {bs : List UInt8} (hn : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = leNat bs := by
  have := Sym.toNat_ofInt_ofBytes bs hn
  rw [Sym.ofBytes_natCast, natOfBytes_eq_leNat] at this ⊢
  exact_mod_cast this

/-- The message digest's 16 bytes. -/
theorem length_digest (r : Run) : r.digest.length = 16 := by
  rw [Run.digest, messageDigest, hashBytes, take16_digestBytes, Proof.length_wordsBytes]
  rfl

/-- **The digest's number** is that of its two words as `b11` loads them. -/
theorem leNat_digest (r : Run) {m : MachineData} (h : BytesAt m.dmem (r.off 2704) r.digest) :
    leNat r.digest =
      2 ^ 64 * ((r.env m).load 0 2712 8).toNat + ((r.env m).load 0 2704 8).toNat := by
  have hl := length_digest r
  have hsplit : r.digest = r.digest.take 8 ++ (r.digest.drop 8).take 8 := by
    rw [List.take_of_length_le (l := r.digest.drop 8) (by simp [hl]), List.take_append_drop]
  have hlo : (r.env m).load 0 2704 8 = BitVec.ofInt 64 (Int.ofBytes (r.digest.take 8)) :=
    Env.load_of_bytesAt (by simp [hl]) (BytesAt.left (cs := (r.digest.drop 8).take 8)
      (by rw [← hsplit]; exact h))
  have hhi : (r.env m).load 0 2712 8 =
      BitVec.ofInt 64 (Int.ofBytes ((r.digest.drop 8).take 8)) :=
    Env.load_of_bytesAt (by simp [hl]) (by
      have := BytesAt.slice h 8 8
      rwa [r.off_add] at this)
  conv_lhs => rw [hsplit]
  rw [leNat_append, hlo, hhi, toNat_ofInt_ofBytes_le (by simp),
    toNat_ofInt_ofBytes_le (by simp), List.length_take, hl]
  norm_num
  ring

variable [Labels]

/-- **`(base + 2640) | 1`** is the frame's `2641`, the base 16-byte aligned. -/
theorem eval_orr_2640 (r : Run) (hpre : r.Pre) (m : MachineData) :
    (Sym.bin .orr .W64 (.ptr 0 2640) (.lit 1)).eval (r.env m) = r.off 2641 := by
  have hb := r.base_aligned hpre
  have ht := r.off_toNat hpre (a := 2640) (by omega)
  have hand : r.off 2640 &&& BitVec.ofNat 64 1 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ht, show (BitVec.ofNat 64 1).toNat = 1 from rfl, Nat.and_one_is_mod]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  rw [← r.off_add 2640 1, BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  simp only [Sym.eval, BinOp.apply, ext_W64, low_W64, Run.env_base, BitVec.ofInt_ofNat]
  rfl

end

end NativeRustcArm.XmssVerifyProof.Codeword
