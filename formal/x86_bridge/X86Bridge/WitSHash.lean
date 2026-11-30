module

public import X86Bridge.WitXHash
public import X86Bridge.DigestSd
public import X86.Pilot.NewCall0SModel

/-!
# `lean_sphincs_hints`' hashes: the x86 model's inputs are `formal/`'s

`NewCall0SModel` (`formal/x86`) states leanSPHINCS's `th(PK.seed, ADRS, M)` over bytes: `thS` of the seed's bytes,
the address's (`adrs`, big-endian words `be32`, `be64`) and the payload. Here `formal/`'s `Sphincs` hash is it, as
bytes (`addressedHash_bytes`); an address's bytes are `adrs` (`toBytes_makeAddress`); `H_msg`'s untruncated calls
are the model's `k32` (`keccakHash_bytes`); the target-sum code's digits (`base2bDigits`) are the model's `dgt`
(`base2b_dgt`).
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM.Protocol.KeccakHash LeanVM.FvEntry
open X86.Pilot.NewCall0XModel (thB lo8)
open X86.Pilot.NewCall0SModel (thS adrs be32 be64 k32 dgt)

/-! ## The hash -/

/-- **`th(PK.seed, ADRS, M)` as bytes is the x86 model's `thS`.** -/
theorem addressedHash_bytes (seed : HashSig.PublicParameter) (adr : Sphincs.Address) (payload : List UInt8) :
    HashSig.littleEndianBytes 16
        (Id.run (Sphincs.Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr payload)) =
      thS (HashSig.littleEndianBytes 16 seed) adr.toBytes payload := by
  have e : Id.run (Sphincs.Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr payload) =
      HashSig.truncateHash (BitVec.ofNat 256 ((digestBytes (keccak256
        (Sphincs.addressedHashInput seed adr payload))).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)) := rfl
  refine ((congrArg (HashSig.littleEndianBytes 16) e).trans (trunc_bytes _)).trans ?_
  rw [X86Bridge.Hash.keccak256_eq, thS, thB, lo8_eq, lo8_eq]
  simp only [digestBytes, Vector.toList_mk, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← List.append_assoc, List.take_left' (by simp [wordBytes_length])]
  rfl

/-- **`H`, untruncated, as bytes is the x86 model's `k32`**: Keccak-256's 32 bytes. -/
theorem keccakHash_bytes (inp : List UInt8) :
    HashSig.littleEndianBytes 32
        (Id.run (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 inp)) =
      k32 inp := by
  have e : Id.run (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 inp) =
      leBits 256 (digestBytes (keccak256 inp)) := rfl
  rw [e, X86Bridge.Wire.littleEndianBytes_leBits 32 _ (X86Bridge.Hash.digestBytes_length _),
    ← X86Bridge.Digest.lanesB_eq]
  rfl

/-! ## Addresses -/

/-- Byte `k / 8` from the top of an `a`-bit number, as `bigEndianBytes` reads it. -/
theorem be_byte (x a k : ℕ) (hk : k + 8 ≤ a) :
    UInt8.ofBitVec ((BitVec.ofNat a x).extractLsb' k 8) = UInt8.ofNat (x / 2 ^ k) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, mod_div_mod x a k 8 hk]

theorem be32_eq (x : ℕ) : Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 x) = be32 x := by
  simp only [Sphincs.bigEndianBytes, List.ofFn_succ, List.ofFn_zero, be32, List.cons.injEq, and_true]
  refine ⟨be_byte x 32 _ (by decide), be_byte x 32 _ (by decide), be_byte x 32 _ (by decide), ?_⟩
  exact (be_byte x 32 _ (by decide)).trans (by simp)

theorem div_div_pow (x a b : ℕ) : x / 2 ^ a / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem be64_eq (x : ℕ) : Sphincs.bigEndianBytes 8 (BitVec.ofNat 64 x) = be64 x := by
  simp only [Sphincs.bigEndianBytes, List.ofFn_succ, List.ofFn_zero, be64, be32, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  refine ⟨(be_byte x 64 _ (by decide)).trans ?_, (be_byte x 64 _ (by decide)).trans ?_,
    (be_byte x 64 _ (by decide)).trans ?_, (be_byte x 64 _ (by decide)).trans ?_, be_byte x 64 _ (by decide),
    be_byte x 64 _ (by decide), be_byte x 64 _ (by decide), (be_byte x 64 _ (by decide)).trans (by simp)⟩ <;>
    first | rfl | (rw [div_div_pow]; rfl)

/-- **An address's bytes** are the x86 model's `adrs`. -/
theorem toBytes_makeAddress (layer tree : ℕ) (t : Sphincs.AddressType) (kp a b : ℕ) :
    (Sphincs.makeAddress layer tree t kp a b).toBytes = adrs layer tree t.word kp a b := by
  simp only [Sphincs.Address.toBytes, Sphincs.makeAddress, adrs, be32_eq, be64_eq]
  rfl

/-! ## The target-sum digits -/

theorem div_mod_div_mod (x a b : ℕ) (hb : b + 2 ≤ 8) : x / 2 ^ a % 2 ^ 8 / 2 ^ b % 4 = x / 2 ^ (a + b) % 2 ^ 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, mod_div_mod (x / 2 ^ a) 8 b 2 hb, div_div_pow]

/-- **`base_2b`'s digit `i`** of a digest is the x86 model's `dgt` of its bytes. -/
theorem base2b_dgt (D : HashSig.Digest) (i : Sphincs.ChainIndex) :
    (Sphincs.TargetSum.base2bDigits D i).val = dgt (HashSig.littleEndianBytes 16 D) i.val := by
  have hq : i.val / 4 < 16 := by have := i.isLt; unfold Sphincs.chainCount at this; omega
  have hr : 2 * (i.val % 4) ≤ 6 := by omega
  unfold Sphincs.TargetSum.base2bDigits dgt
  rw [List.getD_eq_getElem?_getD]
  simp only [HashSig.littleEndianBytes, List.getElem?_ofFn, hq, ↓reduceDIte, Option.getD_some]
  show (BitVec.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2 D).toNat =
    (BitVec.extractLsb' (8 * (i.val / 4)) 8 D).toNat / 2 ^ (6 - 2 * (i.val % 4)) % 4
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    div_mod_div_mod _ _ _ (by omega),
    show 8 * (i.val / 4) + 6 - 2 * (i.val % 4) = 8 * (i.val / 4) + (6 - 2 * (i.val % 4)) by omega]

end X86Bridge.Wit

end
