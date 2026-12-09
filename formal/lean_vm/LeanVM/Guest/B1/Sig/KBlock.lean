/-
  LeanVM.Guest.B1.Sig.KBlock

  A `KECCAK` row's input state from its message cells, byte by byte, and Keccak-256 of one or two
  blocks as the rows' outputs.
-/

module

public import Statement.LeanXmss
public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Facts.Lanes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# Rows as blocks

A row's input state is compared with a block XORed into the zero state's rate
(`xorRate zeroState`) lane by lane, each lane byte by byte (`eq_of_bytes`): `messageState_odd`
and `messageState_even` give a message state's lanes by cell, `byteOf_lane` a block's lane's bytes,
`padBlock_getD` a padded block's bytes.

Keccak-256 of a message shorter than a block is the first four lanes of one permutation
(`keccak256_one`), of exactly a block of two (`keccak256_two`, the second block the padding alone);
the scheme's hash truncated to 18 bytes is the output's value (`le18_keccakHash`,
`outputValue_eq_take`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Message states by lane -/

/-- Lane `l` of the odd layout: cell `0`'s high limb, then the cells' limbs in order. -/
def oddLane (cells : Fin 9 → E) (l : Nat) : UInt64 :=
  if l = 0 then ((cells 0).limb 1).lane
  else if h : l ≤ 16 then ((cells ⟨(l + 1) / 2, by omega⟩).limb (if l % 2 = 1 then 0 else 1)).lane
  else 0

/-- Lane `l` of the even layout: the cells' limbs in order, cell `8`'s low limb last. -/
def evenLane (cells : Fin 9 → E) (l : Nat) : UInt64 :=
  if h : l ≤ 16 then ((cells ⟨l / 2, by omega⟩).limb (if l % 2 = 0 then 0 else 1)).lane else 0

theorem messageState_odd (cells : Fin 9 → E) :
    messageState cells true = Vector.ofFn fun l => oddLane cells l.val := by
  ext l hl
  simp only [messageState, cellLanes, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.foldl]
  interval_cases l <;> simp [oddLane]

theorem messageState_even (cells : Fin 9 → E) :
    messageState cells false = Vector.ofFn fun l => evenLane cells l.val := by
  ext l hl
  simp only [messageState, cellLanes, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.foldl]
  interval_cases l <;> simp [evenLane]

/-! ## Bytes -/

/-- Byte `k` of lane `l` of a byte string: its byte `8 l + k`. -/
theorem byteOf_lane (bs : List UInt8) (l : Nat) {k : Nat} (hk : k < 8) :
    byteOf (littleEndianLane bs l) k = bs.getD (8 * l + k) 0 := by
  rw [littleEndianLane_eq_drop, byteOf_littleEndianLane _ hk, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Byte `j` of a padded block: the data's, then `0x01`, zeros and the last byte's `0x80`. -/
theorem padBlock_getD (data : List UInt8) (h : data.length < 135) {j : Nat} (hj : j < 136) :
    (padBlock data).getD j 0 =
      if j < data.length then data.getD j 0 else if j = data.length then 1
      else if j = 135 then 128 else 0 := by
  rw [List.getD_eq_getElem?_getD]
  unfold padBlock rate
  simp only [List.getElem?_modify, List.getElem?_append, List.getElem?_replicate]
  by_cases h1 : j < data.length
  · rw [ite_eq_left h1, ite_eq_left h1, List.getElem?_eq_getElem h1, List.getD_eq_getElem _ _ h1]
    simp only [Option.map_eq_map, Option.map_some, Option.getD_some]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega)]
    simp only [Option.map_eq_map, Option.map_some, Option.getD_some]
    by_cases h2 : j = data.length
    · rw [ite_eq_left h2.symm, ite_eq_right (by omega), ite_eq_left h2]; rfl
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2]
      by_cases h3 : j = 135
      · rw [ite_eq_left (by omega), ite_eq_left h3]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h3]

/-- Byte `k` of a number's word. -/
theorem byteOf_ofNat' (n : Nat) {k : Nat} (hk : k < 8) :
    byteOf (UInt64.ofNat n) k = UInt8.ofNat (n / 256 ^ k) := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk]
  simp only [UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  interval_cases k <;> omega

@[simp] theorem lane_ofBits (n : Nat) : (K.ofBits n).lane = UInt64.ofNat n := rfl

/-- Lane `l` of a block XORed into the zero state. -/
theorem lane_xorRate_zero (b : List UInt8) (l : Nat) (hl : l < 25) :
    (xorRate zeroState b)[l] = if l < 17 then littleEndianLane b l else 0 := by
  simp [xorRate, lane_zeroState]

/-- A block's permutation input reads only its first `136` bytes. -/
theorem xorRate_take (S : KeccakState) (bs : List UInt8) :
    xorRate S (bs.take rate) = xorRate S bs := by
  rw [xorRate, xorRate]
  refine congrArg Vector.ofFn (funext fun i ↦ ?_)
  split
  · rename_i hi
    congr 1
    apply eq_of_bytes
    intro k hk
    rw [byteOf_lane _ _ hk, byteOf_lane _ _ hk, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by simp only [rate]; omega)]
  · rfl

/-! ## Keccak-256 of one or two blocks -/

/-- **Keccak-256 of a message shorter than a block**: one permutation of its padded block. -/
theorem keccak256_one (data : List UInt8) (h : data.length < 136) :
    keccak256 data = digestOf (keccakF1600 (xorRate zeroState (padBlock data))) := by
  rw [keccak256_eq_absorbChunks, ← absorbBlock_eq]
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt h
  simp only [h0, padBytes, Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append,
    absorbChunks, absorbBlock_take]

/-- **Keccak-256 of a message of exactly a block**: its permutation, then the padding's block. -/
theorem keccak256_two (data : List UInt8) (h : data.length = 136) :
    keccak256 data = digestOf (keccakF1600 (addStates (xorRate zeroState (padBlock []))
      (keccakF1600 (xorRate zeroState data)))) := by
  rw [keccak256_eq_absorbChunks, addStates_xorRate_zero, ← absorbBlock_eq, ← absorbBlock_eq]
  have h1 : data.length / rate = 1 := by rw [h]; rfl
  have ht : data.take rate = data := List.take_of_length_le (by rw [h]; rfl)
  have hd : data.drop rate = [] := List.drop_of_length_le (by rw [h]; rfl)
  simp only [h1, padBytes, Nat.mul_one, ht, hd, absorbChunks]
  have h' : data.length = rate := h
  rw [List.take_left' h', List.drop_left' h', absorbBlock_take]

/-! ## The scheme's truncated hash -/

/-- Byte `i` of a little-endian number. -/
theorem foldr_div_mod (bs : List UInt8) (i : Nat) :
    (bs.foldr (fun b acc ↦ b.toNat + 256 * acc) 0) / 256 ^ i % 256 = (bs.getD i 0).toNat := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    rcases i with _ | i
    · simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
      have := b.toNat_lt; omega
    · simp only [List.foldr_cons, List.getD_cons_succ, ← ih i, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      have := b.toNat_lt
      rw [show (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 bs) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 bs by omega]

/-- A digest's 32 bytes. -/
theorem length_digestBytes (d : Digest256) : (digestBytes d).length = 32 := by
  rcases d with ⟨⟨l⟩, hl⟩
  simp only [List.size_toArray] at hl
  match l, hl with
  | [_, _, _, _], _ => rfl

/-- Byte `i < 18` of the truncation of a 256-bit number. -/
theorem toNat_truncByte (N : Nat) {i : Nat} (hi : i < 18) :
    (UInt8.ofBitVec (@BitVec.extractLsb' (8 * 18) (8 * i) 8
      (HashSig.truncateHash (BitVec.ofNat 256 N)))).toNat =
      N / 256 ^ i % 256 := by
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, HashSig.truncateHash, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, HashSig.digestBits]
  interval_cases i <;> omega

/-- **The scheme's hash, truncated to 18 bytes, is the digest's first 18 bytes.** -/
theorem le18_keccakHash (data : List UInt8) :
    HashSig.littleEndianBytes 18 (HashSig.truncateHash
        (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data))) =
      (digestBytes (keccak256 data)).take 18 := by
  have hlen := length_digestBytes (keccak256 data)
  have e : Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data) =
      BitVec.ofNat 256 ((digestBytes (keccak256 data)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0) := rfl
  rw [e]
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes, hlen])
  intro i h1 h2
  simp only [HashSig.littleEndianBytes, List.length_ofFn] at h1
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, List.getElem_take]
  apply UInt8.toNat_inj.mp
  refine (toNat_truncByte _ h1).trans ?_
  rw [foldr_div_mod, List.getD_eq_getElem _ _ (by omega)]

/-- **An output's value is its digest's first 18 bytes.** -/
theorem outputValue_eq_take (s : KeccakState) : outputValue s = (digestBytes (digestOf s)).take 18 := by
  simp [outputValue, digestBytes, digestOf, List.range_succ, wordBytes]

/-- **A one-block hash's truncation is the output's value**: `Th`'s 18 bytes from one row. -/
theorem le18_keccakHash_one (data : List UInt8) (h : data.length < 136) :
    HashSig.littleEndianBytes 18 (HashSig.truncateHash
        (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data))) =
      outputValue (keccakF1600 (xorRate zeroState (padBlock data))) := by
  rw [le18_keccakHash, keccak256_one _ h, outputValue_eq_take]

/-- **A two-block hash's truncation is the second row's output value.** -/
theorem le18_keccakHash_two (data : List UInt8) (h : data.length = 136) :
    HashSig.littleEndianBytes 18 (HashSig.truncateHash
        (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data))) =
      outputValue (keccakF1600 (addStates (xorRate zeroState (padBlock []))
        (keccakF1600 (xorRate zeroState data)))) := by
  rw [le18_keccakHash, keccak256_two _ h, outputValue_eq_take]

/-- **`Th` over Keccak-f[1600], its 18 bytes**: the output value of its input's padded block. -/
theorem le18_th (P : HashSig.PublicParameter) (A : LeanXmss.AddressFields) (payload : List UInt8)
    (h : (LeanXmss.thInput P A payload).length < 136) :
    HashSig.littleEndianBytes 18 (Id.run (LeanXmss.th (m := Id) keccakF1600 P A payload)) =
      outputValue (keccakF1600 (xorRate zeroState (padBlock (LeanXmss.thInput P A payload)))) :=
  le18_keccakHash_one _ h

/-- **The message digest's 18 bytes**: the output value of its 122-byte input's padded block. -/
theorem le18_messageDigest (P : HashSig.PublicParameter) (root : HashSig.Digest)
    (key : LeanXmss.LeafIndex) (M : HashSig.Message) (R : HashSig.Randomizer) :
    HashSig.littleEndianBytes 18
        (Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 P root key M R)) =
      outputValue (keccakF1600 (xorRate zeroState (padBlock (LeanXmss.digestInput R P root M key)))) :=
  le18_keccakHash_one _ (by
    simp [LeanXmss.digestInput, LeanXmss.framedMessage, LeanXmss.context, HashSig.littleEndianBytes,
      HashSig.bigEndianBytes])

end
end LeanVM.Guest.B1.Sig
