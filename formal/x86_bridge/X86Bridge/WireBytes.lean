module

public import X86.Pilot.ToBytesDefs
public import X86.Pilot.ToBytes2Defs
public import X86Bridge.HashSponge
public import LeanVM.FvEntry.Prove

/-!
# Bytes: the x86 models' encodings are `formal/`'s

The pieces both wire encodings share, each an equality between an x86 model's bytes (`formal/x86`) and `formal/`'s:

* a word's little-endian bytes (`ByteVecKit.le8`, `ToBytes2.le8`) are `u64Bytes` of its value and `K.toBytes` of its
  `K` word (`le8_u64`, `le8_toBytes`); an element's two words are `E.toBytes` (`toBytes_eOf`);
* `write_u32`'s bytes are `u32Bytes` (`u32le_eq`);
* bytes decoded the way `formal/`'s input decoder decodes them encode back to themselves: a little-endian number
  (`littleEndianBytes_leBits`), a claim (`xmssKey_of`, `sphincsKey_of`), a digest (`digestBytes_digestOfBytes`);
* memory read in chunks (`bytesOf_chunks`).
-/

@[expose] public section

namespace X86Bridge.Wire

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open X86Bridge.Hash (eOf limb0_eOf limb1_eOf)

/-! ## Lists -/

theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr fun y hy => h y (List.mem_cons_of_mem x hy)]

/-! ## Words -/

theorem two_pow_eight_mul (t : Nat) : 2 ^ (8 * t) = 256 ^ t := by
  rw [Nat.pow_mul]

/-- `u64::to_le_bytes` is `u64Bytes` of the word's value. -/
theorem le8_u64 (x : BitVec 64) : X86.Pilot.ByteVecKit.le8 x = u64Bytes x.toNat := by
  unfold X86.Pilot.ByteVecKit.le8 u64Bytes X86.Sym.byteOf
  refine List.map_congr_left fun t _ => ?_
  rw [two_pow_eight_mul]

theorem le8_two (x : BitVec 64) : X86.Pilot.ToBytes2.le8 x = X86.Pilot.ByteVecKit.le8 x := rfl

/-- `write_u32` is `u32Bytes`. -/
theorem u32le_eq (v : Nat) : X86.Pilot.ToBytes.u32le v = LeanVM.Prover.u32Bytes v := rfl

/-- A word's little-endian bytes are its `K` word's (`K::to_bytes`). -/
theorem le8_toBytes (x : BitVec 64) : X86.Pilot.ByteVecKit.le8 x = K.toBytes (BF64.ofBitVec x) := by
  unfold X86.Pilot.ByteVecKit.le8 K.toBytes wordBytes X86.Sym.byteOf
  refine List.map_congr_left fun k hk => ?_
  have hk8 := List.mem_range.mp hk
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * k).toUInt64.toNat % 64 = 8 * k by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow]
  rfl

/-- An element's bytes are its two words'. -/
theorem toBytes_eOf (a b : BitVec 64) :
    E.toBytes (eOf a b) = X86.Pilot.ByteVecKit.le8 a ++ X86.Pilot.ByteVecKit.le8 b := by
  rw [E.toBytes, limb0_eOf, limb1_eOf, le8_toBytes, le8_toBytes]

/-! ## Little-endian numbers -/

theorem leNat_cons (b : UInt8) (bs : List UInt8) : leNat (b :: bs) = b.toNat + 256 * leNat bs := rfl

theorem leNat_lt : ∀ bs : List UInt8, leNat bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have := leNat_lt bs
    have := UInt8.toNat_lt b
    rw [leNat_cons, List.length_cons, Nat.pow_succ]
    omega

/-- Byte `i` of a little-endian number. -/
theorem leNat_byte : ∀ (bs : List UInt8) (i : Nat), leNat bs / 256 ^ i % 256 = (bs.getD i 0).toNat
  | [], i => by simp [leNat]
  | b :: bs, 0 => by
    have := UInt8.toNat_lt b
    rw [leNat_cons, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | b :: bs, i + 1 => by
    have := UInt8.toNat_lt b
    rw [leNat_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul, List.getD_cons_succ, ← leNat_byte bs i,
      show (b.toNat + 256 * leNat bs) / 256 = leNat bs by omega]

/-- **Little-endian bytes decoded and encoded back**: `littleEndianBytes` of `leBits` is the bytes. -/
theorem littleEndianBytes_leBits (k : Nat) (bs : List UInt8) (h : bs.length = k) :
    HashSig.littleEndianBytes k (leBits (8 * k) bs) = bs := by
  have hlt := leNat_lt bs
  rw [h] at hlt
  refine List.ext_getElem (by simp [HashSig.littleEndianBytes, h]) fun i h1 h2 => ?_
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, leBits, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := leNat bs) (by rw [two_pow_eight_mul]; exact hlt), Nat.shiftRight_eq_div_pow,
    two_pow_eight_mul, show (2 : Nat) ^ 8 = 256 from rfl, leNat_byte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2,
    Option.getD_some]

/-- A leanXMSS claim's 64 bytes, decoded as `AggregateClaims::from_bytes` decodes them, encode back to themselves. -/
theorem xmssKey_of (bs : List UInt8) (h : bs.length = 64) :
    xmssKey (xmssPublicKeyOf (bs.take 32), messageOf (bs.drop 32)) = bs := by
  have e1 := littleEndianBytes_leBits 16 ((bs.take 32).take 16) (by simp [h])
  have e2 := littleEndianBytes_leBits 16 ((bs.take 32).drop 16) (by simp [h])
  have e3 := littleEndianBytes_leBits 32 (bs.drop 32) (by simp [h])
  show HashSig.littleEndianBytes 16 (leBits (8 * 16) ((bs.take 32).take 16)) ++
    HashSig.littleEndianBytes 16 (leBits (8 * 16) ((bs.take 32).drop 16)) ++
    HashSig.littleEndianBytes 32 (leBits (8 * 32) (bs.drop 32)) = bs
  rw [e1, e2, e3, List.take_append_drop, List.take_append_drop]

/-- The same for a leanSPHINCS claim. -/
theorem sphincsKey_of (bs : List UInt8) (h : bs.length = 64) :
    sphincsKey (sphincsPublicKeyOf (bs.take 32), messageOf (bs.drop 32)) = bs := by
  have e1 := littleEndianBytes_leBits 16 ((bs.take 32).take 16) (by simp [h])
  have e2 := littleEndianBytes_leBits 16 ((bs.take 32).drop 16) (by simp [h])
  have e3 := littleEndianBytes_leBits 32 (bs.drop 32) (by simp [h])
  show HashSig.littleEndianBytes 16 (leBits (8 * 16) ((bs.take 32).take 16)) ++
    HashSig.littleEndianBytes 16 (leBits (8 * 16) ((bs.take 32).drop 16)) ++
    HashSig.littleEndianBytes 32 (leBits (8 * 32) (bs.drop 32)) = bs
  rw [e1, e2, e3, List.take_append_drop, List.take_append_drop]

/-! ## Digests -/

theorem lane_foldr : ∀ (n : Nat) (c : List UInt8),
    (List.range n).foldr (fun i acc => (c.getD i 0).toNat + 256 * acc) 0 = leNat (c.take n)
  | 0, _ => rfl
  | n + 1, [] => by
    have := lane_foldr n []
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    simp only [List.getD_nil, List.take_nil, leNat, List.foldr_nil] at this ⊢
    rw [this]
    rfl
  | n + 1, b :: c => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, List.take_succ_cons, leNat_cons,
      List.getD_cons_zero, ← lane_foldr n c]
    rfl

/-- Eight bytes as a word and back. -/
theorem wordBytes_laneOfBytes (c : List UInt8) (h : 8 ≤ c.length) :
    wordBytes (LeanVM.Protocol.Verifier.laneOfBytes c) = c.take 8 := by
  have hlt := leNat_lt (c.take 8)
  rw [List.length_take, Nat.min_eq_left h] at hlt
  refine List.ext_getElem (by simp [wordBytes, h]) fun k h1 h2 => ?_
  have hk : k < 8 := by simpa [wordBytes] using h1
  simp only [wordBytes, List.getElem_map, List.getElem_range, LeanVM.Protocol.Verifier.laneOfBytes]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * k).toUInt64.toNat % 64 = 8 * k by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    lane_foldr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := leNat (c.take 8)) (Nat.lt_of_lt_of_eq hlt (by decide)),
    Nat.shiftRight_eq_div_pow, two_pow_eight_mul]
  simp only [Nat.reducePow]
  rw [leNat_byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

/-- **A digest's 32 bytes decoded and encoded back.** -/
theorem digestBytes_digestOfBytes (bs : List UInt8) (h : bs.length = 32) :
    digestBytes (LeanVM.Protocol.Verifier.digestOfBytes bs) = bs := by
  have w : ∀ j < 4, wordBytes (LeanVM.Protocol.Verifier.laneOfBytes (bs.drop (8 * j))) = (bs.drop (8 * j)).take 8 :=
    fun j hj => wordBytes_laneOfBytes _ (by simp [h]; omega)
  have hl : (bs.drop 24).take 8 = bs.drop 24 := List.take_of_length_le (by simp [h])
  simp only [digestBytes, LeanVM.Protocol.Verifier.digestOfBytes, Vector.toList_ofFn, List.ofFn_succ,
    List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ]
  rw [w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide)]
  simp only [Nat.mul_zero, List.drop_zero, Nat.mul_one, Nat.reduceMul]
  have d24 : bs.drop 24 = (bs.drop 16).drop 8 := by rw [List.drop_drop]
  have d16 : bs.drop 16 = (bs.drop 8).drop 8 := by rw [List.drop_drop]
  rw [hl, d24, List.take_append_drop, d16, List.take_append_drop, List.take_append_drop]

/-! ## Memory in chunks -/

/-- `c * n` bytes as `n` chunks of `c`. -/
theorem bytesOf_chunks (d : DataMem) (a : BitVec 64) (c : Nat) : ∀ n : Nat,
    X86.bytesOf d a (c * n) = (List.range n).flatMap fun i => X86.bytesOf d (a + BitVec.ofNat 64 (c * i)) c
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, X86.Pilot.ByteVecKit.bytesOf_append, bytesOf_chunks d a c n, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]

/-- `16 n` bytes as `n` elements' two words each. -/
theorem bytesOf_elems {d : DataMem} {a : BitVec 64} {n : Nat} (hm : X86.Mapped d a (16 * n)) :
    X86.bytesOf d a (16 * n) = ((List.range n).map fun i =>
      eOf (X86.word d (a + BitVec.ofNat 64 (16 * i))) (X86.word d (a + BitVec.ofNat 64 (16 * i + 8)))).flatMap
        E.toBytes := by
  rw [bytesOf_chunks, List.flatMap_map]
  refine flatMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [toBytes_eOf, X86.Pilot.ByteVecKit.bytes16 (hm.shift (o := 16 * i) (n' := 16) (by omega)), BitVec.add_assoc,
    ← BitVec.ofNat_add]

end X86Bridge.Wire

end
