/-
  LeanVM.Guest.B1.Sig.ThPre

  The prefix of an addressed hash's row, `EP0`, a T cell and an address word, as the schemes'
  `P ‖ A`.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.SpValues
public import LeanVM.Guest.B1.Sig.Bytes
import LeanVM.Guest.Value.Tower
import LeanVM.Semantics.KeccakBytes
import Mathlib.Tactic.NormNum

/-!
# A row's prefix as `P ‖ A`

A row's first `40` input bytes are `thPre c0 t a`: the claim's cell `EP0` (`P`'s first sixteen
bytes), the T cell (lane `2`: `P`'s last two bytes, the layer, five zero bytes of the tree; lane
`3`: the tree's last three bytes, the type, the key pair, big endian) and the address word's low
limb (lane `4`: `w2 ‖ w3`, big endian). Given those bytes they are `P ‖ address`
(`thPre_address`, leanSPHINCS's `Sphincs.address`; `thPre_xmss`, leanXMSS's `addressBytes`, at
layer and tree zero).

The guest's address words, `SET`s of a number: a chain step's `chainAddr i j`
(`toBytes_chainAddr`) and a node's `z x^24 + be_word(j)` (`toBytes_nodeAddr`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Big-endian bytes -/

/-- A number's eight bytes as a `K` word, little endian. -/
theorem toBytes_ofBits (n : ℕ) : K.toBytes (K.ofBits n) =
    [byteOf (UInt64.ofNat n) 0, byteOf (UInt64.ofNat n) 1, byteOf (UInt64.ofNat n) 2,
      byteOf (UInt64.ofNat n) 3, byteOf (UInt64.ofNat n) 4, byteOf (UInt64.ofNat n) 5,
      byteOf (UInt64.ofNat n) 6, byteOf (UInt64.ofNat n) 7] := rfl

/-- Byte `k` of a number's word. -/
theorem byteOf_ofNat_eq {n k m : ℕ} (hk : k < 8) (h : n % 2 ^ 64 / 2 ^ (8 * k) % 256 = m % 256) :
    byteOf (UInt64.ofNat n) k = m.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk]
  simpa [UInt64.toNat_ofNat] using h

/-- Byte `k` of a word below `2^64`. -/
theorem byteOf_ofNat_lt {n k m : ℕ} (hn : n < 2 ^ 64) (hk : k < 8) (h : n / 2 ^ (8 * k) % 256 = m % 256) :
    byteOf (UInt64.ofNat n) k = m.toUInt8 :=
  byteOf_ofNat_eq hk (by rw [Nat.mod_eq_of_lt hn]; exact h)

theorem bigEndian_one (x : ℕ) : Sphincs.bigEndian 1 x = [(x / 256 ^ 0).toUInt8] := rfl

theorem bigEndian_three (x : ℕ) : Sphincs.bigEndian 3 x =
    [(x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] := rfl

theorem bigEndian_four (x : ℕ) : Sphincs.bigEndian 4 x =
    [(x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] := rfl

/-- A tree below `2^24` takes the last three of its eight big-endian bytes. -/
theorem bigEndian_tree {tree : ℕ} (ht : tree < 2 ^ 24) :
    Sphincs.bigEndian 8 tree = List.replicate 5 0 ++ Sphincs.bigEndian 3 tree := by
  have e : ∀ k, 3 ≤ k → tree / 256 ^ k = 0 := fun k hk ↦ Nat.div_eq_of_lt (by
    calc tree < 256 ^ 3 := by norm_num; omega
      _ ≤ 256 ^ k := Nat.pow_le_pow_right (by norm_num) hk)
  show [(tree / 256 ^ 7).toUInt8, (tree / 256 ^ 6).toUInt8, (tree / 256 ^ 5).toUInt8,
    (tree / 256 ^ 4).toUInt8, (tree / 256 ^ 3).toUInt8, (tree / 256 ^ 2).toUInt8,
    (tree / 256 ^ 1).toUInt8, (tree / 256 ^ 0).toUInt8] = _
  rw [e 7 (by norm_num), e 6 (by norm_num), e 5 (by norm_num), e 4 (by norm_num), e 3 le_rfl]
  rfl

/-- `HashSig`'s big-endian bytes of a bit vector are `bigEndian`'s of its number. -/
theorem bigEndianBytes_ofNat (n x : ℕ) :
    HashSig.bigEndianBytes n (BitVec.ofNat (8 * n) x) = Sphincs.bigEndian n (x % 2 ^ (8 * n)) := by
  apply List.ext_getElem (by simp [HashSig.bigEndianBytes, Sphincs.bigEndian])
  intro i h1 h2
  simp only [HashSig.bigEndianBytes, List.length_ofFn] at h1
  simp only [HashSig.bigEndianBytes, List.getElem_ofFn, Sphincs.bigEndian, List.getElem_map,
    List.getElem_reverse, List.getElem_range, List.length_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, pow_mul, Nat.toUInt8]
  norm_num

/-! ## The prefix -/

/-- **A row's prefix is `P ‖ address`** when `EP0` holds `P`'s first sixteen bytes, the T cell's
low limb `P`'s last two, the layer and zeros, its high limb the tree's last three bytes, the type
and the key pair, and the address word's low limb `w2 ‖ w3`, all big endian. -/
theorem thPre_address {c0 t a : E} {P : List UInt8} {layer tree type keyPair w2 w3 : ℕ}
    (ht : tree < 2 ^ 24) (h0 : cellBytes c0 = P.take 16)
    (h1 : K.toBytes (t.limb 0) = P.drop 16 ++ Sphincs.bigEndian 1 layer ++ List.replicate 5 0)
    (h2 : K.toBytes (t.limb 1) =
      Sphincs.bigEndian 3 tree ++ Sphincs.bigEndian 1 type ++ Sphincs.bigEndian 4 keyPair)
    (h3 : K.toBytes (a.limb 0) = Sphincs.bigEndian 4 w2 ++ Sphincs.bigEndian 4 w3) :
    thPre c0 t a = P ++ Sphincs.address layer tree type keyPair w2 w3 := by
  rw [thPre, h0, cellBytes, h1, h2, h3, Sphincs.address, bigEndian_tree ht]
  conv_rhs => rw [← List.take_append_drop 16 P]
  simp only [List.append_assoc]

/-- **A leanXMSS row's prefix**: `thPre_address` at layer and tree zero, as `LeanXmss`'s address
bytes. -/
theorem thPre_xmss {c0 t a : E} {P : HashSig.PublicParameter} {type keyPair w2 w3 : ℕ}
    (hty : type < 2 ^ 8) (hkp : keyPair < 2 ^ 32) (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (h0 : cellBytes c0 = (HashSig.littleEndianBytes 18 P).take 16)
    (h1 : K.toBytes (t.limb 0) =
      (HashSig.littleEndianBytes 18 P).drop 16 ++ Sphincs.bigEndian 1 0 ++ List.replicate 5 0)
    (h2 : K.toBytes (t.limb 1) =
      Sphincs.bigEndian 3 0 ++ Sphincs.bigEndian 1 type ++ Sphincs.bigEndian 4 keyPair)
    (h3 : K.toBytes (a.limb 0) = Sphincs.bigEndian 4 w2 ++ Sphincs.bigEndian 4 w3) :
    thPre c0 t a = HashSig.littleEndianBytes 18 P ++
      LeanXmss.addressBytes (LeanXmss.addressFields type keyPair w2 w3) := by
  rw [thPre_address (layer := 0) (tree := 0) (by norm_num)
    h0 h1 h2 h3]
  congr 1
  simp only [LeanXmss.addressBytes, LeanXmss.addressFields, Sphincs.address]
  have e1 := bigEndianBytes_ofNat 1 type
  have e4 := bigEndianBytes_ofNat 4 keyPair
  have e2 := bigEndianBytes_ofNat 4 w2
  have e3 := bigEndianBytes_ofNat 4 w3
  rw [Nat.mod_eq_of_lt (by omega)] at e1 e4 e2 e3
  rw [← e1, ← e4, ← e2, ← e3]
  rfl

/-! ## The guest's address words -/

/-- **A chain step's address word** `i x^24 + j x^56`: `w2 = i`, `w3 = j`. -/
theorem toBytes_chainAddr {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    K.toBytes ((word (chainAddr i j) 0).limb 0) =
      Sphincs.bigEndian 4 i ++ Sphincs.bigEndian 4 j := by
  show K.toBytes (K.ofBits (chainAddr i j)) = _
  rw [toBytes_ofBits, chainAddr, bigEndian_four, bigEndian_four]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact byteOf_ofNat_eq (by norm_num) (by norm_num; omega)

/-- The number of little-endian bytes. -/
def byteNum : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * byteNum bs

theorem leBytes_byteNum : ∀ {bs : List ℕ}, (∀ b ∈ bs, b < 256) →
    leBytes (byteNum bs) bs.length = bs.map UInt8.ofNat
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    rw [List.length_cons, Nat.add_comm, byteNum, show 256 = 256 ^ 1 from rfl,
      leBytes_add_mul _ _ _ _ (by omega), leBytes_byteNum fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
    simp [leBytes]

theorem byteNum_lt : ∀ {bs : List ℕ}, (∀ b ∈ bs, b < 256) → byteNum bs < 256 ^ bs.length
  | [], _ => by simp [byteNum]
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    have := byteNum_lt fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [byteNum, List.length_cons, pow_succ]
    omega

/-- **A word of eight bytes**: its bytes. -/
theorem toBytes_byteNum {bs : List ℕ} (h8 : bs.length = 8) (hb : ∀ b ∈ bs, b < 256) :
    K.toBytes (K.ofBits (byteNum bs)) = bs.map UInt8.ofNat := by
  have hlt := byteNum_lt hb
  rw [h8] at hlt
  rw [kBytes_eq, show kToNat (K.ofBits (byteNum bs)) = byteNum bs from by
    rw [LeanVM.Guest.Value.kToNat_ofBits, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega)], ← h8, leBytes_byteNum hb]

/-- **A node's address word** `z x^24 + be_word(j)`: `w2 = z`, `w3 = j`. -/
theorem toBytes_nodeAddr {z j : ℕ} (hz : z < 256) (hj : j < 2 ^ 32) :
    K.toBytes ((word (z * 2 ^ 24 + beWordN j 0 0) 0).limb 0) =
      Sphincs.bigEndian 4 z ++ Sphincs.bigEndian 4 j := by
  obtain ⟨j0, j1, j2, j3, h0, h1, h2, h3, rfl⟩ : ∃ j0 j1 j2 j3, j0 < 256 ∧ j1 < 256 ∧ j2 < 256 ∧
      j3 < 256 ∧ j = j0 + 256 * j1 + 65536 * j2 + 16777216 * j3 :=
    ⟨j % 256, j / 256 % 256, j / 65536 % 256, j / 16777216, by omega, by omega, by omega, by omega,
      by omega⟩
  set J := j0 + 256 * j1 + 65536 * j2 + 16777216 * j3 with hJ
  have e0 : J % 256 = j0 := by omega
  have e1 : J / 256 % 256 = j1 := by omega
  have e2 : J / 65536 % 256 = j2 := by omega
  have e3 : J / 16777216 % 256 = j3 := by omega
  have hb : z * 2 ^ 24 + beWordN J 0 0 = byteNum [0, 0, 0, z, j3, j2, j1, j0] := by
    simp only [beWordN, byteNum]
    norm_num
    omega
  show K.toBytes (K.ofBits (z * 2 ^ 24 + beWordN _ 0 0)) = _
  rw [hb, toBytes_byteNum rfl (by simp; omega), bigEndian_four, bigEndian_four]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [Nat.toUInt8, toNat_uint8_ofNat] <;> norm_num <;> omega

end
end LeanVM.Guest.B1.Sig
