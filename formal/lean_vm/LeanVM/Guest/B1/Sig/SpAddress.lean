/-
  LeanVM.Guest.B1.Sig.SpAddress

  leanSPHINCS's addressed hash input at n = 18, `PK.seed ‖ ADRS`, as the guest's cells hold it
  (`lean_ethereum.py`, the `SP_*_MUL` constants).
-/

module

public import LeanVM.Guest.B1.Sig.Bytes
public import Statement.LeanSphincs

/-!
# The address in the guest's cells

An addressed hash's input starts with `PK.seed ‖ ADRS`, 18 then 32 bytes (`addressedHashInput`).
The guest holds these 50 bytes in its first three cells and the first two bytes of the payload's
first cell (`lean_ethereum.py`, the hash input layout above `SP_PREFIX`):

* cell `0` holds `PK.seed`'s first 16 bytes;
* cell `1` holds `PK.seed`'s last two bytes, then the address's bytes `0` to `13`: the layer and
  the tree's high byte (`spAdrsLoBytes`);
* cell `2` holds the address's bytes `14` to `29`: the tree's two low bytes, the type, the key
  pair, the chain or the height, and the hash address or tree index's two high bytes
  (`spAdrsMidBytes`);
* the payload's first cell opens with the address's last two bytes, the hash address or tree
  index's low ones, big endian (`spAdrsHiBytes`).

`address_toBytes`: within the deployed bounds of the fields (a layer and a chain or height below
`256`, a tree below `2^24`, a key pair and a hash address or tree index below `2^16`), the
address's bytes are those three numbers' little-endian bytes. `seed_bytes`: `PK.seed`'s bytes are
its low 16 bytes' and its high two bytes'.
-/

namespace LeanVM.Guest.B1.Sig

open HashSig

@[expose] public section

/-- A little-endian number of bytes, by Horner's rule. -/
def ofLE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * ofLE bs

/-- **The bytes of a little-endian number of bytes** are those bytes. -/
theorem leBytes_ofLE : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) →
    leBytes (ofLE bs) bs.length = bs.map UInt8.ofNat
  | [], _ => by simp [leBytes]
  | b :: bs, h => by
    have hb : b < 256 ^ 1 := by simpa using h b List.mem_cons_self
    rw [List.length_cons, Nat.add_comm, ofLE, show (256 : Nat) = 256 ^ 1 from rfl,
      leBytes_add_mul _ _ _ _ hb, leBytes_ofLE bs fun x hx => h x (List.mem_cons_of_mem _ hx),
      List.map_cons]
    simp [leBytes]

/-- The address's bytes `0` to `13` (cell `1`'s past `PK.seed`'s): the layer (its low byte, byte
`3`) and the tree's byte at bits `16` to `23` (byte `13`). -/
def spAdrsLoBytes (layer tree : Nat) : List Nat :=
  [0, 0, 0, layer, 0, 0, 0, 0, 0, 0, 0, 0, 0, tree / 2 ^ 16 % 256]

/-- The address's bytes `14` to `29` (cell `2`): the tree's two low bytes, big endian, the type's
low byte, the key pair's two low bytes, the chain or height's low byte; the hash address or tree
index's high bytes are zero. -/
def spAdrsMidBytes (tree type keyPair chainOrHeight : Nat) : List Nat :=
  [tree / 256 % 256, tree % 256, 0, 0, 0, type, 0, 0, keyPair / 256 % 256, keyPair % 256, 0, 0, 0,
    chainOrHeight, 0, 0]

/-- The address's bytes `30` and `31` (the payload's first cell's first two): the hash address or
tree index's two low bytes, big endian. -/
def spAdrsHiBytes (hashOrTreeIndex : Nat) : List Nat :=
  [hashOrTreeIndex / 256 % 256, hashOrTreeIndex % 256]

private theorem toNat_getElem_bigEndian (k : Nat) (v : BitVec (8 * k)) (i : Nat)
    (h : i < (Sphincs.bigEndianBytes k v).length) :
    (Sphincs.bigEndianBytes k v)[i].toNat = v.toNat / 2 ^ (8 * (k - 1 - i)) % 256 := by
  simp [Sphincs.bigEndianBytes, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem length_bigEndian (k : Nat) (v : BitVec (8 * k)) :
    (Sphincs.bigEndianBytes k v).length = k := by
  simp [Sphincs.bigEndianBytes]

private theorem length_toBytes (a : Sphincs.Address) : a.toBytes.length = 32 := by
  simp [Sphincs.Address.toBytes, length_bigEndian]

/-- **An address's bytes, as the guest's cells hold them**, within the deployed bounds of its
fields. -/
theorem address_toBytes {layer tree keyPair chainOrHeight hashOrTreeIndex : Nat}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : chainOrHeight < 256) (hh : hashOrTreeIndex < 2 ^ 16) :
    (Sphincs.makeAddress layer tree addressType keyPair chainOrHeight hashOrTreeIndex).toBytes =
      (spAdrsLoBytes layer tree ++ spAdrsMidBytes tree addressType.word keyPair chainOrHeight ++
        spAdrsHiBytes hashOrTreeIndex).map UInt8.ofNat := by
  have hty : addressType.word < 8 := by cases addressType <;> decide
  apply List.ext_getElem (by simp [length_toBytes, spAdrsLoBytes, spAdrsMidBytes, spAdrsHiBytes])
  intro i h1 h2
  rw [length_toBytes] at h1
  apply UInt8.toNat_inj.mp
  simp only [Sphincs.Address.toBytes, Sphincs.makeAddress, List.append_assoc]
  have h0 : (0 : BitVec (8 * 4)).toNat = 0 := rfl
  interval_cases i <;>
    simp (config := { decide := true }) only [List.getElem_append, length_bigEndian, dite_true,
      dite_false, toNat_getElem_bigEndian, List.getElem_map, spAdrsLoBytes, spAdrsMidBytes,
      spAdrsHiBytes, List.cons_append, List.nil_append, List.getElem_cons_zero,
      List.getElem_cons_succ, toNat_uint8_ofNat, BitVec.toNat_ofNat, h0, Nat.reduceSub,
      Nat.reduceMul, Nat.reducePow] <;>
    omega

/-- **`PK.seed`'s bytes**: its low 16 bytes' (cell `0`), then its high two (cell `1`'s first). -/
theorem seed_bytes (seed : BitVec 144) :
    littleEndianBytes 18 seed = leBytes (seed.toNat % 2 ^ 128) 16 ++ leBytes (seed.toNat / 2 ^ 128) 2 := by
  rw [bytesLE_eq]
  have h := leBytes_append seed.toNat 16 2
  rw [← leBytes_mod seed.toNat 16] at h
  norm_num at h ⊢
  exact h.symm


/-- Cell `1`'s address part, the number the guest adds `PK.seed`'s last two bytes to: the layer at
`SP_LAYER_MUL / 2^16` and the tree's high byte at `SP_TREE_MUL_2 / 2^16`. -/
theorem ofLE_spAdrsLoBytes (layer tree : Nat) :
    ofLE (spAdrsLoBytes layer tree) = layer * 2 ^ 24 + tree / 2 ^ 16 % 256 * 2 ^ 104 := by
  simp only [spAdrsLoBytes, ofLE]
  ring

/-- Cell `2`, the number the guest's constants spell: the tree's two low bytes (`SP_TREE_MUL_1`,
`SP_TREE_MUL_0`), the type (`SP_WOTS_PK`, …), the key pair's (`SP_KEY_MUL_1`, `SP_KEY_MUL_0`), the
chain or height (`SP_WORD2_MUL`). -/
theorem ofLE_spAdrsMidBytes (tree type keyPair chainOrHeight : Nat) :
    ofLE (spAdrsMidBytes tree type keyPair chainOrHeight) =
      tree / 256 % 256 + tree % 256 * 2 ^ 8 + type * 2 ^ 40 + keyPair / 256 % 256 * 2 ^ 64 +
        keyPair % 256 * 2 ^ 72 + chainOrHeight * 2 ^ 104 := by
  simp only [spAdrsMidBytes, ofLE]
  ring

/-- The payload's first cell's first two bytes (`SP_WORD3_MUL_1`, `SP_WORD3_MUL_0`). -/
theorem ofLE_spAdrsHiBytes (hashOrTreeIndex : Nat) :
    ofLE (spAdrsHiBytes hashOrTreeIndex) = hashOrTreeIndex / 256 % 256 + hashOrTreeIndex % 256 * 256 := by
  simp only [spAdrsHiBytes, ofLE]
  ring

private theorem bytes_lt {bs : List Nat} (h : ∀ b ∈ bs, b < 256) : ofLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [ofLE]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [ofLE, List.length_cons, pow_succ]
    nlinarith

/-- **`PK.seed ‖ ADRS` in the guest's cells**: the first three cells' bytes, then the payload's
first cell's first two. -/
theorem addressedPrefix_bytes (seed : BitVec 144) {layer tree keyPair chainOrHeight hashOrTreeIndex : Nat}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : chainOrHeight < 256) (hh : hashOrTreeIndex < 2 ^ 16) :
    littleEndianBytes 18 seed ++
        (Sphincs.makeAddress layer tree addressType keyPair chainOrHeight hashOrTreeIndex).toBytes =
      leBytes (seed.toNat % 2 ^ 128) 16 ++
        leBytes (seed.toNat / 2 ^ 128 + 2 ^ 16 * ofLE (spAdrsLoBytes layer tree)) 16 ++
          leBytes (ofLE (spAdrsMidBytes tree addressType.word keyPair chainOrHeight)) 16 ++
            leBytes (ofLE (spAdrsHiBytes hashOrTreeIndex)) 2 := by
  have hty : addressType.word < 8 := by cases addressType <;> decide
  have hs : seed.toNat / 2 ^ 128 < 256 ^ 2 := by
    have := seed.isLt
    omega
  have hlo : ∀ b ∈ spAdrsLoBytes layer tree, b < 256 := by
    simp only [spAdrsLoBytes, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hmid : ∀ b ∈ spAdrsMidBytes tree addressType.word keyPair chainOrHeight, b < 256 := by
    simp only [spAdrsMidBytes, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hhi : ∀ b ∈ spAdrsHiBytes hashOrTreeIndex, b < 256 := by
    simp only [spAdrsHiBytes, List.mem_cons, List.not_mem_nil, or_false]; omega
  have e0 : leBytes (seed.toNat / 2 ^ 128 + 2 ^ 16 * ofLE (spAdrsLoBytes layer tree)) 16 =
      leBytes (seed.toNat / 2 ^ 128) 2 ++ leBytes (ofLE (spAdrsLoBytes layer tree)) 14 := by
    have := leBytes_add_mul _ (ofLE (spAdrsLoBytes layer tree)) 2 14 hs
    norm_num at this ⊢
    exact this
  have e1 : leBytes (ofLE (spAdrsLoBytes layer tree)) 14 = _ := leBytes_ofLE _ hlo
  have e2 : leBytes (ofLE (spAdrsMidBytes tree addressType.word keyPair chainOrHeight)) 16 = _ :=
    leBytes_ofLE _ hmid
  have e3 : leBytes (ofLE (spAdrsHiBytes hashOrTreeIndex)) 2 = _ := leBytes_ofLE _ hhi
  rw [seed_bytes, address_toBytes addressType hl ht hk hc hh, e0, e1, e2, e3]
  simp only [List.map_append, List.append_assoc]

end
end LeanVM.Guest.B1.Sig
