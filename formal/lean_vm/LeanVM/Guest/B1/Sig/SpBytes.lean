/-
  LeanVM.Guest.B1.Sig.SpBytes

  leanSPHINCS's hash inputs as the guest's cells hold them, against the statement's addressed
  hashes: the bytes of cells as one number, and `F` of one 18-byte value.
-/

module

public import LeanVM.Guest.B1.Sig.SpAddress
public import LeanVM.Guest.B1.Sig.SpShared
import LeanVM.Guest.WithHashBridge

/-!
# Cells against the statement's hash inputs

* `cellsNat cs`: the number whose little-endian bytes the cells `cs` hold (`cellsBytes_eq`);
* `hashV_eq_addressedHash`: the truncated hash of cells whose first `len` bytes are
  `PK.seed ‖ ADRS ‖ M` is the statement's `addressedHash` over Keccak-f[1600];
* `spSeedLo`, `spC1`, `spC2`: `PK.seed ‖ ADRS`'s first 48 bytes as the guest's cells
  (`addressedPrefix_bytes`);
* `hashV_f`: `F` of an 18-byte value `v`, the payload's first cell opening with the address's last
  two bytes (`spAdrsHiBytes`), then `v` at byte `2`: the cells' 68 bytes are
  `PK.seed ‖ ADRS ‖ v`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Cells as a number -/

/-- The number whose little-endian bytes the cells hold, the first cell lowest. -/
def cellsNat : List E → ℕ
  | [] => 0
  | c :: cs => cellNat c + 2 ^ 128 * cellsNat cs

/-- **The bytes of cells are those of their number.** -/
theorem cellsBytes_eq : ∀ cs : List E, cellsBytes cs = leBytes (cellsNat cs) (16 * cs.length)
  | [] => by simp [cellsBytes, leBytes]
  | c :: cs => by
    rw [cellsBytes, List.flatMap_cons, ← cellsBytes, cellsBytes_eq cs, cellBytes_eq_leBytes,
      cellsNat, List.length_cons, show 16 * (cs.length + 1) = 16 + 16 * cs.length by ring,
      show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num, leBytes_add_mul _ _ _ _ (by
        have := cellNat_lt c; norm_num at this ⊢; omega)]

theorem take_leBytes (n : ℕ) {k j : ℕ} (h : j ≤ k) : (leBytes n k).take j = leBytes n j := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp [getElem_leBytes]

/-- **The first `len ≤ 16 m` bytes of `m` cells** are those of their number. -/
theorem take_cellsBytes (cs : List E) {len : ℕ} (h : len ≤ 16 * cs.length) :
    (cellsBytes cs).take len = leBytes (cellsNat cs) len := by
  rw [cellsBytes_eq, take_leBytes _ h]

/-- **The truncated hash of cells holding `PK.seed ‖ ADRS ‖ M`** is the statement's addressed
hash. -/
theorem hashV_eq_addressedHash {cs : List E} {len : ℕ} {seed : BitVec 144}
    {adrs : Sphincs.Address} {payload : List UInt8}
    (h : (cellsBytes cs).take len = HashSig.littleEndianBytes 18 seed ++ adrs.toBytes ++ payload) :
    hashV cs len = (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed adrs payload).toNat := by
  show _ = (Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600
    (Sphincs.addressedHashInput seed adrs payload))).toNat
  rw [keccakHash_keccakF1600, hashV, h]
  rfl

/-! ## `PK.seed ‖ ADRS` in cells -/

/-- `PK.seed`'s first 16 bytes, cell `0`. -/
def spSeedLo (seed : BitVec 144) : E := eOfNat128 (seed.toNat % 2 ^ 128)

/-- Cell `1`: `PK.seed`'s last two bytes, the layer and the tree's high byte. -/
def spC1 (seed : BitVec 144) (layer tree : ℕ) : E :=
  eOfNat128 (seed.toNat / 2 ^ 128 + 2 ^ 16 * ofLE (spAdrsLoBytes layer tree))

/-- Cell `2`: the tree's low bytes, the type, the key pair, the chain or height. -/
def spC2 (tree type keyPair chainOrHeight : ℕ) : E :=
  eOfNat128 (ofLE (spAdrsMidBytes tree type keyPair chainOrHeight))

private theorem ofLE_lt {bs : List ℕ} (h : ∀ b ∈ bs, b < 256) : ofLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [ofLE]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [ofLE, List.length_cons, pow_succ]
    nlinarith

theorem spC1_lt (seed : BitVec 144) (layer tree : ℕ) (hl : layer < 256) :
    seed.toNat / 2 ^ 128 + 2 ^ 16 * ofLE (spAdrsLoBytes layer tree) < 2 ^ 128 := by
  have hs : seed.toNat / 2 ^ 128 < 2 ^ 16 := by have := seed.isLt; omega
  have h := ofLE_lt (bs := spAdrsLoBytes layer tree) (by
    simp only [spAdrsLoBytes, List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [show (spAdrsLoBytes layer tree).length = 14 from rfl] at h
  norm_num at h ⊢
  omega

theorem spC2_lt (tree type keyPair chainOrHeight : ℕ) (ht : type < 256) (hc : chainOrHeight < 256) :
    ofLE (spAdrsMidBytes tree type keyPair chainOrHeight) < 2 ^ 128 := by
  have h := ofLE_lt (bs := spAdrsMidBytes tree type keyPair chainOrHeight) (by
    simp only [spAdrsMidBytes, List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [show (spAdrsMidBytes tree type keyPair chainOrHeight).length = 16 from rfl] at h
  norm_num at h ⊢
  exact h

/-- **`F` of an 18-byte value**: the cells `PK.seed`'s first, `spC1`, `spC2`, then the payload's
cell of the address's last two bytes and `v`'s first 14, and the cell of `v`'s last four bytes:
their first 68 bytes are `PK.seed ‖ ADRS ‖ v`, so their truncated hash is the statement's
addressed hash of `v`. -/
theorem hashV_f (seed : BitVec 144) {layer tree keyPair chainOrHeight hashOrTreeIndex v : ℕ}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : chainOrHeight < 256) (hh : hashOrTreeIndex < 2 ^ 16)
    (hv : v < 2 ^ 144) :
    hashV [spSeedLo seed, spC1 seed layer tree, spC2 tree addressType.word keyPair chainOrHeight,
        eOfNat128 (ofLE (spAdrsHiBytes hashOrTreeIndex) + 2 ^ 16 * (v % 2 ^ 112)),
        eOfNat128 (v / 2 ^ 112)] 68 =
      (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress layer tree addressType keyPair chainOrHeight hashOrTreeIndex)
        (HashSig.littleEndianBytes 18 (BitVec.ofNat 144 v))).toNat := by
  have hty : addressType.word < 256 := by cases addressType <;> decide
  have hhi : ofLE (spAdrsHiBytes hashOrTreeIndex) < 2 ^ 16 := by
    have := ofLE_lt (bs := spAdrsHiBytes hashOrTreeIndex) (by
      simp only [spAdrsHiBytes, List.mem_cons, List.not_mem_nil, or_false]; omega)
    simpa [spAdrsHiBytes] using this
  have h3 : ofLE (spAdrsHiBytes hashOrTreeIndex) + 2 ^ 16 * (v % 2 ^ 112) < 2 ^ 128 := by
    have := Nat.mod_lt v (show 2 ^ 112 > 0 by positivity); omega
  have h4 : v / 2 ^ 112 < 2 ^ 128 := by omega
  refine hashV_eq_addressedHash ?_
  rw [addressedPrefix_bytes seed addressType hl ht hk hc hh,
    take_cellsBytes _ (by simp), bytesLE_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  simp only [cellsNat, spSeedLo, spC1, spC2, cellNat_eOfNat128 (Nat.mod_lt _ (show 2 ^ 128 > 0 by positivity)),
    cellNat_eOfNat128 (spC1_lt seed layer tree hl), cellNat_eOfNat128 (spC2_lt tree _ keyPair _ hty hc),
    cellNat_eOfNat128 h3, cellNat_eOfNat128 h4, mul_zero, add_zero]
  have last : leBytes (ofLE (spAdrsHiBytes hashOrTreeIndex) + 2 ^ 16 * (v % 2 ^ 112) +
      2 ^ 128 * (v / 2 ^ 112)) 20 = leBytes (ofLE (spAdrsHiBytes hashOrTreeIndex)) 2 ++ leBytes v 18 := by
    have e : ofLE (spAdrsHiBytes hashOrTreeIndex) + 2 ^ 16 * (v % 2 ^ 112) + 2 ^ 128 * (v / 2 ^ 112) =
        ofLE (spAdrsHiBytes hashOrTreeIndex) + 256 ^ 2 * v := by
      rw [show (256 : ℕ) ^ 2 = 2 ^ 16 by norm_num]
      conv_rhs => rw [← Nat.mod_add_div v (2 ^ 112)]
      ring
    rw [e, show (20 : ℕ) = 2 + 18 by norm_num, leBytes_add_mul _ _ _ _ (by norm_num; omega)]
  have h1 := spC1_lt seed layer tree hl
  have h2 := spC2_lt tree _ keyPair _ hty hc
  rw [show (68 : ℕ) = 16 + (16 + (16 + 20)) by norm_num, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num,
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num at h1 ⊢; omega),
    leBytes_add_mul _ _ _ _ (by norm_num at h2 ⊢; omega), ← show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num,
    last]
  simp only [List.append_assoc]

end
end LeanVM.Guest.B1.Sig
