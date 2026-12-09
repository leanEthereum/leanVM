/-
  LeanVM.Guest.B1.Sig.SphHashes

  `verify_sig_lean_sphincs`'s addressed hashes against the statement's: a tree node's and the
  encoding's input cells.
-/

module

public import LeanVM.Guest.B1.Sig.SpBytes
import LeanVM.Guest.B1.Sig.SpWotsBridge

/-!
# Addressed hashes of payloads

* `hashV_addressed`: cells `PK.seed`'s first, `spC1`, `spC2`, then cells whose number is the
  address's last two bytes and a payload `P` of `k` bytes: their truncated hash of `50 + k` bytes
  is the statement's addressed hash of `P`'s bytes;
* `hashV_node`: a node's input, its children `A` and `B` at bytes `2` and `20` of the payload, its
  index in the address's last two bytes (`nodePayload`);
* `hashV_enc`: the encoding's input, the signed value at byte `2` of the payload and the counter's
  four bytes after it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **An addressed hash of a payload**: the cells past the address's first 48 bytes hold its last
two and the payload's `k` bytes. -/
theorem hashV_addressed (seed : BitVec 144) {layer tree keyPair chainOrHeight idx : ℕ}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : chainOrHeight < 256) (hh : idx < 2 ^ 16) {rest : List E} {k P : ℕ}
    (hlen : k + 2 ≤ 16 * rest.length)
    (hrest : cellsNat rest % 256 ^ (2 + k) = ofLE (spAdrsHiBytes idx) + 2 ^ 16 * (P % 256 ^ k)) :
    hashV (spSeedLo seed :: spC1 seed layer tree :: spC2 tree addressType.word keyPair chainOrHeight ::
        rest) (50 + k) =
      (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress layer tree addressType keyPair chainOrHeight idx) (leBytes P k)).toNat := by
  have hty : addressType.word < 256 := by cases addressType <;> decide
  have h1 := spC1_lt seed layer tree hl
  have h2 := spC2_lt tree _ keyPair _ hty hc
  have hhi : ofLE (spAdrsHiBytes idx) < 256 ^ 2 := by
    rw [ofLE_spAdrsHiBytes]; omega
  refine hashV_eq_addressedHash ?_
  rw [addressedPrefix_bytes seed addressType hl ht hk hc hh, take_cellsBytes _ (by simp; omega)]
  simp only [cellsNat, spSeedLo, spC1, spC2,
    cellNat_eOfNat128 (Nat.mod_lt _ (show 2 ^ 128 > 0 by positivity)),
    cellNat_eOfNat128 h1, cellNat_eOfNat128 h2]
  have hR : leBytes (cellsNat rest) (2 + k) = leBytes (ofLE (spAdrsHiBytes idx)) 2 ++ leBytes P k := by
    rw [← leBytes_mod, hrest, show (2 : ℕ) ^ 16 = 256 ^ 2 by norm_num, leBytes_add_mul _ _ _ _ hhi,
      leBytes_mod]
  rw [show 50 + k = 16 + (16 + (16 + (2 + k))) by ring, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num,
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num at h1 ⊢; omega),
    leBytes_add_mul _ _ _ _ (by norm_num at h2 ⊢; omega), hR]
  simp only [List.append_assoc]

/-- The number of the sum of two cells of numbers: their `xor`, cut to 128 bits. -/
theorem cellNat_add_eOfNat128 (a b : ℕ) :
    cellNat (eOfNat128 a + eOfNat128 b) = (a ^^^ b) % 2 ^ 128 := by
  rw [← eOfNat128_xor, ← eOfNat128_mod, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]

theorem cellNat_wcell (k v j : ℕ) : cellNat (wcell k v j) = v * 2 ^ (16 * k) / 2 ^ (128 * j) % 2 ^ 128 := by
  rw [wcell, ← eOfNat128_mod, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]

/-- `a·2^s ⊕ r = a·2^s + r` below `2^s`, the high part written first. -/
private theorem xor_low {s a r : ℕ} (hr : r < 2 ^ s) : r ^^^ a * 2 ^ s = a * 2 ^ s + r := by
  rw [Nat.xor_comm, mul_comm, two_pow_mul_xor hr]

/-- **A tree node's hash**: its index in the address's last two bytes, its left child `A` at byte
`2` of the payload, its right child `B` after it. -/
theorem hashV_node (seed : BitVec 144) {layer tree keyPair height idx : ℕ}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : height < 256) (hh : idx < 2 ^ 16) {A B : ℕ} (hA : A < 2 ^ 144)
    (hB : B < 2 ^ 144) :
    hashV [spSeedLo seed, spC1 seed layer tree, spC2 tree addressType.word keyPair height,
        eOfNat128 (ofLE (spAdrsHiBytes idx)) + wcell 1 A 0, wcell 1 A 1 + wcell 2 B 0, wcell 2 B 1] 86 =
      (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress layer tree addressType keyPair height idx)
        (Sphincs.nodePayload (BitVec.ofNat 144 A) (BitVec.ofNat 144 B))).toNat := by
  have hhi : ofLE (spAdrsHiBytes idx) < 2 ^ 16 := by rw [ofLE_spAdrsHiBytes]; omega
  have hpay : Sphincs.nodePayload (BitVec.ofNat 144 A) (BitVec.ofNat 144 B) = leBytes (A + 2 ^ 144 * B) 36 := by
    unfold Sphincs.nodePayload
    rw [bytesLE_eq, bytesLE_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB, show (2 : ℕ) ^ 144 = 256 ^ 18 by norm_num,
      show 36 = 18 + 18 from rfl, leBytes_add_mul _ _ _ _ (by norm_num; omega)]
  rw [hpay, show (86 : ℕ) = 50 + 36 from rfl]
  refine hashV_addressed seed addressType hl ht hk hc hh (by simp) ?_
  generalize ofLE (spAdrsHiBytes idx) = hi at hhi
  simp only [cellsNat, wcell, cellNat_add_eOfNat128]
  rw [← eOfNat128_mod, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]
  simp only [Nat.mul_one, pow_zero, Nat.div_one, Nat.mul_zero]
  rw [xor_low (show hi < 2 ^ 16 by omega),
    xor_low (show A * 2 ^ (16 * 1) / 2 ^ 128 < 2 ^ 32 by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega)]
  norm_num
  omega

/-- **A leaf's or a chain step's hash `F`**: the value `v` at byte `2` of the payload, the hash
address or tree index in the address's last two bytes. -/
theorem hashV_leaf (seed : BitVec 144) {layer tree keyPair chainOrHeight idx : ℕ}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : chainOrHeight < 256) (hh : idx < 2 ^ 16) {v : ℕ} (hv : v < 2 ^ 144) :
    hashV [spSeedLo seed, spC1 seed layer tree, spC2 tree addressType.word keyPair chainOrHeight,
        eOfNat128 (ofLE (spAdrsHiBytes idx)) + wcell 1 v 0, wcell 1 v 1] 68 =
      (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress layer tree addressType keyPair chainOrHeight idx) (leBytes v 18)).toNat := by
  have hhi : ofLE (spAdrsHiBytes idx) < 2 ^ 16 := by rw [ofLE_spAdrsHiBytes]; omega
  rw [show (68 : ℕ) = 50 + 18 from rfl]
  refine hashV_addressed seed addressType hl ht hk hc hh (by simp) ?_
  generalize ofLE (spAdrsHiBytes idx) = hi at hhi
  simp only [cellsNat, wcell, cellNat_add_eOfNat128]
  rw [← eOfNat128_mod, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]
  simp only [Nat.mul_one, pow_zero, Nat.div_one, Nat.mul_zero]
  rw [xor_low (show hi < 2 ^ 16 by omega)]
  norm_num
  omega

/-- **The encoding's hash**: the signed value `M` at byte `2` of the payload, then the counter's
four bytes, `ctr`'s little-endian bytes. -/
theorem hashV_enc (seed : BitVec 144) {layer tree keyPair : ℕ} (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) {M ctr : ℕ} (hM : M < 2 ^ 144) :
    hashV [spSeedLo seed, spC1 seed layer tree, spC2 tree Sphincs.AddressType.wotsEncoding.word keyPair 0,
        wcell 1 M 0, wcell 1 M 1 + eOfNat128 (ctr * 2 ^ 32)] 72 =
      (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress layer tree .wotsEncoding keyPair 0 0) (leBytes M 18 ++ leBytes ctr 4)).toNat := by
  have hpay : leBytes M 18 ++ leBytes ctr 4 = leBytes (M + 2 ^ 144 * ctr) 22 := by
    rw [show (2 : ℕ) ^ 144 = 256 ^ 18 by norm_num, show 22 = 18 + 4 from rfl,
      leBytes_add_mul _ _ _ _ (by norm_num; omega)]
  rw [hpay, show (72 : ℕ) = 50 + 22 from rfl]
  refine hashV_addressed seed .wotsEncoding hl ht hk (by decide) (by norm_num) (by simp) ?_
  simp only [cellsNat, wcell, cellNat_add_eOfNat128]
  rw [← eOfNat128_mod, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]
  simp only [Nat.mul_one, pow_zero, Nat.div_one, Nat.mul_zero]
  rw [xor_low (show M * 2 ^ (16 * 1) / 2 ^ 128 < 2 ^ 32 by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega)]
  have : ofLE (spAdrsHiBytes 0) = 0 := by simp [spAdrsHiBytes, ofLE]
  rw [this]
  norm_num
  omega

end
end LeanVM.Guest.B1.Sig
