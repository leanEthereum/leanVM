module

public import ProverAsm.Runtime.MerkleSite
public import ProverAsm.Commit.X64.Finish.Nodes
public import ProverAsm.Bus.X64.Kit

/-!
# The site's bytes and slots

The Merkle site's encodings against the contract's: a digest's bytes (`site_digestBytes`), a `usize`'s
(`usizeAt_byte`); a node's site address is its slot of the nodes' buffer (`nodeAddr_eq`), and two nodes'
slots are one only for one node (`slot_inj`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
open ProverAsm.Commit.X64.Finish

@[expose] public section

/-! ## Encodings -/

/-- A lane's byte `j`. -/
theorem lane_byte (w : UInt64) {j : Nat} (hj : j < 8) :
    (w >>> (8 * j).toUInt64).toUInt8 = UInt8.ofNat (w.toNat / 256 ^ j) := by
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : 8 * j < 64), Nat.pow_mul]

/-- Byte `k` of lanes' bytes: byte `k % 8` of lane `k / 8`. -/
theorem lanes_byte : ∀ (l : List UInt64) (k : Nat), k < 8 * l.length →
    (l.flatMap wordBytes)[k]?.getD 0 = (wordBytes (l.getD (k / 8) 0)).getD (k % 8) 0
  | [], k, hk => by simp at hk
  | w :: l, k, hk => by
    rw [List.flatMap_cons]
    by_cases h8 : k < 8
    · rw [List.getElem?_append_left (by simp [wordBytes]; omega)]
      simp [Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by simp [wordBytes]; omega)]
      have := lanes_byte l (k - 8) (by simp at hk; omega)
      simp only [wordBytes, List.length_map, List.length_range] at this ⊢
      rw [this, show k / 8 = (k - 8) / 8 + 1 by omega, show k % 8 = (k - 8) % 8 by omega]
      simp

/-- **The site's digest bytes are the protocol's.** -/
theorem site_digestBytes (v : LeanVM.Protocol.Digest256) {k : Nat} (hk : k < 32) :
    (ProverAsm.Runtime.digestBytes v).getD k 0 = (LeanVM.Protocol.KeccakHash.digestBytes v).getD k 0 := by
  rw [LeanVM.Protocol.KeccakHash.digestBytes]
  conv_rhs => rw [List.getD_eq_getElem?_getD, lanes_byte _ _ (by simp; omega)]
  have h8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [ProverAsm.Runtime.digestBytes, wordBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, List.getElem?_range h8, Option.map_some, Option.getD_some]
  rw [lane_byte _ h8]
  congr 3
  rcases v with ⟨⟨l⟩, hl⟩
  simp [Vector.getD]

/-- A `usize`'s byte `k`. -/
theorem usizeAt_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) {k : Nat} (hk : k < 8) :
    d.get? (a + BitVec.ofNat 64 k) = some (UInt8.ofNat (v / 256 ^ k)) := by
  rw [ProverAsm.Bus.X64.bytes_of_usizeAt h k hk]
  simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

/-! ## Slots -/

/-- A node's site address is its slot of the nodes' buffer. -/
theorem nodeAddr_eq (base : BitVec 64) {N cut j i : Nat} (hcj : cut ≤ j) :
    nodeAddr base N cut j i = off base (32 * (flatStart N j - flatStart N cut + i)) := by
  unfold nodeAddr off flatStart
  have h1 : (2 * N) >>> j ≤ (2 * N) >>> cut := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hcj) (Nat.two_pow_pos _)
  have h2 : (2 * N) >>> cut ≤ 2 * N := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  congr 3
  omega

/-- A level's slots: level `j`'s from `2^(K+1-c) - 2^(K+1-j)`, `2^(K-j)` of them. -/
theorem slot_bounds {K c j i : Nat} (hc : c ≤ j) (hj : j ≤ K) (hi : i < 2 ^ (K - j)) :
    2 ^ (K + 1 - c) - 2 ^ (K + 1 - j) ≤ flatStart (2 ^ K) j - flatStart (2 ^ K) c + i ∧
      flatStart (2 ^ K) j - flatStart (2 ^ K) c + i < 2 ^ (K + 1 - c) - 2 ^ (K - j) := by
  rw [flatStart_sub hc (by omega)]
  have e : 2 ^ (K + 1 - j) = 2 * 2 ^ (K - j) := by
    rw [show K + 1 - j = (K - j) + 1 by omega, Nat.pow_succ]; omega
  have h1 : 2 ^ (K + 1 - j) ≤ 2 ^ (K + 1 - c) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Two nodes' slots are one only for one node.** -/
theorem slot_inj {K c j i j' i' : Nat} (hc : c ≤ j) (hj : j ≤ K) (hi : i < 2 ^ (K - j)) (hc' : c ≤ j')
    (hj' : j' ≤ K) (hi' : i' < 2 ^ (K - j'))
    (he : flatStart (2 ^ K) j - flatStart (2 ^ K) c + i = flatStart (2 ^ K) j' - flatStart (2 ^ K) c + i') :
    j = j' ∧ i = i' := by
  have b := slot_bounds hc hj hi
  have b' := slot_bounds hc' hj' hi'
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
  · have : 2 ^ (K + 1 - j') ≤ 2 ^ (K - j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [flatStart_sub hc (by omega)] at he; omega
  · have : 2 ^ (K + 1 - j) ≤ 2 ^ (K - j') := Nat.pow_le_pow_right (by decide) (by omega)
    omega


end

end ProverAsm.Commit.X64.Absorb
