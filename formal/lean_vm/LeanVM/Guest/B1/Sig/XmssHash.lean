/-
  LeanVM.Guest.B1.Sig.XmssHash

  `verify_lean_xmss`'s hashes of cells as leanXMSS's tweakable hashes: a chain step, a parent, the
  message digest and the one-time leaf.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSat
public import LeanVM.Guest.B1.Sig.LxScheme
public import LeanVM.Guest.B1.Sig.SpPayload
import Common.Codec

/-!
# The check's hashes are the scheme's

Every hash input of the check is `P`'s first cell, an address cell, then a payload of windows from
byte `2` of the third cell. When `P`'s tail cell is canonical (its number below `2^16`) and the
address cell's number is the tail's plus the address's fields from byte `2`
(`2^16 · tweakNat f`), the cells' bytes are `P ‖ A ‖ payload` (`lx_hashV_th`):

* `lxStep_eq`: a chain step, the value's 18 bytes;
* `lxPair_eq`: a parent, the two children's;
* `lxMsgH_eq`: the message digest, the message's 32 bytes then the randomizer's 18;
* `lxLeafV_eq`: the one-time leaf, the 72 chain ends'.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification

@[expose] public section

private theorem pow_lt_of_lt {S a b : ℕ} (h : S < 2 ^ a) (hab : a ≤ b) : S < 2 ^ b :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hab)

/-- A window's cell's number. -/
theorem cellNat_wcell' (k v j : ℕ) : cellNat (wcell k v j) = v * 2 ^ (16 * k) / 2 ^ (128 * j) % 2 ^ 128 :=
  eToNat_eOfNat128 _

/-- **A hash of `P`, an address and a payload**: its cells' first `34 + n` bytes are the scheme's
input when `P`'s tail cell is canonical and the address cell holds its tail and the address. -/
theorem lx_hashV_th {plo ptail at_ : E} {rest : List E} (f : TweakFields) {pl n : ℕ}
    (htail : cellNat ptail < 2 ^ 16) (hat : cellNat at_ = cellNat ptail + 2 ^ 16 * tweakNat f)
    (hrest : cellsNat rest = 2 ^ 16 * pl) (hlen : 34 + n ≤ 16 * (rest.length + 2)) :
    hashV (plo :: at_ :: rest) (34 + n) =
      (th (m := Id) keccakF1600 (valueOf plo ptail) f (leBytes pl n)).toNat := by
  refine (th_hashV (valueOf plo ptail) f ?_ (by simp only [List.length_cons]; omega)).symm
  rw [toNat_valueOf, Nat.mod_eq_of_lt htail]
  simp only [cellsNat, hat, hrest]
  rw [show (2 : ℕ) ^ 144 = 2 ^ 128 * 2 ^ 16 by rw [← pow_add],
    show (2 : ℕ) ^ 272 = 2 ^ 128 * (2 ^ 128 * 2 ^ 16) by rw [← pow_add, ← pow_add]]
  generalize (2 : ℕ) ^ 128 = A
  generalize (2 : ℕ) ^ 16 = B
  ring

/-- Two windows of disjoint bits added: the first cell of `v`'s window at byte `2 k` past its
value, below `2^(16 k + 16)`, and the next value's window at byte `2 k'`, `k' ≥ k + 1`, which is a
multiple of `2^(16 k')`. -/
private theorem cellNat_add_disjoint {a b : E} {s : ℕ} (ha : cellNat a < 2 ^ s)
    (hb : 2 ^ s ∣ cellNat b) : cellNat (a + b) = cellNat a + cellNat b := by
  rw [cellNat_add]
  obtain ⟨q, hq⟩ := hb
  rw [hq, Nat.xor_comm, two_pow_mul_xor ha]
  ring

private theorem wcell1_lt {k v : ℕ} (hk : k < 8) (hv : v < 2 ^ 144) :
    cellNat (wcell k v 1) < 2 ^ (16 * k + 16) := by
  rw [cellNat_wcell', Nat.mod_eq_of_lt]
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show 16 * k + 16 + 128 * 1 = 144 + 16 * k by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hv (by positivity)
  · calc v * 2 ^ (16 * k) / 2 ^ (128 * 1) < 2 ^ (16 * k + 16) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
            show 16 * k + 16 + 128 * 1 = 144 + 16 * k by ring, pow_add]
          exact Nat.mul_lt_mul_of_pos_right hv (by positivity)
      _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem dvd_wcell0 {k : ℕ} (hk : k ≤ 8) (v : ℕ) : 2 ^ (16 * k) ∣ cellNat (wcell k v 0) := by
  rw [cellNat_wcell', Nat.mul_zero, pow_zero, Nat.div_one]
  exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (by omega))).mpr (dvd_mul_left _ _)

private theorem cellsNat_pair {k : ℕ} (hk : k < 8) {v : ℕ} (hv : v < 2 ^ 144) :
    cellsNat [wcell k v 0, wcell k v 1] = v * 2 ^ (16 * k) := by
  simp only [cellsNat, Nat.mul_zero, Nat.add_zero]
  exact cellNat_wcell hk hv

/-- **A chain step** is the scheme's tweakable hash of the value's 18 bytes. -/
theorem lxStep_eq {plo ptail at_ : E} (f : TweakFields) {v : ℕ} (hv : v < 2 ^ 144)
    (htail : cellNat ptail < 2 ^ 16) (hat : cellNat at_ = cellNat ptail + 2 ^ 16 * tweakNat f) :
    lxStep plo at_ v = (th (m := Id) keccakF1600 (valueOf plo ptail) f (leBytes v 18)).toNat := by
  show hashV (plo :: at_ :: [wcell 1 v 0, wcell 1 v 1]) (34 + 18) = _
  exact lx_hashV_th f htail hat (by rw [cellsNat_pair (by norm_num) hv]; ring) (by simp)

/-- The cell of `L`'s window at byte `2` ending and `R`'s at byte `4` starting, as numbers: the sum. -/
private theorem cellNat_join {L R : ℕ} (hL : L < 2 ^ 144) :
    cellNat (wcell 1 L 1 + wcell 2 R 0) = cellNat (wcell 1 L 1) + cellNat (wcell 2 R 0) :=
  cellNat_add_disjoint (s := 32) (wcell1_lt (by norm_num) hL) (dvd_wcell0 (by norm_num) R)

/-- A parent's input cells, as a list of five. -/
private theorem lxPair_cells (plo at_ : E) (L R : ℕ) :
    lxPair plo at_ L R =
      hashV (plo :: at_ :: [wcell 1 L 0, wcell 1 L 1 + wcell 2 R 0, wcell 2 R 1]) (34 + 36) := by
  rw [lxPair, lxPairCells, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append]

/-- Two values' windows at bytes `2` and `4` laid end to end, as numbers. -/
private theorem pair_arith {a0 a1 b0 b1 L R A B : ℕ} (e1 : a0 + A * a1 = L * B)
    (e2 : b0 + A * b1 = R * (B * B)) : a0 + A * (a1 + b0 + A * b1) = B * (L + A * B * R) :=
  calc a0 + A * (a1 + b0 + A * b1) = (a0 + A * a1) + A * (b0 + A * b1) := by ring
    _ = L * B + A * (R * (B * B)) := by rw [e1, e2]
    _ = B * (L + A * B * R) := by ring

/-- The payload cells of a parent hold its children from byte `2`. -/
private theorem cellsNat_pairCells {L R : ℕ} (hL : L < 2 ^ 144) (hR : R < 2 ^ 144) :
    cellsNat [wcell 1 L 0, wcell 1 L 1 + wcell 2 R 0, wcell 2 R 1] = 2 ^ 16 * (L + 2 ^ 144 * R) := by
  have e1 : cellNat (wcell 1 L 0) + 2 ^ 128 * cellNat (wcell 1 L 1) = L * 2 ^ 16 :=
    cellNat_wcell (k := 1) (by norm_num) hL
  have e2 : cellNat (wcell 2 R 0) + 2 ^ 128 * cellNat (wcell 2 R 1) = R * (2 ^ 16 * 2 ^ 16) := by
    rw [cellNat_wcell (k := 2) (by norm_num) hR, ← pow_add]
  -- `cellsNat` unfolded by its equations: the kernel's check of a `simp` unfolding recurses too deep
  rw [cellsNat, cellsNat, cellsNat, cellsNat, Nat.mul_zero, Nat.add_zero, cellNat_join hL,
    show (2 : ℕ) ^ 144 = 2 ^ 128 * 2 ^ 16 by rw [← pow_add]]
  exact pair_arith e1 e2

/-- **A parent** is the scheme's tweakable hash of its children's 36 bytes. -/
theorem lxPair_eq {plo ptail at_ : E} (f : TweakFields) {L R : ℕ} (hL : L < 2 ^ 144)
    (hR : R < 2 ^ 144) (htail : cellNat ptail < 2 ^ 16)
    (hat : cellNat at_ = cellNat ptail + 2 ^ 16 * tweakNat f) :
    lxPair plo at_ L R =
      (th (m := Id) keccakF1600 (valueOf plo ptail) f (leBytes (L + 2 ^ 144 * R) 36)).toNat := by
  rw [lxPair_cells]
  exact lx_hashV_th f htail hat (cellsNat_pairCells hL hR) (by simp)

/-- A cell's window at byte `2`: its second cell is below `2^16`. -/
private theorem wcell1_cell_lt (c : E) : cellNat (wcell 1 (cellNat c) 1) < 2 ^ 16 := by
  rw [cellNat_wcell', Nat.mod_eq_of_lt]
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (cellNat_lt c) (by positivity))
      (by rw [← pow_add])
  · calc cellNat c * 2 ^ (16 * 1) / 2 ^ (128 * 1) < 2 ^ 16 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (cellNat_lt c) (by positivity))
            (by rw [← pow_add])
      _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- **The message digest** is the scheme's, of the message the two cells hold and the randomizer. -/
theorem lxMsgH_eq {plo ptail at_ m0 m1 : E} (key : LeafIndex) {R : ℕ} (hR : R < 2 ^ 144)
    (htail : cellNat ptail < 2 ^ 16)
    (hat : cellNat at_ = cellNat ptail + 2 ^ 16 * tweakNat (hashDomainFields (.message key))) :
    lxMsgH plo at_ (cellNat m0) (cellNat m1) R =
      (messageDigest (m := Id) keccakF1600 (valueOf plo ptail) key
        (Message.ofValue (cellPairVal m0 m1)) (BitVec.ofNat digestBits R)).toNat := by
  have hpay : (Message.ofValue (cellPairVal m0 m1)).bytes.toList ++
      littleEndianBytes 18 (BitVec.ofNat digestBits R : Randomizer) =
      leBytes (cellNat m0 + 2 ^ 128 * cellNat m1 + 2 ^ 256 * R) 50 := by
    rw [messagePayload_leBytes, Message.ofValue_bytes, bytesLE_eq, leNat_leBytes]
    congr 2
    · rw [Nat.mod_eq_of_lt (lt_of_lt_of_eq (BitVec.isLt _) (by norm_num)), cellPairVal,
        BitVec.toNat_append, toNat_cellVal, toNat_cellVal, Nat.shiftLeft_eq, mul_comm,
        two_pow_mul_or (cellNat_lt m0)]
      ring
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hR)]
  unfold messageDigest
  rw [tweakableHash_eq, hpay]
  show hashV (plo :: at_ :: [wcell 1 (cellNat m0) 0, wcell 1 (cellNat m0) 1 + wcell 1 (cellNat m1) 0,
    wcell 1 (cellNat m1) 1 + wcell 1 R 0, wcell 1 R 1]) (34 + 50) = _
  refine lx_hashV_th _ htail hat ?_ (by simp)
  have j1 := cellNat_add_disjoint (s := 16) (wcell1_cell_lt m0) (dvd_wcell0 (k := 1) (by norm_num) (cellNat m1))
  have j2 := cellNat_add_disjoint (s := 16) (wcell1_cell_lt m1) (dvd_wcell0 (k := 1) (by norm_num) R)
  have e0 := cellNat_wcell (k := 1) (by norm_num) (lt_trans (cellNat_lt m0) (by norm_num))
  have e1 := cellNat_wcell (k := 1) (by norm_num) (lt_trans (cellNat_lt m1) (by norm_num))
  have e2 := cellNat_wcell (k := 1) (by norm_num) hR
  simp only [cellsNat, j1, j2, Nat.mul_zero, Nat.add_zero]
  generalize cellNat (wcell 1 (cellNat m0) 0) = a0, cellNat (wcell 1 (cellNat m0) 1) = a1,
    cellNat (wcell 1 (cellNat m1) 0) = b0, cellNat (wcell 1 (cellNat m1) 1) = b1,
    cellNat (wcell 1 R 0) = c0, cellNat (wcell 1 R 1) = c1 at e0 e1 e2 ⊢
  rw [show (16 * 1 : ℕ) = 16 from rfl] at e0 e1 e2
  rw [show (2 : ℕ) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add]]
  generalize cellNat m0 = M0, cellNat m1 = M1 at e0 e1 ⊢
  generalize (2 : ℕ) ^ 128 = A at *
  generalize (2 : ℕ) ^ 16 = B at *
  calc a0 + A * (a1 + b0 + A * (b1 + c0 + A * c1)) =
        (a0 + A * a1) + A * (b0 + A * b1) + A * A * (c0 + A * c1) := by ring
    _ = M0 * B + A * (M1 * B) + A * A * (R * B) := by rw [e0, e1, e2]
    _ = B * (M0 + A * M1 + A * A * R) := by ring

/-- **The one-time leaf** is the scheme's `leafHash` of the chain ends. -/
theorem lxLeafV_eq {plo ptail at_ : E} (key : LeafIndex) (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144)
    (htail : cellNat ptail < 2 ^ 16)
    (hat : cellNat at_ = cellNat ptail + 2 ^ 16 * tweakNat (hashDomainFields (.leaf key))) :
    lxLeafV plo at_ w =
      (leafHash (m := Id) keccakF1600 (valueOf plo ptail) key
        fun i => (BitVec.ofNat digestBits (w i) : Digest)).toNat := by
  set S := ∑ i ∈ Finset.range 72, spPart w i
  have hS : S = 2 ^ 16 * ∑ i ∈ Finset.range 72, w i * 2 ^ (144 * i) := by
    simp only [S, spPart, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
  have hSlt : S < 2 ^ (128 * 82) := pow_lt_of_lt (sum_spPart_xor w hw 72).1 (by norm_num)
  have hpay : cellsNat ((List.range 82).map (valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) 72)) = S := by
    rw [List.map_congr_left fun r hr => valueCellE_eq w hw (by norm_num) (by
      have := List.mem_range.mp hr; omega)]
    exact cellsNat_shifts S 82 hSlt
  have hsum : ∑ i : ChainIndex, (BitVec.ofNat digestBits (w i) : Digest).toNat * 2 ^ (144 * i.val) =
      ∑ i ∈ Finset.range chainCount, w i * 2 ^ (144 * i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => w i * 2 ^ (144 * i)) chainCount]
    exact Finset.sum_congr rfl fun i _ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hw i)]
  have hd : digestsPayload (fun i : ChainIndex => (BitVec.ofNat digestBits (w i) : Digest)) =
      leBytes (∑ i ∈ Finset.range 72, w i * 2 ^ (144 * i)) (18 * 72) := by
    rw [digestsPayload_leBytes, hsum]
    rfl
  unfold leafHash
  rw [tweakableHash_eq, hd, lxLeafV, lxLeafCells, lxLeafLen,
    show 1330 = 34 + 18 * 72 from rfl]
  exact lx_hashV_th _ htail hat (by rw [hpay, hS]) (by simp)

end
end LeanVM.Guest.B1.Sig
