/-
  LeanVM.Guest.B1.Main.Basic

  The vocabulary of `main`'s proof: claims and digests as the cells the guest holds them in, and
  the statement's digest from the bytes `statement_digest` hashes.
-/

module

public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Facts.ClaimBytes
public import LeanVM.Guest.B1.Digest.Steps
import LeanVM.Guest.Value.Tower
import LeanXmss.Codec
import Sphincs.Codec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
public import LeanVM.Guest.B1.Sig.Bytes

/-!
# `main`: claims, digests and cells

* `claimBytes_cells`: the 96 bytes of a signature claim decoded from six cells
  (`Sig.xmssClaimOf`, `Sig.sphincsClaimOf`) are the cells' bytes, limbs `0` and `1` each, when each
  value's tail cell holds only its last two bytes (`TailCanon`) (`claimBytes_xmssClaimOf`,
  `claimBytes_sphincsClaimOf`);
* `digestBytes_ofCells`, `digestOfCells_scalars`: a digest held in two
  canonical cells;
* `cellAt_eq_memAt`, `readCells_eq_memRun`: `main`'s memory reads are the digest family's.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## Bytes of cells -/

theorem toNat_byteOfBitVec {n : ℕ} (v : BitVec n) (i : ℕ) :
    (UInt8.ofBitVec (v.extractLsb' (8 * i) 8)).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem length_kBytes (a : K) : (K.toBytes a).length = 8 := by simp [K.toBytes, wordBytes]

theorem toNat_kBytes (a : K) (k : ℕ) (hk : k < 8) :
    ((K.toBytes a)[k]'(by rw [length_kBytes]; exact hk)).toNat = kToNat a / 2 ^ (8 * k) % 256 := by
  simp only [K.toBytes, wordBytes, List.getElem_map, List.getElem_range]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [Nat.toUInt64_eq]; simp; omega
  rw [this, Nat.shiftRight_eq_div_pow]
  rfl

/-- Byte `i` of `x * 2 ^ (8 * m) + y`, for `y` below `2 ^ (8 * m)`: `y`'s below `m`, `x`'s from
`m` on. -/
theorem byte_mulAdd {x y : ℕ} (m : ℕ) (hy : y < 2 ^ (8 * m)) (i : ℕ) :
    (x * 2 ^ (8 * m) + y) / 2 ^ (8 * i) % 256 =
      if i < m then y / 2 ^ (8 * i) % 256 else x / 2 ^ (8 * (i - m)) % 256 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show x * 2 ^ (8 * (i + k + 1)) + y = y + x * 2 ^ (8 * k) * 256 * 2 ^ (8 * i) by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h)
    rw [Nat.add_sub_cancel_left, Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_comm (x * _), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hy,
      Nat.zero_add]

theorem toNat_littleEndianBytes {n : ℕ} (v : BitVec (8 * n)) (i : ℕ)
    (h : i < (HashSig.littleEndianBytes n v).length) :
    (HashSig.littleEndianBytes n v)[i].toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
  exact toNat_byteOfBitVec v i

theorem toNat_cellVal (a : E) :
    (Sig.cellVal a).toNat = kToNat (a.limb 1) * 2 ^ (8 * 8) + kToNat (a.limb 0) := by
  simp only [Sig.cellVal, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (a.limb 0).toBitVec.isLt, Nat.shiftLeft_eq]
  rfl

/-- The bytes of a cell are its 128-bit value's (`Sig.cellVal`). -/
theorem bytes16_cellVal (a : E) : HashSig.littleEndianBytes 16 (Sig.cellVal a) = cellBytes a := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes])
  intro i h1 h2
  apply UInt8.toNat_inj.mp
  rw [toNat_littleEndianBytes, toNat_cellVal, byte_mulAdd 8 (kToNat_lt _)]
  simp only [cellBytes]
  by_cases h8 : i < 8
  · rw [List.getElem_append_left (by rw [length_kBytes]; exact h8), toNat_kBytes _ _ h8,
      ite_eq_left h8]
  · have hi : i < 16 := by simpa [HashSig.littleEndianBytes] using h1
    rw [List.getElem_append_right (by rw [length_kBytes]; omega)]
    simp only [length_kBytes]
    rw [toNat_kBytes _ _ (by omega), ite_eq_right h8]

theorem bytes32_cellPairVal (c d : E) :
    HashSig.littleEndianBytes 32 (Sig.cellPairVal c d) = cellBytes c ++ cellBytes d := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes])
  intro i h1 h2
  apply UInt8.toNat_inj.mp
  have hv : (Sig.cellPairVal c d).toNat =
      (Sig.cellVal d).toNat * 2 ^ (8 * 16) + (Sig.cellVal c).toNat := by
    rw [Sig.cellPairVal, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (Sig.cellVal c).isLt, Nat.shiftLeft_eq]
  have hl : ∀ a : E, (cellBytes a).length = 16 := fun a => by simp [cellBytes, length_kBytes]
  rw [toNat_littleEndianBytes, hv, byte_mulAdd 16 (Sig.cellVal c).isLt]
  by_cases h16 : i < 16
  · rw [List.getElem_append_left (by rw [hl]; exact h16),
      List.getElem_of_eq (bytes16_cellVal c).symm, toNat_littleEndianBytes, ite_eq_left h16]
  · have hi : i < 32 := by simpa [HashSig.littleEndianBytes] using h1
    rw [List.getElem_append_right (by rw [hl]; omega)]
    simp only [hl]
    rw [List.getElem_of_eq (bytes16_cellVal d).symm, toNat_littleEndianBytes, ite_eq_right h16]

/-- A value's tail cell holds its last two bytes and zeros (`value_cells`). -/
def TailCanon (t : E) : Prop := Sig.cellNat t < 2 ^ 16

theorem leBytes_zero (k : ℕ) : Sig.leBytes 0 k = List.replicate k 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Sig.getElem_leBytes]

/-- **An 18-byte value's cell bytes** (`valueCellBytes`) are its two cells' bytes, its tail
canonical. -/
theorem valueCellBytes_valueOf (lo t : E) (h : TailCanon t) :
    valueCellBytes (Sig.valueOf lo t) = cellBytes lo ++ cellBytes t := by
  have hlo := Sig.cellNat_lt lo
  have hm : Sig.cellNat t % 2 ^ 16 = Sig.cellNat t := Nat.mod_eq_of_lt h
  have hs := Sig.leBytes_add_mul (Sig.cellNat lo) (Sig.cellNat t) 16 2 (by norm_num at hlo ⊢; omega)
  rw [show (16 : ℕ) + 2 = 18 from rfl] at hs
  have ht : cellBytes t = Sig.leBytes (Sig.cellNat t) 2 ++ List.replicate 14 0 := by
    rw [Sig.cellBytes_eq_leBytes, ← Sig.leBytes_append (Sig.cellNat t) 2 14,
      Nat.div_eq_of_lt (by unfold TailCanon at h; norm_num at h ⊢; omega), leBytes_zero]
  rw [valueCellBytes, Sig.bytesLE_eq, Sig.toNat_valueOf, hm, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num,
    hs, Sig.cellBytes_eq_leBytes, ht, List.append_assoc]

/-- A value's cells (`Sig.valueCellsOf`) hold it. -/
theorem valueOf_valueCellsOf (v : BitVec 144) :
    Sig.valueOf (Sig.valueCellsOf v).1 (Sig.valueCellsOf v).2 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sig.toNat_valueOf, Sig.valueCellsOf, Sig.cellNat_cellOf128, BitVec.extractLsb'_toNat,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have hv := v.isLt
  norm_num at hv ⊢
  omega

/-- A value's tail cell (`Sig.valueCellsOf`) is canonical. -/
theorem tailCanon_valueCellsOf (v : BitVec 144) : TailCanon (Sig.valueCellsOf v).2 := by
  unfold TailCanon Sig.valueCellsOf
  rw [Sig.cellNat_cellOf128, BitVec.toNat_setWidth]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (v.extractLsb' 128 16).isLt

/-- A tail cell equal to its value's canonical one (`Sig.ClaimTailsAt`, `Sig.XmssOut`) is
canonical. -/
theorem tailCanon_of_eq {a b : E} (h : b = (Sig.valueCellsOf (Sig.valueOf a b)).2) : TailCanon b :=
  (congrArg TailCanon h).mpr (tailCanon_valueCellsOf _)

/-- **A claim's 96 bytes are its six cells' bytes**, its values' tails canonical. -/
theorem claimBytes_cells (a b c d e f : E) (hb : TailCanon b) (hd : TailCanon d) :
    claimBytesOf (Sig.valueOf a b) (Sig.valueOf c d) (Sig.cellPairVal e f) =
      cellsBytes [a, b, c, d, e, f] := by
  rw [claimBytesOf, valueCellBytes_valueOf a b hb, valueCellBytes_valueOf c d hd,
    bytes32_cellPairVal]
  simp [cellsBytes, List.append_assoc]

/-- **The leanXMSS claim of six cells hashes as the cells' bytes**, its tails canonical. -/
theorem claimBytes_xmssClaimOf (p0 p1 r0 r1 m0 m1 : E) (hp : TailCanon p1) (hr : TailCanon r1) :
    claimBytes xmssClaimValues (Sig.xmssClaimOf p0 p1 r0 r1 m0 m1) =
      cellsBytes [p0, p1, r0, r1, m0, m1] := by
  rw [claimBytes_xmss, ← claimBytes_cells p0 p1 r0 r1 m0 m1 hp hr]
  simp only [Sig.xmssClaimOf, LeanXmss.PublicKeyFields.toPublicKey_fields,
    HashSig.Message.value_ofValue]

/-- **The leanSPHINCS claim of six cells hashes as the cells' bytes**, its tails canonical. -/
theorem claimBytes_sphincsClaimOf (s0 s1 r0 r1 m0 m1 : E) (hs : TailCanon s1) (hr : TailCanon r1) :
    claimBytes sphincsClaimValues (Sig.sphincsClaimOf s0 s1 r0 r1 m0 m1) =
      cellsBytes [s0, s1, r0, r1, m0, m1] := by
  rw [claimBytes_sphincs, ← claimBytes_cells s0 s1 r0 r1 m0 m1 hs hr]
  simp only [Sig.sphincsClaimOf, Sphincs.PublicKeyFields.toPublicKey_fields,
    HashSig.Message.value_ofValue]

/-! ## Digests in cells -/

theorem digestBytes_ofCells (a b : E) : digestBytes (digestOfCells a b) = cellsBytes [a, b] := by
  simp [digestBytes, digestOfCells, cellsBytes, cellBytes, K.toBytes, List.append_assoc]

theorem digestOfCells_scalars (d : Digest256) :
    digestOfCells (digestHalves d).1 (digestHalves d).2 = d := by
  apply Vector.ext
  intro i hi
  simp only [digestOfCells, digestHalves]
  interval_cases i <;> simp

theorem digestBytes_eq_cells (d : Digest256) :
    digestBytes d = cellsBytes [(digestHalves d).1, (digestHalves d).2] := by
  conv_lhs => rw [← digestOfCells_scalars d]
  exact digestBytes_ofCells _ _

theorem digestScalars_inj {d d' : Digest256} (h : digestHalves d = digestHalves d') : d = d' := by
  rw [← digestOfCells_scalars d, ← digestOfCells_scalars d', h]

theorem digestCells_inj {d d' : Digest256} (h : digestCells d = digestCells d') : d = d' := by
  simp only [digestCells, List.cons.injEq, and_true] at h
  exact digestScalars_inj (Prod.ext h.1 h.2)

/-! ## Memory reads -/

theorem cellAt_eq_memAt : cellAt = memAt := rfl

theorem readCells_eq_memRun : readCells = memRun := rfl

/-! ## The claim lists -/

/-- The claims of `6n` cells, by a decoder of six cells whose bytes are the slot's (`hb`, for
each slot of the list). -/
theorem flatMap_slots {α : Type} (f : E → E → E → E → E → E → α) (bytes : α → List UInt8) :
    ∀ (cells : List E) (n : ℕ), cells.length = 6 * n →
      (∀ s < n, bytes (f (cells.getD (6 * s) 0) (cells.getD (6 * s + 1) 0) (cells.getD (6 * s + 2) 0)
        (cells.getD (6 * s + 3) 0) (cells.getD (6 * s + 4) 0) (cells.getD (6 * s + 5) 0)) =
          cellsBytes ((cells.drop (6 * s)).take 6)) →
      ((List.range n).map fun s => f (cells.getD (6 * s) 0) (cells.getD (6 * s + 1) 0)
        (cells.getD (6 * s + 2) 0) (cells.getD (6 * s + 3) 0) (cells.getD (6 * s + 4) 0)
        (cells.getD (6 * s + 5) 0)).flatMap bytes = cellsBytes cells := by
  intro cells n
  induction n generalizing cells with
  | zero => intro h _; simp_all
  | succ n ih =>
    intro h hb
    obtain ⟨a, b, c, d, e, g, rest, rfl⟩ : ∃ a b c d e g rest, cells = a :: b :: c :: d :: e :: g :: rest := by
      match cells, h with
      | a :: b :: c :: d :: e :: g :: rest, _ => exact ⟨a, b, c, d, e, g, rest, rfl⟩
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, List.map_map]
    have h0 := hb 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, List.drop_zero,
      List.take_succ_cons, List.take_zero] at h0
    rw [h0]
    have hrest : rest.length = 6 * n := by simp at h; omega
    have := ih rest hrest fun s hs => by
      have := hb (s + 1) (by omega)
      simpa [show 6 * (s + 1) = 6 * s + 6 by ring, Nat.add_assoc] using this
    rw [show (cellsBytes (a :: b :: c :: d :: e :: g :: rest)) =
      cellsBytes [a, b, c, d, e, g] ++ cellsBytes rest by simp [cellsBytes]]
    congr 1

end
end LeanVM.Guest.B1.Main
