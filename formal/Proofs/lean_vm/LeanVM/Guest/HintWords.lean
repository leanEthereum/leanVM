/-
  LeanVM.Guest.HintWords

  The words that the honest prover hints for bytes (`E.ofBytes`), limb by limb.
-/

module

public import Spec.Guest.Prover
public import LeanVM.Core.Value.KeccakWords
import LeanVM.Core.Value.KeccakLayout
import LeanVM.Facts.Lanes

/-!
# The words of the guest's hints

The statement hints every run of bytes as the word `E.ofBytes` makes of it. The proofs read such a word as a cell of
sixteen bytes (`cellOfBytes`), a number in the low limb (`lowBytesWord`) or a value of twenty bytes
(`Core.Value.Keccak.valueWord`): which one it is depends on its length alone.
-/

namespace LeanVM.Guest.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak (valueWord leLane_nil)

@[expose] public section

/-- Sixteen bytes as a cell, limb `0` the first eight, limb `1` the next eight, limb `2` zero. -/
def cellOfBytes (b : List UInt8) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane b 0)) (K.ofLane (littleEndianLane b 1)) 0

/-- Up to eight bytes, little-endian, in a cell's low limb. -/
def lowBytesWord (b : List UInt8) : E := ofK (K.ofLane (littleEndianLane b 0))

/-- A lane past the bytes is zero. -/
private theorem littleEndianLane_past {b : List UInt8} {i : ℕ} (h : b.length ≤ 8 * i) : littleEndianLane b i = 0 := by
  rw [littleEndianLane_eq_drop, List.drop_eq_nil_of_le h]
  exact leLane_nil 0

theorem ofBytes_cell {b : List UInt8} (h : b.length ≤ 16) : E.ofBytes b = cellOfBytes b := by
  simp only [E.ofBytes, cellOfBytes, littleEndianLane_past (b := b) (i := 2) h]
  rfl

theorem ofBytes_take_sixteen (b : List UInt8) : E.ofBytes (b.take 16) = cellOfBytes b := by
  have h : ∀ i < 2, littleEndianLane (b.take 16) i = littleEndianLane b i := fun i hi ↦
    Core.Value.Keccak.littleEndianLane_congr fun k hk ↦ by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [ite_eq_left (by omega)]
  rw [ofBytes_cell (by simp), cellOfBytes, h 0 (by decide), h 1 (by decide), cellOfBytes]

theorem ofBytes_low {b : List UInt8} (h : b.length ≤ 8) : E.ofBytes b = lowBytesWord b := by
  simp only [E.ofBytes, lowBytesWord, littleEndianLane_past (b := b) (i := 1) (by omega),
    littleEndianLane_past (b := b) (i := 2) (by omega)]
  rfl

theorem ofBytes_value {b : List UInt8} (h : b.length ≤ 20) : E.ofBytes b = valueWord b := by
  rw [valueWord, wordOfBytes, List.take_of_length_le h, List.drop_zero]

theorem map_ofBytes_value {bs : List (List UInt8)} (h : ∀ b ∈ bs, b.length ≤ 20) :
    bs.map E.ofBytes = bs.map valueWord :=
  List.map_congr_left fun b hb ↦ ofBytes_value (h b hb)

theorem map_ofBytes_chunks (n : ℕ) (x : List UInt8) :
    (HashSig.chunks n HashSig.valueBytes x).map E.ofBytes = (HashSig.chunks n HashSig.valueBytes x).map valueWord :=
  map_ofBytes_value fun b hb ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    simp [HashSig.valueBytes]

/-- `cellsOfBytes`, cell by cell. -/
theorem cellsOfBytes_eq (b : List UInt8) :
    cellsOfBytes b = (List.range (b.length / 16)).map fun i ↦ cellOfBytes (b.drop (16 * i)) := by
  rw [cellsOfBytes, HashSig.chunks, List.map_map]
  exact List.map_congr_left fun i _ ↦ ofBytes_take_sixteen _

/-- A cell of `cellsOfBytes` has a zero top limb. -/
theorem cellsOfBytes_top (b : List UInt8) : ∀ x ∈ cellsOfBytes b, x.limb 2 = 0 := fun x hx ↦ by
  rw [cellsOfBytes_eq] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rfl

theorem randomizerHint_eq {r : List UInt8} (h : r.length ≤ 20) :
    randomizerHint r = [cellOfBytes (r.take 16), lowBytesWord (r.drop 16)] := by
  rw [randomizerHint, ofBytes_cell (by simp), ofBytes_low (by simp; omega)]

theorem addressWord_low (w2 w3 : ℕ) :
    addressWord w2 w3 = lowBytesWord (HashSig.bigEndian 4 w2 ++ HashSig.bigEndian 4 w3) :=
  ofBytes_low (by simp [HashSig.bigEndian])

theorem treeWord_low (v : ℕ) : treeWord v = lowBytesWord (0 :: HashSig.bigEndian 4 v) :=
  ofBytes_low (by simp [HashSig.bigEndian])

theorem claimHint_low {root : List UInt8} (h : root.length ≤ 20) (P message : List UInt8) :
    claimHint root P message = (HashSig.chunks 5 4 P).map lowBytesWord ++
      [lowBytesWord (root.drop 16), lowBytesWord (root.take 8), lowBytesWord ((root.drop 8).take 8)] ++
      (HashSig.chunks 5 8 message).map lowBytesWord := by
  have hc : ∀ (n size : ℕ) (x : List UInt8), size ≤ 8 → ∀ b ∈ HashSig.chunks n size x,
    E.ofBytes b = lowBytesWord b := by
    intro n size x hs b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact ofBytes_low (by simp; omega)
  rw [claimHint, List.map_append, List.map_append, List.map_congr_left (hc 5 4 P (by decide)),
    List.map_congr_left (hc 5 8 message (by decide))]
  simp only [List.map_cons, List.map_nil]
  rw [ofBytes_low (b := root.drop 16) (by simp; omega), ofBytes_low (b := root.take 8) (by simp),
    ofBytes_low (b := (root.drop 8).take 8) (by simp)]

end

end LeanVM.Guest.Prover
