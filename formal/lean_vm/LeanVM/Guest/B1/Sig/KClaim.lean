/-
  LeanVM.Guest.B1.Sig.KClaim

  A raw claim's row: Keccak-256 of its eight cells, written as two cells.
-/

module

public import LeanVM.Guest.B1.Sig.KBlock
public import Statement.LeanVmGuest
public import LeanVM.Guest.Core
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The claim row

Both schemes' checks start by hashing the claim's eight hinted cells in one plain `KECCAK` in the
even layout, the ninth cell `(0x01 ‖ 0^6 ‖ 0x80, 0)` (`LX_INPUT_PAD`) padding the 128 bytes, and
write the digest's two cells where the claim's pointer names it (`keccakInput_claim`,
`claim_outputs`). With the cells a claim's (`LeanXmssClaim.cells`, `LeanSphincsClaim.cells`), the
written cells are the claim's (`claim_outputs_xmss`, `claim_outputs_sphincs`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-- The claim block's padding cell: `0x01` at its byte `0`, `0x80` at its byte `7`. -/
def claimPad : E := LeanVM.Guest.word (2 ^ 63 + 1) 0

/-- The padded block of `128` bytes: `0x01`, six zeros, `0x80`. -/
theorem padBlock_128 (X : List UInt8) (h : X.length = 128) :
    padBlock X = X ++ [1, 0, 0, 0, 0, 0, 0, 128] := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 136
  · have e := padBlock_getD X (by omega) hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at e
    have hl : (padBlock X).length = 136 := by
      simp [padBlock, rate, h]
    rw [List.getElem?_eq_getElem (by omega)] at e ⊢
    rw [Option.getD_some] at e
    rw [e, h]
    by_cases h1 : j < 128
    · rw [ite_eq_left h1, List.getElem?_append_left (by omega)]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [ite_eq_right h1, List.getElem?_append_right (by omega), h]
      interval_cases j <;> simp
  · rw [List.getElem?_eq_none (by simp [padBlock, rate, h]; omega),
      List.getElem?_eq_none (by simp [h]; omega)]

/-- **The claim row's input**: a plain even block of the eight cells and `claimPad`, its capacity
cells zero, is the cells' 128 bytes, padded, XORed into the zero state. -/
theorem keccakInput_claim {f : KeccakFlags} (hf : plainFlags f = true) (hodd : f.odd = false)
    (cs : List E) (hcs : cs.length = 8) (v : List UInt8) :
    keccakInput f (Core.cells13 (cs ++ [claimPad, 0, 0, 0, 0])) (K.ofBits 0) v =
      some (xorRate zeroState (padBlock (cs.flatMap E.toBytes))) := by
  have hb : cs.flatMap E.toBytes = cellsBytes cs := rfl
  have hl : (cellsBytes cs).length = 128 := by simp [hcs]
  have key : (blockBytes false (cs ++ [claimPad])).take rate = padBlock (cs.flatMap E.toBytes) := by
    rw [hb, padBlock_128 _ hl, blockBytes, ite_eq_right (by decide), cellsBytes_append, List.take_append,
      List.take_of_length_le (by rw [hl]; simp [rate]), hl]
    rfl
  have hI : ∀ c : Fin 13, Core.cells13 (cs ++ [claimPad, 0, 0, 0, 0]) c = (cs ++ [claimPad]).getD c.val 0 := by
    rintro ⟨n, hn⟩
    match cs, hcs with
    | [_, _, _, _, _, _, _, _], _ => interval_cases n <;> rfl
  rw [keccakInput_plain hf, withImmediate_zero, hodd, stateOfCells_fresh hI (by simp [hcs]),
    ← xorRate_take zeroState (blockBytes false (cs ++ [claimPad])), key]

/-- **The claim row's written cells**: the two cells of the eight cells' Keccak-256. -/
theorem claim_outputs (cs : List E) (hcs : cs.length = 8) :
    firstOutputCell (keccakF1600 (xorRate zeroState (padBlock (cs.flatMap E.toBytes)))) =
        (digestHalves (keccak256 (cs.flatMap E.toBytes))).1 ∧
      secondOutputCell false (keccakF1600 (xorRate zeroState (padBlock (cs.flatMap E.toBytes)))) =
        (digestHalves (keccak256 (cs.flatMap E.toBytes))).2 := by
  have hl : (cs.flatMap E.toBytes).length < 136 := by
    rw [show cs.flatMap E.toBytes = cellsBytes cs from rfl, length_cellsBytes, hcs]; decide
  rw [keccak256_one _ hl, digestHalves_digestOf]
  exact ⟨rfl, rfl⟩

/-- A claim's eight cells. -/
theorem length_packedClaimCells (p x : List UInt8) (m : ℕ) : (Node.packedClaimCells p x m).length = 8 :=
  rfl

/-- **A raw leanXMSS claim's row writes its claim's cells.** -/
theorem claim_outputs_xmss (c : Node.LeanXmssClaim) :
    firstOutputCell (keccakF1600 (xorRate zeroState (padBlock (c.cells.flatMap E.toBytes)))) =
        (digestHalves c.toClaim).1 ∧
      secondOutputCell false (keccakF1600 (xorRate zeroState (padBlock (c.cells.flatMap E.toBytes)))) =
        (digestHalves c.toClaim).2 :=
  claim_outputs _ (length_packedClaimCells _ _ _)

/-- **A raw leanSPHINCS claim's row writes its claim's cells.** -/
theorem claim_outputs_sphincs (c : Node.LeanSphincsClaim) :
    firstOutputCell (keccakF1600 (xorRate zeroState (padBlock (c.cells.flatMap E.toBytes)))) =
        (digestHalves c.toClaim).1 ∧
      secondOutputCell false (keccakF1600 (xorRate zeroState (padBlock (c.cells.flatMap E.toBytes)))) =
        (digestHalves c.toClaim).2 :=
  claim_outputs _ (length_packedClaimCells _ _ _)

end
end LeanVM.Guest.B1.Sig
