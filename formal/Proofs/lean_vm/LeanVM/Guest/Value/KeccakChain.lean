/-
  LeanVM.Guest.Value.KeccakChain

  A `KECCAK` atom of the core semantics in a layout of `16`-byte cells as the absorption of a block or a duplex step,
  and its output words as a state's cells or a digest's: the step from `KeccakHolds` to the sponge models.
-/

module

public import LeanVM.Core.Vc
public import LeanVM.Core.Value.KeccakSponge
public import LeanVM.Core.Value.KeccakDuplex

/-!
# `KECCAK` atoms as sponge steps

A `KECCAK` atom holds (`KeccakHolds`, `Core.lean`) when its output words are those its write mode writes of
Keccak-f[1600] of its input (`KeccakWrites`), in the even or the odd layout the state its thirteen cells hold
(`KeccakHolds.out_plain`). With its cells a state's plus a block's nine, a block is `absorbBlock` of that state
(`KeccakHolds.out_block`, and back, `KeccakHolds.of_block`), the zero state's for a fresh block over the zero capacity;
with its rate cells a sponge's waiting scalars and its cells `8..12` a state's, the duplex step is the sponge's
`duplex` (`KeccakHolds.out_duplex`). Its output words are the state's thirteen cells (`KeccakWrites.cell_all`) or begin
with the digest's two (`KeccakWrites.first`, `KeccakWrites.second`). A chain of them feeds `chain_absorb`
(`KeccakSponge.lean`) one block at a time. In any layout the relation is `keccakHolds_block` (`Core/Vc.lean`).
-/

namespace LeanVM.Core

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {ins outs : List E} {flags : KeccakFlags} {O : KeccakState} {odd : Bool}

/-- **A block of cells**: its output words are those of Keccak-f[1600] of the state its thirteen cells hold. -/
theorem KeccakHolds.out_plain (h : KeccakHolds flags ins outs) (hr : flags.read = cellLayout odd) :
    KeccakWrites flags (keccakF1600 (stateOfCells (cellsOf ins) odd)) outs :=
  ((keccakHolds_cells hr).mp h).2

/-- **A block absorbs its cells into a state**: cells that are those of `S` in the block's layout plus the block's nine
words (the capacity cells `S`'s) write `absorbBlock S` of the block. -/
theorem KeccakHolds.out_block (h : KeccakHolds flags ins outs) (hr : flags.read = cellLayout odd)
    {S : KeccakState} {blk : List E}
    (hI : ∀ c : Fin 13, cellsOf ins c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0) :
    KeccakWrites flags (absorbBlock S (blockBytes odd blk)) outs := by
  have := h.out_plain hr
  rwa [keccak_block hI] at this

/-- **A block that absorbs its cells holds**: `out_block` back. -/
theorem KeccakHolds.of_block (hr : flags.read = cellLayout odd) {S : KeccakState} {blk : List E}
    (hb : ∀ c < 9, (blk.getD c 0).limb 2 = 0)
    (hI : ∀ c : Fin 13, cellsOf ins c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0)
    (hw : KeccakWrites flags (absorbBlock S (blockBytes odd blk)) outs) :
    KeccakHolds flags ins outs := by
  have hI' : ∀ c : Fin 13, cellsOf ins c = stateWord (cellLayout odd) S c +
      if h : c.val < 9 then blockWord odd blk c else 0 := fun c ↦ by rw [hI, stateWord_cells]; rfl
  refine (keccakHolds_words hr).mpr ⟨(stateOfWords_block (blk := fun c ↦ blockWord odd blk c) hI').1.mpr
    (holds_blockWord hb), ?_⟩
  rwa [stateOfWords_cells, keccak_block hI]

/-- **The duplex step is the sponge's `duplex`**: a block in the even layout whose rate cells
`0..7` are the waiting scalars' rate cells and whose cells `8..12` are those of `S`. -/
theorem KeccakHolds.out_duplex (h : KeccakHolds flags ins outs) (hr : flags.read = .even)
    {S : KeccakState} {pending : List (E × Nat)}
    (hrate : ∀ c : Fin 13, c.val < 8 → cellsOf ins c = rateCell pending c)
    (hcap : ∀ c : Fin 13, 8 ≤ c.val → cellsOf ins c = cellsOfState S false c) :
    KeccakWrites flags (keccakF1600 (Compile.duplexInput ⟨S, pending, none⟩)) outs := by
  have := h.out_plain (odd := false) hr
  rwa [stateOfCells_duplex hrate hcap] at this

/-- A state written in a layout of cells is its thirteen cells. -/
theorem KeccakWrites.cell_all (h : KeccakWrites flags O outs) (hw : flags.write = .state (cellOutLayout odd))
    (c : Fin 13) : outs.getD c.val 0 = cellsOfState O odd c := by
  rw [(keccakWrites_state hw).mp h c, layout_cellOutLayout, stateWord_cells]

/-- The first output word of a digest, or of a state in the even layout, is the digest's first cell. -/
theorem KeccakWrites.first (h : KeccakWrites flags O outs) (hw : flags.write = .two ∨ flags.write = .state .even) :
    outs.getD 0 0 = (digestHalves (digestOf O)).1 := by
  rw [digestHalves_digestOf]
  rcases hw with hw | hw
  · have := h 0 (by rw [hw]; exact Nat.zero_lt_two)
    rw [hw] at this
    exact this.trans (wordOfBytes_cell O (c := 0) (by decide))
  · exact h.cell_all (odd := false) hw 0

/-- The second output word of a digest, or of a state in the even layout, is the digest's second cell. -/
theorem KeccakWrites.second (h : KeccakWrites flags O outs) (hw : flags.write = .two ∨ flags.write = .state .even) :
    outs.getD 1 0 = (digestHalves (digestOf O)).2 := by
  rw [digestHalves_digestOf]
  rcases hw with hw | hw
  · have := h 1 (by rw [hw]; exact Nat.one_lt_two)
    rw [hw] at this
    exact this.trans (wordOfBytes_cell O (c := 1) (by decide))
  · exact h.cell_all (odd := false) hw 1

end

end LeanVM.Core
