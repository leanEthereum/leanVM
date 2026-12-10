/-
  LeanVM.Guest.Value.KeccakChain

  A `KECCAK` atom of the core semantics as the absorption of a block or a duplex step, and its
  output cells as a state's or a digest's: the step from `KeccakHolds` to the sponge models.
-/

module

public import LeanVM.Guest.Core
public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Value.KeccakDuplex

/-!
# `KECCAK` atoms as sponge steps

A `KECCAK` atom holds with some hinted value (`KeccakHolds`, `Core.lean`): its output cells hold
Keccak-f[1600] of its input (`KeccakWrites`), which for a plain block (`plainFlags`) is the state
its thirteen read cells hold, `imm` added (`KeccakHolds.out_plain`). With its read cells a state's
cells plus a block's nine (`blockMsg`), a block is `absorbBlock` of that state
(`KeccakHolds.out_block`), the zero state's for a fresh block over the zero capacity; with its
rate cells a sponge's waiting scalars and its cells `8..12` a state's, the duplex step is the
sponge's `duplex` (`KeccakHolds.out_duplex`). Its output cells are the state's thirteen under `st`
(`KeccakWrites.cell`), else the digest's two cells (`KeccakWrites.first`,
`KeccakWrites.second_full`) or a slot's (`KeccakWrites.second_trunc`). A chain of them feeds
`chain_absorb` (`KeccakSponge.lean`) one block at a time.
-/

namespace LeanVM.Guest.Core

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

variable {imm : Nat} {ins outs : List E} {flags : KeccakFlags} {v : Vector UInt8 18}
  {O : KeccakState}

/-- A plain block reads all thirteen of its cells. -/
theorem cellsOf_plain (hf : plainFlags flags = true) : cellsOf flags ins = cells13 ins := by
  simp only [plainFlags, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  funext c
  simp [cellsOf, KeccakFlagBits.unread, hf]

/-- **A plain block's output**: its output cells hold Keccak-f[1600] of the state its read cells
hold, `imm` added. -/
theorem KeccakHolds.out_plain (h : KeccakHolds flags ins outs imm v) (hf : plainFlags flags = true) :
    KeccakWrites flags
      (keccakF1600 (stateOfCells (withImmediate (cells13 ins) (K.ofBits imm)) flags.odd)) outs := by
  obtain ⟨input, hi, hw⟩ := h
  rw [keccakInput_plain hf, cellsOf_plain hf] at hi
  rwa [Option.some.inj hi]

/-- **A block absorbs its cells into a state**: read cells that are the cells of `S` in the block's
layout plus the block's nine cells (the capacity cells `S`'s) write `absorbBlock S` of the block. -/
theorem KeccakHolds.out_block (h : KeccakHolds flags ins outs imm v) (hf : plainFlags flags = true)
    {S : KeccakState} {blk : List E}
    (hI : ∀ c : Fin 13, withImmediate (cells13 ins) (K.ofBits imm) c =
      cellsOfState S flags.odd c + if c.val < 9 then blk.getD c 0 else 0) :
    KeccakWrites flags (absorbBlock S (blockBytes flags.odd blk)) outs := by
  have := h.out_plain hf
  rwa [keccak_block hI] at this

/-- **The duplex step is the sponge's `duplex`**: a plain block in the even layout whose rate cells
`0..7` are the waiting scalars' rate cells and whose cells `8..12` are those of `S`. -/
theorem KeccakHolds.out_duplex (h : KeccakHolds flags ins outs imm v) (hf : plainFlags flags = true)
    (hodd : flags.odd = false) {S : KeccakState} {pending : List (E × Nat)}
    (hrate : ∀ c : Fin 13, c.val < 8 → withImmediate (cells13 ins) (K.ofBits imm) c = rateCell pending c)
    (hcap : ∀ c : Fin 13, 8 ≤ c.val → withImmediate (cells13 ins) (K.ofBits imm) c = cellsOfState S false c) :
    KeccakWrites flags (keccakF1600 (Compile.duplexInput ⟨S, pending, none⟩)) outs := by
  have := h.out_plain hf
  rwa [hodd, stateOfCells_duplex hrate hcap] at this

/-- Under `st` output cell `c` is the output's cell `c` in the layout `outOdd`. -/
theorem KeccakWrites.cell (h : KeccakWrites flags O outs) (hst : flags.st = true) (c : Fin 13) :
    outs.getD c.val 0 = cellsOfState O flags.outOdd c := by
  unfold KeccakWrites at h
  rw [ite_eq_left hst] at h
  exact h c

/-- Under `w0` and neither `st` nor a stream write the first output word is the digest's first
cell. -/
theorem KeccakWrites.first (h : KeccakWrites flags O outs) (hst : flags.st = false)
    (hsw : flags.sw = none) (hw0 : flags.w0 = true) : outs.getD 0 0 = (digestHalves (digestOf O)).1 := by
  unfold KeccakWrites at h
  rw [ite_eq_right (by simp [hst]), hsw] at h
  rw [h.1 hw0, digestHalves_digestOf]

/-- A full second output word is the digest's second cell. -/
theorem KeccakWrites.second_full (h : KeccakWrites flags O outs) (hst : flags.st = false)
    (hsw : flags.sw = none) (hw1 : flags.w1 = true) (htr : flags.trunc = false) :
    outs.getD 1 0 = (digestHalves (digestOf O)).2 := by
  unfold KeccakWrites at h
  rw [ite_eq_right (by simp [hst]), hsw] at h
  rw [h.2 hw1, htr, digestHalves_digestOf]
  rfl

/-- A truncated second output word is lane `2`'s low `16` bits: with the first, the first `18`
bytes of the output in a slot. -/
theorem KeccakWrites.second_trunc (h : KeccakWrites flags O outs) (hst : flags.st = false)
    (hsw : flags.sw = none) (hw1 : flags.w1 = true) (htr : flags.trunc = true) :
    outs.getD 1 0 = ofK (K.ofLane (Keccak.lane O 2 &&& 0xFFFF)) := by
  unfold KeccakWrites at h
  rw [ite_eq_right (by simp [hst]), hsw] at h
  rw [h.2 hw1, htr]
  rfl

end

end LeanVM.Guest.Core
