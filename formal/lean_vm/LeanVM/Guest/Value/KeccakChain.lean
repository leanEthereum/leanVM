/-
  LeanVM.Guest.Value.KeccakChain

  A `KECCAK` atom of the core semantics as the absorption of a block or a duplex step, and its
  output cells as a state's, a digest's or a placed value: the step from `KeccakHolds` to the
  sponge models.
-/

module

public import LeanVM.Guest.Vc
public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Value.KeccakDuplex

/-!
# `KECCAK` atoms as sponge steps

A `KECCAK` atom holds (`KeccakHolds`, `Core.lean`) when its output cells hold Keccak-f[1600] of its
input (`KeccakWrites`), which without `val` is the state its thirteen state cells hold, both slots
reading zero (`KeccakHolds.out_plain`). With its state cells a state's cells plus a block's nine
(`blockMsg`), a block is `absorbBlock` of that state (`KeccakHolds.out_block`, and back,
`KeccakHolds.of_block`), the zero state's for a fresh block over the zero capacity; with its rate
cells a sponge's waiting scalars and its cells `8..12` a state's, the duplex step is the sponge's
`duplex` (`KeccakHolds.out_duplex`). Under `val` the input is the state `valCells` hold
(`KeccakHolds.out_val`). Its output cells are the state's first one, two or thirteen
(`KeccakWrites.cell`), the digest's two cells (`KeccakWrites.first`, `KeccakWrites.second`) or a
placed value (`KeccakWrites.placed`). A chain of them feeds `chain_absorb` (`KeccakSponge.lean`) one
block at a time.
-/

namespace LeanVM.Guest.Core

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

variable {ins outs : List E} {flags : KeccakFlags} {O : KeccakState}

/-- **A block without `val`**: its output cells hold Keccak-f[1600] of the state its thirteen
state cells hold. -/
theorem KeccakHolds.out_plain (h : KeccakHolds flags ins outs) (hv : flags.val = false) :
    KeccakWrites flags (keccakF1600 (stateOfCells (cells13 ins) flags.odd)) outs :=
  ((keccakHolds_noVal hv).mp h).2.2

/-- **A `val` block**: its reads are `ValReads`, and its output cells hold Keccak-f[1600] of the
state `valCells` hold. -/
theorem KeccakHolds.out_val (h : KeccakHolds flags ins outs) (hv : flags.val = true) :
    ValReads (cellsOf ins) ∧
      KeccakWrites flags (keccakF1600 (stateOfCells (valCells (cellsOf ins)) false)) outs :=
  ((keccakHolds_val hv).mp h).2

/-- **A block absorbs its cells into a state**: state cells that are the cells of `S` in the
block's layout plus the block's nine cells (the capacity cells `S`'s) write `absorbBlock S` of the
block. -/
theorem KeccakHolds.out_block (h : KeccakHolds flags ins outs) (hv : flags.val = false)
    {S : KeccakState} {blk : List E}
    (hI : ∀ c : Fin 13, cells13 ins c = cellsOfState S flags.odd c + if c.val < 9 then blk.getD c 0 else 0) :
    KeccakWrites flags (absorbBlock S (blockBytes flags.odd blk)) outs := by
  have := h.out_plain hv
  rwa [keccak_block hI] at this

/-- **A block that absorbs its cells holds**: `out_block` back, both slots reading zero. -/
theorem KeccakHolds.of_block (hv : flags.val = false) (ht : TopsZero (cellsOf ins))
    (hz : ∀ k : Fin 4, ins.getD (13 + k) 0 = 0)
    {S : KeccakState} {blk : List E}
    (hI : ∀ c : Fin 13, cells13 ins c = cellsOfState S flags.odd c + if c.val < 9 then blk.getD c 0 else 0)
    (hw : KeccakWrites flags (absorbBlock S (blockBytes flags.odd blk)) outs) :
    KeccakHolds flags ins outs :=
  (keccakHolds_noVal hv).mpr ⟨ht, hz, by rwa [keccak_block hI]⟩

/-- **The duplex step is the sponge's `duplex`**: a block in the even layout whose rate cells
`0..7` are the waiting scalars' rate cells and whose cells `8..12` are those of `S`. -/
theorem KeccakHolds.out_duplex (h : KeccakHolds flags ins outs) (hv : flags.val = false)
    (hodd : flags.odd = false) {S : KeccakState} {pending : List (E × Nat)}
    (hrate : ∀ c : Fin 13, c.val < 8 → cells13 ins c = rateCell pending c)
    (hcap : ∀ c : Fin 13, 8 ≤ c.val → cells13 ins c = cellsOfState S false c) :
    KeccakWrites flags (keccakF1600 (Compile.duplexInput ⟨S, pending, none⟩)) outs := by
  have := h.out_plain hv
  rwa [hodd, stateOfCells_duplex hrate hcap] at this

/-- Without a placed write, written cell `c` is the output's cell `c` in the layout `outOdd`. -/
theorem KeccakWrites.cell (h : KeccakWrites flags O outs) (hp : flags.place = none) (c : Fin 13)
    (hc : c.val < flags.written) : outs.getD c.val 0 = cellsOfState O flags.outOdd c := by
  unfold KeccakWrites at h
  rw [hp] at h
  exact h c hc

/-- Under `outAll` every cell is written. -/
theorem KeccakWrites.cell_all (h : KeccakWrites flags O outs) (hp : flags.place = none)
    (hall : flags.outAll = true) (c : Fin 13) : outs.getD c.val 0 = cellsOfState O flags.outOdd c :=
  h.cell hp c (by simp [KeccakFlagBits.written, hall])

/-- The first output word, without a placed write, in the even layout, is the digest's first
cell. -/
theorem KeccakWrites.first (h : KeccakWrites flags O outs) (hp : flags.place = none)
    (ho : flags.outOdd = false) : outs.getD 0 0 = (digestHalves (digestOf O)).1 := by
  rw [digestHalves_digestOf, ← ho]
  exact h.cell hp 0 (by simp only [KeccakFlagBits.written]; split <;> (try split) <;> simp)

/-- The second output word, under `outTwo` in the even layout, is the digest's second cell. -/
theorem KeccakWrites.second (h : KeccakWrites flags O outs) (hp : flags.place = none)
    (ho : flags.outOdd = false) (h2 : flags.outTwo = true) :
    outs.getD 1 0 = (digestHalves (digestOf O)).2 := by
  rw [digestHalves_digestOf, ← ho]
  exact h.cell hp 1 (by simp only [KeccakFlagBits.written, h2, ite_true]; split <;> simp)

/-- **A placed write** at byte `2c`: the output's value at byte `2c` of the two cells. -/
theorem KeccakWrites.placed (h : KeccakWrites flags O outs) {c : Fin 8} (hp : flags.place = some c) :
    placedBytes c (outs.getD 0 0) (outs.getD 1 0) = outputValue O :=
  ((keccakWrites_placed hp).mp h).2.2

end

end LeanVM.Guest.Core
