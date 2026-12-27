/-
  LeanVM.Guest.B1.Main.RawLeanPcsData

  The raw leanPCS statement's honest data, as `main`'s raw leanPCS statement's loop `main_loop5` reads it.
-/

module

public import LeanVM.Core
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import Spec.Guest.Prover
import LeanVM.Guest.ClaimCells

/-!
# The raw leanPCS statement's data

`RawPData nrp P nrx nrs tb sq Lin`: what `main_loop5` needs of its caller's words `Lin`, for `nrp` raw statements after `nrx` raw leanXMSS and `nrs` raw leanSPHINCS signatures. `P` is the leanPCS region's slots, `tb` the leanPCS table's first word, `sq` the exponent table's.

Per raw statement `j < nrp`: its slot below `P`; its statement `st j`, the statement of its claims' bytes, each claim with an accepted opening proof (`wj j`). On every memory holding `Lin`: the five cells at `tb + SLOT_CELLS · slot j` are the statement's, the mark after them is `MARK · g^(nrx + nrs + j)`, and the exponent table is at `sq`. Those words are among `Lin`'s.

`leanPcsStatementCells_length`: a leanPCS statement's cells are `CLAIM_CELLS`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Node (OpenedLeanPcsClaim)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE)

@[expose] public section

/-- A leanPCS statement's cells are five. -/
theorem leanPcsStatementCells_length (st : LeanPcs.Statement) :
    (LeanVM.Guest.Prover.leanPcsStatementCells st).length = claimCells := by
  simp [LeanVM.Guest.Prover.leanPcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes, Node.length_leanPcsStatementBytes]

/-- **The raw leanPCS statement's honest data.** -/
structure RawPData (nrp P nrx nrs tb sq : ℕ) (Lin : Layout) where
  slot : ℕ → ℕ
  st : ℕ → LeanPcs.Statement
  wj : ℕ → List OpenedLeanPcsClaim
  slot_lt : ∀ j < nrp, slot j < P
  statement : ∀ j < nrp, LeanPcs.statement ((wj j).map (·.1)) = some (st j)
  verify : ∀ j < nrp, ∀ o ∈ wj j, LeanPcs.verify o.1 o.2 = true
  mark : ∀ rd, MemL rd Lin → ∀ j < nrp,
    LoadHolds rd (gen ^ (tb + slotCells * slot j)) claimCells (markE * gen ^ (nrx + nrs + j))
  cells : ∀ rd, MemL rd Lin → ∀ j < nrp,
    ReadsAt rd (gen ^ (tb + slotCells * slot j)) (LeanVM.Guest.Prover.leanPcsStatementCells (st j))
  exp : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ sq) expTabAllWords
  regSlot : ∀ j < nrp, ∀ k < slotCells, RegionL Lin (tb + slotCells * slot j + k)
  regExp : ∀ v < expTabAllWords.length, RegionL Lin (sq + v)

end
end LeanVM.Guest.B1.Main
