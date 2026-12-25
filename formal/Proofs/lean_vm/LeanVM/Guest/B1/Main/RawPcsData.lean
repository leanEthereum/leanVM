/-
  LeanVM.Guest.B1.Main.RawPcsData

  The raw leanPCS statements' honest data, as `main`'s raw leanPCS statements' loop `main_loop5` reads it.
-/

module

public import LeanVM.Core
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import Spec.Guest.Prover
import LeanVM.Guest.ClaimCells

/-!
# The raw leanPCS statements' data

`RawPData nrp P nrx nrs cv tb op sq Lin`: what `main_loop5` needs of its caller's words `Lin`, for `nrp` raw statements after `nrx` raw leanXMSS and `nrs` raw leanSPHINCS signatures. `P` is the leanPCS region's size, `cv` its first coverage word, `tb` the leanPCS table's first word, `op` the first word of the chain `pcs_opened`, `sq` the exponent table's.

Per raw statement `j < nrp`: its slot below `P`; its statement `st j`, the statement of its claims' bytes, each claim with an accepted opening (`wj j`); the claims of the first `j` statements together, `opened j`. On every memory holding `Lin`: the coverage word at `cv + slot j` is `g^(nrx + nrs + j)`, the five cells at `tb + CLAIM_CELLS · slot j` are the statement's, cell `j` of the chain is `g^(opened j)` for `j ≤ nrp`, and the exponent table is at `sq`. Those words are among `Lin`'s.

`pcsStatementCells_length`: a leanPCS statement's cells are `CLAIM_CELLS`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Digest (claimCells)

@[expose] public section

/-- A leanPCS statement's cells are five. -/
theorem pcsStatementCells_length (st : LeanPcs.Statement) :
    (LeanVM.Guest.Prover.pcsStatementCells st).length = claimCells := by
  simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes, Node.length_pcsStatementBytes]

/-- **The raw leanPCS statements' honest data.** -/
structure RawPData (nrp P nrx nrs cv tb op sq : ℕ) (Lin : Layout) where
  slot : ℕ → ℕ
  st : ℕ → LeanPcs.Statement
  wj : ℕ → List (Bytes × Proof)
  opened : ℕ → ℕ
  slot_lt : ∀ j < nrp, slot j < P
  statement : ∀ j < nrp, LeanPcs.statement ((wj j).map (·.1)) = some (st j)
  verify : ∀ j < nrp, ∀ o ∈ wj j, LeanPcs.verify o.1 o.2 = true
  opened_succ : ∀ j < nrp, opened (j + 1) = opened j + (wj j).length
  cover : ∀ rd, MemL rd Lin → ∀ j < nrp, LoadHolds rd (gen ^ cv) (slot j) (gen ^ (nrx + nrs + j))
  cells : ∀ rd, MemL rd Lin → ∀ j < nrp,
    ReadsAt rd (gen ^ (tb + claimCells * slot j)) (LeanVM.Guest.Prover.pcsStatementCells (st j))
  chain : ∀ rd, MemL rd Lin → ∀ j ≤ nrp, LoadHolds rd (gen ^ op) j (gen ^ opened j)
  exp : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ sq) expTabAllWords
  regCover : ∀ j < nrp, RegionL Lin (cv + slot j)
  regCells : ∀ j < nrp, ∀ k < claimCells, RegionL Lin (tb + claimCells * slot j + k)
  regChain : ∀ j ≤ nrp, RegionL Lin (op + j)
  regExp : ∀ v < expTabAllWords.length, RegionL Lin (sq + v)

end
end LeanVM.Guest.B1.Main
