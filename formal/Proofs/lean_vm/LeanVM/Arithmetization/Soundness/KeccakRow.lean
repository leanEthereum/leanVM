/-
  LeanVM.Arithmetization.Soundness.KeccakRow

  A bound `KECCAK` row is a step: the `KECCAK` it names executes from its registers.
-/

module

public import LeanVM.Arithmetization.Tables.Keccak
import LeanVM.Semantics.Lemmas

@[expose] public section

/-!
# A bound `KECCAK` row is a step

`executeWith_keccak_of_row`: a row bound to the image under the flags `f` (`KeccakBindings`)
executes the `KECCAK` its columns name from its registers to the fall-through. The words it reads
form its lanes (`keccakInput_eq_some_iff`), and the words it writes are the instruction's of its output.
Nothing depends on another row.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- **A bound `KECCAK` row is a step**: the `KECCAK` its columns name executes from its registers to
the fall-through. -/
theorem executeWith_keccak_of_row {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} (hb : KeccakBindings mem r f) :
    executeWith mem.read ⟨r.pc, r.fp⟩ (.keccak r.om.get r.ocap r.oout f) =
      some (Registers.next ⟨r.pc, r.fp⟩) := by
  have hcells : readCells mem.read r.fp (keccakInputCellOffset r.om.get r.ocap) =
      some fun c : Fin 13 ↦ rowCells f.read r.lanes c := (readCells_eq_some_iff _ _ _ _).mpr hb.cells
  have hinput : keccakInput f.read (fun c : Fin 13 ↦ rowCells f.read r.lanes c) = some r.lanes :=
    keccakInput_eq_some_iff.mpr fun _ ↦ rfl
  have hwrites : ∀ k : Fin 13, k.val < (keccakWritten f.write (keccakF1600 r.lanes)).length →
      mem.read (r.fp * (g ^ k.val * r.oout)) =
        some ((keccakWritten f.write (keccakF1600 r.lanes)).getD k.val 0) := fun k hk ↦
    hb.writes k (by simpa [keccakWritten] using hk)
  simp only [executeWith, hcells, hinput, Option.bind_eq_bind, Option.bind_some, guard,
    ite_eq_left hwrites]
  rfl

end LeanVM.Arithmetization

end
