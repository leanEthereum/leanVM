/-
  LeanVM.Arithmetization.Soundness.KeccakRow

  A bound `KECCAK` row is a step: the `KECCAK` it names executes from its registers.
-/

module

public import LeanVM.Arithmetization.Tables.Keccak
import LeanVM.Core.KeccakStep
import LeanVM.Core.Value.KeccakWords

@[expose] public section

/-!
# A bound `KECCAK` row is a step

`executeWith_keccak_of_row`: a row bound to the image under the flags `f` (`KeccakBindings`)
executes the `KECCAK` its columns name from its registers to the fall-through. The words it reads
form its lanes (`keccakInput_eq_some_iff_stateWord`), and the words it writes are the instruction's of its output.
Nothing depends on another row.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- **A bound `KECCAK` row is a step**: the `KECCAK` its columns name executes from its registers to
the fall-through. -/
theorem executeWith_keccak_of_row {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} (hb : KeccakBindings mem r f) :
    executeWith mem.read ⟨r.pc, r.fp⟩ (.keccak r.om r.o9 r.oout f) =
      some (Registers.next ⟨r.pc, r.fp⟩) :=
  executeWith_keccak_iff.mpr ⟨fun c ↦ stateWord f.input r.lanes c, r.lanes, hb.cells,
    Core.Value.Keccak.keccakInput_eq_some_iff_stateWord.mpr fun _ ↦ rfl, hb.writes, rfl⟩

end LeanVM.Arithmetization

end
