/-
  LeanVM.Guest.ExecHeapCheck

  The kernel check that every heap hint of the guest's core IR writes at least one word, within
  `2^20` words of its pointer, through a pointer its function's spine pins or as a witness entry.
-/

module

public import LeanVM.Guest.CoreMode.Fam.Spine
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Compiler.Moded

/-!
# The guest's heap hint runs

`heapRunB sp a`: an atom with a heap destination `(p, off, len)` has `0 < len`, `off + len ≤ 2^20`,
and its pointer pinned by the spine `sp` (`Res.ptrOk`) or is a witness entry. `heapRuns_core`:
every atom of every function of `coreProgram` passes at its function's spine.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Guest.Memory

@[expose] public section

/-- A witness hint. -/
def isWitnessA : Atom → Bool
  | .hint (.witness ..) => true
  | _ => false

/-- **A heap hint's run**: at least one word, within `2^20` words of its pointer, its pointer pinned
by the spine `sp` or the hint a witness entry. -/
noncomputable def heapRunB (sp : List Atom) (a : Atom) : Bool :=
  match atomHeapDest? a with
  | some (p, off, len) => Nat.blt 0 len && Nat.ble (off + len) (2 ^ 20) && (Res.ptrOk sp p || isWitnessA a)
  | none => true

theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (atomsOfL fn.body).all (heapRunB (Res.spine fn.body))) = true := by
  decide +kernel

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
