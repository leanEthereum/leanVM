/-
  LeanVM.Guest.ExecHeapCheck

  The kernel check that every heap hint of the guest's core IR writes at least one word, within
  `2^20` words of its pointer, no more words than its destination holds, through a pointer its
  function's spine pins or as a witness entry.
-/

module

public import LeanVM.Guest.CoreMode.Fam.Spine
public import LeanVM.Guest.CoreData
public import LeanVM.Core.Memory.HintsCheck
public import LeanVM.Compiler.Moded

/-!
# The guest's heap hint runs

`heapRunB sp a`: an atom with a heap destination `(p, off, len)` has `0 < len`, `off + len ≤ 2^20`,
the words it writes (`heapRunLe`) at most `len`, and its pointer pinned by the spine `sp`
(`Res.ptrOk`) or is a witness entry. `heapRuns_core`: every atom of every function of
`coreProgram` passes at its function's spine.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- A witness hint. -/
def isWitnessA : Atom → Bool
  | .hint (.witness ..) => true
  | _ => false

/-- The words a hint writes on the heap are at most `len`. -/
def heapRunLe : Atom → ℕ → Bool
  | .hint h, len =>
    match LeanVM.Core.Memory.Hint.heapDest h with
    | some (_, _, n) => Nat.ble n len
    | none => true
  | _, _ => true

/-- **A heap hint's run**: at least one word, within `2^20` words of its pointer, no more words
than its destination holds, its pointer pinned by the spine `sp` or the hint a witness entry. -/
noncomputable def heapRunB (sp : List Atom) (a : Atom) : Bool :=
  match atomHeapDest? a with
  | some (p, off, len) =>
    Nat.blt 0 len && Nat.ble (off + len) (2 ^ 20) && heapRunLe a len && (Res.ptrOk sp p || isWitnessA a)
  | none => true

theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (atomsOfL fn.body).all (heapRunB (Res.spine fn.body))) = true := by
  decide +kernel

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
