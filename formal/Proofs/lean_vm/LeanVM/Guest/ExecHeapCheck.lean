/-
  LeanVM.Guest.ExecHeapCheck

  The kernel check that every heap hint of the guest's core IR writes at least one word, within
  `2^20` words of its pointer, no more words than its destination holds, through a pointer its
  function's spine pins or as a witness entry.
-/

module

public import LeanVM.Guest.Bridge.PairDefs
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Compiler.Moded
import Mathlib.Tactic.Ring

/-!
# The guest's heap hint runs

`heapRunB sp a`: an atom with a heap destination `(p, off, len)` has `0 < len`, `off + len ≤ 2^20`,
the words it writes (`heapRunLe`) at most `len`, and its pointer pinned by the spine `sp`
(`Bridge.ptrOk` with no branches) or is a witness entry. `heapRuns_core`: every atom of every function of
`coreProgram` passes at its function's spine.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Guest.Memory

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
    Nat.blt 0 len && Nat.ble (off + len) (2 ^ 20) && heapRunLe a len && (Bridge.ptrOk sp [] p || isWitnessA a)
  | none => true

/-- **A property of every element, by chunks** of `k` elements, `m` of them covering the list. -/
theorem all_chunks {α : Type} (P : α → Bool) (k : ℕ) : ∀ (m : ℕ) (l : List α), l.length ≤ k * m →
    (∀ i < m, ((l.drop (k * i)).take k).all P = true) → l.all P = true
  | 0, l, hl, _ => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    rfl
  | m + 1, l, hl, h => by
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_chunks P k m (l.drop k) (by rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega)
      fun i hi ↦ ?_⟩
    have := h (i + 1) (by omega)
    rwa [List.drop_drop, show k + k * i = k * (i + 1) by ring]

/-- Chunk `i` of the guest's functions (`64` each) passes the heap runs' check, each function's spine evaluated once
(`Exec.listSeq`). -/
noncomputable def heapRunsChunk (i : ℕ) : Bool :=
  ((coreProgram.drop (64 * i)).take 64).all fun fn ↦
    Exec.listSeq (Bridge.spine fn.body) fun sp ↦ (atomsOfL fn.body).all (heapRunB sp)

theorem heapRuns_c0 : heapRunsChunk 0 = true := by decide +kernel

theorem heapRuns_c1 : heapRunsChunk 1 = true := by decide +kernel

theorem heapRuns_c2 : heapRunsChunk 2 = true := by decide +kernel

theorem heapRuns_c3 : heapRunsChunk 3 = true := by decide +kernel

theorem heapRuns_c4 : heapRunsChunk 4 = true := by decide +kernel

theorem heapRuns_c5 : heapRunsChunk 5 = true := by decide +kernel

theorem heapRuns_c6 : heapRunsChunk 6 = true := by decide +kernel

theorem heapRuns_c7 : heapRunsChunk 7 = true := by decide +kernel

theorem heapRuns_c8 : heapRunsChunk 8 = true := by decide +kernel

theorem heapRuns_c9 : heapRunsChunk 9 = true := by decide +kernel

theorem heapRuns_c10 : heapRunsChunk 10 = true := by decide +kernel

theorem heapRuns_c11 : heapRunsChunk 11 = true := by decide +kernel

theorem heapRuns_c12 : heapRunsChunk 12 = true := by decide +kernel

theorem heapRuns_c13 : heapRunsChunk 13 = true := by decide +kernel

theorem heapRuns_c14 : heapRunsChunk 14 = true := by decide +kernel

theorem heapRuns_c15 : heapRunsChunk 15 = true := by decide +kernel

theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (atomsOfL fn.body).all (heapRunB (Bridge.spine fn.body))) = true := by
  have hc : ∀ i < 16, heapRunsChunk i = true := fun i hi ↦
    match i, hi with
    | 0, _ => heapRuns_c0
    | 1, _ => heapRuns_c1
    | 2, _ => heapRuns_c2
    | 3, _ => heapRuns_c3
    | 4, _ => heapRuns_c4
    | 5, _ => heapRuns_c5
    | 6, _ => heapRuns_c6
    | 7, _ => heapRuns_c7
    | 8, _ => heapRuns_c8
    | 9, _ => heapRuns_c9
    | 10, _ => heapRuns_c10
    | 11, _ => heapRuns_c11
    | 12, _ => heapRuns_c12
    | 13, _ => heapRuns_c13
    | 14, _ => heapRuns_c14
    | 15, _ => heapRuns_c15
    | _ + 16, h => absurd h (by omega)
  refine all_chunks _ 64 16 coreProgram (by rw [coreProgram_length]; decide) fun i hi ↦ ?_
  simpa only [heapRunsChunk, Exec.listSeq_eq] using hc i hi

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
