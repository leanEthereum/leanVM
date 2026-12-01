/-
  LeanVM.Guest.ExecHeapCheck

  Every function of the guest's core IR passes `chkX`: its heap hints' runs are within the memory's
  reach and pinned, and no atom is a `log2Ceil` over heap bits.
-/

module

public import LeanVM.Guest.ExecHeapCheck.Part0
public import LeanVM.Guest.ExecHeapCheck.Part1
public import LeanVM.Guest.ExecHeapCheck.Part2
public import LeanVM.Guest.ExecHeapCheck.Part3
public import LeanVM.Guest.ExecHeapCheck.Part4
public import LeanVM.Guest.ExecHeapCheck.Part5
public import LeanVM.Guest.ExecHeapCheck.Part6

/-!
# The guest's heap hint runs

`execAll`: the ranges of `ExecHeapCheck/Part*` join into the whole core IR. Read at the atoms
`Compiler.atomsOfL` lists (`Res.blockAll_atoms`): `noHeapLog2_core`, no atom of the guest's core IR is a
`log2Ceil` over heap bits; `heapRuns_core`, every atom passes `heapRunB` at its function's spine.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete LeanVM.Guest.Memory

@[expose] public section

/-- **Every function of the guest passes `chkX`.** -/
theorem execAll : RangeOk chkX 0 coreProgram.length := by
  have h := (((((execRange_0.append (m := 264) execRange_36).append (m := 47) execRange_300).append
    (m := 213) execRange_347).append (m := 220) execRange_560).append (m := 140) execRange_780).append
    (m := core_count% - 920) execRange_920
  rw [coreProgram_length]; exact h

theorem chkX_atoms {fn : Fn} (hfn : fn ∈ coreProgram) :
    ∀ a ∈ atomsOfL fn.body, (!heapLog2 a && heapRunB (Res.spine fn.body) a) = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
  exact Res.blockAll_atoms _ _ (execAll.all hj)

/-- **No atom of the guest's core IR is a `log2Ceil` over heap bits.** -/
theorem noHeapLog2_core : coreProgram.all (fun fn ↦ (atomsOfL fn.body).all fun a ↦ !heapLog2 a) = true :=
  List.all_eq_true.mpr fun _ hfn ↦ List.all_eq_true.mpr fun a ha ↦ by
    have h := chkX_atoms hfn a ha
    simp only [Bool.and_eq_true] at h
    exact h.1

/-- **Every heap hint of the guest's core IR passes `heapRunB`** at its function's spine. -/
theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (atomsOfL fn.body).all (heapRunB (Res.spine fn.body))) = true :=
  List.all_eq_true.mpr fun _ hfn ↦ List.all_eq_true.mpr fun a ha ↦ by
    have h := chkX_atoms hfn a ha
    simp only [Bool.and_eq_true] at h
    exact h.2

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
