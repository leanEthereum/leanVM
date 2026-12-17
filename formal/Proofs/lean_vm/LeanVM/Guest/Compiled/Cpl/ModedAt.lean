/-
  LeanVM.Guest.Compiled.Cpl.ModedAt

  The checks the checked back end adds to the per-function completeness test (modedness, the
  loop shape, the jump tables' slots), entry by entry, in the forms the kernel evaluates.
-/

module

public import LeanVM.Guest.Compiled.Cpl.Eval.Split
public import LeanVM.Compiler.Kernel.Moded
public import LeanVM.Compiler.LoopCheck
public import LeanVM.Guest.Deployed.Data
public import LeanVM.Compiler.KernelLit

/-!
# The checked back end's checks, entry by entry

`compileChecked` (`Compiler/CompileChecked.lean`) checks, besides the per-function conditions
`cplOkAt` decides, that every placement is moded (`modedB`), of the loop shape (`loopFnB`,
`loopB`) and reads its jump tables within the slots (`tablesB`). `mOkWith i pf` is these checks of
entry `i` placed as `pf`, in their kernel forms (`modedBK`, `tablesBK`, equal to the checks by
`modedBK_eq`, `tablesBK_eq`); `mOkAt i` runs the placement; `MOkAll` says they pass for every
entry, which the kernel decides by runs of entries and, for the largest functions, by parts
(`Guest/Compiled/K/M*`, `lake exe guest-kernel`). `mOkWith_spec`: what they give.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

/-- The guest's jump tables have `Deployed.Data.jtSlots` slots. -/
kernel_rfl slotsG_size_jt : slotsG.size = Deployed.Data.jtSlots

@[expose] public section

/-- **The checked back end's checks** of entry `i` placed as `pf`, in their kernel forms. -/
noncomputable def mOkWith (i : ℕ) (pf : Placed) : Bool :=
  modedBK (guestTraced.getD i default) pf &&
    Complete.loopFnB loopsG (guestTraced.getD i default) &&
    Complete.loopB loopsG (guestTraced.getD i default) pf &&
    tablesBK slotsG.toList Deployed.Data.jtSlots pf.fn.body

/-- **The checked back end's checks of entry `i`**, its placement run. -/
noncomputable def mOkAt (i : ℕ) : Bool :=
  match placedAt i with
  | some pf => mOkWith i pf
  | none => false

/-- **The checked back end's checks pass for every entry** of the guest. -/
def MOkAll : Prop := ∀ i < core_count%, mOkAt i = true

/-- **The checks pass for every entry**, from the runs. -/
theorem mOkAll_of (h : (List.range' 0 core_count%).all mOkAt = true) : MOkAll := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)

theorem mOkAt_of {i : ℕ} {pf : Placed} (hp : placedAt i = some pf) (h : mOkWith i pf = true) :
    mOkAt i = true := by
  unfold mOkAt
  rw [hp]
  exact h

theorem mOkWith_of_at {i : ℕ} {pf : Placed} (hp : placedAt i = some pf) (h : mOkAt i = true) :
    mOkWith i pf = true := by
  unfold mOkAt at h
  rw [hp] at h
  exact h

/-- The checks from their parts. -/
theorem mOkWith_of {i : ℕ} {pf : Placed} (hm : modedBK (guestTraced.getD i default) pf = true)
    (hf : Complete.loopFnB loopsG (guestTraced.getD i default) = true)
    (hl : Complete.loopB loopsG (guestTraced.getD i default) pf = true)
    (ht : tablesBK slotsG.toList Deployed.Data.jtSlots pf.fn.body = true) : mOkWith i pf = true := by
  unfold mOkWith
  rw [hm, hf, hl, ht]
  rfl

/-- **What the checks say**: the checked back end's checks of entry `i` placed as `pf`. -/
theorem mOkWith_spec {i : ℕ} {pf : Placed} (h : mOkWith i pf = true) :
    modedB (guestTraced.getD i default) pf = true ∧
      Complete.loopFnB loopsG (guestTraced.getD i default) = true ∧
      Complete.loopB loopsG (guestTraced.getD i default) pf = true ∧
      tablesB slotsG pf.fn.body = true := by
  unfold mOkWith at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm, hf⟩, hl⟩, ht⟩ := h
  rw [modedBK_eq] at hm
  rw [← slotsG_size_jt, tablesBK_eq] at ht
  exact ⟨hm, hf, hl, ht⟩

end
end LeanVM.Guest.Compiled.Cpl
