/-
  LeanVM.Guest.ExecExtCheck

  No atom of the guest's core IR is a `log2Ceil` over heap bits, a kernel check over its functions.
-/

module

public import LeanVM.Compiler.Complete.ExecExt
public import LeanVM.Guest.ExecHeapCheckDefs

/-!
# No `log2Ceil` over heap bits

`noHeapLog2_core`, by the recursor's walk of each function's atoms (`Bridge.blockAll`) over ranges of
functions, one theorem each, function 40 (`__loop3_main`, the largest) alone.
-/

set_option Elab.async false

namespace LeanVM.Guest

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

/-- A function has no `log2Ceil` over heap bits, by the recursor. -/
noncomputable def noHeapLog2Fn (fn : Fn) : Bool := Bridge.blockAll (fun a ↦ !heapLog2 a) fn.body

theorem noHeapLog2_0 : ((coreProgram.drop 0).take 40).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_40 : ((coreProgram.drop 40).take 1).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_41 : ((coreProgram.drop 41).take 359).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_400 : (coreProgram.drop 400).all noHeapLog2Fn = true := by decide +kernel

/-- **No atom of the guest's core IR is a `log2Ceil` over heap bits.** -/
theorem noHeapLog2_core : coreProgram.all (fun fn ↦ (blockAtoms fn.body).all fun a ↦ !heapLog2 a) = true := by
  have h := all_range noHeapLog2_0 <| all_range noHeapLog2_40 <| all_range noHeapLog2_41 noHeapLog2_400
  rw [List.drop_zero] at h
  exact List.all_eq_true.mpr fun fn hfn ↦ (blockAll_atoms _ fn.body).symm.trans (List.all_eq_true.mp h fn hfn)

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.noHeapLog2_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.noHeapLog2_core
