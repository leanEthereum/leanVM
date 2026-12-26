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
functions, one theorem each (`range_checks`).
-/

set_option Elab.async false

namespace LeanVM.Guest

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

/-- A function has no `log2Ceil` over heap bits, by the recursor. -/
noncomputable def noHeapLog2Fn (fn : Fn) : Bool := Bridge.blockAll (fun a ↦ !heapLog2 a) fn.body

range_checks noHeapLog2_all : noHeapLog2Fn

/-- **No atom of the guest's core IR is a `log2Ceil` over heap bits.** -/
theorem noHeapLog2_core : coreProgram.all (fun fn ↦ (blockAtoms fn.body).all fun a ↦ !heapLog2 a) = true :=
  List.all_eq_true.mpr fun fn hfn ↦ (blockAll_atoms _ fn.body).symm.trans (List.all_eq_true.mp noHeapLog2_all fn hfn)

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.noHeapLog2_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.noHeapLog2_core
