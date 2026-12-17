/-
  LeanVM.Guest.ExecExtCheck

  No atom of the guest's core IR is a `log2Ceil` over heap bits, a kernel check over its functions.
-/

module

public import LeanVM.Compiler.Complete.ExecExt
public import LeanVM.Guest.CoreData

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

/-- **No atom of the guest's core IR is a `log2Ceil` over heap bits.** -/
theorem noHeapLog2_core : coreProgram.all (fun fn ↦ (atomsOfL fn.body).all fun a ↦ !heapLog2 a) = true := by
  decide +kernel

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.noHeapLog2_core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanVM.Guest.noHeapLog2_core
