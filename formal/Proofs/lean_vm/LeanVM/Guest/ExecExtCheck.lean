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
functions, one theorem each (`all_core`, `all_past`).
-/

set_option Elab.async false

namespace LeanVM.Guest

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

/-- A function has no `log2Ceil` over heap bits, by the recursor. -/
noncomputable def noHeapLog2Fn (fn : Fn) : Bool := Bridge.blockAll (fun a ↦ !heapLog2 a) fn.body

theorem noHeapLog2_head : (coreProgram.take bigAt).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_big : ((coreProgram.drop bigAt).take 1).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_0 : ((past 0).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_1 : ((past 1).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_2 : ((past 2).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_3 : ((past 3).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_4 : ((past 4).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_5 : ((past 5).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_6 : ((past 6).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_7 : ((past 7).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_8 : ((past 8).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_9 : ((past 9).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_10 : ((past 10).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_11 : ((past 11).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_12 : ((past 12).take 100).all noHeapLog2Fn = true := by decide +kernel

theorem noHeapLog2_rest : (past 13).all noHeapLog2Fn = true := by decide +kernel

/-- **No atom of the guest's core IR is a `log2Ceil` over heap bits.** -/
theorem noHeapLog2_core : coreProgram.all (fun fn ↦ (blockAtoms fn.body).all fun a ↦ !heapLog2 a) = true := by
  have h := all_core noHeapLog2_head noHeapLog2_big <|
    all_past 0 noHeapLog2_0 <| all_past 1 noHeapLog2_1 <| all_past 2 noHeapLog2_2 <| all_past 3 noHeapLog2_3 <|
    all_past 4 noHeapLog2_4 <| all_past 5 noHeapLog2_5 <| all_past 6 noHeapLog2_6 <| all_past 7 noHeapLog2_7 <|
    all_past 8 noHeapLog2_8 <| all_past 9 noHeapLog2_9 <| all_past 10 noHeapLog2_10 <|
    all_past 11 noHeapLog2_11 <| all_past 12 noHeapLog2_12 noHeapLog2_rest
  exact List.all_eq_true.mpr fun fn hfn ↦ (blockAll_atoms _ fn.body).symm.trans (List.all_eq_true.mp h fn hfn)

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.noHeapLog2_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.noHeapLog2_core
