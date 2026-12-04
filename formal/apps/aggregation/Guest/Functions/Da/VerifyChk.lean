/-
  Guest.Functions.Da.VerifyChk

  `da_verify`'s body, its loops and `da_pad`'s, checked by kernel evaluation.
-/

module

public import Guest.Functions.Da.VerifyDefs
public import Guest.Functions.Common.Find
import Guest.Functions.Digest.Lists
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Functions.Da

open LeanVM.Guest.Core LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem dv_ok : dvOk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ws_ok : wsOk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem b_ok : bOk (coreProgram.getD idx% «da_verify_loop0» default) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem padL_ok : padLOk (coreProgram.getD idx% «da_pad_loop0» default) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dpad_ok : dpadOk fn% «da_pad» = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dv_loops_idx :
    coreProgram.find? fn_idx% «da_verify_loop0» = some (coreProgram.getD idx% «da_verify_loop0» default) ∧
      coreProgram.find? fn_idx% «da_pad_loop0» = some (coreProgram.getD idx% «da_pad_loop0» default) :=
  ⟨find_of_idx, find_of_idx⟩

theorem find_da_weights : coreProgram.find? fn_idx% «da_weights» = some fn% «da_weights» :=
  coreProgram_find?_at (j := idx% «da_weights») rfl

theorem find_da_pad : coreProgram.find? fn_idx% «da_pad» = some fn% «da_pad» :=
  coreProgram_find?_at (j := idx% «da_pad») rfl

end
end LeanVM.Guest.Functions.Da
