/-
  Aggregation.Guest.B1.Da.BlobChk

  `da_verify_blob`'s body and `da_verify_blob_loop0`'s, checked by kernel evaluation.
-/

module

public import Aggregation.Guest.B1.Da.BlobDefs
public import Aggregation.Guest.B1.Common.Find
import Aggregation.Guest.B1.Digest.Lists
public import Aggregation.Guest.Data.NameStrings

namespace LeanVM.Guest.B1.Da

open LeanVM.Guest.Core LeanVM.Guest.B1.Digest

@[expose] public section

theorem blob_ok : blobOk fn% «da_verify_blob» = true := by decide +kernel

theorem c_ok : cOk (coreProgram.getD idx% «da_verify_blob_loop0» default) = true := by decide +kernel

theorem find_da_verify_blob :
    coreProgram.find? fn_idx% «da_verify_blob» = some fn% «da_verify_blob» :=
  coreProgram_find?_at (j := idx% «da_verify_blob») rfl

theorem c_idx : coreProgram.find? fn_idx% «da_verify_blob_loop0» = some (coreProgram.getD idx% «da_verify_blob_loop0» default) :=
  find_of_idx

theorem find_c : coreProgram.find? fn_idx% «da_verify_blob_loop0» =
    some (coreProgram.getD idx% «da_verify_blob_loop0» default) :=
  c_idx

end
end LeanVM.Guest.B1.Da
