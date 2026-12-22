/-
  LeanVM.Guest.B1.Da.BlobChk

  `da_verify_blob`'s body and `da_verify_blob_loop0`'s, checked by kernel evaluation.
-/

module

public import LeanVM.Guest.B1.Da.BlobDefs
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Digest.Lists
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.B1.Da

open LeanVM.Guest.Core LeanVM.Guest.B1.Digest

@[expose] public section

theorem blob_ok : blobOk fn% «da_verify_blob» = true := by decide +kernel

theorem c_ok : cOk fn% «da_verify_blob_loop0» = true := by decide +kernel

theorem find_da_verify_blob :
    coreProgram.find? fn_idx% «da_verify_blob» = some fn% «da_verify_blob» :=
  find% «da_verify_blob»

theorem c_idx : coreProgram.find? fn_idx% «da_verify_blob_loop0» = some fn% «da_verify_blob_loop0» :=
  find% «da_verify_blob_loop0»

end
end LeanVM.Guest.B1.Da
