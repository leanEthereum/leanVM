module

public import Guest.Fast.FunctionNames
public import Guest.Functions.Da.Verify
import Guest.ValRef
import Guest.Data.ValNames.«da_verify»
public import Guest.Data.NameStrings

/-!
# `da_verify`'s witness reader, its frames numbered

`dvWit σ Vm` (`Functions/Da/Verify.lean`) reads the DA matrix off `da_verify`'s callees' frames (the blob
loop, `fn_idx% «da_verify_blob»`, its cell loop, `fn_idx% «da_verify_cell»`). `dvWitN σ Vn` reads the same
frames, restated for the cost machine; `dvWitN_eq`: at `Vn k = Vm (canonIndex k)` they are equal.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Guest.Core LeanVM.Guest.Functions LeanVM.Guest.Functions.Da
  LeanVM.Protocol.Verifier Common.Parameters
open LeanVM.Guest.Functions.Main

@[expose] public section

/-- Blob `i`'s iteration of the blob loop (`da_verify_loop0`), its valuation (`dvBlobV`). -/
def dvBlobLVN (σ : Val) (Vn : NFrames) (i : ℕ) : Val :=
  Vn (fn_idx% da_verify_loop0) [gen ^ i, σ (.n (val% «da_verify» "n_blob_g")), σ (.n (val% «da_verify» "weights")), σ (.n (val% «da_verify» "roots"))] []

/-- Blob `i`'s valuation (`da_verify_blob`, `blobV`). -/
def dvBlobVN (σ : Val) (Vn : NFrames) (i : ℕ) : Val :=
  Vn (fn_idx% da_verify_blob) [σ (.n 8)] [dvBlobLVN σ Vn i (.n 4), dvBlobLVN σ Vn i (.n 5)]

/-- Cell `h`'s iteration of blob `i`'s cell loop (`da_verify_blob_loop0`, `blobCellV`). -/
def dvCellVN (σ : Val) (Vn : NFrames) (i h : ℕ) : Val :=
  Vn (fn_idx% da_verify_blob_loop0) [gen ^ h, σ (.n 8), dvBlobVN σ Vn i (.n 1)] []

/-- The symbols, padded outside the matrix (`dvSymsP`), the cell check function's. -/
noncomputable def dvSymsPN (σ : Val) (Vn : NFrames) (i h : ℕ) : List E :=
  if i < dvRows σ ∧ h < 128 then
    cellSymsOf (Vn (fn_idx% da_verify_cell) [dvCellVN σ Vn i h (.n 4)]
      [dvCellVN σ Vn i h (.n 5), dvCellVN σ Vn i h (.n 6), dvCellVN σ Vn i h (.n 7)])
  else List.replicate 128 0

/-- **`da_verify`'s witness** (`dvWit`), its frames numbered. -/
noncomputable def dvWitN (σ : Val) (Vn : NFrames) : LeanVM.Da.MatrixWitness :=
  ⟨daRows (dvRows σ) (dvSymsPN σ Vn)⟩

/-- **The readers are equal.** -/
theorem dvWitN_eq (σ : Val) (Vm : FrameMap) :
    dvWitN σ (fun k ↦ Vm (canonIndex k)) = dvWit σ Vm := by
  unfold dvWitN dvWit dvSymsPN dvSymsP dvSyms blobSyms blobCellV blobV dvBlobV dvCellVN dvBlobVN dvBlobLVN
  simp only [canon_da_verify_loop0, canon_da_verify_blob, canon_da_blob_loop, canon_da_verify_cell]

end
end LeanVM.Guest.Fast
