module

public import Guest.CoreIds
public import Guest.Data.NameStrings

/-!
# The functions the decoder reads frames of, numbered

The decoder reads the witness off the frames of the functions that checked it, through a frame
map keyed by the function's index (`FrameMap`, `Functions/Main/FramesP.lean`), one past its position in
`coreProgram` (`main` is `1`), the index `certOf` and the replayed frame map's entry table
(`Located/ReplayFast.lean`) use. Its readers, compiled to the cost machine, read a frame map
keyed by index too (`NFrames`), but through `canonIndex`: `j` on the indices, `main`'s off them.

* the readers, their compiled forms (`Guest/Cost/Decoder/`) and their prices (`Guest/Cost/Price/Decoder/`) name
  a function by its stable name, `fn_idx% s` (`Guest/CoreRef.lean`), which elaborates to its index
  as a numeral, never by the number itself; `canon_*` (`main`'s callees whose witness is read,
  `da_verify`'s callees) say `canonIndex` keeps them, and `openStackedIdx m` names
  `open_stacked`'s specializations; the `opening_queries` specializations and their loop helpers
  are the table `osCallsTab`'s (`Fast/WhirTablesCheck.lean`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest.Core Common.Parameters

@[expose] public section

/-- A frame map keyed by the functions' indices. -/
abbrev NFrames : Type := ℕ → List E → List E → Val

/-- Whether `j` is a function's index. -/
def isFunctionIndex (j : ℕ) : Bool := 1 ≤ j && j ≤ core_count%

/-- The index a frame map keyed by index reads for `j`: `j` itself, `main`'s off the indices. -/
def canonIndex (j : ℕ) : ℕ := if isFunctionIndex j then j else 1

/-! ## The functions the readers name -/

theorem canon_verify_sub : canonIndex (fn_idx% verify_sub) = fn_idx% verify_sub := by decide +kernel
theorem canon_xmss : canonIndex (fn_idx% main_loop2) = fn_idx% main_loop2 := by decide +kernel
theorem canon_sp_wots : canonIndex (fn_idx% sp_wots) = fn_idx% sp_wots := by decide +kernel
theorem canon_verify_sig_lean_sphincs :
    canonIndex (fn_idx% verify_sig_lean_sphincs) = fn_idx% verify_sig_lean_sphincs := by
  decide +kernel
theorem canon_da_verify : canonIndex (fn_idx% da_verify) = fn_idx% da_verify := by decide +kernel
theorem canon_da_verify_blob : canonIndex (fn_idx% da_verify_blob) = fn_idx% da_verify_blob := by
  decide +kernel
theorem canon_da_verify_loop0 : canonIndex (fn_idx% da_verify_loop0) = fn_idx% da_verify_loop0 := by
  decide +kernel
theorem canon_da_verify_cell : canonIndex (fn_idx% da_verify_cell) = fn_idx% da_verify_cell := by
  decide +kernel
theorem canon_aggregate_claims :
    canonIndex (fn_idx% aggregate_claims) = fn_idx% aggregate_claims := by
  decide +kernel
theorem canon_da_blob_loop :
    canonIndex (fn_idx% da_verify_blob_loop0) = fn_idx% da_verify_blob_loop0 := by
  decide +kernel

/-- `open_stacked__L{m}` is function `fn_idx% open_stacked__L0 + m`. -/
def openStackedIdx (m : ℕ) : ℕ := fn_idx% open_stacked__L0 + m

end
end LeanVM.Guest.Fast
