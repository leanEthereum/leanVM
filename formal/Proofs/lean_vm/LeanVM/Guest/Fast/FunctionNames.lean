module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core

/-!
# The functions the decoder reads frames of, numbered

The decoder reads the witness off the frames of the functions that checked it, through a frame
map keyed by the function's index (`FrameMap`, `B1/Main/FramesP.lean`), one past its position in
`coreProgram` (`main` is `1`), the index the decoder's tables and the replayed frame map's entry table
(`Located/ReplayFast.lean`) use. Its readers, compiled to the cost machine, read a frame map
keyed by index too (`NFrames`), but through `canonIndex`: `j` on the indices, `main`'s off them.

* the readers, their compiled forms (`Ram/Decoder/`) and their prices (`Ram/Price/Decoder/`) name
  a function by its stable name, `fn_idx% s` (`Guest/CoreRef.lean`), which elaborates to its index
  as a numeral, never by the number itself; `canon_*` (`main`'s callees whose witness is read,
  `da_verify`'s callees) say `canonIndex` keeps them, and `openStackedIdx m` names
  `open_stacked`'s specializations; the `opening_queries` specializations and their loop helpers
  are the table `osCallsTab`'s (`Fast/WhirTablesCheck.lean`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Core

@[expose] public section

/-- A frame map keyed by the functions' indices. -/
abbrev NFrames : Type := ℕ → List E → List E → Val

/-- Whether `j` is a function's index. -/
def isFunctionIndex (j : ℕ) : Bool := 1 ≤ j && j ≤ core_count%

/-- The index a frame map keyed by index reads for `j`: `j` itself, `main`'s off the indices. -/
def canonIndex (j : ℕ) : ℕ := if isFunctionIndex j then j else 1

/-! ## The functions the readers name -/

theorem canon_verify_sub : canonIndex (fn_idx% verify_sub) = fn_idx% verify_sub := by decide +kernel
theorem canon_xmss : canonIndex (fn_idx% main_loop3) = fn_idx% main_loop3 := by decide +kernel
theorem canon_sp_layer : canonIndex (fn_idx% sp_layer) = fn_idx% sp_layer := by decide +kernel
theorem canon_main_loop4 : canonIndex (fn_idx% main_loop4) = fn_idx% main_loop4 := by decide +kernel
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
theorem canon_merge_lean_pcs_statements :
    canonIndex (fn_idx% «merge_lean_pcs_statements») = fn_idx% «merge_lean_pcs_statements» := by
  decide +kernel
theorem canon_da_blob_loop :
    canonIndex (fn_idx% da_verify_blob_loop0) = fn_idx% da_verify_blob_loop0 := by
  decide +kernel

/-- `open_stacked__L{m}` is function `fn_idx% open_stacked__L0 + m`. -/
def openStackedIdx (m : ℕ) : ℕ := fn_idx% open_stacked__L0 + m

end
end LeanVM.Guest.Fast
