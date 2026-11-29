/-
  Aggregation.Guest.B1.Da.OffsetsChk

  `da_column_offsets`' body and its seven loops, checked by kernel evaluation.
-/

module

public import Aggregation.Guest.B1.Da.Offsets
import Aggregation.Guest.B1.Digest.Lists

namespace LeanVM.Guest.B1.Da

open LeanVM.Guest.B1.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem off_ok : offOk fn% «da_column_offsets» = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem offLoop_ok : ∀ b < 7, offLoopOk (coreProgram.getD (idx% «da_column_offsets_loop0» + b)
    default) b = true := by
  decide +kernel

theorem offLoop_idx : ∀ b < 7, coreProgram.find? (offLoopName b) =
    some (coreProgram.getD (idx% «da_column_offsets_loop0» + b) default) :=
  find_run (by decide +kernel)

end
end LeanVM.Guest.B1.Da
