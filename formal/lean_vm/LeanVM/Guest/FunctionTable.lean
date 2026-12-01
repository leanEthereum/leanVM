/-
  LeanVM.Guest.FunctionTable

  The compiled functions' table, chunked as stored.
-/

module

public import LeanVM.Guest.Data.Functions
import all LeanVM.Guest.Data.Functions
public import LeanVM.Core.Code

/-!
# The function table, chunked

`functions_wellChunked`: every compiled function's chunks hold exactly its instructions, checked
once by the kernel. Apart from `Bytecode.lean` (the program `guest`, which imports the statement
of the guest).
-/

namespace LeanVM.Guest

open LeanVM.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- Every function's chunks hold exactly its instructions. -/
theorem functions_wellChunked : Data.functions.all (fun f ↦ chunked chunkSize f.chunks f.instructionCount) = true := by
  decide +kernel

end
end LeanVM.Guest
