module

public import LeanVM.Pcs.Sound.Verifier

/-!
# The duplex discipline of leanPCS's verifier

`pcsV_duplex`: every direct permutation call of the verifier over the calls keeps the capacity
lanes of the zero state or of an earlier answer (`LeanVM.RpmVcv.DuplexVm`).
-/

@[expose] public section

set_option warningAsError false -- TODO(A1b): remove with the last `sorry`

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **leanPCS's verifier follows the duplex discipline.** -/
theorem pcsV_duplex (z : ExtractionInput) : DuplexVm (pcsV z) [] := by
  sorry -- TODO(A1b)


end LeanPcs

end
