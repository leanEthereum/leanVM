/-
  Aggregation.Guest.B1.Da.FacCChk

  `da_factors`, evaluated (by kernel evaluation): its values defined in order, its stores the
  nodes' factors, its one `HeapBuf`, no `frameAddr`.
-/

module

public import Aggregation.Guest.B1.Da.Factors
public import Aggregation.Guest.B1.Fwd.Canon
public import Aggregation.Guest.B1.Tables.FlatAt
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«da_factors__L»

namespace LeanVM.Guest.B1.Da

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest

@[expose] public section

/-- The nodes' stores: node `2^d + y`'s factor into `factors[2^d + y]`. -/
def facStores (D : ℕ) : List Atom :=
  (List.range D).flatMap fun d => (List.range (2 ^ d)).map fun y =>
    .load (.n (facB d + 4 + 4 * y)) (.n (valf% «da_factors» "factors")) (2 ^ d + y)

/-- **`da_factors`, evaluated**: defined in order from its argument, its stores the nodes',
one `HeapBuf` of `128` words, no `frameAddr`. -/
def facCOk (fn : Fn) (top D : ℕ) : Bool :=
  (chk 1 fn.body).isSome && atomsEqb (storesOf 1 fn.body) (facStores D) &&
  decide (((facT top D).map Stmt.atom).filterMap Stmt.addrS = []) &&
  decide (((facT top D).map Stmt.atom).filterMap Stmt.allocSz = [(.n (valf% «da_factors» "factors"), .inl 128)])

set_option maxRecDepth 100000 in
theorem facTop_cok : facCOk fn% «da_factors__L13_L7_L0» 13 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem facCell_cok : facCOk fn% «da_factors__L6_L7_L128» 6 7 = true := by decide +kernel

end
end LeanVM.Guest.B1.Da
