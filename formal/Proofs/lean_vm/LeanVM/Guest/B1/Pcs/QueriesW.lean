/-
  LeanVM.Guest.B1.Pcs.QueriesW

  `pcs_queries`' soundness in the form `pcs_tree`'s takes it.
-/

module

public import LeanVM.Guest.B1.Pcs.TreeSound
public import LeanVM.Guest.B1.Pcs.QueriesSound

/-!
# `pcs_queries`, as `treeSoundW` takes it

`queriesSoundW`: `QueriesSoundW` at a level of a size of leanPCS, which is `pcs_queries_soundW`,
from `pcs_path`'s soundness at a frame with the witness' paths (`PathBodySound pathWitness`) and
the leaves' (`LeafSound`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

public section

/-- **`pcs_queries` is sound on the walk the witness reads off the frames** (`QueriesSoundW`), at
a level of a size of leanPCS. -/
theorem queriesSoundW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {rd : Reader} {C : CallRel} {V : FrameMap} (hU : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hpw : PathBodySound pathWitness)
    (hleaf : LeafSound) : QueriesSoundW rd C V n i :=
  pcs_queries_soundW h16 h32 hi hU hle hpw hleaf

end

end LeanVM.Guest.B1.Pcs
