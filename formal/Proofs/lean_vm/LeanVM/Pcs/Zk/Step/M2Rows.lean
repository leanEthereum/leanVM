module

public import LeanVM.Pcs.Zk.Step.M2Defs
public import LeanVM.Pcs.Zk.Step.MerkleDefs
public import LeanVM.Pcs.Zk.Alg.Layout

/-!
# Two rows of tables with uniform masks are equal rarely

`plantedCollide_le`: on a shape of the layout, two leaves among those the commitments plant are
equal with probability at most `m2Error` over the masks.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol
open OracleComp
open scoped ENNReal

set_option warningAsError false in
/-- **Two planted leaves are equal rarely.** -/
theorem plantedCollide_le {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    Pr{let masks ← masksLaw (n + 2)}[PlantedCollide n logInvRate data masks] ≤
      ENNReal.ofReal m2Error := by
  -- TODO(ZK, WP-M2)
  sorry

end LeanPcs.Zk

end
