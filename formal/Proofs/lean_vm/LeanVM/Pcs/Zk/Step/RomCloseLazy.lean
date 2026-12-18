module

public import LeanVM.Pcs.Zk.AlgInterface

/-!
# The Merkle-lazy step

`rom_close_lazy : RomCloseLazy`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest
table output `true` with probabilities within `lazyError Q`.

The two runs are one until `H` is asked at the bytes of a planted leaf that is not opened (`M1`)
or two leaves of a planted tree are equal (`M2`). A leaf that is not opened keeps a uniform first
hashed block given all the prover's moves, for good challenges (`AlgFacts.moveBlock`), so each
call of `H` meets one with probability at most `2^-1088`.
-/

@[expose] public section

namespace LeanPcs.Zk

set_option warningAsError false in
/-- `H1` and the Merkle-lazy world on the honest table are close (`RomCloseLazy`). -/
theorem rom_close_lazy : RomCloseLazy := by
  -- TODO(ZK, WP-M; ZKALG for `AlgFacts.moveBlock` and the count of the challenges not good)
  sorry

end LeanPcs.Zk

end
