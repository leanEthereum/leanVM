module

public import LeanVM.Pcs.Zk.Step.MerkleDefs

/-!
# The Merkle-lazy step

`rom_close_lazy : RomCloseLazy`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest
table output `true` with probabilities within `lazyError Q`, from the three parts of
`MerkleDefs.lean` (`rom_close_lazy_of`):

* `merkle_untilBad`: the two runs are one until `H` is asked at the bytes of a planted leaf that
  is not opened (`M1`) or two planted leaves are equal (`M2`);
* `m1_le`: a leaf that is not opened keeps a uniform first hashed block given all the prover's
  moves, for good challenges (`AlgFacts.moveBlock`), so each call of `H` meets one with
  probability at most `2^-1088`;
* `m2_le`: the low cells of every lane are masks, so two rows agree with probability at most
  `2^-64` in each lane.
-/

@[expose] public section

namespace LeanPcs.Zk

set_option warningAsError false in
/-- `H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`. -/
theorem merkle_untilBad : MerkleUntilBad := by
  -- TODO(ZK, WP-M1)
  sorry

set_option warningAsError false in
/-- `M1` is rare. -/
theorem m1_le : M1Le := by
  -- TODO(ZK, WP-M3): after the game as a strategy (`Step/Strategy.lean`, WP-AE)
  sorry

set_option warningAsError false in
/-- `M2` is rare. -/
theorem m2_le : M2Le := by
  -- TODO(ZK, WP-M2)
  sorry

/-- `H1` and the Merkle-lazy world on the honest table are close (`RomCloseLazy`). -/
theorem rom_close_lazy : RomCloseLazy := rom_close_lazy_of merkle_untilBad m1_le m2_le

end LeanPcs.Zk

end
