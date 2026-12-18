module

public import LeanVM.Pcs.Zk.Step.MerkleUntilBad
public import LeanVM.Pcs.Zk.Step.M2Le
public import LeanVM.Pcs.Zk.Step.M1Le
public import LeanVM.Pcs.Zk.Step.HashedLe
public import LeanVM.Pcs.Zk.Step.LeafBad

/-!
# The Merkle-lazy step

`rom_close_lazy : RomCloseLazy`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest
table output `true` with probabilities within `lazyError Q`, from the three parts of
`MerkleDefs.lean` (`rom_close_lazy_of`):

* `merkleLazy_untilBad` (`MerkleUntilBad.lean`): the two runs are one until `H` is asked at the bytes of a planted leaf that
  is not opened (`M1`) or two planted leaves are equal (`M2`);
* `m1_le` (`M1Le.lean`'s `m1_le_proved`, from `leafBad_le_proved` and `hashed_le_proved`): a leaf that is not
  opened keeps a uniform first hashed block given all the prover's
  moves, for good challenges (`AlgFacts.moveBlock`), so each call of `H` meets one with
  probability at most `2^-1088`;
* `m2_le_proved` (`M2Le.lean`): the low cells of every lane are masks, so two rows agree with probability at most
  `2^-64` in each lane.
-/

@[expose] public section

namespace LeanPcs.Zk

/-- `M1` is rare. -/
theorem m1_le : M1Le :=
  m1_le_proved leafBad_le_proved hashed_le_proved fun _ ↦ le_rfl

/-- `H1` and the Merkle-lazy world on the honest table are close (`RomCloseLazy`). -/
theorem rom_close_lazy : RomCloseLazy := rom_close_lazy_of merkleLazy_untilBad m1_le m2_le_proved

end LeanPcs.Zk

end
