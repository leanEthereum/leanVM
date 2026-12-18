module

public import LeanVM.Pcs.Zk.Step.MerkleUntilBad
public import LeanVM.Pcs.Zk.Step.M2Le
public import LeanVM.Pcs.Zk.Step.M1Le

/-!
# The Merkle-lazy step

`rom_close_lazy : RomCloseLazy`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest
table output `true` with probabilities within `lazyError Q`, from the three parts of
`MerkleDefs.lean` (`rom_close_lazy_of`):

* `merkleLazy_untilBad` (`MerkleUntilBad.lean`): the two runs are one until `H` is asked at the bytes of a planted leaf that
  is not opened (`M1`) or two planted leaves are equal (`M2`);
* `m1_le` (`M1Le.lean`'s `m1_le_proved`, from `leafBad_le` and `hashed_le`): a leaf that is not
  opened keeps a uniform first hashed block given all the prover's
  moves, for good challenges (`AlgFacts.moveBlock`), so each call of `H` meets one with
  probability at most `2^-1088`;
* `m2_le_proved` (`M2Le.lean`): the low cells of every lane are masks, so two rows agree with probability at most
  `2^-64` in each lane.
-/

@[expose] public section

namespace LeanPcs.Zk

set_option warningAsError false in
/-- A leaf of a planted tree stops being hidden along the history with probability at most
`leafBadError Q`. -/
theorem leafBad_le : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (leafBadError Q) := by
  -- TODO(ZK, WP-F3): from `run_le_ideal` (`Step/EverBad.lean`) at the leaf's conditions, and
  -- the count of the challenges that are not good with a leaf among the opened positions
  sorry

set_option warningAsError false in
/-- The logged Merkle-lazy world asks `H` at most `Q + 2^82` times. -/
theorem hashed_le : HashedLe fun Q ↦ Q + 2 ^ 82 := by
  -- TODO(ZK, WP-M4): a count of the game's calls on the supports of the logged run
  sorry

/-- `M1` is rare. -/
theorem m1_le : M1Le :=
  m1_le_proved leafBad_le hashed_le fun Q ↦ by
    unfold hashedRoom
    have hpow : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h ↦
      Nat.pow_le_pow_right (by decide) h
    have hpos : ∀ a : ℕ, 0 < 2 ^ a := fun a ↦ Nat.two_pow_pos a
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left Q (hpos 512)) (hpow 82 512 (by decide))

/-- `H1` and the Merkle-lazy world on the honest table are close (`RomCloseLazy`). -/
theorem rom_close_lazy : RomCloseLazy := rom_close_lazy_of merkleLazy_untilBad m1_le m2_le_proved

end LeanPcs.Zk

end
