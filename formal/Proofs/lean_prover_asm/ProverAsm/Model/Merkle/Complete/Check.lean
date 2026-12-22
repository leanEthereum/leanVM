import ProverAsm.Model.Merkle.Complete.Finish
import ProverAsm.Model.Merkle.Complete.Groups

/-!
# Completeness on concrete trees

Trees whose blocks are absorbed in scrambled orders finish, for several batch widths, uncut and cut
(blocks of one leaf group and of two scratch chunks); a batch width above `512`, a missing block or
a block absorbed twice leaves the tree unfinished. Which nodes are written does not depend on the
permutation, so these run on the identity. Then `groups` and `groupPositions` on positions out of
order with repeats.
-/

namespace ProverAsm.Model.Merkle.Check.Complete

open ProverAsm.Model.Merkle.Builder

/-- Block `k`: `2^b` rows of one zero word. -/
def rows (b : Nat) (_ : Nat) : List (List UInt8) := List.replicate (2 ^ b) (List.replicate 8 0)

/-- The tree of `2^h` leaves from blocks of `2^b` leaves absorbed in `order`, batch width `lanes`:
whether it finishes. -/
def finishes (h b lanes : Nat) (order : List Nat) : Bool :=
  (absorbAll id b (rows b) order (Builder.new (2 ^ h) 1 1 1 lanes)).finish.isSome

/-- The blocks `0 .. n` in the order `k ↦ k * step % n` (a permutation for `step` odd, `n` a power
of two). -/
def scrambled (n step : Nat) : List Nat := (List.range n).map fun k ↦ k * step % n

#guard finishes 6 1 4 (List.range 32).reverse
#guard finishes 6 0 1 (scrambled 64 13)
#guard finishes 6 2 512 (scrambled 16 5)
#guard finishes 11 0 8 (scrambled 2048 7)
#guard finishes 11 3 4 (scrambled 256 101)
-- Cut trees: blocks of one leaf group, and of two scratch chunks.
#guard finishes 12 4 4 (scrambled 256 37)
#guard finishes 12 9 8 [5, 0, 7, 2, 1, 6, 4, 3]
-- A unit of `UNIT` nodes that climbs no level counts twice and never completes.
#guard !finishes 11 0 1024 (List.range 2048)
-- A missing block, or one absorbed twice.
#guard !finishes 6 1 4 ((List.range 32).erase 17)
#guard !finishes 6 1 4 ((List.range 32).set 17 3)

/-- A cut tree of `2^6` leaves cut at `2`. -/
def tree : CutTree := ⟨64, 2, fun _ _ ↦ default⟩

#guard tree.groups [9, 1, 10, 3, 33, 9] == [0, 2, 8]
#guard tree.groupPositions [9, 1, 10, 3, 33, 9] == [0, 1, 2, 3, 8, 9, 10, 11, 32, 33, 34, 35]
#guard tree.groupPositions [] == []

end ProverAsm.Model.Merkle.Check.Complete
