module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# What the zero-knowledge proof takes from the algebra of the layout

The steps of `Hybrids.lean` rest on facts of linear algebra over `K` and `E` about the
zero-knowledge layout, which `LeanVM/Pcs/Zk/Alg/` proves. This module states them on the
specification's functions, as the hypotheses `AlgFacts` of the steps' proofs.

* `Level0Coins`: the challenges of an opening that the view of level `0` depends on: the batching
  challenge `ε`, the fold challenges of level `0`, the opened positions of level `0`.
* `Invisible`: a table adds nothing to that view: its six round messages of level `0` are zero,
  its folded table is zero, its opened rows are zero, and it is zero at the out-of-domain point.
  The prover's moves are a function of the view, linear in the table over `K` at level `0`, so a
  table and its sum with an invisible one have the same moves.
* `AlgFacts good`: for challenges that are `good`, every data that is zero at the point is
  completed by masks into an invisible table (`cancel`), and masks alone make an invisible table
  with any first hashed block at a leaf that is not opened, for challenges that are good with that
  leaf among the opened positions (`moveBlock`); and three facts on the layout.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (stackWordFast stackTableA basisTableA prodRound prodFold wire)

/-- **The challenges the view of level `0` depends on**: the batching challenge, the fold
challenges of level `0`, in order, and the opened positions of level `0`. -/
structure Level0Coins where
  epsilon : E
  alphas : List E
  queries : List Nat

/-- The weight table of level `0`: `eq(point, ·) + ε eq(oodPoint, ·)`. -/
def level0Weight (m : Nat) (epsilon : E) (point oodPoint : List E) : Array E :=
  basisTableA m [1, epsilon] [.ood point 0, .ood oodPoint 0]

/-- The weight and the table of `2^m` words after the fold challenges `alphas`. -/
def level0Fold {m : Nat} (epsilon : E) (point oodPoint : List E) (table : Vector K (2 ^ m))
    (alphas : List E) : Array E × Array E :=
  alphas.foldl prodFold (level0Weight m epsilon point oodPoint, stackTableA m table.toArray)

/-- **A table of `2^m` words is invisible** at the claim's point and the out-of-domain point,
for the challenges `coins`: each of its six round messages of level `0` is zero, its table folded
by the six challenges is zero, its rows at the opened positions are zero, and its value at the
out-of-domain point is zero. -/
structure Invisible (m logInvRate : Nat) (point oodPoint : List E) (coins : Level0Coins)
    (table : Vector K (2 ^ m)) : Prop where
  rounds : ∀ i < Whir.initialFold, ∀ x ∈ wire none (prodRound
    (level0Fold coins.epsilon point oodPoint table (coins.alphas.take i))), x = 0
  folded : ∀ x ∈ (level0Fold coins.epsilon point oodPoint table
    (coins.alphas.take Whir.initialFold)).2.toList, x = 0
  rows : ∀ q ∈ coins.queries, ∀ x ∈ stackWordFast m logInvRate table.toArray q, x = 0
  ood : evalWords table oodPoint = 0

/-- **The algebra of the layout**, for a set `good` of data points, out-of-domain points and
challenges. -/
structure AlgFacts (good : (n logInvRate : Nat) → Vector E n → List E → Level0Coins → Prop) :
    Prop where
  /-- The table takes at the point of the table the value of the data at the point. -/
  layoutEval : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (p : Vector E n),
    evalWords (Zk.table data masks) (Zk.point p).toList = evalWords data p.toList
  /-- At a point that hides the data, some data takes any value. -/
  existsData : ∀ (n : Nat) (p : Vector E n), Zk.hides p = true → ∀ value : E,
    ∃ data : Vector K (2 ^ n), evalWords data p.toList = value
  /-- At an out-of-domain point with no coordinate in `K`, some masks cancel any data. -/
  existsOodMask : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ oodPoint : List E,
    oodPoint.length = n + 2 → (oodPoint.all fun x ↦ !inK x) = true →
    ∀ data : Vector K (2 ^ n), ∃ masks : Vector K (2 ^ (n + 2)),
      evalWords (Zk.table data masks) oodPoint = 0
  /-- For good challenges, data that is zero at the point is completed by masks into an
  invisible table. -/
  cancel : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (p : Vector E n) (oodPoint : List E)
    (coins : Level0Coins), good n logInvRate p oodPoint coins →
    ∀ data : Vector K (2 ^ n), evalWords data p.toList = 0 →
    ∃ masks : Vector K (2 ^ (n + 2)),
      Invisible (n + 2) logInvRate (Zk.point p).toList oodPoint coins (Zk.table data masks)
  /-- For challenges that are good with a leaf added to the opened positions, masks alone make an
  invisible table with any first hashed block, the first `17` words, at that leaf, which is not
  opened. -/
  moveBlock : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (p : Vector E n)
    (oodPoint : List E) (coins : Level0Coins) (leaf : Nat),
    good n logInvRate p oodPoint { coins with queries := leaf :: coins.queries } →
    leaf < 2 ^ (n - 4 + logInvRate) →
    (∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf) →
    ∀ block : List K, block.length = 17 →
    ∃ masks : Vector K (2 ^ (n + 2)),
      Invisible (n + 2) logInvRate (Zk.point p).toList oodPoint coins
        (Zk.table (Vector.replicate _ 0) masks) ∧
      (stackWordFast (n + 2) logInvRate (Zk.table (Vector.replicate _ 0) masks).toArray
        leaf).take 17 = block

end LeanPcs.Zk

end
