module

public import LeanVM.Pcs.Zk.Step.M1Defs

/-!
# A leaf that is not opened is hidden

Given that the honest table's strategy reaches a move after a history that is not bad
(`LeafBad`), or follows it to its end, bytes that the history does not send for the tree of
level `0` are those of a leaf of one of the masks with probability at most `leafProb`
(`leaf_reaches_le`, `leaf_follows_le`): the first hashed block of each such leaf is uniform.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

set_option warningAsError false in
/-- **A guess meets a hidden leaf rarely, given that the strategy reaches a move.** After a
history that is not bad, bytes that the history and the move do not send for the tree of level
`0` are a leaf of one of the masks with probability at most `leafProb`, given that the strategy
reaches the move. -/
theorem leaf_reaches_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (q : GMove n)
    (g : Bytes) (hg : ¬SentRowAt τ q g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy (realPick n data) logInvRate ρ).Reaches τ q ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate ρ).Reaches τ q] := by
  -- TODO(ZK, WP-M3): the union over the masks and the leaves, and for each a family of shifts of
  -- the masks, one for each first hashed block (`AlgFacts.moveBlock`), that keep the masks' law
  -- and the moves along the history (`tableMoves_add_invisible`).
  sorry

set_option warningAsError false in
/-- **A guess meets a hidden leaf rarely, given that the strategy follows a history to its end.**
For a history that is not bad, bytes that the history does not send for the tree of level `0` are
a leaf of one of the masks with probability at most `leafProb`, given that the strategy follows
the history to its end. -/
theorem leaf_follows_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (a : Unit)
    (g : Bytes) (hg : ¬SentRow τ g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy (realPick n data) logInvRate ρ).Follows τ a ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate ρ).Follows τ a] := by
  -- TODO(ZK, WP-M3): as `leaf_reaches_le`.
  sorry

end LeanPcs.Zk

end
