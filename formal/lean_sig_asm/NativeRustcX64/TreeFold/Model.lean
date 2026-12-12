module

public import NativeRustc.Sphincs.Model

/-!
# `tree_fold`'s loop as a recursion

`foldTo seed key leaf path z` is the running value after `z` levels (`stepOf`), and
`Sphincs.treeFold` is `foldTo` at the path's length.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustc.Sphincs NativeRustc.Keccak

@[expose] public section

/-- The hash address of level `z + 1` of the key's tree: the key's layer and tree, type 2, key pair 0,
word 2 the height and word 3 the node's index. -/
def levelAdrs (key : OtsKey) (z : Nat) : List UInt8 :=
  adrs key.layer key.tree 2 0 (z + 1).toUInt32 (key.leaf.toNat >>> (z + 1)).toUInt32

/-- The children of level `z`'s node: the running value and the sibling, in the order bit `z` of the
leaf says. -/
def childrenOf (key : OtsKey) (cur sib : List UInt8) (z : Nat) : List UInt8 :=
  if key.leaf.toNat >>> z &&& 1 = 0 then cur ++ sib else sib ++ cur

/-- One level. -/
def stepOf (seed : List UInt8) (key : OtsKey) (path : List (List UInt8)) (z : Nat)
    (cur : List UInt8) : List UInt8 :=
  th seed (levelAdrs key z) (childrenOf key cur (path.getD z []) z)

/-- The value after `z` levels. -/
def foldTo (seed : List UInt8) (key : OtsKey) (leaf : List UInt8) (path : List (List UInt8)) :
    Nat → List UInt8
  | 0 => leaf
  | z + 1 => stepOf seed key path z (foldTo seed key leaf path z)

theorem foldl_range (seed : List UInt8) (key : OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) (z : Nat) :
    (List.range z).foldl (fun current i ↦ stepOf seed key path i current) leaf =
      foldTo seed key leaf path z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-- `tree_fold` is the recursion at the path's length. -/
theorem treeFold_eq (seed : List UInt8) (key : OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) :
    treeFold seed key leaf path = foldTo seed key leaf path path.length := by
  rw [← foldl_range]
  rfl

end

end NativeRustcX64.TreeFold
