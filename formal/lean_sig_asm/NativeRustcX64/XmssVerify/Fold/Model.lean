module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The fold's model facts (x86-64)

The fold as the machine computes it: level `z`'s step (`Run.foldStep`: the node above, `node`, of
the children (`Run.children`: the current node and the path's node `z`, `Run.sibling`, bit `z` of
the leaf index saying which is left) at the node's address (`Run.nodeAdrs`)), and the fold after
`z` levels (`Run.foldUpTo`, `Fold.foldUpTo_succ`), which after the path's 32 levels is `root`
(`Fold.root_eq`).
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run)

/-- The path's node `z`, the sibling at level `z`. -/
def sibling (z : Nat) : List UInt8 := r.sig.path.getD z []

/-- The children of the node above level `z`, from the current node `cur`. -/
def children (cur : List UInt8) (z : Nat) : List UInt8 :=
  if r.e.toNat >>> z &&& 1 = 0 then cur ++ r.sibling z else r.sibling z ++ cur

/-- The address of the node above level `z`: type `2`, level `z + 1`, index `e >> (z + 1)`. -/
def nodeAdrs (z : Nat) : List UInt8 :=
  adrs 2 0 (z + 1).toUInt32 (r.e.toNat >>> (z + 1)).toUInt32

/-- **The fold's step** at level `z` from the current node `cur`. -/
def foldStep (cur : List UInt8) (z : Nat) : List UInt8 :=
  node r.pp (z + 1) (r.e.toNat >>> (z + 1)).toUInt32 (r.children cur z)

/-- **The fold after `z` levels** from the leaf. -/
def foldUpTo (leaf : List UInt8) (z : Nat) : List UInt8 := (List.range z).foldl r.foldStep leaf

end Run

end

namespace Fold

public section

variable (r : Run)

theorem length_path : r.sig.path.length = 32 := by
  simp [Run.sig, Signature.fromBytes]

theorem length_sibling {z : Nat} (hz : z < 32) : (r.sibling z).length = 20 := by
  apply SigMemBytes.length_path_mem r.e r.sigB r.hsig
  rw [Run.sibling, getD_eq_getElem' _ _ (by rw [length_path]; exact hz)]
  exact List.getElem_mem _

/-- The path's node `z` in the parsed signature. -/
theorem sigMem_sibling {z : Nat} (hz : z < 32) :
    ((sigMem r.sig).drop (20 * z)).take 20 = r.sibling z :=
  SigMemBytes.sigMem_node r.e r.sigB r.hsig hz

/-- The step is the first 20 bytes of the hash of `P | A | children`. -/
theorem foldStep_eq (cur : List UInt8) (z : Nat) :
    r.foldStep cur z = (hashBytes (r.pp ++ r.nodeAdrs z ++ r.children cur z)).take 20 := rfl

theorem length_foldStep (cur : List UInt8) (z : Nat) : (r.foldStep cur z).length = 20 := by
  rw [foldStep_eq, List.length_take, length_hashBytes]; rfl

theorem length_nodeAdrs (z : Nat) : (r.nodeAdrs z).length = 22 := length_adrs _ _ _ _

theorem length_children {cur : List UInt8} {z : Nat} (hz : z < 32) (hc : cur.length = 20) :
    (r.children cur z).length = 40 := by
  unfold Run.children
  split <;> simp [hc, length_sibling r hz]

theorem foldUpTo_succ (leaf : List UInt8) (z : Nat) :
    r.foldUpTo leaf (z + 1) = r.foldStep (r.foldUpTo leaf z) z := by
  simp only [Run.foldUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_foldUpTo {leaf : List UInt8} (hl : leaf.length = 20) (z : Nat) :
    (r.foldUpTo leaf z).length = 20 := by
  cases z with
  | zero => exact hl
  | succ z => rw [foldUpTo_succ]; exact length_foldStep r _ _

/-- **The root** is the fold after the path's 32 levels. -/
theorem root_eq (leaf : List UInt8) : root r.pp r.e r.sig.path leaf = r.foldUpTo leaf 32 := by
  unfold root pathFold
  rw [length_path]
  rfl

end

end Fold

end NativeRustcX64.XmssVerifyProof
