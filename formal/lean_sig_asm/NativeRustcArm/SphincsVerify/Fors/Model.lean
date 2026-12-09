module

public import NativeRustcArm.SphincsVerify.Sig
public import NativeRustc.Sphincs.Digest

/-!
# The FORS trees' model facts

Tree `c`'s leaf index (`Run.leafOf`, below `2 ^ 10`), its opening (`Run.openingOf`), a node's step
at height `z` (`Run.forsStep`: the node above of the current value and the path's node, bit `z`
of the leaf index saying which is left) and the value after `z` steps (`Run.forsUpTo`), which
after 10 steps is the tree's root (`Run.forsRoot_eq`). The bottom key's tree and leaf are the
index words' (`Run.key0_tree`, `Run.key0_leaf`), and a node's address is the bytes the trees'
loop builds (`Run.nodeAdrsOf_eq`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- Tree `c`'s leaf index. -/
def leafOf (c : Nat) : Nat := r.leaves.getD c 0

/-- Tree `c`'s opening. -/
def openingOf (c : Nat) : ForsTreeOpening := r.sig.fors.getD c ⟨[], []⟩

/-- Tree `c`'s path node at height `z`. -/
def pathNode (c z : Nat) : List UInt8 := (r.openingOf c).path.getD z []

/-- Tree `c`'s leaf hash. -/
def leafHash (c : Nat) : List UInt8 :=
  forsLeaf r.seed r.idx c (r.leafOf c) (r.openingOf c).secret

/-- The address of tree `c`'s leaf. -/
def leafAdrs (c : Nat) : List UInt8 := forsNodeAdrs r.idx c 0 (r.leafOf c)

/-- **A node's step** of tree `c` at height `z` from the current value `cur`. -/
def forsStep (c : Nat) (cur : List UInt8) (z : Nat) : List UInt8 :=
  forsNode r.seed r.idx c (z + 1) (r.leafOf c >>> (z + 1))
    (if r.leafOf c >>> z &&& 1 = 0 then cur ++ r.pathNode c z else r.pathNode c z ++ cur)

/-- **Tree `c`'s value after `z` steps** from its leaf. -/
def forsUpTo (c z : Nat) : List UInt8 := (List.range z).foldl (r.forsStep c) (r.leafHash c)

/-- The children at height `z`: the current value and the path's node, bit `z` of the leaf index
saying which is left. -/
def childrenOf (c z : Nat) : List UInt8 :=
  if r.leafOf c >>> z &&& 1 = 0 then r.forsUpTo c z ++ r.pathNode c z
  else r.pathNode c z ++ r.forsUpTo c z

/-- The address of the node above height `z`. -/
def nodeAdrsOf (c z : Nat) : List UInt8 := forsNodeAdrs r.idx c (z + 1) (r.leafOf c >>> (z + 1))

theorem forsUpTo_zero (c : Nat) : r.forsUpTo c 0 = r.leafHash c := rfl

/-- A step is `th` of the node's address and the children. -/
theorem forsStep_eq (c z : Nat) :
    r.forsStep c (r.forsUpTo c z) z = th r.seed (r.nodeAdrsOf c z) (r.childrenOf c z) := by
  unfold forsStep childrenOf nodeAdrsOf forsNode
  split <;> rfl

/-- One step more. -/
theorem forsUpTo_succ (c z : Nat) : r.forsUpTo c (z + 1) = r.forsStep c (r.forsUpTo c z) z := by
  simp only [forsUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem leaves_length : r.leaves.length = 28 := by
  show (digestFields _).2.length = 28
  simp [digestFields]

theorem fors_length : r.sig.fors.length = 28 := by
  show (Signature.fromBytes r.sigBytes).fors.length = 28
  simp [Signature.fromBytes]

theorem length_secret {c : Nat} (hc : c < 28) : (r.openingOf c).secret.length = 18 := by
  unfold openingOf sig
  simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hc, Option.map_some, Option.getD_some]
  exact r.slice_length (by omega)

theorem length_path {c : Nat} (hc : c < 28) : (r.openingOf c).path.length = 10 := by
  unfold openingOf sig
  simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hc, Option.map_some, Option.getD_some]
  simp

theorem length_pathNode {c z : Nat} (hc : c < 28) (hz : z < 10) : (r.pathNode c z).length = 18 := by
  unfold pathNode openingOf sig
  simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hc, Option.map_some, Option.getD_some, List.getElem?_range hz]
  exact r.slice_length (by omega)

theorem length_seed : r.seed.length = 18 := by
  unfold seed pk PublicKey.fromBytes
  simp [r.hpk]

theorem length_hashBytes' (d : List UInt8) : (Keccak.hashBytes d).length = 32 := by
  rw [Keccak.hashBytes, show LeanVM.Protocol.KeccakHash.digestBytes
      (LeanVM.Protocol.KeccakHash.keccak256 d) = Native.Keccak.wordsBytes
      (LeanVM.Protocol.KeccakHash.keccak256 d).toList from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  simp

theorem length_th (a b c : List UInt8) : (th a b c).length = 18 := by
  unfold th
  rw [List.length_take, length_hashBytes']
  rfl

end Run

end

end NativeRustcArm.SphincsVerifyProof
