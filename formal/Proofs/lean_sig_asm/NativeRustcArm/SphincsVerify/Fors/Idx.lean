module

public import NativeRustcArm.SphincsVerify.Fors.Model
public import NativeRustcArm.SphincsVerify.ForsKey.Idx

/-!
# The bottom key and the leaves, from the index words

A tree's leaf index is ten bits (`Run.leafOf_lt`), a tree's root is its value after the path's ten
steps (`Run.forsRoot_eq`), and a node's address is the bytes the trees' loop builds
(`Run.forsNodeAdrs_eq'`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- A tree's leaf index is ten bits. -/
theorem leafOf_lt {c : Nat} (hc : c < 16) : r.leafOf c < 1024 := by
  have h := digestFields_leaves (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg)
    (length_hMsg _ _ _ _)
  unfold leafOf leaves digest messageDigest
  rw [h, HashSig.base2b]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some]
  exact Nat.mod_lt _ (by positivity)

/-- **The root** is the value after the path's 10 steps. -/
theorem forsRoot_eq {c : Nat} (hc : c < 16) : r.forsRoot c = r.forsUpTo c 10 := by
  unfold forsRoot pathFold
  rw [show (r.sig.fors.getD c ⟨[], []⟩).path.length = 10 from r.length_path hc]
  rfl

/-- **A FORS node's address**: layer 0, the bottom key's tree, type `FORS_TREE` (3), the key's leaf,
the height, the index across the trees. -/
theorem forsNodeAdrs_eq (c z j : Nat) :
    forsNodeAdrs r.idx c z j = 0 :: (be64 r.tree0 ++ (3 :: (be32 r.leaf0.toUInt32 ++
      (be32 z.toUInt32 ++ be32 ((c <<< (10 - z)) + j).toUInt32)))) := by
  have h1 := r.key0_tree
  have h2 := r.key0_leaf
  unfold forsNodeAdrs forsKeyOf OtsKey.adrs adrs
  show (r.key 0).layer.toUInt8 :: (be64 (r.key 0).tree ++ (3 :: (be32 (r.key 0).leaf ++
    (be32 z.toUInt32 ++ be32 ((c <<< (10 - z)) + j).toUInt32)))) = _
  rw [h1, h2]
  rfl

/-- A node's address, in the pieces the trees' loop writes. -/
theorem forsNodeAdrs_eq' (c z j : Nat) :
    forsNodeAdrs r.idx c z j = [0] ++ (be64 r.tree0 ++ ([3] ++ (be32 r.leaf0.toUInt32 ++
      (be32 z.toUInt32 ++ be32 ((c <<< (10 - z)) + j).toUInt32)))) := by
  rw [r.forsNodeAdrs_eq]
  rfl

theorem length_forsNodeAdrs (c z j : Nat) : (forsNodeAdrs r.idx c z j).length = 22 := by
  rw [r.forsNodeAdrs_eq']
  simp [be32, be64]

theorem length_leafAdrs (c : Nat) : (r.leafAdrs c).length = 22 := r.length_forsNodeAdrs _ _ _

/-- The key pair's word fits a byte. -/
theorem leaf0_lt_byte : r.leaf0.toNat < 256 := by
  have := r.leaf0_lt
  omega

end Run

end

end NativeRustcArm.SphincsVerifyProof
