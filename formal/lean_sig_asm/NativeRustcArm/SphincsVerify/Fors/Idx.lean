module

public import NativeRustcArm.SphincsVerify.Fors.Model
public import NativeRustcArm.SphincsVerify.ForsKey.Idx

/-!
# The bottom key and the leaves, from the index words
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- A tree's leaf index is ten bits. -/
theorem leafOf_lt {c : Nat} (hc : c < 28) : r.leafOf c < 1024 := by
  have key : ∀ (l : List Nat) (v n : Nat) (b : Nat → Nat), (∀ j, b j ≤ 1) → v < 2 ^ n →
      l.foldl (fun v j ↦ v <<< 1 ||| b j) v < 2 ^ (n + l.length) := by
    intro l
    induction l with
    | nil => intro v n b _ hv; simpa using hv
    | cons a l ih =>
      intro v n b hb hv
      have h1 : v <<< 1 ||| b a < 2 ^ (n + 1) := by
        apply Nat.or_lt_two_pow
        · rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
        · have := hb a
          have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
          omega
      have := ih _ (n + 1) b hb h1
      simp only [List.foldl_cons, List.length_cons]
      rw [show n + (l.length + 1) = n + 1 + l.length by omega]
      exact this
  unfold leafOf leaves digest messageDigest digestFields
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some]
  have := key (List.range 10) 0 0 (fun j ↦ digestBit (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg) (10 * c + j)) (fun j ↦ ?_) (by simp)
  · simpa using this
  · unfold digestBit
    have : (((hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg).getD ((10 * c + j) / 8) 0) >>> (7 - (10 * c + j) % 8).toUInt8 &&& 1).toNat ≤ 1 := by
      rw [UInt8.toNat_and]
      exact le_trans Nat.and_le_right (by simp)
    exact this

/-- **The root** is the value after the path's 10 steps. -/
theorem forsRoot_eq {c : Nat} (hc : c < 28) : r.forsRoot c = r.forsUpTo c 10 := by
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
theorem leaf0_lt : r.leaf0.toNat < 256 := by
  unfold leaf0
  simpa using (r.dg.getD 38 0).toNat_lt

end Run

end

end NativeRustcArm.SphincsVerifyProof
