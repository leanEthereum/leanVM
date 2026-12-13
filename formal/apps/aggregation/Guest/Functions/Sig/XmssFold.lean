/-
  Guest.Functions.Sig.XmssFold

  leanXMSS's chains and path a hash at a time, and the index bit a path window's arm orders a node
  by.
-/

module

public import Guest.Functions.Sig.XmssVerify

/-!
# Chains and paths, a hash at a time

Over Keccak-f[1600] in `Id`, a chain's walk one step further hashes the value it reached at the
chain's address of that step (`chainWalk_succ`), and the path's fold one level further hashes the
node it reached with the sibling at that level, ordered by the index's bit (`treeFold_succ`). A
path window `w` of 8 bits holds the index's bit `8 w + j` at its bit `j` (`windowBit`).
-/

namespace LeanVM.Guest.Functions.Sig

open HashSig HashSig.OverPermutation LeanXmss LeanXmss.Verification
open Common

@[expose] public section

/-- **A chain's walk one step further** hashes the value it reached. -/
theorem chainWalk_succ (P : PublicParameter) (key : LeafIndex) (i : ChainIndex) (start k : Nat)
    (v : Digest) (h : start + k < chainLength - 1) :
    Id.run (chainWalk (m := Id) keccakF1600 P key i start (k + 1) v) =
      Id.run (tweakableHash (m := Id) keccakF1600 P (.chain key i ⟨start + k, h⟩)
        (littleEndianBytes 18 (Id.run (chainWalk (m := Id) keccakF1600 P key i start k v)))) := by
  simp only [chainWalk, walkChain, h, ↓reduceDIte]
  rfl

/-- **The path's fold one level further** hashes the node it reached with the sibling at that
level, the sibling first at the index's bit `1`. -/
theorem treeFold_succ (P : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest)
    {z : Nat} (hz : z < logLifetime) (leaf : Digest) :
    Id.run (treeFold (m := Id) keccakF1600 P key path (z + 1) leaf) =
      Id.run (tweakableHash (m := Id) keccakF1600 P (.node (z + 1) (key.val / 2 ^ (z + 1)))
        (if key.val.testBit z then
          nodePayload (path ⟨z, hz⟩) (Id.run (treeFold (m := Id) keccakF1600 P key path z leaf))
        else nodePayload (Id.run (treeFold (m := Id) keccakF1600 P key path z leaf)) (path ⟨z, hz⟩))) := by
  simp only [treeFold, foldPath, hz, ↓reduceDIte]
  rfl

/-- **Bit `j` of a window** of 8 bits is the index's bit `8 w + j`. -/
theorem windowBit {n w j : Nat} (hj : j < 8) :
    n / 2 ^ (8 * w) % 256 / 2 ^ j % 2 = 0 ↔ n.testBit (8 * w + j) = false := by
  have e : (n / 2 ^ (8 * w) % 256).testBit j = n.testBit (8 * w + j) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [hj, Nat.add_comm]
  rw [← e, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (8 * w) % 256 / 2 ^ j) with h | h <;> simp [h]

end
end LeanVM.Guest.Functions.Sig
