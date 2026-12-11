module

import LeanXmss.Pruned
public import LeanVMTests.Runs

/-! # Known public keys for packed, range-restricted leanXMSS

The four inclusive ranges exercise one leaf, the first leaf, a subtree boundary and the last leaf.
The 36-byte public keys are shared with the Rust test `pruned_public_keys_are_pinned`. The three
sibling checks cover the 18-byte SHAKE256 surrogate digest at different levels of a singleton range.
-/

open LeanXmss LeanXmss.Pruned

namespace LeanVMTests.Xmss.PrunedKeys

def hex (bytes : List UInt8) : String :=
  String.join (bytes.map fun b ↦
    (if b.toNat < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat))

/-- The public key, in hex, of the key of the seed `[k; 32]` over `[first, last]`. -/
def publicKeyHex (k : UInt8) (first last : LeafIndex) : String :=
  hex (Id.run (prunedKeygen (m := Id) LeanVM.Semantics.keccakF1600 ⟨Vector.replicate 32 k⟩ first
    last)).bytes.toList

/-- The sibling at `level` on the authentication path of the singleton range [7, 7]. -/
def singletonSiblingHex (level : Fin logLifetime) : String :=
  let k : LeafIndex := ⟨7, by decide⟩
  let sk : SecretKey := ⟨Vector.replicate 32 0⟩
  let π := LeanVM.Semantics.keccakF1600
  let (p, _) := deriveRangeKeys (m := Id) π sk k k
  let path := prunedPath (m := Id) π p sk k k k
  hex (HashSig.littleEndianBytes 18 (path level))

public section

test_runs runs := [
  ("public key at leaf 7", fun _ ↦
    publicKeyHex 0 ⟨7, by decide⟩ ⟨7, by decide⟩ ==
      "38fb406952fa2455d940d0727ddde3bcbef3b6f5d60a127d710276b6893d9e81bd8e0bc3"),
  ("public key at the first leaves", fun _ ↦
    publicKeyHex 1 ⟨0, by decide⟩ ⟨2, by decide⟩ ==
      "f5ce96923fef829eb70517bcc4d115311f25e33c16a3d89397e8260294f609ce1fac7562"),
  ("public key across a subtree boundary", fun _ ↦
    publicKeyHex 2 ⟨1020, by decide⟩ ⟨1030, by decide⟩ ==
      "9dc856154ef3b9e617facb0cdf6f3417fdb24ff89e2f937f77e207861a3bb513f2e0a8ae"),
  ("public key at the last leaves", fun _ ↦
    publicKeyHex 3 ⟨lifetime - 3, by decide⟩ ⟨lifetime - 1, by decide⟩ ==
      "f116a42a6db9608d4eca851e31cd1fcc3a42b808797a84d801f326557a535698bbd5476a"),
  ("surrogate sibling at height 0", fun _ ↦
    singletonSiblingHex ⟨0, by decide⟩ ==
      "37f3c65318bbd84479ecc628e62deae9b656"),
  ("surrogate sibling at height 2", fun _ ↦
    singletonSiblingHex ⟨2, by decide⟩ ==
      "5f2d13c77c5629d348208c80e1b82bf66401"),
  ("surrogate sibling at height 31", fun _ ↦
    singletonSiblingHex ⟨31, by decide⟩ ==
      "8b94ae00d65cc71fff3d22733ec5f93c34d6")]

end

end LeanVMTests.Xmss.PrunedKeys
