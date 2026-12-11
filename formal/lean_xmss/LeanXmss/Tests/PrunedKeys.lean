import LeanXmss.Pruned

/-! # Pruned keys' known answers

The public keys of the pruned keys of the seed `[k; 32]` over four ranges, `k` the range's position,
are those that an independent Python implementation of `doc/lean_xmss`, "Pruned keys" included,
gives, as the Rust test `pruned_public_keys_match_the_specification`
(`crates/lean_xmss/tests/lean_xmss/scheme.rs`) pins them. -/

open LeanXmss LeanXmss.Pruned

namespace LeanXmss.Tests.PrunedKeys

def hex (bytes : List UInt8) : String :=
  String.join (bytes.map fun b ↦
    (if b.toNat < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat))

/-- The public key, in hex, of the key of the seed `[k; 32]` over `[first, last]`. -/
def publicKeyHex (k : UInt8) (first last : LeafIndex) : String :=
  hex (Id.run (prunedKeygen (m := Id) LeanVM.Semantics.keccakF1600 ⟨Vector.replicate 32 k⟩ first
    last)).bytes.toList

#guard publicKeyHex 0 ⟨7, by decide⟩ ⟨7, by decide⟩ =
  "4865de9aa688a2f952ac8fff529cdea7611acd707e4659b6efcb6cf2e5b694f3"
#guard publicKeyHex 1 ⟨0, by decide⟩ ⟨2, by decide⟩ =
  "d062970d620b9d62d06a86fe42d174aab37639e62ea04b395ee50cb715482ffb"
#guard publicKeyHex 2 ⟨1020, by decide⟩ ⟨1030, by decide⟩ =
  "ebe3f836a8e87c41cbd1c12782b1d823cfae1d7d2f4df46e0b953ebce94dc4b3"
#guard publicKeyHex 3 ⟨lifetime - 3, by decide⟩ ⟨lifetime - 1, by decide⟩ =
  "326616e24bc683119524197988ecf016132d7fdb15dec7e875d617a5dc0ae018"

end LeanXmss.Tests.PrunedKeys
