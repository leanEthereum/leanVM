module

public import Spec.HashSignatures
public import Security.SufCma

/-!
# Hash-based signatures: the uniform bytes of a secret key

The coins that leanXMSS's and leanSPHINCS's secret keys are drawn with (`uniformBytes`), in the
random-permutation model's computations (`Rpm.Coins`). The rest of what the schemes share is
`Spec/HashSignatures.lean`'s.
-/

@[expose] public section

namespace HashSig

/-- **`n` uniform bytes**: one coin over the `256` values of each byte, in index order. -/
def uniformBytes (n : Nat) : Rpm.Coins (Vector UInt8 n) :=
  Vector.ofFnM fun _ ↦ (UInt8.ofNat ∘ Fin.val) <$> Rpm.coin 255

end HashSig
