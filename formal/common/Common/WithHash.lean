module

public import Common.Defs

/-!
# Keccak-256 in the model

The statement's model is the permutation `π` alone (`Common/Statement/RandomPermutation.lean`): every
hash is Keccak-256 over `π` (`keccak256OverPermutation`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open Common Common.KeccakHash

/-- **Keccak-256 in the model**: the sponge over `π` (`keccak256With`), one call of `π` per block
of the padded message (`⌊n / 136⌋ + 1` for `n` bytes), its digest's 32 bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

end Common
end
