module

public import Kraken.AArch64.Syntax
meta import Bridge.FieldAsm.IngestArm

/-!
# The AArch64 field fragments

The programs of `crates/field/asm/aarch64`, which `crates/field` inlines with `asm!`.
-/

namespace FieldAsm.Code.Arm

@[expose] public section

/-- The `E` product, with SHA3. -/
def eMulNeonSha3 : Program := field_arm "e_mul_neon_sha3"

/-- The `E` product. -/
def eMulNeon : Program := field_arm "e_mul_neon"

/-- The `E` square, with SHA3. -/
def eSquareNeonSha3 : Program := field_arm "e_square_neon_sha3"

/-- The `E` square. -/
def eSquareNeon : Program := field_arm "e_square_neon"

/-- The product of an `E` element by a `K` element, with SHA3. -/
def eMulKNeonSha3 : Program := field_arm "e_mul_k_neon_sha3"

/-- The product of an `E` element by a `K` element. -/
def eMulKNeon : Program := field_arm "e_mul_k_neon"

/-- The `K` product, with SHA3. -/
def kMulNeonSha3 : Program := field_arm "k_mul_neon_sha3"

/-- The `K` product. -/
def kMulNeon : Program := field_arm "k_mul_neon"

/-- The `K` inverse, with SHA3. -/
def kInvNeonSha3 : Program := field_arm "k_inv_neon_sha3"

/-- The `K` inverse. -/
def kInvNeon : Program := field_arm "k_inv_neon"

/-- The `E` product before the reductions of `K`, with SHA3. -/
def eMulUnreducedNeonSha3 : Program := field_arm "e_mul_unreduced_neon_sha3"

/-- The `E` product before the reductions of `K`. -/
def eMulUnreducedNeon : Program := field_arm "e_mul_unreduced_neon"

/-- The product of an `E` element by a `K` element before the reductions of `K`. -/
def eMulKUnreducedNeon : Program := field_arm "e_mul_k_unreduced_neon"

/-- The reductions of `K` of an unreduced `E` element, with SHA3. -/
def eReduceNeonSha3 : Program := field_arm "e_reduce_neon_sha3"

/-- The reductions of `K` of an unreduced `E` element. -/
def eReduceNeon : Program := field_arm "e_reduce_neon"

/-- The `E` inverse's operands of `s * frob(s)`, for `s = frob(x)`. -/
def eInvFrobNeon : Program := field_arm "e_inv_frob_neon"

/-- The `E` inverse's operands of the norm. -/
def eInvNormNeon : Program := field_arm "e_inv_norm_neon"

/-- The `E` inverse's modulus where the `K` inverse reads it. -/
def eInvModulusNeon : Program := field_arm "e_inv_modulus_neon"

/-- The `E` inverse's operands of the last product. -/
def eInvMulNeon : Program := field_arm "e_inv_mul_neon"

/-- The `E` inverse, with SHA3: the fragments in turn. -/
def eInvNeonSha3 : Program :=
  eInvFrobNeon ++ eMulNeonSha3 ++ eInvNormNeon ++ eMulNeonSha3 ++ eInvModulusNeon ++ kInvNeonSha3 ++ eInvMulNeon ++
    eMulKNeonSha3

/-- The `E` inverse: the fragments in turn. -/
def eInvNeon : Program :=
  eInvFrobNeon ++ eMulNeon ++ eInvNormNeon ++ eMulNeon ++ eInvModulusNeon ++ kInvNeon ++ eInvMulNeon ++ eMulKNeon

end

end FieldAsm.Code.Arm
