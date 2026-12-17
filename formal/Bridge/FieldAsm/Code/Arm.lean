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

end

end FieldAsm.Code.Arm
