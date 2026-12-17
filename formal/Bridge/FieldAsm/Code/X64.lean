module

public import Kraken.X64.Syntax
meta import Bridge.FieldAsm.Ingest

/-!
# The x86-64 field fragments

The programs of `crates/field/asm/x86_64`, which `crates/field` inlines with `asm!`.
-/

namespace FieldAsm.Code.X64

@[expose] public section

/-- The `E` product, with AVX-512VL. -/
def eMulAvx512 : Program := field_x64 "e_mul_avx512"

/-- The `E` product, with AVX. -/
def eMulAvx : Program := field_x64 "e_mul_avx"

/-- The `E` square. -/
def eSquareAvx : Program := field_x64 "e_square_avx"

/-- The product of an `E` element by a `K` element. -/
def eMulKAvx : Program := field_x64 "e_mul_k_avx"

/-- The `K` product. -/
def kMulAvx : Program := field_x64 "k_mul_avx"

end

end FieldAsm.Code.X64
