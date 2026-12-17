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

/-- Eight `E` products, with AVX-512. -/
def e8MulAvx512 : Program := field_x64 "e8_mul_avx512"

/-- Eight `K` products, with AVX-512. -/
def k8MulAvx512 : Program := field_x64 "k8_mul_avx512"

/-- Eight `E` products, unreduced and summed over pairs of lanes, with AVX-512. -/
def e8MulSumAvx512 : Program := field_x64 "e8_mul_sum_avx512"

/-- The block sums of three accumulators, reduced, with AVX-512. -/
def sum8ReduceAvx512 : Program := field_x64 "sum8_reduce_avx512"

/-- Eight products of an `E` element by a `K` element, unreduced and accumulated, with AVX-512. -/
def mixed8AddAvx512 : Program := field_x64 "mixed8_add_avx512"

/-- Eight lanes' unreduced sums, reduced, with AVX-512. -/
def mixed8ReduceAvx512 : Program := field_x64 "mixed8_reduce_avx512"

end

end FieldAsm.Code.X64
