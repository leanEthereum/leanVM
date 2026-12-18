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

/-- The `K` inverse. -/
def kInvAvx : Program := field_x64 "k_inv_avx"

/-- The `E` product before the reductions of `K`. -/
def eMulUnreducedAvx : Program := field_x64 "e_mul_unreduced_avx"

/-- The product of an `E` element by a `K` element before the reductions of `K`. -/
def eMulKUnreducedAvx : Program := field_x64 "e_mul_k_unreduced_avx"

/-- The reductions of `K` of an unreduced `E` element. -/
def eReduceAvx : Program := field_x64 "e_reduce_avx"

/-- The `E` inverse's operands of `s * frob(s)`, for `s = frob(x)`. -/
def eInvFrobAvx : Program := field_x64 "e_inv_frob_avx"

/-- The `E` inverse's operands of the norm. -/
def eInvNormAvx : Program := field_x64 "e_inv_norm_avx"

/-- The `E` inverse's operands of the last product. -/
def eInvMulAvx : Program := field_x64 "e_inv_mul_avx"

/-- The `E` inverse, with AVX-512VL: the fragments in turn. -/
def eInvAvx512 : Program := eInvFrobAvx ++ eMulAvx512 ++ eInvNormAvx ++ eMulAvx512 ++ kInvAvx ++ eInvMulAvx ++ eMulKAvx

/-- The `E` inverse: the fragments in turn. -/
def eInvAvx : Program := eInvFrobAvx ++ eMulAvx ++ eInvNormAvx ++ eMulAvx ++ kInvAvx ++ eInvMulAvx ++ eMulKAvx

/-- Two `E` products before the reductions of `K`, with AVX2. -/
def e2MulUnreducedAvx2 : Program := field_x64 "e2_mul_unreduced_avx2"

/-- The reductions of `K` of two unreduced `E` values, with AVX2. -/
def e2ReduceAvx2 : Program := field_x64 "e2_reduce_avx2"

/-- Two `E` products, with AVX2: the fragments in turn. -/
def e2MulAvx2 : Program := e2MulUnreducedAvx2 ++ e2ReduceAvx2

/-- The mixed inner product, with AVX2. -/
def dotBaseAvx2 : Program := field_x64 "dot_base_avx2"

/-- Four `K` products, with AVX2. -/
def k4MulAvx2 : Program := field_x64 "k4_mul_avx2"

/-- Four `E` products before the reductions of `K`, the even lanes' then the odd lanes', with AVX2. -/
def e4MulSplitAvx2 : Program := field_x64 "e4_mul_split_avx2"

/-- Four lanes' unreduced sums, reduced, with AVX2. -/
def mixed4ReduceAvx2 : Program := field_x64 "mixed4_reduce_avx2"

/-- Four `E` products, with AVX2: the fragments in turn. -/
def e4LaneMulAvx2 : Program := e4MulSplitAvx2 ++ mixed4ReduceAvx2

/-- Four `E` products, unreduced and summed over pairs of lanes, with AVX2. -/
def e4MulSumAvx2 : Program := field_x64 "e4_mul_sum_avx2"

/-- The block sums of three accumulators, reduced, with AVX2. -/
def sum4ReduceAvx2 : Program := field_x64 "sum4_reduce_avx2"

/-- Four products of an `E` element by a `K` element, unreduced and accumulated, with AVX2. -/
def mixed4AddAvx2 : Program := field_x64 "mixed4_add_avx2"

/-- Four products of an `E` element by a `K` element, unreduced, with AVX2. -/
def mixed4MulAvx2 : Program := field_x64 "mixed4_mul_avx2"

/-- Eight `E` products, with AVX-512. -/
def e8MulAvx512 : Program := field_x64 "e8_mul_avx512"

/-- Eight `K` products, with AVX-512. -/
def k8MulAvx512 : Program := field_x64 "k8_mul_avx512"

/-- Eight `E` products, unreduced and summed over pairs of lanes, with AVX-512. -/
def e8MulSumAvx512 : Program := field_x64 "e8_mul_sum_avx512"

/-- Eight `E` products before the reductions of `K`, the even lanes' then the odd lanes', with AVX-512. -/
def e8MulUnreducedAvx512 : Program := field_x64 "e8_mul_unreduced_avx512"

/-- The block sums of three accumulators, reduced, with AVX-512. -/
def sum8ReduceAvx512 : Program := field_x64 "sum8_reduce_avx512"

/-- Eight products of an `E` element by a `K` element, unreduced and accumulated, with AVX-512. -/
def mixed8AddAvx512 : Program := field_x64 "mixed8_add_avx512"

/-- Eight products of an `E` element by a `K` element, unreduced, with AVX-512. -/
def mixed8MulAvx512 : Program := field_x64 "mixed8_mul_avx512"

/-- Eight lanes' unreduced sums, reduced, with AVX-512. -/
def mixed8ReduceAvx512 : Program := field_x64 "mixed8_reduce_avx512"

/-- Four `E` products before the reductions of `K`, one per 128-bit block, with AVX-512. -/
def e4MulUnreducedAvx512 : Program := field_x64 "e4_mul_unreduced_avx512"

/-- The reductions of four `E` values' coefficients, one value per 128-bit block, with AVX-512. -/
def e4ReduceAvx512 : Program := field_x64 "e4_reduce_avx512"

/-- Four `E` products, one per 128-bit block, with AVX-512. -/
def e4MulAvx512 : Program := e4MulUnreducedAvx512 ++ e4ReduceAvx512

/-- The sum of `E` weights by `K` scalars over blocks of eight, unreduced, a loop reading memory, with AVX-512. -/
def dotBaseAvx512 : Program := field_x64 "dot_base_avx512"

end

end FieldAsm.Code.X64
