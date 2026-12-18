# Two E products before the reductions of K, one per 128-bit block, with AVX2 and VPCLMULQDQ.

# In:  ymm0, ymm1, ymm2 = a0, a1, a2, the low quadword of block j a_j.c_k. ymm5, ymm6, ymm7 = b0, b1, b2, alike.

# Out: ymm9, ymm8, ymm10 = d0, d1, d2, block j the 128-bit coefficient k of a_j * b_j, folded by y^3 = y + 1.

# Ten registers in all, the inputs among them, so that two products in a row leave six for the first one's result.

# ymm8 to ymm10 = p0, p1, p2.
vpclmulqdq  $0x00, %ymm5, %ymm0, %ymm8
vpclmulqdq  $0x00, %ymm6, %ymm1, %ymm9
vpclmulqdq  $0x00, %ymm7, %ymm2, %ymm10

# Karatsuba's sums of coefficients, in place: ymm11 = a0 ^ a1, ymm0 = a0 ^ a2, ymm1 = a1 ^ a2, and b alike.
vpxor       %ymm1, %ymm0, %ymm11
vpxor       %ymm2, %ymm0, %ymm0
vpxor       %ymm2, %ymm1, %ymm1
vpxor       %ymm6, %ymm5, %ymm2
vpxor       %ymm7, %ymm5, %ymm5
vpxor       %ymm7, %ymm6, %ymm6

# ymm11 = p01, ymm0 = p02, ymm1 = p12.
vpclmulqdq  $0x00, %ymm2, %ymm11, %ymm11
vpclmulqdq  $0x00, %ymm5, %ymm0, %ymm0
vpclmulqdq  $0x00, %ymm6, %ymm1, %ymm1

# d0 = p0 ^ p1 ^ p2 ^ p12, d1 = p0 ^ p01 ^ p12, d2 = p0 ^ p1 ^ p02.
vpxor       %ymm8, %ymm9, %ymm9
vpxor       %ymm1, %ymm8, %ymm8
vpxor       %ymm10, %ymm1, %ymm1
vpxor       %ymm0, %ymm9, %ymm10
vpxor       %ymm1, %ymm9, %ymm9
vpxor       %ymm11, %ymm8, %ymm8
