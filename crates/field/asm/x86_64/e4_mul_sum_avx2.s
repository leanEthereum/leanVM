# Four E products folded by y^3 = y + 1, unreduced, lanes 2j and 2j + 1 summed in block j, with AVX2 and VPCLMULQDQ.

# In:  ymm0, ymm1, ymm2 = a0, a1, a2 and ymm5, ymm6, ymm7 = b0, b1, b2, qword i of each register the lane i.

# Out: ymm8, ymm9, ymm10 = s0, s1, s2, block j of s_k the coefficient k of a * b on lanes 2j and 2j + 1, summed.

# Karatsuba products, even plus odd, enter their sums: s0 = p0 ^ p1 ^ p2 ^ p12, s1 = p0 ^ p01 ^ p12, s2 = p0 ^ p1 ^ p02.

# p0 in s1, then p0 ^ p1 in s2 and p0 ^ p1 ^ p2 in s0.
vpclmulqdq  $0x00, %ymm5, %ymm0, %ymm9
vpclmulqdq  $0x11, %ymm5, %ymm0, %ymm3
vpxor       %ymm3, %ymm9, %ymm9
vpclmulqdq  $0x00, %ymm6, %ymm1, %ymm10
vpclmulqdq  $0x11, %ymm6, %ymm1, %ymm3
vpxor       %ymm3, %ymm10, %ymm10
vpxor       %ymm9, %ymm10, %ymm10
vpclmulqdq  $0x00, %ymm7, %ymm2, %ymm8
vpclmulqdq  $0x11, %ymm7, %ymm2, %ymm3
vpxor       %ymm3, %ymm8, %ymm8
vpxor       %ymm10, %ymm8, %ymm8

# p12 in s0 and s1.
vpxor       %ymm2, %ymm1, %ymm3
vpxor       %ymm7, %ymm6, %ymm11
vpclmulqdq  $0x00, %ymm11, %ymm3, %ymm12
vpclmulqdq  $0x11, %ymm11, %ymm3, %ymm3
vpxor       %ymm12, %ymm3, %ymm3
vpxor       %ymm3, %ymm8, %ymm8
vpxor       %ymm3, %ymm9, %ymm9

# p01 in s1, its sums over a1 and b1.
vpxor       %ymm1, %ymm0, %ymm1
vpxor       %ymm6, %ymm5, %ymm6
vpclmulqdq  $0x00, %ymm6, %ymm1, %ymm3
vpclmulqdq  $0x11, %ymm6, %ymm1, %ymm1
vpxor       %ymm3, %ymm9, %ymm9
vpxor       %ymm1, %ymm9, %ymm9

# p02 in s2, its sums over a0 and b0.
vpxor       %ymm2, %ymm0, %ymm0
vpxor       %ymm7, %ymm5, %ymm5
vpclmulqdq  $0x00, %ymm5, %ymm0, %ymm3
vpclmulqdq  $0x11, %ymm5, %ymm0, %ymm0
vpxor       %ymm3, %ymm10, %ymm10
vpxor       %ymm0, %ymm10, %ymm10
