# Four E products before the reductions of K, one per 128-bit block, with AVX-512 and VPCLMULQDQ.

# In:  zmm0, zmm1, zmm2 = a0, a1, a2, the low quadword of block j a_j.c_k. zmm5, zmm6, zmm7 = b0, b1, b2, alike.

# Out: zmm8, zmm9, zmm10 = d0, d1, d2, block j the 128-bit coefficient k of a_j * b_j, folded by y^3 = y + 1.

# Karatsuba's sums of coefficients.
vpxorq      %zmm1, %zmm0, %zmm11
vpxorq      %zmm6, %zmm5, %zmm12
vpxorq      %zmm2, %zmm0, %zmm13
vpxorq      %zmm7, %zmm5, %zmm14
vpxorq      %zmm2, %zmm1, %zmm15
vpxorq      %zmm7, %zmm6, %zmm16

# zmm17 to zmm19 = p0, p1, p2, zmm11 = p01, zmm13 = p02, zmm15 = p12.
vpclmulqdq  $0x00, %zmm5, %zmm0, %zmm17
vpclmulqdq  $0x00, %zmm6, %zmm1, %zmm18
vpclmulqdq  $0x00, %zmm7, %zmm2, %zmm19
vpclmulqdq  $0x00, %zmm12, %zmm11, %zmm11
vpclmulqdq  $0x00, %zmm14, %zmm13, %zmm13
vpclmulqdq  $0x00, %zmm16, %zmm15, %zmm15

# d0 = p0 ^ p1 ^ p2 ^ p12, d1 = p0 ^ p01 ^ p12, d2 = p0 ^ p1 ^ p02.
vpxorq      %zmm15, %zmm17, %zmm8
vpxorq      %zmm11, %zmm8, %zmm9
vpternlogq  $0x96, %zmm19, %zmm18, %zmm8
vpxorq      %zmm18, %zmm17, %zmm10
vpxorq      %zmm13, %zmm10, %zmm10
