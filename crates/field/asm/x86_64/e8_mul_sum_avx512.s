# Eight E products, lane by lane, with AVX-512 and VPCLMULQDQ, folded by y^3 = y + 1 but not reduced, and summed over
# the two lanes of each 128-bit block.

# In:  zmm0, zmm1, zmm2 = a0, a1, a2 and zmm5, zmm6, zmm7 = b0, b1, b2, qword i of register k the coefficient k of lane i.

# Out: zmm16, zmm17, zmm18 = s0, s1, s2, block j of s_k the 128-bit coefficient k of a * b on lane 2j plus on lane 2j + 1.

# Operand sums: zmm8, zmm9, zmm10 = a0 ^ a1, a0 ^ a2, a1 ^ a2, and zmm11, zmm12, zmm13 for b.
vpxorq      %zmm1, %zmm0, %zmm8
vpxorq      %zmm2, %zmm0, %zmm9
vpxorq      %zmm2, %zmm1, %zmm10
vpxorq      %zmm6, %zmm5, %zmm11
vpxorq      %zmm7, %zmm5, %zmm12
vpxorq      %zmm7, %zmm6, %zmm13

# Karatsuba products of the even lanes: zmm14 to zmm19 = p0, p1, p2, p01, p02, p12.
vpclmulqdq  $0x00, %zmm5, %zmm0, %zmm14
vpclmulqdq  $0x00, %zmm6, %zmm1, %zmm15
vpclmulqdq  $0x00, %zmm7, %zmm2, %zmm16
vpclmulqdq  $0x00, %zmm11, %zmm8, %zmm17
vpclmulqdq  $0x00, %zmm12, %zmm9, %zmm18
vpclmulqdq  $0x00, %zmm13, %zmm10, %zmm19

# Those of the odd lanes, over their first operands: zmm0, zmm1, zmm2, zmm8, zmm9, zmm10.
vpclmulqdq  $0x11, %zmm5, %zmm0, %zmm0
vpclmulqdq  $0x11, %zmm6, %zmm1, %zmm1
vpclmulqdq  $0x11, %zmm7, %zmm2, %zmm2
vpclmulqdq  $0x11, %zmm11, %zmm8, %zmm8
vpclmulqdq  $0x11, %zmm12, %zmm9, %zmm9
vpclmulqdq  $0x11, %zmm13, %zmm10, %zmm10

# Fold both lanes at once, each p the sum of its even and odd products: s0 = p0 ^ p1 ^ p2 ^ p12, s1 = p0 ^ p01 ^ p12,
# s2 = p0 ^ p1 ^ p02. zmm14 = p0, then zmm15 = p0 ^ p1.
vpxorq      %zmm0, %zmm14, %zmm14
vpternlogq  $0x96, %zmm14, %zmm1, %zmm15
vpternlogq  $0x96, %zmm15, %zmm9, %zmm18
vpternlogq  $0x96, %zmm15, %zmm2, %zmm16
vpternlogq  $0x96, %zmm10, %zmm19, %zmm16
vpternlogq  $0x96, %zmm14, %zmm8, %zmm17
vpternlogq  $0x96, %zmm10, %zmm19, %zmm17
