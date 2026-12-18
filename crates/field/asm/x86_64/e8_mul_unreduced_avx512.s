# Eight E products, lane by lane, before the reductions of K, with AVX-512 and VPCLMULQDQ.

# In:  zmm0, zmm1, zmm2 = a0, a1, a2 and zmm5, zmm6, zmm7 = b0, b1, b2, qword i of each register the lane i.

# Out: zmm8, zmm20, zmm21 = the even lanes' d0, d1, d2: block j of each the 128-bit coefficient of lane 2j.

# zmm9, zmm23, zmm24 = the odd lanes' d0, d1, d2: block j of each the 128-bit coefficient of lane 2j + 1.

# Operand sums: zmm14, zmm15, zmm16 = a0 ^ a1, a0 ^ a2, a1 ^ a2, and zmm17, zmm18, zmm19 for b.
vpxorq      %zmm1, %zmm0, %zmm14
vpxorq      %zmm2, %zmm0, %zmm15
vpxorq      %zmm2, %zmm1, %zmm16
vpxorq      %zmm6, %zmm5, %zmm17
vpxorq      %zmm7, %zmm5, %zmm18
vpxorq      %zmm7, %zmm6, %zmm19

# Karatsuba products of the even lanes: zmm8, zmm9, zmm10, zmm20, zmm21, zmm22 = p0, p1, p2, p01, p02, p12.
vpclmulqdq  $0x00, %zmm5, %zmm0, %zmm8
vpclmulqdq  $0x00, %zmm6, %zmm1, %zmm9
vpclmulqdq  $0x00, %zmm7, %zmm2, %zmm10
vpclmulqdq  $0x00, %zmm17, %zmm14, %zmm20
vpclmulqdq  $0x00, %zmm18, %zmm15, %zmm21
vpclmulqdq  $0x00, %zmm19, %zmm16, %zmm22

# Fold by y^3 = y + 1: d0 = p0 ^ p1 ^ p2 ^ p12, d1 = p0 ^ p01 ^ p12, d2 = p0 ^ p1 ^ p02.
vpternlogq  $0x96, %zmm22, %zmm8, %zmm20
vpternlogq  $0x96, %zmm9, %zmm8, %zmm21
vpternlogq  $0x96, %zmm22, %zmm9, %zmm8
vpxorq      %zmm10, %zmm8, %zmm8

# Those of the odd lanes: zmm9, zmm10, zmm22, zmm23, zmm24, zmm25 = p0, p1, p2, p01, p02, p12.
vpclmulqdq  $0x11, %zmm5, %zmm0, %zmm9
vpclmulqdq  $0x11, %zmm6, %zmm1, %zmm10
vpclmulqdq  $0x11, %zmm7, %zmm2, %zmm22
vpclmulqdq  $0x11, %zmm17, %zmm14, %zmm23
vpclmulqdq  $0x11, %zmm18, %zmm15, %zmm24
vpclmulqdq  $0x11, %zmm19, %zmm16, %zmm25

# The same fold.
vpternlogq  $0x96, %zmm25, %zmm9, %zmm23
vpternlogq  $0x96, %zmm10, %zmm9, %zmm24
vpternlogq  $0x96, %zmm25, %zmm10, %zmm9
vpxorq      %zmm22, %zmm9, %zmm9
