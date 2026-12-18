# Four E products folded by y^3 = y + 1, unreduced, the even lanes apart from the odd ones, with AVX2 and VPCLMULQDQ.

# In:  ymm0, ymm1, ymm2 = a0, a1, a2 and ymm5, ymm6, ymm7 = b0, b1, b2, qword i of each register the lane i.

# Out: ymm8, ymm9, ymm10 = e0, e1, e2, the even lanes: block j of e_k the 128-bit coefficient k of lane 2j.

# ymm11, ymm12, ymm13 = o0, o1, o2, the odd lanes: block j of o_k the 128-bit coefficient k of lane 2j + 1.

# Each Karatsuba product goes to the sums it enters: d0 = p0 ^ p1 ^ p2 ^ p12, d1 = p0 ^ p01 ^ p12, d2 = p0 ^ p1 ^ p02.

# The even lanes' products take the low quadwords, the odd lanes' the high ones.

# p0 in d1, then p0 ^ p1 in d2 and p0 ^ p1 ^ p2 in d0.
vpclmulqdq  $0x00, %ymm5, %ymm0, %ymm9
vpclmulqdq  $0x11, %ymm5, %ymm0, %ymm12
vpclmulqdq  $0x00, %ymm6, %ymm1, %ymm10
vpclmulqdq  $0x11, %ymm6, %ymm1, %ymm13
vpxor       %ymm9, %ymm10, %ymm10
vpxor       %ymm12, %ymm13, %ymm13
vpclmulqdq  $0x00, %ymm7, %ymm2, %ymm8
vpclmulqdq  $0x11, %ymm7, %ymm2, %ymm11
vpxor       %ymm10, %ymm8, %ymm8
vpxor       %ymm13, %ymm11, %ymm11

# p12 in d0 and d1.
vpxor       %ymm2, %ymm1, %ymm3
vpxor       %ymm7, %ymm6, %ymm14
vpclmulqdq  $0x00, %ymm14, %ymm3, %ymm15
vpclmulqdq  $0x11, %ymm14, %ymm3, %ymm3
vpxor       %ymm15, %ymm8, %ymm8
vpxor       %ymm15, %ymm9, %ymm9
vpxor       %ymm3, %ymm11, %ymm11
vpxor       %ymm3, %ymm12, %ymm12

# p01 in d1, its sums over a1 and b1.
vpxor       %ymm1, %ymm0, %ymm1
vpxor       %ymm6, %ymm5, %ymm6
vpclmulqdq  $0x00, %ymm6, %ymm1, %ymm15
vpclmulqdq  $0x11, %ymm6, %ymm1, %ymm1
vpxor       %ymm15, %ymm9, %ymm9
vpxor       %ymm1, %ymm12, %ymm12

# p02 in d2, its sums over a0 and b0.
vpxor       %ymm2, %ymm0, %ymm0
vpxor       %ymm7, %ymm5, %ymm5
vpclmulqdq  $0x00, %ymm5, %ymm0, %ymm15
vpclmulqdq  $0x11, %ymm5, %ymm0, %ymm0
vpxor       %ymm15, %ymm10, %ymm10
vpxor       %ymm0, %ymm13, %ymm13
