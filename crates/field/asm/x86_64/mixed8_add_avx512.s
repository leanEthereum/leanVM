# Eight products c_i * k_i, c_i in E and k_i in K, unreduced, added to their lanes' sums, with AVX-512 and VPCLMULQDQ.

# In:  zmm0, zmm1, zmm2 = c0, c1, c2 and zmm3 = k, qword i of each register the lane i.

# zmm8, zmm9, zmm10 = e0, e1, e2, the even lanes' sums: block j of e_k the 128-bit coefficient k of lane 2j.

# zmm11, zmm12, zmm13 = o0, o1, o2, the odd lanes' sums: block j of o_k the 128-bit coefficient k of lane 2j + 1.

# Out: zmm8 to zmm13, each with its lanes' products added.

# The even lanes' products: zmm14, zmm15, zmm16. The odd lanes', over c: zmm0, zmm1, zmm2.
vpclmulqdq  $0x00, %zmm3, %zmm0, %zmm14
vpclmulqdq  $0x00, %zmm3, %zmm1, %zmm15
vpclmulqdq  $0x00, %zmm3, %zmm2, %zmm16
vpclmulqdq  $0x11, %zmm3, %zmm0, %zmm0
vpclmulqdq  $0x11, %zmm3, %zmm1, %zmm1
vpclmulqdq  $0x11, %zmm3, %zmm2, %zmm2
vpxorq      %zmm14, %zmm8, %zmm8
vpxorq      %zmm15, %zmm9, %zmm9
vpxorq      %zmm16, %zmm10, %zmm10
vpxorq      %zmm0, %zmm11, %zmm11
vpxorq      %zmm1, %zmm12, %zmm12
vpxorq      %zmm2, %zmm13, %zmm13
