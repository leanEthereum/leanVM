# Four products c_i * k_i, c_i in E and k_i in K, unreduced, added to their lanes' sums, with AVX2 and VPCLMULQDQ.

# In:  ymm0, ymm1, ymm2 = c0, c1, c2 and ymm3 = k, qword i of each register the lane i.

# ymm8, ymm9, ymm10 = e0, e1, e2, the even lanes' sums: block j of e_k the 128-bit coefficient k of lane 2j.

# ymm11, ymm12, ymm13 = o0, o1, o2, the odd lanes' sums: block j of o_k the 128-bit coefficient k of lane 2j + 1.

# Out: ymm8 to ymm13, each with its lanes' products added.

# Each coefficient: the even lanes' products in ymm14, the odd lanes' over c.
vpclmulqdq  $0x00, %ymm3, %ymm0, %ymm14
vpclmulqdq  $0x11, %ymm3, %ymm0, %ymm0
vpxor       %ymm14, %ymm8, %ymm8
vpxor       %ymm0, %ymm11, %ymm11
vpclmulqdq  $0x00, %ymm3, %ymm1, %ymm14
vpclmulqdq  $0x11, %ymm3, %ymm1, %ymm1
vpxor       %ymm14, %ymm9, %ymm9
vpxor       %ymm1, %ymm12, %ymm12
vpclmulqdq  $0x00, %ymm3, %ymm2, %ymm14
vpclmulqdq  $0x11, %ymm3, %ymm2, %ymm2
vpxor       %ymm14, %ymm10, %ymm10
vpxor       %ymm2, %ymm13, %ymm13
