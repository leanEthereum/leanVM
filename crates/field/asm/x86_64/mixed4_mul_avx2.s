# Four products c_i * k_i, c_i in E and k_i in K, unreduced, with AVX2 and VPCLMULQDQ.

# In:  ymm0, ymm1, ymm2 = c0, c1, c2 and ymm3 = k, qword i of each register the lane i.

# Out: ymm8, ymm9, ymm10 = e0, e1, e2, the even lanes: block j of e_k the 128-bit coefficient k of lane 2j.

# ymm0, ymm1, ymm2 = o0, o1, o2, the odd lanes: block j of o_k the 128-bit coefficient k of lane 2j + 1.

vpclmulqdq  $0x00, %ymm3, %ymm0, %ymm8
vpclmulqdq  $0x00, %ymm3, %ymm1, %ymm9
vpclmulqdq  $0x00, %ymm3, %ymm2, %ymm10
vpclmulqdq  $0x11, %ymm3, %ymm0, %ymm0
vpclmulqdq  $0x11, %ymm3, %ymm1, %ymm1
vpclmulqdq  $0x11, %ymm3, %ymm2, %ymm2
