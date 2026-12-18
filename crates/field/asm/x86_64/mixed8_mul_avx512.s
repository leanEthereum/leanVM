# Eight products c_i * k_i, c_i in E and k_i in K, unreduced, with AVX-512 and VPCLMULQDQ.

# In:  zmm0, zmm1, zmm2 = c0, c1, c2 and zmm3 = k, qword i of each register the lane i.

# Out: zmm8, zmm9, zmm10 = the even lanes' coefficients: block j of each the 128-bit coefficient of lane 2j.

# zmm11, zmm12, zmm13 = the odd lanes' coefficients: block j of each the 128-bit coefficient of lane 2j + 1.
vpclmulqdq  $0x00, %zmm3, %zmm0, %zmm8
vpclmulqdq  $0x00, %zmm3, %zmm1, %zmm9
vpclmulqdq  $0x00, %zmm3, %zmm2, %zmm10
vpclmulqdq  $0x11, %zmm3, %zmm0, %zmm11
vpclmulqdq  $0x11, %zmm3, %zmm1, %zmm12
vpclmulqdq  $0x11, %zmm3, %zmm2, %zmm13
