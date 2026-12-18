# Four lanes' sums of unreduced E coefficients, reduced, with AVX2.

# In:  ymm8, ymm9, ymm10 = e0, e1, e2, the even lanes: block j of e_k the 128-bit coefficient k of lane 2j.

# ymm11, ymm12, ymm13 = o0, o1, o2, the odd lanes: block j of o_k the 128-bit coefficient k of lane 2j + 1.

# ymm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: ymm0, ymm1, ymm2 = c0, c1, c2, qword i of each register the lane i, reduced.

# Each coefficient: lo words in ymm14, hi words over o, then c = lo ^ z ^ z<<3 ^ spill[hi >> 60], z = hi ^ hi<<1.

# c0.
vpunpcklqdq %ymm11, %ymm8, %ymm14
vpunpckhqdq %ymm11, %ymm8, %ymm11
vpsrlq      $60, %ymm11, %ymm8
vpaddq      %ymm11, %ymm11, %ymm0
vpshufb     %ymm8, %ymm4, %ymm8
vpxor       %ymm0, %ymm11, %ymm11
vpsllq      $3, %ymm11, %ymm0
vpxor       %ymm11, %ymm14, %ymm14
vpxor       %ymm8, %ymm14, %ymm14
vpxor       %ymm14, %ymm0, %ymm0

# c1.
vpunpcklqdq %ymm12, %ymm9, %ymm14
vpunpckhqdq %ymm12, %ymm9, %ymm12
vpsrlq      $60, %ymm12, %ymm9
vpaddq      %ymm12, %ymm12, %ymm1
vpshufb     %ymm9, %ymm4, %ymm9
vpxor       %ymm1, %ymm12, %ymm12
vpsllq      $3, %ymm12, %ymm1
vpxor       %ymm12, %ymm14, %ymm14
vpxor       %ymm9, %ymm14, %ymm14
vpxor       %ymm14, %ymm1, %ymm1

# c2.
vpunpcklqdq %ymm13, %ymm10, %ymm14
vpunpckhqdq %ymm13, %ymm10, %ymm13
vpsrlq      $60, %ymm13, %ymm10
vpaddq      %ymm13, %ymm13, %ymm2
vpshufb     %ymm10, %ymm4, %ymm10
vpxor       %ymm2, %ymm13, %ymm13
vpsllq      $3, %ymm13, %ymm2
vpxor       %ymm13, %ymm14, %ymm14
vpxor       %ymm10, %ymm14, %ymm14
vpxor       %ymm14, %ymm2, %ymm2
