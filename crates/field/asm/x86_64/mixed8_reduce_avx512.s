# Eight lanes' sums of unreduced E coefficients, reduced, with AVX-512 and VPCLMULQDQ.

# In:  zmm8, zmm9, zmm10 = e0, e1, e2, the even lanes: block j of e_k the 128-bit coefficient k of lane 2j.

# zmm11, zmm12, zmm13 = o0, o1, o2, the odd lanes: block j of o_k the 128-bit coefficient k of lane 2j + 1.

# zmm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: zmm0, zmm1, zmm2 = c0, c1, c2, qword i of each register the lane i, reduced.

# Split each 128-bit coefficient: zmm20 to zmm22 the lo words, zmm11 to zmm13 the hi words, qword i for lane i.
vpunpcklqdq %zmm11, %zmm8, %zmm20
vpunpckhqdq %zmm11, %zmm8, %zmm11
vpunpcklqdq %zmm12, %zmm9, %zmm21
vpunpckhqdq %zmm12, %zmm9, %zmm12
vpunpcklqdq %zmm13, %zmm10, %zmm22
vpunpckhqdq %zmm13, %zmm10, %zmm13

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.

# The three coefficients interleaved: zmm14 to zmm16 the lookups, zmm17 to zmm19 the doubled hi words, then z<<3.
vpsrlq      $60, %zmm11, %zmm14
vpsrlq      $60, %zmm12, %zmm15
vpsrlq      $60, %zmm13, %zmm16
vpaddq      %zmm11, %zmm11, %zmm17
vpaddq      %zmm12, %zmm12, %zmm18
vpaddq      %zmm13, %zmm13, %zmm19
vpshufb     %zmm14, %zmm4, %zmm14
vpshufb     %zmm15, %zmm4, %zmm15
vpshufb     %zmm16, %zmm4, %zmm16
vpxorq      %zmm17, %zmm11, %zmm11
vpxorq      %zmm18, %zmm12, %zmm12
vpxorq      %zmm19, %zmm13, %zmm13
vpsllq      $3, %zmm11, %zmm17
vpsllq      $3, %zmm12, %zmm18
vpsllq      $3, %zmm13, %zmm19
vpternlogq  $0x96, %zmm11, %zmm20, %zmm14
vpternlogq  $0x96, %zmm12, %zmm21, %zmm15
vpternlogq  $0x96, %zmm13, %zmm22, %zmm16
vpxorq      %zmm17, %zmm14, %zmm0
vpxorq      %zmm18, %zmm15, %zmm1
vpxorq      %zmm19, %zmm16, %zmm2
