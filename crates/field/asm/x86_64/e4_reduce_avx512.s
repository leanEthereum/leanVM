# Four E values' 128-bit coefficients, one value per block, reduced mod x^64 + x^4 + x^3 + x + 1, with AVX-512.

# In:  zmm8, zmm9, zmm10 = d0, d1, d2, block j the 128-bit coefficient k of value j.

# zmm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: zmm0 block j = [c0_j, c1_j]. zmm1 block j = [c2_j, _].

# The lo words: zmm20 = [d0.lo, d1.lo] and zmm10 = [d2.lo, _] by block. The hi words: zmm11 and zmm12 alike.
vpunpcklqdq %zmm9, %zmm8, %zmm20
vpunpckhqdq %zmm9, %zmm8, %zmm11
vpunpckhqdq %zmm10, %zmm10, %zmm12

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.
vpsrlq      $60, %zmm11, %zmm14
vpsrlq      $60, %zmm12, %zmm15
vpaddq      %zmm11, %zmm11, %zmm17
vpaddq      %zmm12, %zmm12, %zmm18
vpshufb     %zmm14, %zmm4, %zmm14
vpshufb     %zmm15, %zmm4, %zmm15
vpxorq      %zmm17, %zmm11, %zmm11
vpxorq      %zmm18, %zmm12, %zmm12
vpsllq      $3, %zmm11, %zmm17
vpsllq      $3, %zmm12, %zmm18
vpternlogq  $0x96, %zmm11, %zmm20, %zmm14
vpternlogq  $0x96, %zmm12, %zmm10, %zmm15
vpxorq      %zmm17, %zmm14, %zmm0
vpxorq      %zmm18, %zmm15, %zmm1
