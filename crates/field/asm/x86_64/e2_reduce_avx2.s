# Two E values' 128-bit coefficients, one value per block, reduced mod x^64 + x^4 + x^3 + x + 1, with AVX2.

# In:  ymm9, ymm8, ymm10 = d0, d1, d2, block j the 128-bit coefficient k of value j.

# ymm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: ymm0 block j = [c0_j, c1_j]. ymm1 block j = [c2_j, _].

# The lo words: ymm11 = [d0.lo, d1.lo] and ymm10 = [d2.lo, _] by block. The hi words: ymm5 and ymm6 alike.
vpunpcklqdq %ymm8, %ymm9, %ymm11
vpunpckhqdq %ymm8, %ymm9, %ymm5
vpunpckhqdq %ymm10, %ymm10, %ymm6

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.
vpsrlq      $60, %ymm5, %ymm7
vpsrlq      $60, %ymm6, %ymm2
vpaddq      %ymm5, %ymm5, %ymm8
vpaddq      %ymm6, %ymm6, %ymm9
vpshufb     %ymm7, %ymm4, %ymm7
vpshufb     %ymm2, %ymm4, %ymm2
vpxor       %ymm8, %ymm5, %ymm5
vpxor       %ymm9, %ymm6, %ymm6
vpsllq      $3, %ymm5, %ymm8
vpsllq      $3, %ymm6, %ymm9
vpxor       %ymm5, %ymm11, %ymm11
vpxor       %ymm6, %ymm10, %ymm10
vpxor       %ymm7, %ymm11, %ymm11
vpxor       %ymm2, %ymm10, %ymm10
vpxor       %ymm8, %ymm11, %ymm0
vpxor       %ymm9, %ymm10, %ymm1
