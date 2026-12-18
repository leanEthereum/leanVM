# Three sums' two 128-bit blocks added, then reduced mod x^64 + x^4 + x^3 + x + 1, with AVX2.

# In:  ymm8, ymm9, ymm10 = s0, s1, s2. ymm4 = the spill table in each 128-bit block.

# Out: xmm0 = [c0, c1], xmm1 = [c2, _].

# Block 0 of xmm0 to xmm2 becomes the sum of both blocks.
vperm2i128  $0x01, %ymm8, %ymm8, %ymm0
vperm2i128  $0x01, %ymm9, %ymm9, %ymm1
vperm2i128  $0x01, %ymm10, %ymm10, %ymm2
vpxor       %xmm8, %xmm0, %xmm0
vpxor       %xmm9, %xmm1, %xmm1
vpxor       %xmm10, %xmm2, %xmm2

# Each sum's words: xmm3 = [lo0, lo1], xmm5 = [hi0, hi1], xmm6 = [hi2, hi2], and xmm2 = [lo2, hi2].
vpunpcklqdq %xmm1, %xmm0, %xmm3
vpunpckhqdq %xmm1, %xmm0, %xmm5
vpunpckhqdq %xmm2, %xmm2, %xmm6

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.

# c0 and c1.
vpsrlq      $60, %xmm5, %xmm7
vpshufb     %xmm7, %xmm4, %xmm7
vpsllq      $1, %xmm5, %xmm8
vpxor       %xmm8, %xmm5, %xmm5
vpsllq      $3, %xmm5, %xmm8
vpxor       %xmm3, %xmm7, %xmm7
vpxor       %xmm5, %xmm7, %xmm7
vpxor       %xmm8, %xmm7, %xmm0

# c2.
vpsrlq      $60, %xmm6, %xmm7
vpshufb     %xmm7, %xmm4, %xmm7
vpsllq      $1, %xmm6, %xmm8
vpxor       %xmm8, %xmm6, %xmm6
vpsllq      $3, %xmm6, %xmm8
vpxor       %xmm2, %xmm7, %xmm7
vpxor       %xmm6, %xmm7, %xmm7
vpxor       %xmm8, %xmm7, %xmm1
