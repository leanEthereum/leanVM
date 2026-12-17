# The sum of the 128-bit blocks of three accumulators, reduced, with AVX-512: c_k = (s_k's four blocks summed) mod
# (x^64 + x^4 + x^3 + x + 1).

# In:  zmm16, zmm17, zmm18 = s0, s1, s2. zmm4 = the spill table in each 128-bit block.

# Out: xmm0 = [c0, c1], xmm1 = [c2, _].

# Blocks 0 and 1 of zmm16 to zmm18 become the sums of blocks 0 and 2, and of blocks 1 and 3.
vshufi64x2  $0x4e, %zmm16, %zmm16, %zmm0
vshufi64x2  $0x4e, %zmm17, %zmm17, %zmm1
vshufi64x2  $0x4e, %zmm18, %zmm18, %zmm2
vpxorq      %zmm0, %zmm16, %zmm16
vpxorq      %zmm1, %zmm17, %zmm17
vpxorq      %zmm2, %zmm18, %zmm18

# Block 0 of zmm0 to zmm2 becomes the sum of all four.
vshufi64x2  $0x01, %zmm16, %zmm16, %zmm0
vshufi64x2  $0x01, %zmm17, %zmm17, %zmm1
vshufi64x2  $0x01, %zmm18, %zmm18, %zmm2
vpxorq      %zmm16, %zmm0, %zmm0
vpxorq      %zmm17, %zmm1, %zmm1
vpxorq      %zmm18, %zmm2, %zmm2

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
