# Four K products, lane by lane, with AVX2 and VPCLMULQDQ: c_i = a_i * b_i mod (x^64 + x^4 + x^3 + x + 1).

# In:  ymm0 = a and ymm1 = b, qword i of each register the lane i.

# ymm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: ymm0 = c.

# Products of the even lanes in ymm2, of the odd lanes in ymm3.
vpclmulqdq  $0x00, %ymm1, %ymm0, %ymm2
vpclmulqdq  $0x11, %ymm1, %ymm0, %ymm3

# Lane i of ymm5 the lo word of its product, of ymm6 the hi word.
vpunpcklqdq %ymm3, %ymm2, %ymm5
vpunpckhqdq %ymm3, %ymm2, %ymm6

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.
vpsrlq      $60, %ymm6, %ymm0
vpaddq      %ymm6, %ymm6, %ymm1
vpshufb     %ymm0, %ymm4, %ymm0
vpxor       %ymm1, %ymm6, %ymm6
vpsllq      $3, %ymm6, %ymm1
vpxor       %ymm6, %ymm5, %ymm5
vpxor       %ymm5, %ymm0, %ymm0
vpxor       %ymm1, %ymm0, %ymm0
