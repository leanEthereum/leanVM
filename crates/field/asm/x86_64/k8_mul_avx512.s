# Eight K products, lane by lane, with AVX-512 and VPCLMULQDQ: c_i = a_i * b_i mod (x^64 + x^4 + x^3 + x + 1).

# In:  zmm0 = a and zmm1 = b, qword i of each register the lane i.

# zmm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: zmm0 = c.

# Products of the even lanes in zmm2, of the odd lanes in zmm3.
vpclmulqdq  $0x00, %zmm1, %zmm0, %zmm2
vpclmulqdq  $0x11, %zmm1, %zmm0, %zmm3

# Lane i of zmm5 the lo word of its product, of zmm6 the hi word.
vpunpcklqdq %zmm3, %zmm2, %zmm5
vpunpckhqdq %zmm3, %zmm2, %zmm6

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.
vpsrlq      $60, %zmm6, %zmm0
vpaddq      %zmm6, %zmm6, %zmm1
vpshufb     %zmm0, %zmm4, %zmm0
vpxorq      %zmm1, %zmm6, %zmm6
vpsllq      $3, %zmm6, %zmm1
vpternlogq  $0x96, %zmm6, %zmm5, %zmm0
vpxorq      %zmm1, %zmm0, %zmm0
