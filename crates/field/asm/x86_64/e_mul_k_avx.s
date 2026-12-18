# E times K: c = a * k, with AVX and PCLMULQDQ.

# In:  xmm0 = [a0, a1], xmm1 = [a2, _], xmm2 = [k, _], xmm4 = spill table.

# spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less: it reduces what hi * 0x1B carries past x^63, n = hi >> 60.

# Out: xmm0 = [c0, c1], xmm1 = [c2, _].

# Products: xmm5, xmm6, xmm7 = a0 * k, a1 * k, a2 * k.
vpclmulqdq  $0x00, %xmm2, %xmm0, %xmm5
vpclmulqdq  $0x01, %xmm2, %xmm0, %xmm6
vpclmulqdq  $0x00, %xmm2, %xmm1, %xmm7

# Split each 128-bit product into lo and hi.
vpunpcklqdq %xmm6, %xmm5, %xmm2
vpunpckhqdq %xmm6, %xmm5, %xmm3
vpunpckhqdq %xmm7, %xmm7, %xmm5

# Reduce by x^64 = x^4 + x^3 + x + 1.

# c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.

# c0 and c1.
vpsrlq      $60, %xmm3, %xmm6
vpshufb     %xmm6, %xmm4, %xmm6
vpsllq      $1, %xmm3, %xmm8
vpxor       %xmm8, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm8
vpxor       %xmm2, %xmm6, %xmm6
vpxor       %xmm3, %xmm6, %xmm6
vpxor       %xmm8, %xmm6, %xmm0

# c2.
vpsrlq      $60, %xmm5, %xmm6
vpshufb     %xmm6, %xmm4, %xmm6
vpsllq      $1, %xmm5, %xmm8
vpxor       %xmm8, %xmm5, %xmm5
vpsllq      $3, %xmm5, %xmm8
vpxor       %xmm7, %xmm6, %xmm6
vpxor       %xmm5, %xmm6, %xmm6
vpxor       %xmm8, %xmm6, %xmm1
