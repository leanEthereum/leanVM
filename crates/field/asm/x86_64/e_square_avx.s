# E square: c = a^2 mod (y^3 + y + 1), with AVX and PCLMULQDQ.

# In:  xmm0 = [a0, a1], xmm1 = [a2, _], xmm4 = spill table.

# spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less: it reduces what hi * 0x1B carries past x^63, n = hi >> 60.

# Out: xmm0 = [c0, c1], xmm1 = [c2, _].

# Squares: xmm5, xmm6, xmm7 = a0^2, a1^2, a2^2.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm5
vpclmulqdq  $0x11, %xmm0, %xmm0, %xmm6
vpclmulqdq  $0x00, %xmm1, %xmm1, %xmm7

# Fold by y^4 = y^2 + y.

# d0 = a0^2, d1 = a2^2, d2 = a1^2 ^ a2^2.
vpxor       %xmm7, %xmm6, %xmm6

# Split each 128-bit d into lo and hi.
vpunpcklqdq %xmm7, %xmm5, %xmm2
vpunpckhqdq %xmm7, %xmm5, %xmm3
vpunpckhqdq %xmm6, %xmm6, %xmm5

# Reduce by x^64 = x^4 + x^3 + x + 1.

# c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.

# c0 and c1.
vpsrlq      $60, %xmm3, %xmm7
vpshufb     %xmm7, %xmm4, %xmm7
vpsllq      $1, %xmm3, %xmm8
vpxor       %xmm8, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm8
vpxor       %xmm2, %xmm7, %xmm7
vpxor       %xmm3, %xmm7, %xmm7
vpxor       %xmm8, %xmm7, %xmm0

# c2.
vpsrlq      $60, %xmm5, %xmm7
vpshufb     %xmm7, %xmm4, %xmm7
vpsllq      $1, %xmm5, %xmm8
vpxor       %xmm8, %xmm5, %xmm5
vpsllq      $3, %xmm5, %xmm8
vpxor       %xmm6, %xmm7, %xmm7
vpxor       %xmm5, %xmm7, %xmm7
vpxor       %xmm8, %xmm7, %xmm1
