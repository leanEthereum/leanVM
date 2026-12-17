# K product: c = a * b mod (x^64 + x^4 + x^3 + x + 1), with AVX and PCLMULQDQ.

# In:  xmm0 = [a, _], xmm1 = [b, _], xmm4 = spill table.

# spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less: it reduces what hi * 0x1B carries past x^63, n = hi >> 60.

# Out: xmm0 = [c, _].

# Product: xmm2 = [lo, hi], xmm3 = [hi, hi].
vpclmulqdq  $0x00, %xmm1, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3

# Reduce by x^64 = x^4 + x^3 + x + 1.

# c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
