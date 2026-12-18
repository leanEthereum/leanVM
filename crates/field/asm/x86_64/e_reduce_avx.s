# The reductions of K of an unreduced E element: c_k = d_k mod (x^64 + x^4 + x^3 + x + 1), with AVX.

# In:  xmm0, xmm1, xmm2 = d0, d1, d2, each a 128-bit carry-less sum, xmm4 = spill table.

# spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less: it reduces what hi * 0x1B carries past x^63, n = hi >> 60.

# Out: xmm0 = [c0, c1], xmm1 = [c2, _].

# Split each 128-bit d into lo and hi.
vpunpcklqdq %xmm1, %xmm0, %xmm3
vpunpckhqdq %xmm1, %xmm0, %xmm5
vpunpckhqdq %xmm2, %xmm2, %xmm6

# Reduce by x^64 = x^4 + x^3 + x + 1.

# c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.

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
