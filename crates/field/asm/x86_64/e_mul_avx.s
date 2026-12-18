# E product: c = a * b mod (y^3 + y + 1), with AVX and PCLMULQDQ.

# In:  xmm0 = [a0, a1], xmm1 = [a2, a2], xmm2 = [b0, b1], xmm3 = [b2, b2], xmm4 = spill table.

# spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less: it reduces what hi * 0x1B carries past x^63, n = hi >> 60.

# Out: xmm0 = [c0, c1], xmm1 = [c2, _].

# Operand sums: xmm5 = a0 ^ a1 and xmm7 = [a0 ^ a2, a1 ^ a2].

# Likewise xmm6 and xmm8 for b.
vpshufd     $0x4e, %xmm0, %xmm5
vpxor       %xmm0, %xmm5, %xmm5
vpshufd     $0x4e, %xmm2, %xmm6
vpxor       %xmm2, %xmm6, %xmm6
vpxor       %xmm0, %xmm1, %xmm7
vpxor       %xmm2, %xmm3, %xmm8

# Karatsuba products: xmm9 to xmm14 = p0, p1, p2, p01, p02, p12.
vpclmulqdq  $0x00, %xmm2, %xmm0, %xmm9
vpclmulqdq  $0x11, %xmm2, %xmm0, %xmm10
vpclmulqdq  $0x00, %xmm3, %xmm1, %xmm11
vpclmulqdq  $0x00, %xmm6, %xmm5, %xmm12
vpclmulqdq  $0x00, %xmm8, %xmm7, %xmm13
vpclmulqdq  $0x11, %xmm8, %xmm7, %xmm14

# Fold by y^3 = y + 1.

# d0 = p0 ^ p1 ^ p2 ^ p12, d1 = p0 ^ p01 ^ p12, d2 = p0 ^ p1 ^ p02.
vpxor       %xmm14, %xmm9, %xmm0
vpxor       %xmm12, %xmm0, %xmm1
vpxor       %xmm10, %xmm0, %xmm0
vpxor       %xmm11, %xmm0, %xmm0
vpxor       %xmm10, %xmm9, %xmm9
vpxor       %xmm13, %xmm9, %xmm9

# Split each 128-bit d into lo and hi.
vpunpcklqdq %xmm1, %xmm0, %xmm2
vpunpckhqdq %xmm1, %xmm0, %xmm3
vpunpckhqdq %xmm9, %xmm9, %xmm5

# Reduce by x^64 = x^4 + x^3 + x + 1.

# c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1.

# c0 and c1.
vpsrlq      $60, %xmm3, %xmm6
vpshufb     %xmm6, %xmm4, %xmm6
vpsllq      $1, %xmm3, %xmm7
vpxor       %xmm7, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm7
vpxor       %xmm2, %xmm6, %xmm6
vpxor       %xmm3, %xmm6, %xmm6
vpxor       %xmm7, %xmm6, %xmm0

# c2.
vpsrlq      $60, %xmm5, %xmm6
vpshufb     %xmm6, %xmm4, %xmm6
vpsllq      $1, %xmm5, %xmm7
vpxor       %xmm7, %xmm5, %xmm5
vpsllq      $3, %xmm5, %xmm7
vpxor       %xmm9, %xmm6, %xmm6
vpxor       %xmm5, %xmm6, %xmm6
vpxor       %xmm7, %xmm6, %xmm1
