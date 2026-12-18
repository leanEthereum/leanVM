# E product before the reductions of K: d = a * b folded by y^3 = y + 1, with AVX and PCLMULQDQ.

# In:  xmm0 = [a0, a1], xmm1 = [a2, a2], xmm2 = [b0, b1], xmm3 = [b2, b2].

# Out: xmm0, xmm1, xmm9 = d0, d1, d2, each a 128-bit carry-less sum.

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
