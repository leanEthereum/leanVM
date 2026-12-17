# Eight E products, lane by lane, with AVX-512 and VPCLMULQDQ: c_i = a_i * b_i mod (y^3 + y + 1).

# In:  zmm0, zmm1, zmm2 = a0, a1, a2 and zmm5, zmm6, zmm7 = b0, b1, b2, qword i of register k the coefficient k of lane i.

# zmm4 = the spill table in each 128-bit block: spill[n] = (n ^ n>>1 ^ n>>3) * 0x1B, carry-less, n = hi >> 60.

# Out: zmm0, zmm1, zmm2 = c0, c1, c2.

# Operand sums: zmm8, zmm9, zmm10 = a0 ^ a1, a0 ^ a2, a1 ^ a2, and zmm11, zmm12, zmm13 for b.
vpxorq      %zmm1, %zmm0, %zmm8
vpxorq      %zmm2, %zmm0, %zmm9
vpxorq      %zmm2, %zmm1, %zmm10
vpxorq      %zmm6, %zmm5, %zmm11
vpxorq      %zmm7, %zmm5, %zmm12
vpxorq      %zmm7, %zmm6, %zmm13

# Karatsuba products of the even lanes: zmm14 to zmm19 = p0, p1, p2, p01, p02, p12.
vpclmulqdq  $0x00, %zmm5, %zmm0, %zmm14
vpclmulqdq  $0x00, %zmm6, %zmm1, %zmm15
vpclmulqdq  $0x00, %zmm7, %zmm2, %zmm16
vpclmulqdq  $0x00, %zmm11, %zmm8, %zmm17
vpclmulqdq  $0x00, %zmm12, %zmm9, %zmm18
vpclmulqdq  $0x00, %zmm13, %zmm10, %zmm19

# Those of the odd lanes, over their first operands: zmm0, zmm1, zmm2, zmm8, zmm9, zmm10.
vpclmulqdq  $0x11, %zmm5, %zmm0, %zmm0
vpclmulqdq  $0x11, %zmm6, %zmm1, %zmm1
vpclmulqdq  $0x11, %zmm7, %zmm2, %zmm2
vpclmulqdq  $0x11, %zmm11, %zmm8, %zmm8
vpclmulqdq  $0x11, %zmm12, %zmm9, %zmm9
vpclmulqdq  $0x11, %zmm13, %zmm10, %zmm10

# Fold by y^3 = y + 1: d0 = p0 ^ p1 ^ p2 ^ p12, d1 = p0 ^ p01 ^ p12, d2 = p0 ^ p1 ^ p02.

# Even: zmm19, zmm17, zmm18 = d0, d1, d2.
vpxorq      %zmm14, %zmm19, %zmm19
vpxorq      %zmm19, %zmm17, %zmm17
vpternlogq  $0x96, %zmm15, %zmm14, %zmm18
vpternlogq  $0x96, %zmm16, %zmm15, %zmm19

# Odd: zmm10, zmm8, zmm9 = d0, d1, d2.
vpxorq      %zmm0, %zmm10, %zmm10
vpxorq      %zmm10, %zmm8, %zmm8
vpternlogq  $0x96, %zmm1, %zmm0, %zmm9
vpternlogq  $0x96, %zmm2, %zmm1, %zmm10

# Each 128-bit d as its lo and hi words, lane i of zmm20 to zmm22 the lo of d_k for lane i, of zmm11 to zmm13 its hi.
vpunpcklqdq %zmm10, %zmm19, %zmm20
vpunpckhqdq %zmm10, %zmm19, %zmm11
vpunpcklqdq %zmm8, %zmm17, %zmm21
vpunpckhqdq %zmm8, %zmm17, %zmm12
vpunpcklqdq %zmm9, %zmm18, %zmm22
vpunpckhqdq %zmm9, %zmm18, %zmm13

# Reduce by x^64 = x^4 + x^3 + x + 1: c = lo ^ z ^ z<<3 ^ spill[hi >> 60], with z = hi ^ hi<<1, the three coefficients
# interleaved: zmm14 to zmm16 the lookups, zmm17 to zmm19 the doubled hi words, then the z words shifted by 3.
vpsrlq      $60, %zmm11, %zmm14
vpsrlq      $60, %zmm12, %zmm15
vpsrlq      $60, %zmm13, %zmm16
vpaddq      %zmm11, %zmm11, %zmm17
vpaddq      %zmm12, %zmm12, %zmm18
vpaddq      %zmm13, %zmm13, %zmm19
vpshufb     %zmm14, %zmm4, %zmm14
vpshufb     %zmm15, %zmm4, %zmm15
vpshufb     %zmm16, %zmm4, %zmm16
vpxorq      %zmm17, %zmm11, %zmm11
vpxorq      %zmm18, %zmm12, %zmm12
vpxorq      %zmm19, %zmm13, %zmm13
vpsllq      $3, %zmm11, %zmm17
vpsllq      $3, %zmm12, %zmm18
vpsllq      $3, %zmm13, %zmm19
vpternlogq  $0x96, %zmm11, %zmm20, %zmm14
vpternlogq  $0x96, %zmm12, %zmm21, %zmm15
vpternlogq  $0x96, %zmm13, %zmm22, %zmm16
vpxorq      %zmm17, %zmm14, %zmm0
vpxorq      %zmm18, %zmm15, %zmm1
vpxorq      %zmm19, %zmm16, %zmm2
