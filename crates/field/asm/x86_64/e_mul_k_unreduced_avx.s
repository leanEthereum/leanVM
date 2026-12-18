# E times K before the reductions of K: d = a * k, with AVX and PCLMULQDQ.

# In:  xmm0 = [a0, a1], xmm1 = [a2, _], xmm2 = [k, _].

# Out: xmm5, xmm6, xmm7 = a0 * k, a1 * k, a2 * k, each a 128-bit carry-less product.
vpclmulqdq  $0x00, %xmm2, %xmm0, %xmm5
vpclmulqdq  $0x01, %xmm2, %xmm0, %xmm6
vpclmulqdq  $0x00, %xmm2, %xmm1, %xmm7
