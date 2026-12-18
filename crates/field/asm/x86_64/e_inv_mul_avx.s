# E inverse, step 3: the operands of m * n, n the inverse of the norm.

# In:  xmm0 = [n, _], xmm15 = [m0, m1], r9 = m2.

# Out: xmm0 = [m0, m1], xmm1 = [m2, 0], xmm2 = [n, _].
vmovdqu     %xmm0, %xmm2
vmovdqu     %xmm15, %xmm0
vmovq       %r9, %xmm1
