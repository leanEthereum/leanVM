# E inverse, step 2: the operands of the norm x * m.

# In:  xmm0 = [m0, m1], xmm1 = [m2, _], xmm15 = [x0, x1], r8 = x2.

# Out: xmm0 = [x0, x1], xmm1 = [x2, x2], xmm2 = [m0, m1], xmm3 = [m2, m2]; m kept: xmm15 = [m0, m1], r9 = m2.
vmovdqu     %xmm0, %xmm2
vpunpcklqdq %xmm1, %xmm1, %xmm3
vmovq       %xmm1, %r9
vmovdqu     %xmm15, %xmm0
vmovdqu     %xmm2, %xmm15
vmovq       %r8, %xmm1
vpunpcklqdq %xmm1, %xmm1, %xmm1
