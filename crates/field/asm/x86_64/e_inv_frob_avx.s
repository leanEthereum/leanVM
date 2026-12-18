# E inverse, step 1: the operands of m = s * frob(s), for s = frob(x) = [x0, x2, x1 ^ x2], frob(s) = [x0, x1 ^ x2, x1].

# In:  xmm0 = [x0, x1], xmm1 = [x2, _].

# Out: xmm0 = [x0, x2], xmm1 = [x1 ^ x2, x1 ^ x2], xmm2 = [x0, x1 ^ x2], xmm3 = [x1, x1].

# x kept: xmm15 = [x0, x1], r8 = x2.
vmovdqu     %xmm0, %xmm15
vmovq       %xmm1, %r8
vpunpcklqdq %xmm1, %xmm0, %xmm0
vpunpckhqdq %xmm15, %xmm15, %xmm3
vpunpcklqdq %xmm1, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpunpcklqdq %xmm1, %xmm15, %xmm2
