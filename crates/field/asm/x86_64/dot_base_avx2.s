# The sum of w_i * k_i over n blocks of eight, before the reductions of K, with AVX2 and VPCLMULQDQ.

# In:  rdi = w, n blocks of three 64-byte rows lo, hi, c2. rsi = k, n blocks of eight words. rdx = n.

# Row lo's block j is [w_2j.c0, w_2j.c1], hi's is [w_2j+1.c0, w_2j+1.c1], c2's is [w_2j.c2, w_2j+1.c2].

# Out: xmm0, xmm1, xmm2 = the sums of the clmuls of c0, c1, c2 by k.

vpxor       %ymm0, %ymm0, %ymm0
vpxor       %ymm1, %ymm1, %ymm1
vpxor       %ymm2, %ymm2, %ymm2
testq       %rdx, %rdx
je          2f

# Each half of a block in turn: block j of ymm3 is [k_2j, k_2j+1], each product w_2j by k_2j and w_2j+1 by k_2j+1.
1:
vmovdqu     (%rsi), %ymm3
vmovdqu     (%rdi), %ymm4
vmovdqu     64(%rdi), %ymm5
vmovdqu     128(%rdi), %ymm6
vpclmulqdq  $0x00, %ymm3, %ymm4, %ymm7
vpclmulqdq  $0x10, %ymm3, %ymm5, %ymm8
vpclmulqdq  $0x01, %ymm3, %ymm4, %ymm9
vpclmulqdq  $0x11, %ymm3, %ymm5, %ymm10
vpclmulqdq  $0x00, %ymm3, %ymm6, %ymm11
vpclmulqdq  $0x11, %ymm3, %ymm6, %ymm12
vpxor       %ymm8, %ymm7, %ymm7
vpxor       %ymm10, %ymm9, %ymm9
vpxor       %ymm12, %ymm11, %ymm11
vpxor       %ymm7, %ymm0, %ymm0
vpxor       %ymm9, %ymm1, %ymm1
vpxor       %ymm11, %ymm2, %ymm2
vmovdqu     32(%rsi), %ymm3
vmovdqu     32(%rdi), %ymm4
vmovdqu     96(%rdi), %ymm5
vmovdqu     160(%rdi), %ymm6
vpclmulqdq  $0x00, %ymm3, %ymm4, %ymm7
vpclmulqdq  $0x10, %ymm3, %ymm5, %ymm8
vpclmulqdq  $0x01, %ymm3, %ymm4, %ymm9
vpclmulqdq  $0x11, %ymm3, %ymm5, %ymm10
vpclmulqdq  $0x00, %ymm3, %ymm6, %ymm11
vpclmulqdq  $0x11, %ymm3, %ymm6, %ymm12
vpxor       %ymm8, %ymm7, %ymm7
vpxor       %ymm10, %ymm9, %ymm9
vpxor       %ymm12, %ymm11, %ymm11
vpxor       %ymm7, %ymm0, %ymm0
vpxor       %ymm9, %ymm1, %ymm1
vpxor       %ymm11, %ymm2, %ymm2
addq        $192, %rdi
addq        $64, %rsi
decq        %rdx
jne         1b
2:

# Block 0 of each sum becomes the sum of its two blocks.
vperm2i128  $0x01, %ymm0, %ymm0, %ymm3
vperm2i128  $0x01, %ymm1, %ymm1, %ymm4
vperm2i128  $0x01, %ymm2, %ymm2, %ymm5
vpxor       %xmm3, %xmm0, %xmm0
vpxor       %xmm4, %xmm1, %xmm1
vpxor       %xmm5, %xmm2, %xmm2
