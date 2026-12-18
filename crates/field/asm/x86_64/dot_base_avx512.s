# The sum of w_i * k_i over n blocks of eight, before the reductions of K, with AVX-512.

# In:  rdi = w, n blocks of three 64-byte rows lo, hi, c2. rsi = k, n blocks of eight words. rdx = n.

# Row lo's block j is [w_2j.c0, w_2j.c1], hi's is [w_2j+1.c0, w_2j+1.c1], c2's is [w_2j.c2, w_2j+1.c2].

# Out: xmm0, xmm1, xmm2 = the sums of the clmuls of c0, c1, c2 by k.

vpxorq      %zmm0, %zmm0, %zmm0
vpxorq      %zmm1, %zmm1, %zmm1
vpxorq      %zmm2, %zmm2, %zmm2
testq       %rdx, %rdx
je          2f

# Block j of zmm3 is [k_2j, k_2j+1]: each product takes w_2j by k_2j and w_2j+1 by k_2j+1.
1:
vmovdqu32   (%rsi), %zmm3
vmovdqu32   (%rdi), %zmm4
vmovdqu32   64(%rdi), %zmm5
vmovdqu32   128(%rdi), %zmm6
vpclmulqdq  $0x00, %zmm3, %zmm4, %zmm7
vpclmulqdq  $0x10, %zmm3, %zmm5, %zmm8
vpclmulqdq  $0x01, %zmm3, %zmm4, %zmm9
vpclmulqdq  $0x11, %zmm3, %zmm5, %zmm10
vpclmulqdq  $0x00, %zmm3, %zmm6, %zmm11
vpclmulqdq  $0x11, %zmm3, %zmm6, %zmm12
vpternlogq  $0x96, %zmm8, %zmm7, %zmm0
vpternlogq  $0x96, %zmm10, %zmm9, %zmm1
vpternlogq  $0x96, %zmm12, %zmm11, %zmm2
addq        $192, %rdi
addq        $64, %rsi
decq        %rdx
jne         1b
2:

# Block 0 of each sum becomes the sum of its four blocks.
vshufi64x2  $0x4e, %zmm0, %zmm0, %zmm3
vshufi64x2  $0x4e, %zmm1, %zmm1, %zmm4
vshufi64x2  $0x4e, %zmm2, %zmm2, %zmm5
vpxorq      %zmm3, %zmm0, %zmm0
vpxorq      %zmm4, %zmm1, %zmm1
vpxorq      %zmm5, %zmm2, %zmm2
vshufi64x2  $0x01, %zmm0, %zmm0, %zmm3
vshufi64x2  $0x01, %zmm1, %zmm1, %zmm4
vshufi64x2  $0x01, %zmm2, %zmm2, %zmm5
vpxorq      %zmm3, %zmm0, %zmm0
vpxorq      %zmm4, %zmm1, %zmm1
vpxorq      %zmm5, %zmm2, %zmm2
