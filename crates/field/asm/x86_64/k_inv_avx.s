# K inverse: c = a^(2^64 - 2), by Spec's chain of u_n = a^(2^n - 1): n = 1, 2, 3, 6, 7, 14, 15, 30, 31, 62, 63.

# In:  xmm0 = [a, _], xmm4 = spill table, rdi = the tables: word 256j + 16p + n is (n << 4p)^(2^r), r = 7, 15, 31.

# Out: xmm0 = [c, _].

vmovdqu     %xmm0, %xmm6

# u2 = u1^2 * u1.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm6, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0

# u3 = u2^2 * u1.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm6, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vmovdqu     %xmm0, %xmm7

# u6 = u3^(2^3) * u3.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm7, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0

# u7 = u6^2 * u1.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm6, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vmovdqu     %xmm0, %xmm7

# u14 = u7^(2^7) * u7, the power by table 0.
vmovq       %xmm0, %rax
mov         %rax, %rcx
and         $15, %rcx
mov         0(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $4, %rcx
and         $15, %rcx
mov         128(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $8, %rcx
and         $15, %rcx
xor         256(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $12, %rcx
and         $15, %rcx
xor         384(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $16, %rcx
and         $15, %rcx
xor         512(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $20, %rcx
and         $15, %rcx
xor         640(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $24, %rcx
and         $15, %rcx
xor         768(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $28, %rcx
and         $15, %rcx
xor         896(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $32, %rcx
and         $15, %rcx
xor         1024(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $36, %rcx
and         $15, %rcx
xor         1152(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $40, %rcx
and         $15, %rcx
xor         1280(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $44, %rcx
and         $15, %rcx
xor         1408(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $48, %rcx
and         $15, %rcx
xor         1536(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $52, %rcx
and         $15, %rcx
xor         1664(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $56, %rcx
and         $15, %rcx
xor         1792(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $60, %rcx
and         $15, %rcx
xor         1920(%rdi,%rcx,8), %rsi
xor         %rsi, %rdx
vmovq       %rdx, %xmm0
vpclmulqdq  $0x00, %xmm7, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0

# u15 = u14^2 * u1.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm6, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vmovdqu     %xmm0, %xmm7

# u30 = u15^(2^15) * u15, the power by table 1.
vmovq       %xmm0, %rax
mov         %rax, %rcx
and         $15, %rcx
mov         2048(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $4, %rcx
and         $15, %rcx
mov         2176(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $8, %rcx
and         $15, %rcx
xor         2304(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $12, %rcx
and         $15, %rcx
xor         2432(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $16, %rcx
and         $15, %rcx
xor         2560(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $20, %rcx
and         $15, %rcx
xor         2688(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $24, %rcx
and         $15, %rcx
xor         2816(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $28, %rcx
and         $15, %rcx
xor         2944(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $32, %rcx
and         $15, %rcx
xor         3072(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $36, %rcx
and         $15, %rcx
xor         3200(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $40, %rcx
and         $15, %rcx
xor         3328(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $44, %rcx
and         $15, %rcx
xor         3456(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $48, %rcx
and         $15, %rcx
xor         3584(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $52, %rcx
and         $15, %rcx
xor         3712(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $56, %rcx
and         $15, %rcx
xor         3840(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $60, %rcx
and         $15, %rcx
xor         3968(%rdi,%rcx,8), %rsi
xor         %rsi, %rdx
vmovq       %rdx, %xmm0
vpclmulqdq  $0x00, %xmm7, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0

# u31 = u30^2 * u1.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm6, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vmovdqu     %xmm0, %xmm7

# u62 = u31^(2^31) * u31, the power by table 2.
vmovq       %xmm0, %rax
mov         %rax, %rcx
and         $15, %rcx
mov         4096(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $4, %rcx
and         $15, %rcx
mov         4224(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $8, %rcx
and         $15, %rcx
xor         4352(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $12, %rcx
and         $15, %rcx
xor         4480(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $16, %rcx
and         $15, %rcx
xor         4608(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $20, %rcx
and         $15, %rcx
xor         4736(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $24, %rcx
and         $15, %rcx
xor         4864(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $28, %rcx
and         $15, %rcx
xor         4992(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $32, %rcx
and         $15, %rcx
xor         5120(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $36, %rcx
and         $15, %rcx
xor         5248(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $40, %rcx
and         $15, %rcx
xor         5376(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $44, %rcx
and         $15, %rcx
xor         5504(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $48, %rcx
and         $15, %rcx
xor         5632(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $52, %rcx
and         $15, %rcx
xor         5760(%rdi,%rcx,8), %rsi
mov         %rax, %rcx
shr         $56, %rcx
and         $15, %rcx
xor         5888(%rdi,%rcx,8), %rdx
mov         %rax, %rcx
shr         $60, %rcx
and         $15, %rcx
xor         6016(%rdi,%rcx,8), %rsi
xor         %rsi, %rdx
vmovq       %rdx, %xmm0
vpclmulqdq  $0x00, %xmm7, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0

# u63 = u62^2 * u1.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
vpclmulqdq  $0x00, %xmm6, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0

# The inverse: u63^2.
vpclmulqdq  $0x00, %xmm0, %xmm0, %xmm2
vpunpckhqdq %xmm2, %xmm2, %xmm3
vpsrlq      $60, %xmm3, %xmm1
vpshufb     %xmm1, %xmm4, %xmm1
vpsllq      $1, %xmm3, %xmm5
vpxor       %xmm5, %xmm3, %xmm3
vpsllq      $3, %xmm3, %xmm5
vpxor       %xmm2, %xmm1, %xmm1
vpxor       %xmm3, %xmm1, %xmm1
vpxor       %xmm5, %xmm1, %xmm0
