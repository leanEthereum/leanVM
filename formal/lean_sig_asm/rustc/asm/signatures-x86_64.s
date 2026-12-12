	.att_syntax
	.file	"signatures.2a34a834e9d96c0-cgu.0"
	.section	.text._RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind,"ax",@progbits
	.p2align	4
	.type	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind,@function
_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind:
.Lfunc_begin0:
	.cfi_startproc
	#APP

	ud2

	#NO_APP
	ud2
.Lfunc_end0:
	.size	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind, .Lfunc_end0-_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
	.cfi_endproc

	.section	.text.bcmp,"ax",@progbits
	.globl	bcmp
	.p2align	4
	.type	bcmp,@function
bcmp:
.Lfunc_begin1:
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB1_5
	xorl	%eax, %eax
	.p2align	4
.LBB1_2:
	movzbl	(%rdi,%rax), %ecx
	cmpb	(%rsi,%rax), %cl
	jne	.LBB1_6
	incq	%rax
	#APP
	#NO_APP
	cmpq	%rax, %rdx
	jne	.LBB1_2
.LBB1_5:
	xorl	%eax, %eax
	retq
.LBB1_6:
	movl	$1, %eax
	retq
.Lfunc_end1:
	.size	bcmp, .Lfunc_end1-bcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	4
	.type	memcpy,@function
memcpy:
.Lfunc_begin2:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%esi, %ecx
	orl	%eax, %ecx
	movl	%edx, %edi
	orl	%ecx, %edi
	testb	$7, %dil
	je	.LBB2_4
	testq	%rdx, %rdx
	je	.LBB2_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB2_3:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB2_3
	jmp	.LBB2_7
.LBB2_4:
	testq	%rdx, %rdx
	je	.LBB2_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB2_6:
	movq	(%rsi,%rcx), %rdi
	movq	%rdi, (%rax,%rcx)
	addq	$8, %rcx
	#APP
	#NO_APP
	cmpq	%rdx, %rcx
	jb	.LBB2_6
.LBB2_7:
	retq
.Lfunc_end2:
	.size	memcpy, .Lfunc_end2-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	4
	.type	memset,@function
memset:
.Lfunc_begin3:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%edx, %ecx
	orl	%eax, %ecx
	testb	$7, %cl
	je	.LBB3_4
	testq	%rdx, %rdx
	je	.LBB3_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB3_3:
	movb	%sil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB3_3
	jmp	.LBB3_7
.LBB3_4:
	testq	%rdx, %rdx
	je	.LBB3_7
	movzbl	%sil, %esi
	movabsq	$72340172838076673, %rcx
	imulq	%rsi, %rcx
	xorl	%esi, %esi
	.p2align	4
.LBB3_6:
	movq	%rcx, (%rax,%rsi)
	addq	$8, %rsi
	#APP
	#NO_APP
	cmpq	%rdx, %rsi
	jb	.LBB3_6
.LBB3_7:
	retq
.Lfunc_end3:
	.size	memset, .Lfunc_end3-memset
	.cfi_endproc

	.section	.text.sphincs_verify,"ax",@progbits
	.globl	sphincs_verify
	.p2align	4
	.type	sphincs_verify,@function
sphincs_verify:
.Lfunc_begin4:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$2056, %rsp
	.cfi_def_cfa_offset 14400
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbp
	movq	%rsi, 32(%rsp)
	movzwl	34(%rdi), %eax
	movw	%ax, 74(%rsp)
	movq	18(%rdi), %rax
	movq	26(%rdi), %rcx
	movq	%rcx, 66(%rsp)
	movq	%rax, 58(%rsp)
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	%rax, 40(%rsp)
	movq	%rcx, 48(%rsp)
	movzwl	16(%rdi), %eax
	movw	%ax, 56(%rsp)
	leaq	138(%rsp), %r15
	xorl	%r13d, %r13d
	leaq	120(%rsp), %r14
	.p2align	4
.LBB4_1:
	movzwl	34(%rbp,%r13), %eax
	leaq	8876(%rsp), %rdx
	movw	%ax, 16(%rdx)
	movq	18(%rbp,%r13), %rax
	movq	26(%rbp,%r13), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	movzwl	52(%rbp,%r13), %eax
	movw	%ax, 136(%rsp)
	movq	36(%rbp,%r13), %rax
	movq	44(%rbp,%r13), %rcx
	movq	%rcx, 128(%rsp)
	movq	%rax, 120(%rsp)
	movzwl	70(%rbp,%r13), %eax
	movw	%ax, 16(%r15)
	movq	54(%rbp,%r13), %rax
	movq	62(%rbp,%r13), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	movzwl	88(%rbp,%r13), %eax
	movw	%ax, 34(%r15)
	movq	72(%rbp,%r13), %rax
	movq	80(%rbp,%r13), %rcx
	movq	%rcx, 26(%r15)
	movq	%rax, 18(%r15)
	movzwl	106(%rbp,%r13), %eax
	movw	%ax, 52(%r15)
	movq	90(%rbp,%r13), %rax
	movq	98(%rbp,%r13), %rcx
	movq	%rcx, 44(%r15)
	movq	%rax, 36(%r15)
	movzwl	124(%rbp,%r13), %eax
	movw	%ax, 70(%r15)
	movq	108(%rbp,%r13), %rax
	movq	116(%rbp,%r13), %rcx
	movq	%rcx, 62(%r15)
	movq	%rax, 54(%r15)
	movzwl	142(%rbp,%r13), %eax
	movw	%ax, 88(%r15)
	movq	126(%rbp,%r13), %rax
	movq	134(%rbp,%r13), %rcx
	movq	%rcx, 80(%r15)
	movq	%rax, 72(%r15)
	movzwl	160(%rbp,%r13), %eax
	movw	%ax, 106(%r15)
	movq	144(%rbp,%r13), %rax
	movq	152(%rbp,%r13), %rcx
	movq	%rcx, 98(%r15)
	movq	%rax, 90(%r15)
	movzwl	178(%rbp,%r13), %eax
	movw	%ax, 124(%r15)
	movq	162(%rbp,%r13), %rax
	movq	170(%rbp,%r13), %rcx
	movq	%rcx, 116(%r15)
	movq	%rax, 108(%r15)
	movzwl	196(%rbp,%r13), %eax
	movw	%ax, 142(%r15)
	movq	180(%rbp,%r13), %rax
	movq	188(%rbp,%r13), %rcx
	movq	%rcx, 134(%r15)
	movq	%rax, 126(%r15)
	movzwl	214(%rbp,%r13), %eax
	movw	%ax, 160(%r15)
	movq	198(%rbp,%r13), %rax
	movq	206(%rbp,%r13), %rcx
	movq	%rcx, 152(%r15)
	movq	%rax, 144(%r15)
	movl	$180, %edx
	leaq	8696(%rsp), %r12
	movq	%r12, %rdi
	movq	%r14, %rsi
	movq	memcpy@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movl	$198, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	*%rbx
	leaq	(%rsp,%r13), %rdi
	addq	$2000, %rdi
	movl	$198, %edx
	movq	%r14, %rsi
	callq	*%rbx
	addq	$198, %r13
	cmpq	$3168, %r13
	jne	.LBB4_1
	leaq	938(%rsp), %rdi
	xorl	%r12d, %r12d
	movl	$414, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	3186(%rbp), %eax
	movl	%eax, 24(%rsp)
	movzwl	3206(%rbp), %eax
	movw	%ax, 136(%rsp)
	movq	3190(%rbp), %rax
	movq	3198(%rbp), %rcx
	movq	%rcx, 128(%rsp)
	movq	%rax, 120(%rsp)
	movzwl	3224(%rbp), %eax
	movw	%ax, 154(%rsp)
	movq	3208(%rbp), %rax
	movq	3216(%rbp), %rcx
	movq	%rcx, 146(%rsp)
	movq	%rax, 138(%rsp)
	movzwl	3242(%rbp), %eax
	movw	%ax, 172(%rsp)
	movq	3226(%rbp), %rax
	movq	3234(%rbp), %rcx
	movq	%rcx, 164(%rsp)
	movq	%rax, 156(%rsp)
	movq	3244(%rbp), %rax
	movq	3252(%rbp), %rcx
	movq	%rax, 174(%rsp)
	movq	%rcx, 182(%rsp)
	movzwl	3260(%rbp), %eax
	movw	%ax, 190(%rsp)
	movq	3262(%rbp), %rax
	movq	3270(%rbp), %rcx
	movq	%rcx, 200(%rsp)
	movzwl	3278(%rbp), %ecx
	movw	%cx, 208(%rsp)
	movq	%rax, 192(%rsp)
	movq	3280(%rbp), %rax
	movq	3288(%rbp), %rcx
	movq	%rax, 210(%rsp)
	movq	%rcx, 218(%rsp)
	movzwl	3296(%rbp), %eax
	movw	%ax, 226(%rsp)
	movq	3298(%rbp), %rax
	movq	3306(%rbp), %rcx
	movq	%rax, 228(%rsp)
	movq	%rcx, 236(%rsp)
	movzwl	3314(%rbp), %eax
	movw	%ax, 244(%rsp)
	movq	3316(%rbp), %rax
	movq	3324(%rbp), %rcx
	movq	%rax, 246(%rsp)
	movzwl	3332(%rbp), %eax
	movw	%ax, 262(%rsp)
	movq	%rcx, 254(%rsp)
	movzwl	3350(%rbp), %eax
	movw	%ax, 280(%rsp)
	movq	3334(%rbp), %rax
	movq	3342(%rbp), %rcx
	movq	%rcx, 272(%rsp)
	movq	%rax, 264(%rsp)
	movq	3352(%rbp), %rax
	movq	3360(%rbp), %rcx
	movq	%rax, 282(%rsp)
	movq	%rcx, 290(%rsp)
	movzwl	3368(%rbp), %eax
	movw	%ax, 298(%rsp)
	movq	3370(%rbp), %rax
	movq	3378(%rbp), %rcx
	movq	%rax, 300(%rsp)
	movq	%rcx, 308(%rsp)
	movzwl	3386(%rbp), %eax
	movw	%ax, 316(%rsp)
	movq	3388(%rbp), %rax
	movq	3396(%rbp), %rcx
	movq	%rax, 318(%rsp)
	movq	%rcx, 326(%rsp)
	movzwl	3404(%rbp), %eax
	movw	%ax, 334(%rsp)
	movq	3406(%rbp), %rax
	movq	3414(%rbp), %rcx
	movq	%rax, 336(%rsp)
	movq	%rcx, 344(%rsp)
	movzwl	3422(%rbp), %eax
	movw	%ax, 352(%rsp)
	movq	3424(%rbp), %rax
	movq	3432(%rbp), %rcx
	movq	%rax, 354(%rsp)
	movzwl	3440(%rbp), %eax
	movw	%ax, 370(%rsp)
	movq	%rcx, 362(%rsp)
	movzwl	3458(%rbp), %eax
	movw	%ax, 388(%rsp)
	movq	3442(%rbp), %rax
	movq	3450(%rbp), %rcx
	movq	%rcx, 380(%rsp)
	movq	%rax, 372(%rsp)
	movq	3460(%rbp), %rax
	movq	3468(%rbp), %rcx
	movq	%rax, 390(%rsp)
	movq	%rcx, 398(%rsp)
	movzwl	3476(%rbp), %eax
	movw	%ax, 406(%rsp)
	movq	3478(%rbp), %rax
	movq	3486(%rbp), %rcx
	movq	%rax, 408(%rsp)
	movq	%rcx, 416(%rsp)
	movzwl	3494(%rbp), %eax
	movw	%ax, 424(%rsp)
	movq	3496(%rbp), %rax
	movq	3504(%rbp), %rcx
	movq	%rax, 426(%rsp)
	movq	%rcx, 434(%rsp)
	movzwl	3512(%rbp), %eax
	movw	%ax, 442(%rsp)
	movq	3514(%rbp), %rax
	movq	3522(%rbp), %rcx
	movq	%rax, 444(%rsp)
	movq	%rcx, 452(%rsp)
	movzwl	3530(%rbp), %eax
	movw	%ax, 460(%rsp)
	movq	3532(%rbp), %rax
	movq	3540(%rbp), %rcx
	movq	%rax, 462(%rsp)
	movzwl	3548(%rbp), %eax
	movw	%ax, 478(%rsp)
	movq	%rcx, 470(%rsp)
	movzwl	3566(%rbp), %eax
	movw	%ax, 496(%rsp)
	movq	3550(%rbp), %rax
	movq	3558(%rbp), %rcx
	movq	%rcx, 488(%rsp)
	movq	%rax, 480(%rsp)
	movq	3568(%rbp), %rax
	movq	3576(%rbp), %rcx
	movq	%rax, 498(%rsp)
	movq	%rcx, 506(%rsp)
	movzwl	3584(%rbp), %eax
	movw	%ax, 514(%rsp)
	movq	3586(%rbp), %rax
	movq	3594(%rbp), %rcx
	movq	%rax, 516(%rsp)
	movq	%rcx, 524(%rsp)
	movzwl	3602(%rbp), %eax
	movw	%ax, 532(%rsp)
	movq	3604(%rbp), %rax
	movq	3612(%rbp), %rcx
	movq	%rax, 534(%rsp)
	movq	%rcx, 542(%rsp)
	movzwl	3620(%rbp), %eax
	movw	%ax, 550(%rsp)
	movq	3622(%rbp), %rax
	movq	3630(%rbp), %rcx
	movq	%rax, 552(%rsp)
	movq	%rcx, 560(%rsp)
	movzwl	3638(%rbp), %eax
	movw	%ax, 568(%rsp)
	movq	3640(%rbp), %rax
	movq	3648(%rbp), %rcx
	movq	%rax, 570(%rsp)
	movzwl	3656(%rbp), %eax
	movw	%ax, 586(%rsp)
	movq	%rcx, 578(%rsp)
	movzwl	3674(%rbp), %eax
	movw	%ax, 604(%rsp)
	movq	3658(%rbp), %rax
	movq	3666(%rbp), %rcx
	movq	%rcx, 596(%rsp)
	movq	%rax, 588(%rsp)
	movq	3676(%rbp), %rax
	movq	3684(%rbp), %rcx
	movq	%rax, 606(%rsp)
	movq	%rcx, 614(%rsp)
	movzwl	3692(%rbp), %eax
	movw	%ax, 622(%rsp)
	movq	3694(%rbp), %rax
	movq	3702(%rbp), %rcx
	movq	%rax, 624(%rsp)
	movq	%rcx, 632(%rsp)
	movzwl	3710(%rbp), %eax
	movw	%ax, 640(%rsp)
	movq	3712(%rbp), %rax
	movq	3720(%rbp), %rcx
	movq	%rax, 642(%rsp)
	movq	%rcx, 650(%rsp)
	movzwl	3728(%rbp), %eax
	movw	%ax, 658(%rsp)
	movq	3730(%rbp), %rax
	movq	3738(%rbp), %rcx
	movq	%rax, 660(%rsp)
	movq	%rcx, 668(%rsp)
	movzwl	3746(%rbp), %eax
	movw	%ax, 676(%rsp)
	movq	3748(%rbp), %rax
	movq	3756(%rbp), %rcx
	movq	%rax, 678(%rsp)
	movzwl	3764(%rbp), %eax
	movw	%ax, 694(%rsp)
	movq	%rcx, 686(%rsp)
	movzwl	3782(%rbp), %eax
	movw	%ax, 712(%rsp)
	movq	3766(%rbp), %rax
	movq	3774(%rbp), %rcx
	movq	%rcx, 704(%rsp)
	movq	%rax, 696(%rsp)
	movq	3784(%rbp), %rax
	movq	3792(%rbp), %rcx
	movq	%rax, 714(%rsp)
	movq	%rcx, 722(%rsp)
	movzwl	3800(%rbp), %eax
	movw	%ax, 730(%rsp)
	movq	3802(%rbp), %rax
	movq	3810(%rbp), %rcx
	movq	%rax, 732(%rsp)
	movq	%rcx, 740(%rsp)
	movzwl	3818(%rbp), %eax
	movw	%ax, 748(%rsp)
	movq	3820(%rbp), %rax
	movq	3828(%rbp), %rcx
	movq	%rax, 750(%rsp)
	movq	%rcx, 758(%rsp)
	movzwl	3836(%rbp), %eax
	movw	%ax, 766(%rsp)
	leaq	1352(%rsp), %rbx
	leaq	120(%rsp), %rsi
	movl	$648, %edx
	movq	%rbx, %rdi
	movq	memcpy@GOTPCREL(%rip), %r15
	callq	*%r15
	movzwl	3854(%rbp), %eax
	movw	%ax, 864(%rsp)
	movq	3838(%rbp), %rax
	movq	3846(%rbp), %rcx
	movq	%rcx, 856(%rsp)
	movq	%rax, 848(%rsp)
	movzwl	3872(%rbp), %eax
	movw	%ax, 882(%rsp)
	movq	3856(%rbp), %rax
	movq	3864(%rbp), %rcx
	movq	%rcx, 874(%rsp)
	movq	%rax, 866(%rsp)
	movzwl	3890(%rbp), %eax
	movw	%ax, 900(%rsp)
	movq	3874(%rbp), %rax
	movq	3882(%rbp), %rcx
	movq	%rcx, 892(%rsp)
	movq	%rax, 884(%rsp)
	movq	3892(%rbp), %rax
	movq	3900(%rbp), %rcx
	movq	%rax, 902(%rsp)
	movq	%rcx, 910(%rsp)
	movzwl	3908(%rbp), %eax
	movw	%ax, 918(%rsp)
	movq	3910(%rbp), %rax
	movq	3918(%rbp), %rcx
	movq	%rax, 920(%rsp)
	movq	%rcx, 928(%rsp)
	movzwl	3926(%rbp), %eax
	movw	%ax, 936(%rsp)
	leaq	7400(%rsp), %r13
	movl	$648, %edx
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	leaq	6752(%rsp), %rbx
	movl	$648, %edx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	leaq	5168(%rsp), %r14
	movl	$648, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	leaq	8048(%rsp), %rbx
	movl	$648, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	*%r15
	leaq	5816(%rsp), %rdi
	movl	$648, %edx
	movq	%rbx, %rsi
	callq	*%r15
	movl	3928(%rbp), %eax
	movl	%eax, 8(%rsp)
	movzwl	3948(%rbp), %eax
	movw	%ax, 136(%rsp)
	movq	3932(%rbp), %rax
	movq	3940(%rbp), %rcx
	movq	%rcx, 128(%rsp)
	movq	%rax, 120(%rsp)
	movzwl	3966(%rbp), %eax
	movw	%ax, 154(%rsp)
	movq	3950(%rbp), %rax
	movq	3958(%rbp), %rcx
	movq	%rcx, 146(%rsp)
	movq	%rax, 138(%rsp)
	movzwl	3984(%rbp), %eax
	movw	%ax, 172(%rsp)
	movq	3968(%rbp), %rax
	movq	3976(%rbp), %rcx
	movq	%rcx, 164(%rsp)
	movq	%rax, 156(%rsp)
	movq	3986(%rbp), %rax
	movq	3994(%rbp), %rcx
	movq	%rax, 174(%rsp)
	movq	%rcx, 182(%rsp)
	movzwl	4002(%rbp), %eax
	movw	%ax, 190(%rsp)
	movq	4004(%rbp), %rax
	movq	4012(%rbp), %rcx
	movq	%rcx, 200(%rsp)
	movzwl	4020(%rbp), %ecx
	movw	%cx, 208(%rsp)
	movq	%rax, 192(%rsp)
	movq	4022(%rbp), %rax
	movq	4030(%rbp), %rcx
	movq	%rax, 210(%rsp)
	movq	%rcx, 218(%rsp)
	movzwl	4038(%rbp), %eax
	movw	%ax, 226(%rsp)
	movq	4040(%rbp), %rax
	movq	4048(%rbp), %rcx
	movq	%rax, 228(%rsp)
	movq	%rcx, 236(%rsp)
	movzwl	4056(%rbp), %eax
	movw	%ax, 244(%rsp)
	movq	4058(%rbp), %rax
	movq	4066(%rbp), %rcx
	movq	%rax, 246(%rsp)
	movzwl	4074(%rbp), %eax
	movw	%ax, 262(%rsp)
	movq	%rcx, 254(%rsp)
	movzwl	4092(%rbp), %eax
	movw	%ax, 280(%rsp)
	movq	4076(%rbp), %rax
	movq	4084(%rbp), %rcx
	movq	%rcx, 272(%rsp)
	movq	%rax, 264(%rsp)
	movq	4094(%rbp), %rax
	movq	4102(%rbp), %rcx
	movq	%rax, 282(%rsp)
	movq	%rcx, 290(%rsp)
	movzwl	4110(%rbp), %eax
	movw	%ax, 298(%rsp)
	movq	4112(%rbp), %rax
	movq	4120(%rbp), %rcx
	movq	%rax, 300(%rsp)
	movq	%rcx, 308(%rsp)
	movzwl	4128(%rbp), %eax
	movw	%ax, 316(%rsp)
	movq	4130(%rbp), %rax
	movq	4138(%rbp), %rcx
	movq	%rax, 318(%rsp)
	movq	%rcx, 326(%rsp)
	movzwl	4146(%rbp), %eax
	movw	%ax, 334(%rsp)
	movq	4148(%rbp), %rax
	movq	4156(%rbp), %rcx
	movq	%rax, 336(%rsp)
	movq	%rcx, 344(%rsp)
	movzwl	4164(%rbp), %eax
	movw	%ax, 352(%rsp)
	movq	4166(%rbp), %rax
	movq	4174(%rbp), %rcx
	movq	%rax, 354(%rsp)
	movzwl	4182(%rbp), %eax
	movw	%ax, 370(%rsp)
	movq	%rcx, 362(%rsp)
	movzwl	4200(%rbp), %eax
	movw	%ax, 388(%rsp)
	movq	4184(%rbp), %rax
	movq	4192(%rbp), %rcx
	movq	%rcx, 380(%rsp)
	movq	%rax, 372(%rsp)
	movq	4202(%rbp), %rax
	movq	4210(%rbp), %rcx
	movq	%rax, 390(%rsp)
	movq	%rcx, 398(%rsp)
	movzwl	4218(%rbp), %eax
	movw	%ax, 406(%rsp)
	movq	4220(%rbp), %rax
	movq	4228(%rbp), %rcx
	movq	%rax, 408(%rsp)
	movq	%rcx, 416(%rsp)
	movzwl	4236(%rbp), %eax
	movw	%ax, 424(%rsp)
	movq	4238(%rbp), %rax
	movq	4246(%rbp), %rcx
	movq	%rax, 426(%rsp)
	movq	%rcx, 434(%rsp)
	movzwl	4254(%rbp), %eax
	movw	%ax, 442(%rsp)
	movq	4256(%rbp), %rax
	movq	4264(%rbp), %rcx
	movq	%rax, 444(%rsp)
	movq	%rcx, 452(%rsp)
	movzwl	4272(%rbp), %eax
	movw	%ax, 460(%rsp)
	movq	4274(%rbp), %rax
	movq	4282(%rbp), %rcx
	movq	%rax, 462(%rsp)
	movzwl	4290(%rbp), %eax
	movw	%ax, 478(%rsp)
	movq	%rcx, 470(%rsp)
	movzwl	4308(%rbp), %eax
	movw	%ax, 496(%rsp)
	movq	4292(%rbp), %rax
	movq	4300(%rbp), %rcx
	movq	%rcx, 488(%rsp)
	movq	%rax, 480(%rsp)
	movq	4310(%rbp), %rax
	movq	4318(%rbp), %rcx
	movq	%rax, 498(%rsp)
	movq	%rcx, 506(%rsp)
	movzwl	4326(%rbp), %eax
	movw	%ax, 514(%rsp)
	movq	4328(%rbp), %rax
	movq	4336(%rbp), %rcx
	movq	%rax, 516(%rsp)
	movq	%rcx, 524(%rsp)
	movzwl	4344(%rbp), %eax
	movw	%ax, 532(%rsp)
	movq	4346(%rbp), %rax
	movq	4354(%rbp), %rcx
	movq	%rax, 534(%rsp)
	movq	%rcx, 542(%rsp)
	movzwl	4362(%rbp), %eax
	movw	%ax, 550(%rsp)
	movq	4364(%rbp), %rax
	movq	4372(%rbp), %rcx
	movq	%rax, 552(%rsp)
	movq	%rcx, 560(%rsp)
	movzwl	4380(%rbp), %eax
	movw	%ax, 568(%rsp)
	movq	4382(%rbp), %rax
	movq	4390(%rbp), %rcx
	movq	%rax, 570(%rsp)
	movzwl	4398(%rbp), %eax
	movw	%ax, 586(%rsp)
	movq	%rcx, 578(%rsp)
	movzwl	4416(%rbp), %eax
	movw	%ax, 604(%rsp)
	movq	4400(%rbp), %rax
	movq	4408(%rbp), %rcx
	movq	%rcx, 596(%rsp)
	movq	%rax, 588(%rsp)
	movq	4418(%rbp), %rax
	movq	4426(%rbp), %rcx
	movq	%rax, 606(%rsp)
	movq	%rcx, 614(%rsp)
	movzwl	4434(%rbp), %eax
	movw	%ax, 622(%rsp)
	movq	4436(%rbp), %rax
	movq	4444(%rbp), %rcx
	movq	%rax, 624(%rsp)
	movq	%rcx, 632(%rsp)
	movzwl	4452(%rbp), %eax
	movw	%ax, 640(%rsp)
	movq	4454(%rbp), %rax
	movq	4462(%rbp), %rcx
	movq	%rax, 642(%rsp)
	movq	%rcx, 650(%rsp)
	movzwl	4470(%rbp), %eax
	movw	%ax, 658(%rsp)
	movq	4472(%rbp), %rax
	movq	4480(%rbp), %rcx
	movq	%rax, 660(%rsp)
	movq	%rcx, 668(%rsp)
	movzwl	4488(%rbp), %eax
	movw	%ax, 676(%rsp)
	movq	4490(%rbp), %rax
	movq	4498(%rbp), %rcx
	movq	%rax, 678(%rsp)
	movzwl	4506(%rbp), %eax
	movw	%ax, 694(%rsp)
	movq	%rcx, 686(%rsp)
	movzwl	4524(%rbp), %eax
	movw	%ax, 712(%rsp)
	movq	4508(%rbp), %rax
	movq	4516(%rbp), %rcx
	movq	%rcx, 704(%rsp)
	movq	%rax, 696(%rsp)
	movq	4526(%rbp), %rax
	movq	4534(%rbp), %rcx
	movq	%rax, 714(%rsp)
	movq	%rcx, 722(%rsp)
	movzwl	4542(%rbp), %eax
	movw	%ax, 730(%rsp)
	movq	4544(%rbp), %rax
	movq	4552(%rbp), %rcx
	movq	%rax, 732(%rsp)
	movq	%rcx, 740(%rsp)
	movzwl	4560(%rbp), %eax
	movw	%ax, 748(%rsp)
	movq	4562(%rbp), %rax
	movq	4570(%rbp), %rcx
	movq	%rax, 750(%rsp)
	movq	%rcx, 758(%rsp)
	movzwl	4578(%rbp), %eax
	movw	%ax, 766(%rsp)
	movl	$648, %edx
	leaq	1352(%rsp), %r14
	movq	%r14, %rdi
	leaq	120(%rsp), %rsi
	callq	*%r15
	movzwl	4596(%rbp), %eax
	movw	%ax, 954(%rsp)
	movq	4580(%rbp), %rax
	movq	4588(%rbp), %rcx
	movq	%rcx, 946(%rsp)
	movq	%rax, 938(%rsp)
	movzwl	4614(%rbp), %eax
	movw	%ax, 972(%rsp)
	movq	4598(%rbp), %rax
	movq	4606(%rbp), %rcx
	movq	%rcx, 964(%rsp)
	movq	%rax, 956(%rsp)
	movzwl	4632(%rbp), %eax
	movw	%ax, 990(%rsp)
	movq	4616(%rbp), %rax
	movq	4624(%rbp), %rcx
	movq	%rcx, 982(%rsp)
	movq	%rax, 974(%rsp)
	movq	4634(%rbp), %rax
	movq	4642(%rbp), %rcx
	movq	%rax, 992(%rsp)
	movq	%rcx, 1000(%rsp)
	movzwl	4650(%rbp), %eax
	movw	%ax, 1008(%rsp)
	movq	4652(%rbp), %rax
	movq	4660(%rbp), %rcx
	movq	%rax, 1010(%rsp)
	movq	%rcx, 1018(%rsp)
	movzwl	4668(%rbp), %eax
	movw	%ax, 1026(%rsp)
	movl	$648, %edx
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movl	$648, %edx
	leaq	6752(%rsp), %r14
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	*%r15
	movl	$648, %edx
	leaq	5168(%rsp), %r13
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movl	$648, %edx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	leaq	13020(%rsp), %rdi
	movl	$648, %edx
	movq	%rbx, %rsi
	callq	*%r15
	movl	4670(%rbp), %eax
	movl	%eax, 16(%rsp)
	movzwl	4690(%rbp), %eax
	movw	%ax, 136(%rsp)
	movq	4674(%rbp), %rax
	movq	4682(%rbp), %rcx
	movq	%rcx, 128(%rsp)
	movq	%rax, 120(%rsp)
	movzwl	4708(%rbp), %eax
	movw	%ax, 154(%rsp)
	movq	4692(%rbp), %rax
	movq	4700(%rbp), %rcx
	movq	%rcx, 146(%rsp)
	movq	%rax, 138(%rsp)
	movzwl	4726(%rbp), %eax
	movw	%ax, 172(%rsp)
	movq	4710(%rbp), %rax
	movq	4718(%rbp), %rcx
	movq	%rcx, 164(%rsp)
	movq	%rax, 156(%rsp)
	movq	4728(%rbp), %rax
	movq	4736(%rbp), %rcx
	movq	%rax, 174(%rsp)
	movq	%rcx, 182(%rsp)
	movzwl	4744(%rbp), %eax
	movw	%ax, 190(%rsp)
	movq	4746(%rbp), %rax
	movq	4754(%rbp), %rcx
	movq	%rcx, 200(%rsp)
	movzwl	4762(%rbp), %ecx
	movw	%cx, 208(%rsp)
	movq	%rax, 192(%rsp)
	movq	4764(%rbp), %rax
	movq	4772(%rbp), %rcx
	movq	%rax, 210(%rsp)
	movq	%rcx, 218(%rsp)
	movzwl	4780(%rbp), %eax
	movw	%ax, 226(%rsp)
	movq	4782(%rbp), %rax
	movq	4790(%rbp), %rcx
	movq	%rax, 228(%rsp)
	movq	%rcx, 236(%rsp)
	movzwl	4798(%rbp), %eax
	movw	%ax, 244(%rsp)
	movq	4800(%rbp), %rax
	movq	4808(%rbp), %rcx
	movq	%rax, 246(%rsp)
	movzwl	4816(%rbp), %eax
	movw	%ax, 262(%rsp)
	movq	%rcx, 254(%rsp)
	movzwl	4834(%rbp), %eax
	movw	%ax, 280(%rsp)
	movq	4818(%rbp), %rax
	movq	4826(%rbp), %rcx
	movq	%rcx, 272(%rsp)
	movq	%rax, 264(%rsp)
	movq	4836(%rbp), %rax
	movq	4844(%rbp), %rcx
	movq	%rax, 282(%rsp)
	movq	%rcx, 290(%rsp)
	movzwl	4852(%rbp), %eax
	movw	%ax, 298(%rsp)
	movq	4854(%rbp), %rax
	movq	4862(%rbp), %rcx
	movq	%rax, 300(%rsp)
	movq	%rcx, 308(%rsp)
	movzwl	4870(%rbp), %eax
	movw	%ax, 316(%rsp)
	movq	4872(%rbp), %rax
	movq	4880(%rbp), %rcx
	movq	%rax, 318(%rsp)
	movq	%rcx, 326(%rsp)
	movzwl	4888(%rbp), %eax
	movw	%ax, 334(%rsp)
	movq	4890(%rbp), %rax
	movq	4898(%rbp), %rcx
	movq	%rax, 336(%rsp)
	movq	%rcx, 344(%rsp)
	movzwl	4906(%rbp), %eax
	movw	%ax, 352(%rsp)
	movq	4908(%rbp), %rax
	movq	4916(%rbp), %rcx
	movq	%rax, 354(%rsp)
	movzwl	4924(%rbp), %eax
	movw	%ax, 370(%rsp)
	movq	%rcx, 362(%rsp)
	movzwl	4942(%rbp), %eax
	movw	%ax, 388(%rsp)
	movq	4926(%rbp), %rax
	movq	4934(%rbp), %rcx
	movq	%rcx, 380(%rsp)
	movq	%rax, 372(%rsp)
	movq	4944(%rbp), %rax
	movq	4952(%rbp), %rcx
	movq	%rax, 390(%rsp)
	movq	%rcx, 398(%rsp)
	movzwl	4960(%rbp), %eax
	movw	%ax, 406(%rsp)
	movq	4962(%rbp), %rax
	movq	4970(%rbp), %rcx
	movq	%rax, 408(%rsp)
	movq	%rcx, 416(%rsp)
	movzwl	4978(%rbp), %eax
	movw	%ax, 424(%rsp)
	movq	4980(%rbp), %rax
	movq	4988(%rbp), %rcx
	movq	%rax, 426(%rsp)
	movq	%rcx, 434(%rsp)
	movzwl	4996(%rbp), %eax
	movw	%ax, 442(%rsp)
	movq	4998(%rbp), %rax
	movq	5006(%rbp), %rcx
	movq	%rax, 444(%rsp)
	movq	%rcx, 452(%rsp)
	movzwl	5014(%rbp), %eax
	movw	%ax, 460(%rsp)
	movq	5016(%rbp), %rax
	movq	5024(%rbp), %rcx
	movq	%rax, 462(%rsp)
	movzwl	5032(%rbp), %eax
	movw	%ax, 478(%rsp)
	movq	%rcx, 470(%rsp)
	movzwl	5050(%rbp), %eax
	movw	%ax, 496(%rsp)
	movq	5034(%rbp), %rax
	movq	5042(%rbp), %rcx
	movq	%rcx, 488(%rsp)
	movq	%rax, 480(%rsp)
	movq	5052(%rbp), %rax
	movq	5060(%rbp), %rcx
	movq	%rax, 498(%rsp)
	movq	%rcx, 506(%rsp)
	movzwl	5068(%rbp), %eax
	movw	%ax, 514(%rsp)
	movq	5070(%rbp), %rax
	movq	5078(%rbp), %rcx
	movq	%rax, 516(%rsp)
	movq	%rcx, 524(%rsp)
	movzwl	5086(%rbp), %eax
	movw	%ax, 532(%rsp)
	movq	5088(%rbp), %rax
	movq	5096(%rbp), %rcx
	movq	%rax, 534(%rsp)
	movq	%rcx, 542(%rsp)
	movzwl	5104(%rbp), %eax
	movw	%ax, 550(%rsp)
	movq	5106(%rbp), %rax
	movq	5114(%rbp), %rcx
	movq	%rax, 552(%rsp)
	movq	%rcx, 560(%rsp)
	movzwl	5122(%rbp), %eax
	movw	%ax, 568(%rsp)
	movq	5124(%rbp), %rax
	movq	5132(%rbp), %rcx
	movq	%rax, 570(%rsp)
	movzwl	5140(%rbp), %eax
	movw	%ax, 586(%rsp)
	movq	%rcx, 578(%rsp)
	movzwl	5158(%rbp), %eax
	movw	%ax, 604(%rsp)
	movq	5142(%rbp), %rax
	movq	5150(%rbp), %rcx
	movq	%rcx, 596(%rsp)
	movq	%rax, 588(%rsp)
	movq	5160(%rbp), %rax
	movq	5168(%rbp), %rcx
	movq	%rax, 606(%rsp)
	movq	%rcx, 614(%rsp)
	movzwl	5176(%rbp), %eax
	movw	%ax, 622(%rsp)
	movq	5178(%rbp), %rax
	movq	5186(%rbp), %rcx
	movq	%rax, 624(%rsp)
	movq	%rcx, 632(%rsp)
	movzwl	5194(%rbp), %eax
	movw	%ax, 640(%rsp)
	movq	5196(%rbp), %rax
	movq	5204(%rbp), %rcx
	movq	%rax, 642(%rsp)
	movq	%rcx, 650(%rsp)
	movzwl	5212(%rbp), %eax
	movw	%ax, 658(%rsp)
	movq	5214(%rbp), %rax
	movq	5222(%rbp), %rcx
	movq	%rax, 660(%rsp)
	movq	%rcx, 668(%rsp)
	movzwl	5230(%rbp), %eax
	movw	%ax, 676(%rsp)
	movq	5232(%rbp), %rax
	movq	5240(%rbp), %rcx
	movq	%rax, 678(%rsp)
	movzwl	5248(%rbp), %eax
	movw	%ax, 694(%rsp)
	movq	%rcx, 686(%rsp)
	movzwl	5266(%rbp), %eax
	movw	%ax, 712(%rsp)
	movq	5250(%rbp), %rax
	movq	5258(%rbp), %rcx
	movq	%rcx, 704(%rsp)
	movq	%rax, 696(%rsp)
	movq	5268(%rbp), %rax
	movq	5276(%rbp), %rcx
	movq	%rax, 714(%rsp)
	movq	%rcx, 722(%rsp)
	movzwl	5284(%rbp), %eax
	movw	%ax, 730(%rsp)
	movq	5286(%rbp), %rax
	movq	5294(%rbp), %rcx
	movq	%rax, 732(%rsp)
	movq	%rcx, 740(%rsp)
	movzwl	5302(%rbp), %eax
	movw	%ax, 748(%rsp)
	movq	5304(%rbp), %rax
	movq	5312(%rbp), %rcx
	movq	%rax, 750(%rsp)
	movq	%rcx, 758(%rsp)
	movzwl	5320(%rbp), %eax
	movw	%ax, 766(%rsp)
	movl	$648, %edx
	leaq	1352(%rsp), %rbx
	movq	%rbx, %rdi
	leaq	120(%rsp), %rsi
	callq	*%r15
	movzwl	5338(%rbp), %eax
	movw	%ax, 1044(%rsp)
	movq	5322(%rbp), %rax
	movq	5330(%rbp), %rcx
	movq	%rcx, 1036(%rsp)
	movq	%rax, 1028(%rsp)
	movzwl	5356(%rbp), %eax
	movw	%ax, 1062(%rsp)
	movq	5340(%rbp), %rax
	movq	5348(%rbp), %rcx
	movq	%rcx, 1054(%rsp)
	movq	%rax, 1046(%rsp)
	movzwl	5374(%rbp), %eax
	movw	%ax, 1080(%rsp)
	movq	5358(%rbp), %rax
	movq	5366(%rbp), %rcx
	movq	%rcx, 1072(%rsp)
	movq	%rax, 1064(%rsp)
	movq	5376(%rbp), %rax
	movq	5384(%rbp), %rcx
	movq	%rax, 1082(%rsp)
	movq	%rcx, 1090(%rsp)
	movzwl	5392(%rbp), %eax
	movw	%ax, 1098(%rsp)
	movq	5394(%rbp), %rax
	movq	5402(%rbp), %rcx
	movq	%rcx, 1108(%rsp)
	movzwl	5410(%rbp), %ecx
	movw	%cx, 1116(%rsp)
	movq	%rax, 1100(%rsp)
	movq	5412(%rbp), %rax
	movq	5420(%rbp), %rcx
	movq	%rax, 1118(%rsp)
	movq	%rcx, 1126(%rsp)
	movzwl	5428(%rbp), %eax
	movw	%ax, 1134(%rsp)
	movq	5430(%rbp), %rax
	movq	5438(%rbp), %rcx
	movq	%rax, 1136(%rsp)
	movq	%rcx, 1144(%rsp)
	movzwl	5446(%rbp), %eax
	movw	%ax, 1152(%rsp)
	movq	5448(%rbp), %rax
	movq	5456(%rbp), %rcx
	movq	%rax, 1154(%rsp)
	movzwl	5464(%rbp), %eax
	movw	%ax, 1170(%rsp)
	movq	%rcx, 1162(%rsp)
	movzwl	5482(%rbp), %eax
	movw	%ax, 1188(%rsp)
	movq	5466(%rbp), %rax
	movq	5474(%rbp), %rcx
	movq	%rcx, 1180(%rsp)
	movq	%rax, 1172(%rsp)
	movq	5484(%rbp), %rax
	movq	5492(%rbp), %rcx
	movq	%rax, 1190(%rsp)
	movq	%rcx, 1198(%rsp)
	movzwl	5500(%rbp), %eax
	movw	%ax, 1206(%rsp)
	movq	5502(%rbp), %rax
	movq	5510(%rbp), %rcx
	movq	%rax, 1208(%rsp)
	movq	%rcx, 1216(%rsp)
	movzwl	5518(%rbp), %eax
	movw	%ax, 1224(%rsp)
	movq	5520(%rbp), %rax
	movq	5528(%rbp), %rcx
	movq	%rax, 1226(%rsp)
	movq	%rcx, 1234(%rsp)
	movzwl	5536(%rbp), %eax
	movw	%ax, 1242(%rsp)
	movq	5538(%rbp), %rax
	movq	5546(%rbp), %rcx
	movq	%rax, 1244(%rsp)
	movq	%rcx, 1252(%rsp)
	movzwl	5554(%rbp), %eax
	movw	%ax, 1260(%rsp)
	movq	5556(%rbp), %rax
	movq	5564(%rbp), %rcx
	movq	%rax, 1262(%rsp)
	movzwl	5572(%rbp), %eax
	movw	%ax, 1278(%rsp)
	movq	%rcx, 1270(%rsp)
	movzwl	5590(%rbp), %eax
	movw	%ax, 1296(%rsp)
	movq	5574(%rbp), %rax
	movq	5582(%rbp), %rcx
	movq	%rcx, 1288(%rsp)
	movq	%rax, 1280(%rsp)
	movq	5592(%rbp), %rax
	movq	5600(%rbp), %rcx
	movq	%rax, 1298(%rsp)
	movq	%rcx, 1306(%rsp)
	movzwl	5608(%rbp), %eax
	movw	%ax, 1314(%rsp)
	movq	5610(%rbp), %rax
	movq	5618(%rbp), %rcx
	movq	%rax, 1316(%rsp)
	movq	%rcx, 1324(%rsp)
	movzwl	5626(%rbp), %eax
	movw	%ax, 1332(%rsp)
	movl	8(%rsp), %eax
	bswapl	%eax
	movl	%eax, 8(%rsp)
	movl	24(%rsp), %r14d
	bswapl	%r14d
	movq	5628(%rbp), %rax
	movq	5636(%rbp), %rcx
	movq	%rax, 1334(%rsp)
	movq	%rcx, 1342(%rsp)
	movzwl	5644(%rbp), %eax
	movw	%ax, 1350(%rsp)
	movl	16(%rsp), %eax
	bswapl	%eax
	movl	%eax, 16(%rsp)
	movl	$648, %edx
	leaq	7400(%rsp), %r13
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	movl	$648, %edx
	leaq	6752(%rsp), %rbx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	movl	$648, %edx
	leaq	5168(%rsp), %r13
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	movl	$648, %edx
	leaq	8048(%rsp), %rdi
	movq	%r13, %rsi
	callq	*%r15
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rax, 14324(%rsp)
	movq	%rcx, 14332(%rsp)
	movzwl	16(%rbp), %eax
	movw	%ax, 14340(%rsp)
	leaq	8696(%rsp), %rdi
	leaq	2000(%rsp), %rsi
	movl	$3168, %edx
	callq	*%r15
	leaq	12368(%rsp), %rdi
	movl	$648, %edx
	leaq	5816(%rsp), %rsi
	callq	*%r15
	movl	%r14d, 13016(%rsp)
	movl	8(%rsp), %eax
	movl	%eax, 13668(%rsp)
	leaq	13672(%rsp), %rdi
	movl	$648, %edx
	leaq	8048(%rsp), %rsi
	callq	*%r15
	movl	16(%rsp), %eax
	movl	%eax, 14320(%rsp)
	leaq	11864(%rsp), %rdi
	leaq	848(%rsp), %rsi
	movl	$504, %edx
	callq	*%r15
	movzwl	16(%rbp), %eax
	movw	%ax, 2016(%rsp)
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rcx, 2008(%rsp)
	movq	%rax, 2000(%rsp)
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rax, 2018(%rsp)
	movq	%rcx, 2026(%rsp)
	movzwl	56(%rsp), %eax
	movw	%ax, 2034(%rsp)
	leaq	58(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 2036(%rsp)
	movq	%rcx, 2044(%rsp)
	movzwl	16(%rdx), %eax
	movw	%ax, 2052(%rsp)
	movabsq	$5788091310693689344, %rax
	movq	%rax, 2054(%rsp)
	movabsq	$3561848484582541640, %rax
	movq	%rax, 2062(%rsp)
	movabsq	$3543828429367949880, %rax
	movq	%rax, 2070(%rsp)
	movabsq	$3472663673064602168, %rax
	movq	%rax, 2078(%rsp)
	movabsq	$3698640788632514935, %rax
	movq	%rax, 2086(%rsp)
	movw	$12340, 2094(%rsp)
	movq	32(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 2096(%rsp)
	movq	%rcx, 2104(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 2112(%rsp)
	movq	24(%rdx), %rax
	movq	%rax, 2120(%rsp)
	movl	32(%rdx), %eax
	movl	%eax, 2128(%rsp)
	leaq	120(%rsp), %rbx
	leaq	2000(%rsp), %r14
	movl	$132, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	*%r15
	leaq	1352(%rsp), %rdi
	movl	$132, %edx
	movq	%rbx, %rsi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	.p2align	4
.LBB4_3:
	movq	%r12, %rdi
	movq	%r12, %rax
	shrq	$3, %rax
	leaq	2(%r12), %rsi
	movq	%rsi, %r12
	shrq	$3, %r12
	leaq	4(%rdi), %rdx
	movq	%rdx, %rbx
	shrq	$3, %rbx
	leaq	6(%rdi), %r10
	movq	%r10, %r11
	shrq	$3, %r11
	leaq	8(%rdi), %r9
	shrq	$3, %r9
	leaq	9(%rdi), %r8
	movq	%r8, %rcx
	shrq	$3, %rcx
	movq	%rcx, 8(%rsp)
	movzbl	1352(%rsp,%rax), %ebp
	movl	%edi, %r13d
	andb	$6, %r13b
	movl	%r13d, %eax
	xorb	$7, %al
	movl	%ebp, %r15d
	movl	%eax, %ecx
	shrb	%cl, %r15b
	addb	%r15b, %r15b
	andb	$2, %r15b
	xorb	$6, %r13b
	movzbl	%r13b, %ecx
	btl	%ecx, %ebp
	setb	%bpl
	movzbl	1352(%rsp,%r12), %r12d
	andb	$6, %sil
	xorb	$7, %sil
	movl	%esi, %ecx
	shrb	%cl, %r12b
	orb	%r15b, %bpl
	shlb	$2, %bpl
	addb	%r12b, %r12b
	andb	$2, %r12b
	orb	%bpl, %r12b
	leaq	3(%rdi), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	notb	%cl
	movzbl	1352(%rsp,%rsi), %esi
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %esi
	setb	%sil
	orb	%r12b, %sil
	shlb	$2, %sil
	movzbl	1352(%rsp,%rbx), %ebx
	andb	$6, %dl
	xorb	$7, %dl
	movl	%edx, %ecx
	shrb	%cl, %bl
	addb	%bl, %bl
	andb	$2, %bl
	orb	%sil, %bl
	leaq	5(%rdi), %rcx
	movq	%rcx, %rdx
	shrq	$3, %rdx
	notb	%cl
	movzbl	1352(%rsp,%rdx), %edx
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %edx
	setb	%cl
	orb	%bl, %cl
	addb	%cl, %cl
	andb	$6, %r10b
	xorb	$7, %r10b
	movzbl	1352(%rsp,%r11), %edx
	movzbl	%r10b, %esi
	btl	%esi, %edx
	setb	%dl
	orb	%cl, %dl
	movzbl	%dl, %edx
	leaq	7(%rdi), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	movzbl	1352(%rsp,%rsi), %esi
	notb	%cl
	andb	$6, %cl
	shrq	%cl, %rsi
	andl	$1, %esi
	addl	%esi, %esi
	leal	(%rsi,%rdx,4), %ecx
	movzbl	1352(%rsp,%r9), %edx
	movzbl	%al, %eax
	xorl	%esi, %esi
	btl	%eax, %edx
	setb	%sil
	orl	%ecx, %esi
	movq	8(%rsp), %rax
	movzbl	1352(%rsp,%rax), %eax
	notb	%r8b
	movzbl	%r8b, %ecx
	andl	$6, %ecx
	xorl	%edx, %edx
	btl	%ecx, %eax
	setb	%dl
	leaq	(%rdx,%rsi,2), %rax
	movq	%rax, (%r14)
	addq	$10, %rdi
	addq	$8, %r14
	movq	%rdi, %r12
	cmpq	$160, %rdi
	jne	.LBB4_3
	leaq	8056(%rsp), %rdi
	movzbl	1374(%rsp), %eax
	shll	$16, %eax
	movzwl	1372(%rsp), %ebx
	orl	%eax, %ebx
	andl	$16777087, %ebx
	shlq	$40, %rbx
	movq	%rbx, %rax
	bswapq	%rax
	movzbl	1375(%rsp), %edx
	andl	$31, %edx
	movq	%rax, 808(%rsp)
	shll	$5, %eax
	movq	%rax, 792(%rsp)
	addq	%rdx, %rax
	movq	%rax, 8048(%rsp)
	leaq	2000(%rsp), %r13
	movl	$16, %ecx
	movq	%r13, %rsi
	rep;movsq (%rsi), %es:(%rdi)
	movq	%rdx, 800(%rsp)
	movl	%edx, %ebp
	shll	$24, %ebp
	leaq	2200(%rsp), %r15
	xorl	%edi, %edi
	movq	memset@GOTPCREL(%rip), %r14
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	%rbx, 816(%rsp)
	movl	%ebp, 780(%rsp)
.LBB4_5:
	movq	8056(%rsp,%rdi,8), %rcx
	imulq	$198, %rdi, %rax
	leaq	(%rsp,%rax), %rdx
	addq	$8696, %rdx
	movq	%rdx, 824(%rsp)
	leaq	8876(%rsp,%rax), %rax
	movq	%rax, 8(%rsp)
	movq	%rdi, 784(%rsp)
	movl	%edi, %eax
	shll	$10, %eax
	movq	%rcx, 832(%rsp)
	orl	%ecx, %eax
	bswapl	%eax
	movb	$0, 120(%rsp)
	movq	%rbx, 121(%rsp)
	movb	$3, 129(%rsp)
	movl	%ebp, 130(%rsp)
	movl	$0, 134(%rsp)
	movl	%eax, 138(%rsp)
	movl	$344, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*%r14
	movl	$18, %edx
	movq	%r13, %rdi
	leaq	40(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%r13, %rdi
	leaq	120(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$18, %edx
	movq	%r13, %rdi
	movq	8(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	5168(%rsp), %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%r9d, %r9d
	.p2align	4
.LBB4_6:
	leaq	(%r9,%r9,8), %rax
	movq	824(%rsp), %rcx
	leaq	(%rcx,%rax,2), %rax
	movzwl	5184(%rsp), %ecx
	movw	%cx, 7416(%rsp)
	movq	5168(%rsp), %rcx
	movq	5176(%rsp), %rdx
	movq	%rdx, 7408(%rsp)
	movq	832(%rsp), %r8
	btq	%r9, %r8
	movq	%rax, %rdx
	leaq	7400(%rsp), %rsi
	cmovaeq	%rsi, %rdx
	cmovbq	%rsi, %rax
	movq	%rcx, 7400(%rsp)
	movzwl	16(%rdx), %ecx
	movw	%cx, 6768(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 6760(%rsp)
	movq	%rcx, 6752(%rsp)
	movzwl	16(%rax), %ecx
	leaq	6770(%rsp), %rdi
	movw	%cx, 16(%rdi)
	movq	(%rax), %rdx
	movq	8(%rax), %rax
	movq	%r8, %rsi
	movl	%r9d, %ecx
	shrq	%cl, %rsi
	movq	%rax, 8(%rdi)
	movq	%rdx, (%rdi)
	shrq	%rsi
	leal	1(%r9), %eax
	movb	$9, %cl
	movq	%r9, 840(%rsp)
	subb	%r9b, %cl
	movq	784(%rsp), %rdx
	shll	%cl, %edx
	orl	%esi, %edx
	bswapl	%eax
	bswapl	%edx
	movb	$0, 5816(%rsp)
	movq	%rbx, 5817(%rsp)
	movb	$3, 5825(%rsp)
	movl	%ebp, 5826(%rsp)
	movl	%eax, 5830(%rsp)
	movl	%edx, 5834(%rsp)
	movl	$344, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*%r14
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rax, (%r15)
	movq	%rcx, 8(%r15)
	movzwl	56(%rsp), %eax
	movw	%ax, 16(%r15)
	movq	2336(%rsp), %rbx
	addq	$18, %rbx
	movq	%rbx, 2336(%rsp)
	cmpq	$136, %rbx
	jne	.LBB4_8
	movq	2200(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	2208(%rsp), %rcx
	movq	2216(%rsp), %rdx
	movq	2224(%rsp), %rsi
	movq	2232(%rsp), %rdi
	movq	2240(%rsp), %r8
	movq	2248(%rsp), %r9
	movq	2256(%rsp), %r10
	movq	2264(%rsp), %r11
	movq	2272(%rsp), %rbx
	movq	2280(%rsp), %r14
	movq	2288(%rsp), %r15
	movq	2296(%rsp), %rbp
	movq	2304(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	2312(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	2320(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	2328(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 2000(%rsp)
	xorq	%rcx, 2008(%rsp)
	xorq	%rdx, 2016(%rsp)
	xorq	%rsi, 2024(%rsp)
	xorq	%rdi, 2032(%rsp)
	xorq	%r8, 2040(%rsp)
	xorq	%r9, 2048(%rsp)
	xorq	%r10, 2056(%rsp)
	xorq	%r11, 2064(%rsp)
	xorq	%rbx, 2072(%rsp)
	xorq	%r14, 2080(%rsp)
	xorq	%r15, 2088(%rsp)
	xorq	%rbp, 2096(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 2104(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 2112(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 2120(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 2128(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 2336(%rsp)
	xorl	%ebx, %ebx
.LBB4_8:
	movl	$22, %r14d
	leaq	5816(%rsp), %r15
	jmp	.LBB4_9
	.p2align	4
.LBB4_13:
	subq	%rbp, %r14
	addq	%rbp, %r15
	testq	%r14, %r14
	je	.LBB4_14
.LBB4_9:
	movl	$136, %ebp
	subq	%rbx, %rbp
	cmpq	%rbp, %r14
	cmovbq	%r14, %rbp
	leaq	(%rbx,%rbp), %rsi
	cmpq	%rbx, %rsi
	jb	.LBB4_47
	cmpq	$137, %rsi
	jae	.LBB4_47
	leaq	2200(%rsp), %rax
	addq	%rax, %rbx
	movq	%rbx, %rdi
	movq	%r15, %rsi
	movq	%rbp, %rdx
	callq	*%r12
	movq	2336(%rsp), %rbx
	addq	%rbp, %rbx
	movq	%rbx, 2336(%rsp)
	cmpq	$136, %rbx
	jne	.LBB4_13
	movq	2200(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	2208(%rsp), %rcx
	movq	2216(%rsp), %rdx
	movq	2224(%rsp), %rsi
	movq	2232(%rsp), %rdi
	movq	2240(%rsp), %r8
	movq	2248(%rsp), %r9
	movq	2256(%rsp), %r10
	movq	2264(%rsp), %r11
	movq	2272(%rsp), %rbx
	movq	2280(%rsp), %r12
	movq	2288(%rsp), %r13
	movq	2296(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	2304(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	2312(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	2320(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	2328(%rsp), %rax
	movq	%rax, 768(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 2000(%rsp)
	xorq	%rcx, 2008(%rsp)
	xorq	%rdx, 2016(%rsp)
	xorq	%rsi, 2024(%rsp)
	xorq	%rdi, 2032(%rsp)
	xorq	%r8, 2040(%rsp)
	xorq	%r9, 2048(%rsp)
	xorq	%r10, 2056(%rsp)
	xorq	%r11, 2064(%rsp)
	xorq	%rbx, 2072(%rsp)
	xorq	%r12, 2080(%rsp)
	xorq	%r13, 2088(%rsp)
	leaq	2000(%rsp), %r13
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	8(%rsp), %rax
	xorq	%rax, 2096(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 2104(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 2112(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 2120(%rsp)
	movq	768(%rsp), %rax
	xorq	%rax, 2128(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 2336(%rsp)
	xorl	%ebx, %ebx
	jmp	.LBB4_13
	.p2align	4
.LBB4_14:
	movl	$36, %r14d
	leaq	6752(%rsp), %r15
	jmp	.LBB4_15
	.p2align	4
.LBB4_19:
	subq	%rbp, %r14
	addq	%rbp, %r15
	testq	%r14, %r14
	je	.LBB4_20
.LBB4_15:
	movl	$136, %ebp
	subq	%rbx, %rbp
	cmpq	%rbp, %r14
	cmovbq	%r14, %rbp
	leaq	(%rbx,%rbp), %rsi
	cmpq	%rbx, %rsi
	jb	.LBB4_47
	cmpq	$137, %rsi
	jae	.LBB4_47
	leaq	2200(%rsp), %rax
	addq	%rax, %rbx
	movq	%rbx, %rdi
	movq	%r15, %rsi
	movq	%rbp, %rdx
	callq	*%r12
	movq	2336(%rsp), %rbx
	addq	%rbp, %rbx
	movq	%rbx, 2336(%rsp)
	cmpq	$136, %rbx
	jne	.LBB4_19
	movq	2200(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	2208(%rsp), %rcx
	movq	2216(%rsp), %rdx
	movq	2224(%rsp), %rsi
	movq	2232(%rsp), %rdi
	movq	2240(%rsp), %r8
	movq	2248(%rsp), %r9
	movq	2256(%rsp), %r10
	movq	2264(%rsp), %r11
	movq	2272(%rsp), %rbx
	movq	2280(%rsp), %r12
	movq	2288(%rsp), %r13
	movq	2296(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	2304(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	2312(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	2320(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	2328(%rsp), %rax
	movq	%rax, 768(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 2000(%rsp)
	xorq	%rcx, 2008(%rsp)
	xorq	%rdx, 2016(%rsp)
	xorq	%rsi, 2024(%rsp)
	xorq	%rdi, 2032(%rsp)
	xorq	%r8, 2040(%rsp)
	xorq	%r9, 2048(%rsp)
	xorq	%r10, 2056(%rsp)
	xorq	%r11, 2064(%rsp)
	xorq	%rbx, 2072(%rsp)
	xorq	%r12, 2080(%rsp)
	xorq	%r13, 2088(%rsp)
	leaq	2000(%rsp), %r13
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	8(%rsp), %rax
	xorq	%rax, 2096(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 2104(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 2112(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 2120(%rsp)
	movq	768(%rsp), %rax
	xorq	%rax, 2128(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 2336(%rsp)
	xorl	%ebx, %ebx
	jmp	.LBB4_19
	.p2align	4
.LBB4_20:
	movl	$200, %edx
	leaq	120(%rsp), %rbp
	movq	%rbp, %rdi
	movq	%r13, %rsi
	callq	*%r12
	cmpq	$137, %rbx
	jae	.LBB4_48
	movl	$136, %edx
	leaq	1352(%rsp), %r15
	movq	%r15, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %r14
	callq	*%r14
	movq	%r15, %rdi
	leaq	2200(%rsp), %r15
	movq	%r15, %rsi
	movq	%rbx, %rdx
	callq	*%r12
	xorb	$1, 1352(%rsp,%rbx)
	xorb	$-128, 1487(%rsp)
	movq	1352(%rsp), %rax
	xorq	%rax, 120(%rsp)
	movq	1360(%rsp), %rax
	xorq	%rax, 128(%rsp)
	movq	1368(%rsp), %rax
	xorq	%rax, 136(%rsp)
	movq	1376(%rsp), %rax
	xorq	%rax, 144(%rsp)
	movq	1384(%rsp), %rax
	xorq	%rax, 152(%rsp)
	movq	1392(%rsp), %rax
	xorq	%rax, 160(%rsp)
	movq	1400(%rsp), %rax
	xorq	%rax, 168(%rsp)
	movq	1408(%rsp), %rax
	xorq	%rax, 176(%rsp)
	movq	1416(%rsp), %rax
	xorq	%rax, 184(%rsp)
	movq	1424(%rsp), %rax
	xorq	%rax, 192(%rsp)
	movq	1432(%rsp), %rax
	xorq	%rax, 200(%rsp)
	movq	1440(%rsp), %rax
	xorq	%rax, 208(%rsp)
	movq	1448(%rsp), %rax
	xorq	%rax, 216(%rsp)
	movq	1456(%rsp), %rax
	xorq	%rax, 224(%rsp)
	movq	1464(%rsp), %rax
	xorq	%rax, 232(%rsp)
	movq	1472(%rsp), %rax
	xorq	%rax, 240(%rsp)
	movq	1480(%rsp), %rax
	xorq	%rax, 248(%rsp)
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	136(%rsp), %rax
	movq	%rax, 1368(%rsp)
	movq	120(%rsp), %rcx
	movq	128(%rsp), %rdx
	movq	%rdx, 1360(%rsp)
	movq	%rcx, 1352(%rsp)
	movq	840(%rsp), %r9
	incq	%r9
	movq	%rcx, 5168(%rsp)
	movq	%rdx, 5176(%rsp)
	movw	%ax, 5184(%rsp)
	cmpq	$10, %r9
	movq	816(%rsp), %rbx
	movl	780(%rsp), %ebp
	jne	.LBB4_6
	movzwl	5184(%rsp), %eax
	movw	%ax, 2016(%rsp)
	movq	5168(%rsp), %rcx
	movq	5176(%rsp), %rdx
	movq	%rdx, 2008(%rsp)
	movq	784(%rsp), %rdi
	leaq	(%rdi,%rdi,8), %rsi
	movq	%rcx, 6464(%rsp,%rsi,2)
	movw	%ax, 6480(%rsp,%rsi,2)
	movq	%rdx, 6472(%rsp,%rsi,2)
	incq	%rdi
	cmpq	$16, %rdi
	jne	.LBB4_5
	movb	$0, 120(%rsp)
	movq	%rbx, 121(%rsp)
	movb	$4, 129(%rsp)
	movl	%ebp, 130(%rsp)
	movq	$0, 134(%rsp)
	leaq	2000(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	40(%rsp), %rbx
	movl	$18, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	120(%rsp), %rsi
	movl	$22, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	6464(%rsp), %rsi
	movl	$288, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	80(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	$0, 120(%rsp)
	movq	808(%rsp), %r12
	movq	%r12, 128(%rsp)
	movq	800(%rsp), %rax
	movl	%eax, 136(%rsp)
	movl	13016(%rsp), %r8d
	leaq	2000(%rsp), %rdi
	leaq	120(%rsp), %rdx
	movq	%rbx, %rsi
	movq	%r15, %rcx
	leaq	12368(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 2000(%rsp)
	jne	.LBB4_45
	leaq	2037(%rsp), %r15
	movzwl	16(%r15), %eax
	movw	%ax, 1368(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1360(%rsp)
	movq	%rax, 1352(%rsp)
	leaq	2000(%rsp), %rdi
	leaq	40(%rsp), %rbx
	leaq	120(%rsp), %r14
	leaq	1352(%rsp), %rcx
	movl	$5, %r9d
	movq	%rbx, %rsi
	leaq	11864(%rsp), %r8
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	2016(%rsp), %eax
	movw	%ax, 96(%rsp)
	movq	2000(%rsp), %rax
	movq	2008(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	movl	%r12d, %eax
	shrl	$5, %eax
	andl	$31, %r12d
	movq	$1, 120(%rsp)
	movq	%rax, 128(%rsp)
	movl	%r12d, 136(%rsp)
	movl	13668(%rsp), %r8d
	leaq	2000(%rsp), %rdi
	leaq	80(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	13020(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 2000(%rsp)
	jne	.LBB4_45
	movzwl	16(%r15), %eax
	movw	%ax, 1368(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1360(%rsp)
	movq	%rax, 1352(%rsp)
	leaq	11954(%rsp), %r8
	leaq	2000(%rsp), %rdi
	leaq	40(%rsp), %rbx
	leaq	120(%rsp), %r14
	leaq	1352(%rsp), %rcx
	movl	$5, %r9d
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	2016(%rsp), %eax
	movw	%ax, 96(%rsp)
	movq	2000(%rsp), %rax
	movq	2008(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	movq	792(%rsp), %rax
	shrl	$10, %eax
	movq	$2, 120(%rsp)
	movq	$0, 128(%rsp)
	movl	%eax, 136(%rsp)
	movl	14320(%rsp), %r8d
	leaq	2000(%rsp), %rdi
	leaq	80(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	13672(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 2000(%rsp)
	jne	.LBB4_45
	movzwl	16(%r15), %eax
	movw	%ax, 1368(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1360(%rsp)
	movq	%rax, 1352(%rsp)
	leaq	12044(%rsp), %r8
	leaq	2000(%rsp), %rdi
	leaq	40(%rsp), %rsi
	leaq	120(%rsp), %rdx
	leaq	1352(%rsp), %rcx
	movl	$18, %r9d
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	2016(%rsp), %eax
	movw	%ax, 96(%rsp)
	movq	2000(%rsp), %rax
	movq	2008(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	cmpb	58(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	81(%rsp), %eax
	cmpb	59(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	82(%rsp), %eax
	cmpb	60(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	83(%rsp), %eax
	cmpb	61(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	84(%rsp), %eax
	cmpb	62(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	85(%rsp), %eax
	cmpb	63(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	86(%rsp), %eax
	cmpb	64(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	87(%rsp), %eax
	cmpb	65(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	88(%rsp), %eax
	cmpb	66(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	89(%rsp), %eax
	cmpb	67(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	90(%rsp), %eax
	cmpb	68(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	91(%rsp), %eax
	cmpb	69(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	92(%rsp), %eax
	cmpb	70(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	93(%rsp), %eax
	cmpb	71(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	94(%rsp), %eax
	cmpb	72(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	95(%rsp), %eax
	cmpb	73(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	96(%rsp), %eax
	cmpb	74(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movzbl	97(%rsp), %eax
	cmpb	75(%rsp), %al
	jne	.LBB4_45
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB4_46
.LBB4_47:
	movq	%rbx, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_48:
	xorl	%edi, %edi
	movq	%rbx, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_45:
	xorl	%eax, %eax
.LBB4_46:
	addq	$14344, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end4:
	.size	sphincs_verify, .Lfunc_end4-sphincs_verify
	.cfi_endproc

	.section	.text.xmss_verify,"ax",@progbits
	.globl	xmss_verify
	.p2align	4
	.type	xmss_verify,@function
xmss_verify:
.Lfunc_begin5:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$2952, %rsp
	.cfi_def_cfa_offset 7104
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	leaq	5156(%rsp), %rdi
	xorl	%r12d, %r12d
	movl	$1890, %ebp
	movl	$1890, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	1024(%rbx), %rax
	movq	%rax, 48(%rsp)
	movq	1032(%rbx), %rax
	movq	%rax, 96(%rsp)
	movq	1040(%rbx), %r15
	movq	1048(%rbx), %rax
	movq	%rax, 128(%rsp)
	movq	1056(%rbx), %r13
	movq	1064(%rbx), %rax
	movq	%rax, 40(%rsp)
	movq	1072(%rbx), %rax
	movq	%rax, 32(%rsp)
	movq	1080(%rbx), %rax
	movq	%rax, 24(%rsp)
	movq	1088(%rbx), %rax
	movq	%rax, 16(%rsp)
	movq	1096(%rbx), %rax
	movq	%rax, 8(%rsp)
	movl	1104(%rbx), %eax
	movl	%eax, 5152(%rsp)
	leaq	3256(%rsp), %r14
	.p2align	4
.LBB5_1:
	cmpq	$8, %rbp
	movl	$8, %edx
	cmovbq	%rbp, %rdx
	leaq	5156(%rsp,%r12,8), %rdi
	movq	1112(%rbx,%r12,8), %rax
	movq	%rax, 3256(%rsp)
	movq	%r14, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	cmpq	$236, %r12
	je	.LBB5_3
	movq	1120(%rbx,%r12,8), %rax
	movq	%rax, 5164(%rsp,%r12,8)
	addq	$2, %r12
	addq	$-16, %rbp
	jmp	.LBB5_1
.LBB5_3:
	leaq	74(%rsp), %r12
	movq	%r15, %rax
	shrq	$16, %rax
	movq	%r15, %rcx
	shrq	$48, %rcx
	movw	%cx, 78(%rsp)
	movl	%eax, 74(%rsp)
	movq	128(%rsp), %rax
	movq	%rax, 80(%rsp)
	movl	%r13d, 88(%rsp)
	movq	48(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	96(%rsp), %rax
	movq	%rax, 64(%rsp)
	movw	%r15w, 72(%rsp)
	movl	5152(%rsp), %eax
	movl	%eax, %r8d
	movl	%eax, %r15d
	movl	$76, %ecx
	leaq	5174(%rsp), %rdx
	.p2align	4
.LBB5_4:
	movq	%rdx, %rax
	movzwl	16(%rdx), %edx
	movw	%dx, 1900(%rsp,%rcx)
	movq	(%rax), %rdx
	movq	8(%rax), %rsi
	movq	%rsi, 1892(%rsp,%rcx)
	movq	%rdx, 1884(%rsp,%rcx)
	movzwl	34(%rax), %edx
	movw	%dx, 1918(%rsp,%rcx)
	movq	18(%rax), %rdx
	movq	26(%rax), %rsi
	movq	%rsi, 1910(%rsp,%rcx)
	movq	%rdx, 1902(%rsp,%rcx)
	movzwl	52(%rax), %edx
	movw	%dx, 1936(%rsp,%rcx)
	movq	36(%rax), %rdx
	movq	44(%rax), %rsi
	movq	%rsi, 1928(%rsp,%rcx)
	movq	%rdx, 1920(%rsp,%rcx)
	leaq	72(%rax), %rdx
	movq	54(%rax), %rsi
	movq	62(%rax), %rdi
	movq	%rsi, 1938(%rsp,%rcx)
	movq	%rdi, 1946(%rsp,%rcx)
	movzwl	70(%rax), %esi
	movw	%si, 1954(%rsp,%rcx)
	addq	$72, %rcx
	cmpq	$1372, %rcx
	jne	.LBB5_4
	movzwl	16(%rdx), %ecx
	movw	%cx, 376(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 368(%rsp)
	movq	%rcx, 360(%rsp)
	movzwl	106(%rax), %ecx
	movw	%cx, 394(%rsp)
	movq	90(%rax), %rcx
	movq	98(%rax), %rdx
	movq	%rdx, 386(%rsp)
	movq	%rcx, 378(%rsp)
	movzwl	124(%rax), %ecx
	movw	%cx, 412(%rsp)
	movq	108(%rax), %rcx
	movq	116(%rax), %rdx
	movq	%rdx, 404(%rsp)
	movq	%rcx, 396(%rsp)
	movq	126(%rax), %rcx
	movq	134(%rax), %rdx
	movq	%rcx, 414(%rsp)
	movq	%rdx, 422(%rsp)
	movzwl	142(%rax), %ecx
	movw	%cx, 430(%rsp)
	movq	144(%rax), %rcx
	movq	152(%rax), %rdx
	movq	%rdx, 440(%rsp)
	movzwl	160(%rax), %edx
	movw	%dx, 448(%rsp)
	movq	%rcx, 432(%rsp)
	movq	162(%rax), %rcx
	movq	170(%rax), %rdx
	movq	%rcx, 450(%rsp)
	movq	%rdx, 458(%rsp)
	movzwl	178(%rax), %ecx
	movw	%cx, 466(%rsp)
	movq	180(%rax), %rcx
	movq	188(%rax), %rdx
	movq	%rcx, 468(%rsp)
	movq	%rdx, 476(%rsp)
	movzwl	196(%rax), %ecx
	movw	%cx, 484(%rsp)
	movq	198(%rax), %rcx
	movq	206(%rax), %rdx
	movq	%rcx, 486(%rsp)
	movzwl	214(%rax), %ecx
	movw	%cx, 502(%rsp)
	movq	%rdx, 494(%rsp)
	movzwl	232(%rax), %ecx
	movw	%cx, 520(%rsp)
	movq	216(%rax), %rcx
	movq	224(%rax), %rdx
	movq	%rdx, 512(%rsp)
	movq	%rcx, 504(%rsp)
	movq	234(%rax), %rcx
	movq	242(%rax), %rdx
	movq	%rcx, 522(%rsp)
	movq	%rdx, 530(%rsp)
	movzwl	250(%rax), %ecx
	movw	%cx, 538(%rsp)
	movq	252(%rax), %rcx
	movq	260(%rax), %rdx
	movq	%rcx, 540(%rsp)
	movq	%rdx, 548(%rsp)
	movzwl	268(%rax), %ecx
	movw	%cx, 556(%rsp)
	movq	270(%rax), %rcx
	movq	278(%rax), %rdx
	movq	%rcx, 558(%rsp)
	movq	%rdx, 566(%rsp)
	movzwl	286(%rax), %ecx
	movw	%cx, 574(%rsp)
	movq	288(%rax), %rcx
	movq	296(%rax), %rdx
	movq	%rcx, 576(%rsp)
	movq	%rdx, 584(%rsp)
	movzwl	304(%rax), %ecx
	movw	%cx, 592(%rsp)
	movq	306(%rax), %rcx
	movq	314(%rax), %rdx
	movq	%rcx, 594(%rsp)
	movzwl	322(%rax), %ecx
	movw	%cx, 610(%rsp)
	movq	%rdx, 602(%rsp)
	movzwl	340(%rax), %ecx
	movw	%cx, 628(%rsp)
	movq	324(%rax), %rcx
	movq	332(%rax), %rdx
	movq	%rdx, 620(%rsp)
	movq	%rcx, 612(%rsp)
	movq	342(%rax), %rcx
	movq	350(%rax), %rdx
	movq	%rcx, 630(%rsp)
	movq	%rdx, 638(%rsp)
	movzwl	358(%rax), %ecx
	movw	%cx, 646(%rsp)
	movq	360(%rax), %rcx
	movq	368(%rax), %rdx
	movq	%rcx, 648(%rsp)
	movq	%rdx, 656(%rsp)
	movzwl	376(%rax), %ecx
	movw	%cx, 664(%rsp)
	movq	378(%rax), %rcx
	movq	386(%rax), %rdx
	movq	%rcx, 666(%rsp)
	movq	%rdx, 674(%rsp)
	movzwl	394(%rax), %ecx
	movw	%cx, 682(%rsp)
	movq	396(%rax), %rcx
	movq	404(%rax), %rdx
	movq	%rcx, 684(%rsp)
	movq	%rdx, 692(%rsp)
	movzwl	412(%rax), %ecx
	movw	%cx, 700(%rsp)
	movq	414(%rax), %rcx
	movq	422(%rax), %rdx
	movq	%rcx, 702(%rsp)
	movzwl	430(%rax), %ecx
	movw	%cx, 718(%rsp)
	movq	%rdx, 710(%rsp)
	movzwl	448(%rax), %ecx
	movw	%cx, 736(%rsp)
	movq	432(%rax), %rcx
	movq	440(%rax), %rdx
	movq	%rdx, 728(%rsp)
	movq	%rcx, 720(%rsp)
	movq	450(%rax), %rcx
	movq	458(%rax), %rdx
	movq	%rcx, 738(%rsp)
	movq	%rdx, 746(%rsp)
	movzwl	466(%rax), %ecx
	movw	%cx, 754(%rsp)
	movq	468(%rax), %rcx
	movq	476(%rax), %rdx
	movq	%rcx, 756(%rsp)
	movq	%rdx, 764(%rsp)
	movzwl	484(%rax), %ecx
	movw	%cx, 772(%rsp)
	movq	486(%rax), %rcx
	movq	494(%rax), %rdx
	movq	%rcx, 774(%rsp)
	movq	%rdx, 782(%rsp)
	movzwl	502(%rax), %ecx
	movw	%cx, 790(%rsp)
	movq	504(%rax), %rcx
	movq	512(%rax), %rdx
	movq	%rcx, 792(%rsp)
	movq	%rdx, 800(%rsp)
	movzwl	520(%rax), %ecx
	movw	%cx, 808(%rsp)
	movq	522(%rax), %rcx
	movq	530(%rax), %rdx
	movq	%rcx, 810(%rsp)
	movzwl	538(%rax), %ecx
	movw	%cx, 826(%rsp)
	movq	%rdx, 818(%rsp)
	movzwl	556(%rax), %ecx
	movw	%cx, 844(%rsp)
	movq	540(%rax), %rcx
	movq	548(%rax), %rdx
	movq	%rdx, 836(%rsp)
	movq	%rcx, 828(%rsp)
	movq	558(%rax), %rcx
	movq	566(%rax), %rdx
	movq	%rcx, 846(%rsp)
	movq	%rdx, 854(%rsp)
	movzwl	574(%rax), %ecx
	movw	%cx, 862(%rsp)
	movq	576(%rax), %rcx
	movq	584(%rax), %rdx
	movq	%rcx, 864(%rsp)
	movq	%rdx, 872(%rsp)
	movzwl	592(%rax), %ecx
	movw	%cx, 880(%rsp)
	movq	594(%rax), %rcx
	movq	602(%rax), %rdx
	movq	%rcx, 882(%rsp)
	movq	%rdx, 890(%rsp)
	movzwl	610(%rax), %ecx
	movw	%cx, 898(%rsp)
	movq	612(%rax), %rcx
	movq	620(%rax), %rdx
	movq	%rcx, 900(%rsp)
	movq	%rdx, 908(%rsp)
	movzwl	628(%rax), %ecx
	movw	%cx, 916(%rsp)
	movq	630(%rax), %rcx
	movq	638(%rax), %rdx
	movq	%rcx, 918(%rsp)
	movzwl	646(%rax), %eax
	movw	%ax, 934(%rsp)
	movq	%rdx, 926(%rsp)
	movl	%r8d, %ebp
	movl	%r8d, 5128(%rsp)
	leaq	5156(%rsp), %rbx
	movzwl	16(%rbx), %eax
	movw	%ax, 5148(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rax, 5132(%rsp)
	movq	%rcx, 5140(%rsp)
	leaq	3832(%rsp), %rdi
	leaq	1960(%rsp), %rsi
	movl	$1296, %edx
	movq	memcpy@GOTPCREL(%rip), %r13
	callq	*%r13
	leaq	3256(%rsp), %rdi
	leaq	360(%rsp), %rsi
	movl	$576, %edx
	callq	*%r13
	movzwl	16(%rbx), %eax
	movw	%ax, 376(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 368(%rsp)
	movq	%rax, 360(%rsp)
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rax, 378(%rsp)
	movq	%rcx, 386(%rsp)
	movzwl	16(%r12), %eax
	movw	%ax, 394(%rsp)
	movzwl	72(%rsp), %eax
	movw	%ax, 412(%rsp)
	movq	56(%rsp), %rax
	movq	64(%rsp), %rcx
	movq	%rcx, 404(%rsp)
	movq	%rax, 396(%rsp)
	movabsq	$3618490793326162483, %rax
	movq	%rax, 430(%rsp)
	movabsq	$7510377113547592531, %rax
	movq	%rax, 422(%rsp)
	movabsq	$5573325903463455232, %rax
	movq	%rax, 414(%rsp)
	movl	$926167380, 438(%rsp)
	bswapl	%ebp
	leaq	1960(%rsp), %rbx
	leaq	360(%rsp), %rsi
	movl	$82, %edx
	movq	%rbx, %rdi
	callq	*%r13
	movq	40(%rsp), %rax
	movq	%rax, 2042(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 2050(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 2058(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 2066(%rsp)
	movq	8(%rsp), %rax
	movl	%eax, 2074(%rsp)
	movl	%ebp, 128(%rsp)
	movl	%ebp, 2078(%rsp)
	leaq	1656(%rsp), %rdi
	movl	$122, %edx
	movq	%rbx, %rsi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	movq	1656(%rsp), %rbx
	movq	1664(%rsp), %r9
	movl	1672(%rsp), %esi
	movabsq	$6148914691236517205, %r10
	movq	%rbx, %rax
	shrq	$2, %rax
	movabsq	$1229782938247303441, %r8
	andq	%r8, %rax
	andq	%r8, %r10
	movq	%rbx, %rcx
	andq	%r10, %rcx
	addq	%rax, %rcx
	movq	%rcx, %rax
	shrq	$4, %rax
	addq	%rcx, %rax
	movabsq	$1085102592571150095, %rcx
	andq	%rcx, %rax
	movabsq	$72340172838076673, %rdx
	imulq	%rdx, %rax
	shrq	$56, %rax
	movabsq	$-6148914691236517206, %r14
	andq	%r14, %rbx
	movq	%rbx, %rdi
	shrq	%rdi
	subq	%rdi, %rbx
	movabsq	$3689348814741910323, %r11
	movq	%rbx, %rdi
	andq	%r11, %rdi
	shrq	$2, %rbx
	andq	%r11, %rbx
	addq	%rdi, %rbx
	movq	%rbx, %rdi
	shrq	$4, %rdi
	addq	%rbx, %rdi
	andq	%rcx, %rdi
	imulq	%rdx, %rdi
	shrq	$56, %rdi
	movq	%r9, %rbx
	shrq	$2, %rbx
	andq	%r8, %rbx
	andq	%r9, %r10
	addq	%rbx, %r10
	movq	%r10, %r8
	shrq	$4, %r8
	addq	%r10, %r8
	andq	%rcx, %r8
	imulq	%rdx, %r8
	shrq	$56, %r8
	andq	%r14, %r9
	movq	%r9, %r10
	shrq	%r10
	subq	%r10, %r9
	movq	%r9, %r10
	andq	%r11, %r10
	shrq	$2, %r9
	andq	%r11, %r9
	addq	%r10, %r9
	movq	%r9, %r10
	shrq	$4, %r10
	addq	%r9, %r10
	andq	%rcx, %r10
	imulq	%rdx, %r10
	shrq	$56, %r10
	movq	%rsi, %r11
	shlq	$48, %r11
	movabsq	$1229764173248856064, %r9
	andq	%r11, %r9
	andl	$17476, %esi
	shlq	$46, %rsi
	addq	%r9, %rsi
	movq	%rsi, %r9
	shrq	$4, %r9
	addq	%rsi, %r9
	andq	%rcx, %r9
	imulq	%rdx, %r9
	shrq	$56, %r9
	movabsq	$-6149102341220990976, %rsi
	andq	%r11, %rsi
	movq	%rsi, %r11
	shrq	%r11
	subq	%r11, %rsi
	movabsq	$3689292519746568192, %r11
	movq	%rsi, %rbx
	andq	%r11, %rbx
	shrq	$2, %rsi
	andq	%r11, %rsi
	addq	%rbx, %rsi
	movq	%rsi, %r11
	shrq	$4, %r11
	addq	%rsi, %r11
	andq	%rcx, %r11
	imulq	%rdx, %r11
	shrq	$56, %r11
	addl	%edi, %r10d
	addl	%r11d, %r10d
	addl	%eax, %r8d
	addl	%r9d, %r8d
	leal	(%r8,%r10,2), %eax
	cmpl	$147, %eax
	jne	.LBB5_28
	movl	%eax, 168(%rsp)
	movq	%r15, 344(%rsp)
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB5_7:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	1656(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 1888(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 1889(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$72, %rsi
	jne	.LBB5_7
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %r15
	jmp	.LBB5_10
	.p2align	4
.LBB5_9:
	movzwl	120(%rsp), %eax
	movw	%ax, 376(%rsp)
	movq	104(%rsp), %rcx
	movq	112(%rsp), %rdx
	movq	%rdx, 368(%rsp)
	movq	352(%rsp), %rsi
	movq	%rcx, 1960(%rsp,%rsi,2)
	movw	%ax, 1976(%rsp,%rsi,2)
	movq	%rdx, 1968(%rsp,%rsi,2)
	movq	176(%rsp), %rax
	incq	%rax
	cmpq	$72, %rax
	je	.LBB5_31
.LBB5_10:
	movzbl	1888(%rsp,%rax), %ebp
	movq	%rax, 176(%rsp)
	leaq	(%rax,%rax,8), %rdx
	leaq	3832(%rsp), %rcx
	movzwl	16(%rcx,%rdx,2), %eax
	movw	%ax, 120(%rsp)
	movq	(%rcx,%rdx,2), %rax
	movq	%rdx, 352(%rsp)
	movq	8(%rcx,%rdx,2), %rcx
	movq	%rcx, 112(%rsp)
	movq	%rax, 104(%rsp)
	cmpq	$2, %rbp
	leaq	560(%rsp), %rbx
	ja	.LBB5_9
	movq	176(%rsp), %rax
	bswapl	%eax
	movl	%eax, 172(%rsp)
	.p2align	4
.LBB5_12:
	movzwl	120(%rsp), %eax
	movw	%ax, 1872(%rsp)
	movq	104(%rsp), %rax
	movq	112(%rsp), %rcx
	movq	%rcx, 1864(%rsp)
	movq	%rax, 1856(%rsp)
	movq	%rbp, 1880(%rsp)
	movl	%ebp, %eax
	bswapl	%eax
	movb	$0, 186(%rsp)
	movq	$0, 187(%rsp)
	movb	$0, 195(%rsp)
	movl	128(%rsp), %ecx
	movl	%ecx, 196(%rsp)
	movl	172(%rsp), %ecx
	movl	%ecx, 200(%rsp)
	movl	%eax, 204(%rsp)
	movl	$344, %edx
	leaq	360(%rsp), %rdi
	xorl	%esi, %esi
	callq	*%r15
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movzwl	16(%r12), %eax
	movw	%ax, 16(%rbx)
	movq	696(%rsp), %r14
	addq	$18, %r14
	movq	%r14, 696(%rsp)
	cmpq	$136, %r14
	movq	%rbx, %r12
	jne	.LBB5_14
	movq	560(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	568(%rsp), %rcx
	movq	576(%rsp), %rdx
	movq	584(%rsp), %rsi
	movq	592(%rsp), %rdi
	movq	600(%rsp), %r8
	movq	608(%rsp), %r9
	movq	616(%rsp), %r10
	movq	624(%rsp), %r11
	movq	632(%rsp), %rbx
	movq	640(%rsp), %r14
	movq	648(%rsp), %r15
	movq	%rbp, 96(%rsp)
	movq	656(%rsp), %rbp
	movq	664(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	672(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	688(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 360(%rsp)
	xorq	%rcx, 368(%rsp)
	xorq	%rdx, 376(%rsp)
	xorq	%rsi, 384(%rsp)
	xorq	%rdi, 392(%rsp)
	xorq	%r8, 400(%rsp)
	xorq	%r9, 408(%rsp)
	xorq	%r10, 416(%rsp)
	xorq	%r11, 424(%rsp)
	xorq	%rbx, 432(%rsp)
	xorq	%r14, 440(%rsp)
	xorq	%r15, 448(%rsp)
	xorq	%rbp, 456(%rsp)
	movq	96(%rsp), %rbp
	movq	40(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 480(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 488(%rsp)
	leaq	360(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 696(%rsp)
	xorl	%r14d, %r14d
.LBB5_14:
	incq	%rbp
	movq	%rbp, 96(%rsp)
	movl	$22, %r15d
	leaq	186(%rsp), %rbx
	jmp	.LBB5_16
	.p2align	4
.LBB5_15:
	subq	%rbp, %r15
	addq	%rbp, %rbx
	testq	%r15, %r15
	je	.LBB5_20
.LBB5_16:
	movl	$136, %ebp
	subq	%r14, %rbp
	cmpq	%rbp, %r15
	cmovbq	%r15, %rbp
	leaq	(%r14,%rbp), %rsi
	cmpq	%r14, %rsi
	jb	.LBB5_30
	cmpq	$137, %rsi
	jae	.LBB5_30
	addq	%r12, %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r13
	movq	696(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 696(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_15
	movq	560(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	568(%rsp), %rcx
	movq	576(%rsp), %rdx
	movq	584(%rsp), %rsi
	movq	592(%rsp), %rdi
	movq	600(%rsp), %r8
	movq	608(%rsp), %r9
	movq	616(%rsp), %r10
	movq	624(%rsp), %r11
	movq	632(%rsp), %r14
	movq	640(%rsp), %r13
	movq	648(%rsp), %r12
	movq	656(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	664(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	672(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	688(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 360(%rsp)
	xorq	%rcx, 368(%rsp)
	xorq	%rdx, 376(%rsp)
	xorq	%rsi, 384(%rsp)
	xorq	%rdi, 392(%rsp)
	xorq	%r8, 400(%rsp)
	xorq	%r9, 408(%rsp)
	xorq	%r10, 416(%rsp)
	xorq	%r11, 424(%rsp)
	xorq	%r14, 432(%rsp)
	xorq	%r13, 440(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	xorq	%r12, 448(%rsp)
	leaq	560(%rsp), %r12
	movq	40(%rsp), %rax
	xorq	%rax, 456(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 480(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 488(%rsp)
	leaq	360(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 696(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB5_15
	.p2align	4
.LBB5_20:
	movl	$18, %r15d
	leaq	1856(%rsp), %rbx
	jmp	.LBB5_22
	.p2align	4
.LBB5_21:
	subq	%rbp, %r15
	addq	%rbp, %rbx
	testq	%r15, %r15
	je	.LBB5_26
.LBB5_22:
	movl	$136, %ebp
	subq	%r14, %rbp
	cmpq	%rbp, %r15
	cmovbq	%r15, %rbp
	leaq	(%r14,%rbp), %rsi
	cmpq	%r14, %rsi
	jb	.LBB5_30
	cmpq	$137, %rsi
	jae	.LBB5_30
	addq	%r12, %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r13
	movq	696(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 696(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_21
	movq	560(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	568(%rsp), %rcx
	movq	576(%rsp), %rdx
	movq	584(%rsp), %rsi
	movq	592(%rsp), %rdi
	movq	600(%rsp), %r8
	movq	608(%rsp), %r9
	movq	616(%rsp), %r10
	movq	624(%rsp), %r11
	movq	632(%rsp), %r14
	movq	640(%rsp), %r12
	movq	648(%rsp), %r13
	movq	656(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	664(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	672(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	688(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 360(%rsp)
	xorq	%rcx, 368(%rsp)
	xorq	%rdx, 376(%rsp)
	xorq	%rsi, 384(%rsp)
	xorq	%rdi, 392(%rsp)
	xorq	%r8, 400(%rsp)
	xorq	%r9, 408(%rsp)
	xorq	%r10, 416(%rsp)
	xorq	%r11, 424(%rsp)
	xorq	%r14, 432(%rsp)
	xorq	%r12, 440(%rsp)
	leaq	560(%rsp), %r12
	xorq	%r13, 448(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	movq	40(%rsp), %rax
	xorq	%rax, 456(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 480(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 488(%rsp)
	leaq	360(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 696(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB5_21
	.p2align	4
.LBB5_26:
	movl	$200, %edx
	leaq	1656(%rsp), %rbx
	movq	%rbx, %rdi
	leaq	360(%rsp), %rsi
	callq	*%r13
	cmpq	$137, %r14
	jae	.LBB5_55
	movl	$136, %edx
	leaq	208(%rsp), %rbp
	movq	%rbp, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %r15
	callq	*%r15
	movq	%rbp, %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	*%r13
	xorb	$1, 208(%rsp,%r14)
	xorb	$-128, 343(%rsp)
	movq	208(%rsp), %rax
	xorq	%rax, 1656(%rsp)
	movq	216(%rsp), %rax
	xorq	%rax, 1664(%rsp)
	movq	224(%rsp), %rax
	xorq	%rax, 1672(%rsp)
	movq	232(%rsp), %rax
	xorq	%rax, 1680(%rsp)
	movq	240(%rsp), %rax
	xorq	%rax, 1688(%rsp)
	movq	248(%rsp), %rax
	xorq	%rax, 1696(%rsp)
	movq	256(%rsp), %rax
	xorq	%rax, 1704(%rsp)
	movq	264(%rsp), %rax
	xorq	%rax, 1712(%rsp)
	movq	272(%rsp), %rax
	xorq	%rax, 1720(%rsp)
	movq	280(%rsp), %rax
	xorq	%rax, 1728(%rsp)
	movq	288(%rsp), %rax
	xorq	%rax, 1736(%rsp)
	movq	296(%rsp), %rax
	xorq	%rax, 1744(%rsp)
	movq	304(%rsp), %rax
	xorq	%rax, 1752(%rsp)
	movq	312(%rsp), %rax
	xorq	%rax, 1760(%rsp)
	movq	320(%rsp), %rax
	xorq	%rax, 1768(%rsp)
	movq	328(%rsp), %rax
	xorq	%rax, 1776(%rsp)
	movq	336(%rsp), %rax
	xorq	%rax, 1784(%rsp)
	movq	%rbx, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	1680(%rsp), %rax
	movq	%rax, 232(%rsp)
	movq	1656(%rsp), %rax
	movq	1664(%rsp), %rcx
	movq	%rax, 208(%rsp)
	movq	1672(%rsp), %rdx
	movq	%rax, 104(%rsp)
	movq	%rcx, 112(%rsp)
	movw	%dx, 120(%rsp)
	movq	96(%rsp), %rbp
	cmpq	$3, %rbp
	movq	%r12, %rbx
	leaq	74(%rsp), %r12
	jne	.LBB5_12
	jmp	.LBB5_9
.LBB5_30:
	movq	%r14, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB5_31:
	leaq	360(%rsp), %r14
	leaq	1960(%rsp), %rsi
	movl	$1296, %edx
	movq	%r14, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movb	$0, 1656(%rsp)
	movq	$0, 1657(%rsp)
	movb	$1, 1665(%rsp)
	movl	128(%rsp), %eax
	movl	%eax, 1666(%rsp)
	movq	$0, 1670(%rsp)
	leaq	1960(%rsp), %rbx
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1656(%rsp), %rsi
	movl	$22, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	136(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	cmpl	$147, 168(%rsp)
	jne	.LBB5_28
	movzbl	136(%rsp), %eax
	movb	%al, 40(%rsp)
	movzbl	137(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	138(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	139(%rsp), %eax
	movb	%al, 16(%rsp)
	movzbl	140(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	141(%rsp), %esi
	movzbl	142(%rsp), %edx
	movzbl	143(%rsp), %ecx
	movzbl	144(%rsp), %eax
	movzbl	145(%rsp), %r8d
	movzbl	146(%rsp), %ebx
	movzbl	147(%rsp), %r15d
	movzbl	148(%rsp), %ebp
	movzbl	149(%rsp), %edi
	movzbl	150(%rsp), %r11d
	movzbl	151(%rsp), %r10d
	movzbl	152(%rsp), %r9d
	xorl	%r12d, %r12d
	movzbl	153(%rsp), %r14d
	movb	%r14b, 48(%rsp)
	leaq	3256(%rsp), %r13
	.p2align	4
.LBB5_33:
	movzbl	40(%rsp), %r14d
	movb	%r14b, 360(%rsp)
	movzbl	32(%rsp), %r14d
	movb	%r14b, 361(%rsp)
	movzbl	24(%rsp), %r14d
	movb	%r14b, 362(%rsp)
	movzbl	16(%rsp), %r14d
	movb	%r14b, 363(%rsp)
	movzbl	8(%rsp), %r14d
	movb	%r14b, 364(%rsp)
	movb	%sil, 365(%rsp)
	movb	%dl, 366(%rsp)
	movb	%cl, 367(%rsp)
	movb	%al, 368(%rsp)
	movb	%r8b, 369(%rsp)
	movb	%bl, 370(%rsp)
	movb	%r15b, 371(%rsp)
	movb	%bpl, 372(%rsp)
	movb	%dil, 373(%rsp)
	movb	%r11b, 374(%rsp)
	movb	%r10b, 375(%rsp)
	movb	%r9b, 376(%rsp)
	movl	$1, %eax
	movl	%r12d, %ecx
	shlq	%cl, %rax
	movq	344(%rsp), %rcx
	testl	%ecx, %eax
	movq	%r13, %rdx
	leaq	360(%rsp), %rsi
	cmoveq	%rsi, %rdx
	cmoveq	%r13, %rsi
	movq	%rcx, %rax
	movl	%r12d, %ecx
	shrq	%cl, %rax
	movzbl	48(%rsp), %ecx
	movb	%cl, 377(%rsp)
	movzwl	16(%rdx), %ecx
	movw	%cx, 1672(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 1664(%rsp)
	movq	%rcx, 1656(%rsp)
	movzwl	16(%rsi), %ecx
	leaq	1674(%rsp), %rdi
	movw	%cx, 16(%rdi)
	movq	(%rsi), %rcx
	movq	8(%rsi), %rdx
	movq	%rdx, 8(%rdi)
	movq	%rcx, (%rdi)
	shrl	%eax
	incq	%r12
	movl	%r12d, %ecx
	bswapl	%ecx
	bswapl	%eax
	movb	$0, 1888(%rsp)
	movq	$0, 1889(%rsp)
	movb	$2, 1897(%rsp)
	movl	$0, 1898(%rsp)
	movl	%ecx, 1902(%rsp)
	movl	%eax, 1906(%rsp)
	movl	$344, %edx
	leaq	1960(%rsp), %rbx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbx, %rdi
	leaq	74(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbx, %rdi
	leaq	1888(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$36, %edx
	movq	%rbx, %rdi
	leaq	1656(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	208(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movzbl	208(%rsp), %eax
	movb	%al, 40(%rsp)
	movzbl	209(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	210(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	211(%rsp), %eax
	movb	%al, 16(%rsp)
	movzbl	212(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	213(%rsp), %esi
	movzbl	214(%rsp), %edx
	movzbl	215(%rsp), %ecx
	movzbl	216(%rsp), %eax
	movzbl	217(%rsp), %r8d
	movzbl	218(%rsp), %ebx
	movzbl	219(%rsp), %r15d
	movzbl	220(%rsp), %ebp
	movzbl	221(%rsp), %edi
	movzbl	222(%rsp), %r11d
	movzbl	223(%rsp), %r10d
	movzbl	224(%rsp), %r9d
	addq	$18, %r13
	movzbl	225(%rsp), %r14d
	movb	%r14b, 48(%rsp)
	cmpq	$32, %r12
	jne	.LBB5_33
	movzbl	32(%rsp), %r12d
	movzbl	24(%rsp), %r14d
	movl	%r8d, %r13d
	movzbl	40(%rsp), %r8d
	cmpb	56(%rsp), %r8b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	57(%rsp), %r12b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	58(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	16(%rsp), %r14d
	cmpb	59(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	8(%rsp), %r14d
	cmpb	60(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	61(%rsp), %sil
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	62(%rsp), %dl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	63(%rsp), %cl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	64(%rsp), %al
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	65(%rsp), %r13b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	66(%rsp), %bl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	67(%rsp), %r15b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	68(%rsp), %bpl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	69(%rsp), %dil
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	70(%rsp), %r11b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	71(%rsp), %r10b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	72(%rsp), %r9b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	48(%rsp), %eax
	cmpb	73(%rsp), %al
	jne	.LBB5_28
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB5_29
.LBB5_28:
	xorl	%eax, %eax
.LBB5_29:
	addq	$7048, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB5_55:
	.cfi_def_cfa_offset 7104
	xorl	%edi, %edi
	movq	%r14, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end5:
	.size	xmss_verify, .Lfunc_end5-xmss_verify
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt,@function
_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt:
.Lfunc_begin6:
	.file	1 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panicking.rs"
	.loc	1 60 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp0:
	.loc	1 80 14 prologue_end
	callq	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
.Ltmp1:
.Lfunc_end6:
	.size	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt, .Lfunc_end6-_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
	.cfi_endproc

	.section	.text.unlikely._RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail,@function
_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail:
.Lfunc_begin7:
	.file	2 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/slice/index.rs"
	.loc	2 39 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp2:
	.file	3 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panic.rs"
	.loc	3 177 9 prologue_end
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
.Ltmp3:
.Lfunc_end7:
	.size	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail, .Lfunc_end7-_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
	.cfi_endproc

	.section	.text._RNvCsndc0WgnAaH_9keccak2568keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvCsndc0WgnAaH_9keccak2568keccak_f,@function
_RNvCsndc0WgnAaH_9keccak2568keccak_f:
.Lfunc_begin8:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$112, %rsp
	.cfi_def_cfa_offset 168
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	(%rdi), %r13
	movq	8(%rdi), %r10
	movq	40(%rdi), %rdx
	movq	120(%rdi), %rax
	movq	160(%rdi), %rcx
	movq	%rdx, -48(%rsp)
	xorq	%r13, %rdx
	movq	%rax, -56(%rsp)
	movq	%rcx, -40(%rsp)
	xorq	%rcx, %rax
	xorq	%rdx, %rax
	movq	48(%rdi), %rdx
	movq	88(%rdi), %r14
	movq	168(%rdi), %rcx
	movq	%rdx, -112(%rsp)
	xorq	%r10, %rdx
	movq	%r14, -72(%rsp)
	movq	%rcx, -24(%rsp)
	xorq	%rcx, %r14
	xorq	%rdx, %r14
	movq	16(%rdi), %rcx
	movq	56(%rdi), %rdx
	movq	96(%rdi), %rbx
	movq	%rdx, -96(%rsp)
	movq	%rcx, -64(%rsp)
	xorq	%rcx, %rdx
	movq	136(%rdi), %r15
	movq	%r15, -120(%rsp)
	xorq	%rbx, %r15
	xorq	%rdx, %r15
	movq	24(%rdi), %r8
	movq	64(%rdi), %rdx
	movq	%rdx, 40(%rsp)
	xorq	%r8, %rdx
	movq	104(%rdi), %rcx
	movq	184(%rdi), %rbp
	movq	%rbp, -32(%rsp)
	movq	%rcx, -88(%rsp)
	xorq	%rcx, %rbp
	xorq	%rdx, %rbp
	movq	32(%rdi), %rcx
	movq	72(%rdi), %rdx
	movq	%rdx, -104(%rsp)
	movq	%rcx, 32(%rsp)
	xorq	%rcx, %rdx
	movq	112(%rdi), %rcx
	movq	152(%rdi), %rsi
	movq	%rcx, -16(%rsp)
	movq	%rsi, -128(%rsp)
	xorq	%rsi, %rcx
	xorq	%rdx, %rcx
	movq	80(%rdi), %rdx
	movq	%rdx, -80(%rsp)
	xorq	%rdx, %rax
	movq	128(%rdi), %rsi
	movq	%rsi, %rdx
	xorq	%rsi, %r14
	movq	176(%rdi), %r11
	xorq	%r11, %r15
	movq	144(%rdi), %r12
	xorq	%r12, %rbp
	movq	%rdi, 88(%rsp)
	movq	192(%rdi), %r9
	xorq	%r9, %rcx
	movl	$8, %edi
	movq	%rdi, 48(%rsp)
	.p2align	4
.LBB8_1:
	movq	%r14, %rsi
	rolq	%rsi
	xorq	%rcx, %rsi
	movq	%rsi, %rdi
	movq	%rsi, 16(%rsp)
	movq	%rbp, %rsi
	rolq	%rsi
	rolq	%rcx
	xorq	%r14, %rsi
	movq	%rsi, %r14
	movq	%rsi, 96(%rsp)
	movq	%r15, %rsi
	rolq	%rsi
	xorq	%r15, %rcx
	xorq	%rax, %rsi
	movq	%rsi, 8(%rsp)
	rolq	%rax
	xorq	%rbp, %rax
	xorq	%rdi, %r13
	xorq	%r14, %rbx
	movq	-112(%rsp), %rbp
	xorq	%rsi, %rbp
	rolq	$43, %rbx
	rolq	$44, %rbp
	xorq	%rcx, %r12
	rolq	$21, %r12
	xorq	%rax, %r9
	movq	%rbx, %r14
	notq	%r14
	rolq	$14, %r9
	andq	%r12, %r14
	movq	%r13, %r15
	notq	%r15
	xorq	%rbp, %r14
	movq	%r14, 56(%rsp)
	andq	%rbp, %r15
	movq	%rbp, %rdi
	notq	%rdi
	andq	%rbx, %rdi
	movq	%r9, %rsi
	notq	%rsi
	andq	%r13, %rsi
	xorq	%r12, %rsi
	movq	%rsi, -112(%rsp)
	notq	%r12
	andq	%r9, %r12
	xorq	%rbx, %r12
	movq	%r12, 80(%rsp)
	xorq	%r9, %r15
	movq	%r15, (%rsp)
	leaq	.Lanon.a5d96f9c7067e19495079134f233c07d.6(%rip), %r15
	movq	48(%rsp), %rsi
	xorq	-8(%rsi,%r15), %rdi
	xorq	%r13, %rdi
	movq	%rdi, 104(%rsp)
	xorq	%rcx, %r8
	movq	-80(%rsp), %rdi
	movq	16(%rsp), %r13
	xorq	%r13, %rdi
	rolq	$28, %r8
	rolq	$3, %rdi
	movq	8(%rsp), %r12
	xorq	%r12, %rdx
	movq	-104(%rsp), %r14
	xorq	%rax, %r14
	rolq	$45, %rdx
	rolq	$20, %r14
	movq	96(%rsp), %r15
	xorq	%r15, %r11
	rolq	$61, %r11
	movq	%r14, %rsi
	notq	%rsi
	movq	%rdx, %rbx
	notq	%rbx
	andq	%rdi, %rsi
	movq	%rsi, %r9
	andq	%r11, %rbx
	xorq	%rdi, %rbx
	movq	%rbx, 64(%rsp)
	notq	%rdi
	movq	%r11, %rsi
	notq	%rsi
	andq	%r8, %rsi
	andq	%rdx, %rdi
	xorq	%rdx, %rsi
	movq	%rsi, 72(%rsp)
	xorq	%r8, %r9
	movq	%r9, -80(%rsp)
	notq	%r8
	xorq	%r14, %rdi
	movq	%rdi, -104(%rsp)
	andq	%r14, %r8
	xorq	%r11, %r8
	movq	%r8, 24(%rsp)
	movq	-96(%rsp), %r11
	xorq	%r15, %r11
	rolq	$6, %r11
	movq	-88(%rsp), %rsi
	xorq	%rcx, %rsi
	xorq	%r12, %r10
	rolq	$25, %rsi
	rolq	%r10
	movq	-128(%rsp), %r9
	xorq	%rax, %r9
	movq	-40(%rsp), %r8
	movq	%r13, %r14
	xorq	%r13, %r8
	rolq	$8, %r9
	rolq	$18, %r8
	movq	%r11, %rdx
	notq	%rdx
	andq	%rsi, %rdx
	movq	%rdx, %rdi
	movq	%r9, %rdx
	notq	%rdx
	andq	%r8, %rdx
	xorq	%rsi, %rdx
	movq	%rdx, -8(%rsp)
	notq	%rsi
	movq	%r8, %rbp
	notq	%rbp
	andq	%r10, %rbp
	xorq	%r9, %rbp
	movq	%rbp, -88(%rsp)
	andq	%r9, %rsi
	movq	%rsi, -128(%rsp)
	xorq	%r10, %rdi
	movq	%rdi, -96(%rsp)
	notq	%r10
	andq	%r11, %r10
	movq	%r10, %r13
	xorq	%r8, %r13
	movq	%r13, -40(%rsp)
	movq	-48(%rsp), %r8
	xorq	%r14, %r8
	rolq	$36, %r8
	movq	-72(%rsp), %rdx
	xorq	%r12, %rdx
	movq	-120(%rsp), %r10
	xorq	%r15, %r10
	rolq	$10, %rdx
	rolq	$15, %r10
	movq	-32(%rsp), %rdi
	xorq	%rcx, %rdi
	movq	32(%rsp), %r9
	xorq	%rax, %r9
	rolq	$56, %rdi
	rolq	$27, %r9
	xorq	-64(%rsp), %r15
	movq	%r8, %rsi
	notq	%rsi
	andq	%rdx, %rsi
	movq	%r10, %r14
	notq	%r14
	andq	%rdi, %r14
	xorq	%rdx, %r14
	movq	%r14, -72(%rsp)
	notq	%rdx
	andq	%r10, %rdx
	movq	%rdi, %r12
	notq	%r12
	andq	%r9, %r12
	xorq	%r10, %r12
	xorq	%r9, %rsi
	movq	%rsi, -32(%rsp)
	xorq	%r8, %rdx
	movq	%rdx, -48(%rsp)
	notq	%r9
	andq	%r8, %r9
	xorq	%rdi, %r9
	movq	%r9, %rdi
	movq	%r9, -120(%rsp)
	movq	80(%rsp), %r8
	xorq	64(%rsp), %r8
	movq	-8(%rsp), %rbx
	xorq	%r14, %rbx
	xorq	%r8, %rbx
	movq	-112(%rsp), %r9
	xorq	72(%rsp), %r9
	movq	%rbp, %r8
	xorq	%r12, %r8
	xorq	%r9, %r8
	movq	-128(%rsp), %r14
	xorq	%r11, %r14
	movq	%r14, -128(%rsp)
	movq	(%rsp), %r9
	xorq	24(%rsp), %r9
	xorq	%rdi, %r13
	xorq	%r9, %r13
	movq	%r13, -64(%rsp)
	xorq	40(%rsp), %rcx
	movq	-16(%rsp), %r9
	xorq	%rax, %r9
	movq	56(%rsp), %rax
	xorq	-104(%rsp), %rax
	movq	%r14, %r10
	xorq	%rdx, %r10
	xorq	%rax, %r10
	movq	16(%rsp), %rbp
	xorq	-56(%rsp), %rbp
	movq	8(%rsp), %r11
	xorq	-24(%rsp), %r11
	rolq	$62, %r15
	rolq	$41, %rbp
	rolq	$55, %rcx
	rolq	$2, %r11
	rolq	$39, %r9
	movq	%rcx, %rax
	notq	%rax
	andq	%r9, %rax
	movq	%rax, %r14
	movq	%rbp, %r13
	notq	%r13
	andq	%r11, %r13
	xorq	%r9, %r13
	notq	%r9
	movq	%r11, %rax
	notq	%rax
	andq	%rbp, %r9
	andq	%r15, %rax
	xorq	%rbp, %rax
	movq	%rax, %rbp
	movq	%rax, -56(%rsp)
	xorq	%r15, %r14
	movq	%r14, 8(%rsp)
	xorq	%rcx, %r9
	movq	%r9, 16(%rsp)
	notq	%r15
	andq	%rcx, %r15
	xorq	%r11, %r15
	movq	%r15, %rdi
	movq	-80(%rsp), %rax
	xorq	-96(%rsp), %rax
	xorq	%rsi, %rax
	xorq	%r14, %rax
	movq	104(%rsp), %rcx
	xorq	%rcx, %rax
	xorq	%r13, %rbx
	xorq	%rbp, %r8
	movq	-64(%rsp), %r11
	xorq	%r15, %r11
	xorq	%r9, %r10
	movq	%r8, %r9
	rolq	%r9
	xorq	%r10, %r9
	movq	%r10, %rdx
	rolq	%rdx
	xorq	%r11, %rdx
	movq	%rbx, %rsi
	rolq	%rsi
	xorq	%rax, %rsi
	movq	%rsi, %r14
	rolq	%r11
	rolq	%rax
	xorq	%rbx, %r11
	xorq	%r8, %rax
	xorq	%rax, %rdi
	movq	24(%rsp), %rbp
	xorq	%rax, %rbp
	xorq	%rax, -120(%rsp)
	xorq	%rax, (%rsp)
	xorq	-40(%rsp), %rax
	movq	%rax, -16(%rsp)
	movq	-8(%rsp), %rax
	xorq	%r9, %rax
	rolq	$43, %rax
	xorq	%r11, %r12
	movq	-104(%rsp), %r15
	xorq	%rsi, %r15
	rolq	$21, %r12
	rolq	$44, %r15
	xorq	%rdx, %rcx
	rolq	$14, %rdi
	movq	%rax, %rsi
	notq	%rsi
	andq	%r12, %rsi
	xorq	%r15, %rsi
	movq	%rsi, -8(%rsp)
	movq	%rcx, %rsi
	notq	%rsi
	andq	%r15, %rsi
	notq	%r15
	andq	%rax, %r15
	movq	%rdi, %r8
	notq	%r8
	andq	%rcx, %r8
	movq	%rcx, %r10
	xorq	%r12, %r8
	notq	%r12
	andq	%rdi, %r12
	xorq	%rax, %r12
	movq	%r12, -64(%rsp)
	xorq	%rdi, %rsi
	movq	%rsi, 32(%rsp)
	movq	48(%rsp), %rcx
	leaq	.Lanon.a5d96f9c7067e19495079134f233c07d.6(%rip), %rsi
	xorq	(%rcx,%rsi), %r15
	xorq	%r10, %r15
	movq	%r15, 24(%rsp)
	movq	-112(%rsp), %r10
	xorq	%r11, %r10
	rolq	$28, %r10
	movq	-96(%rsp), %rsi
	xorq	%rdx, %rsi
	movq	%rdx, %r15
	rolq	$3, %rsi
	movq	%r14, %rbx
	movq	-48(%rsp), %rax
	xorq	%r14, %rax
	rolq	$45, %rax
	rolq	$20, %rbp
	xorq	%r9, %r13
	rolq	$61, %r13
	movq	%rbp, %rdx
	notq	%rdx
	movq	%rax, %r14
	notq	%r14
	andq	%rsi, %rdx
	andq	%r13, %r14
	xorq	%rsi, %r14
	movq	%r14, -96(%rsp)
	notq	%rsi
	movq	%r13, %r14
	notq	%r14
	andq	%r10, %r14
	andq	%rax, %rsi
	xorq	%rax, %r14
	movq	%r14, 40(%rsp)
	xorq	%r10, %rdx
	movq	%rdx, -48(%rsp)
	notq	%r10
	xorq	%rbp, %rsi
	movq	%rsi, -112(%rsp)
	andq	%rbp, %r10
	xorq	%r13, %r10
	movq	%r10, -104(%rsp)
	movq	64(%rsp), %rdi
	xorq	%r9, %rdi
	movq	-72(%rsp), %rax
	xorq	%r9, %rax
	xorq	80(%rsp), %r9
	rolq	$6, %rdi
	movq	56(%rsp), %r14
	xorq	%rbx, %r14
	movq	-88(%rsp), %rdx
	movq	%r11, %r10
	xorq	%r11, %rdx
	rolq	%r14
	rolq	$25, %rdx
	movq	%rdx, -88(%rsp)
	movq	-120(%rsp), %rsi
	rolq	$8, %rsi
	movq	%rsi, -120(%rsp)
	movq	8(%rsp), %r12
	movq	%r15, %rcx
	movq	%r15, -24(%rsp)
	xorq	%r15, %r12
	rolq	$18, %r12
	movq	%rdi, %rbp
	notq	%rbp
	andq	%rdx, %rbp
	xorq	%r14, %rbp
	movq	%rdx, %r11
	notq	%r11
	movq	%r12, %rdx
	movq	%r12, %r13
	notq	%rdx
	andq	%rsi, %r11
	andq	%r14, %rdx
	movq	%rdx, %rsi
	notq	%r14
	andq	%rdi, %r14
	movq	%r14, 56(%rsp)
	xorq	%rdi, %r11
	movq	%r11, -72(%rsp)
	movq	-80(%rsp), %r15
	xorq	%rcx, %r15
	rolq	$36, %r15
	movq	-128(%rsp), %r12
	xorq	%rbx, %r12
	movq	%rbx, %rcx
	rolq	$15, %rax
	rolq	$10, %r12
	movq	-56(%rsp), %r11
	xorq	%r10, %r11
	movq	%r10, %r14
	rolq	$56, %r11
	movq	%r15, %rdi
	movq	%r15, %r10
	notq	%rdi
	movq	%rax, %r15
	notq	%r15
	andq	%r12, %rdi
	andq	%r11, %r15
	xorq	%r12, %r15
	movq	%r12, %rdx
	movq	(%rsp), %rbx
	rolq	$27, %rbx
	notq	%rdx
	andq	%rax, %rdx
	movq	%r11, %r12
	notq	%r12
	andq	%rbx, %r12
	xorq	%rax, %r12
	xorq	%rbx, %rdi
	movq	%rdi, -56(%rsp)
	xorq	%r10, %rdx
	movq	%rdx, (%rsp)
	notq	%rbx
	andq	%r10, %rbx
	xorq	%r11, %rbx
	movq	%rbx, -128(%rsp)
	movq	%rcx, %rax
	xorq	16(%rsp), %rax
	movq	-120(%rsp), %rbx
	movq	%rsi, %rdx
	xorq	%rbx, %rdx
	notq	%rbx
	movq	56(%rsp), %rdi
	xorq	%r13, %rdi
	andq	%r13, %rbx
	xorq	72(%rsp), %r14
	movq	-24(%rsp), %rcx
	xorq	-32(%rsp), %rcx
	rolq	$62, %r9
	rolq	$41, %rcx
	rolq	$55, %r14
	rolq	$2, %rax
	movq	-16(%rsp), %r10
	rolq	$39, %r10
	movq	%r14, %r13
	notq	%r13
	andq	%r10, %r13
	movq	%rcx, %r11
	notq	%r11
	andq	%rax, %r11
	xorq	%r10, %r11
	notq	%r10
	movq	%rax, %rsi
	notq	%rsi
	andq	%rcx, %r10
	andq	%r9, %rsi
	xorq	%rcx, %rsi
	xorq	%r9, %r13
	xorq	%r14, %r10
	notq	%r9
	andq	%r14, %r9
	xorq	%rax, %r9
	xorq	-88(%rsp), %rbx
	movq	-64(%rsp), %rax
	xorq	-96(%rsp), %rax
	xorq	%rbx, %rax
	movq	%r15, -120(%rsp)
	xorq	%r11, %r15
	xorq	%rax, %r15
	movq	-48(%rsp), %rax
	movq	%rbp, -80(%rsp)
	xorq	%rbp, %rax
	movq	40(%rsp), %rbp
	movq	%rdx, -88(%rsp)
	xorq	%rdx, %rbp
	movq	-8(%rsp), %r14
	xorq	-112(%rsp), %r14
	movq	32(%rsp), %rcx
	movq	%rdi, -16(%rsp)
	xorq	%rdi, %rcx
	xorq	-104(%rsp), %rcx
	movq	(%rsp), %rdi
	xorq	-72(%rsp), %r14
	xorq	-56(%rsp), %rax
	xorq	%r12, %rbp
	xorq	%r8, %rbp
	movq	%rdi, %rdx
	xorq	%rdi, %r14
	xorq	-128(%rsp), %rcx
	movq	%r13, -40(%rsp)
	xorq	%r13, %rax
	movq	24(%rsp), %r13
	xorq	%r13, %rax
	movq	%r10, -24(%rsp)
	xorq	%r10, %r14
	movq	-8(%rsp), %r10
	movq	%rsi, -32(%rsp)
	xorq	%rsi, %rbp
	xorq	%r9, %rcx
	movq	48(%rsp), %rsi
	addq	$16, %rsi
	movq	%rsi, 48(%rsp)
	cmpq	$200, %rsi
	jne	.LBB8_1
	movq	88(%rsp), %rax
	movq	%r13, (%rax)
	movq	-112(%rsp), %rcx
	movq	%rcx, 48(%rax)
	movq	%r8, 24(%rax)
	movq	-104(%rsp), %rcx
	movq	%rcx, 72(%rax)
	movq	%r10, 8(%rax)
	movq	-96(%rsp), %rcx
	movq	%rcx, 56(%rax)
	movq	-40(%rsp), %rcx
	movq	%rcx, 160(%rax)
	movq	32(%rsp), %rcx
	movq	%rcx, 32(%rax)
	movq	-48(%rsp), %rcx
	movq	%rcx, 40(%rax)
	movq	-72(%rsp), %rcx
	movq	%rcx, 88(%rax)
	movq	-120(%rsp), %rcx
	movq	%rcx, 136(%rax)
	movq	-32(%rsp), %rcx
	movq	%rcx, 184(%rax)
	movq	-64(%rsp), %rcx
	movq	%rcx, 16(%rax)
	movq	40(%rsp), %rcx
	movq	%rcx, 64(%rax)
	movq	-16(%rsp), %rcx
	movq	%rcx, 112(%rax)
	movq	-56(%rsp), %rcx
	movq	%rcx, 120(%rax)
	movq	-24(%rsp), %rcx
	movq	%rcx, 168(%rax)
	movq	-80(%rsp), %rcx
	movq	%rcx, 80(%rax)
	movq	%rbx, 96(%rax)
	movq	-88(%rsp), %rcx
	movq	%rcx, 104(%rax)
	movq	%rdx, 128(%rax)
	movq	%r12, 144(%rax)
	movq	-128(%rsp), %rcx
	movq	%rcx, 152(%rax)
	movq	%r11, 176(%rax)
	movq	%r9, 192(%rax)
	addq	$112, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end8:
	.size	_RNvCsndc0WgnAaH_9keccak2568keccak_f, .Lfunc_end8-_RNvCsndc0WgnAaH_9keccak2568keccak_f
	.cfi_endproc

	.section	.text._RNvCsndc0WgnAaH_9keccak2564hash,"ax",@progbits
	.p2align	4
	.type	_RNvCsndc0WgnAaH_9keccak2564hash,@function
_RNvCsndc0WgnAaH_9keccak2564hash:
.Lfunc_begin9:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$336, %rsp
	.cfi_def_cfa_offset 368
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %rbx
	movq	$0, 328(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 272(%rsp)
	movl	$136, %edx
	subq	%r14, %rdx
	leaq	(%rsp,%r14), %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%rsp, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, (%rsp,%r14)
	xorb	$-128, 135(%rsp)
	movq	(%rsp), %rax
	movq	%rax, 136(%rsp)
	movq	8(%rsp), %rax
	movq	%rax, 144(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 152(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	40(%rsp), %rax
	movq	%rax, 176(%rsp)
	movq	48(%rsp), %rax
	movq	%rax, 184(%rsp)
	movq	56(%rsp), %rax
	movq	%rax, 192(%rsp)
	movq	64(%rsp), %rax
	movq	%rax, 200(%rsp)
	movq	72(%rsp), %rax
	movq	%rax, 208(%rsp)
	movq	80(%rsp), %rax
	movq	%rax, 216(%rsp)
	movq	88(%rsp), %rax
	movq	%rax, 224(%rsp)
	movq	96(%rsp), %rax
	movq	%rax, 232(%rsp)
	movq	104(%rsp), %rax
	movq	%rax, 240(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 248(%rsp)
	movq	120(%rsp), %rax
	movq	%rax, 256(%rsp)
	movq	128(%rsp), %rax
	movq	%rax, 264(%rsp)
	leaq	136(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	160(%rsp), %rax
	movq	%rax, 24(%rbx)
	movq	152(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	136(%rsp), %rax
	movq	144(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	addq	$336, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end9:
	.size	_RNvCsndc0WgnAaH_9keccak2564hash, .Lfunc_end9-_RNvCsndc0WgnAaH_9keccak2564hash
	.cfi_endproc

	.section	.text._RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update,"ax",@progbits
	.p2align	4
	.type	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update,@function
_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update:
.Lfunc_begin10:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, %r14
	leaq	200(%rdi), %r13
	movq	336(%rdi), %rdi
	movq	memcpy@GOTPCREL(%rip), %rbp
	jmp	.LBB10_1
	.p2align	4
.LBB10_5:
	subq	%r12, %rbx
	addq	%r12, %r15
	testq	%rbx, %rbx
	je	.LBB10_6
.LBB10_1:
	movl	$136, %r12d
	subq	%rdi, %r12
	cmpq	%r12, %rbx
	cmovbq	%rbx, %r12
	leaq	(%r12,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB10_7
	cmpq	$137, %rsi
	jae	.LBB10_7
	addq	%r13, %rdi
	movq	%r15, %rsi
	movq	%r12, %rdx
	callq	*%rbp
	movq	336(%r14), %rdi
	addq	%r12, %rdi
	movq	%rdi, 336(%r14)
	cmpq	$136, %rdi
	jne	.LBB10_5
	movq	200(%r14), %rax
	movq	%rax, 40(%rsp)
	movq	208(%r14), %rcx
	movq	216(%r14), %rdx
	movq	224(%r14), %rsi
	movq	232(%r14), %rdi
	movq	240(%r14), %r8
	movq	248(%r14), %r9
	movq	256(%r14), %r10
	movq	264(%r14), %r11
	movq	272(%r14), %r13
	movq	280(%r14), %rbp
	movq	288(%r14), %rax
	movq	%rax, 48(%rsp)
	movq	296(%r14), %rax
	movq	%rax, 32(%rsp)
	movq	304(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	312(%r14), %rax
	movq	%rax, 16(%rsp)
	movq	320(%r14), %rax
	movq	%rax, 8(%rsp)
	movq	328(%r14), %rax
	movq	%rax, (%rsp)
	movq	40(%rsp), %rax
	xorq	%rax, (%r14)
	xorq	%rcx, 8(%r14)
	xorq	%rdx, 16(%r14)
	xorq	%rsi, 24(%r14)
	xorq	%rdi, 32(%r14)
	xorq	%r8, 40(%r14)
	xorq	%r9, 48(%r14)
	xorq	%r10, 56(%r14)
	xorq	%r11, 64(%r14)
	xorq	%r13, 72(%r14)
	leaq	200(%r14), %r13
	xorq	%rbp, 80(%r14)
	movq	memcpy@GOTPCREL(%rip), %rbp
	movq	48(%rsp), %rax
	xorq	%rax, 88(%r14)
	movq	32(%rsp), %rax
	xorq	%rax, 96(%r14)
	movq	24(%rsp), %rax
	xorq	%rax, 104(%r14)
	movq	16(%rsp), %rax
	xorq	%rax, 112(%r14)
	movq	8(%rsp), %rax
	xorq	%rax, 120(%r14)
	movq	(%rsp), %rax
	xorq	%rax, 128(%r14)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 336(%r14)
	xorl	%edi, %edi
	jmp	.LBB10_5
.LBB10_6:
	movq	%r14, %rax
	addq	$56, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB10_7:
	.cfi_def_cfa_offset 112
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end10:
	.size	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update, .Lfunc_end10-_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize,"ax",@progbits
	.p2align	4
	.type	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize,@function
_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize:
.Lfunc_begin11:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	subq	$344, %rsp
	.cfi_def_cfa_offset 384
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %r14
	movq	%rdi, %rbx
	leaq	144(%rsp), %rdi
	movl	$200, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	336(%r14), %r15
	cmpq	$137, %r15
	jae	.LBB11_3
	cmpq	$136, %r15
	je	.LBB11_4
	addq	$200, %r14
	leaq	8(%rsp), %r12
	movl	$136, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%r12, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 8(%rsp,%r15)
	xorb	$-128, 143(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 144(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 152(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 160(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 168(%rsp)
	movq	40(%rsp), %rax
	xorq	%rax, 176(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 184(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 192(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 200(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 208(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 216(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 224(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 232(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 240(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 248(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 256(%rsp)
	movq	128(%rsp), %rax
	xorq	%rax, 264(%rsp)
	movq	136(%rsp), %rax
	xorq	%rax, 272(%rsp)
	leaq	144(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	168(%rsp), %rax
	movq	%rax, 24(%rbx)
	movq	160(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	144(%rsp), %rax
	movq	152(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	addq	$344, %rsp
	.cfi_def_cfa_offset 40
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%r12
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.LBB11_3:
	.cfi_def_cfa_offset 384
	xorl	%edi, %edi
	movq	%r15, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB11_4:
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
.Lfunc_end11:
	.size	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize, .Lfunc_end11-_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	.cfi_endproc

	.section	.text._RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf,@function
_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf:
.Lfunc_begin12:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$2024, %rsp
	.cfi_def_cfa_offset 2080
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 320(%rsp)
	movq	%rdi, 184(%rsp)
	movzwl	16(%rsi), %eax
	movw	%ax, 1392(%rsp)
	movq	(%rsi), %rax
	movq	%rsi, 192(%rsp)
	movq	8(%rsi), %rsi
	movq	%rsi, 1384(%rsp)
	movq	%rax, 1376(%rsp)
	movzbl	(%rdx), %edi
	movq	8(%rdx), %r9
	movq	%rdx, 80(%rsp)
	movl	16(%rdx), %esi
	bswapq	%r9
	bswapl	%esi
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
	movq	%rdx, 1424(%rsp)
	movq	%rax, 1416(%rsp)
	movzwl	16(%rcx), %eax
	movw	%ax, 1432(%rsp)
	bswapl	%r8d
	movb	%dil, 11(%rsp)
	movb	%dil, 1394(%rsp)
	movq	%r9, 224(%rsp)
	movq	%r9, 1395(%rsp)
	movb	$7, 1403(%rsp)
	movl	%esi, 180(%rsp)
	movl	%esi, 1404(%rsp)
	movq	$0, 1408(%rsp)
	movl	%r8d, 1434(%rsp)
	leaq	328(%rsp), %r15
	leaq	1376(%rsp), %rsi
	movl	$62, %edx
	movq	%r15, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	movl	$1, %eax
	.p2align	4
.LBB12_1:
	movzbl	(%r15), %ecx
	movl	%ecx, %edx
	shrb	$4, %dl
	movb	%dl, 1375(%rsp,%rax)
	andb	$15, %cl
	movb	%cl, 1376(%rsp,%rax)
	addq	$2, %rax
	incq	%r15
	cmpq	$37, %rax
	jne	.LBB12_1
	movzbl	1376(%rsp), %eax
	movzbl	1377(%rsp), %ecx
	movzbl	1378(%rsp), %edx
	movzbl	1379(%rsp), %esi
	movzbl	1380(%rsp), %edi
	movzbl	1381(%rsp), %r8d
	movzbl	1382(%rsp), %r9d
	movzbl	1383(%rsp), %r10d
	movzbl	1384(%rsp), %r11d
	movzbl	1385(%rsp), %ebx
	movzbl	1386(%rsp), %r14d
	movzbl	1387(%rsp), %r15d
	movzbl	1388(%rsp), %r12d
	movq	%rax, 72(%rsp)
	movq	%rcx, 64(%rsp)
	addq	%rcx, %rax
	movq	%rdx, 56(%rsp)
	movq	%rsi, 48(%rsp)
	leaq	(%rdx,%rsi), %rcx
	addq	%rax, %rcx
	movq	%rdi, 96(%rsp)
	movq	%r8, 88(%rsp)
	leaq	(%rdi,%r8), %rax
	movq	%r9, 168(%rsp)
	addq	%r9, %rax
	addq	%rcx, %rax
	movq	%r10, 160(%rsp)
	movq	%r11, 152(%rsp)
	leaq	(%r10,%r11), %rcx
	movq	%rbx, 144(%rsp)
	addq	%rbx, %rcx
	movq	%r14, 128(%rsp)
	addq	%r14, %rcx
	addq	%rax, %rcx
	movzbl	1389(%rsp), %eax
	movq	%r15, 136(%rsp)
	movq	%r12, 312(%rsp)
	leaq	(%r15,%r12), %rdx
	movq	%rax, 304(%rsp)
	addq	%rax, %rdx
	movzbl	1390(%rsp), %eax
	movq	%rax, 296(%rsp)
	addq	%rax, %rdx
	movzbl	1391(%rsp), %eax
	movq	%rax, 288(%rsp)
	addq	%rax, %rdx
	addq	%rcx, %rdx
	movzbl	1392(%rsp), %eax
	movzbl	1393(%rsp), %ecx
	movzbl	1394(%rsp), %esi
	movq	%rax, 280(%rsp)
	movq	%rcx, 272(%rsp)
	addq	%rcx, %rax
	movq	%rsi, 264(%rsp)
	addq	%rsi, %rax
	movzbl	1395(%rsp), %ecx
	movq	%rcx, 256(%rsp)
	addq	%rcx, %rax
	movzbl	1396(%rsp), %ecx
	movq	%rcx, 248(%rsp)
	addq	%rcx, %rax
	movzbl	1397(%rsp), %ecx
	movq	%rcx, 240(%rsp)
	addq	%rcx, %rax
	addq	%rdx, %rax
	movzbl	1398(%rsp), %ecx
	movzbl	1399(%rsp), %r14d
	movzbl	1400(%rsp), %r15d
	movq	%rcx, 232(%rsp)
	leaq	(%rcx,%r14), %r10
	addq	%r15, %r10
	movzbl	1401(%rsp), %r12d
	addq	%r12, %r10
	movzbl	1402(%rsp), %r13d
	addq	%r13, %r10
	movzbl	1403(%rsp), %ebp
	addq	%rbp, %r10
	movzbl	1404(%rsp), %ebx
	addq	%rbx, %r10
	addq	%rax, %r10
	movzbl	1405(%rsp), %eax
	movzbl	1406(%rsp), %ecx
	movzbl	1407(%rsp), %edx
	leaq	(%rax,%rcx), %r11
	addq	%rdx, %r11
	movzbl	1408(%rsp), %esi
	addq	%rsi, %r11
	movzbl	1409(%rsp), %edi
	addq	%rdi, %r11
	movzbl	1410(%rsp), %r8d
	addq	%r8, %r11
	movzbl	1411(%rsp), %r9d
	addq	%r9, %r11
	addq	%r10, %r11
	cmpq	$340, %r11
	jne	.LBB12_24
	movq	72(%rsp), %r10
	movb	%r10b, 12(%rsp)
	movq	64(%rsp), %r10
	movb	%r10b, 13(%rsp)
	movq	56(%rsp), %r10
	movb	%r10b, 14(%rsp)
	movq	48(%rsp), %r10
	movb	%r10b, 15(%rsp)
	movq	96(%rsp), %r10
	movb	%r10b, 16(%rsp)
	movq	88(%rsp), %r10
	movb	%r10b, 17(%rsp)
	movq	168(%rsp), %r10
	movb	%r10b, 18(%rsp)
	movq	160(%rsp), %r10
	movb	%r10b, 19(%rsp)
	movq	152(%rsp), %r10
	movb	%r10b, 20(%rsp)
	movq	144(%rsp), %r10
	movb	%r10b, 21(%rsp)
	movq	128(%rsp), %r10
	movb	%r10b, 22(%rsp)
	movq	136(%rsp), %r10
	movb	%r10b, 23(%rsp)
	movq	312(%rsp), %r10
	movb	%r10b, 24(%rsp)
	movq	304(%rsp), %r10
	movb	%r10b, 25(%rsp)
	movq	296(%rsp), %r10
	movb	%r10b, 26(%rsp)
	movq	288(%rsp), %r10
	movb	%r10b, 27(%rsp)
	movq	280(%rsp), %r10
	movb	%r10b, 28(%rsp)
	movq	272(%rsp), %r10
	movb	%r10b, 29(%rsp)
	movq	264(%rsp), %r10
	movb	%r10b, 30(%rsp)
	movq	256(%rsp), %r10
	movb	%r10b, 31(%rsp)
	movq	248(%rsp), %r10
	movb	%r10b, 32(%rsp)
	movq	240(%rsp), %r10
	movb	%r10b, 33(%rsp)
	movq	232(%rsp), %r10
	movb	%r10b, 34(%rsp)
	movb	%r14b, 35(%rsp)
	movb	%r15b, 36(%rsp)
	movb	%r12b, 37(%rsp)
	movb	%r13b, 38(%rsp)
	movb	%bpl, 39(%rsp)
	movb	%bl, 40(%rsp)
	movb	%al, 41(%rsp)
	movb	%cl, 42(%rsp)
	movb	%dl, 43(%rsp)
	movb	%sil, 44(%rsp)
	movb	%dil, 45(%rsp)
	movb	%r8b, 46(%rsp)
	movb	%r9b, 47(%rsp)
	movq	80(%rsp), %rcx
	movzbl	(%rcx), %eax
	movb	%al, 160(%rsp)
	movq	8(%rcx), %rax
	movl	16(%rcx), %ecx
	bswapq	%rax
	movq	%rax, 152(%rsp)
	bswapl	%ecx
	movl	%ecx, 144(%rsp)
	leaq	528(%rsp), %r14
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %rbx
	movq	memcpy@GOTPCREL(%rip), %r12
	jmp	.LBB12_4
	.p2align	4
.LBB12_22:
	movzwl	120(%rsp), %eax
	movw	%ax, 344(%rsp)
	movq	104(%rsp), %rcx
	movq	112(%rsp), %rdx
	movq	%rdx, 336(%rsp)
	movq	136(%rsp), %rsi
	movq	%rcx, 1376(%rsp,%rsi,2)
	movw	%ax, 1392(%rsp,%rsi,2)
	movq	%rdx, 1384(%rsp,%rsi,2)
	movq	128(%rsp), %rax
	incq	%rax
	cmpq	$36, %rax
	je	.LBB12_23
.LBB12_4:
	movzbl	12(%rsp,%rax), %r13d
	movq	%rax, 128(%rsp)
	leaq	(%rax,%rax,8), %rdx
	movq	320(%rsp), %rcx
	movzwl	16(%rcx,%rdx,2), %eax
	movw	%ax, 120(%rsp)
	movq	(%rcx,%rdx,2), %rax
	movq	%rdx, 136(%rsp)
	movq	8(%rcx,%rdx,2), %rcx
	movq	%rcx, 112(%rsp)
	movq	%rax, 104(%rsp)
	cmpq	$14, %r13
	ja	.LBB12_22
	movq	128(%rsp), %rax
	bswapl	%eax
	movl	%eax, 168(%rsp)
	.p2align	4
.LBB12_6:
	movzwl	120(%rsp), %eax
	movw	%ax, 1128(%rsp)
	movq	104(%rsp), %rax
	movq	112(%rsp), %rcx
	movq	%rcx, 1120(%rsp)
	movq	%rax, 1112(%rsp)
	movq	%r13, 1136(%rsp)
	movl	%r13d, %eax
	bswapl	%eax
	movzbl	160(%rsp), %ecx
	movb	%cl, 202(%rsp)
	movq	152(%rsp), %rcx
	movq	%rcx, 203(%rsp)
	movb	$0, 211(%rsp)
	movl	144(%rsp), %ecx
	movl	%ecx, 212(%rsp)
	movl	168(%rsp), %ecx
	movl	%ecx, 216(%rsp)
	movl	%eax, 220(%rsp)
	movl	$344, %edx
	leaq	328(%rsp), %rdi
	xorl	%esi, %esi
	callq	*%rbx
	movq	192(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, (%r14)
	movq	%rcx, 8(%r14)
	movzwl	16(%rdx), %eax
	movw	%ax, 16(%r14)
	movq	664(%rsp), %r15
	addq	$18, %r15
	movq	%r15, 664(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_8
	movq	528(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	536(%rsp), %rcx
	movq	544(%rsp), %rdx
	movq	552(%rsp), %rsi
	movq	560(%rsp), %rdi
	movq	568(%rsp), %r8
	movq	576(%rsp), %r9
	movq	584(%rsp), %r10
	movq	592(%rsp), %r11
	movq	600(%rsp), %rbx
	movq	608(%rsp), %r15
	movq	%r13, 88(%rsp)
	movq	616(%rsp), %r13
	movq	624(%rsp), %rbp
	movq	632(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	640(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	648(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	656(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 328(%rsp)
	xorq	%rcx, 336(%rsp)
	xorq	%rdx, 344(%rsp)
	xorq	%rsi, 352(%rsp)
	xorq	%rdi, 360(%rsp)
	xorq	%r8, 368(%rsp)
	xorq	%r9, 376(%rsp)
	xorq	%r10, 384(%rsp)
	xorq	%r11, 392(%rsp)
	xorq	%rbx, 400(%rsp)
	xorq	%r15, 408(%rsp)
	xorq	%r13, 416(%rsp)
	movq	88(%rsp), %r13
	xorq	%rbp, 424(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 432(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 440(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 456(%rsp)
	leaq	328(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 664(%rsp)
	xorl	%r15d, %r15d
.LBB12_8:
	incq	%r13
	movq	%r13, 88(%rsp)
	movl	$22, %r13d
	leaq	202(%rsp), %rbp
	jmp	.LBB12_9
	.p2align	4
.LBB12_13:
	subq	%rbx, %r13
	addq	%rbx, %rbp
	testq	%r13, %r13
	je	.LBB12_14
.LBB12_9:
	movl	$136, %ebx
	subq	%r15, %rbx
	cmpq	%rbx, %r13
	cmovbq	%r13, %rbx
	leaq	(%rbx,%r15), %rsi
	cmpq	%r15, %rsi
	jb	.LBB12_26
	cmpq	$137, %rsi
	jae	.LBB12_26
	addq	%r14, %r15
	movq	%r15, %rdi
	movq	%rbp, %rsi
	movq	%rbx, %rdx
	callq	*%r12
	movq	664(%rsp), %r15
	addq	%rbx, %r15
	movq	%r15, 664(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_13
	movq	528(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	536(%rsp), %rcx
	movq	544(%rsp), %rdx
	movq	552(%rsp), %rsi
	movq	560(%rsp), %rdi
	movq	568(%rsp), %r8
	movq	576(%rsp), %r9
	movq	584(%rsp), %r10
	movq	592(%rsp), %r11
	movq	600(%rsp), %r15
	movq	608(%rsp), %r14
	movq	616(%rsp), %r12
	movq	624(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	632(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	640(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	648(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	656(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 328(%rsp)
	xorq	%rcx, 336(%rsp)
	xorq	%rdx, 344(%rsp)
	xorq	%rsi, 352(%rsp)
	xorq	%rdi, 360(%rsp)
	xorq	%r8, 368(%rsp)
	xorq	%r9, 376(%rsp)
	xorq	%r10, 384(%rsp)
	xorq	%r11, 392(%rsp)
	xorq	%r15, 400(%rsp)
	xorq	%r14, 408(%rsp)
	leaq	528(%rsp), %r14
	xorq	%r12, 416(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	80(%rsp), %rax
	xorq	%rax, 424(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 432(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 440(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 456(%rsp)
	leaq	328(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 664(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB12_13
	.p2align	4
.LBB12_14:
	movl	$18, %r13d
	leaq	1112(%rsp), %rbp
	jmp	.LBB12_15
	.p2align	4
.LBB12_19:
	subq	%rbx, %r13
	addq	%rbx, %rbp
	testq	%r13, %r13
	je	.LBB12_20
.LBB12_15:
	movl	$136, %ebx
	subq	%r15, %rbx
	cmpq	%rbx, %r13
	cmovbq	%r13, %rbx
	leaq	(%rbx,%r15), %rsi
	cmpq	%r15, %rsi
	jb	.LBB12_26
	cmpq	$137, %rsi
	jae	.LBB12_26
	addq	%r14, %r15
	movq	%r15, %rdi
	movq	%rbp, %rsi
	movq	%rbx, %rdx
	callq	*%r12
	movq	664(%rsp), %r15
	addq	%rbx, %r15
	movq	%r15, 664(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_19
	movq	528(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	536(%rsp), %rcx
	movq	544(%rsp), %rdx
	movq	552(%rsp), %rsi
	movq	560(%rsp), %rdi
	movq	568(%rsp), %r8
	movq	576(%rsp), %r9
	movq	584(%rsp), %r10
	movq	592(%rsp), %r11
	movq	600(%rsp), %r14
	movq	608(%rsp), %r15
	movq	616(%rsp), %r12
	movq	624(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	632(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	640(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	648(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	656(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 328(%rsp)
	xorq	%rcx, 336(%rsp)
	xorq	%rdx, 344(%rsp)
	xorq	%rsi, 352(%rsp)
	xorq	%rdi, 360(%rsp)
	xorq	%r8, 368(%rsp)
	xorq	%r9, 376(%rsp)
	xorq	%r10, 384(%rsp)
	xorq	%r11, 392(%rsp)
	xorq	%r14, 400(%rsp)
	leaq	528(%rsp), %r14
	xorq	%r15, 408(%rsp)
	xorq	%r12, 416(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	80(%rsp), %rax
	xorq	%rax, 424(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 432(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 440(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 456(%rsp)
	leaq	328(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 664(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB12_19
	.p2align	4
.LBB12_20:
	movl	$200, %edx
	leaq	1144(%rsp), %r13
	movq	%r13, %rdi
	leaq	328(%rsp), %rsi
	callq	*%r12
	cmpq	$137, %r15
	jae	.LBB12_27
	movl	$136, %edx
	leaq	976(%rsp), %rbp
	movq	%rbp, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movq	%rbp, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	callq	*%r12
	xorb	$1, 976(%rsp,%r15)
	xorb	$-128, 1111(%rsp)
	movq	976(%rsp), %rax
	xorq	%rax, 1144(%rsp)
	movq	984(%rsp), %rax
	xorq	%rax, 1152(%rsp)
	movq	992(%rsp), %rax
	xorq	%rax, 1160(%rsp)
	movq	1000(%rsp), %rax
	xorq	%rax, 1168(%rsp)
	movq	1008(%rsp), %rax
	xorq	%rax, 1176(%rsp)
	movq	1016(%rsp), %rax
	xorq	%rax, 1184(%rsp)
	movq	1024(%rsp), %rax
	xorq	%rax, 1192(%rsp)
	movq	1032(%rsp), %rax
	xorq	%rax, 1200(%rsp)
	movq	1040(%rsp), %rax
	xorq	%rax, 1208(%rsp)
	movq	1048(%rsp), %rax
	xorq	%rax, 1216(%rsp)
	movq	1056(%rsp), %rax
	xorq	%rax, 1224(%rsp)
	movq	1064(%rsp), %rax
	xorq	%rax, 1232(%rsp)
	movq	1072(%rsp), %rax
	xorq	%rax, 1240(%rsp)
	movq	1080(%rsp), %rax
	xorq	%rax, 1248(%rsp)
	movq	1088(%rsp), %rax
	xorq	%rax, 1256(%rsp)
	movq	1096(%rsp), %rax
	xorq	%rax, 1264(%rsp)
	movq	1104(%rsp), %rax
	xorq	%rax, 1272(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	1168(%rsp), %rax
	movq	%rax, 1000(%rsp)
	movq	1144(%rsp), %rax
	movq	1152(%rsp), %rcx
	movq	%rax, 976(%rsp)
	movq	1160(%rsp), %rdx
	movq	%rax, 104(%rsp)
	movq	%rcx, 112(%rsp)
	movw	%dx, 120(%rsp)
	movq	88(%rsp), %r13
	cmpq	$15, %r13
	jne	.LBB12_6
	jmp	.LBB12_22
.LBB12_24:
	movq	184(%rsp), %rax
	movb	$0, (%rax)
.LBB12_25:
	addq	$2024, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB12_26:
	.cfi_def_cfa_offset 2080
	movq	%r15, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB12_23:
	leaq	328(%rsp), %rbx
	leaq	1376(%rsp), %rsi
	movl	$648, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movzbl	11(%rsp), %eax
	movb	%al, 1144(%rsp)
	movq	224(%rsp), %rax
	movq	%rax, 1145(%rsp)
	movb	$1, 1153(%rsp)
	movl	180(%rsp), %eax
	movl	%eax, 1154(%rsp)
	movq	$0, 1158(%rsp)
	leaq	1376(%rsp), %r15
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%r15, %rdi
	movq	192(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1144(%rsp), %rsi
	movl	$22, %edx
	movq	%r15, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$648, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1344(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movl	44(%rsp), %eax
	movl	%eax, 1408(%rsp)
	movq	36(%rsp), %rax
	movq	%rax, 1400(%rsp)
	movq	28(%rsp), %rcx
	movq	%rcx, 1392(%rsp)
	movq	12(%rsp), %rdx
	movq	20(%rsp), %rsi
	movq	%rsi, 1384(%rsp)
	movq	%rdx, 1376(%rsp)
	movzwl	1360(%rsp), %edi
	movw	%di, 1428(%rsp)
	movq	1344(%rsp), %rdi
	movq	1352(%rsp), %r8
	movq	%r8, 1420(%rsp)
	movq	%rdi, 1412(%rsp)
	movq	184(%rsp), %rdi
	movq	%rax, 25(%rdi)
	movq	%rcx, 17(%rdi)
	movq	%rsi, 9(%rdi)
	movq	%rdx, 1(%rdi)
	movq	1408(%rsp), %rax
	movq	%rax, 33(%rdi)
	movq	1416(%rsp), %rax
	movq	%rax, 41(%rdi)
	movq	1422(%rsp), %rax
	movq	%rax, 47(%rdi)
	movb	$1, (%rdi)
	jmp	.LBB12_25
.LBB12_27:
	xorl	%edi, %edi
	movq	%r15, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end12:
	.size	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf, .Lfunc_end12-_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	.cfi_endproc

	.section	.text._RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold,@function
_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold:
.Lfunc_begin13:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$536, %rsp
	.cfi_def_cfa_offset 592
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 72(%rsp)
	movq	%r8, %r15
	movq	%rsi, 64(%rsp)
	movq	%rdi, 56(%rsp)
	movl	16(%rdx), %ebx
	movzwl	16(%rcx), %eax
	movw	%ax, 32(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 24(%rsp)
	movq	%rax, 16(%rsp)
	leaq	98(%rsp), %r14
	movq	8(%rdx), %r12
	bswapq	%r12
	movzbl	(%rdx), %eax
	movb	%al, 15(%rsp)
	xorl	%r13d, %r13d
	leaq	192(%rsp), %rbp
	.p2align	4
.LBB13_1:
	movzwl	32(%rsp), %eax
	movw	%ax, 168(%rsp)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rcx, 160(%rsp)
	movl	$1, %edx
	movl	%r13d, %ecx
	shlq	%cl, %rdx
	testl	%ebx, %edx
	movq	%r15, %rcx
	leaq	152(%rsp), %rdx
	cmoveq	%rdx, %rcx
	movq	%rax, 152(%rsp)
	movq	%rdx, %rax
	cmoveq	%r15, %rax
	movzwl	16(%rcx), %edx
	movw	%dx, 96(%rsp)
	movq	(%rcx), %rdx
	movq	8(%rcx), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rdx, 80(%rsp)
	movzwl	16(%rax), %ecx
	movw	%cx, 16(%r14)
	movq	(%rax), %rdx
	movq	8(%rax), %rax
	movq	%rax, 8(%r14)
	movq	%rbx, %rax
	movl	%r13d, %ecx
	shrq	%cl, %rax
	movq	%rdx, (%r14)
	shrl	%eax
	incq	%r13
	movl	%r13d, %ecx
	bswapl	%ecx
	bswapl	%eax
	movzbl	15(%rsp), %edx
	movb	%dl, 34(%rsp)
	movq	%r12, 35(%rsp)
	movb	$2, 43(%rsp)
	movl	$0, 44(%rsp)
	movl	%ecx, 48(%rsp)
	movl	%eax, 52(%rsp)
	movl	$344, %edx
	movq	%rbp, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbp, %rdi
	movq	64(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbp, %rdi
	leaq	34(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$36, %edx
	movq	%rbp, %rdi
	leaq	80(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	120(%rsp), %rdi
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	120(%rsp), %rax
	movq	128(%rsp), %rcx
	movq	%rax, 16(%rsp)
	movq	%rcx, 24(%rsp)
	movzwl	136(%rsp), %eax
	movw	%ax, 32(%rsp)
	addq	$18, %r15
	cmpq	%r13, 72(%rsp)
	jne	.LBB13_1
	movzwl	32(%rsp), %eax
	movq	56(%rsp), %rdx
	movw	%ax, 16(%rdx)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	addq	$536, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end13:
	.size	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold, .Lfunc_end13-_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	.cfi_endproc

	.type	.Lanon.a5d96f9c7067e19495079134f233c07d.6,@object
	.section	.rodata..Lanon.a5d96f9c7067e19495079134f233c07d.6,"a",@progbits
	.p2align	3, 0x0
.Lanon.a5d96f9c7067e19495079134f233c07d.6:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.a5d96f9c7067e19495079134f233c07d.6, 192

	.type	.Lanon.cb197ab33080babb539ef87787977ec7.5,@object
	.section	.rodata..Lanon.cb197ab33080babb539ef87787977ec7.5,"a",@progbits
.Lanon.cb197ab33080babb539ef87787977ec7.5:
	.ascii	"\000(leanSPHINCS:n18:h5.5.18:k16a10w16v36T340"
	.size	.Lanon.cb197ab33080babb539ef87787977ec7.5, 42

	.type	.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0,@object
	.section	.rodata..Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0,"a",@progbits
.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0:
	.ascii	"\000\032leanXMSS:n18:h32:w4v72T147"
	.size	.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0, 28

	.section	.debug_abbrev,"",@progbits
	.byte	1
	.byte	17
	.byte	1
	.byte	37
	.byte	14
	.byte	19
	.byte	5
	.byte	3
	.byte	14
	.byte	16
	.byte	23
	.byte	27
	.byte	14
	.byte	17
	.byte	1
	.byte	85
	.byte	23
	.byte	0
	.byte	0
	.byte	2
	.byte	57
	.byte	1
	.byte	3
	.byte	14
	.byte	0
	.byte	0
	.byte	3
	.byte	46
	.byte	0
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	64
	.byte	24
	.byte	110
	.byte	14
	.byte	3
	.byte	14
	.byte	58
	.byte	11
	.byte	59
	.byte	11
	.byte	54
	.byte	11
	.byte	63
	.byte	25
	.ascii	"\207\001"
	.byte	25
	.byte	0
	.byte	0
	.byte	0
	.section	.debug_info,"",@progbits
.Lcu_begin0:
	.long	.Ldebug_info_end0-.Ldebug_info_start0
.Ldebug_info_start0:
	.short	4
	.long	.debug_abbrev
	.byte	8
	.byte	1
	.long	.Linfo_string0
	.short	28
	.long	.Linfo_string1
	.long	.Lline_table_start0
	.long	.Linfo_string2
	.quad	0
	.long	.Ldebug_ranges0
	.byte	2
	.long	.Linfo_string3
	.byte	2
	.long	.Linfo_string4
	.byte	3
	.quad	.Lfunc_begin6
	.long	.Lfunc_end6-.Lfunc_begin6
	.byte	1
	.byte	86
	.long	.Linfo_string7
	.long	.Linfo_string8
	.byte	1
	.byte	60
	.byte	3


	.byte	0
	.byte	2
	.long	.Linfo_string5
	.byte	2
	.long	.Linfo_string6
	.byte	3
	.quad	.Lfunc_begin7
	.long	.Lfunc_end7-.Lfunc_begin7
	.byte	1
	.byte	86
	.long	.Linfo_string9
	.long	.Linfo_string10
	.byte	2
	.byte	39
	.byte	3


	.byte	0
	.byte	0
	.byte	0
	.byte	0
.Ldebug_info_end0:
	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt,"ax",@progbits
.Lsec_end0:
	.section	.text.unlikely._RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail,"ax",@progbits
.Lsec_end1:
	.section	.debug_aranges,"",@progbits
	.long	60
	.short	2
	.long	.Lcu_begin0
	.byte	8
	.byte	0
	.zero	4,255
	.quad	.Lfunc_begin6
	.quad	.Lsec_end0-.Lfunc_begin6
	.quad	.Lfunc_begin7
	.quad	.Lsec_end1-.Lfunc_begin7
	.quad	0
	.quad	0
	.section	.debug_ranges,"",@progbits
.Ldebug_ranges0:
	.quad	.Lfunc_begin6
	.quad	.Lfunc_end6
	.quad	.Lfunc_begin7
	.quad	.Lfunc_end7
	.quad	0
	.quad	0
	.section	.debug_str,"MS",@progbits,1
.Linfo_string0:
	.asciz	"clang LLVM (rustc version 1.99.1 (58cf8f9c3 2026-10-13))"
.Linfo_string1:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/lib.rs/@/core.ed37fd7903368ee-cgu.0"
.Linfo_string2:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67"
.Linfo_string3:
	.asciz	"core"
.Linfo_string4:
	.asciz	"panicking"
.Linfo_string5:
	.asciz	"slice"
.Linfo_string6:
	.asciz	"index"
.Linfo_string7:
	.asciz	"_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt"
.Linfo_string8:
	.asciz	"panic_fmt"
.Linfo_string9:
	.asciz	"_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail"
.Linfo_string10:
	.asciz	"slice_index_fail"
	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
	.section	.debug_line,"",@progbits
.Lline_table_start0:
