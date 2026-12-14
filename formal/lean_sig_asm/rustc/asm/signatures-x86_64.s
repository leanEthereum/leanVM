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
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$872, %rsp
	.cfi_def_cfa_offset 17312
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r12
	movq	%rsi, 32(%rsp)
	movl	36(%rdi), %eax
	movl	%eax, 76(%rsp)
	movq	20(%rdi), %rax
	movq	28(%rdi), %rcx
	movq	%rcx, 68(%rsp)
	movq	%rax, 60(%rsp)
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	%rax, 40(%rsp)
	movq	%rcx, 48(%rsp)
	movl	16(%rdi), %eax
	movl	%eax, 56(%rsp)
	leaq	812(%rsp), %r13
	xorl	%r15d, %r15d
	leaq	792(%rsp), %r14
	.p2align	4
.LBB4_1:
	movl	36(%r12,%r15), %eax
	leaq	2592(%rsp), %rdx
	movl	%eax, 16(%rdx)
	movq	20(%r12,%r15), %rax
	movq	28(%r12,%r15), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	movl	56(%r12,%r15), %eax
	movl	%eax, 808(%rsp)
	movq	40(%r12,%r15), %rax
	movq	48(%r12,%r15), %rcx
	movq	%rcx, 800(%rsp)
	movq	%rax, 792(%rsp)
	movl	76(%r12,%r15), %eax
	movl	%eax, 16(%r13)
	movq	60(%r12,%r15), %rax
	movq	68(%r12,%r15), %rcx
	movq	%rcx, 8(%r13)
	movq	%rax, (%r13)
	movl	96(%r12,%r15), %eax
	movl	%eax, 36(%r13)
	movq	80(%r12,%r15), %rax
	movq	88(%r12,%r15), %rcx
	movq	%rcx, 28(%r13)
	movq	%rax, 20(%r13)
	movl	116(%r12,%r15), %eax
	movl	%eax, 56(%r13)
	movq	100(%r12,%r15), %rax
	movq	108(%r12,%r15), %rcx
	movq	%rcx, 48(%r13)
	movq	%rax, 40(%r13)
	movl	136(%r12,%r15), %eax
	movl	%eax, 76(%r13)
	movq	120(%r12,%r15), %rax
	movq	128(%r12,%r15), %rcx
	movq	%rcx, 68(%r13)
	movq	%rax, 60(%r13)
	movl	156(%r12,%r15), %eax
	movl	%eax, 96(%r13)
	movq	140(%r12,%r15), %rax
	movq	148(%r12,%r15), %rcx
	movq	%rcx, 88(%r13)
	movq	%rax, 80(%r13)
	movl	176(%r12,%r15), %eax
	movl	%eax, 116(%r13)
	movq	160(%r12,%r15), %rax
	movq	168(%r12,%r15), %rcx
	movq	%rcx, 108(%r13)
	movq	%rax, 100(%r13)
	movl	196(%r12,%r15), %eax
	movl	%eax, 136(%r13)
	movq	180(%r12,%r15), %rax
	movq	188(%r12,%r15), %rcx
	movq	%rcx, 128(%r13)
	movq	%rax, 120(%r13)
	movl	216(%r12,%r15), %eax
	movl	%eax, 156(%r13)
	movq	200(%r12,%r15), %rax
	movq	208(%r12,%r15), %rcx
	movq	%rcx, 148(%r13)
	movq	%rax, 140(%r13)
	movl	236(%r12,%r15), %eax
	movl	%eax, 176(%r13)
	movq	220(%r12,%r15), %rax
	movq	228(%r12,%r15), %rcx
	movq	%rcx, 168(%r13)
	movq	%rax, 160(%r13)
	movl	$200, %edx
	leaq	2392(%rsp), %rbp
	movq	%rbp, %rdi
	movq	%r14, %rsi
	movq	memcpy@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movl	$220, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*%rbx
	leaq	(%rsp,%r15), %rdi
	addq	$9168, %rdi
	movl	$220, %edx
	movq	%r14, %rsi
	callq	*%rbx
	addq	$220, %r15
	cmpq	$3740, %r15
	jne	.LBB4_1
	leaq	292(%rsp), %rdi
	xorl	%ebp, %ebp
	movl	$500, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	3760(%r12), %eax
	movl	%eax, 24(%rsp)
	movl	3780(%r12), %eax
	movl	%eax, 2408(%rsp)
	movq	3764(%r12), %rax
	movq	3772(%r12), %rcx
	movq	%rcx, 2400(%rsp)
	movq	%rax, 2392(%rsp)
	movl	3800(%r12), %eax
	movl	%eax, 2428(%rsp)
	movq	3784(%r12), %rax
	movq	3792(%r12), %rcx
	movq	%rcx, 2420(%rsp)
	movq	%rax, 2412(%rsp)
	movl	3820(%r12), %eax
	movl	%eax, 2448(%rsp)
	movq	3804(%r12), %rax
	movq	3812(%r12), %rcx
	movq	%rcx, 2440(%rsp)
	movq	%rax, 2432(%rsp)
	movq	3824(%r12), %rax
	movq	3832(%r12), %rcx
	movq	%rax, 2452(%rsp)
	movq	%rcx, 2460(%rsp)
	movl	3840(%r12), %eax
	movl	%eax, 2468(%rsp)
	movq	3844(%r12), %rax
	movq	3852(%r12), %rcx
	movq	%rcx, 2480(%rsp)
	movl	3860(%r12), %ecx
	movl	%ecx, 2488(%rsp)
	movq	%rax, 2472(%rsp)
	movq	3864(%r12), %rax
	movq	3872(%r12), %rcx
	movq	%rax, 2492(%rsp)
	movq	%rcx, 2500(%rsp)
	movl	3880(%r12), %eax
	movl	%eax, 2508(%rsp)
	movq	3884(%r12), %rax
	movq	3892(%r12), %rcx
	movq	%rax, 2512(%rsp)
	movq	%rcx, 2520(%rsp)
	movl	3900(%r12), %eax
	movl	%eax, 2528(%rsp)
	movq	3904(%r12), %rax
	movq	3912(%r12), %rcx
	movq	%rax, 2532(%rsp)
	movl	3920(%r12), %eax
	movl	%eax, 2548(%rsp)
	movq	%rcx, 2540(%rsp)
	movl	3940(%r12), %eax
	movl	%eax, 2568(%rsp)
	movq	3924(%r12), %rax
	movq	3932(%r12), %rcx
	movq	%rcx, 2560(%rsp)
	movq	%rax, 2552(%rsp)
	movq	3944(%r12), %rax
	movq	3952(%r12), %rcx
	movq	%rax, 2572(%rsp)
	movq	%rcx, 2580(%rsp)
	movl	3960(%r12), %eax
	movl	%eax, 2588(%rsp)
	movq	3964(%r12), %rax
	movq	3972(%r12), %rcx
	movq	%rax, 2592(%rsp)
	movq	%rcx, 2600(%rsp)
	movl	3980(%r12), %eax
	movl	%eax, 2608(%rsp)
	movq	3984(%r12), %rax
	movq	3992(%r12), %rcx
	movq	%rax, 2612(%rsp)
	movq	%rcx, 2620(%rsp)
	movl	4000(%r12), %eax
	movl	%eax, 2628(%rsp)
	movq	4004(%r12), %rax
	movq	4012(%r12), %rcx
	movq	%rax, 2632(%rsp)
	movq	%rcx, 2640(%rsp)
	movl	4020(%r12), %eax
	movl	%eax, 2648(%rsp)
	movq	4024(%r12), %rax
	movq	4032(%r12), %rcx
	movq	%rax, 2652(%rsp)
	movl	4040(%r12), %eax
	movl	%eax, 2668(%rsp)
	movq	%rcx, 2660(%rsp)
	movl	4060(%r12), %eax
	movl	%eax, 2688(%rsp)
	movq	4044(%r12), %rax
	movq	4052(%r12), %rcx
	movq	%rcx, 2680(%rsp)
	movq	%rax, 2672(%rsp)
	movq	4064(%r12), %rax
	movq	4072(%r12), %rcx
	movq	%rax, 2692(%rsp)
	movq	%rcx, 2700(%rsp)
	movl	4080(%r12), %eax
	movl	%eax, 2708(%rsp)
	movq	4084(%r12), %rax
	movq	4092(%r12), %rcx
	movq	%rax, 2712(%rsp)
	movq	%rcx, 2720(%rsp)
	movl	4100(%r12), %eax
	movl	%eax, 2728(%rsp)
	movq	4104(%r12), %rax
	movq	4112(%r12), %rcx
	movq	%rax, 2732(%rsp)
	movq	%rcx, 2740(%rsp)
	movl	4120(%r12), %eax
	movl	%eax, 2748(%rsp)
	movq	4124(%r12), %rax
	movq	4132(%r12), %rcx
	movq	%rax, 2752(%rsp)
	movq	%rcx, 2760(%rsp)
	movl	4140(%r12), %eax
	movl	%eax, 2768(%rsp)
	movq	4144(%r12), %rax
	movq	4152(%r12), %rcx
	movq	%rax, 2772(%rsp)
	movl	4160(%r12), %eax
	movl	%eax, 2788(%rsp)
	movq	%rcx, 2780(%rsp)
	movl	4180(%r12), %eax
	movl	%eax, 2808(%rsp)
	movq	4164(%r12), %rax
	movq	4172(%r12), %rcx
	movq	%rcx, 2800(%rsp)
	movq	%rax, 2792(%rsp)
	movq	4184(%r12), %rax
	movq	4192(%r12), %rcx
	movq	%rax, 2812(%rsp)
	movq	%rcx, 2820(%rsp)
	movl	4200(%r12), %eax
	movl	%eax, 2828(%rsp)
	movq	4204(%r12), %rax
	movq	4212(%r12), %rcx
	movq	%rax, 2832(%rsp)
	movq	%rcx, 2840(%rsp)
	movl	4220(%r12), %eax
	movl	%eax, 2848(%rsp)
	movq	4224(%r12), %rax
	movq	4232(%r12), %rcx
	movq	%rax, 2852(%rsp)
	movq	%rcx, 2860(%rsp)
	movl	4240(%r12), %eax
	movl	%eax, 2868(%rsp)
	movq	4244(%r12), %rax
	movq	4252(%r12), %rcx
	movq	%rax, 2872(%rsp)
	movq	%rcx, 2880(%rsp)
	movl	4260(%r12), %eax
	movl	%eax, 2888(%rsp)
	movq	4264(%r12), %rax
	movq	4272(%r12), %rcx
	movq	%rax, 2892(%rsp)
	movl	4280(%r12), %eax
	movl	%eax, 2908(%rsp)
	movq	%rcx, 2900(%rsp)
	movl	4300(%r12), %eax
	movl	%eax, 2928(%rsp)
	movq	4284(%r12), %rax
	movq	4292(%r12), %rcx
	movq	%rcx, 2920(%rsp)
	movq	%rax, 2912(%rsp)
	movq	4304(%r12), %rax
	movq	4312(%r12), %rcx
	movq	%rax, 2932(%rsp)
	movq	%rcx, 2940(%rsp)
	movl	4320(%r12), %eax
	movl	%eax, 2948(%rsp)
	movq	4324(%r12), %rax
	movq	4332(%r12), %rcx
	movq	%rax, 2952(%rsp)
	movq	%rcx, 2960(%rsp)
	movl	4340(%r12), %eax
	movl	%eax, 2968(%rsp)
	movq	4344(%r12), %rax
	movq	4352(%r12), %rcx
	movq	%rax, 2972(%rsp)
	movq	%rcx, 2980(%rsp)
	movl	4360(%r12), %eax
	movl	%eax, 2988(%rsp)
	movq	4364(%r12), %rax
	movq	4372(%r12), %rcx
	movq	%rax, 2992(%rsp)
	movq	%rcx, 3000(%rsp)
	movl	4380(%r12), %eax
	movl	%eax, 3008(%rsp)
	movq	4384(%r12), %rax
	movq	4392(%r12), %rcx
	movq	%rax, 3012(%rsp)
	movl	4400(%r12), %eax
	movl	%eax, 3028(%rsp)
	movq	%rcx, 3020(%rsp)
	movl	4420(%r12), %eax
	movl	%eax, 3048(%rsp)
	movq	4404(%r12), %rax
	movq	4412(%r12), %rcx
	movq	%rcx, 3040(%rsp)
	movq	%rax, 3032(%rsp)
	movq	4424(%r12), %rax
	movq	4432(%r12), %rcx
	movq	%rax, 3052(%rsp)
	movq	%rcx, 3060(%rsp)
	movl	4440(%r12), %eax
	movl	%eax, 3068(%rsp)
	movq	4444(%r12), %rax
	movq	4452(%r12), %rcx
	movq	%rax, 3072(%rsp)
	movq	%rcx, 3080(%rsp)
	movl	4460(%r12), %eax
	movl	%eax, 3088(%rsp)
	movq	4464(%r12), %rax
	movq	4472(%r12), %rcx
	movq	%rax, 3092(%rsp)
	movq	%rcx, 3100(%rsp)
	movl	4480(%r12), %eax
	movl	%eax, 3108(%rsp)
	movq	4484(%r12), %rax
	movq	4492(%r12), %rcx
	movq	%rax, 3112(%rsp)
	movq	%rcx, 3120(%rsp)
	movl	4500(%r12), %eax
	movl	%eax, 3128(%rsp)
	movq	4504(%r12), %rax
	movq	4512(%r12), %rcx
	movq	%rax, 3132(%rsp)
	movl	4520(%r12), %eax
	movl	%eax, 3148(%rsp)
	movq	%rcx, 3140(%rsp)
	movl	4540(%r12), %eax
	movl	%eax, 3168(%rsp)
	movq	4524(%r12), %rax
	movq	4532(%r12), %rcx
	movq	%rcx, 3160(%rsp)
	movq	%rax, 3152(%rsp)
	movq	4544(%r12), %rax
	movq	4552(%r12), %rcx
	movq	%rax, 3172(%rsp)
	movq	%rcx, 3180(%rsp)
	movl	4560(%r12), %eax
	movl	%eax, 3188(%rsp)
	leaq	792(%rsp), %rbx
	leaq	2392(%rsp), %rsi
	movl	$800, %edx
	movq	%rbx, %rdi
	movq	memcpy@GOTPCREL(%rip), %r15
	callq	*%r15
	movl	4580(%r12), %eax
	movl	%eax, 208(%rsp)
	movq	4564(%r12), %rax
	movq	4572(%r12), %rcx
	movq	%rcx, 200(%rsp)
	movq	%rax, 192(%rsp)
	movl	4600(%r12), %eax
	movl	%eax, 228(%rsp)
	movq	4584(%r12), %rax
	movq	4592(%r12), %rcx
	movq	%rcx, 220(%rsp)
	movq	%rax, 212(%rsp)
	movl	4620(%r12), %eax
	movl	%eax, 248(%rsp)
	movq	4604(%r12), %rax
	movq	4612(%r12), %rcx
	movq	%rcx, 240(%rsp)
	movq	%rax, 232(%rsp)
	movq	4624(%r12), %rax
	movq	4632(%r12), %rcx
	movq	%rax, 252(%rsp)
	movq	%rcx, 260(%rsp)
	movl	4640(%r12), %eax
	movl	%eax, 268(%rsp)
	movq	4644(%r12), %rax
	movq	4652(%r12), %rcx
	movq	%rax, 272(%rsp)
	movq	%rcx, 280(%rsp)
	movl	4660(%r12), %eax
	movl	%eax, 288(%rsp)
	leaq	1592(%rsp), %r13
	movl	$800, %edx
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	leaq	14856(%rsp), %rbx
	movl	$800, %edx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	leaq	15656(%rsp), %r14
	movl	$800, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	leaq	16456(%rsp), %rbx
	movl	$800, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	*%r15
	leaq	12912(%rsp), %rdi
	movl	$800, %edx
	movq	%rbx, %rsi
	callq	*%r15
	movl	4664(%r12), %eax
	movl	%eax, 8(%rsp)
	movl	4684(%r12), %eax
	movl	%eax, 2408(%rsp)
	movq	4668(%r12), %rax
	movq	4676(%r12), %rcx
	movq	%rcx, 2400(%rsp)
	movq	%rax, 2392(%rsp)
	movl	4704(%r12), %eax
	movl	%eax, 2428(%rsp)
	movq	4688(%r12), %rax
	movq	4696(%r12), %rcx
	movq	%rcx, 2420(%rsp)
	movq	%rax, 2412(%rsp)
	movl	4724(%r12), %eax
	movl	%eax, 2448(%rsp)
	movq	4708(%r12), %rax
	movq	4716(%r12), %rcx
	movq	%rcx, 2440(%rsp)
	movq	%rax, 2432(%rsp)
	movq	4728(%r12), %rax
	movq	4736(%r12), %rcx
	movq	%rax, 2452(%rsp)
	movq	%rcx, 2460(%rsp)
	movl	4744(%r12), %eax
	movl	%eax, 2468(%rsp)
	movq	4748(%r12), %rax
	movq	4756(%r12), %rcx
	movq	%rcx, 2480(%rsp)
	movl	4764(%r12), %ecx
	movl	%ecx, 2488(%rsp)
	movq	%rax, 2472(%rsp)
	movq	4768(%r12), %rax
	movq	4776(%r12), %rcx
	movq	%rax, 2492(%rsp)
	movq	%rcx, 2500(%rsp)
	movl	4784(%r12), %eax
	movl	%eax, 2508(%rsp)
	movq	4788(%r12), %rax
	movq	4796(%r12), %rcx
	movq	%rax, 2512(%rsp)
	movq	%rcx, 2520(%rsp)
	movl	4804(%r12), %eax
	movl	%eax, 2528(%rsp)
	movq	4808(%r12), %rax
	movq	4816(%r12), %rcx
	movq	%rax, 2532(%rsp)
	movl	4824(%r12), %eax
	movl	%eax, 2548(%rsp)
	movq	%rcx, 2540(%rsp)
	movl	4844(%r12), %eax
	movl	%eax, 2568(%rsp)
	movq	4828(%r12), %rax
	movq	4836(%r12), %rcx
	movq	%rcx, 2560(%rsp)
	movq	%rax, 2552(%rsp)
	movq	4848(%r12), %rax
	movq	4856(%r12), %rcx
	movq	%rax, 2572(%rsp)
	movq	%rcx, 2580(%rsp)
	movl	4864(%r12), %eax
	movl	%eax, 2588(%rsp)
	movq	4868(%r12), %rax
	movq	4876(%r12), %rcx
	movq	%rax, 2592(%rsp)
	movq	%rcx, 2600(%rsp)
	movl	4884(%r12), %eax
	movl	%eax, 2608(%rsp)
	movq	4888(%r12), %rax
	movq	4896(%r12), %rcx
	movq	%rax, 2612(%rsp)
	movq	%rcx, 2620(%rsp)
	movl	4904(%r12), %eax
	movl	%eax, 2628(%rsp)
	movq	4908(%r12), %rax
	movq	4916(%r12), %rcx
	movq	%rax, 2632(%rsp)
	movq	%rcx, 2640(%rsp)
	movl	4924(%r12), %eax
	movl	%eax, 2648(%rsp)
	movq	4928(%r12), %rax
	movq	4936(%r12), %rcx
	movq	%rax, 2652(%rsp)
	movl	4944(%r12), %eax
	movl	%eax, 2668(%rsp)
	movq	%rcx, 2660(%rsp)
	movl	4964(%r12), %eax
	movl	%eax, 2688(%rsp)
	movq	4948(%r12), %rax
	movq	4956(%r12), %rcx
	movq	%rcx, 2680(%rsp)
	movq	%rax, 2672(%rsp)
	movq	4968(%r12), %rax
	movq	4976(%r12), %rcx
	movq	%rax, 2692(%rsp)
	movq	%rcx, 2700(%rsp)
	movl	4984(%r12), %eax
	movl	%eax, 2708(%rsp)
	movq	4988(%r12), %rax
	movq	4996(%r12), %rcx
	movq	%rax, 2712(%rsp)
	movq	%rcx, 2720(%rsp)
	movl	5004(%r12), %eax
	movl	%eax, 2728(%rsp)
	movq	5008(%r12), %rax
	movq	5016(%r12), %rcx
	movq	%rax, 2732(%rsp)
	movq	%rcx, 2740(%rsp)
	movl	5024(%r12), %eax
	movl	%eax, 2748(%rsp)
	movq	5028(%r12), %rax
	movq	5036(%r12), %rcx
	movq	%rax, 2752(%rsp)
	movq	%rcx, 2760(%rsp)
	movl	5044(%r12), %eax
	movl	%eax, 2768(%rsp)
	movq	5048(%r12), %rax
	movq	5056(%r12), %rcx
	movq	%rax, 2772(%rsp)
	movl	5064(%r12), %eax
	movl	%eax, 2788(%rsp)
	movq	%rcx, 2780(%rsp)
	movl	5084(%r12), %eax
	movl	%eax, 2808(%rsp)
	movq	5068(%r12), %rax
	movq	5076(%r12), %rcx
	movq	%rcx, 2800(%rsp)
	movq	%rax, 2792(%rsp)
	movq	5088(%r12), %rax
	movq	5096(%r12), %rcx
	movq	%rax, 2812(%rsp)
	movq	%rcx, 2820(%rsp)
	movl	5104(%r12), %eax
	movl	%eax, 2828(%rsp)
	movq	5108(%r12), %rax
	movq	5116(%r12), %rcx
	movq	%rax, 2832(%rsp)
	movq	%rcx, 2840(%rsp)
	movl	5124(%r12), %eax
	movl	%eax, 2848(%rsp)
	movq	5128(%r12), %rax
	movq	5136(%r12), %rcx
	movq	%rax, 2852(%rsp)
	movq	%rcx, 2860(%rsp)
	movl	5144(%r12), %eax
	movl	%eax, 2868(%rsp)
	movq	5148(%r12), %rax
	movq	5156(%r12), %rcx
	movq	%rax, 2872(%rsp)
	movq	%rcx, 2880(%rsp)
	movl	5164(%r12), %eax
	movl	%eax, 2888(%rsp)
	movq	5168(%r12), %rax
	movq	5176(%r12), %rcx
	movq	%rax, 2892(%rsp)
	movl	5184(%r12), %eax
	movl	%eax, 2908(%rsp)
	movq	%rcx, 2900(%rsp)
	movl	5204(%r12), %eax
	movl	%eax, 2928(%rsp)
	movq	5188(%r12), %rax
	movq	5196(%r12), %rcx
	movq	%rcx, 2920(%rsp)
	movq	%rax, 2912(%rsp)
	movq	5208(%r12), %rax
	movq	5216(%r12), %rcx
	movq	%rax, 2932(%rsp)
	movq	%rcx, 2940(%rsp)
	movl	5224(%r12), %eax
	movl	%eax, 2948(%rsp)
	movq	5228(%r12), %rax
	movq	5236(%r12), %rcx
	movq	%rax, 2952(%rsp)
	movq	%rcx, 2960(%rsp)
	movl	5244(%r12), %eax
	movl	%eax, 2968(%rsp)
	movq	5248(%r12), %rax
	movq	5256(%r12), %rcx
	movq	%rax, 2972(%rsp)
	movq	%rcx, 2980(%rsp)
	movl	5264(%r12), %eax
	movl	%eax, 2988(%rsp)
	movq	5268(%r12), %rax
	movq	5276(%r12), %rcx
	movq	%rax, 2992(%rsp)
	movq	%rcx, 3000(%rsp)
	movl	5284(%r12), %eax
	movl	%eax, 3008(%rsp)
	movq	5288(%r12), %rax
	movq	5296(%r12), %rcx
	movq	%rax, 3012(%rsp)
	movl	5304(%r12), %eax
	movl	%eax, 3028(%rsp)
	movq	%rcx, 3020(%rsp)
	movl	5324(%r12), %eax
	movl	%eax, 3048(%rsp)
	movq	5308(%r12), %rax
	movq	5316(%r12), %rcx
	movq	%rcx, 3040(%rsp)
	movq	%rax, 3032(%rsp)
	movq	5328(%r12), %rax
	movq	5336(%r12), %rcx
	movq	%rax, 3052(%rsp)
	movq	%rcx, 3060(%rsp)
	movl	5344(%r12), %eax
	movl	%eax, 3068(%rsp)
	movq	5348(%r12), %rax
	movq	5356(%r12), %rcx
	movq	%rax, 3072(%rsp)
	movq	%rcx, 3080(%rsp)
	movl	5364(%r12), %eax
	movl	%eax, 3088(%rsp)
	movq	5368(%r12), %rax
	movq	5376(%r12), %rcx
	movq	%rax, 3092(%rsp)
	movq	%rcx, 3100(%rsp)
	movl	5384(%r12), %eax
	movl	%eax, 3108(%rsp)
	movq	5388(%r12), %rax
	movq	5396(%r12), %rcx
	movq	%rax, 3112(%rsp)
	movq	%rcx, 3120(%rsp)
	movl	5404(%r12), %eax
	movl	%eax, 3128(%rsp)
	movq	5408(%r12), %rax
	movq	5416(%r12), %rcx
	movq	%rax, 3132(%rsp)
	movl	5424(%r12), %eax
	movl	%eax, 3148(%rsp)
	movq	%rcx, 3140(%rsp)
	movl	5444(%r12), %eax
	movl	%eax, 3168(%rsp)
	movq	5428(%r12), %rax
	movq	5436(%r12), %rcx
	movq	%rcx, 3160(%rsp)
	movq	%rax, 3152(%rsp)
	movq	5448(%r12), %rax
	movq	5456(%r12), %rcx
	movq	%rax, 3172(%rsp)
	movq	%rcx, 3180(%rsp)
	movl	5464(%r12), %eax
	movl	%eax, 3188(%rsp)
	movl	$800, %edx
	leaq	792(%rsp), %r14
	movq	%r14, %rdi
	leaq	2392(%rsp), %rsi
	callq	*%r15
	movl	5484(%r12), %eax
	movl	%eax, 308(%rsp)
	movq	5468(%r12), %rax
	movq	5476(%r12), %rcx
	movq	%rcx, 300(%rsp)
	movq	%rax, 292(%rsp)
	movl	5504(%r12), %eax
	movl	%eax, 328(%rsp)
	movq	5488(%r12), %rax
	movq	5496(%r12), %rcx
	movq	%rcx, 320(%rsp)
	movq	%rax, 312(%rsp)
	movl	5524(%r12), %eax
	movl	%eax, 348(%rsp)
	movq	5508(%r12), %rax
	movq	5516(%r12), %rcx
	movq	%rcx, 340(%rsp)
	movq	%rax, 332(%rsp)
	movq	5528(%r12), %rax
	movq	5536(%r12), %rcx
	movq	%rax, 352(%rsp)
	movq	%rcx, 360(%rsp)
	movl	5544(%r12), %eax
	movl	%eax, 368(%rsp)
	movq	5548(%r12), %rax
	movq	5556(%r12), %rcx
	movq	%rax, 372(%rsp)
	movq	%rcx, 380(%rsp)
	movl	5564(%r12), %eax
	movl	%eax, 388(%rsp)
	movl	$800, %edx
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movl	$800, %edx
	leaq	14856(%rsp), %r14
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	*%r15
	movl	$800, %edx
	leaq	15656(%rsp), %r13
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movl	$800, %edx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	leaq	14056(%rsp), %rdi
	movl	$800, %edx
	movq	%rbx, %rsi
	callq	*%r15
	movl	5568(%r12), %eax
	movl	%eax, 16(%rsp)
	movl	5588(%r12), %eax
	movl	%eax, 2408(%rsp)
	movq	5572(%r12), %rax
	movq	5580(%r12), %rcx
	movq	%rcx, 2400(%rsp)
	movq	%rax, 2392(%rsp)
	movl	5608(%r12), %eax
	movl	%eax, 2428(%rsp)
	movq	5592(%r12), %rax
	movq	5600(%r12), %rcx
	movq	%rcx, 2420(%rsp)
	movq	%rax, 2412(%rsp)
	movl	5628(%r12), %eax
	movl	%eax, 2448(%rsp)
	movq	5612(%r12), %rax
	movq	5620(%r12), %rcx
	movq	%rcx, 2440(%rsp)
	movq	%rax, 2432(%rsp)
	movq	5632(%r12), %rax
	movq	5640(%r12), %rcx
	movq	%rax, 2452(%rsp)
	movq	%rcx, 2460(%rsp)
	movl	5648(%r12), %eax
	movl	%eax, 2468(%rsp)
	movq	5652(%r12), %rax
	movq	5660(%r12), %rcx
	movq	%rcx, 2480(%rsp)
	movl	5668(%r12), %ecx
	movl	%ecx, 2488(%rsp)
	movq	%rax, 2472(%rsp)
	movq	5672(%r12), %rax
	movq	5680(%r12), %rcx
	movq	%rax, 2492(%rsp)
	movq	%rcx, 2500(%rsp)
	movl	5688(%r12), %eax
	movl	%eax, 2508(%rsp)
	movq	5692(%r12), %rax
	movq	5700(%r12), %rcx
	movq	%rax, 2512(%rsp)
	movq	%rcx, 2520(%rsp)
	movl	5708(%r12), %eax
	movl	%eax, 2528(%rsp)
	movq	5712(%r12), %rax
	movq	5720(%r12), %rcx
	movq	%rax, 2532(%rsp)
	movl	5728(%r12), %eax
	movl	%eax, 2548(%rsp)
	movq	%rcx, 2540(%rsp)
	movl	5748(%r12), %eax
	movl	%eax, 2568(%rsp)
	movq	5732(%r12), %rax
	movq	5740(%r12), %rcx
	movq	%rcx, 2560(%rsp)
	movq	%rax, 2552(%rsp)
	movq	5752(%r12), %rax
	movq	5760(%r12), %rcx
	movq	%rax, 2572(%rsp)
	movq	%rcx, 2580(%rsp)
	movl	5768(%r12), %eax
	movl	%eax, 2588(%rsp)
	movq	5772(%r12), %rax
	movq	5780(%r12), %rcx
	movq	%rax, 2592(%rsp)
	movq	%rcx, 2600(%rsp)
	movl	5788(%r12), %eax
	movl	%eax, 2608(%rsp)
	movq	5792(%r12), %rax
	movq	5800(%r12), %rcx
	movq	%rax, 2612(%rsp)
	movq	%rcx, 2620(%rsp)
	movl	5808(%r12), %eax
	movl	%eax, 2628(%rsp)
	movq	5812(%r12), %rax
	movq	5820(%r12), %rcx
	movq	%rax, 2632(%rsp)
	movq	%rcx, 2640(%rsp)
	movl	5828(%r12), %eax
	movl	%eax, 2648(%rsp)
	movq	5832(%r12), %rax
	movq	5840(%r12), %rcx
	movq	%rax, 2652(%rsp)
	movl	5848(%r12), %eax
	movl	%eax, 2668(%rsp)
	movq	%rcx, 2660(%rsp)
	movl	5868(%r12), %eax
	movl	%eax, 2688(%rsp)
	movq	5852(%r12), %rax
	movq	5860(%r12), %rcx
	movq	%rcx, 2680(%rsp)
	movq	%rax, 2672(%rsp)
	movq	5872(%r12), %rax
	movq	5880(%r12), %rcx
	movq	%rax, 2692(%rsp)
	movq	%rcx, 2700(%rsp)
	movl	5888(%r12), %eax
	movl	%eax, 2708(%rsp)
	movq	5892(%r12), %rax
	movq	5900(%r12), %rcx
	movq	%rax, 2712(%rsp)
	movq	%rcx, 2720(%rsp)
	movl	5908(%r12), %eax
	movl	%eax, 2728(%rsp)
	movq	5912(%r12), %rax
	movq	5920(%r12), %rcx
	movq	%rax, 2732(%rsp)
	movq	%rcx, 2740(%rsp)
	movl	5928(%r12), %eax
	movl	%eax, 2748(%rsp)
	movq	5932(%r12), %rax
	movq	5940(%r12), %rcx
	movq	%rax, 2752(%rsp)
	movq	%rcx, 2760(%rsp)
	movl	5948(%r12), %eax
	movl	%eax, 2768(%rsp)
	movq	5952(%r12), %rax
	movq	5960(%r12), %rcx
	movq	%rax, 2772(%rsp)
	movl	5968(%r12), %eax
	movl	%eax, 2788(%rsp)
	movq	%rcx, 2780(%rsp)
	movl	5988(%r12), %eax
	movl	%eax, 2808(%rsp)
	movq	5972(%r12), %rax
	movq	5980(%r12), %rcx
	movq	%rcx, 2800(%rsp)
	movq	%rax, 2792(%rsp)
	movq	5992(%r12), %rax
	movq	6000(%r12), %rcx
	movq	%rax, 2812(%rsp)
	movq	%rcx, 2820(%rsp)
	movl	6008(%r12), %eax
	movl	%eax, 2828(%rsp)
	movq	6012(%r12), %rax
	movq	6020(%r12), %rcx
	movq	%rax, 2832(%rsp)
	movq	%rcx, 2840(%rsp)
	movl	6028(%r12), %eax
	movl	%eax, 2848(%rsp)
	movq	6032(%r12), %rax
	movq	6040(%r12), %rcx
	movq	%rax, 2852(%rsp)
	movq	%rcx, 2860(%rsp)
	movl	6048(%r12), %eax
	movl	%eax, 2868(%rsp)
	movq	6052(%r12), %rax
	movq	6060(%r12), %rcx
	movq	%rax, 2872(%rsp)
	movq	%rcx, 2880(%rsp)
	movl	6068(%r12), %eax
	movl	%eax, 2888(%rsp)
	movq	6072(%r12), %rax
	movq	6080(%r12), %rcx
	movq	%rax, 2892(%rsp)
	movl	6088(%r12), %eax
	movl	%eax, 2908(%rsp)
	movq	%rcx, 2900(%rsp)
	movl	6108(%r12), %eax
	movl	%eax, 2928(%rsp)
	movq	6092(%r12), %rax
	movq	6100(%r12), %rcx
	movq	%rcx, 2920(%rsp)
	movq	%rax, 2912(%rsp)
	movq	6112(%r12), %rax
	movq	6120(%r12), %rcx
	movq	%rax, 2932(%rsp)
	movq	%rcx, 2940(%rsp)
	movl	6128(%r12), %eax
	movl	%eax, 2948(%rsp)
	movq	6132(%r12), %rax
	movq	6140(%r12), %rcx
	movq	%rax, 2952(%rsp)
	movq	%rcx, 2960(%rsp)
	movl	6148(%r12), %eax
	movl	%eax, 2968(%rsp)
	movq	6152(%r12), %rax
	movq	6160(%r12), %rcx
	movq	%rax, 2972(%rsp)
	movq	%rcx, 2980(%rsp)
	movl	6168(%r12), %eax
	movl	%eax, 2988(%rsp)
	movq	6172(%r12), %rax
	movq	6180(%r12), %rcx
	movq	%rax, 2992(%rsp)
	movq	%rcx, 3000(%rsp)
	movl	6188(%r12), %eax
	movl	%eax, 3008(%rsp)
	movq	6192(%r12), %rax
	movq	6200(%r12), %rcx
	movq	%rax, 3012(%rsp)
	movl	6208(%r12), %eax
	movl	%eax, 3028(%rsp)
	movq	%rcx, 3020(%rsp)
	movl	6228(%r12), %eax
	movl	%eax, 3048(%rsp)
	movq	6212(%r12), %rax
	movq	6220(%r12), %rcx
	movq	%rcx, 3040(%rsp)
	movq	%rax, 3032(%rsp)
	movq	6232(%r12), %rax
	movq	6240(%r12), %rcx
	movq	%rax, 3052(%rsp)
	movq	%rcx, 3060(%rsp)
	movl	6248(%r12), %eax
	movl	%eax, 3068(%rsp)
	movq	6252(%r12), %rax
	movq	6260(%r12), %rcx
	movq	%rax, 3072(%rsp)
	movq	%rcx, 3080(%rsp)
	movl	6268(%r12), %eax
	movl	%eax, 3088(%rsp)
	movq	6272(%r12), %rax
	movq	6280(%r12), %rcx
	movq	%rax, 3092(%rsp)
	movq	%rcx, 3100(%rsp)
	movl	6288(%r12), %eax
	movl	%eax, 3108(%rsp)
	movq	6292(%r12), %rax
	movq	6300(%r12), %rcx
	movq	%rax, 3112(%rsp)
	movq	%rcx, 3120(%rsp)
	movl	6308(%r12), %eax
	movl	%eax, 3128(%rsp)
	movq	6312(%r12), %rax
	movq	6320(%r12), %rcx
	movq	%rax, 3132(%rsp)
	movl	6328(%r12), %eax
	movl	%eax, 3148(%rsp)
	movq	%rcx, 3140(%rsp)
	movl	6348(%r12), %eax
	movl	%eax, 3168(%rsp)
	movq	6332(%r12), %rax
	movq	6340(%r12), %rcx
	movq	%rcx, 3160(%rsp)
	movq	%rax, 3152(%rsp)
	movq	6352(%r12), %rax
	movq	6360(%r12), %rcx
	movq	%rax, 3172(%rsp)
	movq	%rcx, 3180(%rsp)
	movl	6368(%r12), %eax
	movl	%eax, 3188(%rsp)
	movl	$800, %edx
	leaq	792(%rsp), %rdi
	leaq	2392(%rsp), %rsi
	callq	*%r15
	movl	6388(%r12), %eax
	movl	%eax, 408(%rsp)
	movq	6372(%r12), %rax
	movq	6380(%r12), %rcx
	movq	%rcx, 400(%rsp)
	movq	%rax, 392(%rsp)
	movl	6408(%r12), %eax
	movl	%eax, 428(%rsp)
	movq	6392(%r12), %rax
	movq	6400(%r12), %rcx
	movq	%rcx, 420(%rsp)
	movq	%rax, 412(%rsp)
	movl	6428(%r12), %eax
	movl	%eax, 448(%rsp)
	movq	6412(%r12), %rax
	movq	6420(%r12), %rcx
	movq	%rcx, 440(%rsp)
	movq	%rax, 432(%rsp)
	movq	6432(%r12), %rax
	movq	6440(%r12), %rcx
	movq	%rax, 452(%rsp)
	movq	%rcx, 460(%rsp)
	movl	6448(%r12), %eax
	movl	%eax, 468(%rsp)
	movq	6452(%r12), %rax
	movq	6460(%r12), %rcx
	movq	%rcx, 480(%rsp)
	movl	6468(%r12), %ecx
	movl	%ecx, 488(%rsp)
	movq	%rax, 472(%rsp)
	movq	6472(%r12), %rax
	movq	6480(%r12), %rcx
	movq	%rax, 492(%rsp)
	movq	%rcx, 500(%rsp)
	movl	6488(%r12), %eax
	movl	%eax, 508(%rsp)
	movq	6492(%r12), %rax
	movq	6500(%r12), %rcx
	movq	%rax, 512(%rsp)
	movq	%rcx, 520(%rsp)
	movl	6508(%r12), %eax
	movl	%eax, 528(%rsp)
	movq	6512(%r12), %rax
	movq	6520(%r12), %rcx
	movq	%rax, 532(%rsp)
	movl	6528(%r12), %eax
	movl	%eax, 548(%rsp)
	movq	%rcx, 540(%rsp)
	movl	6548(%r12), %eax
	movl	%eax, 568(%rsp)
	movq	6532(%r12), %rax
	movq	6540(%r12), %rcx
	movq	%rcx, 560(%rsp)
	movq	%rax, 552(%rsp)
	movq	6552(%r12), %rax
	movq	6560(%r12), %rcx
	movq	%rax, 572(%rsp)
	movq	%rcx, 580(%rsp)
	movl	6568(%r12), %eax
	movl	%eax, 588(%rsp)
	movq	6572(%r12), %rax
	movq	6580(%r12), %rcx
	movq	%rax, 592(%rsp)
	movq	%rcx, 600(%rsp)
	movl	6588(%r12), %eax
	movl	%eax, 608(%rsp)
	movq	6592(%r12), %rax
	movq	6600(%r12), %rcx
	movq	%rax, 612(%rsp)
	movq	%rcx, 620(%rsp)
	movl	6608(%r12), %eax
	movl	%eax, 628(%rsp)
	movq	6612(%r12), %rax
	movq	6620(%r12), %rcx
	movq	%rax, 632(%rsp)
	movq	%rcx, 640(%rsp)
	movl	6628(%r12), %eax
	movl	%eax, 648(%rsp)
	movq	6632(%r12), %rax
	movq	6640(%r12), %rcx
	movq	%rax, 652(%rsp)
	movl	6648(%r12), %eax
	movl	%eax, 668(%rsp)
	movq	%rcx, 660(%rsp)
	movl	6668(%r12), %eax
	movl	%eax, 688(%rsp)
	movq	6652(%r12), %rax
	movq	6660(%r12), %rcx
	movq	%rcx, 680(%rsp)
	movq	%rax, 672(%rsp)
	movq	6672(%r12), %rax
	movq	6680(%r12), %rcx
	movq	%rax, 692(%rsp)
	movq	%rcx, 700(%rsp)
	movl	6688(%r12), %eax
	movl	%eax, 708(%rsp)
	movq	6692(%r12), %rax
	movq	6700(%r12), %rcx
	movq	%rax, 712(%rsp)
	movq	%rcx, 720(%rsp)
	movl	6708(%r12), %eax
	movl	%eax, 728(%rsp)
	movq	6712(%r12), %rax
	movq	6720(%r12), %rcx
	movq	%rax, 732(%rsp)
	movq	%rcx, 740(%rsp)
	movl	6728(%r12), %eax
	movl	%eax, 748(%rsp)
	movq	6732(%r12), %rax
	movq	6740(%r12), %rcx
	movq	%rax, 752(%rsp)
	movq	%rcx, 760(%rsp)
	movl	6748(%r12), %eax
	movl	%eax, 768(%rsp)
	movl	8(%rsp), %eax
	bswapl	%eax
	movl	%eax, 8(%rsp)
	movl	24(%rsp), %r14d
	bswapl	%r14d
	movq	6752(%r12), %rax
	movq	6760(%r12), %rcx
	movq	%rax, 772(%rsp)
	movl	6768(%r12), %eax
	movl	%eax, 788(%rsp)
	movq	%rcx, 780(%rsp)
	movl	16(%rsp), %eax
	bswapl	%eax
	movl	%eax, 16(%rsp)
	movl	$800, %edx
	leaq	1592(%rsp), %r13
	movq	%r13, %rdi
	leaq	792(%rsp), %rsi
	callq	*%r15
	movl	$800, %edx
	leaq	14856(%rsp), %rbx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	movl	$800, %edx
	leaq	15656(%rsp), %r13
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	movl	$800, %edx
	leaq	16456(%rsp), %rdi
	movq	%r13, %rsi
	callq	*%r15
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rax, 2992(%rsp)
	movq	%rcx, 3000(%rsp)
	movl	16(%r12), %eax
	movl	%eax, 3008(%rsp)
	leaq	3012(%rsp), %rdi
	leaq	9168(%rsp), %rsi
	movl	$3740, %edx
	callq	*%r15
	leaq	6752(%rsp), %rdi
	movl	$800, %edx
	leaq	12912(%rsp), %rsi
	callq	*%r15
	movl	%r14d, 7552(%rsp)
	leaq	7556(%rsp), %rdi
	movl	$800, %edx
	leaq	14056(%rsp), %rsi
	callq	*%r15
	movl	8(%rsp), %eax
	movl	%eax, 8356(%rsp)
	leaq	8360(%rsp), %rdi
	movl	$800, %edx
	leaq	16456(%rsp), %rsi
	callq	*%r15
	movl	16(%rsp), %eax
	movl	%eax, 9160(%rsp)
	leaq	2392(%rsp), %rdi
	leaq	192(%rsp), %rsi
	movl	$600, %edx
	callq	*%r15
	movl	16(%r12), %eax
	movl	%eax, 9184(%rsp)
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rcx, 9176(%rsp)
	movq	%rax, 9168(%rsp)
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rax, 9188(%rsp)
	movq	%rcx, 9196(%rsp)
	movl	56(%rsp), %eax
	movl	%eax, 9204(%rsp)
	leaq	60(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 9208(%rsp)
	movq	%rcx, 9216(%rsp)
	movl	16(%rdx), %eax
	movl	%eax, 9224(%rsp)
	movabsq	$5788091310693683712, %rax
	movq	%rax, 9228(%rsp)
	movabsq	$3904966481192831304, %rax
	movq	%rax, 9236(%rsp)
	movl	$829828400, 9244(%rsp)
	movq	32(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 9248(%rsp)
	movq	%rcx, 9256(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 9264(%rsp)
	movq	24(%rdx), %rax
	movq	%rax, 9272(%rsp)
	movq	32(%rdx), %rax
	movq	%rax, 9280(%rsp)
	leaq	792(%rsp), %r14
	leaq	9168(%rsp), %rbx
	movl	$120, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	leaq	1592(%rsp), %rdi
	movl	$120, %edx
	movq	%r14, %rsi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	.p2align	4
.LBB4_3:
	movq	%rbp, %rdi
	movq	%rbp, %rax
	shrq	$3, %rax
	leaq	2(%rbp), %rsi
	movq	%rsi, %r15
	shrq	$3, %r15
	leaq	4(%rbp), %rdx
	movq	%rdx, %r14
	shrq	$3, %r14
	leaq	6(%rbp), %r10
	movq	%r10, %r11
	shrq	$3, %r11
	leaq	8(%rbp), %r9
	shrq	$3, %r9
	leaq	9(%rbp), %r8
	movq	%r8, %rcx
	shrq	$3, %rcx
	movq	%rcx, 8(%rsp)
	movzbl	1592(%rsp,%rax), %ebp
	movl	%edi, %r12d
	andb	$6, %r12b
	movl	%r12d, %eax
	xorb	$7, %al
	movl	%ebp, %r13d
	movl	%eax, %ecx
	shrb	%cl, %r13b
	addb	%r13b, %r13b
	andb	$2, %r13b
	xorb	$6, %r12b
	movzbl	%r12b, %ecx
	btl	%ecx, %ebp
	setb	%bpl
	movzbl	1592(%rsp,%r15), %r15d
	andb	$6, %sil
	xorb	$7, %sil
	movl	%esi, %ecx
	shrb	%cl, %r15b
	orb	%r13b, %bpl
	shlb	$2, %bpl
	addb	%r15b, %r15b
	andb	$2, %r15b
	orb	%bpl, %r15b
	leaq	3(%rdi), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	notb	%cl
	movzbl	1592(%rsp,%rsi), %esi
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %esi
	setb	%sil
	orb	%r15b, %sil
	shlb	$2, %sil
	movzbl	1592(%rsp,%r14), %ebp
	andb	$6, %dl
	xorb	$7, %dl
	movl	%edx, %ecx
	shrb	%cl, %bpl
	addb	%bpl, %bpl
	andb	$2, %bpl
	orb	%sil, %bpl
	leaq	5(%rdi), %rcx
	movq	%rcx, %rdx
	shrq	$3, %rdx
	notb	%cl
	movzbl	1592(%rsp,%rdx), %edx
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %edx
	setb	%cl
	orb	%bpl, %cl
	addb	%cl, %cl
	andb	$6, %r10b
	xorb	$7, %r10b
	movzbl	1592(%rsp,%r11), %edx
	movzbl	%r10b, %esi
	btl	%esi, %edx
	setb	%dl
	orb	%cl, %dl
	movzbl	%dl, %edx
	leaq	7(%rdi), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	movzbl	1592(%rsp,%rsi), %esi
	notb	%cl
	andb	$6, %cl
	shrq	%cl, %rsi
	andl	$1, %esi
	addl	%esi, %esi
	leal	(%rsi,%rdx,4), %ecx
	movzbl	1592(%rsp,%r9), %edx
	movzbl	%al, %eax
	xorl	%esi, %esi
	btl	%eax, %edx
	setb	%sil
	orl	%ecx, %esi
	movq	8(%rsp), %rax
	movzbl	1592(%rsp,%rax), %eax
	notb	%r8b
	movzbl	%r8b, %ecx
	andl	$6, %ecx
	xorl	%edx, %edx
	btl	%ecx, %eax
	setb	%dl
	leaq	(%rdx,%rsi,2), %rax
	movq	%rax, (%rbx)
	addq	$10, %rdi
	addq	$8, %rbx
	movq	%rdi, %rbp
	cmpq	$170, %rdi
	jne	.LBB4_3
	movl	$-255, %ebx
	andl	1614(%rsp), %ebx
	leaq	16464(%rsp), %rdi
	bswapl	%ebx
	movzbl	1618(%rsp), %ebp
	andl	$31, %ebp
	movl	%ebx, %eax
	shll	$5, %eax
	orl	%ebp, %eax
	movq	%rax, 144(%rsp)
	movq	%rax, 16456(%rsp)
	leaq	9168(%rsp), %r12
	movl	$136, %edx
	movq	%r12, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbx, 152(%rsp)
	movq	%rbx, %r14
	bswapq	%r14
	movl	%ebp, 128(%rsp)
	shll	$24, %ebp
	leaq	9368(%rsp), %r13
	xorl	%edi, %edi
	leaq	40(%rsp), %rbx
	movq	memcpy@GOTPCREL(%rip), %r15
	movq	%r14, 160(%rsp)
	movl	%ebp, 132(%rsp)
.LBB4_5:
	movq	16464(%rsp,%rdi,8), %rdx
	imulq	$220, %rdi, %rax
	leaq	3012(%rsp), %rcx
	leaq	(%rcx,%rax), %rsi
	movq	%rsi, 168(%rsp)
	addq	%rcx, %rax
	addq	$200, %rax
	movq	%rax, 8(%rsp)
	movq	%rdi, 136(%rsp)
	movl	%edi, %eax
	shll	$10, %eax
	movq	%rdx, 176(%rsp)
	orl	%edx, %eax
	bswapl	%eax
	movb	$0, 792(%rsp)
	movq	%r14, 793(%rsp)
	movb	$3, 801(%rsp)
	movl	%ebp, 802(%rsp)
	movl	$0, 806(%rsp)
	movl	%eax, 810(%rsp)
	movl	$344, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$20, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%r12, %rdi
	leaq	792(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$20, %edx
	movq	%r12, %rdi
	movq	8(%rsp), %rsi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	12912(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%r9d, %r9d
	.p2align	4
.LBB4_6:
	leaq	(%r9,%r9,4), %rax
	movq	168(%rsp), %rcx
	leaq	(%rcx,%rax,4), %rax
	movl	12928(%rsp), %ecx
	movl	%ecx, 15672(%rsp)
	movq	12912(%rsp), %rcx
	movq	12920(%rsp), %rdx
	movq	%rdx, 15664(%rsp)
	movq	176(%rsp), %r8
	btq	%r9, %r8
	movq	%rax, %rdx
	leaq	15656(%rsp), %rsi
	cmovaeq	%rsi, %rdx
	cmovbq	%rsi, %rax
	movq	%rcx, 15656(%rsp)
	movl	16(%rdx), %ecx
	movl	%ecx, 14872(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 14864(%rsp)
	movq	%rcx, 14856(%rsp)
	movl	16(%rax), %ecx
	leaq	14876(%rsp), %rdi
	movl	%ecx, 16(%rdi)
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
	movq	%r9, 184(%rsp)
	subb	%r9b, %cl
	movq	136(%rsp), %rdx
	shll	%cl, %edx
	orl	%esi, %edx
	bswapl	%eax
	bswapl	%edx
	movb	$0, 14056(%rsp)
	movq	%r14, 14057(%rsp)
	movb	$3, 14065(%rsp)
	movl	%ebp, 14066(%rsp)
	movl	%eax, 14070(%rsp)
	movl	%edx, 14074(%rsp)
	movl	$344, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*%rbx
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rax, (%r13)
	movq	%rcx, 8(%r13)
	movl	56(%rsp), %eax
	movl	%eax, 16(%r13)
	movq	9504(%rsp), %r14
	addq	$20, %r14
	movq	%r14, 9504(%rsp)
	cmpq	$136, %r14
	jne	.LBB4_8
	movq	9368(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	9376(%rsp), %rcx
	movq	9384(%rsp), %rdx
	movq	9392(%rsp), %rsi
	movq	9400(%rsp), %rdi
	movq	9408(%rsp), %r8
	movq	9416(%rsp), %r9
	movq	9424(%rsp), %r10
	movq	9432(%rsp), %r11
	movq	9440(%rsp), %rbx
	movq	9448(%rsp), %r14
	movq	9456(%rsp), %r13
	movq	9464(%rsp), %rbp
	movq	9472(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	9480(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	9488(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	9496(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 9168(%rsp)
	xorq	%rcx, 9176(%rsp)
	xorq	%rdx, 9184(%rsp)
	xorq	%rsi, 9192(%rsp)
	xorq	%rdi, 9200(%rsp)
	xorq	%r8, 9208(%rsp)
	xorq	%r9, 9216(%rsp)
	xorq	%r10, 9224(%rsp)
	xorq	%r11, 9232(%rsp)
	xorq	%rbx, 9240(%rsp)
	xorq	%r14, 9248(%rsp)
	xorq	%r13, 9256(%rsp)
	xorq	%rbp, 9264(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 9272(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 9280(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 9288(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 9296(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 9504(%rsp)
	xorl	%r14d, %r14d
.LBB4_8:
	movl	$22, %r13d
	leaq	14056(%rsp), %rbx
	jmp	.LBB4_9
	.p2align	4
.LBB4_13:
	subq	%rbp, %r13
	addq	%rbp, %rbx
	testq	%r13, %r13
	je	.LBB4_14
.LBB4_9:
	movl	$136, %ebp
	subq	%r14, %rbp
	cmpq	%rbp, %r13
	cmovbq	%r13, %rbp
	leaq	(%r14,%rbp), %rsi
	cmpq	%r14, %rsi
	jb	.LBB4_49
	cmpq	$137, %rsi
	jae	.LBB4_49
	leaq	9368(%rsp), %rax
	addq	%rax, %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r15
	movq	9504(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 9504(%rsp)
	cmpq	$136, %r14
	jne	.LBB4_13
	movq	9368(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	9376(%rsp), %rcx
	movq	9384(%rsp), %rdx
	movq	9392(%rsp), %rsi
	movq	9400(%rsp), %rdi
	movq	9408(%rsp), %r8
	movq	9416(%rsp), %r9
	movq	9424(%rsp), %r10
	movq	9432(%rsp), %r11
	movq	9440(%rsp), %r14
	movq	9448(%rsp), %r15
	movq	9456(%rsp), %r12
	movq	9464(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	9472(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	9480(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	9488(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	9496(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 9168(%rsp)
	xorq	%rcx, 9176(%rsp)
	xorq	%rdx, 9184(%rsp)
	xorq	%rsi, 9192(%rsp)
	xorq	%rdi, 9200(%rsp)
	xorq	%r8, 9208(%rsp)
	xorq	%r9, 9216(%rsp)
	xorq	%r10, 9224(%rsp)
	xorq	%r11, 9232(%rsp)
	xorq	%r14, 9240(%rsp)
	xorq	%r15, 9248(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r15
	xorq	%r12, 9256(%rsp)
	leaq	9168(%rsp), %r12
	movq	8(%rsp), %rax
	xorq	%rax, 9264(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 9272(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 9280(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 9288(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 9296(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 9504(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB4_13
	.p2align	4
.LBB4_14:
	movl	$40, %r13d
	leaq	14856(%rsp), %rbx
	jmp	.LBB4_15
	.p2align	4
.LBB4_19:
	subq	%rbp, %r13
	addq	%rbp, %rbx
	testq	%r13, %r13
	je	.LBB4_20
.LBB4_15:
	movl	$136, %ebp
	subq	%r14, %rbp
	cmpq	%rbp, %r13
	cmovbq	%r13, %rbp
	leaq	(%r14,%rbp), %rsi
	cmpq	%r14, %rsi
	jb	.LBB4_49
	cmpq	$137, %rsi
	jae	.LBB4_49
	leaq	9368(%rsp), %rax
	addq	%rax, %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r15
	movq	9504(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 9504(%rsp)
	cmpq	$136, %r14
	jne	.LBB4_19
	movq	9368(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	9376(%rsp), %rcx
	movq	9384(%rsp), %rdx
	movq	9392(%rsp), %rsi
	movq	9400(%rsp), %rdi
	movq	9408(%rsp), %r8
	movq	9416(%rsp), %r9
	movq	9424(%rsp), %r10
	movq	9432(%rsp), %r11
	movq	9440(%rsp), %r14
	movq	9448(%rsp), %r15
	movq	9456(%rsp), %r12
	movq	9464(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	9472(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	9480(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	9488(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	9496(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 9168(%rsp)
	xorq	%rcx, 9176(%rsp)
	xorq	%rdx, 9184(%rsp)
	xorq	%rsi, 9192(%rsp)
	xorq	%rdi, 9200(%rsp)
	xorq	%r8, 9208(%rsp)
	xorq	%r9, 9216(%rsp)
	xorq	%r10, 9224(%rsp)
	xorq	%r11, 9232(%rsp)
	xorq	%r14, 9240(%rsp)
	xorq	%r15, 9248(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r15
	xorq	%r12, 9256(%rsp)
	leaq	9168(%rsp), %r12
	movq	8(%rsp), %rax
	xorq	%rax, 9264(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 9272(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 9280(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 9288(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 9296(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 9504(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB4_19
	.p2align	4
.LBB4_20:
	movl	$200, %edx
	leaq	792(%rsp), %rbp
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	*%r15
	cmpq	$137, %r14
	jae	.LBB4_50
	movl	$136, %edx
	leaq	1592(%rsp), %r13
	movq	%r13, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movq	%r13, %rdi
	leaq	9368(%rsp), %r13
	movq	%r13, %rsi
	movq	%r14, %rdx
	callq	*%r15
	xorb	$1, 1592(%rsp,%r14)
	xorb	$-128, 1727(%rsp)
	movq	1592(%rsp), %rax
	xorq	%rax, 792(%rsp)
	movq	1600(%rsp), %rax
	xorq	%rax, 800(%rsp)
	movq	1608(%rsp), %rax
	xorq	%rax, 808(%rsp)
	movq	1616(%rsp), %rax
	xorq	%rax, 816(%rsp)
	movq	1624(%rsp), %rax
	xorq	%rax, 824(%rsp)
	movq	1632(%rsp), %rax
	xorq	%rax, 832(%rsp)
	movq	1640(%rsp), %rax
	xorq	%rax, 840(%rsp)
	movq	1648(%rsp), %rax
	xorq	%rax, 848(%rsp)
	movq	1656(%rsp), %rax
	xorq	%rax, 856(%rsp)
	movq	1664(%rsp), %rax
	xorq	%rax, 864(%rsp)
	movq	1672(%rsp), %rax
	xorq	%rax, 872(%rsp)
	movq	1680(%rsp), %rax
	xorq	%rax, 880(%rsp)
	movq	1688(%rsp), %rax
	xorq	%rax, 888(%rsp)
	movq	1696(%rsp), %rax
	xorq	%rax, 896(%rsp)
	movq	1704(%rsp), %rax
	xorq	%rax, 904(%rsp)
	movq	1712(%rsp), %rax
	xorq	%rax, 912(%rsp)
	movq	1720(%rsp), %rax
	xorq	%rax, 920(%rsp)
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	808(%rsp), %rax
	movq	%rax, 1608(%rsp)
	movq	792(%rsp), %rcx
	movq	800(%rsp), %rdx
	movq	%rdx, 1600(%rsp)
	movq	%rcx, 1592(%rsp)
	movq	184(%rsp), %r9
	incq	%r9
	movq	%rcx, 12912(%rsp)
	movq	%rdx, 12920(%rsp)
	movl	%eax, 12928(%rsp)
	cmpq	$10, %r9
	movq	160(%rsp), %r14
	movl	132(%rsp), %ebp
	jne	.LBB4_6
	movl	12928(%rsp), %eax
	movl	%eax, 9184(%rsp)
	movq	12912(%rsp), %rcx
	movq	12920(%rsp), %rdx
	movq	%rdx, 9176(%rsp)
	movq	136(%rsp), %rdi
	leaq	(%rdi,%rdi,4), %rsi
	movq	%rcx, 13716(%rsp,%rsi,4)
	movl	%eax, 13732(%rsp,%rsi,4)
	movq	%rdx, 13724(%rsp,%rsi,4)
	incq	%rdi
	cmpq	$17, %rdi
	leaq	40(%rsp), %rbx
	jne	.LBB4_5
	movb	$0, 792(%rsp)
	movq	%r14, 793(%rsp)
	movb	$4, 801(%rsp)
	movl	%ebp, 802(%rsp)
	movq	$0, 806(%rsp)
	leaq	9168(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	40(%rsp), %rbx
	movl	$20, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	792(%rsp), %rsi
	movl	$22, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	13716(%rsp), %rsi
	movl	$340, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	80(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	$0, 792(%rsp)
	movq	152(%rsp), %r12
	movq	%r12, 800(%rsp)
	movl	128(%rsp), %eax
	movl	%eax, 808(%rsp)
	movl	7552(%rsp), %r8d
	leaq	9168(%rsp), %rdi
	leaq	792(%rsp), %rdx
	movq	%rbx, %rsi
	movq	%r15, %rcx
	leaq	6752(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 9168(%rsp)
	jne	.LBB4_47
	leaq	9209(%rsp), %r15
	movl	16(%r15), %eax
	movl	%eax, 1608(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1600(%rsp)
	movq	%rax, 1592(%rsp)
	leaq	9168(%rsp), %rdi
	leaq	40(%rsp), %rbx
	leaq	792(%rsp), %r14
	leaq	1592(%rsp), %rcx
	leaq	2392(%rsp), %r8
	movl	$5, %r9d
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movl	9184(%rsp), %eax
	movl	%eax, 96(%rsp)
	movq	9168(%rsp), %rax
	movq	9176(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	movq	144(%rsp), %rcx
	shrl	$10, %ecx
	movl	%r12d, %eax
	andl	$31, %eax
	movq	$1, 792(%rsp)
	movq	%rcx, 800(%rsp)
	movl	%eax, 808(%rsp)
	movl	8356(%rsp), %r8d
	leaq	9168(%rsp), %rdi
	leaq	80(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	7556(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 9168(%rsp)
	jne	.LBB4_47
	movl	16(%r15), %eax
	movl	%eax, 1608(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1600(%rsp)
	movq	%rax, 1592(%rsp)
	leaq	2492(%rsp), %r8
	leaq	9168(%rsp), %rdi
	leaq	40(%rsp), %rbx
	leaq	792(%rsp), %r14
	leaq	1592(%rsp), %rcx
	movl	$5, %r9d
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movl	9184(%rsp), %eax
	movl	%eax, 96(%rsp)
	movq	9168(%rsp), %rax
	movq	9176(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	shrl	$5, %r12d
	movq	$2, 792(%rsp)
	movq	$0, 800(%rsp)
	movl	%r12d, 808(%rsp)
	movl	9160(%rsp), %r8d
	leaq	9168(%rsp), %rdi
	leaq	80(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	8360(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 9168(%rsp)
	jne	.LBB4_47
	movl	16(%r15), %eax
	movl	%eax, 1608(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1600(%rsp)
	movq	%rax, 1592(%rsp)
	leaq	2592(%rsp), %r8
	leaq	9168(%rsp), %rdi
	leaq	40(%rsp), %rsi
	leaq	792(%rsp), %rdx
	leaq	1592(%rsp), %rcx
	movl	$20, %r9d
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movl	9184(%rsp), %eax
	movl	%eax, 96(%rsp)
	movq	9168(%rsp), %rax
	movq	9176(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	cmpb	60(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	81(%rsp), %eax
	cmpb	61(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	82(%rsp), %eax
	cmpb	62(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	83(%rsp), %eax
	cmpb	63(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	84(%rsp), %eax
	cmpb	64(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	85(%rsp), %eax
	cmpb	65(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	86(%rsp), %eax
	cmpb	66(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	87(%rsp), %eax
	cmpb	67(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	88(%rsp), %eax
	cmpb	68(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	89(%rsp), %eax
	cmpb	69(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	90(%rsp), %eax
	cmpb	70(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	91(%rsp), %eax
	cmpb	71(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	92(%rsp), %eax
	cmpb	72(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	93(%rsp), %eax
	cmpb	73(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	94(%rsp), %eax
	cmpb	74(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	95(%rsp), %eax
	cmpb	75(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	96(%rsp), %eax
	cmpb	76(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	97(%rsp), %eax
	cmpb	77(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	98(%rsp), %eax
	cmpb	78(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movzbl	99(%rsp), %eax
	cmpb	79(%rsp), %al
	jne	.LBB4_47
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB4_48
.LBB4_49:
	movq	%r14, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_50:
	xorl	%edi, %edi
	movq	%r14, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_47:
	xorl	%eax, %eax
.LBB4_48:
	addq	$17256, %rsp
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
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$200, %rsp
	.cfi_def_cfa_offset 8448
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	leaq	3868(%rsp), %rdi
	xorl	%r12d, %r12d
	movl	$2260, %ebp
	movl	$2260, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	1024(%rbx), %rax
	movq	%rax, 48(%rsp)
	movq	1032(%rbx), %rax
	movq	%rax, 40(%rsp)
	movq	1040(%rbx), %r15
	movq	1048(%rbx), %r13
	movq	1056(%rbx), %rax
	movq	%rax, 56(%rsp)
	movq	1064(%rbx), %rax
	movq	%rax, 32(%rsp)
	movq	1072(%rbx), %rax
	movq	%rax, 24(%rsp)
	movq	1080(%rbx), %rax
	movq	%rax, 16(%rsp)
	movq	1088(%rbx), %rax
	movq	%rax, 8(%rsp)
	movq	1096(%rbx), %rax
	movq	%rax, (%rsp)
	movl	1104(%rbx), %eax
	movq	%rax, 168(%rsp)
	leaq	6128(%rsp), %r14
	.p2align	4
.LBB5_1:
	cmpq	$8, %rbp
	movl	$8, %edx
	cmovbq	%rbp, %rdx
	leaq	3868(%rsp,%r12,8), %rdi
	movq	1112(%rbx,%r12,8), %rax
	movq	%rax, 6128(%rsp)
	movq	%r14, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	cmpq	$282, %r12
	je	.LBB5_3
	movq	1120(%rbx,%r12,8), %rax
	movq	%rax, 3876(%rsp,%r12,8)
	addq	$2, %r12
	addq	$-16, %rbp
	jmp	.LBB5_1
.LBB5_3:
	leaq	84(%rsp), %r12
	movq	%r15, %rax
	shrq	$32, %rax
	movl	%eax, 84(%rsp)
	movq	%r13, 88(%rsp)
	movq	56(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	48(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	40(%rsp), %rax
	movq	%rax, 72(%rsp)
	movl	%r15d, 80(%rsp)
	xorl	%ecx, %ecx
	.p2align	4
.LBB5_4:
	movq	%rcx, %rax
	movl	3904(%rsp,%rcx), %ecx
	movl	%ecx, 2280(%rsp,%rax)
	movq	3888(%rsp,%rax), %rcx
	movq	3896(%rsp,%rax), %rdx
	movq	%rdx, 2272(%rsp,%rax)
	movq	%rcx, 2264(%rsp,%rax)
	movq	3908(%rsp,%rax), %rcx
	movq	%rcx, 2284(%rsp,%rax)
	movq	3916(%rsp,%rax), %rcx
	movq	%rcx, 2292(%rsp,%rax)
	movl	3924(%rsp,%rax), %ecx
	movl	%ecx, 2300(%rsp,%rax)
	movq	3928(%rsp,%rax), %rcx
	movq	%rcx, 2304(%rsp,%rax)
	movq	3936(%rsp,%rax), %rcx
	movq	%rcx, 2312(%rsp,%rax)
	movl	3944(%rsp,%rax), %ecx
	movl	%ecx, 2320(%rsp,%rax)
	movl	3964(%rsp,%rax), %ecx
	movl	%ecx, 2340(%rsp,%rax)
	movq	3948(%rsp,%rax), %rcx
	movq	3956(%rsp,%rax), %rdx
	movq	%rdx, 2332(%rsp,%rax)
	movq	%rcx, 2324(%rsp,%rax)
	leaq	80(%rax), %rcx
	cmpq	$1600, %rcx
	jne	.LBB5_4
	addq	%rsp, %rax
	addq	$3968, %rax
	movl	16(%rax), %ecx
	movl	%ecx, 600(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rdx, 592(%rsp)
	movq	%rcx, 584(%rsp)
	movl	36(%rax), %ecx
	movl	%ecx, 620(%rsp)
	movq	20(%rax), %rcx
	movq	28(%rax), %rdx
	movq	%rdx, 612(%rsp)
	movq	%rcx, 604(%rsp)
	movl	56(%rax), %ecx
	movl	%ecx, 640(%rsp)
	movq	40(%rax), %rcx
	movq	48(%rax), %rdx
	movq	%rdx, 632(%rsp)
	movq	%rcx, 624(%rsp)
	movq	60(%rax), %rcx
	movq	68(%rax), %rdx
	movq	%rcx, 644(%rsp)
	movq	%rdx, 652(%rsp)
	movl	76(%rax), %ecx
	movl	%ecx, 660(%rsp)
	movq	80(%rax), %rcx
	movq	88(%rax), %rdx
	movq	%rdx, 672(%rsp)
	movl	96(%rax), %edx
	movl	%edx, 680(%rsp)
	movq	%rcx, 664(%rsp)
	movq	100(%rax), %rcx
	movq	108(%rax), %rdx
	movq	%rcx, 684(%rsp)
	movq	%rdx, 692(%rsp)
	movl	116(%rax), %ecx
	movl	%ecx, 700(%rsp)
	movq	120(%rax), %rcx
	movq	128(%rax), %rdx
	movq	%rcx, 704(%rsp)
	movq	%rdx, 712(%rsp)
	movl	136(%rax), %ecx
	movl	%ecx, 720(%rsp)
	movq	140(%rax), %rcx
	movq	148(%rax), %rdx
	movq	%rcx, 724(%rsp)
	movl	156(%rax), %ecx
	movl	%ecx, 740(%rsp)
	movq	%rdx, 732(%rsp)
	movl	176(%rax), %ecx
	movl	%ecx, 760(%rsp)
	movq	160(%rax), %rcx
	movq	168(%rax), %rdx
	movq	%rdx, 752(%rsp)
	movq	%rcx, 744(%rsp)
	movq	180(%rax), %rcx
	movq	188(%rax), %rdx
	movq	%rcx, 764(%rsp)
	movq	%rdx, 772(%rsp)
	movl	196(%rax), %ecx
	movl	%ecx, 780(%rsp)
	movq	200(%rax), %rcx
	movq	208(%rax), %rdx
	movq	%rcx, 784(%rsp)
	movq	%rdx, 792(%rsp)
	movl	216(%rax), %ecx
	movl	%ecx, 800(%rsp)
	movq	220(%rax), %rcx
	movq	228(%rax), %rdx
	movq	%rcx, 804(%rsp)
	movq	%rdx, 812(%rsp)
	movl	236(%rax), %ecx
	movl	%ecx, 820(%rsp)
	movq	240(%rax), %rcx
	movq	248(%rax), %rdx
	movq	%rcx, 824(%rsp)
	movq	%rdx, 832(%rsp)
	movl	256(%rax), %ecx
	movl	%ecx, 840(%rsp)
	movq	260(%rax), %rcx
	movq	268(%rax), %rdx
	movq	%rcx, 844(%rsp)
	movl	276(%rax), %ecx
	movl	%ecx, 860(%rsp)
	movq	%rdx, 852(%rsp)
	movl	296(%rax), %ecx
	movl	%ecx, 880(%rsp)
	movq	280(%rax), %rcx
	movq	288(%rax), %rdx
	movq	%rdx, 872(%rsp)
	movq	%rcx, 864(%rsp)
	movq	300(%rax), %rcx
	movq	308(%rax), %rdx
	movq	%rcx, 884(%rsp)
	movq	%rdx, 892(%rsp)
	movl	316(%rax), %ecx
	movl	%ecx, 900(%rsp)
	movq	320(%rax), %rcx
	movq	328(%rax), %rdx
	movq	%rcx, 904(%rsp)
	movq	%rdx, 912(%rsp)
	movl	336(%rax), %ecx
	movl	%ecx, 920(%rsp)
	movq	340(%rax), %rcx
	movq	348(%rax), %rdx
	movq	%rcx, 924(%rsp)
	movq	%rdx, 932(%rsp)
	movl	356(%rax), %ecx
	movl	%ecx, 940(%rsp)
	movq	360(%rax), %rcx
	movq	368(%rax), %rdx
	movq	%rcx, 944(%rsp)
	movq	%rdx, 952(%rsp)
	movl	376(%rax), %ecx
	movl	%ecx, 960(%rsp)
	movq	380(%rax), %rcx
	movq	388(%rax), %rdx
	movq	%rcx, 964(%rsp)
	movl	396(%rax), %ecx
	movl	%ecx, 980(%rsp)
	movq	%rdx, 972(%rsp)
	movl	416(%rax), %ecx
	movl	%ecx, 1000(%rsp)
	movq	400(%rax), %rcx
	movq	408(%rax), %rdx
	movq	%rdx, 992(%rsp)
	movq	%rcx, 984(%rsp)
	movq	420(%rax), %rcx
	movq	428(%rax), %rdx
	movq	%rcx, 1004(%rsp)
	movq	%rdx, 1012(%rsp)
	movl	436(%rax), %ecx
	movl	%ecx, 1020(%rsp)
	movq	440(%rax), %rcx
	movq	448(%rax), %rdx
	movq	%rcx, 1024(%rsp)
	movq	%rdx, 1032(%rsp)
	movl	456(%rax), %ecx
	movl	%ecx, 1040(%rsp)
	movq	460(%rax), %rcx
	movq	468(%rax), %rdx
	movq	%rcx, 1044(%rsp)
	movq	%rdx, 1052(%rsp)
	movl	476(%rax), %ecx
	movl	%ecx, 1060(%rsp)
	movq	480(%rax), %rcx
	movq	488(%rax), %rdx
	movq	%rcx, 1064(%rsp)
	movq	%rdx, 1072(%rsp)
	movl	496(%rax), %ecx
	movl	%ecx, 1080(%rsp)
	movq	500(%rax), %rcx
	movq	508(%rax), %rdx
	movq	%rcx, 1084(%rsp)
	movl	516(%rax), %ecx
	movl	%ecx, 1100(%rsp)
	movq	%rdx, 1092(%rsp)
	movl	536(%rax), %ecx
	movl	%ecx, 1120(%rsp)
	movq	520(%rax), %rcx
	movq	528(%rax), %rdx
	movq	%rdx, 1112(%rsp)
	movq	%rcx, 1104(%rsp)
	movq	540(%rax), %rcx
	movq	548(%rax), %rdx
	movq	%rcx, 1124(%rsp)
	movq	%rdx, 1132(%rsp)
	movl	556(%rax), %ecx
	movl	%ecx, 1140(%rsp)
	movq	560(%rax), %rcx
	movq	568(%rax), %rdx
	movq	%rcx, 1144(%rsp)
	movq	%rdx, 1152(%rsp)
	movl	576(%rax), %ecx
	movl	%ecx, 1160(%rsp)
	movq	580(%rax), %rcx
	movq	588(%rax), %rdx
	movq	%rcx, 1164(%rsp)
	movq	%rdx, 1172(%rsp)
	movl	596(%rax), %ecx
	movl	%ecx, 1180(%rsp)
	movq	600(%rax), %rcx
	movq	608(%rax), %rdx
	movq	%rcx, 1184(%rsp)
	movq	%rdx, 1192(%rsp)
	movl	616(%rax), %ecx
	movl	%ecx, 1200(%rsp)
	movq	620(%rax), %rcx
	movq	628(%rax), %rdx
	movq	%rcx, 1204(%rsp)
	movl	636(%rax), %eax
	movl	%eax, 1220(%rsp)
	movq	%rdx, 1212(%rsp)
	movq	168(%rsp), %rbx
	movl	%ebx, 8368(%rsp)
	movl	3884(%rsp), %eax
	movl	%eax, 8388(%rsp)
	movq	3868(%rsp), %rax
	movq	3876(%rsp), %rcx
	movq	%rax, 8372(%rsp)
	movq	%rcx, 8380(%rsp)
	leaq	6768(%rsp), %rbp
	leaq	2264(%rsp), %rsi
	movl	$1600, %edx
	movq	%rbp, %rdi
	movq	memcpy@GOTPCREL(%rip), %r13
	callq	*%r13
	leaq	6128(%rsp), %rdi
	leaq	584(%rsp), %rsi
	movl	$640, %edx
	callq	*%r13
	movl	3884(%rsp), %eax
	movl	%eax, 600(%rsp)
	movq	3868(%rsp), %rax
	movq	3876(%rsp), %rcx
	movq	%rcx, 592(%rsp)
	movq	%rax, 584(%rsp)
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rax, 604(%rsp)
	movq	%rcx, 612(%rsp)
	movl	16(%r12), %eax
	movl	%eax, 620(%rsp)
	movl	80(%rsp), %eax
	movl	%eax, 640(%rsp)
	movq	64(%rsp), %rax
	movq	72(%rsp), %rcx
	movq	%rcx, 632(%rsp)
	movq	%rax, 624(%rsp)
	movabsq	$3780545608574194515, %rax
	movq	%rax, 652(%rsp)
	movabsq	$5573325903463453184, %rax
	movq	%rax, 644(%rsp)
	movl	$808857940, 660(%rsp)
	movl	%ebx, %r14d
	bswapl	%r14d
	leaq	2264(%rsp), %rbx
	leaq	584(%rsp), %rsi
	movl	$80, %edx
	movq	%rbx, %rdi
	callq	*%r13
	movq	32(%rsp), %rax
	movq	%rax, 2344(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 2352(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 2360(%rsp)
	movq	8(%rsp), %rax
	movq	%rax, 2368(%rsp)
	movq	(%rsp), %rax
	movq	%rax, 2376(%rsp)
	movl	%r14d, 56(%rsp)
	movl	%r14d, 2384(%rsp)
	leaq	344(%rsp), %rdi
	movl	$124, %edx
	movq	%rbx, %rsi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	movq	344(%rsp), %r14
	movq	352(%rsp), %r10
	movl	360(%rsp), %esi
	movabsq	$6148914691236517205, %r8
	movq	%r14, %rax
	shrq	$2, %rax
	movabsq	$1229782938247303441, %r9
	andq	%r9, %rax
	movq	%r8, %r11
	andq	%r9, %r11
	movq	%r14, %rcx
	andq	%r11, %rcx
	addq	%rax, %rcx
	movq	%rcx, %rax
	shrq	$4, %rax
	addq	%rcx, %rax
	movabsq	$1085102592571150095, %rcx
	andq	%rcx, %rax
	movabsq	$72340172838076673, %rdx
	imulq	%rdx, %rax
	shrq	$56, %rax
	movabsq	$-6148914691236517206, %r15
	andq	%r15, %r14
	movq	%r14, %rdi
	shrq	%rdi
	subq	%rdi, %r14
	movabsq	$3689348814741910323, %rbx
	movq	%r14, %rdi
	andq	%rbx, %rdi
	shrq	$2, %r14
	andq	%rbx, %r14
	addq	%rdi, %r14
	movq	%r14, %rdi
	shrq	$4, %rdi
	addq	%r14, %rdi
	andq	%rcx, %rdi
	imulq	%rdx, %rdi
	shrq	$56, %rdi
	movq	%r10, %r14
	shrq	$2, %r14
	andq	%r9, %r14
	andq	%r10, %r11
	addq	%r14, %r11
	movq	%r11, %r9
	shrq	$4, %r9
	addq	%r11, %r9
	andq	%rcx, %r9
	imulq	%rdx, %r9
	shrq	$56, %r9
	andq	%r15, %r10
	movq	%r10, %r11
	shrq	%r11
	subq	%r11, %r10
	movq	%r10, %r11
	andq	%rbx, %r11
	shrq	$2, %r10
	andq	%rbx, %r10
	addq	%r11, %r10
	movq	%r10, %r11
	shrq	$4, %r11
	addq	%r10, %r11
	andq	%rcx, %r11
	imulq	%rdx, %r11
	shrq	$56, %r11
	movq	%rsi, %r10
	shlq	$32, %r10
	addq	$-1431655765, %r8
	movabsq	$1229782937960972288, %rbx
	andq	%r8, %rbx
	andq	%r10, %rbx
	andl	$1145324612, %esi
	shlq	$30, %rsi
	addq	%rbx, %rsi
	movq	%rsi, %r8
	shrq	$4, %r8
	addq	%rsi, %r8
	andq	%rcx, %r8
	imulq	%rdx, %r8
	shrq	$56, %r8
	movabsq	$-6148914694099828736, %rsi
	andq	%r10, %rsi
	movq	%rsi, %r10
	shrq	%r10
	subq	%r10, %rsi
	movabsq	$3689348813882916864, %r10
	movq	%rsi, %rbx
	andq	%r10, %rbx
	shrq	$2, %rsi
	andq	%r10, %rsi
	addq	%rbx, %rsi
	movq	%rsi, %r10
	shrq	$4, %r10
	addq	%rsi, %r10
	andq	%rcx, %r10
	imulq	%rdx, %r10
	shrq	$56, %r10
	addl	%edi, %r11d
	addl	%r10d, %r11d
	addl	%eax, %r9d
	addl	%r8d, %r9d
	leal	(%r9,%r11,2), %eax
	cmpl	$160, %eax
	jne	.LBB5_28
	movl	%eax, 160(%rsp)
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB5_7:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	344(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 2184(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 2185(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$80, %rsi
	jne	.LBB5_7
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %r15
	jmp	.LBB5_10
	.p2align	4
.LBB5_9:
	movl	152(%rsp), %eax
	movl	%eax, 600(%rsp)
	movq	136(%rsp), %rcx
	movq	144(%rsp), %rdx
	movq	%rdx, 592(%rsp)
	movq	544(%rsp), %rsi
	movq	%rcx, 2264(%rsp,%rsi,4)
	movl	%eax, 2280(%rsp,%rsi,4)
	movq	%rdx, 2272(%rsp,%rsi,4)
	movq	176(%rsp), %rax
	incq	%rax
	cmpq	$80, %rax
	leaq	6768(%rsp), %rbp
	je	.LBB5_31
.LBB5_10:
	movzbl	2184(%rsp,%rax), %edx
	movq	%rax, 176(%rsp)
	leaq	(%rax,%rax,4), %rcx
	movl	16(%rbp,%rcx,4), %eax
	movl	%eax, 152(%rsp)
	movq	(%rbp,%rcx,4), %rax
	movq	%rcx, 544(%rsp)
	movq	8(%rbp,%rcx,4), %rcx
	movq	%rcx, 144(%rsp)
	movq	%rax, 136(%rsp)
	cmpq	$2, %rdx
	leaq	784(%rsp), %rbx
	ja	.LBB5_9
	movq	%rdx, %rbp
	movq	176(%rsp), %rax
	bswapl	%eax
	movl	%eax, 164(%rsp)
	.p2align	4
.LBB5_12:
	movl	152(%rsp), %eax
	movl	%eax, 568(%rsp)
	movq	136(%rsp), %rax
	movq	144(%rsp), %rcx
	movq	%rcx, 560(%rsp)
	movq	%rax, 552(%rsp)
	movq	%rbp, 576(%rsp)
	movl	%ebp, %eax
	bswapl	%eax
	movb	$0, 186(%rsp)
	movq	$0, 187(%rsp)
	movb	$0, 195(%rsp)
	movl	56(%rsp), %ecx
	movl	%ecx, 196(%rsp)
	movl	164(%rsp), %ecx
	movl	%ecx, 200(%rsp)
	movl	%eax, 204(%rsp)
	movl	$344, %edx
	leaq	584(%rsp), %rdi
	xorl	%esi, %esi
	callq	*%r15
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movl	16(%r12), %eax
	movl	%eax, 16(%rbx)
	movq	920(%rsp), %r14
	addq	$20, %r14
	movq	%r14, 920(%rsp)
	cmpq	$136, %r14
	movq	%rbx, %r12
	jne	.LBB5_14
	movq	784(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	792(%rsp), %rcx
	movq	800(%rsp), %rdx
	movq	808(%rsp), %rsi
	movq	816(%rsp), %rdi
	movq	824(%rsp), %r8
	movq	832(%rsp), %r9
	movq	840(%rsp), %r10
	movq	848(%rsp), %r11
	movq	856(%rsp), %rbx
	movq	864(%rsp), %r14
	movq	872(%rsp), %r15
	movq	%rbp, 40(%rsp)
	movq	880(%rsp), %rbp
	movq	888(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	896(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	904(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	912(%rsp), %rax
	movq	%rax, (%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 584(%rsp)
	xorq	%rcx, 592(%rsp)
	xorq	%rdx, 600(%rsp)
	xorq	%rsi, 608(%rsp)
	xorq	%rdi, 616(%rsp)
	xorq	%r8, 624(%rsp)
	xorq	%r9, 632(%rsp)
	xorq	%r10, 640(%rsp)
	xorq	%r11, 648(%rsp)
	xorq	%rbx, 656(%rsp)
	xorq	%r14, 664(%rsp)
	xorq	%r15, 672(%rsp)
	xorq	%rbp, 680(%rsp)
	movq	40(%rsp), %rbp
	movq	32(%rsp), %rax
	xorq	%rax, 688(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 696(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 704(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 712(%rsp)
	leaq	584(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 920(%rsp)
	xorl	%r14d, %r14d
.LBB5_14:
	incq	%rbp
	movq	%rbp, 40(%rsp)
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
	movq	920(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 920(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_15
	movq	784(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	792(%rsp), %rcx
	movq	800(%rsp), %rdx
	movq	808(%rsp), %rsi
	movq	816(%rsp), %rdi
	movq	824(%rsp), %r8
	movq	832(%rsp), %r9
	movq	840(%rsp), %r10
	movq	848(%rsp), %r11
	movq	856(%rsp), %r14
	movq	864(%rsp), %r13
	movq	872(%rsp), %r12
	movq	880(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	888(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	896(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	904(%rsp), %rax
	movq	%rax, (%rsp)
	movq	912(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 584(%rsp)
	xorq	%rcx, 592(%rsp)
	xorq	%rdx, 600(%rsp)
	xorq	%rsi, 608(%rsp)
	xorq	%rdi, 616(%rsp)
	xorq	%r8, 624(%rsp)
	xorq	%r9, 632(%rsp)
	xorq	%r10, 640(%rsp)
	xorq	%r11, 648(%rsp)
	xorq	%r14, 656(%rsp)
	xorq	%r13, 664(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	xorq	%r12, 672(%rsp)
	leaq	784(%rsp), %r12
	movq	32(%rsp), %rax
	xorq	%rax, 680(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 688(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 696(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 704(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 712(%rsp)
	leaq	584(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 920(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB5_15
	.p2align	4
.LBB5_20:
	movl	$20, %r15d
	leaq	552(%rsp), %rbx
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
	movq	920(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 920(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_21
	movq	784(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	792(%rsp), %rcx
	movq	800(%rsp), %rdx
	movq	808(%rsp), %rsi
	movq	816(%rsp), %rdi
	movq	824(%rsp), %r8
	movq	832(%rsp), %r9
	movq	840(%rsp), %r10
	movq	848(%rsp), %r11
	movq	856(%rsp), %r14
	movq	864(%rsp), %r12
	movq	872(%rsp), %r13
	movq	880(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	888(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	896(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	904(%rsp), %rax
	movq	%rax, (%rsp)
	movq	912(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 584(%rsp)
	xorq	%rcx, 592(%rsp)
	xorq	%rdx, 600(%rsp)
	xorq	%rsi, 608(%rsp)
	xorq	%rdi, 616(%rsp)
	xorq	%r8, 624(%rsp)
	xorq	%r9, 632(%rsp)
	xorq	%r10, 640(%rsp)
	xorq	%r11, 648(%rsp)
	xorq	%r14, 656(%rsp)
	xorq	%r12, 664(%rsp)
	leaq	784(%rsp), %r12
	xorq	%r13, 672(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	movq	32(%rsp), %rax
	xorq	%rax, 680(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 688(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 696(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 704(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 712(%rsp)
	leaq	584(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 920(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB5_21
	.p2align	4
.LBB5_26:
	movl	$200, %edx
	leaq	344(%rsp), %rbx
	movq	%rbx, %rdi
	leaq	584(%rsp), %rsi
	callq	*%r13
	cmpq	$137, %r14
	jae	.LBB5_57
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
	xorq	%rax, 344(%rsp)
	movq	216(%rsp), %rax
	xorq	%rax, 352(%rsp)
	movq	224(%rsp), %rax
	xorq	%rax, 360(%rsp)
	movq	232(%rsp), %rax
	xorq	%rax, 368(%rsp)
	movq	240(%rsp), %rax
	xorq	%rax, 376(%rsp)
	movq	248(%rsp), %rax
	xorq	%rax, 384(%rsp)
	movq	256(%rsp), %rax
	xorq	%rax, 392(%rsp)
	movq	264(%rsp), %rax
	xorq	%rax, 400(%rsp)
	movq	272(%rsp), %rax
	xorq	%rax, 408(%rsp)
	movq	280(%rsp), %rax
	xorq	%rax, 416(%rsp)
	movq	288(%rsp), %rax
	xorq	%rax, 424(%rsp)
	movq	296(%rsp), %rax
	xorq	%rax, 432(%rsp)
	movq	304(%rsp), %rax
	xorq	%rax, 440(%rsp)
	movq	312(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	320(%rsp), %rax
	xorq	%rax, 456(%rsp)
	movq	328(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	336(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	%rbx, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	368(%rsp), %rax
	movq	%rax, 232(%rsp)
	movq	344(%rsp), %rax
	movq	352(%rsp), %rcx
	movq	%rax, 208(%rsp)
	movl	360(%rsp), %edx
	movq	%rax, 136(%rsp)
	movq	%rcx, 144(%rsp)
	movl	%edx, 152(%rsp)
	movq	40(%rsp), %rbp
	cmpq	$3, %rbp
	movq	%r12, %rbx
	leaq	84(%rsp), %r12
	jne	.LBB5_12
	jmp	.LBB5_9
.LBB5_30:
	movq	%r14, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB5_31:
	leaq	584(%rsp), %rbx
	leaq	2264(%rsp), %rsi
	movl	$1600, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movb	$0, 344(%rsp)
	movq	$0, 345(%rsp)
	movb	$1, 353(%rsp)
	movl	56(%rsp), %eax
	movl	%eax, 354(%rsp)
	movq	$0, 358(%rsp)
	leaq	2264(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$20, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	344(%rsp), %rsi
	movl	$22, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$1600, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	104(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	cmpl	$160, 160(%rsp)
	jne	.LBB5_28
	movzbl	104(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	105(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	106(%rsp), %eax
	movb	%al, 16(%rsp)
	movzbl	107(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	108(%rsp), %eax
	movb	%al, (%rsp)
	movzbl	109(%rsp), %eax
	movb	%al, 48(%rsp)
	movzbl	110(%rsp), %eax
	movb	%al, 40(%rsp)
	movzbl	111(%rsp), %eax
	movb	%al, 56(%rsp)
	movzbl	112(%rsp), %edi
	movzbl	113(%rsp), %esi
	movzbl	114(%rsp), %ecx
	movzbl	115(%rsp), %r8d
	movzbl	116(%rsp), %ebx
	movzbl	117(%rsp), %r15d
	movzbl	118(%rsp), %ebp
	movzbl	119(%rsp), %r11d
	movzbl	120(%rsp), %r10d
	xorl	%r12d, %r12d
	movzbl	121(%rsp), %edx
	movzbl	122(%rsp), %eax
	movzbl	123(%rsp), %r9d
	leaq	6128(%rsp), %r13
	.p2align	4
.LBB5_33:
	movzbl	32(%rsp), %r14d
	movb	%r14b, 344(%rsp)
	movzbl	24(%rsp), %r14d
	movb	%r14b, 345(%rsp)
	movzbl	16(%rsp), %r14d
	movb	%r14b, 346(%rsp)
	movzbl	8(%rsp), %r14d
	movb	%r14b, 347(%rsp)
	movzbl	(%rsp), %r14d
	movb	%r14b, 348(%rsp)
	movzbl	48(%rsp), %r14d
	movb	%r14b, 349(%rsp)
	movzbl	40(%rsp), %r14d
	movb	%r14b, 350(%rsp)
	movzbl	56(%rsp), %r14d
	movb	%r14b, 351(%rsp)
	movb	%dil, 352(%rsp)
	movb	%sil, 353(%rsp)
	movb	%cl, 354(%rsp)
	movb	%r8b, 355(%rsp)
	movb	%bl, 356(%rsp)
	movb	%r15b, 357(%rsp)
	movb	%bpl, 358(%rsp)
	movb	%r11b, 359(%rsp)
	movb	%r10b, 360(%rsp)
	movb	%dl, 361(%rsp)
	movb	%al, 362(%rsp)
	movl	$1, %eax
	movl	%r12d, %ecx
	shlq	%cl, %rax
	movq	168(%rsp), %rcx
	testl	%ecx, %eax
	movq	%r13, %rdx
	leaq	344(%rsp), %rsi
	cmoveq	%rsi, %rdx
	cmoveq	%r13, %rsi
	movq	%rcx, %rax
	movl	%r12d, %ecx
	shrq	%cl, %rax
	movb	%r9b, 363(%rsp)
	movl	16(%rdx), %ecx
	movl	%ecx, 600(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 592(%rsp)
	movq	%rcx, 584(%rsp)
	movl	16(%rsi), %ecx
	leaq	604(%rsp), %rdi
	movl	%ecx, 16(%rdi)
	movq	(%rsi), %rcx
	movq	8(%rsi), %rdx
	movq	%rdx, 8(%rdi)
	movq	%rcx, (%rdi)
	shrl	%eax
	incq	%r12
	movl	%r12d, %ecx
	bswapl	%ecx
	bswapl	%eax
	movb	$0, 2184(%rsp)
	movq	$0, 2185(%rsp)
	movb	$2, 2193(%rsp)
	movl	$0, 2194(%rsp)
	movl	%ecx, 2198(%rsp)
	movl	%eax, 2202(%rsp)
	movl	$344, %edx
	leaq	2264(%rsp), %rbx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$20, %edx
	movq	%rbx, %rdi
	leaq	84(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbx, %rdi
	leaq	2184(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$40, %edx
	movq	%rbx, %rdi
	leaq	584(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	208(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movzbl	208(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	209(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	210(%rsp), %eax
	movb	%al, 16(%rsp)
	movzbl	211(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	212(%rsp), %eax
	movb	%al, (%rsp)
	movzbl	213(%rsp), %eax
	movb	%al, 48(%rsp)
	movzbl	214(%rsp), %eax
	movb	%al, 40(%rsp)
	movzbl	215(%rsp), %eax
	movb	%al, 56(%rsp)
	movzbl	216(%rsp), %edi
	movzbl	217(%rsp), %esi
	movzbl	218(%rsp), %ecx
	movzbl	219(%rsp), %r8d
	movzbl	220(%rsp), %ebx
	movzbl	221(%rsp), %r15d
	movzbl	222(%rsp), %ebp
	movzbl	223(%rsp), %r11d
	movzbl	224(%rsp), %r10d
	addq	$20, %r13
	movzbl	225(%rsp), %edx
	movzbl	226(%rsp), %eax
	movzbl	227(%rsp), %r9d
	cmpq	$32, %r12
	jne	.LBB5_33
	movzbl	24(%rsp), %r12d
	movzbl	16(%rsp), %r14d
	movzbl	32(%rsp), %r13d
	cmpb	64(%rsp), %r13b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	65(%rsp), %r12b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	66(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	8(%rsp), %r14d
	cmpb	67(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	(%rsp), %r14d
	cmpb	68(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	48(%rsp), %r14d
	cmpb	69(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	40(%rsp), %r14d
	cmpb	70(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	56(%rsp), %r14d
	cmpb	71(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	72(%rsp), %dil
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	73(%rsp), %sil
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	74(%rsp), %cl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	75(%rsp), %r8b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	76(%rsp), %bl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	77(%rsp), %r15b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	78(%rsp), %bpl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	79(%rsp), %r11b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	80(%rsp), %r10b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	81(%rsp), %dl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	82(%rsp), %al
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	83(%rsp), %r9b
	jne	.LBB5_28
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB5_29
.LBB5_28:
	xorl	%eax, %eax
.LBB5_29:
	addq	$8392, %rsp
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
.LBB5_57:
	.cfi_def_cfa_offset 8448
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
	subq	$2360, %rsp
	.cfi_def_cfa_offset 2416
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 352(%rsp)
	movq	%rdi, 184(%rsp)
	movl	16(%rsi), %eax
	movl	%eax, 1576(%rsp)
	movq	(%rsi), %rax
	movq	%rsi, 192(%rsp)
	movq	8(%rsi), %rsi
	movq	%rsi, 1568(%rsp)
	movq	%rax, 1560(%rsp)
	movzbl	(%rdx), %edi
	movq	8(%rdx), %r9
	movq	%rdx, 80(%rsp)
	movl	16(%rdx), %esi
	bswapq	%r9
	bswapl	%esi
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
	movq	%rdx, 1610(%rsp)
	movq	%rax, 1602(%rsp)
	movl	16(%rcx), %eax
	movl	%eax, 1618(%rsp)
	bswapl	%r8d
	movb	%dil, 7(%rsp)
	movb	%dil, 1580(%rsp)
	movq	%r9, 224(%rsp)
	movq	%r9, 1581(%rsp)
	movb	$7, 1589(%rsp)
	movl	%esi, 180(%rsp)
	movl	%esi, 1590(%rsp)
	movq	$0, 1594(%rsp)
	movl	%r8d, 1622(%rsp)
	leaq	528(%rsp), %r15
	leaq	1560(%rsp), %rsi
	movl	$66, %edx
	movq	%r15, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	movl	$1, %eax
	.p2align	4
.LBB12_1:
	movzbl	(%r15), %ecx
	movl	%ecx, %edx
	shrb	$4, %dl
	movb	%dl, 1559(%rsp,%rax)
	andb	$15, %cl
	movb	%cl, 1560(%rsp,%rax)
	addq	$2, %rax
	incq	%r15
	cmpq	$41, %rax
	jne	.LBB12_1
	movzbl	1560(%rsp), %eax
	movzbl	1561(%rsp), %ecx
	movzbl	1562(%rsp), %edx
	movzbl	1563(%rsp), %esi
	movzbl	1564(%rsp), %edi
	movzbl	1565(%rsp), %r8d
	movzbl	1566(%rsp), %r9d
	movzbl	1567(%rsp), %r10d
	movzbl	1568(%rsp), %r11d
	movzbl	1569(%rsp), %ebx
	movzbl	1570(%rsp), %r14d
	movzbl	1571(%rsp), %r15d
	movzbl	1572(%rsp), %r12d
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
	movq	%r14, 104(%rsp)
	addq	%r14, %rcx
	addq	%rax, %rcx
	movzbl	1573(%rsp), %edx
	movq	%r15, 136(%rsp)
	movq	%r12, 344(%rsp)
	leaq	(%r15,%r12), %rax
	movq	%rdx, 336(%rsp)
	addq	%rdx, %rax
	movzbl	1574(%rsp), %edx
	movq	%rdx, 328(%rsp)
	addq	%rdx, %rax
	movzbl	1575(%rsp), %edx
	movq	%rdx, 320(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	1576(%rsp), %ecx
	movzbl	1577(%rsp), %edx
	movzbl	1578(%rsp), %esi
	movq	%rcx, 312(%rsp)
	movq	%rdx, 304(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 296(%rsp)
	addq	%rsi, %rcx
	movzbl	1579(%rsp), %edx
	movq	%rdx, 288(%rsp)
	addq	%rdx, %rcx
	movzbl	1580(%rsp), %edx
	movq	%rdx, 280(%rsp)
	addq	%rdx, %rcx
	movzbl	1581(%rsp), %edx
	movq	%rdx, 272(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	1582(%rsp), %eax
	movzbl	1583(%rsp), %edx
	movzbl	1584(%rsp), %esi
	movq	%rax, 264(%rsp)
	movq	%rdx, 256(%rsp)
	leaq	(%rax,%rdx), %r11
	movq	%rsi, 248(%rsp)
	addq	%rsi, %r11
	movzbl	1585(%rsp), %eax
	movq	%rax, 240(%rsp)
	addq	%rax, %r11
	movzbl	1586(%rsp), %eax
	movq	%rax, 232(%rsp)
	addq	%rax, %r11
	movzbl	1587(%rsp), %ebp
	addq	%rbp, %r11
	movzbl	1588(%rsp), %eax
	addq	%rax, %r11
	addq	%rcx, %r11
	movzbl	1589(%rsp), %ebx
	movzbl	1590(%rsp), %ecx
	movzbl	1591(%rsp), %edx
	leaq	(%rbx,%rcx), %r12
	addq	%rdx, %r12
	movzbl	1592(%rsp), %esi
	addq	%rsi, %r12
	movzbl	1593(%rsp), %edi
	addq	%rdi, %r12
	movzbl	1594(%rsp), %r8d
	addq	%r8, %r12
	movzbl	1595(%rsp), %r9d
	addq	%r9, %r12
	movzbl	1596(%rsp), %r10d
	addq	%r10, %r12
	addq	%r11, %r12
	movzbl	1597(%rsp), %r11d
	movzbl	1598(%rsp), %r14d
	movzbl	1599(%rsp), %r15d
	leaq	(%r11,%r14), %r13
	addq	%r15, %r13
	addq	%r12, %r13
	cmpq	$375, %r13
	jne	.LBB12_24
	movq	72(%rsp), %r12
	movb	%r12b, 8(%rsp)
	movq	64(%rsp), %r12
	movb	%r12b, 9(%rsp)
	movq	56(%rsp), %r12
	movb	%r12b, 10(%rsp)
	movq	48(%rsp), %r12
	movb	%r12b, 11(%rsp)
	movq	96(%rsp), %r12
	movb	%r12b, 12(%rsp)
	movq	88(%rsp), %r12
	movb	%r12b, 13(%rsp)
	movq	168(%rsp), %r12
	movb	%r12b, 14(%rsp)
	movq	160(%rsp), %r12
	movb	%r12b, 15(%rsp)
	movq	152(%rsp), %r12
	movb	%r12b, 16(%rsp)
	movq	144(%rsp), %r12
	movb	%r12b, 17(%rsp)
	movq	104(%rsp), %r12
	movb	%r12b, 18(%rsp)
	movq	136(%rsp), %r12
	movb	%r12b, 19(%rsp)
	movq	344(%rsp), %r12
	movb	%r12b, 20(%rsp)
	movq	336(%rsp), %r12
	movb	%r12b, 21(%rsp)
	movq	328(%rsp), %r12
	movb	%r12b, 22(%rsp)
	movq	320(%rsp), %r12
	movb	%r12b, 23(%rsp)
	movq	312(%rsp), %r12
	movb	%r12b, 24(%rsp)
	movq	304(%rsp), %r12
	movb	%r12b, 25(%rsp)
	movq	296(%rsp), %r12
	movb	%r12b, 26(%rsp)
	movq	288(%rsp), %r12
	movb	%r12b, 27(%rsp)
	movq	280(%rsp), %r12
	movb	%r12b, 28(%rsp)
	movq	272(%rsp), %r12
	movb	%r12b, 29(%rsp)
	movq	264(%rsp), %r12
	movb	%r12b, 30(%rsp)
	movq	256(%rsp), %r12
	movb	%r12b, 31(%rsp)
	movq	248(%rsp), %r12
	movb	%r12b, 32(%rsp)
	movq	240(%rsp), %r12
	movb	%r12b, 33(%rsp)
	movq	232(%rsp), %r12
	movb	%r12b, 34(%rsp)
	movb	%bpl, 35(%rsp)
	movb	%al, 36(%rsp)
	movb	%bl, 37(%rsp)
	movb	%cl, 38(%rsp)
	movb	%dl, 39(%rsp)
	movb	%sil, 40(%rsp)
	movb	%dil, 41(%rsp)
	movb	%r8b, 42(%rsp)
	movb	%r9b, 43(%rsp)
	movb	%r10b, 44(%rsp)
	movb	%r11b, 45(%rsp)
	movb	%r14b, 46(%rsp)
	movb	%r15b, 47(%rsp)
	movq	80(%rsp), %rcx
	movzbl	(%rcx), %eax
	movb	%al, 160(%rsp)
	movq	8(%rcx), %rax
	movl	16(%rcx), %ecx
	bswapq	%rax
	movq	%rax, 152(%rsp)
	bswapl	%ecx
	movl	%ecx, 144(%rsp)
	leaq	728(%rsp), %r14
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %rbx
	movq	memcpy@GOTPCREL(%rip), %r12
	jmp	.LBB12_4
	.p2align	4
.LBB12_22:
	movl	128(%rsp), %eax
	movl	%eax, 544(%rsp)
	movq	112(%rsp), %rcx
	movq	120(%rsp), %rdx
	movq	%rdx, 536(%rsp)
	movq	136(%rsp), %rsi
	movq	%rcx, 1560(%rsp,%rsi,4)
	movl	%eax, 1576(%rsp,%rsi,4)
	movq	%rdx, 1568(%rsp,%rsi,4)
	movq	104(%rsp), %rax
	incq	%rax
	cmpq	$40, %rax
	je	.LBB12_23
.LBB12_4:
	movzbl	8(%rsp,%rax), %r13d
	movq	%rax, 104(%rsp)
	leaq	(%rax,%rax,4), %rdx
	movq	352(%rsp), %rcx
	movl	16(%rcx,%rdx,4), %eax
	movl	%eax, 128(%rsp)
	movq	(%rcx,%rdx,4), %rax
	movq	%rdx, 136(%rsp)
	movq	8(%rcx,%rdx,4), %rcx
	movq	%rcx, 120(%rsp)
	movq	%rax, 112(%rsp)
	cmpq	$14, %r13
	ja	.LBB12_22
	movq	104(%rsp), %rax
	bswapl	%eax
	movl	%eax, 168(%rsp)
	.p2align	4
.LBB12_6:
	movl	128(%rsp), %eax
	movl	%eax, 512(%rsp)
	movq	112(%rsp), %rax
	movq	120(%rsp), %rcx
	movq	%rcx, 504(%rsp)
	movq	%rax, 496(%rsp)
	movq	%r13, 520(%rsp)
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
	leaq	528(%rsp), %rdi
	xorl	%esi, %esi
	callq	*%rbx
	movq	192(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, (%r14)
	movq	%rcx, 8(%r14)
	movl	16(%rdx), %eax
	movl	%eax, 16(%r14)
	movq	864(%rsp), %r15
	addq	$20, %r15
	movq	%r15, 864(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_8
	movq	728(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	736(%rsp), %rcx
	movq	744(%rsp), %rdx
	movq	752(%rsp), %rsi
	movq	760(%rsp), %rdi
	movq	768(%rsp), %r8
	movq	776(%rsp), %r9
	movq	784(%rsp), %r10
	movq	792(%rsp), %r11
	movq	800(%rsp), %rbx
	movq	808(%rsp), %r15
	movq	%r13, 88(%rsp)
	movq	816(%rsp), %r13
	movq	824(%rsp), %rbp
	movq	832(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	840(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	848(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	856(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 528(%rsp)
	xorq	%rcx, 536(%rsp)
	xorq	%rdx, 544(%rsp)
	xorq	%rsi, 552(%rsp)
	xorq	%rdi, 560(%rsp)
	xorq	%r8, 568(%rsp)
	xorq	%r9, 576(%rsp)
	xorq	%r10, 584(%rsp)
	xorq	%r11, 592(%rsp)
	xorq	%rbx, 600(%rsp)
	xorq	%r15, 608(%rsp)
	xorq	%r13, 616(%rsp)
	movq	88(%rsp), %r13
	xorq	%rbp, 624(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 632(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 640(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 648(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 656(%rsp)
	leaq	528(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 864(%rsp)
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
	movq	864(%rsp), %r15
	addq	%rbx, %r15
	movq	%r15, 864(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_13
	movq	728(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	736(%rsp), %rcx
	movq	744(%rsp), %rdx
	movq	752(%rsp), %rsi
	movq	760(%rsp), %rdi
	movq	768(%rsp), %r8
	movq	776(%rsp), %r9
	movq	784(%rsp), %r10
	movq	792(%rsp), %r11
	movq	800(%rsp), %r15
	movq	808(%rsp), %r14
	movq	816(%rsp), %r12
	movq	824(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	832(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	840(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	848(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	856(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 528(%rsp)
	xorq	%rcx, 536(%rsp)
	xorq	%rdx, 544(%rsp)
	xorq	%rsi, 552(%rsp)
	xorq	%rdi, 560(%rsp)
	xorq	%r8, 568(%rsp)
	xorq	%r9, 576(%rsp)
	xorq	%r10, 584(%rsp)
	xorq	%r11, 592(%rsp)
	xorq	%r15, 600(%rsp)
	xorq	%r14, 608(%rsp)
	leaq	728(%rsp), %r14
	xorq	%r12, 616(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	80(%rsp), %rax
	xorq	%rax, 624(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 632(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 640(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 648(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 656(%rsp)
	leaq	528(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 864(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB12_13
	.p2align	4
.LBB12_14:
	movl	$20, %r13d
	leaq	496(%rsp), %rbp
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
	movq	864(%rsp), %r15
	addq	%rbx, %r15
	movq	%r15, 864(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_19
	movq	728(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	736(%rsp), %rcx
	movq	744(%rsp), %rdx
	movq	752(%rsp), %rsi
	movq	760(%rsp), %rdi
	movq	768(%rsp), %r8
	movq	776(%rsp), %r9
	movq	784(%rsp), %r10
	movq	792(%rsp), %r11
	movq	800(%rsp), %r14
	movq	808(%rsp), %r15
	movq	816(%rsp), %r12
	movq	824(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	832(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	840(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	848(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	856(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	72(%rsp), %rax
	xorq	%rax, 528(%rsp)
	xorq	%rcx, 536(%rsp)
	xorq	%rdx, 544(%rsp)
	xorq	%rsi, 552(%rsp)
	xorq	%rdi, 560(%rsp)
	xorq	%r8, 568(%rsp)
	xorq	%r9, 576(%rsp)
	xorq	%r10, 584(%rsp)
	xorq	%r11, 592(%rsp)
	xorq	%r14, 600(%rsp)
	leaq	728(%rsp), %r14
	xorq	%r15, 608(%rsp)
	xorq	%r12, 616(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	80(%rsp), %rax
	xorq	%rax, 624(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 632(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 640(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 648(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 656(%rsp)
	leaq	528(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 864(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB12_19
	.p2align	4
.LBB12_20:
	movl	$200, %edx
	leaq	1328(%rsp), %r13
	movq	%r13, %rdi
	leaq	528(%rsp), %rsi
	callq	*%r12
	cmpq	$137, %r15
	jae	.LBB12_27
	movl	$136, %edx
	leaq	360(%rsp), %rbp
	movq	%rbp, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movq	%rbp, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	callq	*%r12
	xorb	$1, 360(%rsp,%r15)
	xorb	$-128, 495(%rsp)
	movq	360(%rsp), %rax
	xorq	%rax, 1328(%rsp)
	movq	368(%rsp), %rax
	xorq	%rax, 1336(%rsp)
	movq	376(%rsp), %rax
	xorq	%rax, 1344(%rsp)
	movq	384(%rsp), %rax
	xorq	%rax, 1352(%rsp)
	movq	392(%rsp), %rax
	xorq	%rax, 1360(%rsp)
	movq	400(%rsp), %rax
	xorq	%rax, 1368(%rsp)
	movq	408(%rsp), %rax
	xorq	%rax, 1376(%rsp)
	movq	416(%rsp), %rax
	xorq	%rax, 1384(%rsp)
	movq	424(%rsp), %rax
	xorq	%rax, 1392(%rsp)
	movq	432(%rsp), %rax
	xorq	%rax, 1400(%rsp)
	movq	440(%rsp), %rax
	xorq	%rax, 1408(%rsp)
	movq	448(%rsp), %rax
	xorq	%rax, 1416(%rsp)
	movq	456(%rsp), %rax
	xorq	%rax, 1424(%rsp)
	movq	464(%rsp), %rax
	xorq	%rax, 1432(%rsp)
	movq	472(%rsp), %rax
	xorq	%rax, 1440(%rsp)
	movq	480(%rsp), %rax
	xorq	%rax, 1448(%rsp)
	movq	488(%rsp), %rax
	xorq	%rax, 1456(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	1352(%rsp), %rax
	movq	%rax, 384(%rsp)
	movq	1328(%rsp), %rax
	movq	1336(%rsp), %rcx
	movq	%rax, 360(%rsp)
	movl	1344(%rsp), %edx
	movq	%rax, 112(%rsp)
	movq	%rcx, 120(%rsp)
	movl	%edx, 128(%rsp)
	movq	88(%rsp), %r13
	cmpq	$15, %r13
	jne	.LBB12_6
	jmp	.LBB12_22
.LBB12_24:
	movq	184(%rsp), %rax
	movb	$0, (%rax)
.LBB12_25:
	addq	$2360, %rsp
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
	.cfi_def_cfa_offset 2416
	movq	%r15, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB12_23:
	leaq	528(%rsp), %rbx
	leaq	1560(%rsp), %rsi
	movl	$800, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movzbl	7(%rsp), %eax
	movb	%al, 1328(%rsp)
	movq	224(%rsp), %rax
	movq	%rax, 1329(%rsp)
	movb	$1, 1337(%rsp)
	movl	180(%rsp), %eax
	movl	%eax, 1338(%rsp)
	movq	$0, 1342(%rsp)
	leaq	1560(%rsp), %r15
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$20, %edx
	movq	%r15, %rdi
	movq	192(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1328(%rsp), %rsi
	movl	$22, %edx
	movq	%r15, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$800, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1528(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	40(%rsp), %rax
	movq	%rax, 1592(%rsp)
	movq	32(%rsp), %rcx
	movq	%rcx, 1584(%rsp)
	movq	24(%rsp), %rdx
	movq	%rdx, 1576(%rsp)
	movq	8(%rsp), %rsi
	movq	16(%rsp), %rdi
	movq	%rdi, 1568(%rsp)
	movq	%rsi, 1560(%rsp)
	movl	1544(%rsp), %r8d
	movl	%r8d, 1616(%rsp)
	movq	1528(%rsp), %r9
	movq	1536(%rsp), %r10
	movq	%r10, 1608(%rsp)
	movq	%r9, 1600(%rsp)
	movq	184(%rsp), %r11
	movl	%r8d, 57(%r11)
	movq	%rax, 33(%r11)
	movq	%rcx, 25(%r11)
	movq	%rdx, 17(%r11)
	movq	%rdi, 9(%r11)
	movq	%rsi, 1(%r11)
	movq	%r10, 49(%r11)
	movq	%r9, 41(%r11)
	movb	$1, (%r11)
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
	movl	16(%rcx), %eax
	movl	%eax, 24(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	leaq	100(%rsp), %r14
	movq	8(%rdx), %r12
	bswapq	%r12
	movzbl	(%rdx), %eax
	movb	%al, 7(%rsp)
	xorl	%r13d, %r13d
	leaq	192(%rsp), %rbp
	.p2align	4
.LBB13_1:
	movl	24(%rsp), %eax
	movl	%eax, 168(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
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
	movl	16(%rcx), %edx
	movl	%edx, 96(%rsp)
	movq	(%rcx), %rdx
	movq	8(%rcx), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rdx, 80(%rsp)
	movl	16(%rax), %ecx
	movl	%ecx, 16(%r14)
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
	movzbl	7(%rsp), %edx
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
	movl	$20, %edx
	movq	%rbp, %rdi
	movq	64(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbp, %rdi
	leaq	34(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$40, %edx
	movq	%rbp, %rdi
	leaq	80(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	120(%rsp), %rdi
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	120(%rsp), %rax
	movq	128(%rsp), %rcx
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movl	136(%rsp), %eax
	movl	%eax, 24(%rsp)
	addq	$20, %r15
	cmpq	%r13, 72(%rsp)
	jne	.LBB13_1
	movl	24(%rsp), %eax
	movq	56(%rsp), %rdx
	movl	%eax, 16(%rdx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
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
	.ascii	"\000\022leanSPHINCS:160-v1"
	.size	.Lanon.cb197ab33080babb539ef87787977ec7.5, 20

	.type	.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0,@object
	.section	.rodata..Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0,"a",@progbits
.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0:
	.ascii	"\000\022leanXMSS:h32w4T160"
	.size	.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0, 20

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
