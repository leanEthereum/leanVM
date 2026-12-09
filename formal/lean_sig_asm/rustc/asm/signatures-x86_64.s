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
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$1160, %rsp
	.cfi_def_cfa_offset 25792
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rsi, 8(%rsp)
	movzwl	34(%rdi), %eax
	movw	%ax, 50(%rsp)
	movq	18(%rdi), %rax
	movq	26(%rdi), %rcx
	movq	%rcx, 42(%rsp)
	movq	%rax, 34(%rsp)
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	%rax, 16(%rsp)
	movq	%rcx, 24(%rsp)
	movzwl	16(%rdi), %eax
	movw	%ax, 32(%rsp)
	leaq	10130(%rsp), %r13
	xorl	%r14d, %r14d
	leaq	10112(%rsp), %r12
	movq	memcpy@GOTPCREL(%rip), %rbx
	.p2align	4
.LBB4_1:
	movzwl	34(%r15,%r14), %eax
	leaq	14688(%rsp), %rdx
	movw	%ax, 16(%rdx)
	movq	18(%r15,%r14), %rax
	movq	26(%r15,%r14), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	movzwl	52(%r15,%r14), %eax
	movw	%ax, 10128(%rsp)
	movq	36(%r15,%r14), %rax
	movq	44(%r15,%r14), %rcx
	movq	%rcx, 10120(%rsp)
	movq	%rax, 10112(%rsp)
	movzwl	70(%r15,%r14), %eax
	movw	%ax, 16(%r13)
	movq	54(%r15,%r14), %rax
	movq	62(%r15,%r14), %rcx
	movq	%rcx, 8(%r13)
	movq	%rax, (%r13)
	movzwl	88(%r15,%r14), %eax
	movw	%ax, 34(%r13)
	movq	72(%r15,%r14), %rax
	movq	80(%r15,%r14), %rcx
	movq	%rcx, 26(%r13)
	movq	%rax, 18(%r13)
	movzwl	106(%r15,%r14), %eax
	movw	%ax, 52(%r13)
	movq	90(%r15,%r14), %rax
	movq	98(%r15,%r14), %rcx
	movq	%rcx, 44(%r13)
	movq	%rax, 36(%r13)
	movzwl	124(%r15,%r14), %eax
	movw	%ax, 70(%r13)
	movq	108(%r15,%r14), %rax
	movq	116(%r15,%r14), %rcx
	movq	%rcx, 62(%r13)
	movq	%rax, 54(%r13)
	movzwl	142(%r15,%r14), %eax
	movw	%ax, 88(%r13)
	movq	126(%r15,%r14), %rax
	movq	134(%r15,%r14), %rcx
	movq	%rcx, 80(%r13)
	movq	%rax, 72(%r13)
	movzwl	160(%r15,%r14), %eax
	movw	%ax, 106(%r13)
	movq	144(%r15,%r14), %rax
	movq	152(%r15,%r14), %rcx
	movq	%rcx, 98(%r13)
	movq	%rax, 90(%r13)
	movzwl	178(%r15,%r14), %eax
	movw	%ax, 124(%r13)
	movq	162(%r15,%r14), %rax
	movq	170(%r15,%r14), %rcx
	movq	%rcx, 116(%r13)
	movq	%rax, 108(%r13)
	movzwl	196(%r15,%r14), %eax
	movw	%ax, 142(%r13)
	movq	180(%r15,%r14), %rax
	movq	188(%r15,%r14), %rcx
	movq	%rcx, 134(%r13)
	movq	%rax, 126(%r13)
	movzwl	214(%r15,%r14), %eax
	movw	%ax, 160(%r13)
	movq	198(%r15,%r14), %rax
	movq	206(%r15,%r14), %rcx
	movq	%rcx, 152(%r13)
	movq	%rax, 144(%r13)
	movl	$180, %edx
	leaq	14508(%rsp), %rbp
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	*%rbx
	movl	$198, %edx
	movq	%r12, %rdi
	movq	%rbp, %rsi
	callq	*%rbx
	leaq	(%rsp,%r14), %rdi
	addq	$3272, %rdi
	movl	$198, %edx
	movq	%r12, %rsi
	callq	*%rbx
	addq	$198, %r14
	cmpq	$5544, %r14
	jne	.LBB4_1
	leaq	352(%rsp), %rbx
	xorl	%r14d, %r14d
	movl	$324, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	5562(%r15), %eax
	movl	%eax, 64(%rsp)
	.p2align	4
.LBB4_3:
	movzwl	5582(%r15,%r14), %eax
	movw	%ax, 14524(%rsp,%r14)
	movq	5566(%r15,%r14), %rax
	movq	5574(%r15,%r14), %rcx
	movq	%rcx, 14516(%rsp,%r14)
	movq	%rax, 14508(%rsp,%r14)
	movq	5584(%r15,%r14), %rax
	movq	5592(%r15,%r14), %rcx
	movq	%rax, 14526(%rsp,%r14)
	movq	%rcx, 14534(%rsp,%r14)
	movzwl	5600(%r15,%r14), %eax
	movw	%ax, 14542(%rsp,%r14)
	movq	5602(%r15,%r14), %rax
	movq	5610(%r15,%r14), %rcx
	movq	%rax, 14544(%rsp,%r14)
	movq	%rcx, 14552(%rsp,%r14)
	movzwl	5618(%r15,%r14), %eax
	movw	%ax, 14560(%rsp,%r14)
	addq	$54, %r14
	cmpq	$1296, %r14
	jne	.LBB4_3
	leaq	10112(%rsp), %r12
	leaq	14508(%rsp), %rsi
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	memcpy@GOTPCREL(%rip), %r14
	callq	*%r14
	movzwl	6878(%r15), %eax
	movw	%ax, 224(%rsp)
	movq	6862(%r15), %rax
	movq	6870(%r15), %rcx
	movq	%rcx, 216(%rsp)
	movq	%rax, 208(%rsp)
	movzwl	6896(%r15), %eax
	movw	%ax, 242(%rsp)
	movq	6880(%r15), %rax
	movq	6888(%r15), %rcx
	movq	%rcx, 234(%rsp)
	movq	%rax, 226(%rsp)
	movzwl	6914(%r15), %eax
	movw	%ax, 260(%rsp)
	movq	6898(%r15), %rax
	movq	6906(%r15), %rcx
	movq	%rcx, 252(%rsp)
	movq	%rax, 244(%rsp)
	movq	6916(%r15), %rax
	movq	6924(%r15), %rcx
	movq	%rax, 262(%rsp)
	movq	%rcx, 270(%rsp)
	movzwl	6932(%r15), %eax
	movw	%ax, 278(%rsp)
	movq	6934(%r15), %rax
	movq	6942(%r15), %rcx
	movq	%rcx, 288(%rsp)
	movzwl	6950(%r15), %ecx
	movw	%cx, 296(%rsp)
	movq	%rax, 280(%rsp)
	movq	6952(%r15), %rax
	movq	6960(%r15), %rcx
	movq	%rax, 298(%rsp)
	movq	%rcx, 306(%rsp)
	movzwl	6968(%r15), %eax
	movw	%ax, 314(%rsp)
	movq	6970(%r15), %rax
	movq	6978(%r15), %rcx
	movq	%rax, 316(%rsp)
	movq	%rcx, 324(%rsp)
	movzwl	6986(%r15), %eax
	movw	%ax, 332(%rsp)
	movq	6988(%r15), %rax
	movq	6996(%r15), %rcx
	movq	%rax, 334(%rsp)
	movzwl	7004(%r15), %eax
	movw	%ax, 350(%rsp)
	movq	%rcx, 342(%rsp)
	leaq	1976(%rsp), %r13
	movl	$1296, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	24440(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%r14
	leaq	13208(%rsp), %r13
	movl	$1296, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	680(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%r14
	leaq	8816(%rsp), %rdi
	movl	$1296, %edx
	movq	%r12, %rsi
	callq	*%r14
	movl	7006(%r15), %ebp
	xorl	%eax, %eax
	.p2align	4
.LBB4_5:
	movzwl	7026(%r15,%rax), %ecx
	movw	%cx, 14524(%rsp,%rax)
	movq	7010(%r15,%rax), %rcx
	movq	7018(%r15,%rax), %rdx
	movq	%rdx, 14516(%rsp,%rax)
	movq	%rcx, 14508(%rsp,%rax)
	movq	7028(%r15,%rax), %rcx
	movq	7036(%r15,%rax), %rdx
	movq	%rcx, 14526(%rsp,%rax)
	movq	%rdx, 14534(%rsp,%rax)
	movzwl	7044(%r15,%rax), %ecx
	movw	%cx, 14542(%rsp,%rax)
	movq	7046(%r15,%rax), %rcx
	movq	7054(%r15,%rax), %rdx
	movq	%rcx, 14544(%rsp,%rax)
	movq	%rdx, 14552(%rsp,%rax)
	movzwl	7062(%r15,%rax), %ecx
	movw	%cx, 14560(%rsp,%rax)
	addq	$54, %rax
	cmpq	$1296, %rax
	jne	.LBB4_5
	leaq	10112(%rsp), %r12
	leaq	14508(%rsp), %rsi
	movl	$1296, %edx
	movq	%r12, %rdi
	callq	*%r14
	movzwl	8322(%r15), %eax
	movw	%ax, 16(%rbx)
	movq	8306(%r15), %rax
	movq	8314(%r15), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	movzwl	8340(%r15), %eax
	movw	%ax, 386(%rsp)
	movq	8324(%r15), %rax
	movq	8332(%r15), %rcx
	movq	%rcx, 378(%rsp)
	movq	%rax, 370(%rsp)
	movzwl	8358(%r15), %eax
	movw	%ax, 404(%rsp)
	movq	8342(%r15), %rax
	movq	8350(%r15), %rcx
	movq	%rcx, 396(%rsp)
	movq	%rax, 388(%rsp)
	movzwl	8376(%r15), %eax
	movw	%ax, 422(%rsp)
	movq	8360(%r15), %rax
	movq	8368(%r15), %rcx
	movq	%rcx, 414(%rsp)
	movq	%rax, 406(%rsp)
	movq	8378(%r15), %rax
	movq	8386(%r15), %rcx
	movq	%rax, 424(%rsp)
	movq	%rcx, 432(%rsp)
	movzwl	8394(%r15), %eax
	movw	%ax, 440(%rsp)
	movq	8396(%r15), %rax
	movq	8404(%r15), %rcx
	movq	%rax, 442(%rsp)
	movq	%rcx, 450(%rsp)
	movzwl	8412(%r15), %eax
	movw	%ax, 458(%rsp)
	movq	8414(%r15), %rax
	movq	8422(%r15), %rcx
	movq	%rax, 460(%rsp)
	movq	%rcx, 468(%rsp)
	movzwl	8430(%r15), %eax
	movw	%ax, 476(%rsp)
	movq	8432(%r15), %rax
	movq	8440(%r15), %rcx
	movq	%rax, 478(%rsp)
	movq	%rcx, 486(%rsp)
	movzwl	8448(%r15), %eax
	movw	%ax, 494(%rsp)
	leaq	1976(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	24440(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%r14
	leaq	13208(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	680(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%r14
	leaq	11912(%rsp), %rdi
	movl	$1296, %edx
	movq	%r12, %rsi
	callq	*%r14
	movl	8450(%r15), %r12d
	xorl	%eax, %eax
	.p2align	4
.LBB4_7:
	movzwl	8470(%r15,%rax), %ecx
	movw	%cx, 14524(%rsp,%rax)
	movq	8454(%r15,%rax), %rcx
	movq	8462(%r15,%rax), %rdx
	movq	%rdx, 14516(%rsp,%rax)
	movq	%rcx, 14508(%rsp,%rax)
	movq	8472(%r15,%rax), %rcx
	movq	8480(%r15,%rax), %rdx
	movq	%rcx, 14526(%rsp,%rax)
	movq	%rdx, 14534(%rsp,%rax)
	movzwl	8488(%r15,%rax), %ecx
	movw	%cx, 14542(%rsp,%rax)
	movq	8490(%r15,%rax), %rcx
	movq	8498(%r15,%rax), %rdx
	movq	%rcx, 14544(%rsp,%rax)
	movq	%rdx, 14552(%rsp,%rax)
	movzwl	8506(%r15,%rax), %ecx
	movw	%cx, 14560(%rsp,%rax)
	addq	$54, %rax
	cmpq	$1296, %rax
	jne	.LBB4_7
	leaq	10112(%rsp), %rbx
	leaq	14508(%rsp), %rsi
	movl	$1296, %edx
	movq	%rbx, %rdi
	callq	*%r14
	movzwl	9766(%r15), %eax
	movw	%ax, 512(%rsp)
	movq	9750(%r15), %rax
	movq	9758(%r15), %rcx
	movq	%rcx, 504(%rsp)
	movq	%rax, 496(%rsp)
	movzwl	9784(%r15), %eax
	movw	%ax, 530(%rsp)
	movq	9768(%r15), %rax
	movq	9776(%r15), %rcx
	movq	%rcx, 522(%rsp)
	movq	%rax, 514(%rsp)
	movzwl	9802(%r15), %eax
	movw	%ax, 548(%rsp)
	movq	9786(%r15), %rax
	movq	9794(%r15), %rcx
	movq	%rcx, 540(%rsp)
	movq	%rax, 532(%rsp)
	movq	9804(%r15), %rax
	movq	9812(%r15), %rcx
	movq	%rax, 550(%rsp)
	movq	%rcx, 558(%rsp)
	movzwl	9820(%r15), %eax
	movw	%ax, 566(%rsp)
	movq	9822(%r15), %rax
	movq	9830(%r15), %rcx
	movq	%rcx, 576(%rsp)
	movzwl	9838(%r15), %ecx
	movw	%cx, 584(%rsp)
	movq	%rax, 568(%rsp)
	movq	9840(%r15), %rax
	movq	9848(%r15), %rcx
	movq	%rax, 586(%rsp)
	movq	%rcx, 594(%rsp)
	movzwl	9856(%r15), %eax
	movw	%ax, 602(%rsp)
	movq	9858(%r15), %rax
	movq	9866(%r15), %rcx
	movq	%rax, 604(%rsp)
	movq	%rcx, 612(%rsp)
	movzwl	9874(%r15), %eax
	movw	%ax, 620(%rsp)
	movq	9876(%r15), %rax
	movq	9884(%r15), %rcx
	movq	%rax, 622(%rsp)
	movzwl	9892(%r15), %eax
	movw	%ax, 638(%rsp)
	movq	%rcx, 630(%rsp)
	movzwl	9910(%r15), %eax
	movw	%ax, 656(%rsp)
	movq	9894(%r15), %rax
	movq	9902(%r15), %rcx
	movq	%rcx, 648(%rsp)
	movq	%rax, 640(%rsp)
	bswapl	%ebp
	movl	%ebp, 56(%rsp)
	movl	64(%rsp), %r13d
	bswapl	%r13d
	movq	9912(%r15), %rax
	movq	9920(%r15), %rcx
	movq	%rax, 658(%rsp)
	movq	%rcx, 666(%rsp)
	movzwl	9928(%r15), %eax
	movw	%ax, 674(%rsp)
	bswapl	%r12d
	movl	%r12d, %ebp
	leaq	1976(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%r14
	leaq	24440(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	13208(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%r14
	leaq	680(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%r14
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rax, 24420(%rsp)
	movq	%rcx, 24428(%rsp)
	movzwl	16(%r15), %eax
	movw	%ax, 24436(%rsp)
	leaq	14508(%rsp), %rdi
	leaq	3272(%rsp), %rsi
	movl	$5544, %edx
	callq	*%r14
	leaq	20052(%rsp), %rdi
	leaq	8816(%rsp), %rsi
	movl	$1296, %edx
	callq	*%r14
	movl	%r13d, 21348(%rsp)
	leaq	21352(%rsp), %rdi
	leaq	11912(%rsp), %rsi
	movl	$1296, %edx
	callq	*%r14
	movl	56(%rsp), %eax
	movl	%eax, 22648(%rsp)
	leaq	22652(%rsp), %rdi
	movl	$1296, %edx
	movq	%rbx, %rsi
	callq	*%r14
	movl	%ebp, 23948(%rsp)
	leaq	23952(%rsp), %rdi
	leaq	208(%rsp), %rsi
	movl	$468, %edx
	callq	*%r14
	movzwl	16(%r15), %eax
	movw	%ax, 3288(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 3280(%rsp)
	movq	%rax, 3272(%rsp)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rax, 3290(%rsp)
	movq	%rcx, 3298(%rsp)
	movzwl	32(%rsp), %eax
	movw	%ax, 3306(%rsp)
	leaq	34(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 3308(%rsp)
	movq	%rcx, 3316(%rsp)
	movzwl	16(%rdx), %eax
	movw	%ax, 3324(%rsp)
	movabsq	$5788091310693689344, %rax
	movq	%rax, 3326(%rsp)
	movabsq	$3561848484582541640, %rax
	movq	%rax, 3334(%rsp)
	movabsq	$3543831727953164856, %rax
	movq	%rax, 3342(%rsp)
	movabsq	$3472663681671313968, %rax
	movq	%rax, 3350(%rsp)
	movabsq	$3554521219689903930, %rax
	movq	%rax, 3358(%rsp)
	movw	$12852, 3366(%rsp)
	movq	8(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 3368(%rsp)
	movq	%rcx, 3376(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 3384(%rsp)
	movq	24(%rdx), %rax
	movq	%rax, 3392(%rsp)
	movl	32(%rdx), %eax
	movl	%eax, 3400(%rsp)
	movq	%r14, %rax
	leaq	10112(%rsp), %r14
	leaq	3272(%rsp), %rsi
	movl	$132, %edx
	movq	%r14, %rdi
	callq	*%rax
	leaq	3272(%rsp), %rbx
	xorl	%r15d, %r15d
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$132, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	680(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	leaq	.Lanon.cb197ab33080babb539ef87787977ec7.6(%rip), %rsi
	movl	$1, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1976(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movl	1976(%rsp), %eax
	movl	1979(%rsp), %ecx
	movl	%ecx, 715(%rsp)
	movl	%eax, 712(%rsp)
	.p2align	4
.LBB4_9:
	movq	%rbx, 8(%rsp)
	movq	%r15, %rax
	shrq	$3, %rax
	leaq	2(%r15), %rsi
	movq	%rsi, %r12
	shrq	$3, %r12
	leaq	4(%r15), %rdx
	movq	%rdx, %r14
	shrq	$3, %r14
	leaq	6(%r15), %r10
	movq	%r10, %r11
	shrq	$3, %r11
	leaq	8(%r15), %r9
	shrq	$3, %r9
	leaq	9(%r15), %rdi
	movq	%rdi, %r8
	shrq	$3, %r8
	movzbl	680(%rsp,%rax), %ebp
	movl	%r15d, %r13d
	andb	$6, %r13b
	movl	%r13d, %eax
	xorb	$7, %al
	movl	%ebp, %ebx
	movl	%eax, %ecx
	shrb	%cl, %bl
	addb	%bl, %bl
	andb	$2, %bl
	xorb	$6, %r13b
	movzbl	%r13b, %ecx
	btl	%ecx, %ebp
	setb	%bpl
	movzbl	680(%rsp,%r12), %r12d
	andb	$6, %sil
	xorb	$7, %sil
	movl	%esi, %ecx
	shrb	%cl, %r12b
	orb	%bl, %bpl
	shlb	$2, %bpl
	addb	%r12b, %r12b
	andb	$2, %r12b
	orb	%bpl, %r12b
	leaq	3(%r15), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	notb	%cl
	movzbl	680(%rsp,%rsi), %esi
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %esi
	setb	%sil
	orb	%r12b, %sil
	shlb	$2, %sil
	movzbl	680(%rsp,%r14), %ebx
	andb	$6, %dl
	xorb	$7, %dl
	movl	%edx, %ecx
	shrb	%cl, %bl
	addb	%bl, %bl
	andb	$2, %bl
	orb	%sil, %bl
	leaq	5(%r15), %rcx
	movq	%rcx, %rdx
	shrq	$3, %rdx
	notb	%cl
	movzbl	680(%rsp,%rdx), %edx
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %edx
	setb	%cl
	orb	%bl, %cl
	movq	8(%rsp), %rbx
	addb	%cl, %cl
	andb	$6, %r10b
	xorb	$7, %r10b
	movzbl	680(%rsp,%r11), %edx
	movzbl	%r10b, %esi
	btl	%esi, %edx
	setb	%dl
	orb	%cl, %dl
	movzbl	%dl, %edx
	leaq	7(%r15), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	movzbl	680(%rsp,%rsi), %esi
	notb	%cl
	andb	$6, %cl
	shrq	%cl, %rsi
	andl	$1, %esi
	addl	%esi, %esi
	leal	(%rsi,%rdx,4), %ecx
	movzbl	680(%rsp,%r9), %edx
	movzbl	%al, %eax
	xorl	%esi, %esi
	btl	%eax, %edx
	setb	%sil
	orl	%ecx, %esi
	movzbl	680(%rsp,%r8), %eax
	notb	%dil
	movzbl	%dil, %ecx
	andl	$6, %ecx
	xorl	%edx, %edx
	btl	%ecx, %eax
	setb	%dl
	leaq	(%rdx,%rsi,2), %rax
	movq	%rax, (%rbx)
	addq	$10, %r15
	addq	$8, %rbx
	cmpq	$280, %r15
	jne	.LBB4_9
	leaq	10120(%rsp), %rdi
	movzbl	716(%rsp), %edx
	movzbl	717(%rsp), %eax
	movzbl	718(%rsp), %r14d
	movzbl	715(%rsp), %ecx
	shll	$16, %ecx
	shll	$8, %edx
	orl	%ecx, %edx
	orl	%eax, %edx
	shll	$8, %edx
	movq	%rdx, 136(%rsp)
	movl	%edx, %ebx
	andl	$67108608, %ebx
	leaq	(%rbx,%r14), %rax
	movq	%rax, 10112(%rsp)
	leaq	3272(%rsp), %r15
	movl	$224, %edx
	movq	%r15, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbx, 144(%rsp)
	shrl	$8, %ebx
	movq	%rbx, 160(%rsp)
	movq	%rbx, %r12
	bswapq	%r12
	movq	%r14, 152(%rsp)
	movl	%r14d, %ebp
	shll	$24, %ebp
	xorl	%r13d, %r13d
	movq	memset@GOTPCREL(%rip), %rcx
	leaq	16(%rsp), %rbx
	movq	memcpy@GOTPCREL(%rip), %r14
	movq	%r12, 168(%rsp)
	movl	%ebp, 132(%rsp)
.LBB4_11:
	movq	10120(%rsp,%r13,8), %rdx
	imulq	$198, %r13, %rax
	leaq	(%rsp,%rax), %rsi
	addq	$14508, %rsi
	movq	%rsi, 184(%rsp)
	addq	%rsp, %rax
	addq	$14688, %rax
	movq	%rax, 8(%rsp)
	movl	%r13d, %eax
	shll	$10, %eax
	movq	%rdx, 192(%rsp)
	orl	%edx, %eax
	bswapl	%eax
	movb	$0, 680(%rsp)
	movq	%r12, 681(%rsp)
	movb	$3, 689(%rsp)
	movl	%ebp, 690(%rsp)
	movl	$0, 694(%rsp)
	movl	%eax, 698(%rsp)
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*%rcx
	movl	$18, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%r15, %rdi
	leaq	680(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$18, %edx
	movq	%r15, %rdi
	movq	8(%rsp), %rsi
	leaq	3472(%rsp), %rbx
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	8816(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%r9d, %r9d
	movq	%r13, 176(%rsp)
	.p2align	4
.LBB4_12:
	leaq	(%r9,%r9,8), %rax
	movq	184(%rsp), %rcx
	leaq	(%rcx,%rax,2), %rax
	movzwl	8832(%rsp), %ecx
	movw	%cx, 24456(%rsp)
	movq	8816(%rsp), %rcx
	movq	8824(%rsp), %rdx
	movq	%rdx, 24448(%rsp)
	movq	192(%rsp), %r8
	btq	%r9, %r8
	movq	%rax, %rdx
	leaq	24440(%rsp), %rsi
	cmovaeq	%rsi, %rdx
	cmovbq	%rsi, %rax
	movq	%rcx, 24440(%rsp)
	movzwl	16(%rdx), %ecx
	movw	%cx, 13224(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 13216(%rsp)
	movq	%rcx, 13208(%rsp)
	movzwl	16(%rax), %ecx
	leaq	13226(%rsp), %rdi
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
	movq	%r9, 200(%rsp)
	subb	%r9b, %cl
	movl	%r13d, %edx
	shll	%cl, %edx
	orl	%esi, %edx
	bswapl	%eax
	bswapl	%edx
	movb	$0, 11912(%rsp)
	movq	%r12, 11913(%rsp)
	movb	$3, 11921(%rsp)
	movl	%ebp, 11922(%rsp)
	movl	%eax, 11926(%rsp)
	movl	%edx, 11930(%rsp)
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movzwl	32(%rsp), %eax
	movw	%ax, 16(%rbx)
	movq	3608(%rsp), %r13
	addq	$18, %r13
	movq	%r13, 3608(%rsp)
	cmpq	$136, %r13
	jne	.LBB4_14
	movq	3472(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	3480(%rsp), %rcx
	movq	3488(%rsp), %rdx
	movq	3496(%rsp), %rsi
	movq	3504(%rsp), %rdi
	movq	3512(%rsp), %r8
	movq	3520(%rsp), %r9
	movq	3528(%rsp), %r10
	movq	3536(%rsp), %r11
	movq	3544(%rsp), %rbx
	movq	3552(%rsp), %r12
	movq	3560(%rsp), %r13
	movq	3568(%rsp), %rbp
	movq	3576(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	3584(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	3592(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	3600(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 3272(%rsp)
	xorq	%rcx, 3280(%rsp)
	xorq	%rdx, 3288(%rsp)
	xorq	%rsi, 3296(%rsp)
	xorq	%rdi, 3304(%rsp)
	xorq	%r8, 3312(%rsp)
	xorq	%r9, 3320(%rsp)
	xorq	%r10, 3328(%rsp)
	xorq	%r11, 3336(%rsp)
	xorq	%rbx, 3344(%rsp)
	xorq	%r12, 3352(%rsp)
	xorq	%r13, 3360(%rsp)
	xorq	%rbp, 3368(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 3376(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 3384(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 3392(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 3400(%rsp)
	movq	%r15, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3608(%rsp)
	xorl	%r13d, %r13d
.LBB4_14:
	movl	$22, %ebx
	leaq	11912(%rsp), %rbp
	jmp	.LBB4_15
	.p2align	4
.LBB4_19:
	subq	%r12, %rbx
	addq	%r12, %rbp
	testq	%rbx, %rbx
	je	.LBB4_20
.LBB4_15:
	movl	$136, %r12d
	subq	%r13, %r12
	cmpq	%r12, %rbx
	cmovbq	%rbx, %r12
	leaq	(%r12,%r13), %rsi
	cmpq	%r13, %rsi
	jb	.LBB4_53
	cmpq	$137, %rsi
	jae	.LBB4_53
	leaq	3472(%rsp), %rax
	addq	%rax, %r13
	movq	%r13, %rdi
	movq	%rbp, %rsi
	movq	%r12, %rdx
	callq	*%r14
	movq	3608(%rsp), %r13
	addq	%r12, %r13
	movq	%r13, 3608(%rsp)
	cmpq	$136, %r13
	jne	.LBB4_19
	movq	3472(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	3480(%rsp), %rcx
	movq	3488(%rsp), %rdx
	movq	3496(%rsp), %rsi
	movq	3504(%rsp), %rdi
	movq	3512(%rsp), %r8
	movq	3520(%rsp), %r9
	movq	3528(%rsp), %r10
	movq	3536(%rsp), %r11
	movq	3544(%rsp), %r13
	movq	3552(%rsp), %r14
	movq	3560(%rsp), %r15
	movq	3568(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	3576(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	3584(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	3592(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	3600(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 3272(%rsp)
	xorq	%rcx, 3280(%rsp)
	xorq	%rdx, 3288(%rsp)
	xorq	%rsi, 3296(%rsp)
	xorq	%rdi, 3304(%rsp)
	xorq	%r8, 3312(%rsp)
	xorq	%r9, 3320(%rsp)
	xorq	%r10, 3328(%rsp)
	xorq	%r11, 3336(%rsp)
	xorq	%r13, 3344(%rsp)
	xorq	%r14, 3352(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r14
	xorq	%r15, 3360(%rsp)
	leaq	3272(%rsp), %r15
	movq	8(%rsp), %rax
	xorq	%rax, 3368(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 3376(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 3384(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 3392(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 3400(%rsp)
	movq	%r15, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3608(%rsp)
	xorl	%r13d, %r13d
	jmp	.LBB4_19
	.p2align	4
.LBB4_20:
	movl	$36, %ebx
	leaq	13208(%rsp), %rbp
	jmp	.LBB4_21
	.p2align	4
.LBB4_25:
	subq	%r12, %rbx
	addq	%r12, %rbp
	testq	%rbx, %rbx
	je	.LBB4_26
.LBB4_21:
	movl	$136, %r12d
	subq	%r13, %r12
	cmpq	%r12, %rbx
	cmovbq	%rbx, %r12
	leaq	(%r12,%r13), %rsi
	cmpq	%r13, %rsi
	jb	.LBB4_53
	cmpq	$137, %rsi
	jae	.LBB4_53
	leaq	3472(%rsp), %rax
	addq	%rax, %r13
	movq	%r13, %rdi
	movq	%rbp, %rsi
	movq	%r12, %rdx
	callq	*%r14
	movq	3608(%rsp), %r13
	addq	%r12, %r13
	movq	%r13, 3608(%rsp)
	cmpq	$136, %r13
	jne	.LBB4_25
	movq	3472(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	3480(%rsp), %rcx
	movq	3488(%rsp), %rdx
	movq	3496(%rsp), %rsi
	movq	3504(%rsp), %rdi
	movq	3512(%rsp), %r8
	movq	3520(%rsp), %r9
	movq	3528(%rsp), %r10
	movq	3536(%rsp), %r11
	movq	3544(%rsp), %r14
	movq	3552(%rsp), %r15
	movq	3560(%rsp), %r13
	movq	3568(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	3576(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	3584(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	3592(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	3600(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	64(%rsp), %rax
	xorq	%rax, 3272(%rsp)
	xorq	%rcx, 3280(%rsp)
	xorq	%rdx, 3288(%rsp)
	xorq	%rsi, 3296(%rsp)
	xorq	%rdi, 3304(%rsp)
	xorq	%r8, 3312(%rsp)
	xorq	%r9, 3320(%rsp)
	xorq	%r10, 3328(%rsp)
	xorq	%r11, 3336(%rsp)
	xorq	%r14, 3344(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r14
	xorq	%r15, 3352(%rsp)
	leaq	3272(%rsp), %r15
	xorq	%r13, 3360(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 3368(%rsp)
	movq	56(%rsp), %rax
	xorq	%rax, 3376(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 3384(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 3392(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 3400(%rsp)
	movq	%r15, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3608(%rsp)
	xorl	%r13d, %r13d
	jmp	.LBB4_25
	.p2align	4
.LBB4_26:
	movl	$200, %edx
	leaq	680(%rsp), %r12
	movq	%r12, %rdi
	movq	%r15, %rsi
	callq	*%r14
	cmpq	$137, %r13
	jae	.LBB4_54
	movl	$136, %edx
	leaq	1976(%rsp), %rbx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %rax
	callq	*%rax
	movq	%rbx, %rdi
	leaq	3472(%rsp), %rbx
	movq	%rbx, %rsi
	movq	%r13, %rdx
	callq	*%r14
	xorb	$1, 1976(%rsp,%r13)
	xorb	$-128, 2111(%rsp)
	movq	1976(%rsp), %rax
	xorq	%rax, 680(%rsp)
	movq	1984(%rsp), %rax
	xorq	%rax, 688(%rsp)
	movq	1992(%rsp), %rax
	xorq	%rax, 696(%rsp)
	movq	2000(%rsp), %rax
	xorq	%rax, 704(%rsp)
	movq	2008(%rsp), %rax
	xorq	%rax, 712(%rsp)
	movq	2016(%rsp), %rax
	xorq	%rax, 720(%rsp)
	movq	2024(%rsp), %rax
	xorq	%rax, 728(%rsp)
	movq	2032(%rsp), %rax
	xorq	%rax, 736(%rsp)
	movq	2040(%rsp), %rax
	xorq	%rax, 744(%rsp)
	movq	2048(%rsp), %rax
	xorq	%rax, 752(%rsp)
	movq	2056(%rsp), %rax
	xorq	%rax, 760(%rsp)
	movq	2064(%rsp), %rax
	xorq	%rax, 768(%rsp)
	movq	2072(%rsp), %rax
	xorq	%rax, 776(%rsp)
	movq	2080(%rsp), %rax
	xorq	%rax, 784(%rsp)
	movq	2088(%rsp), %rax
	xorq	%rax, 792(%rsp)
	movq	2096(%rsp), %rax
	xorq	%rax, 800(%rsp)
	movq	2104(%rsp), %rax
	xorq	%rax, 808(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	696(%rsp), %rax
	movq	%rax, 1992(%rsp)
	movq	680(%rsp), %rcx
	movq	688(%rsp), %rdx
	movq	%rdx, 1984(%rsp)
	movq	%rcx, 1976(%rsp)
	movq	200(%rsp), %r9
	incq	%r9
	movq	%rcx, 8816(%rsp)
	movq	%rdx, 8824(%rsp)
	movw	%ax, 8832(%rsp)
	cmpq	$10, %r9
	movq	168(%rsp), %r12
	movl	132(%rsp), %ebp
	movq	176(%rsp), %r13
	jne	.LBB4_12
	movzwl	8832(%rsp), %eax
	movw	%ax, 3288(%rsp)
	movq	8816(%rsp), %rcx
	movq	8824(%rsp), %rdx
	movq	%rdx, 3280(%rsp)
	leaq	(%r13,%r13,8), %rsi
	movq	%rcx, 11408(%rsp,%rsi,2)
	movw	%ax, 11424(%rsp,%rsi,2)
	movq	%rdx, 11416(%rsp,%rsi,2)
	incq	%r13
	cmpq	$28, %r13
	movq	memset@GOTPCREL(%rip), %rcx
	leaq	16(%rsp), %rbx
	jne	.LBB4_11
	movb	$0, 680(%rsp)
	movq	%r12, 681(%rsp)
	movb	$4, 689(%rsp)
	movl	%ebp, 690(%rsp)
	movq	$0, 694(%rsp)
	leaq	3272(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	16(%rsp), %rbx
	movl	$18, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	680(%rsp), %rsi
	movl	$22, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	11408(%rsp), %rsi
	movl	$504, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	72(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	$0, 680(%rsp)
	movq	160(%rsp), %r12
	movq	%r12, 688(%rsp)
	movq	152(%rsp), %rax
	movl	%eax, 696(%rsp)
	movl	21348(%rsp), %r8d
	leaq	3272(%rsp), %rdi
	leaq	680(%rsp), %rdx
	movq	%rbx, %rsi
	movq	%r15, %rcx
	leaq	20052(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 3272(%rsp)
	jne	.LBB4_51
	leaq	3345(%rsp), %r15
	movzwl	16(%r15), %eax
	movw	%ax, 1992(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1984(%rsp)
	movq	%rax, 1976(%rsp)
	leaq	3272(%rsp), %rdi
	leaq	16(%rsp), %rbx
	leaq	680(%rsp), %r14
	leaq	1976(%rsp), %rcx
	movl	$8, %r9d
	movq	%rbx, %rsi
	leaq	23952(%rsp), %r8
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	3288(%rsp), %eax
	movw	%ax, 88(%rsp)
	movq	3272(%rsp), %rax
	movq	3280(%rsp), %rcx
	movq	%rcx, 80(%rsp)
	movq	%rax, 72(%rsp)
	movq	144(%rsp), %rcx
	shrl	$16, %ecx
	movzbl	%r12b, %eax
	movq	$1, 680(%rsp)
	movq	%rcx, 688(%rsp)
	movl	%eax, 696(%rsp)
	movl	22648(%rsp), %r8d
	leaq	3272(%rsp), %rdi
	leaq	72(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	21352(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 3272(%rsp)
	jne	.LBB4_51
	movzwl	16(%r15), %eax
	movw	%ax, 1992(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1984(%rsp)
	movq	%rax, 1976(%rsp)
	leaq	24096(%rsp), %r8
	leaq	3272(%rsp), %rdi
	leaq	16(%rsp), %rbx
	leaq	680(%rsp), %r14
	leaq	1976(%rsp), %rcx
	movl	$8, %r9d
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	3288(%rsp), %eax
	movw	%ax, 88(%rsp)
	movq	3272(%rsp), %rax
	movq	3280(%rsp), %rcx
	movq	%rcx, 80(%rsp)
	movq	%rax, 72(%rsp)
	movq	136(%rsp), %rax
	shrl	$16, %eax
	andl	$1023, %eax
	movq	$2, 680(%rsp)
	movq	$0, 688(%rsp)
	movl	%eax, 696(%rsp)
	movl	23948(%rsp), %r8d
	leaq	3272(%rsp), %rdi
	leaq	72(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	22652(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 3272(%rsp)
	jne	.LBB4_51
	movzwl	16(%r15), %eax
	movw	%ax, 1992(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1984(%rsp)
	movq	%rax, 1976(%rsp)
	leaq	24240(%rsp), %r8
	leaq	3272(%rsp), %rdi
	leaq	16(%rsp), %rsi
	leaq	680(%rsp), %rdx
	leaq	1976(%rsp), %rcx
	movl	$10, %r9d
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	3288(%rsp), %eax
	movw	%ax, 88(%rsp)
	movq	3272(%rsp), %rax
	movq	3280(%rsp), %rcx
	movq	%rcx, 80(%rsp)
	movq	%rax, 72(%rsp)
	cmpb	34(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	73(%rsp), %eax
	cmpb	35(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	74(%rsp), %eax
	cmpb	36(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	75(%rsp), %eax
	cmpb	37(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	76(%rsp), %eax
	cmpb	38(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	77(%rsp), %eax
	cmpb	39(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	78(%rsp), %eax
	cmpb	40(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	79(%rsp), %eax
	cmpb	41(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	80(%rsp), %eax
	cmpb	42(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	81(%rsp), %eax
	cmpb	43(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	82(%rsp), %eax
	cmpb	44(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	83(%rsp), %eax
	cmpb	45(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	84(%rsp), %eax
	cmpb	46(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	85(%rsp), %eax
	cmpb	47(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	86(%rsp), %eax
	cmpb	48(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	87(%rsp), %eax
	cmpb	49(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	88(%rsp), %eax
	cmpb	50(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	89(%rsp), %eax
	cmpb	51(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB4_52
.LBB4_53:
	movq	%r13, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_54:
	xorl	%edi, %edi
	movq	%r13, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_51:
	xorl	%eax, %eax
.LBB4_52:
	addq	$25736, %rsp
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
	subq	$1048, %rsp
	.cfi_def_cfa_offset 5200
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r13
	movq	%rsi, 8(%rsp)
	movq	%rdi, %r12
	leaq	74(%rsp), %rbp
	movzwl	34(%rdi), %eax
	movw	%ax, 90(%rsp)
	movq	18(%rdi), %rax
	movq	26(%rdi), %rcx
	movq	%rcx, 82(%rsp)
	movq	%rax, 74(%rsp)
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	%rax, 56(%rsp)
	movq	%rcx, 64(%rsp)
	movzwl	16(%rdi), %eax
	movw	%ax, 72(%rsp)
	movl	(%rdx), %eax
	movl	%eax, %r14d
	movl	%eax, %r15d
	addq	$22, %rdx
	movl	$76, %ecx
	.p2align	4
.LBB5_1:
	movq	%rdx, %rax
	movzwl	16(%rdx), %edx
	movw	%dx, 1892(%rsp,%rcx)
	movq	(%rax), %rdx
	movq	8(%rax), %rsi
	movq	%rsi, 1884(%rsp,%rcx)
	movq	%rdx, 1876(%rsp,%rcx)
	movzwl	34(%rax), %edx
	movw	%dx, 1910(%rsp,%rcx)
	movq	18(%rax), %rdx
	movq	26(%rax), %rsi
	movq	%rsi, 1902(%rsp,%rcx)
	movq	%rdx, 1894(%rsp,%rcx)
	movzwl	52(%rax), %edx
	movw	%dx, 1928(%rsp,%rcx)
	movq	36(%rax), %rdx
	movq	44(%rax), %rsi
	movq	%rsi, 1920(%rsp,%rcx)
	movq	%rdx, 1912(%rsp,%rcx)
	leaq	72(%rax), %rdx
	movq	54(%rax), %rsi
	movq	62(%rax), %rdi
	movq	%rsi, 1930(%rsp,%rcx)
	movq	%rdi, 1938(%rsp,%rcx)
	movzwl	70(%rax), %esi
	movw	%si, 1946(%rsp,%rcx)
	addq	$72, %rcx
	cmpq	$1372, %rcx
	jne	.LBB5_1
	movzwl	16(%rdx), %ecx
	movw	%cx, 368(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 360(%rsp)
	movq	%rcx, 352(%rsp)
	movzwl	106(%rax), %ecx
	movw	%cx, 386(%rsp)
	movq	90(%rax), %rcx
	movq	98(%rax), %rdx
	movq	%rdx, 378(%rsp)
	movq	%rcx, 370(%rsp)
	movzwl	124(%rax), %ecx
	movw	%cx, 404(%rsp)
	movq	108(%rax), %rcx
	movq	116(%rax), %rdx
	movq	%rdx, 396(%rsp)
	movq	%rcx, 388(%rsp)
	movq	126(%rax), %rcx
	movq	134(%rax), %rdx
	movq	%rcx, 406(%rsp)
	movq	%rdx, 414(%rsp)
	movzwl	142(%rax), %ecx
	movw	%cx, 422(%rsp)
	movq	144(%rax), %rcx
	movq	152(%rax), %rdx
	movq	%rdx, 432(%rsp)
	movzwl	160(%rax), %edx
	movw	%dx, 440(%rsp)
	movq	%rcx, 424(%rsp)
	movq	162(%rax), %rcx
	movq	170(%rax), %rdx
	movq	%rcx, 442(%rsp)
	movq	%rdx, 450(%rsp)
	movzwl	178(%rax), %ecx
	movw	%cx, 458(%rsp)
	movq	180(%rax), %rcx
	movq	188(%rax), %rdx
	movq	%rcx, 460(%rsp)
	movq	%rdx, 468(%rsp)
	movzwl	196(%rax), %ecx
	movw	%cx, 476(%rsp)
	movq	198(%rax), %rcx
	movq	206(%rax), %rdx
	movq	%rcx, 478(%rsp)
	movzwl	214(%rax), %ecx
	movw	%cx, 494(%rsp)
	movq	%rdx, 486(%rsp)
	movzwl	232(%rax), %ecx
	movw	%cx, 512(%rsp)
	movq	216(%rax), %rcx
	movq	224(%rax), %rdx
	movq	%rdx, 504(%rsp)
	movq	%rcx, 496(%rsp)
	movq	234(%rax), %rcx
	movq	242(%rax), %rdx
	movq	%rcx, 514(%rsp)
	movq	%rdx, 522(%rsp)
	movzwl	250(%rax), %ecx
	movw	%cx, 530(%rsp)
	movq	252(%rax), %rcx
	movq	260(%rax), %rdx
	movq	%rcx, 532(%rsp)
	movq	%rdx, 540(%rsp)
	movzwl	268(%rax), %ecx
	movw	%cx, 548(%rsp)
	movq	270(%rax), %rcx
	movq	278(%rax), %rdx
	movq	%rcx, 550(%rsp)
	movq	%rdx, 558(%rsp)
	movzwl	286(%rax), %ecx
	movw	%cx, 566(%rsp)
	movq	288(%rax), %rcx
	movq	296(%rax), %rdx
	movq	%rcx, 568(%rsp)
	movq	%rdx, 576(%rsp)
	movzwl	304(%rax), %ecx
	movw	%cx, 584(%rsp)
	movq	306(%rax), %rcx
	movq	314(%rax), %rdx
	movq	%rcx, 586(%rsp)
	movzwl	322(%rax), %ecx
	movw	%cx, 602(%rsp)
	movq	%rdx, 594(%rsp)
	movzwl	340(%rax), %ecx
	movw	%cx, 620(%rsp)
	movq	324(%rax), %rcx
	movq	332(%rax), %rdx
	movq	%rdx, 612(%rsp)
	movq	%rcx, 604(%rsp)
	movq	342(%rax), %rcx
	movq	350(%rax), %rdx
	movq	%rcx, 622(%rsp)
	movq	%rdx, 630(%rsp)
	movzwl	358(%rax), %ecx
	movw	%cx, 638(%rsp)
	movq	360(%rax), %rcx
	movq	368(%rax), %rdx
	movq	%rcx, 640(%rsp)
	movq	%rdx, 648(%rsp)
	movzwl	376(%rax), %ecx
	movw	%cx, 656(%rsp)
	movq	378(%rax), %rcx
	movq	386(%rax), %rdx
	movq	%rcx, 658(%rsp)
	movq	%rdx, 666(%rsp)
	movzwl	394(%rax), %ecx
	movw	%cx, 674(%rsp)
	movq	396(%rax), %rcx
	movq	404(%rax), %rdx
	movq	%rcx, 676(%rsp)
	movq	%rdx, 684(%rsp)
	movzwl	412(%rax), %ecx
	movw	%cx, 692(%rsp)
	movq	414(%rax), %rcx
	movq	422(%rax), %rdx
	movq	%rcx, 694(%rsp)
	movzwl	430(%rax), %ecx
	movw	%cx, 710(%rsp)
	movq	%rdx, 702(%rsp)
	movzwl	448(%rax), %ecx
	movw	%cx, 728(%rsp)
	movq	432(%rax), %rcx
	movq	440(%rax), %rdx
	movq	%rdx, 720(%rsp)
	movq	%rcx, 712(%rsp)
	movq	450(%rax), %rcx
	movq	458(%rax), %rdx
	movq	%rcx, 730(%rsp)
	movq	%rdx, 738(%rsp)
	movzwl	466(%rax), %ecx
	movw	%cx, 746(%rsp)
	movq	468(%rax), %rcx
	movq	476(%rax), %rdx
	movq	%rcx, 748(%rsp)
	movq	%rdx, 756(%rsp)
	movzwl	484(%rax), %ecx
	movw	%cx, 764(%rsp)
	movq	486(%rax), %rcx
	movq	494(%rax), %rdx
	movq	%rcx, 766(%rsp)
	movq	%rdx, 774(%rsp)
	movzwl	502(%rax), %ecx
	movw	%cx, 782(%rsp)
	movq	504(%rax), %rcx
	movq	512(%rax), %rdx
	movq	%rcx, 784(%rsp)
	movq	%rdx, 792(%rsp)
	movzwl	520(%rax), %ecx
	movw	%cx, 800(%rsp)
	movq	522(%rax), %rcx
	movq	530(%rax), %rdx
	movq	%rcx, 802(%rsp)
	movzwl	538(%rax), %ecx
	movw	%cx, 818(%rsp)
	movq	%rdx, 810(%rsp)
	movzwl	556(%rax), %ecx
	movw	%cx, 836(%rsp)
	movq	540(%rax), %rcx
	movq	548(%rax), %rdx
	movq	%rdx, 828(%rsp)
	movq	%rcx, 820(%rsp)
	movq	558(%rax), %rcx
	movq	566(%rax), %rdx
	movq	%rcx, 838(%rsp)
	movq	%rdx, 846(%rsp)
	movzwl	574(%rax), %ecx
	movw	%cx, 854(%rsp)
	movq	576(%rax), %rcx
	movq	584(%rax), %rdx
	movq	%rcx, 856(%rsp)
	movq	%rdx, 864(%rsp)
	movzwl	592(%rax), %ecx
	movw	%cx, 872(%rsp)
	movq	594(%rax), %rcx
	movq	602(%rax), %rdx
	movq	%rcx, 874(%rsp)
	movq	%rdx, 882(%rsp)
	movzwl	610(%rax), %ecx
	movw	%cx, 890(%rsp)
	movq	612(%rax), %rcx
	movq	620(%rax), %rdx
	movq	%rcx, 892(%rsp)
	movq	%rdx, 900(%rsp)
	movzwl	628(%rax), %ecx
	movw	%cx, 908(%rsp)
	movq	630(%rax), %rcx
	movq	638(%rax), %rdx
	movq	%rcx, 910(%rsp)
	movzwl	646(%rax), %eax
	movw	%ax, 926(%rsp)
	movq	%rdx, 918(%rsp)
	movl	%r14d, 5120(%rsp)
	movzwl	20(%r13), %eax
	movw	%ax, 5140(%rsp)
	movq	4(%r13), %rax
	movq	12(%r13), %rcx
	movq	%rax, 5124(%rsp)
	movq	%rcx, 5132(%rsp)
	leaq	3824(%rsp), %rdi
	leaq	1952(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %rbx
	movl	$1296, %edx
	callq	*%rbx
	leaq	3248(%rsp), %rdi
	leaq	352(%rsp), %rsi
	movl	$576, %edx
	callq	*%rbx
	movzwl	20(%r13), %eax
	movw	%ax, 368(%rsp)
	movq	4(%r13), %rax
	movq	12(%r13), %rcx
	movq	%rcx, 360(%rsp)
	movq	%rax, 352(%rsp)
	leaq	18(%r12), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 370(%rsp)
	movq	%rcx, 378(%rsp)
	movzwl	16(%rdx), %eax
	movw	%ax, 386(%rsp)
	movzwl	16(%r12), %eax
	movw	%ax, 404(%rsp)
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rbx, %r8
	movq	%rcx, 396(%rsp)
	movq	%rax, 388(%rsp)
	movabsq	$3618490793326162483, %rax
	movq	%rax, 422(%rsp)
	movabsq	$7510377113547592531, %rax
	movq	%rax, 414(%rsp)
	movabsq	$5573325903463455232, %rax
	movq	%rax, 406(%rsp)
	movl	$926167380, 430(%rsp)
	movq	8(%rsp), %rcx
	movl	32(%rcx), %eax
	movl	%eax, 466(%rsp)
	movq	24(%rcx), %rax
	movq	%rax, 458(%rsp)
	movq	16(%rcx), %rax
	movq	%rax, 450(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 442(%rsp)
	movq	%rax, 434(%rsp)
	bswapl	%r14d
	leaq	1952(%rsp), %rbx
	leaq	352(%rsp), %rsi
	movl	$118, %edx
	movq	%rbx, %rdi
	callq	*%r8
	movl	%r14d, 92(%rsp)
	movl	%r14d, 2070(%rsp)
	leaq	1648(%rsp), %rdi
	movl	$122, %edx
	movq	%rbx, %rsi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	movq	1648(%rsp), %rbx
	movq	1656(%rsp), %r9
	movl	1664(%rsp), %esi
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
	jne	.LBB5_25
	movl	%eax, 160(%rsp)
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB5_4:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	1648(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 1880(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 1881(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$72, %rsi
	jne	.LBB5_4
	leaq	552(%rsp), %r13
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %r12
	movq	%r15, 336(%rsp)
	jmp	.LBB5_7
	.p2align	4
.LBB5_6:
	movzwl	112(%rsp), %eax
	movw	%ax, 368(%rsp)
	movq	96(%rsp), %rcx
	movq	104(%rsp), %rdx
	movq	%rdx, 360(%rsp)
	movq	344(%rsp), %rsi
	movq	%rcx, 1952(%rsp,%rsi,2)
	movw	%ax, 1968(%rsp,%rsi,2)
	movq	%rdx, 1960(%rsp,%rsi,2)
	movq	168(%rsp), %rax
	incq	%rax
	cmpq	$72, %rax
	je	.LBB5_28
.LBB5_7:
	movzbl	1880(%rsp,%rax), %ebx
	movq	%rax, 168(%rsp)
	leaq	(%rax,%rax,8), %rdx
	leaq	3824(%rsp), %rcx
	movzwl	16(%rcx,%rdx,2), %eax
	movw	%ax, 112(%rsp)
	movq	(%rcx,%rdx,2), %rax
	movq	%rdx, 344(%rsp)
	movq	8(%rcx,%rdx,2), %rcx
	movq	%rcx, 104(%rsp)
	movq	%rax, 96(%rsp)
	cmpq	$2, %rbx
	ja	.LBB5_6
	movq	168(%rsp), %rax
	bswapl	%eax
	movl	%eax, 164(%rsp)
	.p2align	4
.LBB5_9:
	movzwl	112(%rsp), %eax
	movw	%ax, 1864(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 1856(%rsp)
	movq	%rax, 1848(%rsp)
	movq	%rbx, 1872(%rsp)
	movl	%ebx, %eax
	bswapl	%eax
	movb	$0, 178(%rsp)
	movq	$0, 179(%rsp)
	movb	$0, 187(%rsp)
	movl	92(%rsp), %ecx
	movl	%ecx, 188(%rsp)
	movl	164(%rsp), %ecx
	movl	%ecx, 192(%rsp)
	movl	%eax, 196(%rsp)
	movl	$344, %edx
	leaq	352(%rsp), %rdi
	xorl	%esi, %esi
	callq	*%r12
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rax, (%r13)
	movq	%rcx, 8(%r13)
	movzwl	16(%rbp), %eax
	movw	%ax, 16(%r13)
	movq	688(%rsp), %r14
	addq	$18, %r14
	movq	%r14, 688(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_11
	movq	552(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	560(%rsp), %rcx
	movq	568(%rsp), %rdx
	movq	576(%rsp), %rsi
	movq	584(%rsp), %rdi
	movq	592(%rsp), %r8
	movq	600(%rsp), %r9
	movq	608(%rsp), %r10
	movq	616(%rsp), %r11
	movq	%rbx, 152(%rsp)
	movq	624(%rsp), %rbx
	movq	632(%rsp), %r14
	movq	640(%rsp), %r13
	movq	648(%rsp), %rbp
	movq	656(%rsp), %r12
	movq	%r12, 8(%rsp)
	movq	664(%rsp), %r12
	movq	672(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 352(%rsp)
	xorq	%rcx, 360(%rsp)
	xorq	%rdx, 368(%rsp)
	xorq	%rsi, 376(%rsp)
	xorq	%rdi, 384(%rsp)
	xorq	%r8, 392(%rsp)
	xorq	%r9, 400(%rsp)
	xorq	%r10, 408(%rsp)
	xorq	%r11, 416(%rsp)
	xorq	%rbx, 424(%rsp)
	movq	152(%rsp), %rbx
	xorq	%r14, 432(%rsp)
	xorq	%r13, 440(%rsp)
	xorq	%rbp, 448(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 456(%rsp)
	xorq	%r12, 464(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 480(%rsp)
	leaq	352(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 688(%rsp)
	xorl	%r14d, %r14d
.LBB5_11:
	incq	%rbx
	movq	%rbx, 152(%rsp)
	movl	$22, %r13d
	leaq	178(%rsp), %rbx
	movq	memcpy@GOTPCREL(%rip), %r12
	jmp	.LBB5_13
	.p2align	4
.LBB5_12:
	subq	%rbp, %r13
	addq	%rbp, %rbx
	testq	%r13, %r13
	je	.LBB5_17
.LBB5_13:
	movl	$136, %ebp
	subq	%r14, %rbp
	cmpq	%rbp, %r13
	cmovbq	%r13, %rbp
	leaq	(%r14,%rbp), %rsi
	cmpq	%r14, %rsi
	jb	.LBB5_27
	cmpq	$137, %rsi
	jae	.LBB5_27
	leaq	552(%rsp), %rax
	addq	%rax, %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r12
	movq	688(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 688(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_12
	movq	552(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	560(%rsp), %rcx
	movq	568(%rsp), %rdx
	movq	576(%rsp), %rsi
	movq	584(%rsp), %rdi
	movq	592(%rsp), %r8
	movq	600(%rsp), %r9
	movq	608(%rsp), %r10
	movq	616(%rsp), %r11
	movq	624(%rsp), %r14
	movq	632(%rsp), %r15
	movq	640(%rsp), %r12
	movq	648(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	656(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	664(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	672(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 352(%rsp)
	xorq	%rcx, 360(%rsp)
	xorq	%rdx, 368(%rsp)
	xorq	%rsi, 376(%rsp)
	xorq	%rdi, 384(%rsp)
	xorq	%r8, 392(%rsp)
	xorq	%r9, 400(%rsp)
	xorq	%r10, 408(%rsp)
	xorq	%r11, 416(%rsp)
	xorq	%r14, 424(%rsp)
	xorq	%r15, 432(%rsp)
	xorq	%r12, 440(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	8(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 456(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	40(%rsp), %rax
	xorq	%rax, 480(%rsp)
	leaq	352(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 688(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB5_12
	.p2align	4
.LBB5_17:
	movl	$18, %r13d
	leaq	1848(%rsp), %rbx
	jmp	.LBB5_19
	.p2align	4
.LBB5_18:
	subq	%rbp, %r13
	addq	%rbp, %rbx
	testq	%r13, %r13
	je	.LBB5_23
.LBB5_19:
	movl	$136, %ebp
	subq	%r14, %rbp
	cmpq	%rbp, %r13
	cmovbq	%r13, %rbp
	leaq	(%r14,%rbp), %rsi
	cmpq	%r14, %rsi
	jb	.LBB5_27
	cmpq	$137, %rsi
	jae	.LBB5_27
	leaq	552(%rsp), %rax
	addq	%rax, %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r12
	movq	688(%rsp), %r14
	addq	%rbp, %r14
	movq	%r14, 688(%rsp)
	cmpq	$136, %r14
	jne	.LBB5_18
	movq	552(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	560(%rsp), %rcx
	movq	568(%rsp), %rdx
	movq	576(%rsp), %rsi
	movq	584(%rsp), %rdi
	movq	592(%rsp), %r8
	movq	600(%rsp), %r9
	movq	608(%rsp), %r10
	movq	616(%rsp), %r11
	movq	624(%rsp), %r14
	movq	632(%rsp), %r15
	movq	640(%rsp), %r12
	movq	648(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	656(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	664(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	672(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 352(%rsp)
	xorq	%rcx, 360(%rsp)
	xorq	%rdx, 368(%rsp)
	xorq	%rsi, 376(%rsp)
	xorq	%rdi, 384(%rsp)
	xorq	%r8, 392(%rsp)
	xorq	%r9, 400(%rsp)
	xorq	%r10, 408(%rsp)
	xorq	%r11, 416(%rsp)
	xorq	%r14, 424(%rsp)
	xorq	%r15, 432(%rsp)
	xorq	%r12, 440(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	8(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 456(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	48(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	40(%rsp), %rax
	xorq	%rax, 480(%rsp)
	leaq	352(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 688(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB5_18
	.p2align	4
.LBB5_23:
	movl	$200, %edx
	leaq	1648(%rsp), %rbp
	movq	%rbp, %rdi
	leaq	352(%rsp), %rsi
	callq	*%r12
	cmpq	$137, %r14
	jae	.LBB5_52
	movl	$136, %edx
	leaq	200(%rsp), %r13
	movq	%r13, %rdi
	xorl	%esi, %esi
	movq	%r12, %rbx
	movq	memset@GOTPCREL(%rip), %r12
	callq	*%r12
	movq	%r13, %rdi
	leaq	552(%rsp), %r13
	movq	%r13, %rsi
	movq	%r14, %rdx
	callq	*%rbx
	xorb	$1, 200(%rsp,%r14)
	xorb	$-128, 335(%rsp)
	movq	200(%rsp), %rax
	xorq	%rax, 1648(%rsp)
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
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	1672(%rsp), %rax
	movq	%rax, 224(%rsp)
	movq	1648(%rsp), %rax
	movq	1656(%rsp), %rcx
	movq	%rax, 200(%rsp)
	movq	1664(%rsp), %rdx
	movq	%rax, 96(%rsp)
	movq	%rcx, 104(%rsp)
	movw	%dx, 112(%rsp)
	movq	152(%rsp), %rbx
	cmpq	$3, %rbx
	leaq	74(%rsp), %rbp
	jne	.LBB5_9
	jmp	.LBB5_6
.LBB5_27:
	movq	%r14, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB5_28:
	leaq	352(%rsp), %r14
	leaq	1952(%rsp), %rsi
	movl	$1296, %edx
	movq	%r14, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movb	$0, 1648(%rsp)
	movq	$0, 1649(%rsp)
	movb	$1, 1657(%rsp)
	movl	92(%rsp), %eax
	movl	%eax, 1658(%rsp)
	movq	$0, 1662(%rsp)
	leaq	1952(%rsp), %rbx
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1648(%rsp), %rsi
	movl	$22, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	120(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	cmpl	$147, 160(%rsp)
	jne	.LBB5_25
	movzbl	120(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	121(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	122(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	123(%rsp), %eax
	movb	%al, 16(%rsp)
	movzbl	124(%rsp), %eax
	movb	%al, 48(%rsp)
	movzbl	125(%rsp), %esi
	movzbl	126(%rsp), %edx
	movzbl	127(%rsp), %ecx
	movzbl	128(%rsp), %eax
	movzbl	129(%rsp), %r8d
	movzbl	130(%rsp), %ebx
	movzbl	131(%rsp), %r15d
	movzbl	132(%rsp), %ebp
	movzbl	133(%rsp), %edi
	movzbl	134(%rsp), %r11d
	movzbl	135(%rsp), %r10d
	movzbl	136(%rsp), %r9d
	xorl	%r12d, %r12d
	movzbl	137(%rsp), %r14d
	movb	%r14b, 40(%rsp)
	leaq	3248(%rsp), %r13
	.p2align	4
.LBB5_30:
	movzbl	8(%rsp), %r14d
	movb	%r14b, 352(%rsp)
	movzbl	32(%rsp), %r14d
	movb	%r14b, 353(%rsp)
	movzbl	24(%rsp), %r14d
	movb	%r14b, 354(%rsp)
	movzbl	16(%rsp), %r14d
	movb	%r14b, 355(%rsp)
	movzbl	48(%rsp), %r14d
	movb	%r14b, 356(%rsp)
	movb	%sil, 357(%rsp)
	movb	%dl, 358(%rsp)
	movb	%cl, 359(%rsp)
	movb	%al, 360(%rsp)
	movb	%r8b, 361(%rsp)
	movb	%bl, 362(%rsp)
	movb	%r15b, 363(%rsp)
	movb	%bpl, 364(%rsp)
	movb	%dil, 365(%rsp)
	movb	%r11b, 366(%rsp)
	movb	%r10b, 367(%rsp)
	movb	%r9b, 368(%rsp)
	movl	$1, %eax
	movl	%r12d, %ecx
	shlq	%cl, %rax
	movq	336(%rsp), %rcx
	testl	%ecx, %eax
	movq	%r13, %rdx
	leaq	352(%rsp), %rsi
	cmoveq	%rsi, %rdx
	cmoveq	%r13, %rsi
	movq	%rcx, %rax
	movl	%r12d, %ecx
	shrq	%cl, %rax
	movzbl	40(%rsp), %ecx
	movb	%cl, 369(%rsp)
	movzwl	16(%rdx), %ecx
	movw	%cx, 1664(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 1656(%rsp)
	movq	%rcx, 1648(%rsp)
	movzwl	16(%rsi), %ecx
	leaq	1666(%rsp), %rdi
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
	movb	$0, 1880(%rsp)
	movq	$0, 1881(%rsp)
	movb	$2, 1889(%rsp)
	movl	$0, 1890(%rsp)
	movl	%ecx, 1894(%rsp)
	movl	%eax, 1898(%rsp)
	movl	$344, %edx
	leaq	1952(%rsp), %rbx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbx, %rdi
	leaq	74(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbx, %rdi
	leaq	1880(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$36, %edx
	movq	%rbx, %rdi
	leaq	1648(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	200(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movzbl	200(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	201(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	202(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	203(%rsp), %eax
	movb	%al, 16(%rsp)
	movzbl	204(%rsp), %eax
	movb	%al, 48(%rsp)
	movzbl	205(%rsp), %esi
	movzbl	206(%rsp), %edx
	movzbl	207(%rsp), %ecx
	movzbl	208(%rsp), %eax
	movzbl	209(%rsp), %r8d
	movzbl	210(%rsp), %ebx
	movzbl	211(%rsp), %r15d
	movzbl	212(%rsp), %ebp
	movzbl	213(%rsp), %edi
	movzbl	214(%rsp), %r11d
	movzbl	215(%rsp), %r10d
	movzbl	216(%rsp), %r9d
	addq	$18, %r13
	movzbl	217(%rsp), %r14d
	movb	%r14b, 40(%rsp)
	cmpq	$32, %r12
	jne	.LBB5_30
	movzbl	32(%rsp), %r12d
	movzbl	24(%rsp), %r14d
	movl	%r8d, %r13d
	movzbl	8(%rsp), %r8d
	cmpb	56(%rsp), %r8b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	57(%rsp), %r12b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	58(%rsp), %r14b
	jne	.LBB5_25
	#APP
	#NO_APP
	movzbl	16(%rsp), %r14d
	cmpb	59(%rsp), %r14b
	jne	.LBB5_25
	#APP
	#NO_APP
	movzbl	48(%rsp), %r14d
	cmpb	60(%rsp), %r14b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	61(%rsp), %sil
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	62(%rsp), %dl
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	63(%rsp), %cl
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	64(%rsp), %al
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	65(%rsp), %r13b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	66(%rsp), %bl
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	67(%rsp), %r15b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	68(%rsp), %bpl
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	69(%rsp), %dil
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	70(%rsp), %r11b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	71(%rsp), %r10b
	jne	.LBB5_25
	#APP
	#NO_APP
	cmpb	72(%rsp), %r9b
	jne	.LBB5_25
	#APP
	#NO_APP
	movzbl	40(%rsp), %eax
	cmpb	73(%rsp), %al
	jne	.LBB5_25
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB5_26
.LBB5_25:
	xorl	%eax, %eax
.LBB5_26:
	addq	$5144, %rsp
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
.LBB5_52:
	.cfi_def_cfa_offset 5200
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
	leaq	.Lanon.3b04250b660391f6affdcf56a074616f.5(%rip), %r15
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
	leaq	.Lanon.3b04250b660391f6affdcf56a074616f.5(%rip), %rsi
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
	subq	$3640, %rsp
	.cfi_def_cfa_offset 3696
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 640(%rsp)
	movq	%rdi, 216(%rsp)
	movzwl	16(%rsi), %eax
	movw	%ax, 2360(%rsp)
	movq	(%rsi), %rax
	movq	%rsi, 224(%rsp)
	movq	8(%rsi), %rsi
	movq	%rsi, 2352(%rsp)
	movq	%rax, 2344(%rsp)
	movzbl	(%rdx), %edi
	movq	8(%rdx), %r9
	movq	%rdx, 112(%rsp)
	movl	16(%rdx), %esi
	bswapq	%r9
	bswapl	%esi
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
	movq	%rdx, 2392(%rsp)
	movq	%rax, 2384(%rsp)
	movzwl	16(%rcx), %eax
	movw	%ax, 2400(%rsp)
	bswapl	%r8d
	movb	%dil, 7(%rsp)
	movb	%dil, 2362(%rsp)
	movq	%r9, 256(%rsp)
	movq	%r9, 2363(%rsp)
	movb	$7, 2371(%rsp)
	movl	%esi, 212(%rsp)
	movl	%esi, 2372(%rsp)
	movq	$0, 2376(%rsp)
	movl	%r8d, 2402(%rsp)
	leaq	1048(%rsp), %rdi
	leaq	2344(%rsp), %rsi
	movl	$62, %edx
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB12_1:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	1048(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 2344(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 2345(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$72, %rsi
	jne	.LBB12_1
	movzbl	2344(%rsp), %eax
	movzbl	2345(%rsp), %ecx
	movzbl	2346(%rsp), %edx
	movzbl	2347(%rsp), %esi
	movzbl	2348(%rsp), %edi
	movzbl	2349(%rsp), %r8d
	movzbl	2350(%rsp), %r9d
	movzbl	2351(%rsp), %r10d
	movzbl	2352(%rsp), %r11d
	movzbl	2353(%rsp), %ebx
	movzbl	2354(%rsp), %r14d
	movzbl	2355(%rsp), %r15d
	movzbl	2356(%rsp), %r12d
	movq	%rax, 104(%rsp)
	movq	%rcx, 96(%rsp)
	addq	%rcx, %rax
	movq	%rdx, 88(%rsp)
	movq	%rsi, 80(%rsp)
	leaq	(%rdx,%rsi), %rcx
	addq	%rax, %rcx
	movq	%rdi, 128(%rsp)
	movq	%r8, 120(%rsp)
	leaq	(%rdi,%r8), %rax
	movq	%r9, 200(%rsp)
	addq	%r9, %rax
	addq	%rcx, %rax
	movq	%r10, 192(%rsp)
	movq	%r11, 184(%rsp)
	leaq	(%r10,%r11), %rcx
	movq	%rbx, 176(%rsp)
	addq	%rbx, %rcx
	movq	%r14, 160(%rsp)
	addq	%r14, %rcx
	addq	%rax, %rcx
	movzbl	2357(%rsp), %eax
	movq	%r15, 168(%rsp)
	movq	%r12, 632(%rsp)
	leaq	(%r15,%r12), %rdx
	movq	%rax, 624(%rsp)
	addq	%rax, %rdx
	movzbl	2358(%rsp), %eax
	movq	%rax, 616(%rsp)
	addq	%rax, %rdx
	movzbl	2359(%rsp), %eax
	movq	%rax, 608(%rsp)
	addq	%rax, %rdx
	addq	%rcx, %rdx
	movzbl	2360(%rsp), %eax
	movzbl	2361(%rsp), %ecx
	movzbl	2362(%rsp), %esi
	movq	%rax, 600(%rsp)
	movq	%rcx, 592(%rsp)
	addq	%rcx, %rax
	movq	%rsi, 584(%rsp)
	addq	%rsi, %rax
	movzbl	2363(%rsp), %ecx
	movq	%rcx, 576(%rsp)
	addq	%rcx, %rax
	movzbl	2364(%rsp), %ecx
	movq	%rcx, 568(%rsp)
	addq	%rcx, %rax
	movzbl	2365(%rsp), %ecx
	movq	%rcx, 560(%rsp)
	addq	%rcx, %rax
	addq	%rdx, %rax
	movzbl	2366(%rsp), %ecx
	movzbl	2367(%rsp), %edx
	movzbl	2368(%rsp), %esi
	movq	%rcx, 552(%rsp)
	movq	%rdx, 544(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 536(%rsp)
	addq	%rsi, %rcx
	movzbl	2369(%rsp), %edx
	movq	%rdx, 528(%rsp)
	addq	%rdx, %rcx
	movzbl	2370(%rsp), %edx
	movq	%rdx, 520(%rsp)
	addq	%rdx, %rcx
	movzbl	2371(%rsp), %edx
	movq	%rdx, 512(%rsp)
	addq	%rdx, %rcx
	movzbl	2372(%rsp), %edx
	movq	%rdx, 504(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	2373(%rsp), %eax
	movzbl	2374(%rsp), %edx
	movzbl	2375(%rsp), %esi
	movq	%rax, 496(%rsp)
	movq	%rdx, 488(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 480(%rsp)
	addq	%rsi, %rax
	movzbl	2376(%rsp), %edx
	movq	%rdx, 472(%rsp)
	addq	%rdx, %rax
	movzbl	2377(%rsp), %edx
	movq	%rdx, 464(%rsp)
	addq	%rdx, %rax
	movzbl	2378(%rsp), %edx
	movq	%rdx, 456(%rsp)
	addq	%rdx, %rax
	movzbl	2379(%rsp), %edx
	movq	%rdx, 448(%rsp)
	addq	%rdx, %rax
	movzbl	2380(%rsp), %edx
	movq	%rdx, 440(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	2381(%rsp), %ecx
	movzbl	2382(%rsp), %edx
	movzbl	2383(%rsp), %esi
	movq	%rcx, 432(%rsp)
	movq	%rdx, 424(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 416(%rsp)
	addq	%rsi, %rcx
	movzbl	2384(%rsp), %edx
	movq	%rdx, 408(%rsp)
	addq	%rdx, %rcx
	movzbl	2385(%rsp), %edx
	movq	%rdx, 400(%rsp)
	addq	%rdx, %rcx
	movzbl	2386(%rsp), %edx
	movq	%rdx, 392(%rsp)
	addq	%rdx, %rcx
	movzbl	2387(%rsp), %edx
	movq	%rdx, 384(%rsp)
	addq	%rdx, %rcx
	movzbl	2388(%rsp), %edx
	movq	%rdx, 376(%rsp)
	addq	%rdx, %rcx
	movzbl	2389(%rsp), %edx
	movq	%rdx, 368(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	2390(%rsp), %eax
	movzbl	2391(%rsp), %edx
	movzbl	2392(%rsp), %esi
	movq	%rax, 360(%rsp)
	movq	%rdx, 352(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 344(%rsp)
	addq	%rsi, %rax
	movzbl	2393(%rsp), %edx
	movq	%rdx, 336(%rsp)
	addq	%rdx, %rax
	movzbl	2394(%rsp), %edx
	movq	%rdx, 328(%rsp)
	addq	%rdx, %rax
	movzbl	2395(%rsp), %edx
	movq	%rdx, 320(%rsp)
	addq	%rdx, %rax
	movzbl	2396(%rsp), %edx
	movq	%rdx, 312(%rsp)
	addq	%rdx, %rax
	movzbl	2397(%rsp), %edx
	movq	%rdx, 304(%rsp)
	addq	%rdx, %rax
	movzbl	2398(%rsp), %edx
	movq	%rdx, 296(%rsp)
	addq	%rdx, %rax
	movzbl	2399(%rsp), %edx
	movq	%rdx, 288(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	2400(%rsp), %ecx
	movzbl	2401(%rsp), %edx
	movzbl	2402(%rsp), %esi
	movq	%rcx, 280(%rsp)
	movq	%rdx, 272(%rsp)
	leaq	(%rcx,%rdx), %r13
	movq	%rsi, 264(%rsp)
	addq	%rsi, %r13
	movzbl	2403(%rsp), %ecx
	addq	%rcx, %r13
	movzbl	2404(%rsp), %edx
	addq	%rdx, %r13
	movzbl	2405(%rsp), %esi
	addq	%rsi, %r13
	movzbl	2406(%rsp), %edi
	addq	%rdi, %r13
	movzbl	2407(%rsp), %r8d
	addq	%r8, %r13
	movzbl	2408(%rsp), %r9d
	addq	%r9, %r13
	movzbl	2409(%rsp), %r10d
	addq	%r10, %r13
	movzbl	2410(%rsp), %r11d
	addq	%r11, %r13
	addq	%rax, %r13
	movzbl	2411(%rsp), %ebx
	movzbl	2412(%rsp), %r14d
	movzbl	2413(%rsp), %r12d
	leaq	(%rbx,%r14), %rbp
	addq	%r12, %rbp
	movzbl	2414(%rsp), %r15d
	addq	%r15, %rbp
	movzbl	2415(%rsp), %eax
	addq	%rax, %rbp
	addq	%r13, %rbp
	cmpq	$142, %rbp
	jne	.LBB12_24
	movq	104(%rsp), %r13
	movb	%r13b, 8(%rsp)
	movq	96(%rsp), %r13
	movb	%r13b, 9(%rsp)
	movq	88(%rsp), %r13
	movb	%r13b, 10(%rsp)
	movq	80(%rsp), %r13
	movb	%r13b, 11(%rsp)
	movq	128(%rsp), %r13
	movb	%r13b, 12(%rsp)
	movq	120(%rsp), %r13
	movb	%r13b, 13(%rsp)
	movq	200(%rsp), %r13
	movb	%r13b, 14(%rsp)
	movq	192(%rsp), %r13
	movb	%r13b, 15(%rsp)
	movq	184(%rsp), %r13
	movb	%r13b, 16(%rsp)
	movq	176(%rsp), %r13
	movb	%r13b, 17(%rsp)
	movq	160(%rsp), %r13
	movb	%r13b, 18(%rsp)
	movq	168(%rsp), %r13
	movb	%r13b, 19(%rsp)
	movq	632(%rsp), %r13
	movb	%r13b, 20(%rsp)
	movq	624(%rsp), %r13
	movb	%r13b, 21(%rsp)
	movq	616(%rsp), %r13
	movb	%r13b, 22(%rsp)
	movq	608(%rsp), %r13
	movb	%r13b, 23(%rsp)
	movq	600(%rsp), %r13
	movb	%r13b, 24(%rsp)
	movq	592(%rsp), %r13
	movb	%r13b, 25(%rsp)
	movq	584(%rsp), %r13
	movb	%r13b, 26(%rsp)
	movq	576(%rsp), %r13
	movb	%r13b, 27(%rsp)
	movq	568(%rsp), %r13
	movb	%r13b, 28(%rsp)
	movq	560(%rsp), %r13
	movb	%r13b, 29(%rsp)
	movq	552(%rsp), %r13
	movb	%r13b, 30(%rsp)
	movq	544(%rsp), %r13
	movb	%r13b, 31(%rsp)
	movq	536(%rsp), %r13
	movb	%r13b, 32(%rsp)
	movq	528(%rsp), %r13
	movb	%r13b, 33(%rsp)
	movq	520(%rsp), %r13
	movb	%r13b, 34(%rsp)
	movq	512(%rsp), %r13
	movb	%r13b, 35(%rsp)
	movq	504(%rsp), %r13
	movb	%r13b, 36(%rsp)
	movq	496(%rsp), %r13
	movb	%r13b, 37(%rsp)
	movq	488(%rsp), %r13
	movb	%r13b, 38(%rsp)
	movq	480(%rsp), %r13
	movb	%r13b, 39(%rsp)
	movq	472(%rsp), %r13
	movb	%r13b, 40(%rsp)
	movq	464(%rsp), %r13
	movb	%r13b, 41(%rsp)
	movq	456(%rsp), %r13
	movb	%r13b, 42(%rsp)
	movq	448(%rsp), %r13
	movb	%r13b, 43(%rsp)
	movq	440(%rsp), %r13
	movb	%r13b, 44(%rsp)
	movq	432(%rsp), %r13
	movb	%r13b, 45(%rsp)
	movq	424(%rsp), %r13
	movb	%r13b, 46(%rsp)
	movq	416(%rsp), %r13
	movb	%r13b, 47(%rsp)
	movq	408(%rsp), %r13
	movb	%r13b, 48(%rsp)
	movq	400(%rsp), %r13
	movb	%r13b, 49(%rsp)
	movq	392(%rsp), %r13
	movb	%r13b, 50(%rsp)
	movq	384(%rsp), %r13
	movb	%r13b, 51(%rsp)
	movq	376(%rsp), %r13
	movb	%r13b, 52(%rsp)
	movq	368(%rsp), %r13
	movb	%r13b, 53(%rsp)
	movq	360(%rsp), %r13
	movb	%r13b, 54(%rsp)
	movq	352(%rsp), %r13
	movb	%r13b, 55(%rsp)
	movq	344(%rsp), %r13
	movb	%r13b, 56(%rsp)
	movq	336(%rsp), %r13
	movb	%r13b, 57(%rsp)
	movq	328(%rsp), %r13
	movb	%r13b, 58(%rsp)
	movq	320(%rsp), %r13
	movb	%r13b, 59(%rsp)
	movq	312(%rsp), %r13
	movb	%r13b, 60(%rsp)
	movq	304(%rsp), %r13
	movb	%r13b, 61(%rsp)
	movq	296(%rsp), %r13
	movb	%r13b, 62(%rsp)
	movq	288(%rsp), %r13
	movb	%r13b, 63(%rsp)
	movq	280(%rsp), %r13
	movb	%r13b, 64(%rsp)
	movq	272(%rsp), %r13
	movb	%r13b, 65(%rsp)
	movq	264(%rsp), %r13
	movb	%r13b, 66(%rsp)
	movb	%cl, 67(%rsp)
	movb	%dl, 68(%rsp)
	movb	%sil, 69(%rsp)
	movb	%dil, 70(%rsp)
	movb	%r8b, 71(%rsp)
	movb	%r9b, 72(%rsp)
	movb	%r10b, 73(%rsp)
	movb	%r11b, 74(%rsp)
	movb	%bl, 75(%rsp)
	movb	%r14b, 76(%rsp)
	movb	%r12b, 77(%rsp)
	movb	%r15b, 78(%rsp)
	movb	%al, 79(%rsp)
	movq	112(%rsp), %rax
	movzbl	(%rax), %ecx
	movb	%cl, 192(%rsp)
	movq	8(%rax), %rcx
	movl	16(%rax), %eax
	bswapq	%rcx
	movq	%rcx, 184(%rsp)
	bswapl	%eax
	movl	%eax, 176(%rsp)
	leaq	1248(%rsp), %r14
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %rbx
	movq	memcpy@GOTPCREL(%rip), %r12
	jmp	.LBB12_4
	.p2align	4
.LBB12_22:
	movzwl	152(%rsp), %eax
	movw	%ax, 1064(%rsp)
	movq	136(%rsp), %rcx
	movq	144(%rsp), %rdx
	movq	%rdx, 1056(%rsp)
	movq	168(%rsp), %rsi
	movq	%rcx, 2344(%rsp,%rsi,2)
	movw	%ax, 2360(%rsp,%rsi,2)
	movq	%rdx, 2352(%rsp,%rsi,2)
	movq	160(%rsp), %rax
	incq	%rax
	cmpq	$72, %rax
	je	.LBB12_23
.LBB12_4:
	movzbl	8(%rsp,%rax), %r13d
	movq	%rax, 160(%rsp)
	leaq	(%rax,%rax,8), %rdx
	movq	640(%rsp), %rcx
	movzwl	16(%rcx,%rdx,2), %eax
	movw	%ax, 152(%rsp)
	movq	(%rcx,%rdx,2), %rax
	movq	%rdx, 168(%rsp)
	movq	8(%rcx,%rdx,2), %rcx
	movq	%rcx, 144(%rsp)
	movq	%rax, 136(%rsp)
	cmpq	$2, %r13
	ja	.LBB12_22
	movq	160(%rsp), %rax
	bswapl	%eax
	movl	%eax, 200(%rsp)
	.p2align	4
.LBB12_6:
	movzwl	152(%rsp), %eax
	movw	%ax, 800(%rsp)
	movq	136(%rsp), %rax
	movq	144(%rsp), %rcx
	movq	%rcx, 792(%rsp)
	movq	%rax, 784(%rsp)
	movq	%r13, 808(%rsp)
	movl	%r13d, %eax
	bswapl	%eax
	movzbl	192(%rsp), %ecx
	movb	%cl, 234(%rsp)
	movq	184(%rsp), %rcx
	movq	%rcx, 235(%rsp)
	movb	$0, 243(%rsp)
	movl	176(%rsp), %ecx
	movl	%ecx, 244(%rsp)
	movl	200(%rsp), %ecx
	movl	%ecx, 248(%rsp)
	movl	%eax, 252(%rsp)
	movl	$344, %edx
	leaq	1048(%rsp), %rdi
	xorl	%esi, %esi
	callq	*%rbx
	movq	224(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, (%r14)
	movq	%rcx, 8(%r14)
	movzwl	16(%rdx), %eax
	movw	%ax, 16(%r14)
	movq	1384(%rsp), %r15
	addq	$18, %r15
	movq	%r15, 1384(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_8
	movq	1248(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	1256(%rsp), %rcx
	movq	1264(%rsp), %rdx
	movq	1272(%rsp), %rsi
	movq	1280(%rsp), %rdi
	movq	1288(%rsp), %r8
	movq	1296(%rsp), %r9
	movq	1304(%rsp), %r10
	movq	1312(%rsp), %r11
	movq	1320(%rsp), %rbx
	movq	1328(%rsp), %r15
	movq	%r13, 120(%rsp)
	movq	1336(%rsp), %r13
	movq	1344(%rsp), %rbp
	movq	1352(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	1360(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	1368(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	1376(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 1048(%rsp)
	xorq	%rcx, 1056(%rsp)
	xorq	%rdx, 1064(%rsp)
	xorq	%rsi, 1072(%rsp)
	xorq	%rdi, 1080(%rsp)
	xorq	%r8, 1088(%rsp)
	xorq	%r9, 1096(%rsp)
	xorq	%r10, 1104(%rsp)
	xorq	%r11, 1112(%rsp)
	xorq	%rbx, 1120(%rsp)
	xorq	%r15, 1128(%rsp)
	xorq	%r13, 1136(%rsp)
	movq	120(%rsp), %r13
	xorq	%rbp, 1144(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 1152(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 1160(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 1168(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 1176(%rsp)
	leaq	1048(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1384(%rsp)
	xorl	%r15d, %r15d
.LBB12_8:
	incq	%r13
	movq	%r13, 120(%rsp)
	movl	$22, %r13d
	leaq	234(%rsp), %rbp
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
	movq	1384(%rsp), %r15
	addq	%rbx, %r15
	movq	%r15, 1384(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_13
	movq	1248(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	1256(%rsp), %rcx
	movq	1264(%rsp), %rdx
	movq	1272(%rsp), %rsi
	movq	1280(%rsp), %rdi
	movq	1288(%rsp), %r8
	movq	1296(%rsp), %r9
	movq	1304(%rsp), %r10
	movq	1312(%rsp), %r11
	movq	1320(%rsp), %r15
	movq	1328(%rsp), %r14
	movq	1336(%rsp), %r12
	movq	1344(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	1352(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	1360(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	1368(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	1376(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 1048(%rsp)
	xorq	%rcx, 1056(%rsp)
	xorq	%rdx, 1064(%rsp)
	xorq	%rsi, 1072(%rsp)
	xorq	%rdi, 1080(%rsp)
	xorq	%r8, 1088(%rsp)
	xorq	%r9, 1096(%rsp)
	xorq	%r10, 1104(%rsp)
	xorq	%r11, 1112(%rsp)
	xorq	%r15, 1120(%rsp)
	xorq	%r14, 1128(%rsp)
	leaq	1248(%rsp), %r14
	xorq	%r12, 1136(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	112(%rsp), %rax
	xorq	%rax, 1144(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 1152(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 1160(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 1168(%rsp)
	movq	128(%rsp), %rax
	xorq	%rax, 1176(%rsp)
	leaq	1048(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1384(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB12_13
	.p2align	4
.LBB12_14:
	movl	$18, %r13d
	leaq	784(%rsp), %rbp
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
	movq	1384(%rsp), %r15
	addq	%rbx, %r15
	movq	%r15, 1384(%rsp)
	cmpq	$136, %r15
	jne	.LBB12_19
	movq	1248(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	1256(%rsp), %rcx
	movq	1264(%rsp), %rdx
	movq	1272(%rsp), %rsi
	movq	1280(%rsp), %rdi
	movq	1288(%rsp), %r8
	movq	1296(%rsp), %r9
	movq	1304(%rsp), %r10
	movq	1312(%rsp), %r11
	movq	1320(%rsp), %r14
	movq	1328(%rsp), %r15
	movq	1336(%rsp), %r12
	movq	1344(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	1352(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	1360(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	1368(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	1376(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 1048(%rsp)
	xorq	%rcx, 1056(%rsp)
	xorq	%rdx, 1064(%rsp)
	xorq	%rsi, 1072(%rsp)
	xorq	%rdi, 1080(%rsp)
	xorq	%r8, 1088(%rsp)
	xorq	%r9, 1096(%rsp)
	xorq	%r10, 1104(%rsp)
	xorq	%r11, 1112(%rsp)
	xorq	%r14, 1120(%rsp)
	leaq	1248(%rsp), %r14
	xorq	%r15, 1128(%rsp)
	xorq	%r12, 1136(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r12
	movq	112(%rsp), %rax
	xorq	%rax, 1144(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 1152(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 1160(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 1168(%rsp)
	movq	128(%rsp), %rax
	xorq	%rax, 1176(%rsp)
	leaq	1048(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1384(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB12_19
	.p2align	4
.LBB12_20:
	movl	$200, %edx
	leaq	816(%rsp), %r13
	movq	%r13, %rdi
	leaq	1048(%rsp), %rsi
	callq	*%r12
	cmpq	$137, %r15
	jae	.LBB12_27
	movl	$136, %edx
	leaq	648(%rsp), %rbp
	movq	%rbp, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movq	%rbp, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	callq	*%r12
	xorb	$1, 648(%rsp,%r15)
	xorb	$-128, 783(%rsp)
	movq	648(%rsp), %rax
	xorq	%rax, 816(%rsp)
	movq	656(%rsp), %rax
	xorq	%rax, 824(%rsp)
	movq	664(%rsp), %rax
	xorq	%rax, 832(%rsp)
	movq	672(%rsp), %rax
	xorq	%rax, 840(%rsp)
	movq	680(%rsp), %rax
	xorq	%rax, 848(%rsp)
	movq	688(%rsp), %rax
	xorq	%rax, 856(%rsp)
	movq	696(%rsp), %rax
	xorq	%rax, 864(%rsp)
	movq	704(%rsp), %rax
	xorq	%rax, 872(%rsp)
	movq	712(%rsp), %rax
	xorq	%rax, 880(%rsp)
	movq	720(%rsp), %rax
	xorq	%rax, 888(%rsp)
	movq	728(%rsp), %rax
	xorq	%rax, 896(%rsp)
	movq	736(%rsp), %rax
	xorq	%rax, 904(%rsp)
	movq	744(%rsp), %rax
	xorq	%rax, 912(%rsp)
	movq	752(%rsp), %rax
	xorq	%rax, 920(%rsp)
	movq	760(%rsp), %rax
	xorq	%rax, 928(%rsp)
	movq	768(%rsp), %rax
	xorq	%rax, 936(%rsp)
	movq	776(%rsp), %rax
	xorq	%rax, 944(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	840(%rsp), %rax
	movq	%rax, 672(%rsp)
	movq	816(%rsp), %rax
	movq	824(%rsp), %rcx
	movq	%rax, 648(%rsp)
	movq	832(%rsp), %rdx
	movq	%rax, 136(%rsp)
	movq	%rcx, 144(%rsp)
	movw	%dx, 152(%rsp)
	movq	120(%rsp), %r13
	cmpq	$3, %r13
	jne	.LBB12_6
	jmp	.LBB12_22
.LBB12_24:
	movq	216(%rsp), %rax
	movb	$0, (%rax)
.LBB12_25:
	addq	$3640, %rsp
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
	.cfi_def_cfa_offset 3696
	movq	%r15, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB12_23:
	leaq	1048(%rsp), %rbx
	leaq	2344(%rsp), %rsi
	movl	$1296, %edx
	movq	%rbx, %rdi
	callq	*%r12
	movzbl	7(%rsp), %eax
	movb	%al, 816(%rsp)
	movq	256(%rsp), %rax
	movq	%rax, 817(%rsp)
	movb	$1, 825(%rsp)
	movl	212(%rsp), %eax
	movl	%eax, 826(%rsp)
	movq	$0, 830(%rsp)
	leaq	2344(%rsp), %r15
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%r15, %rdi
	movq	224(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	816(%rsp), %rsi
	movl	$22, %edx
	movq	%r15, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$1296, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1016(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	leaq	2344(%rsp), %rbx
	leaq	8(%rsp), %rsi
	movl	$72, %edx
	movq	%rbx, %rdi
	callq	*%r12
	movq	1016(%rsp), %rax
	movq	1024(%rsp), %rcx
	movq	%rax, 2416(%rsp)
	movq	%rcx, 2424(%rsp)
	movzwl	1032(%rsp), %eax
	movw	%ax, 2432(%rsp)
	movq	216(%rsp), %r14
	leaq	1(%r14), %rdi
	movl	$90, %edx
	movq	%rbx, %rsi
	callq	*%r12
	movb	$1, (%r14)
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

	.type	.Lanon.3b04250b660391f6affdcf56a074616f.5,@object
	.section	.rodata..Lanon.3b04250b660391f6affdcf56a074616f.5,"a",@progbits
	.p2align	3, 0x0
.Lanon.3b04250b660391f6affdcf56a074616f.5:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.3b04250b660391f6affdcf56a074616f.5, 192

	.type	.Lanon.cb197ab33080babb539ef87787977ec7.5,@object
	.section	.rodata..Lanon.cb197ab33080babb539ef87787977ec7.5,"a",@progbits
.Lanon.cb197ab33080babb539ef87787977ec7.5:
	.ascii	"\000(leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142"
	.size	.Lanon.cb197ab33080babb539ef87787977ec7.5, 42

	.type	.Lanon.cb197ab33080babb539ef87787977ec7.6,@object
	.section	.rodata..Lanon.cb197ab33080babb539ef87787977ec7.6,"a",@progbits
.Lanon.cb197ab33080babb539ef87787977ec7.6:
	.byte	1
	.size	.Lanon.cb197ab33080babb539ef87787977ec7.6, 1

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
