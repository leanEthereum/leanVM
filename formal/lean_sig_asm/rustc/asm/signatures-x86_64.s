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
	subq	$1496, %rsp
	.cfi_def_cfa_offset 26128
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rsi, (%rsp)
	movzwl	34(%rdi), %eax
	movw	%ax, 58(%rsp)
	movq	18(%rdi), %rax
	movq	26(%rdi), %rcx
	movq	%rcx, 50(%rsp)
	movq	%rax, 42(%rsp)
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	%rax, 24(%rsp)
	movq	%rcx, 32(%rsp)
	movzwl	16(%rdi), %eax
	movw	%ax, 40(%rsp)
	leaq	690(%rsp), %r14
	xorl	%ebp, %ebp
	leaq	672(%rsp), %r12
	movq	memcpy@GOTPCREL(%rip), %rbx
	.p2align	4
.LBB4_1:
	movzwl	34(%r15,%rbp), %eax
	leaq	14680(%rsp), %rdx
	movw	%ax, 16(%rdx)
	movq	18(%r15,%rbp), %rax
	movq	26(%r15,%rbp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	movzwl	52(%r15,%rbp), %eax
	movw	%ax, 688(%rsp)
	movq	36(%r15,%rbp), %rax
	movq	44(%r15,%rbp), %rcx
	movq	%rcx, 680(%rsp)
	movq	%rax, 672(%rsp)
	movzwl	70(%r15,%rbp), %eax
	movw	%ax, 16(%r14)
	movq	54(%r15,%rbp), %rax
	movq	62(%r15,%rbp), %rcx
	movq	%rcx, 8(%r14)
	movq	%rax, (%r14)
	movzwl	88(%r15,%rbp), %eax
	movw	%ax, 34(%r14)
	movq	72(%r15,%rbp), %rax
	movq	80(%r15,%rbp), %rcx
	movq	%rcx, 26(%r14)
	movq	%rax, 18(%r14)
	movzwl	106(%r15,%rbp), %eax
	movw	%ax, 52(%r14)
	movq	90(%r15,%rbp), %rax
	movq	98(%r15,%rbp), %rcx
	movq	%rcx, 44(%r14)
	movq	%rax, 36(%r14)
	movzwl	124(%r15,%rbp), %eax
	movw	%ax, 70(%r14)
	movq	108(%r15,%rbp), %rax
	movq	116(%r15,%rbp), %rcx
	movq	%rcx, 62(%r14)
	movq	%rax, 54(%r14)
	movzwl	142(%r15,%rbp), %eax
	movw	%ax, 88(%r14)
	movq	126(%r15,%rbp), %rax
	movq	134(%r15,%rbp), %rcx
	movq	%rcx, 80(%r14)
	movq	%rax, 72(%r14)
	movzwl	160(%r15,%rbp), %eax
	movw	%ax, 106(%r14)
	movq	144(%r15,%rbp), %rax
	movq	152(%r15,%rbp), %rcx
	movq	%rcx, 98(%r14)
	movq	%rax, 90(%r14)
	movzwl	178(%r15,%rbp), %eax
	movw	%ax, 124(%r14)
	movq	162(%r15,%rbp), %rax
	movq	170(%r15,%rbp), %rcx
	movq	%rcx, 116(%r14)
	movq	%rax, 108(%r14)
	movzwl	196(%r15,%rbp), %eax
	movw	%ax, 142(%r14)
	movq	180(%r15,%rbp), %rax
	movq	188(%r15,%rbp), %rcx
	movq	%rcx, 134(%r14)
	movq	%rax, 126(%r14)
	movzwl	214(%r15,%rbp), %eax
	movw	%ax, 160(%r14)
	movq	198(%r15,%rbp), %rax
	movq	206(%r15,%rbp), %rcx
	movq	%rcx, 152(%r14)
	movq	%rax, 144(%r14)
	movl	$180, %edx
	leaq	14500(%rsp), %r13
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%rbx
	movl	$198, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%rbx
	leaq	(%rsp,%rbp), %rdi
	addq	$3264, %rdi
	movl	$198, %edx
	movq	%r12, %rsi
	callq	*%rbx
	addq	$198, %rbp
	cmpq	$5544, %rbp
	jne	.LBB4_1
	leaq	344(%rsp), %rbx
	xorl	%r14d, %r14d
	movl	$324, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	5562(%r15), %eax
	movl	%eax, 16(%rsp)
	.p2align	4
.LBB4_3:
	movzwl	5582(%r15,%r14), %eax
	movw	%ax, 14516(%rsp,%r14)
	movq	5566(%r15,%r14), %rax
	movq	5574(%r15,%r14), %rcx
	movq	%rcx, 14508(%rsp,%r14)
	movq	%rax, 14500(%rsp,%r14)
	movq	5584(%r15,%r14), %rax
	movq	5592(%r15,%r14), %rcx
	movq	%rax, 14518(%rsp,%r14)
	movq	%rcx, 14526(%rsp,%r14)
	movzwl	5600(%r15,%r14), %eax
	movw	%ax, 14534(%rsp,%r14)
	movq	5602(%r15,%r14), %rax
	movq	5610(%r15,%r14), %rcx
	movq	%rax, 14536(%rsp,%r14)
	movq	%rcx, 14544(%rsp,%r14)
	movzwl	5618(%r15,%r14), %eax
	movw	%ax, 14552(%rsp,%r14)
	addq	$54, %r14
	cmpq	$1296, %r14
	jne	.LBB4_3
	leaq	672(%rsp), %r12
	leaq	14500(%rsp), %rsi
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	memcpy@GOTPCREL(%rip), %r14
	callq	*%r14
	movzwl	6878(%r15), %eax
	movw	%ax, 216(%rsp)
	movq	6862(%r15), %rax
	movq	6870(%r15), %rcx
	movq	%rcx, 208(%rsp)
	movq	%rax, 200(%rsp)
	movzwl	6896(%r15), %eax
	movw	%ax, 234(%rsp)
	movq	6880(%r15), %rax
	movq	6888(%r15), %rcx
	movq	%rcx, 226(%rsp)
	movq	%rax, 218(%rsp)
	movzwl	6914(%r15), %eax
	movw	%ax, 252(%rsp)
	movq	6898(%r15), %rax
	movq	6906(%r15), %rcx
	movq	%rcx, 244(%rsp)
	movq	%rax, 236(%rsp)
	movq	6916(%r15), %rax
	movq	6924(%r15), %rcx
	movq	%rax, 254(%rsp)
	movq	%rcx, 262(%rsp)
	movzwl	6932(%r15), %eax
	movw	%ax, 270(%rsp)
	movq	6934(%r15), %rax
	movq	6942(%r15), %rcx
	movq	%rcx, 280(%rsp)
	movzwl	6950(%r15), %ecx
	movw	%cx, 288(%rsp)
	movq	%rax, 272(%rsp)
	movq	6952(%r15), %rax
	movq	6960(%r15), %rcx
	movq	%rax, 290(%rsp)
	movq	%rcx, 298(%rsp)
	movzwl	6968(%r15), %eax
	movw	%ax, 306(%rsp)
	movq	6970(%r15), %rax
	movq	6978(%r15), %rcx
	movq	%rax, 308(%rsp)
	movq	%rcx, 316(%rsp)
	movzwl	6986(%r15), %eax
	movw	%ax, 324(%rsp)
	movq	6988(%r15), %rax
	movq	6996(%r15), %rcx
	movq	%rax, 326(%rsp)
	movzwl	7004(%r15), %eax
	movw	%ax, 342(%rsp)
	movq	%rcx, 334(%rsp)
	leaq	1968(%rsp), %r13
	movl	$1296, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	24432(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%r14
	leaq	13200(%rsp), %r13
	movl	$1296, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	10608(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%r14
	leaq	8808(%rsp), %rdi
	movl	$1296, %edx
	movq	%r12, %rsi
	callq	*%r14
	movl	7006(%r15), %r13d
	xorl	%eax, %eax
	.p2align	4
.LBB4_5:
	movzwl	7026(%r15,%rax), %ecx
	movw	%cx, 14516(%rsp,%rax)
	movq	7010(%r15,%rax), %rcx
	movq	7018(%r15,%rax), %rdx
	movq	%rdx, 14508(%rsp,%rax)
	movq	%rcx, 14500(%rsp,%rax)
	movq	7028(%r15,%rax), %rcx
	movq	7036(%r15,%rax), %rdx
	movq	%rcx, 14518(%rsp,%rax)
	movq	%rdx, 14526(%rsp,%rax)
	movzwl	7044(%r15,%rax), %ecx
	movw	%cx, 14534(%rsp,%rax)
	movq	7046(%r15,%rax), %rcx
	movq	7054(%r15,%rax), %rdx
	movq	%rcx, 14536(%rsp,%rax)
	movq	%rdx, 14544(%rsp,%rax)
	movzwl	7062(%r15,%rax), %ecx
	movw	%cx, 14552(%rsp,%rax)
	addq	$54, %rax
	cmpq	$1296, %rax
	jne	.LBB4_5
	leaq	672(%rsp), %r12
	leaq	14500(%rsp), %rsi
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
	movw	%ax, 378(%rsp)
	movq	8324(%r15), %rax
	movq	8332(%r15), %rcx
	movq	%rcx, 370(%rsp)
	movq	%rax, 362(%rsp)
	movzwl	8358(%r15), %eax
	movw	%ax, 396(%rsp)
	movq	8342(%r15), %rax
	movq	8350(%r15), %rcx
	movq	%rcx, 388(%rsp)
	movq	%rax, 380(%rsp)
	movzwl	8376(%r15), %eax
	movw	%ax, 414(%rsp)
	movq	8360(%r15), %rax
	movq	8368(%r15), %rcx
	movq	%rcx, 406(%rsp)
	movq	%rax, 398(%rsp)
	movq	8378(%r15), %rax
	movq	8386(%r15), %rcx
	movq	%rax, 416(%rsp)
	movq	%rcx, 424(%rsp)
	movzwl	8394(%r15), %eax
	movw	%ax, 432(%rsp)
	movq	8396(%r15), %rax
	movq	8404(%r15), %rcx
	movq	%rax, 434(%rsp)
	movq	%rcx, 442(%rsp)
	movzwl	8412(%r15), %eax
	movw	%ax, 450(%rsp)
	movq	8414(%r15), %rax
	movq	8422(%r15), %rcx
	movq	%rax, 452(%rsp)
	movq	%rcx, 460(%rsp)
	movzwl	8430(%r15), %eax
	movw	%ax, 468(%rsp)
	movq	8432(%r15), %rax
	movq	8440(%r15), %rcx
	movq	%rax, 470(%rsp)
	movq	%rcx, 478(%rsp)
	movzwl	8448(%r15), %eax
	movw	%ax, 486(%rsp)
	leaq	1968(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	24432(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%r14
	leaq	13200(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%r14
	leaq	10608(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%r14
	leaq	11904(%rsp), %rdi
	movl	$1296, %edx
	movq	%r12, %rsi
	callq	*%r14
	movl	8450(%r15), %r14d
	xorl	%eax, %eax
	.p2align	4
.LBB4_7:
	movzwl	8470(%r15,%rax), %ecx
	movw	%cx, 14516(%rsp,%rax)
	movq	8454(%r15,%rax), %rcx
	movq	8462(%r15,%rax), %rdx
	movq	%rdx, 14508(%rsp,%rax)
	movq	%rcx, 14500(%rsp,%rax)
	movq	8472(%r15,%rax), %rcx
	movq	8480(%r15,%rax), %rdx
	movq	%rcx, 14518(%rsp,%rax)
	movq	%rdx, 14526(%rsp,%rax)
	movzwl	8488(%r15,%rax), %ecx
	movw	%cx, 14534(%rsp,%rax)
	movq	8490(%r15,%rax), %rcx
	movq	8498(%r15,%rax), %rdx
	movq	%rcx, 14536(%rsp,%rax)
	movq	%rdx, 14544(%rsp,%rax)
	movzwl	8506(%r15,%rax), %ecx
	movw	%cx, 14552(%rsp,%rax)
	addq	$54, %rax
	cmpq	$1296, %rax
	jne	.LBB4_7
	leaq	672(%rsp), %rbx
	leaq	14500(%rsp), %rsi
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	memcpy@GOTPCREL(%rip), %rbp
	callq	*%rbp
	movzwl	9766(%r15), %eax
	movw	%ax, 504(%rsp)
	movq	9750(%r15), %rax
	movq	9758(%r15), %rcx
	movq	%rcx, 496(%rsp)
	movq	%rax, 488(%rsp)
	movzwl	9784(%r15), %eax
	movw	%ax, 522(%rsp)
	movq	9768(%r15), %rax
	movq	9776(%r15), %rcx
	movq	%rcx, 514(%rsp)
	movq	%rax, 506(%rsp)
	movzwl	9802(%r15), %eax
	movw	%ax, 540(%rsp)
	movq	9786(%r15), %rax
	movq	9794(%r15), %rcx
	movq	%rcx, 532(%rsp)
	movq	%rax, 524(%rsp)
	movq	9804(%r15), %rax
	movq	9812(%r15), %rcx
	movq	%rax, 542(%rsp)
	movq	%rcx, 550(%rsp)
	movzwl	9820(%r15), %eax
	movw	%ax, 558(%rsp)
	movq	9822(%r15), %rax
	movq	9830(%r15), %rcx
	movq	%rcx, 568(%rsp)
	movzwl	9838(%r15), %ecx
	movw	%cx, 576(%rsp)
	movq	%rax, 560(%rsp)
	movq	9840(%r15), %rax
	movq	9848(%r15), %rcx
	movq	%rax, 578(%rsp)
	movq	%rcx, 586(%rsp)
	movzwl	9856(%r15), %eax
	movw	%ax, 594(%rsp)
	movq	9858(%r15), %rax
	movq	9866(%r15), %rcx
	movq	%rax, 596(%rsp)
	movq	%rcx, 604(%rsp)
	movzwl	9874(%r15), %eax
	movw	%ax, 612(%rsp)
	movq	9876(%r15), %rax
	movq	9884(%r15), %rcx
	movq	%rax, 614(%rsp)
	movzwl	9892(%r15), %eax
	movw	%ax, 630(%rsp)
	movq	%rcx, 622(%rsp)
	movzwl	9910(%r15), %eax
	movw	%ax, 648(%rsp)
	movq	9894(%r15), %rax
	movq	9902(%r15), %rcx
	movq	%rcx, 640(%rsp)
	movq	%rax, 632(%rsp)
	bswapl	%r13d
	movl	%r13d, 8(%rsp)
	movl	16(%rsp), %r13d
	bswapl	%r13d
	movq	9912(%r15), %rax
	movq	9920(%r15), %rcx
	movq	%rax, 650(%rsp)
	movq	%rcx, 658(%rsp)
	movzwl	9928(%r15), %eax
	movw	%ax, 666(%rsp)
	bswapl	%r14d
	leaq	1968(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%rbp
	leaq	24432(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%rbp
	leaq	13200(%rsp), %r12
	movl	$1296, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	*%rbp
	leaq	10608(%rsp), %rbx
	movl	$1296, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	*%rbp
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rax, 24412(%rsp)
	movq	%rcx, 24420(%rsp)
	movzwl	16(%r15), %eax
	movw	%ax, 24428(%rsp)
	leaq	14500(%rsp), %rdi
	leaq	3264(%rsp), %rsi
	movl	$5544, %edx
	callq	*%rbp
	leaq	20044(%rsp), %rdi
	leaq	8808(%rsp), %rsi
	movl	$1296, %edx
	callq	*%rbp
	movl	%r13d, 21340(%rsp)
	leaq	21344(%rsp), %rdi
	leaq	11904(%rsp), %rsi
	movl	$1296, %edx
	callq	*%rbp
	movl	8(%rsp), %eax
	movl	%eax, 22640(%rsp)
	leaq	22644(%rsp), %rdi
	movl	$1296, %edx
	movq	%rbx, %rsi
	callq	*%rbp
	movl	%r14d, 23940(%rsp)
	leaq	23944(%rsp), %rdi
	leaq	200(%rsp), %rsi
	movl	$468, %edx
	callq	*%rbp
	movzwl	16(%r15), %eax
	movw	%ax, 3280(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 3272(%rsp)
	movq	%rax, 3264(%rsp)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rax, 3282(%rsp)
	movq	%rcx, 3290(%rsp)
	movzwl	40(%rsp), %eax
	movw	%ax, 3298(%rsp)
	leaq	42(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 3300(%rsp)
	movq	%rcx, 3308(%rsp)
	movzwl	16(%rdx), %eax
	movw	%ax, 3316(%rsp)
	movabsq	$5788091310693689344, %rax
	movq	%rax, 3318(%rsp)
	movabsq	$3561848484582541640, %rax
	movq	%rax, 3326(%rsp)
	movabsq	$3543831727953164856, %rax
	movq	%rax, 3334(%rsp)
	movabsq	$3472663681671313968, %rax
	movq	%rax, 3342(%rsp)
	movabsq	$3554521219689903930, %rax
	movq	%rax, 3350(%rsp)
	movw	$12852, 3358(%rsp)
	movq	(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 3360(%rsp)
	movq	%rcx, 3368(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 3376(%rsp)
	movq	24(%rdx), %rax
	movq	%rax, 3384(%rsp)
	movl	32(%rdx), %eax
	movl	%eax, 3392(%rsp)
	leaq	672(%rsp), %r15
	leaq	3264(%rsp), %rsi
	movl	$132, %edx
	movq	%r15, %rdi
	callq	*%rbp
	leaq	3264(%rsp), %rbx
	xorl	%r14d, %r14d
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$132, %edx
	movq	%rbx, %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1968(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	leaq	.Lanon.cb197ab33080babb539ef87787977ec7.6(%rip), %rsi
	movl	$1, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	10608(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movl	10608(%rsp), %eax
	movl	10611(%rsp), %ecx
	movl	%ecx, 2003(%rsp)
	movl	%eax, 2000(%rsp)
	.p2align	4
.LBB4_9:
	movq	%rbx, (%rsp)
	movq	%r14, %rax
	shrq	$3, %rax
	leaq	2(%r14), %rsi
	movq	%rsi, %r12
	shrq	$3, %r12
	leaq	4(%r14), %rdx
	movq	%rdx, %r15
	shrq	$3, %r15
	leaq	6(%r14), %r10
	movq	%r10, %r11
	shrq	$3, %r11
	leaq	8(%r14), %r9
	shrq	$3, %r9
	leaq	9(%r14), %rdi
	movq	%rdi, %r8
	shrq	$3, %r8
	movzbl	1968(%rsp,%rax), %ebp
	movl	%r14d, %r13d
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
	movzbl	1968(%rsp,%r12), %r12d
	andb	$6, %sil
	xorb	$7, %sil
	movl	%esi, %ecx
	shrb	%cl, %r12b
	orb	%bl, %bpl
	shlb	$2, %bpl
	addb	%r12b, %r12b
	andb	$2, %r12b
	orb	%bpl, %r12b
	leaq	3(%r14), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	notb	%cl
	movzbl	1968(%rsp,%rsi), %esi
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %esi
	setb	%sil
	orb	%r12b, %sil
	shlb	$2, %sil
	movzbl	1968(%rsp,%r15), %ebx
	andb	$6, %dl
	xorb	$7, %dl
	movl	%edx, %ecx
	shrb	%cl, %bl
	addb	%bl, %bl
	andb	$2, %bl
	orb	%sil, %bl
	leaq	5(%r14), %rcx
	movq	%rcx, %rdx
	shrq	$3, %rdx
	notb	%cl
	movzbl	1968(%rsp,%rdx), %edx
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %edx
	setb	%cl
	orb	%bl, %cl
	movq	(%rsp), %rbx
	addb	%cl, %cl
	andb	$6, %r10b
	xorb	$7, %r10b
	movzbl	1968(%rsp,%r11), %edx
	movzbl	%r10b, %esi
	btl	%esi, %edx
	setb	%dl
	orb	%cl, %dl
	movzbl	%dl, %edx
	leaq	7(%r14), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	movzbl	1968(%rsp,%rsi), %esi
	notb	%cl
	andb	$6, %cl
	shrq	%cl, %rsi
	andl	$1, %esi
	addl	%esi, %esi
	leal	(%rsi,%rdx,4), %ecx
	movzbl	1968(%rsp,%r9), %edx
	movzbl	%al, %eax
	xorl	%esi, %esi
	btl	%eax, %edx
	setb	%sil
	orl	%ecx, %esi
	movzbl	1968(%rsp,%r8), %eax
	notb	%dil
	movzbl	%dil, %ecx
	andl	$6, %ecx
	xorl	%edx, %edx
	btl	%ecx, %eax
	setb	%dl
	leaq	(%rdx,%rsi,2), %rax
	movq	%rax, (%rbx)
	addq	$10, %r14
	addq	$8, %rbx
	cmpq	$280, %r14
	jne	.LBB4_9
	leaq	10616(%rsp), %rdi
	movzbl	2004(%rsp), %edx
	movzbl	2005(%rsp), %eax
	movzbl	2006(%rsp), %r14d
	movzbl	2003(%rsp), %ecx
	shll	$16, %ecx
	shll	$8, %edx
	orl	%ecx, %edx
	orl	%eax, %edx
	shll	$8, %edx
	movq	%rdx, 128(%rsp)
	movl	%edx, %ebx
	andl	$67108608, %ebx
	leaq	(%rbx,%r14), %rax
	movq	%rax, 10608(%rsp)
	leaq	3264(%rsp), %rbp
	movl	$224, %edx
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbx, 136(%rsp)
	shrl	$8, %ebx
	movq	%rbx, 152(%rsp)
	movq	%rbx, %r15
	bswapq	%r15
	movq	%r14, 144(%rsp)
	movl	%r14d, %r12d
	shll	$24, %r12d
	xorl	%r13d, %r13d
	leaq	672(%rsp), %rbx
	movq	memcpy@GOTPCREL(%rip), %r14
	movq	%r15, 160(%rsp)
	movl	%r12d, 124(%rsp)
.LBB4_11:
	movq	10616(%rsp,%r13,8), %rcx
	imulq	$198, %r13, %rax
	leaq	(%rsp,%rax), %rdx
	addq	$14500, %rdx
	movq	%rdx, 176(%rsp)
	addq	%rsp, %rax
	addq	$14680, %rax
	movq	%rax, (%rsp)
	movl	%r13d, %eax
	shll	$10, %eax
	movq	%rcx, 184(%rsp)
	orl	%ecx, %eax
	bswapl	%eax
	movb	$0, 1968(%rsp)
	movq	%r15, 1969(%rsp)
	movb	$3, 1977(%rsp)
	movl	%r12d, 1978(%rsp)
	movl	$0, 1982(%rsp)
	movl	%eax, 1986(%rsp)
	movl	$344, %edx
	movq	%rbp, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbp, %rdi
	leaq	24(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbp, %rdi
	leaq	1968(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	callq	*%r14
	movl	$18, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	8808(%rsp), %rdi
	leaq	672(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%r9d, %r9d
	movq	%r13, 168(%rsp)
	.p2align	4
.LBB4_12:
	leaq	(%r9,%r9,8), %rax
	movq	176(%rsp), %rcx
	leaq	(%rcx,%rax,2), %rax
	movzwl	8824(%rsp), %ecx
	movw	%cx, 24448(%rsp)
	movq	8808(%rsp), %rcx
	movq	8816(%rsp), %rdx
	movq	%rdx, 24440(%rsp)
	movq	184(%rsp), %r8
	btq	%r9, %r8
	movq	%rax, %rdx
	leaq	24432(%rsp), %rsi
	cmovaeq	%rsi, %rdx
	cmovbq	%rsi, %rax
	movq	%rcx, 24432(%rsp)
	movzwl	16(%rdx), %ecx
	movw	%cx, 13216(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 13208(%rsp)
	movq	%rcx, 13200(%rsp)
	movzwl	16(%rax), %ecx
	leaq	13218(%rsp), %rdi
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
	movq	%r9, 192(%rsp)
	subb	%r9b, %cl
	movl	%r13d, %edx
	shll	%cl, %edx
	orl	%esi, %edx
	bswapl	%eax
	bswapl	%edx
	movb	$0, 11904(%rsp)
	movq	%r15, 11905(%rsp)
	movb	$3, 11913(%rsp)
	movl	%r12d, 11914(%rsp)
	movl	%eax, 11918(%rsp)
	movl	%edx, 11922(%rsp)
	movl	$344, %edx
	movq	%rbp, %rdi
	xorl	%esi, %esi
	callq	*%rbx
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	leaq	3464(%rsp), %rdx
	movq	%rax, (%rdx)
	movq	%rcx, 8(%rdx)
	movzwl	40(%rsp), %eax
	movw	%ax, 16(%rdx)
	movq	3600(%rsp), %rdi
	addq	$18, %rdi
	movq	%rdi, 3600(%rsp)
	cmpq	$136, %rdi
	jne	.LBB4_14
	movq	3464(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	3472(%rsp), %rcx
	movq	3480(%rsp), %rdx
	movq	3488(%rsp), %rsi
	movq	3496(%rsp), %rdi
	movq	3504(%rsp), %r8
	movq	3512(%rsp), %r9
	movq	3520(%rsp), %r10
	movq	3528(%rsp), %r11
	movq	3536(%rsp), %rbx
	movq	3544(%rsp), %r12
	movq	3552(%rsp), %r13
	movq	3560(%rsp), %rbp
	movq	3568(%rsp), %r15
	movq	3576(%rsp), %rax
	movq	%rax, (%rsp)
	movq	3584(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	3592(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 3264(%rsp)
	xorq	%rcx, 3272(%rsp)
	xorq	%rdx, 3280(%rsp)
	xorq	%rsi, 3288(%rsp)
	xorq	%rdi, 3296(%rsp)
	xorq	%r8, 3304(%rsp)
	xorq	%r9, 3312(%rsp)
	xorq	%r10, 3320(%rsp)
	xorq	%r11, 3328(%rsp)
	xorq	%rbx, 3336(%rsp)
	xorq	%r12, 3344(%rsp)
	xorq	%r13, 3352(%rsp)
	xorq	%rbp, 3360(%rsp)
	leaq	3264(%rsp), %rbp
	xorq	%r15, 3368(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 3376(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 3384(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 3392(%rsp)
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3600(%rsp)
	xorl	%edi, %edi
.LBB4_14:
	movl	$22, %ebx
	leaq	11904(%rsp), %r13
	leaq	1968(%rsp), %r15
	jmp	.LBB4_15
	.p2align	4
.LBB4_19:
	subq	%r12, %rbx
	addq	%r12, %r13
	testq	%rbx, %rbx
	je	.LBB4_20
.LBB4_15:
	movl	$136, %r12d
	subq	%rdi, %r12
	cmpq	%r12, %rbx
	cmovbq	%rbx, %r12
	leaq	(%r12,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB4_53
	cmpq	$137, %rsi
	jae	.LBB4_53
	leaq	3464(%rsp), %rax
	addq	%rax, %rdi
	movq	%r13, %rsi
	movq	%r12, %rdx
	callq	*%r14
	movq	3600(%rsp), %rdi
	addq	%r12, %rdi
	movq	%rdi, 3600(%rsp)
	cmpq	$136, %rdi
	jne	.LBB4_19
	movq	3464(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	3472(%rsp), %rcx
	movq	3480(%rsp), %rdx
	movq	3488(%rsp), %rsi
	movq	3496(%rsp), %rdi
	movq	3504(%rsp), %r8
	movq	3512(%rsp), %r9
	movq	3520(%rsp), %r10
	movq	3528(%rsp), %r11
	movq	3536(%rsp), %rbp
	movq	3544(%rsp), %r15
	movq	3552(%rsp), %r14
	movq	3560(%rsp), %rax
	movq	%rax, (%rsp)
	movq	3568(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	3576(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	3584(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	3592(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 3264(%rsp)
	xorq	%rcx, 3272(%rsp)
	xorq	%rdx, 3280(%rsp)
	xorq	%rsi, 3288(%rsp)
	xorq	%rdi, 3296(%rsp)
	xorq	%r8, 3304(%rsp)
	xorq	%r9, 3312(%rsp)
	xorq	%r10, 3320(%rsp)
	xorq	%r11, 3328(%rsp)
	xorq	%rbp, 3336(%rsp)
	leaq	3264(%rsp), %rbp
	xorq	%r15, 3344(%rsp)
	leaq	1968(%rsp), %r15
	xorq	%r14, 3352(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r14
	movq	(%rsp), %rax
	xorq	%rax, 3360(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 3368(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 3376(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 3384(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 3392(%rsp)
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3600(%rsp)
	xorl	%edi, %edi
	jmp	.LBB4_19
	.p2align	4
.LBB4_20:
	movl	$344, %edx
	leaq	672(%rsp), %rdi
	movq	%rbp, %rsi
	callq	*%r14
	movl	$36, %ebx
	movq	1008(%rsp), %r12
	leaq	13200(%rsp), %r13
	jmp	.LBB4_21
	.p2align	4
.LBB4_25:
	subq	%rbp, %rbx
	addq	%rbp, %r13
	testq	%rbx, %rbx
	je	.LBB4_26
.LBB4_21:
	movl	$136, %ebp
	subq	%r12, %rbp
	cmpq	%rbp, %rbx
	cmovbq	%rbx, %rbp
	leaq	(%r12,%rbp), %rsi
	cmpq	%r12, %rsi
	jb	.LBB4_54
	cmpq	$137, %rsi
	jae	.LBB4_54
	leaq	872(%rsp), %rax
	addq	%rax, %r12
	movq	%r12, %rdi
	movq	%r13, %rsi
	movq	%rbp, %rdx
	callq	*%r14
	movq	1008(%rsp), %r12
	addq	%rbp, %r12
	movq	%r12, 1008(%rsp)
	cmpq	$136, %r12
	jne	.LBB4_25
	movq	872(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	880(%rsp), %rcx
	movq	888(%rsp), %rdx
	movq	896(%rsp), %rsi
	movq	904(%rsp), %rdi
	movq	912(%rsp), %r8
	movq	920(%rsp), %r9
	movq	928(%rsp), %r10
	movq	936(%rsp), %r11
	movq	944(%rsp), %r14
	movq	952(%rsp), %r15
	movq	960(%rsp), %r12
	movq	968(%rsp), %rax
	movq	%rax, (%rsp)
	movq	976(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	984(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	992(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	1000(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 672(%rsp)
	xorq	%rcx, 680(%rsp)
	xorq	%rdx, 688(%rsp)
	xorq	%rsi, 696(%rsp)
	xorq	%rdi, 704(%rsp)
	xorq	%r8, 712(%rsp)
	xorq	%r9, 720(%rsp)
	xorq	%r10, 728(%rsp)
	xorq	%r11, 736(%rsp)
	xorq	%r14, 744(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r14
	xorq	%r15, 752(%rsp)
	leaq	1968(%rsp), %r15
	xorq	%r12, 760(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 768(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 776(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 784(%rsp)
	movq	112(%rsp), %rax
	xorq	%rax, 792(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 800(%rsp)
	leaq	672(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1008(%rsp)
	xorl	%r12d, %r12d
	jmp	.LBB4_25
	.p2align	4
.LBB4_26:
	movl	$200, %edx
	leaq	3264(%rsp), %rbp
	movq	%rbp, %rdi
	leaq	672(%rsp), %rsi
	callq	*%r14
	cmpq	$137, %r12
	jae	.LBB4_55
	movl	$136, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movq	%r15, %rdi
	leaq	872(%rsp), %rsi
	movq	%r12, %rdx
	callq	*%r14
	xorb	$1, 1968(%rsp,%r12)
	xorb	$-128, 2103(%rsp)
	movq	1968(%rsp), %rax
	xorq	%rax, 3264(%rsp)
	movq	1976(%rsp), %rax
	xorq	%rax, 3272(%rsp)
	movq	1984(%rsp), %rax
	xorq	%rax, 3280(%rsp)
	movq	1992(%rsp), %rax
	xorq	%rax, 3288(%rsp)
	movq	2000(%rsp), %rax
	xorq	%rax, 3296(%rsp)
	movq	2008(%rsp), %rax
	xorq	%rax, 3304(%rsp)
	movq	2016(%rsp), %rax
	xorq	%rax, 3312(%rsp)
	movq	2024(%rsp), %rax
	xorq	%rax, 3320(%rsp)
	movq	2032(%rsp), %rax
	xorq	%rax, 3328(%rsp)
	movq	2040(%rsp), %rax
	xorq	%rax, 3336(%rsp)
	movq	2048(%rsp), %rax
	xorq	%rax, 3344(%rsp)
	movq	2056(%rsp), %rax
	xorq	%rax, 3352(%rsp)
	movq	2064(%rsp), %rax
	xorq	%rax, 3360(%rsp)
	movq	2072(%rsp), %rax
	xorq	%rax, 3368(%rsp)
	movq	2080(%rsp), %rax
	xorq	%rax, 3376(%rsp)
	movq	2088(%rsp), %rax
	xorq	%rax, 3384(%rsp)
	movq	2096(%rsp), %rax
	xorq	%rax, 3392(%rsp)
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	3280(%rsp), %rax
	movq	%rax, 1984(%rsp)
	movq	3264(%rsp), %rcx
	movq	3272(%rsp), %rdx
	movq	%rdx, 1976(%rsp)
	movq	%rcx, 1968(%rsp)
	movq	192(%rsp), %r9
	incq	%r9
	movq	%rcx, 8808(%rsp)
	movq	%rdx, 8816(%rsp)
	movw	%ax, 8824(%rsp)
	cmpq	$10, %r9
	movq	160(%rsp), %r15
	movl	124(%rsp), %r12d
	movq	168(%rsp), %r13
	jne	.LBB4_12
	movzwl	8824(%rsp), %eax
	movw	%ax, 3280(%rsp)
	movq	8808(%rsp), %rcx
	movq	8816(%rsp), %rdx
	movq	%rdx, 3272(%rsp)
	leaq	(%r13,%r13,8), %rsi
	movq	%rcx, 10104(%rsp,%rsi,2)
	movw	%ax, 10120(%rsp,%rsi,2)
	movq	%rdx, 10112(%rsp,%rsi,2)
	incq	%r13
	cmpq	$28, %r13
	leaq	672(%rsp), %rbx
	jne	.LBB4_11
	movb	$0, 3264(%rsp)
	movq	%r15, 3265(%rsp)
	movb	$4, 3273(%rsp)
	movl	%r12d, 3274(%rsp)
	movq	$0, 3278(%rsp)
	leaq	25728(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	24(%rsp), %rbx
	movl	$18, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	3264(%rsp), %rsi
	movl	$22, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	10104(%rsp), %rsi
	movl	$504, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	64(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	$0, 672(%rsp)
	movq	152(%rsp), %r12
	movq	%r12, 680(%rsp)
	movq	144(%rsp), %rax
	movl	%eax, 688(%rsp)
	movl	21340(%rsp), %r8d
	leaq	3264(%rsp), %rdi
	leaq	672(%rsp), %rdx
	movq	%rbx, %rsi
	movq	%r15, %rcx
	leaq	20044(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 3264(%rsp)
	jne	.LBB4_51
	leaq	3337(%rsp), %r15
	movzwl	16(%r15), %eax
	movw	%ax, 1984(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1976(%rsp)
	movq	%rax, 1968(%rsp)
	leaq	3264(%rsp), %rdi
	leaq	24(%rsp), %rbx
	leaq	672(%rsp), %r14
	leaq	1968(%rsp), %rcx
	movl	$8, %r9d
	movq	%rbx, %rsi
	leaq	23944(%rsp), %r8
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	3280(%rsp), %eax
	movw	%ax, 80(%rsp)
	movq	3264(%rsp), %rax
	movq	3272(%rsp), %rcx
	movq	%rcx, 72(%rsp)
	movq	%rax, 64(%rsp)
	movq	136(%rsp), %rcx
	shrl	$16, %ecx
	movzbl	%r12b, %eax
	movq	$1, 672(%rsp)
	movq	%rcx, 680(%rsp)
	movl	%eax, 688(%rsp)
	movl	22640(%rsp), %r8d
	leaq	3264(%rsp), %rdi
	leaq	64(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	21344(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 3264(%rsp)
	jne	.LBB4_51
	movzwl	16(%r15), %eax
	movw	%ax, 1984(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1976(%rsp)
	movq	%rax, 1968(%rsp)
	leaq	24088(%rsp), %r8
	leaq	3264(%rsp), %rdi
	leaq	24(%rsp), %rbx
	leaq	672(%rsp), %r14
	leaq	1968(%rsp), %rcx
	movl	$8, %r9d
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	3280(%rsp), %eax
	movw	%ax, 80(%rsp)
	movq	3264(%rsp), %rax
	movq	3272(%rsp), %rcx
	movq	%rcx, 72(%rsp)
	movq	%rax, 64(%rsp)
	movq	128(%rsp), %rax
	shrl	$16, %eax
	andl	$1023, %eax
	movq	$2, 672(%rsp)
	movq	$0, 680(%rsp)
	movl	%eax, 688(%rsp)
	movl	23940(%rsp), %r8d
	leaq	3264(%rsp), %rdi
	leaq	64(%rsp), %rcx
	movq	%rbx, %rsi
	movq	%r14, %rdx
	leaq	22644(%rsp), %r9
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	cmpb	$1, 3264(%rsp)
	jne	.LBB4_51
	movzwl	16(%r15), %eax
	movw	%ax, 1984(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 1976(%rsp)
	movq	%rax, 1968(%rsp)
	leaq	24232(%rsp), %r8
	leaq	3264(%rsp), %rdi
	leaq	24(%rsp), %rsi
	leaq	672(%rsp), %rdx
	leaq	1968(%rsp), %rcx
	movl	$10, %r9d
	callq	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	movzwl	3280(%rsp), %eax
	movw	%ax, 80(%rsp)
	movq	3264(%rsp), %rax
	movq	3272(%rsp), %rcx
	movq	%rcx, 72(%rsp)
	movq	%rax, 64(%rsp)
	cmpb	42(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	65(%rsp), %eax
	cmpb	43(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	66(%rsp), %eax
	cmpb	44(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	67(%rsp), %eax
	cmpb	45(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	68(%rsp), %eax
	cmpb	46(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	69(%rsp), %eax
	cmpb	47(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	70(%rsp), %eax
	cmpb	48(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	71(%rsp), %eax
	cmpb	49(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	72(%rsp), %eax
	cmpb	50(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	73(%rsp), %eax
	cmpb	51(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	74(%rsp), %eax
	cmpb	52(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	75(%rsp), %eax
	cmpb	53(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	76(%rsp), %eax
	cmpb	54(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	77(%rsp), %eax
	cmpb	55(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	78(%rsp), %eax
	cmpb	56(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	79(%rsp), %eax
	cmpb	57(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	80(%rsp), %eax
	cmpb	58(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movzbl	81(%rsp), %eax
	cmpb	59(%rsp), %al
	jne	.LBB4_51
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB4_52
.LBB4_53:
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_54:
	movq	%r12, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_55:
	xorl	%edi, %edi
	movq	%r12, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB4_51:
	xorl	%eax, %eax
.LBB4_52:
	addq	$26072, %rsp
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
	subq	$3432, %rsp
	.cfi_def_cfa_offset 7584
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	leaq	5292(%rsp), %rdi
	xorl	%r12d, %r12d
	movl	$1890, %ebp
	movl	$1890, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	1024(%rbx), %rax
	movq	%rax, 32(%rsp)
	movq	1032(%rbx), %rax
	movq	%rax, 120(%rsp)
	movq	1040(%rbx), %r15
	movq	1048(%rbx), %rax
	movq	%rax, 112(%rsp)
	movq	1056(%rbx), %r13
	movq	1064(%rbx), %rax
	movq	%rax, 24(%rsp)
	movq	1072(%rbx), %rax
	movq	%rax, 16(%rsp)
	movq	1080(%rbx), %rax
	movq	%rax, 8(%rsp)
	movq	1088(%rbx), %rax
	movq	%rax, (%rsp)
	movq	1096(%rbx), %rax
	movq	%rax, 40(%rsp)
	movl	1104(%rbx), %eax
	movl	%eax, 5288(%rsp)
	leaq	3392(%rsp), %r14
	.p2align	4
.LBB5_1:
	cmpq	$8, %rbp
	movl	$8, %edx
	cmovbq	%rbp, %rdx
	leaq	5292(%rsp,%r12,8), %rdi
	movq	1112(%rbx,%r12,8), %rax
	movq	%rax, 3392(%rsp)
	movq	%r14, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	cmpq	$236, %r12
	je	.LBB5_3
	movq	1120(%rbx,%r12,8), %rax
	movq	%rax, 5300(%rsp,%r12,8)
	addq	$2, %r12
	addq	$-16, %rbp
	jmp	.LBB5_1
.LBB5_3:
	leaq	66(%rsp), %rbx
	movq	%r15, %rax
	shrq	$16, %rax
	movq	%r15, %rcx
	shrq	$48, %rcx
	movw	%cx, 70(%rsp)
	movl	%eax, 66(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 72(%rsp)
	movl	%r13d, 80(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	120(%rsp), %rax
	movq	%rax, 56(%rsp)
	movw	%r15w, 64(%rsp)
	movl	5288(%rsp), %eax
	movl	%eax, %r8d
	movl	%eax, %r15d
	movl	$76, %ecx
	leaq	5310(%rsp), %rdx
	.p2align	4
.LBB5_4:
	movq	%rdx, %rax
	movzwl	16(%rdx), %edx
	movw	%dx, 2036(%rsp,%rcx)
	movq	(%rax), %rdx
	movq	8(%rax), %rsi
	movq	%rsi, 2028(%rsp,%rcx)
	movq	%rdx, 2020(%rsp,%rcx)
	movzwl	34(%rax), %edx
	movw	%dx, 2054(%rsp,%rcx)
	movq	18(%rax), %rdx
	movq	26(%rax), %rsi
	movq	%rsi, 2046(%rsp,%rcx)
	movq	%rdx, 2038(%rsp,%rcx)
	movzwl	52(%rax), %edx
	movw	%dx, 2072(%rsp,%rcx)
	movq	36(%rax), %rdx
	movq	44(%rax), %rsi
	movq	%rsi, 2064(%rsp,%rcx)
	movq	%rdx, 2056(%rsp,%rcx)
	leaq	72(%rax), %rdx
	movq	54(%rax), %rsi
	movq	62(%rax), %rdi
	movq	%rsi, 2074(%rsp,%rcx)
	movq	%rdi, 2082(%rsp,%rcx)
	movzwl	70(%rax), %esi
	movw	%si, 2090(%rsp,%rcx)
	addq	$72, %rcx
	cmpq	$1372, %rcx
	jne	.LBB5_4
	movzwl	16(%rdx), %ecx
	movw	%cx, 712(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 704(%rsp)
	movq	%rcx, 696(%rsp)
	movzwl	106(%rax), %ecx
	movw	%cx, 730(%rsp)
	movq	90(%rax), %rcx
	movq	98(%rax), %rdx
	movq	%rdx, 722(%rsp)
	movq	%rcx, 714(%rsp)
	movzwl	124(%rax), %ecx
	movw	%cx, 748(%rsp)
	movq	108(%rax), %rcx
	movq	116(%rax), %rdx
	movq	%rdx, 740(%rsp)
	movq	%rcx, 732(%rsp)
	movq	126(%rax), %rcx
	movq	134(%rax), %rdx
	movq	%rcx, 750(%rsp)
	movq	%rdx, 758(%rsp)
	movzwl	142(%rax), %ecx
	movw	%cx, 766(%rsp)
	movq	144(%rax), %rcx
	movq	152(%rax), %rdx
	movq	%rdx, 776(%rsp)
	movzwl	160(%rax), %edx
	movw	%dx, 784(%rsp)
	movq	%rcx, 768(%rsp)
	movq	162(%rax), %rcx
	movq	170(%rax), %rdx
	movq	%rcx, 786(%rsp)
	movq	%rdx, 794(%rsp)
	movzwl	178(%rax), %ecx
	movw	%cx, 802(%rsp)
	movq	180(%rax), %rcx
	movq	188(%rax), %rdx
	movq	%rcx, 804(%rsp)
	movq	%rdx, 812(%rsp)
	movzwl	196(%rax), %ecx
	movw	%cx, 820(%rsp)
	movq	198(%rax), %rcx
	movq	206(%rax), %rdx
	movq	%rcx, 822(%rsp)
	movzwl	214(%rax), %ecx
	movw	%cx, 838(%rsp)
	movq	%rdx, 830(%rsp)
	movzwl	232(%rax), %ecx
	movw	%cx, 856(%rsp)
	movq	216(%rax), %rcx
	movq	224(%rax), %rdx
	movq	%rdx, 848(%rsp)
	movq	%rcx, 840(%rsp)
	movq	234(%rax), %rcx
	movq	242(%rax), %rdx
	movq	%rcx, 858(%rsp)
	movq	%rdx, 866(%rsp)
	movzwl	250(%rax), %ecx
	movw	%cx, 874(%rsp)
	movq	252(%rax), %rcx
	movq	260(%rax), %rdx
	movq	%rcx, 876(%rsp)
	movq	%rdx, 884(%rsp)
	movzwl	268(%rax), %ecx
	movw	%cx, 892(%rsp)
	movq	270(%rax), %rcx
	movq	278(%rax), %rdx
	movq	%rcx, 894(%rsp)
	movq	%rdx, 902(%rsp)
	movzwl	286(%rax), %ecx
	movw	%cx, 910(%rsp)
	movq	288(%rax), %rcx
	movq	296(%rax), %rdx
	movq	%rcx, 912(%rsp)
	movq	%rdx, 920(%rsp)
	movzwl	304(%rax), %ecx
	movw	%cx, 928(%rsp)
	movq	306(%rax), %rcx
	movq	314(%rax), %rdx
	movq	%rcx, 930(%rsp)
	movzwl	322(%rax), %ecx
	movw	%cx, 946(%rsp)
	movq	%rdx, 938(%rsp)
	movzwl	340(%rax), %ecx
	movw	%cx, 964(%rsp)
	movq	324(%rax), %rcx
	movq	332(%rax), %rdx
	movq	%rdx, 956(%rsp)
	movq	%rcx, 948(%rsp)
	movq	342(%rax), %rcx
	movq	350(%rax), %rdx
	movq	%rcx, 966(%rsp)
	movq	%rdx, 974(%rsp)
	movzwl	358(%rax), %ecx
	movw	%cx, 982(%rsp)
	movq	360(%rax), %rcx
	movq	368(%rax), %rdx
	movq	%rcx, 984(%rsp)
	movq	%rdx, 992(%rsp)
	movzwl	376(%rax), %ecx
	movw	%cx, 1000(%rsp)
	movq	378(%rax), %rcx
	movq	386(%rax), %rdx
	movq	%rcx, 1002(%rsp)
	movq	%rdx, 1010(%rsp)
	movzwl	394(%rax), %ecx
	movw	%cx, 1018(%rsp)
	movq	396(%rax), %rcx
	movq	404(%rax), %rdx
	movq	%rcx, 1020(%rsp)
	movq	%rdx, 1028(%rsp)
	movzwl	412(%rax), %ecx
	movw	%cx, 1036(%rsp)
	movq	414(%rax), %rcx
	movq	422(%rax), %rdx
	movq	%rcx, 1038(%rsp)
	movzwl	430(%rax), %ecx
	movw	%cx, 1054(%rsp)
	movq	%rdx, 1046(%rsp)
	movzwl	448(%rax), %ecx
	movw	%cx, 1072(%rsp)
	movq	432(%rax), %rcx
	movq	440(%rax), %rdx
	movq	%rdx, 1064(%rsp)
	movq	%rcx, 1056(%rsp)
	movq	450(%rax), %rcx
	movq	458(%rax), %rdx
	movq	%rcx, 1074(%rsp)
	movq	%rdx, 1082(%rsp)
	movzwl	466(%rax), %ecx
	movw	%cx, 1090(%rsp)
	movq	468(%rax), %rcx
	movq	476(%rax), %rdx
	movq	%rcx, 1092(%rsp)
	movq	%rdx, 1100(%rsp)
	movzwl	484(%rax), %ecx
	movw	%cx, 1108(%rsp)
	movq	486(%rax), %rcx
	movq	494(%rax), %rdx
	movq	%rcx, 1110(%rsp)
	movq	%rdx, 1118(%rsp)
	movzwl	502(%rax), %ecx
	movw	%cx, 1126(%rsp)
	movq	504(%rax), %rcx
	movq	512(%rax), %rdx
	movq	%rcx, 1128(%rsp)
	movq	%rdx, 1136(%rsp)
	movzwl	520(%rax), %ecx
	movw	%cx, 1144(%rsp)
	movq	522(%rax), %rcx
	movq	530(%rax), %rdx
	movq	%rcx, 1146(%rsp)
	movzwl	538(%rax), %ecx
	movw	%cx, 1162(%rsp)
	movq	%rdx, 1154(%rsp)
	movzwl	556(%rax), %ecx
	movw	%cx, 1180(%rsp)
	movq	540(%rax), %rcx
	movq	548(%rax), %rdx
	movq	%rdx, 1172(%rsp)
	movq	%rcx, 1164(%rsp)
	movq	558(%rax), %rcx
	movq	566(%rax), %rdx
	movq	%rcx, 1182(%rsp)
	movq	%rdx, 1190(%rsp)
	movzwl	574(%rax), %ecx
	movw	%cx, 1198(%rsp)
	movq	576(%rax), %rcx
	movq	584(%rax), %rdx
	movq	%rcx, 1200(%rsp)
	movq	%rdx, 1208(%rsp)
	movzwl	592(%rax), %ecx
	movw	%cx, 1216(%rsp)
	movq	594(%rax), %rcx
	movq	602(%rax), %rdx
	movq	%rcx, 1218(%rsp)
	movq	%rdx, 1226(%rsp)
	movzwl	610(%rax), %ecx
	movw	%cx, 1234(%rsp)
	movq	612(%rax), %rcx
	movq	620(%rax), %rdx
	movq	%rcx, 1236(%rsp)
	movq	%rdx, 1244(%rsp)
	movzwl	628(%rax), %ecx
	movw	%cx, 1252(%rsp)
	movq	630(%rax), %rcx
	movq	638(%rax), %rdx
	movq	%rcx, 1254(%rsp)
	movzwl	646(%rax), %eax
	movw	%ax, 1270(%rsp)
	movq	%rdx, 1262(%rsp)
	movl	%r8d, %ebp
	movl	%r8d, 5264(%rsp)
	leaq	5292(%rsp), %r14
	movzwl	16(%r14), %eax
	movw	%ax, 5284(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rax, 5268(%rsp)
	movq	%rcx, 5276(%rsp)
	leaq	3968(%rsp), %rdi
	leaq	2096(%rsp), %rsi
	movl	$1296, %edx
	movq	memcpy@GOTPCREL(%rip), %r13
	callq	*%r13
	leaq	3392(%rsp), %r12
	leaq	696(%rsp), %rsi
	movl	$576, %edx
	movq	%r12, %rdi
	callq	*%r13
	movzwl	16(%r14), %eax
	movw	%ax, 712(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 704(%rsp)
	movq	%rax, 696(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rax, 714(%rsp)
	movq	%rcx, 722(%rsp)
	movzwl	16(%rbx), %eax
	movw	%ax, 730(%rsp)
	movzwl	64(%rsp), %eax
	movw	%ax, 748(%rsp)
	movq	48(%rsp), %rax
	movq	56(%rsp), %rcx
	movq	%rcx, 740(%rsp)
	movq	%rax, 732(%rsp)
	movabsq	$3618490793326162483, %rax
	movq	%rax, 766(%rsp)
	movabsq	$7510377113547592531, %rax
	movq	%rax, 758(%rsp)
	movabsq	$5573325903463455232, %rax
	movq	%rax, 750(%rsp)
	movl	$926167380, 774(%rsp)
	bswapl	%ebp
	leaq	2096(%rsp), %rbx
	leaq	696(%rsp), %rsi
	movl	$82, %edx
	movq	%rbx, %rdi
	callq	*%r13
	movq	24(%rsp), %rax
	movq	%rax, 2178(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 2186(%rsp)
	movq	8(%rsp), %rax
	movq	%rax, 2194(%rsp)
	movq	(%rsp), %rax
	movq	%rax, 2202(%rsp)
	movq	40(%rsp), %rax
	movl	%eax, 2210(%rsp)
	movl	%ebp, 112(%rsp)
	movl	%ebp, 2214(%rsp)
	leaq	352(%rsp), %rdi
	movl	$122, %edx
	movq	%rbx, %rsi
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	movq	352(%rsp), %rbx
	movq	360(%rsp), %r9
	movl	368(%rsp), %esi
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
	movl	%eax, 160(%rsp)
	movq	%r15, 200(%rsp)
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB5_7:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	352(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 2024(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 2025(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$72, %rsi
	jne	.LBB5_7
	xorl	%eax, %eax
	movq	memset@GOTPCREL(%rip), %r14
	leaq	66(%rsp), %r15
	jmp	.LBB5_10
	.p2align	4
.LBB5_9:
	movzwl	104(%rsp), %eax
	movw	%ax, 712(%rsp)
	movq	88(%rsp), %rcx
	movq	96(%rsp), %rdx
	movq	%rdx, 704(%rsp)
	movq	208(%rsp), %rsi
	movq	%rcx, 2096(%rsp,%rsi,2)
	movw	%ax, 2112(%rsp,%rsi,2)
	movq	%rdx, 2104(%rsp,%rsi,2)
	movq	168(%rsp), %rax
	incq	%rax
	cmpq	$72, %rax
	je	.LBB5_32
.LBB5_10:
	movzbl	2024(%rsp,%rax), %esi
	movq	%rax, 168(%rsp)
	leaq	(%rax,%rax,8), %rdx
	leaq	3968(%rsp), %rcx
	movzwl	16(%rcx,%rdx,2), %eax
	movw	%ax, 104(%rsp)
	movq	(%rcx,%rdx,2), %rax
	movq	%rdx, 208(%rsp)
	movq	8(%rcx,%rdx,2), %rcx
	movq	%rcx, 96(%rsp)
	movq	%rax, 88(%rsp)
	cmpq	$2, %rsi
	leaq	696(%rsp), %rbx
	ja	.LBB5_9
	movq	168(%rsp), %rax
	bswapl	%eax
	movl	%eax, 164(%rsp)
	.p2align	4
.LBB5_12:
	movzwl	104(%rsp), %eax
	movw	%ax, 2008(%rsp)
	movq	88(%rsp), %rax
	movq	96(%rsp), %rcx
	movq	%rcx, 2000(%rsp)
	movq	%rax, 1992(%rsp)
	movq	%rsi, 2016(%rsp)
	movq	%rsi, 120(%rsp)
	movl	%esi, %eax
	bswapl	%eax
	movb	$0, 178(%rsp)
	movq	$0, 179(%rsp)
	movb	$0, 187(%rsp)
	movl	112(%rsp), %ecx
	movl	%ecx, 188(%rsp)
	movl	164(%rsp), %ecx
	movl	%ecx, 192(%rsp)
	movl	%eax, 196(%rsp)
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*%r14
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	leaq	896(%rsp), %rdx
	movq	%rax, (%rdx)
	movq	%rcx, 8(%rdx)
	movzwl	16(%r15), %eax
	movw	%ax, 16(%rdx)
	movq	1032(%rsp), %rdi
	addq	$18, %rdi
	movq	%rdi, 1032(%rsp)
	cmpq	$136, %rdi
	movq	%rbx, %r12
	jne	.LBB5_14
	movq	896(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	904(%rsp), %rcx
	movq	912(%rsp), %rdx
	movq	920(%rsp), %rsi
	movq	928(%rsp), %rdi
	movq	936(%rsp), %r8
	movq	944(%rsp), %r9
	movq	952(%rsp), %r10
	movq	960(%rsp), %r11
	movq	968(%rsp), %rbx
	movq	976(%rsp), %r14
	movq	984(%rsp), %r15
	movq	992(%rsp), %r12
	movq	1000(%rsp), %rbp
	movq	1008(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	1016(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	1024(%rsp), %rax
	movq	%rax, (%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 696(%rsp)
	xorq	%rcx, 704(%rsp)
	xorq	%rdx, 712(%rsp)
	xorq	%rsi, 720(%rsp)
	xorq	%rdi, 728(%rsp)
	xorq	%r8, 736(%rsp)
	xorq	%r9, 744(%rsp)
	xorq	%r10, 752(%rsp)
	xorq	%r11, 760(%rsp)
	xorq	%rbx, 768(%rsp)
	xorq	%r14, 776(%rsp)
	xorq	%r15, 784(%rsp)
	xorq	%r12, 792(%rsp)
	leaq	696(%rsp), %r12
	xorq	%rbp, 800(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 808(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 816(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 824(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1032(%rsp)
	xorl	%edi, %edi
.LBB5_14:
	incq	120(%rsp)
	movl	$22, %r15d
	leaq	178(%rsp), %r14
	jmp	.LBB5_16
	.p2align	4
.LBB5_15:
	subq	%rbx, %r15
	addq	%rbx, %r14
	testq	%r15, %r15
	je	.LBB5_20
.LBB5_16:
	movl	$136, %ebx
	subq	%rdi, %rbx
	cmpq	%rbx, %r15
	cmovbq	%r15, %rbx
	leaq	(%rbx,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB5_30
	cmpq	$137, %rsi
	jae	.LBB5_30
	leaq	896(%rsp), %rax
	addq	%rax, %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	callq	*%r13
	movq	1032(%rsp), %rdi
	addq	%rbx, %rdi
	movq	%rdi, 1032(%rsp)
	cmpq	$136, %rdi
	jne	.LBB5_15
	movq	896(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	904(%rsp), %rcx
	movq	912(%rsp), %rdx
	movq	920(%rsp), %rsi
	movq	928(%rsp), %rdi
	movq	936(%rsp), %r8
	movq	944(%rsp), %r9
	movq	952(%rsp), %r10
	movq	960(%rsp), %r11
	movq	968(%rsp), %r12
	movq	976(%rsp), %r13
	movq	984(%rsp), %rbp
	movq	992(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	1000(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	1008(%rsp), %rax
	movq	%rax, (%rsp)
	movq	1016(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	1024(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	16(%rsp), %rax
	xorq	%rax, 696(%rsp)
	xorq	%rcx, 704(%rsp)
	xorq	%rdx, 712(%rsp)
	xorq	%rsi, 720(%rsp)
	xorq	%rdi, 728(%rsp)
	xorq	%r8, 736(%rsp)
	xorq	%r9, 744(%rsp)
	xorq	%r10, 752(%rsp)
	xorq	%r11, 760(%rsp)
	xorq	%r12, 768(%rsp)
	leaq	696(%rsp), %r12
	xorq	%r13, 776(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	xorq	%rbp, 784(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 792(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 800(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 808(%rsp)
	movq	40(%rsp), %rax
	xorq	%rax, 816(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 824(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1032(%rsp)
	xorl	%edi, %edi
	jmp	.LBB5_15
	.p2align	4
.LBB5_20:
	movl	$344, %edx
	leaq	352(%rsp), %rdi
	movq	%r12, %rsi
	callq	*%r13
	movl	$18, %r15d
	movq	688(%rsp), %rbx
	leaq	1992(%rsp), %r14
	jmp	.LBB5_22
	.p2align	4
.LBB5_21:
	subq	%r12, %r15
	addq	%r12, %r14
	testq	%r15, %r15
	je	.LBB5_26
.LBB5_22:
	movl	$136, %r12d
	subq	%rbx, %r12
	cmpq	%r12, %r15
	cmovbq	%r15, %r12
	leaq	(%r12,%rbx), %rsi
	cmpq	%rbx, %rsi
	jb	.LBB5_31
	cmpq	$137, %rsi
	jae	.LBB5_31
	leaq	552(%rsp), %rax
	addq	%rax, %rbx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	movq	%r12, %rdx
	callq	*%r13
	movq	688(%rsp), %rbx
	addq	%r12, %rbx
	movq	%rbx, 688(%rsp)
	cmpq	$136, %rbx
	jne	.LBB5_21
	movq	552(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	560(%rsp), %rcx
	movq	568(%rsp), %rdx
	movq	576(%rsp), %rsi
	movq	584(%rsp), %rdi
	movq	592(%rsp), %r8
	movq	600(%rsp), %r9
	movq	608(%rsp), %r10
	movq	616(%rsp), %r11
	movq	624(%rsp), %rbx
	movq	632(%rsp), %r13
	movq	640(%rsp), %rbp
	movq	648(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	656(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	664(%rsp), %rax
	movq	%rax, (%rsp)
	movq	672(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	680(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	16(%rsp), %rax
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
	xorq	%r13, 432(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	xorq	%rbp, 440(%rsp)
	movq	24(%rsp), %rax
	xorq	%rax, 448(%rsp)
	movq	8(%rsp), %rax
	xorq	%rax, 456(%rsp)
	movq	(%rsp), %rax
	xorq	%rax, 464(%rsp)
	movq	40(%rsp), %rax
	xorq	%rax, 472(%rsp)
	movq	32(%rsp), %rax
	xorq	%rax, 480(%rsp)
	leaq	352(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 688(%rsp)
	xorl	%ebx, %ebx
	jmp	.LBB5_21
	.p2align	4
.LBB5_26:
	movl	$200, %edx
	leaq	696(%rsp), %r12
	movq	%r12, %rdi
	leaq	352(%rsp), %rsi
	callq	*%r13
	cmpq	$137, %rbx
	jae	.LBB5_56
	movl	$136, %edx
	leaq	216(%rsp), %r15
	movq	%r15, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %r14
	callq	*%r14
	movq	%r15, %rdi
	leaq	552(%rsp), %rsi
	movq	%rbx, %rdx
	callq	*%r13
	xorb	$1, 216(%rsp,%rbx)
	xorb	$-128, 351(%rsp)
	movq	216(%rsp), %rax
	xorq	%rax, 696(%rsp)
	movq	224(%rsp), %rax
	xorq	%rax, 704(%rsp)
	movq	232(%rsp), %rax
	xorq	%rax, 712(%rsp)
	movq	240(%rsp), %rax
	xorq	%rax, 720(%rsp)
	movq	248(%rsp), %rax
	xorq	%rax, 728(%rsp)
	movq	256(%rsp), %rax
	xorq	%rax, 736(%rsp)
	movq	264(%rsp), %rax
	xorq	%rax, 744(%rsp)
	movq	272(%rsp), %rax
	xorq	%rax, 752(%rsp)
	movq	280(%rsp), %rax
	xorq	%rax, 760(%rsp)
	movq	288(%rsp), %rax
	xorq	%rax, 768(%rsp)
	movq	296(%rsp), %rax
	xorq	%rax, 776(%rsp)
	movq	304(%rsp), %rax
	xorq	%rax, 784(%rsp)
	movq	312(%rsp), %rax
	xorq	%rax, 792(%rsp)
	movq	320(%rsp), %rax
	xorq	%rax, 800(%rsp)
	movq	328(%rsp), %rax
	xorq	%rax, 808(%rsp)
	movq	336(%rsp), %rax
	xorq	%rax, 816(%rsp)
	movq	344(%rsp), %rax
	xorq	%rax, 824(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	720(%rsp), %rax
	movq	%rax, 240(%rsp)
	movq	696(%rsp), %rax
	movq	704(%rsp), %rcx
	movq	%rax, 216(%rsp)
	movq	712(%rsp), %rdx
	movq	%rax, 88(%rsp)
	movq	%rcx, 96(%rsp)
	movw	%dx, 104(%rsp)
	movq	120(%rsp), %rsi
	cmpq	$3, %rsi
	leaq	66(%rsp), %r15
	movq	%r12, %rbx
	leaq	3392(%rsp), %r12
	jne	.LBB5_12
	jmp	.LBB5_9
.LBB5_30:
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB5_31:
	movq	%rbx, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB5_32:
	leaq	696(%rsp), %rbx
	leaq	2096(%rsp), %rsi
	movl	$1296, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movb	$0, 2096(%rsp)
	movq	$0, 2097(%rsp)
	movb	$1, 2105(%rsp)
	movl	112(%rsp), %eax
	movl	%eax, 2106(%rsp)
	movq	$0, 2110(%rsp)
	leaq	7184(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2096(%rsp), %rsi
	movl	$22, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$1296, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	128(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	cmpl	$147, 160(%rsp)
	jne	.LBB5_28
	movzbl	128(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	129(%rsp), %r15d
	movzbl	130(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	131(%rsp), %eax
	movb	%al, (%rsp)
	movzbl	132(%rsp), %eax
	movb	%al, 40(%rsp)
	movzbl	133(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	134(%rsp), %edi
	movzbl	135(%rsp), %esi
	movzbl	136(%rsp), %edx
	movzbl	137(%rsp), %ecx
	movzbl	138(%rsp), %eax
	movzbl	139(%rsp), %r13d
	movzbl	140(%rsp), %r9d
	movzbl	141(%rsp), %ebx
	movzbl	142(%rsp), %r8d
	movzbl	143(%rsp), %r11d
	movzbl	144(%rsp), %r10d
	movq	%r12, %rbp
	xorl	%r12d, %r12d
	movzbl	145(%rsp), %r14d
	movb	%r14b, 16(%rsp)
	.p2align	4
.LBB5_34:
	movl	%r15d, %r14d
	movzbl	24(%rsp), %r15d
	movb	%r15b, 352(%rsp)
	movb	%r14b, 353(%rsp)
	movzbl	8(%rsp), %r14d
	movb	%r14b, 354(%rsp)
	movzbl	(%rsp), %r14d
	movb	%r14b, 355(%rsp)
	movzbl	40(%rsp), %r14d
	movb	%r14b, 356(%rsp)
	movzbl	32(%rsp), %r14d
	movb	%r14b, 357(%rsp)
	movb	%dil, 358(%rsp)
	movb	%sil, 359(%rsp)
	movb	%dl, 360(%rsp)
	movb	%cl, 361(%rsp)
	movb	%al, 362(%rsp)
	movb	%r13b, 363(%rsp)
	movb	%r9b, 364(%rsp)
	movb	%bl, 365(%rsp)
	movb	%r8b, 366(%rsp)
	movb	%r11b, 367(%rsp)
	movb	%r10b, 368(%rsp)
	movl	$1, %eax
	movl	%r12d, %ecx
	shlq	%cl, %rax
	movq	200(%rsp), %rcx
	testl	%ecx, %eax
	movq	%rbp, %rdx
	leaq	352(%rsp), %rsi
	cmoveq	%rsi, %rdx
	cmoveq	%rbp, %rsi
	movq	%rcx, %rax
	movl	%r12d, %ecx
	shrq	%cl, %rax
	movzbl	16(%rsp), %ecx
	movb	%cl, 369(%rsp)
	movzwl	16(%rdx), %ecx
	movw	%cx, 232(%rsp)
	movq	(%rdx), %rcx
	movq	8(%rdx), %rdx
	movq	%rdx, 224(%rsp)
	movq	%rcx, 216(%rsp)
	movzwl	16(%rsi), %ecx
	leaq	234(%rsp), %rdi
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
	movb	$0, 2024(%rsp)
	movq	$0, 2025(%rsp)
	movb	$2, 2033(%rsp)
	movl	$0, 2034(%rsp)
	movl	%ecx, 2038(%rsp)
	movl	%eax, 2042(%rsp)
	movl	$344, %edx
	leaq	2096(%rsp), %rbx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbx, %rdi
	leaq	66(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbx, %rdi
	leaq	2024(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	leaq	696(%rsp), %r13
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$36, %edx
	movq	%r13, %rdi
	leaq	216(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movzbl	2096(%rsp), %eax
	movb	%al, 24(%rsp)
	movzbl	2097(%rsp), %r15d
	movzbl	2098(%rsp), %eax
	movb	%al, 8(%rsp)
	movzbl	2099(%rsp), %eax
	movb	%al, (%rsp)
	movzbl	2100(%rsp), %eax
	movb	%al, 40(%rsp)
	movzbl	2101(%rsp), %eax
	movb	%al, 32(%rsp)
	movzbl	2102(%rsp), %edi
	movzbl	2103(%rsp), %esi
	movzbl	2104(%rsp), %edx
	movzbl	2105(%rsp), %ecx
	movzbl	2106(%rsp), %eax
	movzbl	2107(%rsp), %r13d
	movzbl	2108(%rsp), %r9d
	movzbl	2109(%rsp), %ebx
	movzbl	2110(%rsp), %r8d
	movzbl	2111(%rsp), %r11d
	movzbl	2112(%rsp), %r10d
	addq	$18, %rbp
	movzbl	2113(%rsp), %r14d
	movb	%r14b, 16(%rsp)
	cmpq	$32, %r12
	jne	.LBB5_34
	movzbl	8(%rsp), %r14d
	movl	%r9d, %ebp
	movzbl	16(%rsp), %r9d
	movzbl	24(%rsp), %r12d
	cmpb	48(%rsp), %r12b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	49(%rsp), %r15b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	50(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	(%rsp), %r14d
	cmpb	51(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	40(%rsp), %r14d
	cmpb	52(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	movzbl	32(%rsp), %r14d
	cmpb	53(%rsp), %r14b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	54(%rsp), %dil
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	55(%rsp), %sil
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	56(%rsp), %dl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	57(%rsp), %cl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	58(%rsp), %al
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	59(%rsp), %r13b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	60(%rsp), %bpl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	61(%rsp), %bl
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	62(%rsp), %r8b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	63(%rsp), %r11b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	64(%rsp), %r10b
	jne	.LBB5_28
	#APP
	#NO_APP
	cmpb	65(%rsp), %r9b
	jne	.LBB5_28
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB5_29
.LBB5_28:
	xorl	%eax, %eax
.LBB5_29:
	addq	$7528, %rsp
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
.LBB5_56:
	.cfi_def_cfa_offset 7584
	xorl	%edi, %edi
	movq	%rbx, %rsi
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
	subq	$3176, %rsp
	.cfi_def_cfa_offset 3232
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 984(%rsp)
	movq	%rdi, 560(%rsp)
	movzwl	16(%rsi), %eax
	movw	%ax, 184(%rsp)
	movq	(%rsi), %rax
	movq	%rsi, 568(%rsp)
	movq	8(%rsi), %rsi
	movq	%rsi, 176(%rsp)
	movq	%rax, 168(%rsp)
	movzbl	(%rdx), %edi
	movq	8(%rdx), %r9
	movq	%rdx, 104(%rsp)
	movl	16(%rdx), %esi
	bswapq	%r9
	bswapl	%esi
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
	movq	%rdx, 216(%rsp)
	movq	%rax, 208(%rsp)
	movzwl	16(%rcx), %eax
	movw	%ax, 224(%rsp)
	bswapl	%r8d
	movb	%dil, 7(%rsp)
	movb	%dil, 186(%rsp)
	movq	%r9, 600(%rsp)
	movq	%r9, 187(%rsp)
	movb	$7, 195(%rsp)
	movl	%esi, 556(%rsp)
	movl	%esi, 196(%rsp)
	movq	$0, 200(%rsp)
	movl	%r8d, 226(%rsp)
	leaq	1160(%rsp), %rdi
	leaq	168(%rsp), %rsi
	movl	$62, %edx
	callq	_RNvCsndc0WgnAaH_9keccak2564hash
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB12_1:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	1160(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 168(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 169(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$72, %rsi
	jne	.LBB12_1
	movzbl	168(%rsp), %eax
	movzbl	169(%rsp), %ecx
	movzbl	170(%rsp), %edx
	movzbl	171(%rsp), %esi
	movzbl	172(%rsp), %edi
	movzbl	173(%rsp), %r8d
	movzbl	174(%rsp), %r9d
	movzbl	175(%rsp), %r10d
	movzbl	176(%rsp), %r11d
	movzbl	177(%rsp), %ebx
	movzbl	178(%rsp), %r14d
	movzbl	179(%rsp), %r15d
	movzbl	180(%rsp), %r12d
	movq	%rax, 96(%rsp)
	movq	%rcx, 88(%rsp)
	addq	%rcx, %rax
	movq	%rdx, 80(%rsp)
	movq	%rsi, 128(%rsp)
	leaq	(%rdx,%rsi), %rcx
	addq	%rax, %rcx
	movq	%rdi, 120(%rsp)
	movq	%r8, 112(%rsp)
	leaq	(%rdi,%r8), %rax
	movq	%r9, 544(%rsp)
	addq	%r9, %rax
	addq	%rcx, %rax
	movq	%r10, 536(%rsp)
	movq	%r11, 528(%rsp)
	leaq	(%r10,%r11), %rcx
	movq	%rbx, 520(%rsp)
	addq	%rbx, %rcx
	movq	%r14, 160(%rsp)
	addq	%r14, %rcx
	addq	%rax, %rcx
	movzbl	181(%rsp), %eax
	movq	%r15, 512(%rsp)
	movq	%r12, 976(%rsp)
	leaq	(%r15,%r12), %rdx
	movq	%rax, 968(%rsp)
	addq	%rax, %rdx
	movzbl	182(%rsp), %eax
	movq	%rax, 960(%rsp)
	addq	%rax, %rdx
	movzbl	183(%rsp), %eax
	movq	%rax, 952(%rsp)
	addq	%rax, %rdx
	addq	%rcx, %rdx
	movzbl	184(%rsp), %eax
	movzbl	185(%rsp), %ecx
	movzbl	186(%rsp), %esi
	movq	%rax, 944(%rsp)
	movq	%rcx, 936(%rsp)
	addq	%rcx, %rax
	movq	%rsi, 928(%rsp)
	addq	%rsi, %rax
	movzbl	187(%rsp), %ecx
	movq	%rcx, 920(%rsp)
	addq	%rcx, %rax
	movzbl	188(%rsp), %ecx
	movq	%rcx, 912(%rsp)
	addq	%rcx, %rax
	movzbl	189(%rsp), %ecx
	movq	%rcx, 904(%rsp)
	addq	%rcx, %rax
	addq	%rdx, %rax
	movzbl	190(%rsp), %ecx
	movzbl	191(%rsp), %edx
	movzbl	192(%rsp), %esi
	movq	%rcx, 896(%rsp)
	movq	%rdx, 888(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 880(%rsp)
	addq	%rsi, %rcx
	movzbl	193(%rsp), %edx
	movq	%rdx, 872(%rsp)
	addq	%rdx, %rcx
	movzbl	194(%rsp), %edx
	movq	%rdx, 864(%rsp)
	addq	%rdx, %rcx
	movzbl	195(%rsp), %edx
	movq	%rdx, 856(%rsp)
	addq	%rdx, %rcx
	movzbl	196(%rsp), %edx
	movq	%rdx, 848(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	197(%rsp), %eax
	movzbl	198(%rsp), %edx
	movzbl	199(%rsp), %esi
	movq	%rax, 840(%rsp)
	movq	%rdx, 832(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 824(%rsp)
	addq	%rsi, %rax
	movzbl	200(%rsp), %edx
	movq	%rdx, 816(%rsp)
	addq	%rdx, %rax
	movzbl	201(%rsp), %edx
	movq	%rdx, 808(%rsp)
	addq	%rdx, %rax
	movzbl	202(%rsp), %edx
	movq	%rdx, 800(%rsp)
	addq	%rdx, %rax
	movzbl	203(%rsp), %edx
	movq	%rdx, 792(%rsp)
	addq	%rdx, %rax
	movzbl	204(%rsp), %edx
	movq	%rdx, 784(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	205(%rsp), %ecx
	movzbl	206(%rsp), %edx
	movzbl	207(%rsp), %esi
	movq	%rcx, 776(%rsp)
	movq	%rdx, 768(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 760(%rsp)
	addq	%rsi, %rcx
	movzbl	208(%rsp), %edx
	movq	%rdx, 752(%rsp)
	addq	%rdx, %rcx
	movzbl	209(%rsp), %edx
	movq	%rdx, 744(%rsp)
	addq	%rdx, %rcx
	movzbl	210(%rsp), %edx
	movq	%rdx, 736(%rsp)
	addq	%rdx, %rcx
	movzbl	211(%rsp), %edx
	movq	%rdx, 728(%rsp)
	addq	%rdx, %rcx
	movzbl	212(%rsp), %edx
	movq	%rdx, 720(%rsp)
	addq	%rdx, %rcx
	movzbl	213(%rsp), %edx
	movq	%rdx, 712(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	214(%rsp), %eax
	movzbl	215(%rsp), %edx
	movzbl	216(%rsp), %esi
	movq	%rax, 704(%rsp)
	movq	%rdx, 696(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 688(%rsp)
	addq	%rsi, %rax
	movzbl	217(%rsp), %edx
	movq	%rdx, 680(%rsp)
	addq	%rdx, %rax
	movzbl	218(%rsp), %edx
	movq	%rdx, 672(%rsp)
	addq	%rdx, %rax
	movzbl	219(%rsp), %edx
	movq	%rdx, 664(%rsp)
	addq	%rdx, %rax
	movzbl	220(%rsp), %edx
	movq	%rdx, 656(%rsp)
	addq	%rdx, %rax
	movzbl	221(%rsp), %edx
	movq	%rdx, 648(%rsp)
	addq	%rdx, %rax
	movzbl	222(%rsp), %edx
	movq	%rdx, 640(%rsp)
	addq	%rdx, %rax
	movzbl	223(%rsp), %edx
	movq	%rdx, 632(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	224(%rsp), %ecx
	movzbl	225(%rsp), %edx
	movzbl	226(%rsp), %esi
	movq	%rcx, 624(%rsp)
	movq	%rdx, 616(%rsp)
	leaq	(%rcx,%rdx), %r13
	movq	%rsi, 608(%rsp)
	addq	%rsi, %r13
	movzbl	227(%rsp), %ecx
	addq	%rcx, %r13
	movzbl	228(%rsp), %edx
	addq	%rdx, %r13
	movzbl	229(%rsp), %esi
	addq	%rsi, %r13
	movzbl	230(%rsp), %edi
	addq	%rdi, %r13
	movzbl	231(%rsp), %r8d
	addq	%r8, %r13
	movzbl	232(%rsp), %r9d
	addq	%r9, %r13
	movzbl	233(%rsp), %r10d
	addq	%r10, %r13
	movzbl	234(%rsp), %r11d
	addq	%r11, %r13
	addq	%rax, %r13
	movzbl	235(%rsp), %ebx
	movzbl	236(%rsp), %r14d
	movzbl	237(%rsp), %r12d
	leaq	(%rbx,%r14), %rbp
	addq	%r12, %rbp
	movzbl	238(%rsp), %r15d
	addq	%r15, %rbp
	movzbl	239(%rsp), %eax
	addq	%rax, %rbp
	addq	%r13, %rbp
	cmpq	$142, %rbp
	jne	.LBB12_24
	movq	96(%rsp), %r13
	movb	%r13b, 8(%rsp)
	movq	88(%rsp), %r13
	movb	%r13b, 9(%rsp)
	movq	80(%rsp), %r13
	movb	%r13b, 10(%rsp)
	movq	128(%rsp), %r13
	movb	%r13b, 11(%rsp)
	movq	120(%rsp), %r13
	movb	%r13b, 12(%rsp)
	movq	112(%rsp), %r13
	movb	%r13b, 13(%rsp)
	movq	544(%rsp), %r13
	movb	%r13b, 14(%rsp)
	movq	536(%rsp), %r13
	movb	%r13b, 15(%rsp)
	movq	528(%rsp), %r13
	movb	%r13b, 16(%rsp)
	movq	520(%rsp), %r13
	movb	%r13b, 17(%rsp)
	movq	160(%rsp), %r13
	movb	%r13b, 18(%rsp)
	movq	512(%rsp), %r13
	movb	%r13b, 19(%rsp)
	movq	976(%rsp), %r13
	movb	%r13b, 20(%rsp)
	movq	968(%rsp), %r13
	movb	%r13b, 21(%rsp)
	movq	960(%rsp), %r13
	movb	%r13b, 22(%rsp)
	movq	952(%rsp), %r13
	movb	%r13b, 23(%rsp)
	movq	944(%rsp), %r13
	movb	%r13b, 24(%rsp)
	movq	936(%rsp), %r13
	movb	%r13b, 25(%rsp)
	movq	928(%rsp), %r13
	movb	%r13b, 26(%rsp)
	movq	920(%rsp), %r13
	movb	%r13b, 27(%rsp)
	movq	912(%rsp), %r13
	movb	%r13b, 28(%rsp)
	movq	904(%rsp), %r13
	movb	%r13b, 29(%rsp)
	movq	896(%rsp), %r13
	movb	%r13b, 30(%rsp)
	movq	888(%rsp), %r13
	movb	%r13b, 31(%rsp)
	movq	880(%rsp), %r13
	movb	%r13b, 32(%rsp)
	movq	872(%rsp), %r13
	movb	%r13b, 33(%rsp)
	movq	864(%rsp), %r13
	movb	%r13b, 34(%rsp)
	movq	856(%rsp), %r13
	movb	%r13b, 35(%rsp)
	movq	848(%rsp), %r13
	movb	%r13b, 36(%rsp)
	movq	840(%rsp), %r13
	movb	%r13b, 37(%rsp)
	movq	832(%rsp), %r13
	movb	%r13b, 38(%rsp)
	movq	824(%rsp), %r13
	movb	%r13b, 39(%rsp)
	movq	816(%rsp), %r13
	movb	%r13b, 40(%rsp)
	movq	808(%rsp), %r13
	movb	%r13b, 41(%rsp)
	movq	800(%rsp), %r13
	movb	%r13b, 42(%rsp)
	movq	792(%rsp), %r13
	movb	%r13b, 43(%rsp)
	movq	784(%rsp), %r13
	movb	%r13b, 44(%rsp)
	movq	776(%rsp), %r13
	movb	%r13b, 45(%rsp)
	movq	768(%rsp), %r13
	movb	%r13b, 46(%rsp)
	movq	760(%rsp), %r13
	movb	%r13b, 47(%rsp)
	movq	752(%rsp), %r13
	movb	%r13b, 48(%rsp)
	movq	744(%rsp), %r13
	movb	%r13b, 49(%rsp)
	movq	736(%rsp), %r13
	movb	%r13b, 50(%rsp)
	movq	728(%rsp), %r13
	movb	%r13b, 51(%rsp)
	movq	720(%rsp), %r13
	movb	%r13b, 52(%rsp)
	movq	712(%rsp), %r13
	movb	%r13b, 53(%rsp)
	movq	704(%rsp), %r13
	movb	%r13b, 54(%rsp)
	movq	696(%rsp), %r13
	movb	%r13b, 55(%rsp)
	movq	688(%rsp), %r13
	movb	%r13b, 56(%rsp)
	movq	680(%rsp), %r13
	movb	%r13b, 57(%rsp)
	movq	672(%rsp), %r13
	movb	%r13b, 58(%rsp)
	movq	664(%rsp), %r13
	movb	%r13b, 59(%rsp)
	movq	656(%rsp), %r13
	movb	%r13b, 60(%rsp)
	movq	648(%rsp), %r13
	movb	%r13b, 61(%rsp)
	movq	640(%rsp), %r13
	movb	%r13b, 62(%rsp)
	movq	632(%rsp), %r13
	movb	%r13b, 63(%rsp)
	movq	624(%rsp), %r13
	movb	%r13b, 64(%rsp)
	movq	616(%rsp), %r13
	movb	%r13b, 65(%rsp)
	movq	608(%rsp), %r13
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
	movq	104(%rsp), %rax
	movzbl	(%rax), %ecx
	movb	%cl, 536(%rsp)
	movq	8(%rax), %rcx
	bswapq	%rcx
	movq	%rcx, 528(%rsp)
	movl	16(%rax), %eax
	bswapl	%eax
	movl	%eax, 520(%rsp)
	xorl	%eax, %eax
	leaq	168(%rsp), %r12
	movq	memset@GOTPCREL(%rip), %r14
	movq	memcpy@GOTPCREL(%rip), %r13
	jmp	.LBB12_4
	.p2align	4
.LBB12_22:
	movzwl	152(%rsp), %eax
	movw	%ax, 184(%rsp)
	movq	136(%rsp), %rcx
	movq	144(%rsp), %rdx
	movq	%rdx, 176(%rsp)
	movq	512(%rsp), %rsi
	movq	%rcx, 1536(%rsp,%rsi,2)
	movw	%ax, 1552(%rsp,%rsi,2)
	movq	%rdx, 1544(%rsp,%rsi,2)
	movq	160(%rsp), %rax
	incq	%rax
	cmpq	$72, %rax
	je	.LBB12_23
.LBB12_4:
	movzbl	8(%rsp,%rax), %ebx
	movq	%rax, 160(%rsp)
	leaq	(%rax,%rax,8), %rdx
	movq	984(%rsp), %rcx
	movzwl	16(%rcx,%rdx,2), %eax
	movw	%ax, 152(%rsp)
	movq	(%rcx,%rdx,2), %rax
	movq	%rdx, 512(%rsp)
	movq	8(%rcx,%rdx,2), %rcx
	movq	%rcx, 144(%rsp)
	movq	%rax, 136(%rsp)
	cmpq	$2, %rbx
	ja	.LBB12_22
	movq	160(%rsp), %rax
	bswapl	%eax
	movl	%eax, 544(%rsp)
	.p2align	4
.LBB12_6:
	movzwl	152(%rsp), %eax
	movw	%ax, 1144(%rsp)
	movq	136(%rsp), %rax
	movq	144(%rsp), %rcx
	movq	%rcx, 1136(%rsp)
	movq	%rax, 1128(%rsp)
	movq	%rbx, 1152(%rsp)
	movl	%ebx, %eax
	bswapl	%eax
	movzbl	536(%rsp), %ecx
	movb	%cl, 578(%rsp)
	movq	528(%rsp), %rcx
	movq	%rcx, 579(%rsp)
	movb	$0, 587(%rsp)
	movl	520(%rsp), %ecx
	movl	%ecx, 588(%rsp)
	movl	544(%rsp), %ecx
	movl	%ecx, 592(%rsp)
	movl	%eax, 596(%rsp)
	movl	$344, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*%r14
	movq	568(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	leaq	368(%rsp), %rsi
	movq	%rax, (%rsi)
	movq	%rcx, 8(%rsi)
	movzwl	16(%rdx), %eax
	movw	%ax, 16(%rsi)
	movq	504(%rsp), %rdi
	addq	$18, %rdi
	movq	%rdi, 504(%rsp)
	cmpq	$136, %rdi
	jne	.LBB12_8
	movq	368(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	376(%rsp), %rcx
	movq	384(%rsp), %rdx
	movq	392(%rsp), %rsi
	movq	400(%rsp), %rdi
	movq	408(%rsp), %r8
	movq	416(%rsp), %r9
	movq	424(%rsp), %r10
	movq	432(%rsp), %r11
	movq	%rbx, 112(%rsp)
	movq	440(%rsp), %rbx
	movq	448(%rsp), %r14
	movq	456(%rsp), %r15
	movq	464(%rsp), %r12
	movq	472(%rsp), %rbp
	movq	%rbp, 104(%rsp)
	movq	480(%rsp), %rbp
	movq	488(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	496(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 168(%rsp)
	xorq	%rcx, 176(%rsp)
	xorq	%rdx, 184(%rsp)
	xorq	%rsi, 192(%rsp)
	xorq	%rdi, 200(%rsp)
	xorq	%r8, 208(%rsp)
	xorq	%r9, 216(%rsp)
	xorq	%r10, 224(%rsp)
	xorq	%r11, 232(%rsp)
	xorq	%rbx, 240(%rsp)
	movq	112(%rsp), %rbx
	xorq	%r14, 248(%rsp)
	xorq	%r15, 256(%rsp)
	xorq	%r12, 264(%rsp)
	leaq	168(%rsp), %r12
	movq	104(%rsp), %rax
	xorq	%rax, 272(%rsp)
	xorq	%rbp, 280(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 288(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 296(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 504(%rsp)
	xorl	%edi, %edi
.LBB12_8:
	incq	%rbx
	movq	%rbx, 112(%rsp)
	movl	$22, %r14d
	leaq	578(%rsp), %r15
	jmp	.LBB12_9
	.p2align	4
.LBB12_13:
	subq	%rbx, %r14
	addq	%rbx, %r15
	testq	%r14, %r14
	je	.LBB12_14
.LBB12_9:
	movl	$136, %ebx
	subq	%rdi, %rbx
	cmpq	%rbx, %r14
	cmovbq	%r14, %rbx
	leaq	(%rbx,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB12_26
	cmpq	$137, %rsi
	jae	.LBB12_26
	leaq	368(%rsp), %rax
	addq	%rax, %rdi
	movq	%r15, %rsi
	movq	%rbx, %rdx
	callq	*%r13
	movq	504(%rsp), %rdi
	addq	%rbx, %rdi
	movq	%rdi, 504(%rsp)
	cmpq	$136, %rdi
	jne	.LBB12_13
	movq	368(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	376(%rsp), %rcx
	movq	384(%rsp), %rdx
	movq	392(%rsp), %rsi
	movq	400(%rsp), %rdi
	movq	408(%rsp), %r8
	movq	416(%rsp), %r9
	movq	424(%rsp), %r10
	movq	432(%rsp), %r11
	movq	440(%rsp), %r12
	movq	448(%rsp), %r13
	movq	456(%rsp), %rbp
	movq	464(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	472(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	480(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	488(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	496(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 168(%rsp)
	xorq	%rcx, 176(%rsp)
	xorq	%rdx, 184(%rsp)
	xorq	%rsi, 192(%rsp)
	xorq	%rdi, 200(%rsp)
	xorq	%r8, 208(%rsp)
	xorq	%r9, 216(%rsp)
	xorq	%r10, 224(%rsp)
	xorq	%r11, 232(%rsp)
	xorq	%r12, 240(%rsp)
	leaq	168(%rsp), %r12
	xorq	%r13, 248(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	xorq	%rbp, 256(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 264(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 272(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 280(%rsp)
	movq	128(%rsp), %rax
	xorq	%rax, 288(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 296(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 504(%rsp)
	xorl	%edi, %edi
	jmp	.LBB12_13
	.p2align	4
.LBB12_14:
	movl	$344, %edx
	leaq	1160(%rsp), %rdi
	movq	%r12, %rsi
	callq	*%r13
	movl	$18, %r12d
	movq	1496(%rsp), %rbx
	leaq	1128(%rsp), %r15
	jmp	.LBB12_15
	.p2align	4
.LBB12_19:
	subq	%r14, %r12
	addq	%r14, %r15
	testq	%r12, %r12
	je	.LBB12_20
.LBB12_15:
	movl	$136, %r14d
	subq	%rbx, %r14
	cmpq	%r14, %r12
	cmovbq	%r12, %r14
	leaq	(%r14,%rbx), %rsi
	cmpq	%rbx, %rsi
	jb	.LBB12_27
	cmpq	$137, %rsi
	jae	.LBB12_27
	leaq	1360(%rsp), %rax
	addq	%rax, %rbx
	movq	%rbx, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*%r13
	movq	1496(%rsp), %rbx
	addq	%r14, %rbx
	movq	%rbx, 1496(%rsp)
	cmpq	$136, %rbx
	jne	.LBB12_19
	movq	1360(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	1368(%rsp), %rcx
	movq	1376(%rsp), %rdx
	movq	1384(%rsp), %rsi
	movq	1392(%rsp), %rdi
	movq	1400(%rsp), %r8
	movq	1408(%rsp), %r9
	movq	1416(%rsp), %r10
	movq	1424(%rsp), %r11
	movq	1432(%rsp), %rbx
	movq	1440(%rsp), %r13
	movq	1448(%rsp), %rbp
	movq	1456(%rsp), %rax
	movq	%rax, 104(%rsp)
	movq	1464(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	1472(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	1480(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	1488(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	96(%rsp), %rax
	xorq	%rax, 1160(%rsp)
	xorq	%rcx, 1168(%rsp)
	xorq	%rdx, 1176(%rsp)
	xorq	%rsi, 1184(%rsp)
	xorq	%rdi, 1192(%rsp)
	xorq	%r8, 1200(%rsp)
	xorq	%r9, 1208(%rsp)
	xorq	%r10, 1216(%rsp)
	xorq	%r11, 1224(%rsp)
	xorq	%rbx, 1232(%rsp)
	xorq	%r13, 1240(%rsp)
	movq	memcpy@GOTPCREL(%rip), %r13
	xorq	%rbp, 1248(%rsp)
	movq	104(%rsp), %rax
	xorq	%rax, 1256(%rsp)
	movq	88(%rsp), %rax
	xorq	%rax, 1264(%rsp)
	movq	80(%rsp), %rax
	xorq	%rax, 1272(%rsp)
	movq	128(%rsp), %rax
	xorq	%rax, 1280(%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, 1288(%rsp)
	leaq	1160(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1496(%rsp)
	xorl	%ebx, %ebx
	jmp	.LBB12_19
	.p2align	4
.LBB12_20:
	movl	$200, %edx
	leaq	168(%rsp), %r12
	movq	%r12, %rdi
	leaq	1160(%rsp), %rsi
	callq	*%r13
	cmpq	$137, %rbx
	jae	.LBB12_28
	movl	$136, %edx
	leaq	992(%rsp), %r15
	movq	%r15, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %r14
	callq	*%r14
	movq	%r15, %rdi
	leaq	1360(%rsp), %rsi
	movq	%rbx, %rdx
	callq	*%r13
	xorb	$1, 992(%rsp,%rbx)
	xorb	$-128, 1127(%rsp)
	movq	992(%rsp), %rax
	xorq	%rax, 168(%rsp)
	movq	1000(%rsp), %rax
	xorq	%rax, 176(%rsp)
	movq	1008(%rsp), %rax
	xorq	%rax, 184(%rsp)
	movq	1016(%rsp), %rax
	xorq	%rax, 192(%rsp)
	movq	1024(%rsp), %rax
	xorq	%rax, 200(%rsp)
	movq	1032(%rsp), %rax
	xorq	%rax, 208(%rsp)
	movq	1040(%rsp), %rax
	xorq	%rax, 216(%rsp)
	movq	1048(%rsp), %rax
	xorq	%rax, 224(%rsp)
	movq	1056(%rsp), %rax
	xorq	%rax, 232(%rsp)
	movq	1064(%rsp), %rax
	xorq	%rax, 240(%rsp)
	movq	1072(%rsp), %rax
	xorq	%rax, 248(%rsp)
	movq	1080(%rsp), %rax
	xorq	%rax, 256(%rsp)
	movq	1088(%rsp), %rax
	xorq	%rax, 264(%rsp)
	movq	1096(%rsp), %rax
	xorq	%rax, 272(%rsp)
	movq	1104(%rsp), %rax
	xorq	%rax, 280(%rsp)
	movq	1112(%rsp), %rax
	xorq	%rax, 288(%rsp)
	movq	1120(%rsp), %rax
	xorq	%rax, 296(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	192(%rsp), %rax
	movq	%rax, 1016(%rsp)
	movq	168(%rsp), %rax
	movq	176(%rsp), %rcx
	movq	%rax, 992(%rsp)
	movq	184(%rsp), %rdx
	movq	%rax, 136(%rsp)
	movq	%rcx, 144(%rsp)
	movw	%dx, 152(%rsp)
	movq	112(%rsp), %rbx
	cmpq	$3, %rbx
	jne	.LBB12_6
	jmp	.LBB12_22
.LBB12_24:
	movq	560(%rsp), %rax
	movb	$0, (%rax)
.LBB12_25:
	addq	$3176, %rsp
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
	.cfi_def_cfa_offset 3232
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB12_27:
	movq	%rbx, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB12_23:
	movzbl	7(%rsp), %eax
	movb	%al, 168(%rsp)
	movq	600(%rsp), %rax
	movq	%rax, 169(%rsp)
	movb	$1, 177(%rsp)
	movl	556(%rsp), %eax
	movl	%eax, 178(%rsp)
	movq	$0, 182(%rsp)
	leaq	2832(%rsp), %rbx
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$18, %edx
	movq	%rbx, %rdi
	movq	568(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	168(%rsp), %rsi
	movl	$22, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1536(%rsp), %rsi
	movl	$1296, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1504(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	leaq	168(%rsp), %rbx
	leaq	8(%rsp), %rsi
	movl	$72, %edx
	movq	%rbx, %rdi
	callq	*%r13
	movq	1504(%rsp), %rax
	movq	1512(%rsp), %rcx
	movq	%rax, 240(%rsp)
	movq	%rcx, 248(%rsp)
	movzwl	1520(%rsp), %eax
	movw	%ax, 256(%rsp)
	movq	560(%rsp), %r14
	leaq	1(%r14), %rdi
	movl	$90, %edx
	movq	%rbx, %rsi
	callq	*%r13
	movb	$1, (%r14)
	jmp	.LBB12_25
.LBB12_28:
	xorl	%edi, %edi
	movq	%rbx, %rsi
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
	subq	$856, %rsp
	.cfi_def_cfa_offset 912
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 80(%rsp)
	movq	%r8, %r15
	movq	%rsi, 72(%rsp)
	movq	%rdi, 56(%rsp)
	movl	16(%rdx), %r14d
	movzwl	16(%rcx), %eax
	movw	%ax, 32(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 24(%rsp)
	movq	%rax, 16(%rsp)
	leaq	106(%rsp), %r12
	movzbl	(%rdx), %eax
	movb	%al, 15(%rsp)
	movq	8(%rdx), %rax
	bswapq	%rax
	movq	%rax, 64(%rsp)
	xorl	%r13d, %r13d
	leaq	168(%rsp), %rbp
	leaq	512(%rsp), %rbx
	.p2align	4
.LBB13_1:
	movzwl	32(%rsp), %eax
	movw	%ax, 144(%rsp)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rcx, 136(%rsp)
	movl	$1, %edx
	movl	%r13d, %ecx
	shlq	%cl, %rdx
	testl	%r14d, %edx
	movq	%r15, %rcx
	leaq	128(%rsp), %rdx
	cmoveq	%rdx, %rcx
	movq	%rax, 128(%rsp)
	movq	%rdx, %rax
	cmoveq	%r15, %rax
	movzwl	16(%rcx), %edx
	movw	%dx, 104(%rsp)
	movq	(%rcx), %rdx
	movq	8(%rcx), %rcx
	movq	%rcx, 96(%rsp)
	movq	%rdx, 88(%rsp)
	movzwl	16(%rax), %ecx
	movw	%cx, 16(%r12)
	movq	(%rax), %rdx
	movq	8(%rax), %rax
	movq	%rax, 8(%r12)
	movq	%r14, %rax
	movl	%r13d, %ecx
	shrq	%cl, %rax
	movq	%rdx, (%r12)
	shrl	%eax
	incq	%r13
	movl	%r13d, %ecx
	bswapl	%ecx
	bswapl	%eax
	movzbl	15(%rsp), %edx
	movb	%dl, 34(%rsp)
	movq	64(%rsp), %rdx
	movq	%rdx, 35(%rsp)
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
	movq	72(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbp, %rdi
	leaq	34(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$36, %edx
	movq	%rbx, %rdi
	leaq	88(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%rbp, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	168(%rsp), %rax
	movq	176(%rsp), %rcx
	movq	%rax, 16(%rsp)
	movq	%rcx, 24(%rsp)
	movzwl	184(%rsp), %eax
	movw	%ax, 32(%rsp)
	addq	$18, %r15
	cmpq	%r13, 80(%rsp)
	jne	.LBB13_1
	movzwl	32(%rsp), %eax
	movq	56(%rsp), %rdx
	movw	%ax, 16(%rdx)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	addq	$856, %rsp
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
