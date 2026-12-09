	.att_syntax
	.file	"sphincs_wrapper.f57292d4c404325-cgu.0"
	.section	.text.sphincs_verify_bool,"ax",@progbits
	.globl	sphincs_verify_bool
	.p2align	4
	.type	sphincs_verify_bool,@function
sphincs_verify_bool:
	.cfi_startproc
	pushq	%rax
	.cfi_def_cfa_offset 16
	callq	*sphincs_verify@GOTPCREL(%rip)
	cmpq	$1, %rax
	sete	%al
	popq	%rcx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end0:
	.size	sphincs_verify_bool, .Lfunc_end0-sphincs_verify_bool
	.cfi_endproc

	.section	.text.sphincs_verify_checked,"ax",@progbits
	.globl	sphincs_verify_checked
	.p2align	4
	.type	sphincs_verify_checked,@function
sphincs_verify_checked:
	.cfi_startproc
	movl	$3, %eax
	testq	%rsi, %rsi
	je	.LBB1_3
	testq	%rdi, %rdi
	je	.LBB1_2
	cmpq	$36, %rsi
	jne	.LBB1_3
	movl	$5, %eax
	testq	%rcx, %rcx
	je	.LBB1_3
	testq	%rdx, %rdx
	je	.LBB1_7
	cmpq	$36, %rcx
	jne	.LBB1_3
	movl	$7, %eax
	testq	%r9, %r9
	je	.LBB1_3
	testq	%r8, %r8
	je	.LBB1_11
	cmpq	$9930, %r9
	jne	.LBB1_3
	pushq	%rax
	.cfi_def_cfa_offset 16
	movq	%rdx, %rsi
	movq	%r8, %rdx
	callq	*sphincs_verify@GOTPCREL(%rip)
	movq	%rax, %rcx
	xorl	%eax, %eax
	cmpq	$1, %rcx
	setne	%al
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.LBB1_2:
	movl	$2, %eax
.LBB1_3:
	retq
.LBB1_7:
	movl	$4, %eax
	retq
.LBB1_11:
	movl	$6, %eax
	retq
.Lfunc_end1:
	.size	sphincs_verify_checked, .Lfunc_end1-sphincs_verify_checked
	.cfi_endproc

	.section	.text.xmss_verify_bool,"ax",@progbits
	.globl	xmss_verify_bool
	.p2align	4
	.type	xmss_verify_bool,@function
xmss_verify_bool:
	.cfi_startproc
	pushq	%rax
	.cfi_def_cfa_offset 16
	callq	*xmss_verify@GOTPCREL(%rip)
	cmpq	$1, %rax
	sete	%al
	popq	%rcx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end2:
	.size	xmss_verify_bool, .Lfunc_end2-xmss_verify_bool
	.cfi_endproc

	.section	.text.xmss_verify_checked,"ax",@progbits
	.globl	xmss_verify_checked
	.p2align	4
	.type	xmss_verify_checked,@function
xmss_verify_checked:
	.cfi_startproc
	movl	$3, %eax
	testq	%rsi, %rsi
	je	.LBB3_3
	testq	%rdi, %rdi
	je	.LBB3_2
	cmpq	$36, %rsi
	jne	.LBB3_3
	movl	$5, %eax
	testq	%rcx, %rcx
	je	.LBB3_3
	testq	%rdx, %rdx
	je	.LBB3_7
	cmpq	$36, %rcx
	jne	.LBB3_3
	movl	$7, %eax
	testq	%r9, %r9
	je	.LBB3_3
	testq	%r8, %r8
	je	.LBB3_11
	cmpq	$1894, %r9
	jne	.LBB3_3
	pushq	%rax
	.cfi_def_cfa_offset 16
	movq	%rdx, %rsi
	movq	%r8, %rdx
	callq	*xmss_verify@GOTPCREL(%rip)
	movq	%rax, %rcx
	xorl	%eax, %eax
	cmpq	$1, %rcx
	setne	%al
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.LBB3_2:
	movl	$2, %eax
.LBB3_3:
	retq
.LBB3_7:
	movl	$4, %eax
	retq
.LBB3_11:
	movl	$6, %eax
	retq
.Lfunc_end3:
	.size	xmss_verify_checked, .Lfunc_end3-xmss_verify_checked
	.cfi_endproc

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
