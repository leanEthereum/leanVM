	.att_syntax
	.file	"native_vm.a73d193de09a3cff-cgu.0"
	.section	.text._RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_,"ax",@progbits
	.p2align	4
	.type	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_,@function
_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_:
.Lfunc_begin0:
	.cfi_sections .debug_frame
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
	subq	$184, %rsp
	.cfi_def_cfa_offset 240
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, 24(%rsp)
	movq	%rdx, %rbp
	movq	%rdi, (%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 64(%rsp)
	testq	%r9, %r9
	je	.LBB0_5
	movq	%rcx, %r12
	movq	%rsi, %r13
	shlq	$3, %r9
	leaq	(%r9,%r9,2), %rax
	movq	%rax, 16(%rsp)
	leaq	64(%rsp), %rbx
	xorl	%r15d, %r15d
	movq	%rbp, 8(%rsp)
	.p2align	4
.LBB0_2:
	movq	$0, 32(%rsp)
	movq	%r13, %rdi
	movq	%r12, %rsi
	movq	%rbp, %rdx
	leaq	32(%rsp), %rcx
	movq	%rbx, %r8
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	testb	%al, %al
	je	.LBB0_3
	movq	24(%rsp), %rax
	movq	%r12, %rbp
	movq	%rbx, %r12
	leaq	(%rax,%r15), %rbx
	leaq	32(%rsp), %r14
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	48(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	movq	%r12, %rbx
	movq	%rbp, %r12
	movq	8(%rsp), %rbp
	movq	%rbp, %rdi
	movq	%rbx, %rsi
	movq	%r12, %rdx
	movq	%r14, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	addq	$24, %r15
	cmpq	%r15, 16(%rsp)
	jne	.LBB0_2
.LBB0_5:
	movq	16(%rbp), %rax
	movq	(%rsp), %rdx
	movq	%rax, 24(%rdx)
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rcx, 16(%rdx)
	movq	%rax, 8(%rdx)
	movl	$1, %eax
	jmp	.LBB0_6
.LBB0_3:
	movq	(%rsp), %rdx
	xorl	%eax, %eax
.LBB0_6:
	movq	%rax, (%rdx)
	addq	$184, %rsp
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
.Lfunc_end0:
	.size	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_, .Lfunc_end0-_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	.cfi_endproc

	.section	.text._RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_,"ax",@progbits
	.p2align	4
	.type	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_,@function
_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_:
.Lfunc_begin1:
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
	subq	$200, %rsp
	.cfi_def_cfa_offset 256
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 32(%rsp)
	movq	%r8, 40(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, %r14
	movq	%rsi, 8(%rsp)
	movq	%rdi, (%rsp)
	movq	256(%rsp), %rax
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 80(%rsp)
	testq	%rax, %rax
	je	.LBB1_8
	shlq	$3, %rax
	leaq	(%rax,%rax,2), %rax
	movq	%rax, 24(%rsp)
	leaq	48(%rsp), %rbx
	leaq	80(%rsp), %r13
	xorl	%r12d, %r12d
	xorl	%r15d, %r15d
	.p2align	4
.LBB1_2:
	cmpq	40(%rsp), %r15
	jae	.LBB1_3
	movq	16(%rsp), %rcx
	movq	16(%rcx,%r12), %rax
	leaq	56(%rsp), %rdx
	movq	%rax, 16(%rdx)
	movq	(%rcx,%r12), %rax
	movq	8(%rcx,%r12), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	movl	$1, %eax
	jmp	.LBB1_5
	.p2align	4
.LBB1_3:
	xorl	%eax, %eax
.LBB1_5:
	movq	8(%rsp), %rbp
	movq	%rax, 48(%rsp)
	movl	$3, %esi
	movq	%rbp, %rdi
	movq	%r14, %rdx
	movq	%rbx, %rcx
	movq	%r13, %r8
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	testb	%al, %al
	je	.LBB1_6
	movq	32(%rsp), %rax
	movq	%rbp, %rsi
	movq	%r13, %rbp
	leaq	(%rax,%r12), %r13
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	64(%rsp), %rax
	movq	%rax, 16(%r13)
	movq	48(%rsp), %rax
	movq	56(%rsp), %rcx
	movq	%rcx, 8(%r13)
	movq	%rax, (%r13)
	movq	%rbp, %r13
	movl	$3, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	addq	$24, %r12
	incq	%r15
	cmpq	%r12, 24(%rsp)
	jne	.LBB1_2
.LBB1_8:
	movq	16(%r14), %rax
	movq	(%rsp), %rdx
	movq	%rax, 24(%rdx)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rdx)
	movq	%rax, 8(%rdx)
	movl	$1, %eax
	jmp	.LBB1_9
.LBB1_6:
	movq	(%rsp), %rdx
	xorl	%eax, %eax
.LBB1_9:
	movq	%rax, (%rdx)
	addq	$200, %rsp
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
.Lfunc_end1:
	.size	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_, .Lfunc_end1-_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_
	.cfi_endproc

	.section	.text._RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_,"ax",@progbits
	.p2align	4
	.type	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_,@function
_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_:
.Lfunc_begin2:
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
	subq	$200, %rsp
	.cfi_def_cfa_offset 256
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 40(%rsp)
	movq	%r8, 24(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, %rbp
	movq	%rsi, 8(%rsp)
	movq	%rdi, (%rsp)
	movq	264(%rsp), %rax
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 80(%rsp)
	testq	%rax, %rax
	je	.LBB2_8
	shlq	$3, %rax
	leaq	(%rax,%rax,2), %rax
	movq	%rax, 32(%rsp)
	leaq	48(%rsp), %rbx
	leaq	80(%rsp), %r14
	xorl	%r15d, %r15d
	xorl	%r12d, %r12d
	.p2align	4
.LBB2_2:
	cmpq	40(%rsp), %r12
	jae	.LBB2_3
	movq	24(%rsp), %rcx
	movq	16(%rcx,%r15), %rax
	leaq	56(%rsp), %rdx
	movq	%rax, 16(%rdx)
	movq	(%rcx,%r15), %rax
	movq	8(%rcx,%r15), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	movl	$1, %eax
	jmp	.LBB2_5
	.p2align	4
.LBB2_3:
	xorl	%eax, %eax
.LBB2_5:
	movq	8(%rsp), %r13
	movq	%rax, 48(%rsp)
	movq	%r13, %rdi
	movq	16(%rsp), %rsi
	movq	%rbp, %rdx
	movq	%rbx, %rcx
	movq	%r14, %r8
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	testb	%al, %al
	je	.LBB2_6
	movq	256(%rsp), %rax
	movq	%r13, %rsi
	leaq	(%rax,%r15), %r13
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	64(%rsp), %rax
	movq	%rax, 16(%r13)
	movq	48(%rsp), %rax
	movq	56(%rsp), %rcx
	movq	%rcx, 8(%r13)
	movq	%rax, (%r13)
	movq	16(%rsp), %rdx
	movq	%rbp, %rdi
	movq	%r14, %rsi
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	addq	$24, %r15
	incq	%r12
	cmpq	%r15, 32(%rsp)
	jne	.LBB2_2
.LBB2_8:
	movq	16(%rbp), %rax
	movq	(%rsp), %rsi
	movq	%rax, 24(%rsi)
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rcx, 16(%rsi)
	movq	%rax, 8(%rsi)
	movl	$1, %eax
	jmp	.LBB2_9
.LBB2_6:
	movq	(%rsp), %rsi
	xorl	%eax, %eax
.LBB2_9:
	movq	%rax, (%rsi)
	addq	$200, %rsp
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
.Lfunc_end2:
	.size	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_, .Lfunc_end2-_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_:
.Lfunc_begin3:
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
	subq	$2168, %rsp
	.cfi_def_cfa_offset 2224
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 64(%rsp)
	movq	%r8, 56(%rsp)
	movq	%rcx, 80(%rsp)
	movq	%rdx, %r15
	movq	%rsi, 72(%rsp)
	movq	%rdi, 48(%rsp)
	leaq	1656(%rsp), %rdi
	movl	$512, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	$0, 104(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 920(%rsp)
	movq	$0, 912(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 944(%rsp)
	movq	$0, 936(%rsp)
	movq	$0, 928(%rsp)
	movq	$0, 968(%rsp)
	movq	$0, 960(%rsp)
	movq	$0, 952(%rsp)
	movq	$0, 992(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 976(%rsp)
	movq	$0, 1016(%rsp)
	movq	$0, 1008(%rsp)
	movq	$0, 1000(%rsp)
	movq	$0, 1040(%rsp)
	movq	$0, 1032(%rsp)
	movq	$0, 1024(%rsp)
	movq	$0, 1064(%rsp)
	movq	$0, 1056(%rsp)
	movq	$0, 1048(%rsp)
	movq	$0, 1088(%rsp)
	movq	$0, 1080(%rsp)
	movq	$0, 1072(%rsp)
	movq	$0, 1112(%rsp)
	movq	$0, 1104(%rsp)
	movq	$0, 1096(%rsp)
	movq	$0, 1136(%rsp)
	movq	$0, 1128(%rsp)
	movq	$0, 1120(%rsp)
	movq	$0, 1160(%rsp)
	movq	$0, 1152(%rsp)
	movq	$0, 1144(%rsp)
	movq	$0, 1184(%rsp)
	movq	$0, 1176(%rsp)
	movq	$0, 1168(%rsp)
	movq	$0, 1208(%rsp)
	movq	$0, 1200(%rsp)
	movq	$0, 1192(%rsp)
	movq	$0, 1232(%rsp)
	movq	$0, 1224(%rsp)
	movq	$0, 1216(%rsp)
	movq	$0, 1256(%rsp)
	movq	$0, 1248(%rsp)
	movq	$0, 1240(%rsp)
	movq	$0, 1280(%rsp)
	movq	$0, 1272(%rsp)
	movq	$0, 1264(%rsp)
	movq	$0, 1304(%rsp)
	movq	$0, 1296(%rsp)
	movq	$0, 1288(%rsp)
	movq	$0, 1328(%rsp)
	movq	$0, 1320(%rsp)
	movq	$0, 1312(%rsp)
	movq	$0, 1352(%rsp)
	movq	$0, 1344(%rsp)
	movq	$0, 1336(%rsp)
	movq	$0, 1376(%rsp)
	movq	$0, 1368(%rsp)
	movq	$0, 1360(%rsp)
	movq	$0, 1400(%rsp)
	movq	$0, 1392(%rsp)
	movq	$0, 1384(%rsp)
	movq	$0, 1424(%rsp)
	movq	$0, 1416(%rsp)
	movq	$0, 1408(%rsp)
	movq	$0, 1448(%rsp)
	movq	$0, 1440(%rsp)
	movq	$0, 1432(%rsp)
	movq	$0, 1472(%rsp)
	movq	$0, 1464(%rsp)
	movq	$0, 1456(%rsp)
	movq	$0, 1496(%rsp)
	movq	$0, 1488(%rsp)
	movq	$0, 1480(%rsp)
	movq	$0, 1520(%rsp)
	movq	$0, 1512(%rsp)
	movq	$0, 1504(%rsp)
	movq	$0, 1544(%rsp)
	movq	$0, 1536(%rsp)
	movq	$0, 1528(%rsp)
	movq	$0, 1568(%rsp)
	movq	$0, 1560(%rsp)
	movq	$0, 1552(%rsp)
	movq	$0, 1592(%rsp)
	movq	$0, 1584(%rsp)
	movq	$0, 1576(%rsp)
	movq	$0, 1616(%rsp)
	movq	$0, 1608(%rsp)
	movq	$0, 1600(%rsp)
	movb	$1, %al
	testq	%r15, %r15
	je	.LBB3_6
	movq	2224(%rsp), %rax
	shlq	$3, %r15
	movq	(%rax), %rbp
	movq	8(%rax), %r14
	movq	16(%rax), %rax
	movq	%rax, 32(%rsp)
	xorl	%r13d, %r13d
	leaq	1656(%rsp), %r12
	movq	%r15, 40(%rsp)
	.p2align	4
.LBB3_2:
	movq	72(%rsp), %rax
	movq	(%rax,%r13), %rbx
	movq	80(%rsp), %rdi
	movq	%rbx, %rsi
	movq	%r12, %rdx
	callq	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf
	cmpq	$1, %rax
	jne	.LBB3_3
	movq	48(%rsp), %rdi
	movq	%r12, %rsi
	leaq	88(%rsp), %r12
	movq	%r12, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of
	leaq	1632(%rsp), %rdi
	movq	%r12, %rsi
	movq	%rax, %rdx
	movq	56(%rsp), %rcx
	movq	64(%rsp), %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row
	movq	%rbx, 1624(%rsp)
	movq	(%rbp), %rbx
	movq	8(%rbp), %r15
	movq	16(%rbp), %r12
	leaq	8(%rsp), %rdi
	movq	%r14, %rsi
	leaq	1632(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbx
	xorq	16(%rsp), %r15
	xorq	24(%rsp), %r12
	movq	%rbx, (%rbp)
	movq	%r15, 8(%rbp)
	movq	40(%rsp), %r15
	movq	%r12, 16(%rbp)
	leaq	1656(%rsp), %r12
	leaq	8(%rsp), %rdi
	movq	%r14, %rsi
	movq	32(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	24(%rsp), %rax
	movq	%rax, 16(%r14)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%r14)
	movq	%rax, (%r14)
	addq	$8, %r13
	cmpq	%r13, %r15
	jne	.LBB3_2
	movb	$1, %al
	jmp	.LBB3_6
.LBB3_3:
	xorl	%eax, %eax
.LBB3_6:
	addq	$2168, %rsp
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
.Lfunc_end3:
	.size	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_, .Lfunc_end3-_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_:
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
	subq	$2456, %rsp
	.cfi_def_cfa_offset 2512
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 56(%rsp)
	movq	%r8, 48(%rsp)
	movq	%rcx, 72(%rsp)
	movq	%rdx, %r14
	movq	%rsi, 64(%rsp)
	movq	%rdi, 40(%rsp)
	movq	2512(%rsp), %rbx
	leaq	1944(%rsp), %r15
	movl	$512, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 920(%rsp)
	movq	$0, 912(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 944(%rsp)
	movq	$0, 936(%rsp)
	movq	$0, 928(%rsp)
	movq	$0, 968(%rsp)
	movq	$0, 960(%rsp)
	movq	$0, 952(%rsp)
	movq	$0, 992(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 976(%rsp)
	movq	$0, 1016(%rsp)
	movq	$0, 1008(%rsp)
	movq	$0, 1000(%rsp)
	movq	$0, 1040(%rsp)
	movq	$0, 1032(%rsp)
	movq	$0, 1024(%rsp)
	movq	$0, 1064(%rsp)
	movq	$0, 1056(%rsp)
	movq	$0, 1048(%rsp)
	movq	$0, 1088(%rsp)
	movq	$0, 1080(%rsp)
	movq	$0, 1072(%rsp)
	movq	$0, 1112(%rsp)
	movq	$0, 1104(%rsp)
	movq	$0, 1096(%rsp)
	movq	$0, 1136(%rsp)
	movq	$0, 1128(%rsp)
	movq	$0, 1120(%rsp)
	movq	$0, 1160(%rsp)
	movq	$0, 1152(%rsp)
	movq	$0, 1144(%rsp)
	movq	$0, 1184(%rsp)
	movq	$0, 1176(%rsp)
	movq	$0, 1168(%rsp)
	movq	$0, 1208(%rsp)
	movq	$0, 1200(%rsp)
	movq	$0, 1192(%rsp)
	movq	$0, 1232(%rsp)
	movq	$0, 1224(%rsp)
	movq	$0, 1216(%rsp)
	movq	$0, 1256(%rsp)
	movq	$0, 1248(%rsp)
	movq	$0, 1240(%rsp)
	movq	$0, 1280(%rsp)
	movq	$0, 1272(%rsp)
	movq	$0, 1264(%rsp)
	movq	$0, 1304(%rsp)
	movq	$0, 1296(%rsp)
	movq	$0, 1288(%rsp)
	movq	$0, 1328(%rsp)
	movq	$0, 1320(%rsp)
	movq	$0, 1312(%rsp)
	movq	$0, 1352(%rsp)
	movq	$0, 1344(%rsp)
	movq	$0, 1336(%rsp)
	movq	$0, 1376(%rsp)
	movq	$0, 1368(%rsp)
	movq	$0, 1360(%rsp)
	movq	$0, 1400(%rsp)
	movq	$0, 1392(%rsp)
	movq	$0, 1384(%rsp)
	movq	$0, 1424(%rsp)
	movq	$0, 1416(%rsp)
	movq	$0, 1408(%rsp)
	movq	$0, 1448(%rsp)
	movq	$0, 1440(%rsp)
	movq	$0, 1432(%rsp)
	movq	$0, 1472(%rsp)
	movq	$0, 1464(%rsp)
	movq	$0, 1456(%rsp)
	movq	$0, 1496(%rsp)
	movq	$0, 1488(%rsp)
	movq	$0, 1480(%rsp)
	movq	$0, 1520(%rsp)
	movq	$0, 1512(%rsp)
	movq	$0, 1504(%rsp)
	movq	$0, 1544(%rsp)
	movq	$0, 1536(%rsp)
	movq	$0, 1528(%rsp)
	movq	$0, 1568(%rsp)
	movq	$0, 1560(%rsp)
	movq	$0, 1552(%rsp)
	movq	$0, 1592(%rsp)
	movq	$0, 1584(%rsp)
	movq	$0, 1576(%rsp)
	movq	$0, 1616(%rsp)
	movq	$0, 1608(%rsp)
	movq	$0, 1600(%rsp)
	movq	$0, 1640(%rsp)
	movq	$0, 1632(%rsp)
	movq	$0, 1624(%rsp)
	movq	$0, 1664(%rsp)
	movq	$0, 1656(%rsp)
	movq	$0, 1648(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 24(%rsp)
	movq	%rax, 32(%rsp)
	addq	$8, %rax
	movq	%rax, 16(%rsp)
	movq	16(%rbx), %rax
	movq	%rax, 8(%rsp)
	shlq	$3, %r14
	movq	%r14, (%rsp)
	xorl	%eax, %eax
	.p2align	4
.LBB4_1:
	movq	%rax, %r14
	cmpq	%rax, (%rsp)
	je	.LBB4_7
	movq	64(%rsp), %rax
	movq	(%rax,%r14), %rbx
	movq	72(%rsp), %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf
	cmpq	$1, %rax
	jne	.LBB4_7
	movq	40(%rsp), %rdi
	movq	%r15, %r13
	movq	%r15, %rsi
	leaq	136(%rsp), %r15
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of
	leaq	80(%rsp), %rdi
	movq	%r15, %rsi
	movq	%rax, %rdx
	movq	48(%rsp), %rcx
	movq	56(%rsp), %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row
	movq	80(%rsp), %rbp
	movq	88(%rsp), %r15
	movq	96(%rsp), %r12
	movq	32(%rsp), %rax
	movq	(%rax), %rdx
	cmpq	$34, %rdx
	movl	$8, %esi
	cmovbq	16(%rsp), %rsi
	movl	$0, %eax
	cmovaeq	%rax, %rdx
	leaq	1672(%rsp), %rdi
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table
	movq	1672(%rsp), %r8
	cmpq	$34, %r8
	movl	$8, %ecx
	leaq	1680(%rsp), %rax
	cmovbq	%rax, %rcx
	movl	$0, %eax
	cmovaeq	%rax, %r8
	leaq	104(%rsp), %rdi
	movq	24(%rsp), %rsi
	movq	8(%rsp), %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval
	cmpl	$1, 104(%rsp)
	jne	.LBB4_7
	cmpq	112(%rsp), %rbp
	jne	.LBB4_7
	cmpq	120(%rsp), %r15
	jne	.LBB4_7
	movq	%r13, %r15
	leaq	8(%r14), %rax
	cmpq	128(%rsp), %r12
	je	.LBB4_1
.LBB4_7:
	cmpq	%r14, (%rsp)
	sete	%al
	addq	$2456, %rsp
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
	.size	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_, .Lfunc_end4-_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_:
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
	subq	$104, %rsp
	.cfi_def_cfa_offset 160
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, %r12
	movq	%rdi, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$1, 8(%rsp)
	cmpq	%rsi, %r8
	cmovbq	%r8, %r12
	testq	%r12, %r12
	je	.LBB5_3
	movq	%rcx, %r14
	movq	%rdx, %r15
	xorl	%eax, %eax
	leaq	64(%rsp), %rbp
	leaq	40(%rsp), %rbx
	.p2align	4
.LBB5_2:
	leaq	1(%rax), %r13
	movq	24(%rsp), %rcx
	movq	%rcx, 80(%rsp)
	movq	8(%rsp), %rcx
	movq	16(%rsp), %rdx
	movq	%rdx, 72(%rsp)
	movq	%rcx, 64(%rsp)
	movq	%rax, 88(%rsp)
	movq	%r14, 96(%rsp)
	movq	8(%r14), %rcx
	movq	16(%r14), %rdx
	xorl	%esi, %esi
	btq	%rax, %r15
	setb	%sil
	xorq	(%r14), %rsi
	xorq	$1, %rsi
	movq	%rsi, 40(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rdx, 56(%rsp)
	leaq	8(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%rbx, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$24, %r14
	movq	%r13, %rax
	cmpq	%r13, %r12
	jne	.LBB5_2
.LBB5_3:
	movq	24(%rsp), %rax
	movq	32(%rsp), %rdx
	movq	%rax, 16(%rdx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	addq	$104, %rsp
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
.Lfunc_end5:
	.size	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_, .Lfunc_end5-_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_:
.Lfunc_begin6:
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
	subq	$1704, %rsp
	.cfi_def_cfa_offset 1760
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 928(%rsp)
	movq	$0, 920(%rsp)
	movq	$0, 912(%rsp)
	movq	$0, 952(%rsp)
	movq	$0, 944(%rsp)
	movq	$0, 936(%rsp)
	movq	$0, 976(%rsp)
	movq	$0, 968(%rsp)
	movq	$0, 960(%rsp)
	movq	$0, 1000(%rsp)
	movq	$0, 992(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 1024(%rsp)
	movq	$0, 1016(%rsp)
	movq	$0, 1008(%rsp)
	movq	$0, 1048(%rsp)
	movq	$0, 1040(%rsp)
	movq	$0, 1032(%rsp)
	movq	$0, 1072(%rsp)
	movq	$0, 1064(%rsp)
	movq	$0, 1056(%rsp)
	movq	$0, 1096(%rsp)
	movq	$0, 1088(%rsp)
	movq	$0, 1080(%rsp)
	movq	$0, 1120(%rsp)
	movq	$0, 1112(%rsp)
	movq	$0, 1104(%rsp)
	movq	$0, 1144(%rsp)
	movq	$0, 1136(%rsp)
	movq	$0, 1128(%rsp)
	movq	$0, 1168(%rsp)
	movq	$0, 1160(%rsp)
	movq	$0, 1152(%rsp)
	movq	$0, 1192(%rsp)
	movq	$0, 1184(%rsp)
	movq	$0, 1176(%rsp)
	movq	$0, 1216(%rsp)
	movq	$0, 1208(%rsp)
	movq	$0, 1200(%rsp)
	movq	$0, 1240(%rsp)
	movq	$0, 1232(%rsp)
	movq	$0, 1224(%rsp)
	movq	$0, 1264(%rsp)
	movq	$0, 1256(%rsp)
	movq	$0, 1248(%rsp)
	movq	$0, 1288(%rsp)
	movq	$0, 1280(%rsp)
	movq	$0, 1272(%rsp)
	movq	$0, 1312(%rsp)
	movq	$0, 1304(%rsp)
	movq	$0, 1296(%rsp)
	movq	$0, 1336(%rsp)
	movq	$0, 1328(%rsp)
	movq	$0, 1320(%rsp)
	movq	$0, 1360(%rsp)
	movq	$0, 1352(%rsp)
	movq	$0, 1344(%rsp)
	movq	$0, 1384(%rsp)
	movq	$0, 1376(%rsp)
	movq	$0, 1368(%rsp)
	movq	$0, 1408(%rsp)
	movq	$0, 1400(%rsp)
	movq	$0, 1392(%rsp)
	movq	$0, 1432(%rsp)
	movq	$0, 1424(%rsp)
	movq	$0, 1416(%rsp)
	movq	$0, 1456(%rsp)
	movq	$0, 1448(%rsp)
	movq	$0, 1440(%rsp)
	movq	$0, 1480(%rsp)
	movq	$0, 1472(%rsp)
	movq	$0, 1464(%rsp)
	movq	$0, 1504(%rsp)
	movq	$0, 1496(%rsp)
	movq	$0, 1488(%rsp)
	movq	$0, 1528(%rsp)
	movq	$0, 1520(%rsp)
	movq	$0, 1512(%rsp)
	movq	$0, 1552(%rsp)
	movq	$0, 1544(%rsp)
	movq	$0, 1536(%rsp)
	movq	$0, 1576(%rsp)
	movq	$0, 1568(%rsp)
	movq	$0, 1560(%rsp)
	movq	$0, 1600(%rsp)
	movq	$0, 1592(%rsp)
	movq	$0, 1584(%rsp)
	movq	$0, 1624(%rsp)
	movq	$0, 1616(%rsp)
	movq	$0, 1608(%rsp)
	movq	$0, 1648(%rsp)
	movq	$0, 1640(%rsp)
	movq	$0, 1632(%rsp)
	movq	$0, 1672(%rsp)
	movq	$0, 1664(%rsp)
	movq	$0, 1656(%rsp)
	movq	$0, 1696(%rsp)
	movq	$0, 1688(%rsp)
	movq	$0, 1680(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	testq	%rsi, %rsi
	je	.LBB6_9
	testq	%r9, %r9
	je	.LBB6_10
	xorl	%edi, %edi
	leaq	168(%rsp), %r15
	leaq	104(%rsp), %r14
	leaq	8(%rsp), %r12
	movq	%rdx, 64(%rsp)
	movq	%r9, 56(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%r8, 40(%rsp)
	movq	%rsi, 32(%rsp)
.LBB6_3:
	cmpq	%rcx, %rdi
	jae	.LBB6_4
	leaq	(%rdi,%rdi,2), %rax
	movq	16(%rdx,%rax,8), %rcx
	movq	%rcx, 16(%rbx)
	movq	(%rdx,%rax,8), %rcx
	movq	8(%rdx,%rax,8), %rax
	movq	%rax, 8(%rbx)
	movq	%rcx, (%rbx)
	jmp	.LBB6_6
	.p2align	4
.LBB6_4:
	movq	$0, 16(%rbx)
	movq	$0, 8(%rbx)
	movq	$0, (%rbx)
.LBB6_6:
	incq	%rdi
	movq	%rdi, 72(%rsp)
	movq	%r8, %rbp
	movq	%r9, %r13
	.p2align	4
.LBB6_7:
	cmpb	$0, (%r14)
	je	.LBB6_8
	movb	$0, (%r14)
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	16(%rbp), %rdx
	xorq	$1, %rax
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, 24(%rsp)
	leaq	80(%rsp), %rdi
	movq	%r15, %rsi
	movq	%r12, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	%r12, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	xorq	80(%rsp), %rax
	xorq	88(%rsp), %rcx
	movq	24(%rsp), %rdx
	xorq	96(%rsp), %rdx
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movq	%rdx, 16(%rbx)
	addq	$24, %rbp
	addq	$24, %r15
	incq	%r14
	decq	%r13
	jne	.LBB6_7
	jmp	.LBB6_12
	.p2align	4
.LBB6_8:
	movb	$1, (%r14)
	movq	16(%rbx), %rax
	movq	%rax, 16(%r15)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	movq	32(%rsp), %rsi
	movq	72(%rsp), %rdi
	cmpq	%rsi, %rdi
	movq	64(%rsp), %rdx
	movq	56(%rsp), %r9
	movq	48(%rsp), %rcx
	movq	40(%rsp), %r8
	leaq	168(%rsp), %r15
	leaq	104(%rsp), %r14
	jne	.LBB6_3
	jmp	.LBB6_9
.LBB6_10:
	testq	%rcx, %rcx
	je	.LBB6_9
	movq	16(%rdx), %rax
	movq	%rax, 16(%rbx)
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	jmp	.LBB6_12
.LBB6_9:
	movq	$0, 16(%rbx)
	movq	$0, 8(%rbx)
	movq	$0, (%rbx)
.LBB6_12:
	addq	$1704, %rsp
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
.Lfunc_end6:
	.size	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_, .Lfunc_end6-_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_:
.Lfunc_begin7:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	subq	$208, %rsp
	.cfi_def_cfa_offset 224
	.cfi_offset %rbx, -16
	movq	%rdi, %rbx
	movq	$0, 200(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	(%rsi), %rax
	movq	%rax, 8(%rsp)
	movq	8(%rsi), %rax
	movq	%rax, 16(%rsp)
	movq	16(%rsi), %rax
	movq	%rax, 24(%rsp)
	movq	24(%rsi), %rax
	movq	%rax, 32(%rsp)
	movq	32(%rsi), %rax
	movq	%rax, 40(%rsp)
	movq	40(%rsi), %rax
	movq	%rax, 48(%rsp)
	movq	48(%rsi), %rax
	movq	%rax, 56(%rsp)
	movq	56(%rsi), %rax
	movq	%rax, 64(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 128(%rsp)
	movq	$1, 72(%rsp)
	movabsq	$-9223372036854775808, %rax
	movq	%rax, 136(%rsp)
	leaq	8(%rsp), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	24(%rsp), %rdx
	movq	32(%rsp), %rsi
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movq	%rdx, 16(%rbx)
	movq	%rsi, 24(%rbx)
	addq	$208, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end7:
	.size	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_, .Lfunc_end7-_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_:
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
	subq	$280, %rsp
	.cfi_def_cfa_offset 336
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, %r13
	movq	%rcx, %rbp
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	leaq	80(%rsp), %rdi
	movl	$200, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movzwl	%r14w, %eax
	imull	$61681, %eax, %eax
	shrl	$23, %eax
	movq	%rax, 24(%rsp)
	movq	8(%rbp), %rsi
	movq	32(%rbp), %rcx
	cmpq	$135, %r14
	ja	.LBB8_2
	shlq	$3, %rcx
	movq	%r13, %rax
	mulq	%rcx
	movq	(%rbp), %rbp
	seto	%dl
	movq	%rsi, %rdi
	subq	%rax, %rdi
	movq	%rdi, 64(%rsp)
	subq	%rcx, %rdi
	movq	%rcx, %rbx
	jmp	.LBB8_83
.LBB8_2:
	leaq	(,%rcx,8), %rbx
	movq	%r13, %rax
	mulq	%rbx
	seto	%dl
	movq	%rsi, 16(%rsp)
	movq	%rax, 48(%rsp)
	subq	%rax, %rsi
	setb	%al
	movb	%dl, 15(%rsp)
	orb	%dl, %al
	movq	(%rbp), %rbp
	movq	%rsi, %rdx
	subq	%rbx, %rdx
	movq	%rdx, 40(%rsp)
	cmpb	$1, %al
	movq	%rsi, 64(%rsp)
	jne	.LBB8_6
	movq	%r12, 32(%rsp)
	movq	%rbp, %r12
	movq	%r14, %rbp
	leaq	80(%rsp), %r13
	movq	24(%rsp), %r14
	.p2align	4
.LBB8_4:
	movq	%r13, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	decq	%r14
	jne	.LBB8_4
	movq	%rbp, %r14
	movq	%r12, %rbp
	movq	32(%rsp), %r12
	jmp	.LBB8_82
.LBB8_6:
	movq	%r14, 56(%rsp)
	cmpq	%rbx, %rsi
	jae	.LBB8_10
	leaq	80(%rsp), %r13
	movq	24(%rsp), %r14
	.p2align	4
.LBB8_8:
	movq	%r13, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	decq	%r14
	jne	.LBB8_8
	movq	56(%rsp), %r14
	jmp	.LBB8_82
.LBB8_10:
	movq	%r12, 32(%rsp)
	notq	%r13
	imulq	%rcx, %r13
	movq	16(%rsp), %rax
	leaq	(%rax,%r13,8), %rax
	movq	%rbp, 72(%rsp)
	leaq	(%rax,%rbp), %r13
	addq	$128, %r13
	movq	24(%rsp), %rcx
	movl	%ecx, %eax
	shll	$7, %eax
	leaq	(%rax,%rcx,8), %rbp
	movl	$16, %r12d
	xorl	%r14d, %r14d
	jmp	.LBB8_13
	.p2align	4
.LBB8_11:
	xorl	%eax, %eax
.LBB8_12:
	xorq	%rax, 208(%rsp)
	leaq	80(%rsp), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	addq	$136, %r14
	addq	$17, %r12
	cmpq	%r14, %rbp
	je	.LBB8_81
.LBB8_13:
	leaq	-16(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_16
	cmpq	%r14, %rbx
	jbe	.LBB8_16
	movq	-128(%r13,%r14), %rax
	xorq	%rax, 80(%rsp)
	leaq	-15(%r12), %rax
	cmpq	%r15, %rax
	jb	.LBB8_17
	jmp	.LBB8_20
	.p2align	4
.LBB8_16:
	xorl	%eax, %eax
	xorq	%rax, 80(%rsp)
	leaq	-15(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_20
.LBB8_17:
	leaq	8(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_20
	movq	-120(%r13,%r14), %rax
	xorq	%rax, 88(%rsp)
	leaq	-14(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_24
	jmp	.LBB8_21
	.p2align	4
.LBB8_20:
	xorl	%eax, %eax
	xorq	%rax, 88(%rsp)
	leaq	-14(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_24
.LBB8_21:
	leaq	16(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_24
	movq	-112(%r13,%r14), %rax
	xorq	%rax, 96(%rsp)
	leaq	-13(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_28
	jmp	.LBB8_25
	.p2align	4
.LBB8_24:
	xorl	%eax, %eax
	xorq	%rax, 96(%rsp)
	leaq	-13(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_28
.LBB8_25:
	leaq	24(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_28
	movq	-104(%r13,%r14), %rax
	xorq	%rax, 104(%rsp)
	leaq	-12(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_32
	jmp	.LBB8_29
	.p2align	4
.LBB8_28:
	xorl	%eax, %eax
	xorq	%rax, 104(%rsp)
	leaq	-12(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_32
.LBB8_29:
	leaq	32(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_32
	movq	-96(%r13,%r14), %rax
	xorq	%rax, 112(%rsp)
	leaq	-11(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_36
	jmp	.LBB8_33
	.p2align	4
.LBB8_32:
	xorl	%eax, %eax
	xorq	%rax, 112(%rsp)
	leaq	-11(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_36
.LBB8_33:
	leaq	40(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_36
	movq	-88(%r13,%r14), %rax
	xorq	%rax, 120(%rsp)
	leaq	-10(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_40
	jmp	.LBB8_37
	.p2align	4
.LBB8_36:
	xorl	%eax, %eax
	xorq	%rax, 120(%rsp)
	leaq	-10(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_40
.LBB8_37:
	leaq	48(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_40
	movq	-80(%r13,%r14), %rax
	xorq	%rax, 128(%rsp)
	leaq	-9(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_44
	jmp	.LBB8_41
	.p2align	4
.LBB8_40:
	xorl	%eax, %eax
	xorq	%rax, 128(%rsp)
	leaq	-9(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_44
.LBB8_41:
	leaq	56(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_44
	movq	-72(%r13,%r14), %rax
	xorq	%rax, 136(%rsp)
	leaq	-8(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_48
	jmp	.LBB8_45
	.p2align	4
.LBB8_44:
	xorl	%eax, %eax
	xorq	%rax, 136(%rsp)
	leaq	-8(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_48
.LBB8_45:
	leaq	64(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_48
	movq	-64(%r13,%r14), %rax
	xorq	%rax, 144(%rsp)
	leaq	-7(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_52
	jmp	.LBB8_49
	.p2align	4
.LBB8_48:
	xorl	%eax, %eax
	xorq	%rax, 144(%rsp)
	leaq	-7(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_52
.LBB8_49:
	leaq	72(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_52
	movq	-56(%r13,%r14), %rax
	xorq	%rax, 152(%rsp)
	leaq	-6(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_56
	jmp	.LBB8_53
	.p2align	4
.LBB8_52:
	xorl	%eax, %eax
	xorq	%rax, 152(%rsp)
	leaq	-6(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_56
.LBB8_53:
	leaq	80(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_56
	movq	-48(%r13,%r14), %rax
	xorq	%rax, 160(%rsp)
	leaq	-5(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_60
	jmp	.LBB8_57
	.p2align	4
.LBB8_56:
	xorl	%eax, %eax
	xorq	%rax, 160(%rsp)
	leaq	-5(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_60
.LBB8_57:
	leaq	88(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_60
	movq	-40(%r13,%r14), %rax
	xorq	%rax, 168(%rsp)
	leaq	-4(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_64
	jmp	.LBB8_61
	.p2align	4
.LBB8_60:
	xorl	%eax, %eax
	xorq	%rax, 168(%rsp)
	leaq	-4(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_64
.LBB8_61:
	leaq	96(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_64
	movq	-32(%r13,%r14), %rax
	xorq	%rax, 176(%rsp)
	leaq	-3(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_68
	jmp	.LBB8_65
	.p2align	4
.LBB8_64:
	xorl	%eax, %eax
	xorq	%rax, 176(%rsp)
	leaq	-3(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_68
.LBB8_65:
	leaq	104(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_68
	movq	-24(%r13,%r14), %rax
	xorq	%rax, 184(%rsp)
	leaq	-2(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_72
	jmp	.LBB8_69
	.p2align	4
.LBB8_68:
	xorl	%eax, %eax
	xorq	%rax, 184(%rsp)
	leaq	-2(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_72
.LBB8_69:
	leaq	112(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_72
	movq	-16(%r13,%r14), %rax
	xorq	%rax, 192(%rsp)
	leaq	-1(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_77
	jmp	.LBB8_73
	.p2align	4
.LBB8_72:
	xorl	%eax, %eax
	xorq	%rax, 192(%rsp)
	leaq	-1(%r12), %rax
	cmpq	%r15, %rax
	jae	.LBB8_77
.LBB8_73:
	leaq	120(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_77
	movq	-8(%r13,%r14), %rax
	xorq	%rax, 200(%rsp)
	cmpq	%r15, %r12
	jae	.LBB8_11
	jmp	.LBB8_78
	.p2align	4
.LBB8_77:
	xorl	%eax, %eax
	xorq	%rax, 200(%rsp)
	cmpq	%r15, %r12
	jae	.LBB8_11
.LBB8_78:
	leaq	128(%r14), %rax
	cmpq	%rax, %rbx
	jbe	.LBB8_11
	movq	(%r13,%r14), %rax
	jmp	.LBB8_12
.LBB8_81:
	movq	32(%rsp), %r12
	movq	56(%rsp), %r14
	movq	72(%rsp), %rbp
.LBB8_82:
	movq	16(%rsp), %rsi
	movq	48(%rsp), %rax
	movq	40(%rsp), %rdi
	movzbl	15(%rsp), %edx
.LBB8_83:
	cmpq	%rax, %rsi
	setb	%al
	orb	%dl, %al
	movq	24(%rsp), %rdx
	jne	.LBB8_155
	cmpq	%rbx, 64(%rsp)
	jb	.LBB8_155
	movl	%edx, %eax
	shll	$4, %eax
	addq	%rdx, %rax
	addq	%rdi, %rbp
	cmpq	%r15, %rax
	jae	.LBB8_88
	movl	%edx, %ecx
	shll	$7, %ecx
	leaq	(%rcx,%rdx,8), %rcx
	cmpq	%rcx, %rbx
	jbe	.LBB8_88
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 80(%rsp)
	leaq	1(%rax), %rcx
	cmpq	%r15, %rcx
	jb	.LBB8_89
	jmp	.LBB8_92
.LBB8_88:
	xorl	%ecx, %ecx
	xorq	%rcx, 80(%rsp)
	leaq	1(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_92
.LBB8_89:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_92
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 88(%rsp)
	leaq	2(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_96
	jmp	.LBB8_93
.LBB8_92:
	xorl	%ecx, %ecx
	xorq	%rcx, 88(%rsp)
	leaq	2(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_96
.LBB8_93:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_96
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 96(%rsp)
	leaq	3(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_100
	jmp	.LBB8_97
.LBB8_96:
	xorl	%ecx, %ecx
	xorq	%rcx, 96(%rsp)
	leaq	3(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_100
.LBB8_97:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_100
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 104(%rsp)
	leaq	4(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_104
	jmp	.LBB8_101
.LBB8_100:
	xorl	%ecx, %ecx
	xorq	%rcx, 104(%rsp)
	leaq	4(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_104
.LBB8_101:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_104
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 112(%rsp)
	leaq	5(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_108
	jmp	.LBB8_105
.LBB8_104:
	xorl	%ecx, %ecx
	xorq	%rcx, 112(%rsp)
	leaq	5(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_108
.LBB8_105:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_108
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 120(%rsp)
	leaq	6(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_112
	jmp	.LBB8_109
.LBB8_108:
	xorl	%ecx, %ecx
	xorq	%rcx, 120(%rsp)
	leaq	6(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_112
.LBB8_109:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_112
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 128(%rsp)
	leaq	7(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_116
	jmp	.LBB8_113
.LBB8_112:
	xorl	%ecx, %ecx
	xorq	%rcx, 128(%rsp)
	leaq	7(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_116
.LBB8_113:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_116
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 136(%rsp)
	leaq	8(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_120
	jmp	.LBB8_117
.LBB8_116:
	xorl	%ecx, %ecx
	xorq	%rcx, 136(%rsp)
	leaq	8(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_120
.LBB8_117:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_120
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 144(%rsp)
	leaq	9(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_124
	jmp	.LBB8_121
.LBB8_120:
	xorl	%ecx, %ecx
	xorq	%rcx, 144(%rsp)
	leaq	9(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_124
.LBB8_121:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_124
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 152(%rsp)
	leaq	10(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_128
	jmp	.LBB8_125
.LBB8_124:
	xorl	%ecx, %ecx
	xorq	%rcx, 152(%rsp)
	leaq	10(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_128
.LBB8_125:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_128
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 160(%rsp)
	leaq	11(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_132
	jmp	.LBB8_129
.LBB8_128:
	xorl	%ecx, %ecx
	xorq	%rcx, 160(%rsp)
	leaq	11(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_132
.LBB8_129:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_132
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 168(%rsp)
	leaq	12(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_136
	jmp	.LBB8_133
.LBB8_132:
	xorl	%ecx, %ecx
	xorq	%rcx, 168(%rsp)
	leaq	12(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_136
.LBB8_133:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_136
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 176(%rsp)
	leaq	13(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_140
	jmp	.LBB8_137
.LBB8_136:
	xorl	%ecx, %ecx
	xorq	%rcx, 176(%rsp)
	leaq	13(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_140
.LBB8_137:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_140
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 184(%rsp)
	leaq	14(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_144
	jmp	.LBB8_141
.LBB8_140:
	xorl	%ecx, %ecx
	xorq	%rcx, 184(%rsp)
	leaq	14(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_144
.LBB8_141:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_144
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 192(%rsp)
	leaq	15(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_148
	jmp	.LBB8_145
.LBB8_144:
	xorl	%ecx, %ecx
	xorq	%rcx, 192(%rsp)
	leaq	15(%rax), %rcx
	cmpq	%r15, %rcx
	jae	.LBB8_148
.LBB8_145:
	shll	$3, %ecx
	cmpq	%rcx, %rbx
	jbe	.LBB8_148
	movq	(%rbp,%rcx), %rcx
	xorq	%rcx, 200(%rsp)
	addq	$16, %rax
	cmpq	%r15, %rax
	jae	.LBB8_153
	jmp	.LBB8_149
.LBB8_148:
	xorl	%ecx, %ecx
	xorq	%rcx, 200(%rsp)
	addq	$16, %rax
	cmpq	%r15, %rax
	jae	.LBB8_153
.LBB8_149:
	shll	$3, %eax
	cmpq	%rax, %rbx
	jbe	.LBB8_153
	movq	(%rbp,%rax), %rax
	jmp	.LBB8_154
.LBB8_153:
	xorl	%eax, %eax
.LBB8_154:
	xorq	%rax, 208(%rsp)
.LBB8_155:
	movl	%r14d, %eax
	movl	$4042322161, %ecx
	imulq	%rax, %rcx
	shrq	$39, %rcx
	movl	%ecx, %eax
	shll	$7, %ecx
	leal	(%rcx,%rax,8), %eax
	subl	%eax, %r14d
	leal	(,%r14,8), %ecx
	movl	$1, %eax
	shlq	%cl, %rax
	andl	$248, %r14d
	xorq	%rax, 80(%rsp,%r14)
	xorb	$-128, 215(%rsp)
	leaq	80(%rsp), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	movq	80(%rsp), %rax
	movq	88(%rsp), %rcx
	movq	96(%rsp), %rdx
	movq	104(%rsp), %rsi
	movq	%rax, (%r12)
	movq	%rcx, 8(%r12)
	movq	%rdx, 16(%r12)
	movq	%rsi, 24(%r12)
	addq	$280, %rsp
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
	.size	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_, .Lfunc_end8-_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_,"ax",@progbits
	.p2align	4
	.type	_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_:
.Lfunc_begin9:
	.cfi_startproc
	testq	%rsi, %rsi
	je	.LBB9_19
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	$-1, %rax
	xorl	%r8d, %r8d
	jmp	.LBB9_2
	.p2align	4
.LBB9_17:
	incq	%r8
	incq	%rax
	cmpq	%rsi, %r8
	je	.LBB9_18
.LBB9_2:
	testq	%r8, %r8
	je	.LBB9_17
	movq	(%rdi,%r8,8), %r9
	movq	%rax, %r10
	.p2align	4
.LBB9_4:
	movq	(%rdi,%r10,8), %r11
	cmpq	%rcx, %r11
	jae	.LBB9_5
	movq	(%rdx,%r11,8), %r14
	cmpq	%rcx, %r9
	jb	.LBB9_9
.LBB9_8:
	xorl	%ebx, %ebx
	jmp	.LBB9_10
	.p2align	4
.LBB9_5:
	xorl	%r14d, %r14d
	cmpq	%rcx, %r9
	jae	.LBB9_8
.LBB9_9:
	movq	(%rdx,%r9,8), %rbx
	cmpq	%rbx, %r14
	jb	.LBB9_15
.LBB9_10:
	cmpq	%rcx, %r11
	jae	.LBB9_11
	movq	(%rdx,%r11,8), %r14
	cmpq	%r11, %r9
	jb	.LBB9_14
	jmp	.LBB9_17
	.p2align	4
.LBB9_11:
	xorl	%r14d, %r14d
	cmpq	%r11, %r9
	jae	.LBB9_17
.LBB9_14:
	cmpq	%r14, %rbx
	jne	.LBB9_17
.LBB9_15:
	movq	%r11, 8(%rdi,%r10,8)
	movq	%r9, (%rdi,%r10,8)
	movq	%r10, %r11
	addq	$-1, %r11
	jae	.LBB9_17
	cmpq	%rsi, %r10
	movq	%r11, %r10
	jb	.LBB9_4
	jmp	.LBB9_17
.LBB9_18:
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
.LBB9_19:
	retq
.Lfunc_end9:
	.size	_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_, .Lfunc_end9-_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce:
.Lfunc_begin10:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	movq	%rdi, %rbx
	movl	$4, %edx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	movq	16(%rbx), %rdx
	movq	24(%rbx), %rcx
	movq	(%rbx), %rsi
	xorq	%rcx, %rsi
	movq	%rcx, %rax
	xorq	8(%rbx), %rcx
	movq	$1, 336(%rbx)
	movq	%rsi, 344(%rbx)
	movq	%rcx, 352(%rbx)
	movq	%rdx, 360(%rbx)
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end10:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce, .Lfunc_end10-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input:
.Lfunc_begin11:
	.cfi_startproc
	movq	328(%rdi), %rax
	testq	%rax, %rax
	je	.LBB11_1
	movq	200(%rdi), %rcx
	movq	208(%rdi), %rdx
	movq	216(%rdi), %rsi
	movq	224(%rdi), %r8
	movq	%rcx, (%rdi)
	movq	%rdx, 8(%rdi)
	movq	%rsi, 16(%rdi)
	movq	%r8, 24(%rdi)
	cmpq	$1, %rax
	je	.LBB11_3
	movq	232(%rdi), %rcx
	movq	240(%rdi), %rdx
	movq	248(%rdi), %rsi
	movq	256(%rdi), %r8
	movq	%rcx, 32(%rdi)
	movq	%rdx, 40(%rdi)
	movq	%rsi, 48(%rdi)
	movq	%r8, 56(%rdi)
	cmpq	$2, %rax
	jbe	.LBB11_5
	movq	264(%rdi), %rcx
	movq	272(%rdi), %rdx
	movq	280(%rdi), %rsi
	movq	288(%rdi), %r8
	movq	%rcx, 64(%rdi)
	movq	%rdx, 72(%rdi)
	movq	%rsi, 80(%rdi)
	movq	%r8, 88(%rdi)
	cmpq	$3, %rax
	je	.LBB11_7
	movq	296(%rdi), %rsi
	movq	304(%rdi), %rdx
	movq	312(%rdi), %rcx
	movq	320(%rdi), %rax
	jmp	.LBB11_9
.LBB11_1:
	movq	$0, (%rdi)
	movq	$0, 8(%rdi)
	movq	$0, 16(%rdi)
	movq	$0, 24(%rdi)
.LBB11_3:
	movq	$0, 32(%rdi)
	movq	$0, 40(%rdi)
	movq	$0, 48(%rdi)
	movq	$0, 56(%rdi)
.LBB11_5:
	movq	$0, 64(%rdi)
	movq	$0, 72(%rdi)
	movq	$0, 80(%rdi)
	movq	$0, 88(%rdi)
.LBB11_7:
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	xorl	%esi, %esi
.LBB11_9:
	movq	%rsi, 96(%rdi)
	movq	%rdx, 104(%rdi)
	movq	%rcx, 112(%rdi)
	movq	%rax, 120(%rdi)
	retq
.Lfunc_end11:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input, .Lfunc_end11-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb:
.Lfunc_begin12:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %rbx
	movq	328(%rdi), %rax
	cmpq	$4, %rax
	jb	.LBB12_2
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	movq	328(%rbx), %rax
	cmpq	$3, %rax
	ja	.LBB12_3
.LBB12_2:
	movq	%rax, %rcx
	shlq	$5, %rcx
	movq	16(%r15), %rdx
	movq	%rdx, 216(%rbx,%rcx)
	movq	(%r15), %rdx
	movq	8(%r15), %rsi
	movq	%rsi, 208(%rbx,%rcx)
	movq	%rdx, 200(%rbx,%rcx)
	movq	%r14, 224(%rbx,%rcx)
	incq	%rax
	movq	%rax, 328(%rbx)
.LBB12_3:
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end12:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb, .Lfunc_end12-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex:
.Lfunc_begin13:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	movq	%rdi, %rbx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input
	movq	%rbx, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	movq	$0, 328(%rbx)
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end13:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex, .Lfunc_end13-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze:
.Lfunc_begin14:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	pushq	%rax
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	%rdi, %rbx
	movq	336(%rsi), %rax
	movq	$0, 336(%rsi)
	cmpq	$1, %rax
	jne	.LBB14_3
	movq	360(%rsi), %rax
	movq	%rax, 16(%rbx)
	movq	344(%rsi), %rax
	movq	352(%rsi), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.LBB14_3:
	.cfi_def_cfa_offset 32
	movq	%rsi, %rdi
	movq	%rsi, %r14
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	movq	24(%r14), %rax
	movq	(%r14), %rcx
	xorq	%rax, %rcx
	xorq	8(%r14), %rax
	movq	16(%r14), %rdx
	movq	%rcx, (%rbx)
	movq	%rax, 8(%rbx)
	movq	%rdx, 16(%rbx)
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end14:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze, .Lfunc_end14-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_:
.Lfunc_begin15:
	.cfi_startproc
	movb	$1, %al
	testq	%rdx, %rdx
	je	.LBB15_6
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rcx
	movq	(%rdi), %rdx
	cmpq	$31, %rdx
	movl	$30, %r8d
	cmovaeq	%rdx, %r8
	leaq	(%rdx,%rdx,2), %r9
	incq	%rdx
	leaq	(%rdi,%r9,8), %r9
	addq	$8, %r9
	negq	%r8
	xorl	%r10d, %r10d
	.p2align	4
.LBB15_2:
	leaq	(%r8,%rdx), %r11
	cmpq	$1, %r11
	je	.LBB15_3
	leaq	(%rsi,%r10), %r11
	movq	16(%r11), %rbx
	movq	%rbx, 16(%r9,%r10)
	movq	(%r11), %rbx
	movq	8(%r11), %r11
	movq	%r11, 8(%r9,%r10)
	movq	%rbx, (%r9,%r10)
	movq	%rdx, (%rdi)
	addq	$24, %r10
	incq	%rdx
	cmpq	%r10, %rcx
	jne	.LBB15_2
	jmp	.LBB15_5
.LBB15_3:
	xorl	%eax, %eax
.LBB15_5:
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
.LBB15_6:
	retq
.Lfunc_end15:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_, .Lfunc_end15-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_:
.Lfunc_begin16:
	.cfi_startproc
	movb	$1, %al
	testq	%rdx, %rdx
	je	.LBB16_6
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rcx
	movq	(%rdi), %rdx
	cmpq	$33, %rdx
	movl	$32, %r8d
	cmovaeq	%rdx, %r8
	leaq	(%rdx,%rdx,2), %r9
	incq	%rdx
	leaq	(%rdi,%r9,8), %r9
	addq	$8, %r9
	negq	%r8
	xorl	%r10d, %r10d
	.p2align	4
.LBB16_2:
	leaq	(%r8,%rdx), %r11
	cmpq	$1, %r11
	je	.LBB16_3
	leaq	(%rsi,%r10), %r11
	movq	16(%r11), %rbx
	movq	%rbx, 16(%r9,%r10)
	movq	(%r11), %rbx
	movq	8(%r11), %r11
	movq	%r11, 8(%r9,%r10)
	movq	%rbx, (%r9,%r10)
	movq	%rdx, (%rdi)
	addq	$24, %r10
	incq	%rdx
	cmpq	%r10, %rcx
	jne	.LBB16_2
	jmp	.LBB16_5
.LBB16_3:
	xorl	%eax, %eax
.LBB16_5:
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
.LBB16_6:
	retq
.Lfunc_end16:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_, .Lfunc_end16-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_:
.Lfunc_begin17:
	.cfi_startproc
	movb	$1, %al
	testq	%rdx, %rdx
	je	.LBB17_6
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rcx
	movq	(%rdi), %rdx
	cmpq	$37, %rdx
	movl	$36, %r8d
	cmovaeq	%rdx, %r8
	leaq	(%rdx,%rdx,2), %r9
	incq	%rdx
	leaq	(%rdi,%r9,8), %r9
	addq	$8, %r9
	negq	%r8
	xorl	%r10d, %r10d
	.p2align	4
.LBB17_2:
	leaq	(%r8,%rdx), %r11
	cmpq	$1, %r11
	je	.LBB17_3
	leaq	(%rsi,%r10), %r11
	movq	16(%r11), %rbx
	movq	%rbx, 16(%r9,%r10)
	movq	(%r11), %rbx
	movq	8(%r11), %r11
	movq	%r11, 8(%r9,%r10)
	movq	%rbx, (%r9,%r10)
	movq	%rdx, (%rdi)
	addq	$24, %r10
	incq	%rdx
	cmpq	%r10, %rcx
	jne	.LBB17_2
	jmp	.LBB17_5
.LBB17_3:
	xorl	%eax, %eax
.LBB17_5:
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
.LBB17_6:
	retq
.Lfunc_end17:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_, .Lfunc_end17-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_:
.Lfunc_begin18:
	.cfi_startproc
	movb	$1, %al
	testq	%rdx, %rdx
	je	.LBB18_6
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rcx
	movq	(%rdi), %rdx
	cmpq	$64, %rdx
	movl	$63, %r8d
	cmovaeq	%rdx, %r8
	leaq	(%rdx,%rdx,2), %r9
	incq	%rdx
	leaq	(%rdi,%r9,8), %r9
	addq	$8, %r9
	negq	%r8
	xorl	%r10d, %r10d
	.p2align	4
.LBB18_2:
	leaq	(%r8,%rdx), %r11
	cmpq	$1, %r11
	je	.LBB18_3
	leaq	(%rsi,%r10), %r11
	movq	16(%r11), %rbx
	movq	%rbx, 16(%r9,%r10)
	movq	(%r11), %rbx
	movq	8(%r11), %r11
	movq	%r11, 8(%r9,%r10)
	movq	%rbx, (%r9,%r10)
	movq	%rdx, (%rdi)
	addq	$24, %r10
	incq	%rdx
	cmpq	%r10, %rcx
	jne	.LBB18_2
	jmp	.LBB18_5
.LBB18_3:
	xorl	%eax, %eax
.LBB18_5:
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
.LBB18_6:
	retq
.Lfunc_end18:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_, .Lfunc_end18-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_:
.Lfunc_begin19:
	.cfi_startproc
	movb	$1, %al
	testq	%rdx, %rdx
	je	.LBB19_6
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rcx
	movq	(%rdi), %rdx
	cmpq	$68, %rdx
	movl	$67, %r8d
	cmovaeq	%rdx, %r8
	leaq	(%rdx,%rdx,2), %r9
	incq	%rdx
	leaq	(%rdi,%r9,8), %r9
	addq	$8, %r9
	negq	%r8
	xorl	%r10d, %r10d
	.p2align	4
.LBB19_2:
	leaq	(%r8,%rdx), %r11
	cmpq	$1, %r11
	je	.LBB19_3
	leaq	(%rsi,%r10), %r11
	movq	16(%r11), %rbx
	movq	%rbx, 16(%r9,%r10)
	movq	(%r11), %rbx
	movq	8(%r11), %r11
	movq	%r11, 8(%r9,%r10)
	movq	%rbx, (%r9,%r10)
	movq	%rdx, (%rdi)
	addq	$24, %r10
	incq	%rdx
	cmpq	%r10, %rcx
	jne	.LBB19_2
	jmp	.LBB19_5
.LBB19_3:
	xorl	%eax, %eax
.LBB19_5:
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
.LBB19_6:
	retq
.Lfunc_end19:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_, .Lfunc_end19-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval,@function
_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval:
.Lfunc_begin20:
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
	subq	$264, %rsp
	.cfi_def_cfa_offset 320
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, 24(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%rsi, %r13
	movq	%rdi, %r12
	movq	(%rsi), %rbx
	movq	8(%rsi), %r15
	movq	16(%rsi), %rdi
	movq	%rdi, 48(%rsp)
	callq	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement
	testq	%r15, %r15
	je	.LBB20_2
	leaq	24(%rbx), %rbp
	movq	16(%rbx), %rcx
	movq	%rcx, 120(%rsp)
	movq	(%rbx), %rcx
	movq	8(%rbx), %rsi
	movq	%rsi, 112(%rsp)
	movq	%rcx, 104(%rsp)
	jmp	.LBB20_3
.LBB20_2:
	movq	$0, 120(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	movq	%rbx, %rbp
.LBB20_3:
	movq	32(%r13), %rcx
	movq	(%rcx), %rsi
	addq	$8, %rcx
	xorl	%r8d, %r8d
	cmpq	$37, %rsi
	movl	$8, %r14d
	cmovaeq	%r14, %rcx
	movq	24(%r13), %r9
	cmovbq	%rsi, %r8
	addq	$24, %r9
	leaq	176(%rsp), %rdi
	movq	%rax, %rsi
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpl	$1, 176(%rsp)
	jne	.LBB20_6
	movq	%r12, 40(%rsp)
	leaq	(%r15,%r15,2), %rax
	leaq	(%rbx,%rax,8), %rax
	movq	%rax, 8(%rsp)
	movq	200(%rsp), %rax
	movq	%rax, 232(%rsp)
	movq	184(%rsp), %rax
	movq	192(%rsp), %rcx
	movq	%rcx, 224(%rsp)
	movq	%rax, 216(%rsp)
	leaq	56(%rsp), %rdi
	leaq	104(%rsp), %rsi
	leaq	216(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	%r13, 208(%rsp)
	movq	40(%r13), %rax
	movq	(%rax), %rcx
	addq	$8, %rax
	imulq	$904, %rcx, %rdx
	xorl	%r12d, %r12d
	cmpq	$161, %rcx
	cmovbq	%rax, %r14
	cmovbq	%rdx, %r12
	movq	56(%rsp), %rax
	movq	%rax, 32(%rsp)
	testq	%r12, %r12
	je	.LBB20_5
	movq	48(%rsp), %rax
	leaq	128(%rax), %rsi
	movq	64(%rsp), %r15
	movq	72(%rsp), %r13
	addq	$16, %r14
	movq	8(%rsp), %rcx
	jmp	.LBB20_8
	.p2align	4
.LBB20_12:
	addq	$904, %r14
	addq	$-904, %r12
	je	.LBB20_13
.LBB20_8:
	movq	-16(%r14), %rax
	cmpq	$262, %rax
	jae	.LBB20_12
	leaq	(%rax,%rax,2), %rax
	cmpq	$0, (%rsi,%rax,8)
	je	.LBB20_12
	cmpq	%rcx, %rbp
	je	.LBB20_15
	movq	16(%rbp), %rcx
	movq	%rcx, 168(%rsp)
	movq	(%rbp), %rcx
	movq	8(%rbp), %rdx
	addq	$24, %rbp
	movq	%rdx, 160(%rsp)
	movq	%rcx, 152(%rsp)
	jmp	.LBB20_16
.LBB20_15:
	movq	$0, 168(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	%rcx, %rbp
.LBB20_16:
	movq	%rsi, %rbx
	leaq	(%rsi,%rax,8), %rax
	movq	8(%rax), %rsi
	movq	-8(%r14), %r8
	cmpq	$37, %r8
	movl	$8, %ecx
	cmovbq	%r14, %rcx
	movq	16(%rax), %rdx
	movl	$0, %eax
	cmovaeq	%rax, %r8
	movq	48(%rsp), %rax
	movq	16(%rax), %r9
	leaq	176(%rsp), %rdi
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpl	$1, 176(%rsp)
	jne	.LBB20_18
	leaq	184(%rsp), %rcx
	movq	16(%rcx), %rax
	movq	%rax, 256(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 248(%rsp)
	movq	%rax, 240(%rsp)
	leaq	80(%rsp), %rdi
	leaq	152(%rsp), %rsi
	leaq	240(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	32(%rsp), %rax
	xorq	80(%rsp), %rax
	xorq	88(%rsp), %r15
	xorq	96(%rsp), %r13
	movq	%rax, 32(%rsp)
	movq	%rax, 56(%rsp)
	movq	%r15, 64(%rsp)
	movq	%r13, 72(%rsp)
	movq	8(%rsp), %rcx
	movq	%rbx, %rsi
	jmp	.LBB20_12
.LBB20_6:
	movq	$0, (%r12)
	jmp	.LBB20_19
.LBB20_5:
	movq	64(%rsp), %r15
	movq	72(%rsp), %r13
	movq	8(%rsp), %rcx
.LBB20_13:
	cmpq	%rcx, %rbp
	je	.LBB20_20
	movq	16(%rbp), %rax
	movq	%rax, 144(%rsp)
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rcx, 136(%rsp)
	movq	%rax, 128(%rsp)
	jmp	.LBB20_21
.LBB20_20:
	movq	$0, 144(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 128(%rsp)
.LBB20_21:
	movq	208(%rsp), %rax
	movq	48(%rax), %rax
	movq	(%rax), %rcx
	addq	$8, %rax
	xorl	%edx, %edx
	cmpq	$33, %rcx
	movl	$8, %esi
	cmovbq	%rax, %rsi
	cmovbq	%rcx, %rdx
	leaq	176(%rsp), %r12
	movq	%r12, %rdi
	movq	16(%rsp), %rcx
	movq	24(%rsp), %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	leaq	80(%rsp), %rdi
	leaq	128(%rsp), %rsi
	movq	%r12, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	32(%rsp), %rcx
	xorq	80(%rsp), %rcx
	xorq	88(%rsp), %r15
	xorq	96(%rsp), %r13
	movq	40(%rsp), %rax
	movq	%rcx, 8(%rax)
	movq	%r15, 16(%rax)
	movq	%r13, 24(%rax)
	movq	$1, (%rax)
.LBB20_19:
	addq	$264, %rsp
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
.LBB20_18:
	.cfi_def_cfa_offset 320
	movq	40(%rsp), %rax
	movq	$0, (%rax)
	jmp	.LBB20_19
.Lfunc_end20:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval, .Lfunc_end20-_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul,@function
_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul:
.Lfunc_begin21:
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
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, 64(%rsp)
	movq	(%rsi), %r13
	movq	(%rdx), %r15
	movq	%r13, %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	movq	%rax, 48(%rsp)
	movq	%rdx, 24(%rsp)
	movq	8(%r14), %rdi
	movq	%rdi, (%rsp)
	movq	8(%rbx), %rsi
	movq	%rsi, %rbp
	movq	%rsi, 8(%rsp)
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	movq	%rax, 40(%rsp)
	movq	%rdx, 16(%rsp)
	movq	16(%r14), %r14
	movq	16(%rbx), %r12
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	movq	%rax, 32(%rsp)
	movq	%rdx, %rbx
	movq	(%rsp), %rdi
	xorq	%r13, %rdi
	movq	%rbp, %rsi
	xorq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	movq	%rax, 56(%rsp)
	movq	%rdx, %rbp
	xorq	%r14, %r13
	xorq	%r12, %r15
	movq	%r13, %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	movq	%rax, %r15
	movq	%rdx, %r13
	xorq	(%rsp), %r14
	xorq	8(%rsp), %r12
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	movq	24(%rsp), %r9
	xorq	%r9, %rbx
	movq	16(%rsp), %r11
	xorq	%r11, %rbx
	xorq	%rdx, %rbx
	movq	%rbx, %rcx
	shrq	$61, %rcx
	movq	%rbx, %rsi
	shrq	$60, %rsi
	xorq	%rcx, %rsi
	xorq	%rbx, %rsi
	leaq	(%rsi,%rsi), %rcx
	movq	%rsi, %rdi
	shlq	$4, %rdi
	xorq	%rcx, %rdi
	movq	40(%rsp), %r8
	movq	48(%rsp), %r10
	xorq	%r10, %r8
	movq	%r8, %rcx
	xorq	%rax, %rcx
	xorq	%rsi, %rcx
	leaq	(,%rsi,8), %rsi
	xorq	32(%rsp), %rsi
	xorq	%rdi, %rsi
	xorq	%rsi, %rcx
	xorq	%r9, %rbp
	xorq	%rdx, %rbp
	movq	%rbp, %rdx
	shrq	$61, %rdx
	movq	%rbp, %rsi
	shrq	$60, %rsi
	xorq	%rdx, %rsi
	xorq	%rbp, %rsi
	leaq	(,%rsi,8), %rdx
	movq	%rsi, %rdi
	shlq	$4, %rdi
	xorq	%rdx, %rdi
	movq	%r10, %rdx
	xorq	%rax, %rdx
	xorq	%rsi, %rdx
	leaq	(%rsi,%rsi), %rax
	xorq	56(%rsp), %rax
	xorq	%rdi, %rax
	xorq	%rax, %rdx
	movq	%rdx, %rdi
	movq	%r9, %rsi
	xorq	%r11, %rsi
	xorq	%r13, %rsi
	movq	%rsi, %rax
	shrq	$61, %rax
	movq	%rsi, %rdx
	shrq	$60, %rdx
	xorq	%rax, %rdx
	xorq	%rsi, %rdx
	leaq	(%rdx,%rdx), %rax
	leaq	(,%rdx,8), %rsi
	xorq	%rdx, %r8
	shlq	$4, %rdx
	xorq	%rsi, %rdx
	xorq	%r15, %rax
	xorq	%rdx, %rax
	xorq	%r8, %rax
	movq	64(%rsp), %rdx
	movq	%rcx, (%rdx)
	movq	%rdi, 8(%rdx)
	movq	%rax, 16(%rdx)
	addq	$72, %rsp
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
.Lfunc_end21:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul, .Lfunc_end21-_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square,@function
_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square:
.Lfunc_begin22:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	pushq	%rax
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %rbx
	movq	%rdi, %r14
	movq	(%rsi), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	movq	%rax, %r15
	movq	8(%rbx), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	movq	%rax, %r12
	movq	16(%rbx), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	xorq	%rax, %r12
	movq	%r15, (%r14)
	movq	%rax, 8(%r14)
	movq	%r12, 16(%r14)
	addq	$8, %rsp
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
.Lfunc_end22:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square, .Lfunc_end22-_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter,@function
_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter:
.Lfunc_begin23:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	subq	$24, %rsp
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %r14
	movq	%rdi, %rbx
	testq	%rsi, %rsi
	je	.LBB23_3
	movq	%rsi, %r15
	movq	%rsp, %r12
	.p2align	4
.LBB23_2:
	movq	%r12, %rdi
	movq	%r14, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	movq	16(%rsp), %rax
	movq	%rax, 16(%r14)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 8(%r14)
	movq	%rax, (%r14)
	decq	%r15
	jne	.LBB23_2
.LBB23_3:
	movq	16(%r14), %rax
	movq	%rax, 16(%rbx)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	addq	$24, %rsp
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
.Lfunc_end23:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter, .Lfunc_end23-_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value,@function
_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value:
.Lfunc_begin24:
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
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	(%rcx), %rbp
	cmpq	%rdx, %rbp
	jae	.LBB24_6
	movq	(%rsi,%rbp,8), %r10
	incq	%rbp
	movq	%rbp, (%rcx)
	testq	%r10, %r10
	je	.LBB24_2
	movq	$0, (%rsp)
	xorl	%r11d, %r11d
	xorl	%r14d, %r14d
	xorl	%ebx, %ebx
	movq	%r10, 48(%rsp)
.LBB24_5:
	cmpq	%rdx, %rbp
	jae	.LBB24_6
	movq	(%rsi,%rbp,8), %r15
	leaq	1(%rbp), %rax
	movq	%rax, (%rcx)
	cmpq	%rdx, %rax
	jae	.LBB24_6
	movq	%r15, 56(%rsp)
	movq	%r14, 64(%rsp)
	movq	%rbx, 72(%rsp)
	movq	%r11, 80(%rsp)
	movq	8(%rsi,%rbp,8), %r10
	addq	$2, %rbp
	movq	%rbp, (%rcx)
	testq	%r10, %r10
	je	.LBB24_10
	xorl	%r14d, %r14d
	xorl	%r15d, %r15d
	xorl	%eax, %eax
.LBB24_13:
	cmpq	%rdx, %rbp
	je	.LBB24_6
	movq	(%rsi,%rbp,8), %r11
	incq	%rbp
	movq	%rbp, (%rcx)
	cmpq	$4, %r10
	movl	$4, %r13d
	cmovbq	%r10, %r13
	movq	%r13, %r12
	.p2align	4
.LBB24_15:
	movzwl	%r11w, %ebx
	cmpq	%r9, %rbx
	jae	.LBB24_6
	leaq	(%rbx,%rbx,2), %rbx
	xorq	(%r8,%rbx,8), %rax
	xorq	8(%r8,%rbx,8), %r15
	xorq	16(%r8,%rbx,8), %r14
	shrq	$16, %r11
	decq	%r12
	jne	.LBB24_15
	subq	%r13, %r10
	jne	.LBB24_13
	jmp	.LBB24_11
.LBB24_10:
	xorl	%eax, %eax
	xorl	%r15d, %r15d
	xorl	%r14d, %r14d
.LBB24_11:
	movq	(%rsp), %r12
	incq	%r12
	movq	%rdi, 40(%rsp)
	movq	56(%rsp), %rbx
	movq	%rbx, %rdi
	movq	%rsi, 32(%rsp)
	movq	%rax, %rsi
	movq	%r9, 24(%rsp)
	movq	%r8, 16(%rsp)
	movq	%rcx, 8(%rsp)
	movq	%rdx, %r13
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, (%rsp)
	movq	%rbx, %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r15
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	32(%rsp), %rsi
	movq	%r13, %rdx
	movq	8(%rsp), %rcx
	movq	16(%rsp), %r8
	movq	24(%rsp), %r9
	movq	40(%rsp), %rdi
	movq	72(%rsp), %rbx
	xorq	(%rsp), %rbx
	movq	64(%rsp), %r14
	xorq	%r15, %r14
	movq	80(%rsp), %r11
	xorq	%rax, %r11
	movq	48(%rsp), %r10
	movq	%r12, (%rsp)
	cmpq	%r10, %r12
	jne	.LBB24_5
	jmp	.LBB24_3
.LBB24_6:
	xorl	%eax, %eax
.LBB24_7:
	movq	%rax, (%rdi)
	addq	$88, %rsp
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
.LBB24_2:
	.cfi_def_cfa_offset 144
	xorl	%ebx, %ebx
	xorl	%r14d, %r14d
	xorl	%r11d, %r11d
.LBB24_3:
	movq	%rbx, 8(%rdi)
	movq	%r14, 16(%rdi)
	movq	%r11, 24(%rdi)
	movl	$1, %eax
	jmp	.LBB24_7
.Lfunc_end24:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value, .Lfunc_end24-_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate,@function
_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate:
.Lfunc_begin25:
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
	subq	$168, %rsp
	.cfi_def_cfa_offset 224
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 24(%rsp)
	movq	%rdx, 16(%rsp)
	cmpq	$64, %r8
	jae	.LBB25_1
	movq	%r8, %r14
	movq	%rcx, %r13
	movl	$1, %eax
	movl	%r14d, %ecx
	shlq	%cl, %rax
	cmpq	%rax, 32(%rsi)
	jne	.LBB25_1
	movq	%rsi, %rbx
	movq	%rdi, 8(%rsp)
	movq	224(%rsp), %rcx
	cmpq	$13, %r14
	movl	$13, %ebp
	cmovbq	%r14, %rbp
	movq	%r13, %rdi
	movq	%rbp, %rsi
	movq	24(%rsp), %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled
	movq	%rdx, 56(%rsp)
	testb	$1, %al
	je	.LBB25_5
	movq	%rbx, 48(%rsp)
	leaq	(,%rbp,2), %rax
	addq	%rbp, %rax
	movl	%eax, %eax
	leaq	(,%rax,8), %rax
	addq	%r13, %rax
	movq	%rax, 40(%rsp)
	subq	%rbp, %r14
	movq	$5, 32(%rsp)
	leaq	120(%rsp), %r15
	xorl	%r13d, %r13d
	xorl	%ebp, %ebp
	xorl	%ebx, %ebx
	xorl	%r12d, %r12d
	.p2align	4
.LBB25_7:
	leaq	144(%rsp), %rdi
	movq	%r14, %rsi
	movq	%r13, %rdx
	movq	40(%rsp), %rcx
	movq	%r14, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	leaq	112(%rsp), %rdi
	movq	48(%rsp), %rsi
	movq	16(%rsp), %rdx
	leaq	32(%rsp), %rcx
	movq	24(%rsp), %r8
	movq	56(%rsp), %r9
	callq	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value
	cmpb	$0, 112(%rsp)
	je	.LBB25_5
	incq	%r13
	movq	16(%r15), %rax
	movq	%rax, 104(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 96(%rsp)
	movq	%rax, 88(%rsp)
	leaq	64(%rsp), %rdi
	leaq	144(%rsp), %rsi
	leaq	88(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	64(%rsp), %r12
	xorq	72(%rsp), %rbx
	xorq	80(%rsp), %rbp
	movq	%r13, %rax
	movl	%r14d, %ecx
	shrq	%cl, %rax
	testq	%rax, %rax
	je	.LBB25_7
	movq	16(%rsp), %rax
	cmpq	%rax, 32(%rsp)
	jne	.LBB25_5
	movq	8(%rsp), %rax
	movq	%r12, 8(%rax)
	movq	%rbx, 16(%rax)
	movq	%rbp, 24(%rax)
	movq	$1, (%rax)
	jmp	.LBB25_2
.LBB25_1:
	movq	$0, (%rdi)
	jmp	.LBB25_2
.LBB25_5:
	movq	8(%rsp), %rax
	movq	$0, (%rax)
.LBB25_2:
	addq	$168, %rsp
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
.Lfunc_end25:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate, .Lfunc_end25-_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest:
.Lfunc_begin26:
	.cfi_startproc
	movq	376(%rsi), %rax
	cmpq	$32, %rax
	jae	.LBB26_3
	xorl	%eax, %eax
	movq	%rax, (%rdi)
	retq
.LBB26_3:
	movq	368(%rsi), %rcx
	leaq	-32(%rax), %rdx
	movq	%rdx, 376(%rsi)
	movq	-32(%rcx,%rax), %rdx
	movq	-24(%rcx,%rax), %rsi
	movq	-16(%rcx,%rax), %r8
	movq	-8(%rcx,%rax), %rax
	movq	%rdx, 8(%rdi)
	movq	%rsi, 16(%rdi)
	movq	%r8, 24(%rdi)
	movq	%rax, 32(%rdi)
	movl	$1, %eax
	movq	%rax, (%rdi)
	retq
.Lfunc_end26:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest, .Lfunc_end26-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level:
.Lfunc_begin27:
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
	subq	$136, %rsp
	.cfi_def_cfa_offset 192
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, 40(%rsp)
	movl	$1, %eax
	testq	%rdx, %rdx
	je	.LBB27_1
	movq	%rcx, %r14
	addq	$8, %r14
	xorl	%r15d, %r15d
	xorl	%r13d, %r13d
	movq	%rsi, 56(%rsp)
	movq	%rdx, 48(%rsp)
	.p2align	4
.LBB27_3:
	leaq	(%r15,%r15,4), %rax
	leaq	(%rsi,%rax,8), %rbx
	leaq	1(%r15), %rbp
	cmpq	%rdx, %rbp
	jae	.LBB27_5
	leaq	(,%rbp,4), %rax
	addq	%rbp, %rax
	movq	(%rbx), %r12
	movq	(%rsi,%rax,8), %rcx
	xorq	%r12, %rcx
	cmpq	$1, %rcx
	jne	.LBB27_5
	leaq	(%rsi,%rax,8), %rax
	addq	$2, %r15
	movq	32(%rax), %rcx
	movq	%rcx, 32(%rsp)
	movq	24(%rax), %rcx
	movq	%rcx, 24(%rsp)
	movq	8(%rax), %rcx
	movq	16(%rax), %rax
	movq	%rax, 16(%rsp)
	movq	%rcx, 8(%rsp)
	addq	$8, %rbx
	leaq	64(%rsp), %rdi
	testb	$1, %r12b
	je	.LBB27_11
.LBB27_12:
	leaq	8(%rsp), %rsi
	movq	%rbx, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair
	cmpq	$223, %r13
	movq	56(%rsp), %rsi
	jne	.LBB27_14
	jmp	.LBB27_7
	.p2align	4
.LBB27_5:
	leaq	96(%rsp), %rdi
	movq	40(%rsp), %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest
	cmpb	$0, 96(%rsp)
	je	.LBB27_7
	leaq	104(%rsp), %rcx
	movq	24(%rcx), %rax
	movq	%rax, 32(%rsp)
	movq	16(%rcx), %rax
	movq	%rax, 24(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	(%rbx), %r12
	movq	%rbp, %r15
	addq	$8, %rbx
	leaq	64(%rsp), %rdi
	testb	$1, %r12b
	jne	.LBB27_12
.LBB27_11:
	movq	%rbx, %rsi
	leaq	8(%rsp), %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair
	cmpq	$223, %r13
	movq	56(%rsp), %rsi
	je	.LBB27_7
.LBB27_14:
	shrq	%r12
	movq	%r12, -8(%r14)
	movq	64(%rsp), %rax
	movq	72(%rsp), %rcx
	movq	%rax, (%r14)
	movq	%rcx, 8(%r14)
	movq	80(%rsp), %rax
	movq	%rax, 16(%r14)
	movq	88(%rsp), %rax
	movq	%rax, 24(%r14)
	incq	%r13
	addq	$40, %r14
	movq	48(%rsp), %rdx
	cmpq	%rdx, %r15
	jb	.LBB27_3
	movl	$1, %eax
	jmp	.LBB27_8
.LBB27_7:
	xorl	%eax, %eax
	jmp	.LBB27_8
.LBB27_1:
	xorl	%r13d, %r13d
.LBB27_8:
	movq	%r13, %rdx
	addq	$136, %rsp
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
.Lfunc_end27:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level, .Lfunc_end27-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar:
.Lfunc_begin28:
	.cfi_startproc
	cmpb	$0, 336(%rsi)
	jne	.LBB28_2
	movq	376(%rsi), %rax
	cmpq	$24, %rax
	jb	.LBB28_2
	movq	368(%rsi), %rcx
	leaq	24(%rcx), %rdx
	addq	$-24, %rax
	movq	%rdx, 368(%rsi)
	movq	%rax, 376(%rsi)
	movq	(%rcx), %rax
	movq	8(%rcx), %rdx
	movq	16(%rcx), %rcx
	movq	%rax, 8(%rdi)
	movq	%rdx, 16(%rdi)
	movq	%rcx, 24(%rdi)
	movl	$1, %eax
	movq	%rax, (%rdi)
	retq
.LBB28_2:
	xorl	%eax, %eax
	movq	%rax, (%rdi)
	retq
.Lfunc_end28:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar, .Lfunc_end28-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest:
.Lfunc_begin29:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	cmpb	$0, 336(%rsi)
	jne	.LBB29_2
	movq	376(%rsi), %rax
	cmpq	$31, %rax
	jbe	.LBB29_2
	movq	368(%rsi), %rcx
	movq	(%rcx), %rdx
	movq	%rdx, 32(%rsp)
	movq	8(%rcx), %r15
	movq	16(%rcx), %r12
	movq	24(%rcx), %r13
	addq	$-32, %rax
	addq	$32, %rcx
	movq	%rcx, 368(%rsi)
	movq	%rax, 376(%rsi)
	movq	%rdx, 8(%rsp)
	movq	%r15, 16(%rsp)
	movq	$0, 24(%rsp)
	leaq	8(%rsp), %rax
	movl	$1, %ebp
	movl	$1, %edx
	movq	%rdi, %r14
	movq	%rsi, %rdi
	movq	%rsi, %rbx
	movq	%rax, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	movq	%r12, 8(%rsp)
	movq	%r13, 16(%rsp)
	movq	$0, 24(%rsp)
	leaq	8(%rsp), %rsi
	movl	$1, %edx
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	movq	%r14, %rdi
	movq	32(%rsp), %rax
	movq	%rax, 8(%r14)
	movq	%r15, 16(%r14)
	movq	%r12, 24(%r14)
	movq	%r13, 32(%r14)
	jmp	.LBB29_3
.LBB29_2:
	xorl	%ebp, %ebp
.LBB29_3:
	movq	%rbp, (%rdi)
	addq	$40, %rsp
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
.Lfunc_end29:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest, .Lfunc_end29-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar:
.Lfunc_begin30:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$64, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %r14
	movq	%rdi, %rbx
	leaq	32(%rsp), %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar
	cmpl	$1, 32(%rsp)
	jne	.LBB30_2
	movq	56(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	leaq	8(%rsp), %rsi
	movl	$1, %r15d
	movl	$1, %edx
	movq	%r14, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	movq	24(%rsp), %rax
	movq	%rax, 24(%rbx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 16(%rbx)
	movq	%rax, 8(%rbx)
	jmp	.LBB30_3
.LBB30_2:
	xorl	%r15d, %r15d
.LBB30_3:
	movq	%r15, (%rbx)
	addq	$64, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end30:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar, .Lfunc_end30-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars:
.Lfunc_begin31:
	.cfi_startproc
	movb	$1, %al
	testq	%rdx, %rdx
	je	.LBB31_7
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
	movq	%rsi, %r14
	movq	%rdi, %r15
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %r13
	leaq	32(%rsp), %rbp
	xorl	%ebx, %ebx
	leaq	24(%rsp), %r12
	.p2align	4
.LBB31_2:
	movq	%r12, %rdi
	movq	%r15, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, 24(%rsp)
	jne	.LBB31_5
	leaq	(%r14,%rbx), %rax
	movq	16(%rbp), %rcx
	movq	%rcx, 16(%rsp)
	movq	(%rbp), %rdx
	movq	8(%rbp), %rsi
	movq	%rsi, 8(%rsp)
	movq	%rdx, (%rsp)
	movq	%rcx, 16(%rax)
	movq	%rsi, 8(%rax)
	movq	%rdx, (%rax)
	addq	$24, %rbx
	cmpq	%rbx, %r13
	jne	.LBB31_2
	movb	$1, %al
	jmp	.LBB31_6
.LBB31_5:
	xorl	%eax, %eax
.LBB31_6:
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
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
.LBB31_7:
	retq
.Lfunc_end31:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars, .Lfunc_end31-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings:
.Lfunc_begin32:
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
	subq	$136, %rsp
	.cfi_def_cfa_offset 192
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbp
	movq	720(%rsi), %rax
	cmpq	$8, %rax
	setae	%cl
	cmpq	%rax, %rdx
	setae	%al
	orb	%cl, %al
	jne	.LBB32_2
	movq	%rsi, %r15
	leaq	(%rdx,%rdx,2), %rax
	shlq	$4, %rax
	movq	424(%rsi,%rax), %r12
	cmpq	$65, %r12
	jae	.LBB32_2
	movq	%r9, %r14
	movq	%r8, %r13
	movq	%rdi, 8(%rsp)
	movq	384(%r15,%rax), %rcx
	movq	%rcx, 96(%rsp)
	movq	392(%r15,%rax), %rcx
	movq	%rcx, 88(%rsp)
	movq	400(%r15,%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	408(%r15,%rax), %rcx
	movq	%rcx, 72(%rsp)
	movq	416(%r15,%rax), %rax
	movq	%rax, 64(%rsp)
	testq	%r8, %r8
	je	.LBB32_4
	shlq	$3, %r13
	xorl	%eax, %eax
	xorl	%ebx, %ebx
	.p2align	4
.LBB32_6:
	movq	(%rbp,%rbx), %rdx
	movq	%r14, %rdi
	movq	%rax, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d
	addq	$8, %rbx
	cmpq	%rbx, %r13
	jne	.LBB32_6
	jmp	.LBB32_7
.LBB32_2:
	movq	$0, (%rdi)
	jmp	.LBB32_28
.LBB32_4:
	xorl	%eax, %eax
.LBB32_7:
	movq	%rax, (%rsp)
	leaq	(,%r12,8), %r13
	movq	%r13, %rax
	mulq	(%rsp)
	movq	(%rsp), %rdx
	jo	.LBB32_26
	movq	376(%r15), %rcx
	cmpq	%rax, %rcx
	jb	.LBB32_26
	movq	368(%r15), %rsi
	subq	%rax, %rcx
	movq	%rcx, 376(%r15)
	cmpq	$223, %rdx
	ja	.LBB32_26
	movq	%r15, 56(%rsp)
	addq	%rcx, %rsi
	movq	%rsi, 16(%rsp)
	movq	%rax, 24(%rsp)
	movq	%r14, 32(%rsp)
	movq	%rdx, 40(%rsp)
	movq	%r12, 48(%rsp)
	testq	%rdx, %rdx
	je	.LBB32_13
	movq	%r12, %r15
	movl	$224, %ebp
	xorl	%r8d, %r8d
	.p2align	4
.LBB32_12:
	leaq	1(%r8), %rbx
	movq	(%r14,%r8,8), %r12
	leaq	104(%rsp), %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	leaq	16(%rsp), %rcx
	callq	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_
	movq	(%rsp), %rdx
	movq	%r12, -8(%r14,%rbp,8)
	movq	104(%rsp), %rax
	movq	112(%rsp), %rcx
	movq	%rax, (%r14,%rbp,8)
	movq	%rcx, 8(%r14,%rbp,8)
	movq	120(%rsp), %rax
	movq	%rax, 16(%r14,%rbp,8)
	movq	128(%rsp), %rax
	movq	%rax, 24(%r14,%rbp,8)
	addq	$5, %rbp
	movq	%rbx, %r8
	cmpq	%rbx, %rdx
	jne	.LBB32_12
.LBB32_13:
	movq	64(%rsp), %rbp
	testq	%rbp, %rbp
	je	.LBB32_19
	leaq	1784(%r14), %rbx
	leaq	10704(%r14), %r12
	xorl	%r13d, %r13d
	movq	56(%rsp), %r15
	.p2align	4
.LBB32_15:
	cmpq	$224, %rdx
	jae	.LBB32_26
	testb	$1, %r13b
	movq	%r12, %rsi
	cmoveq	%rbx, %rsi
	movq	%rbx, %rcx
	cmoveq	%r12, %rcx
	movq	%r15, %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level
	cmpq	$1, %rax
	jne	.LBB32_26
	incq	%r13
	cmpq	%r13, %rbp
	jne	.LBB32_15
	cmpq	$223, %rdx
	ja	.LBB32_26
.LBB32_19:
	testq	%rdx, %rdx
	je	.LBB32_27
	andl	$1, %ebp
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,4), %rax
	imulq	$8920, %rbp, %rcx
	addq	%r14, %rcx
	addq	$1816, %rcx
	xorl	%edx, %edx
	.p2align	4
.LBB32_22:
	movq	96(%rsp), %rsi
	cmpq	%rsi, -24(%rcx,%rdx)
	jne	.LBB32_26
	movq	88(%rsp), %rsi
	cmpq	%rsi, -16(%rcx,%rdx)
	jne	.LBB32_26
	movq	80(%rsp), %rsi
	cmpq	%rsi, -8(%rcx,%rdx)
	jne	.LBB32_26
	movq	72(%rsp), %rsi
	cmpq	%rsi, (%rcx,%rdx)
	jne	.LBB32_26
	addq	$40, %rdx
	cmpq	%rdx, %rax
	jne	.LBB32_22
.LBB32_27:
	movq	48(%rsp), %rax
	movq	8(%rsp), %rdx
	movq	%rax, 32(%rdx)
	movq	40(%rsp), %rax
	movq	%rax, 24(%rdx)
	movq	32(%rsp), %rax
	movq	%rax, 16(%rdx)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	jmp	.LBB32_28
.LBB32_26:
	movq	8(%rsp), %rax
	movq	$0, (%rax)
.LBB32_28:
	addq	$136, %rsp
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
.Lfunc_end32:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings, .Lfunc_end32-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment:
.Lfunc_begin33:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$80, %rsp
	.cfi_def_cfa_offset 112
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, %r14
	leaq	40(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest
	cmpl	$1, 40(%rsp)
	jne	.LBB33_2
	movq	72(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	64(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	48(%rsp), %rax
	movq	56(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	720(%r14), %rax
	cmpq	$7, %rax
	jae	.LBB33_2
	leaq	(%rax,%rax,2), %rax
	shlq	$4, %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 408(%r14,%rax)
	movq	24(%rsp), %rcx
	movq	%rcx, 400(%r14,%rax)
	movq	8(%rsp), %rcx
	movq	16(%rsp), %rdx
	movq	%rdx, 392(%r14,%rax)
	movq	%rcx, 384(%r14,%rax)
	movq	%r15, 416(%r14,%rax)
	movq	%rbx, 424(%r14,%rax)
	incq	720(%r14)
	movb	$1, %al
	jmp	.LBB33_4
.LBB33_2:
	xorl	%eax, %eax
.LBB33_4:
	addq	$80, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end33:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment, .Lfunc_end33-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges:
.Lfunc_begin34:
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB34_4
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$32, %rsp
	.cfi_def_cfa_offset 80
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %rbx
	movq	%rdi, %r14
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %r12
	xorl	%r13d, %r13d
	leaq	8(%rsp), %r15
	.p2align	4
.LBB34_2:
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx,%r13)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rbx,%r13)
	movq	%rax, (%rbx,%r13)
	addq	$24, %r13
	cmpq	%r13, %r12
	jne	.LBB34_2
	addq	$32, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
.LBB34_4:
	retq
.Lfunc_end34:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges, .Lfunc_end34-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly:
.Lfunc_begin35:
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
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, %rbx
	movq	%rdx, %r15
	movq	%rsi, %r14
	movq	%rdi, %r13
	cmpb	$0, (%rcx)
	je	.LBB35_3
	movq	%rcx, %r12
	decq	%r14
	leaq	24(%rbx), %rbp
	movq	%r13, %rdi
	movq	%rbp, %rsi
	movq	%r14, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB35_5
	addq	$8, %r12
	movq	(%r15), %r13
	movq	%rbp, %rsi
	movq	8(%r15), %rbp
	movq	16(%r15), %r15
	leaq	8(%rsp), %rdi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	leaq	40(%rsp), %rdi
	movq	%r12, %rsi
	leaq	8(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	40(%rsp), %r13
	xorq	48(%rsp), %rbp
	xorq	56(%rsp), %r15
	movq	%r13, (%rbx)
	movq	%rbp, 8(%rbx)
	movq	%r15, 16(%rbx)
	movb	$1, %al
	jmp	.LBB35_6
.LBB35_3:
	leaq	8(%rsp), %rdi
	movq	%r13, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, 8(%rsp)
	jne	.LBB35_5
	movq	32(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	16(%rsp), %rcx
	movq	24(%rsp), %rdx
	movq	%rdx, 72(%rsp)
	movq	%rcx, 64(%rsp)
	movq	%rax, 16(%rbx)
	movq	%rdx, 8(%rbx)
	movq	%rcx, (%rbx)
	addq	$-2, %r14
	leaq	48(%rbx), %r12
	movq	%r13, %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB35_5
	movq	(%r15), %r13
	movq	8(%r15), %rbp
	movq	16(%r15), %r15
	leaq	8(%rsp), %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	xorq	8(%rsp), %r13
	xorq	16(%rsp), %rbp
	xorq	24(%rsp), %r15
	movq	%r13, 24(%rbx)
	movq	%rbp, 32(%rbx)
	movq	%r15, 40(%rbx)
	movb	$1, %al
	jmp	.LBB35_6
.LBB35_5:
	xorl	%eax, %eax
.LBB35_6:
	addq	$88, %rsp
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
.Lfunc_end35:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly, .Lfunc_end35-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind:
.Lfunc_begin36:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	subq	$64, %rsp
	.cfi_def_cfa_offset 80
	.cfi_offset %rbx, -16
	movq	%rdi, %rbx
	leaq	32(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar
	cmpb	$0, 32(%rsp)
	je	.LBB36_2
	movq	56(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	leaq	8(%rsp), %rsi
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce
	shlq	$47, %rax
	sete	%al
	addq	$64, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.LBB36_2:
	.cfi_def_cfa_offset 80
	xorl	%eax, %eax
	addq	$64, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end36:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind, .Lfunc_end36-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled:
.Lfunc_begin37:
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB37_1
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$32, %rsp
	.cfi_def_cfa_offset 80
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rcx, %rbx
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	shlq	$5, %r14
	addq	$-32, %r14
	leaq	8(%rsp), %r13
	.p2align	4
.LBB37_4:
	leaq	8(%r15), %rdx
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	%r12, %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term
	testb	%al, %al
	je	.LBB37_6
	addq	$32, %r15
	testq	%r14, %r14
	leaq	-32(%r14), %r14
	jne	.LBB37_4
.LBB37_6:
	addq	$32, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	retq
.LBB37_1:
	movb	$1, %al
	retq
.Lfunc_end37:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled, .Lfunc_end37-_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term,"ax",@progbits
	.p2align	4
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term:
.Lfunc_begin38:
	.cfi_startproc
	movq	(%rdi), %rax
	cmpq	$677, %rax
	ja	.LBB38_1
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	subq	$26, %rsp
	.cfi_def_cfa_offset 66
	.cfi_offset %rbx, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rax, %rcx
	shlq	$5, %rcx
	addq	%rdi, %rcx
	addq	$8, %rcx
	movzwl	(%rsi), %r8d
	testq	%rax, %rax
	je	.LBB38_12
	leaq	8(%rdi), %r9
	leaq	2(%rsi), %r10
	xorl	%ebx, %ebx
	cmpw	$3, %r8w
	movl	$2, %r11d
	cmovaeq	%r11, %r10
	movl	%r8d, %ebp
	cmovael	%ebx, %ebp
	movzwl	%bp, %ebx
	jmp	.LBB38_5
	.p2align	4
.LBB38_9:
	addq	$32, %r9
	cmpq	%rcx, %r9
	je	.LBB38_10
.LBB38_5:
	cmpw	%r8w, (%r9)
	jne	.LBB38_9
	leaq	2(%r9), %r14
	cmpw	$3, %r8w
	cmovaeq	%r11, %r14
	xorl	%r15d, %r15d
	.p2align	4
.LBB38_7:
	cmpq	%r15, %rbx
	je	.LBB38_13
	movzwl	(%r14,%r15,2), %ebp
	cmpw	(%r10,%r15,2), %bp
	leaq	1(%r15), %r15
	je	.LBB38_7
	jmp	.LBB38_9
.LBB38_1:
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %rbp
	.cfi_restore %r14
	.cfi_restore %r15
	xorl	%eax, %eax
	retq
.LBB38_13:
	.cfi_def_cfa_offset 66
	.cfi_offset %rbx, -40
	.cfi_offset %rbp, -16
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	xorq	%rax, 8(%r9)
	movq	16(%rdx), %rax
	xorq	%rcx, 16(%r9)
	xorq	%rax, 24(%r9)
	jmp	.LBB38_14
.LBB38_10:
	cmpq	$677, %rax
	jne	.LBB38_12
	xorl	%eax, %eax
	jmp	.LBB38_15
.LBB38_12:
	movl	2(%rsi), %esi
	movq	16(%rdx), %r9
	movq	%r9, 18(%rsp)
	movq	(%rdx), %r9
	movq	8(%rdx), %rdx
	movq	%rdx, 10(%rsp)
	movq	%r9, 2(%rsp)
	movw	%r8w, (%rcx)
	movl	%esi, 2(%rcx)
	movq	(%rsp), %rdx
	movq	8(%rsp), %rsi
	movq	%rdx, 6(%rcx)
	movq	%rsi, 14(%rcx)
	movq	16(%rsp), %rdx
	movq	%rdx, 22(%rcx)
	movzwl	24(%rsp), %edx
	movw	%dx, 30(%rcx)
	incq	%rax
	movq	%rax, (%rdi)
.LBB38_14:
	movb	$1, %al
.LBB38_15:
	addq	$26, %rsp
	.cfi_def_cfa_offset 40
	popq	%rbx
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
	retq
.Lfunc_end38:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term, .Lfunc_end38-_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term
	.cfi_endproc

	.section	.text._RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul,"ax",@progbits
	.p2align	4
	.type	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul,@function
_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul:
.Lfunc_begin39:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	16(%rdx), %rax
	movq	(%rdx), %r8
	movq	8(%rdx), %rdx
	addq	$16904, %rsi
	xorl	%ecx, %ecx
	xorl	%r9d, %r9d
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	.p2align	4
.LBB39_1:
	movq	%rax, %rbx
	shrq	%cl, %rbx
	movq	%r8, %r14
	shrq	%cl, %r14
	andl	$63, %r14d
	leaq	(%r14,%r14,2), %r14
	xorq	-16888(%rsi,%r14,8), %r9
	movq	%rdx, %r15
	shrq	%cl, %r15
	andl	$63, %r15d
	leaq	(%r15,%r15,2), %r15
	xorq	8(%rsi,%r15,8), %r9
	xorq	-16896(%rsi,%r14,8), %r10
	xorq	(%rsi,%r15,8), %r10
	xorq	-16904(%rsi,%r14,8), %r11
	xorq	-8(%rsi,%r15,8), %r11
	andl	$63, %ebx
	leaq	(%rbx,%rbx,2), %rbx
	xorq	16888(%rsi,%rbx,8), %r11
	xorq	16896(%rsi,%rbx,8), %r10
	xorq	16904(%rsi,%rbx,8), %r9
	addq	$6, %rcx
	addq	$1536, %rsi
	cmpq	$66, %rcx
	jne	.LBB39_1
	movq	%r9, 16(%rdi)
	movq	%r10, 8(%rdi)
	movq	%r11, (%rdi)
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end39:
	.size	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul, .Lfunc_end39-_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	.cfi_endproc

	.section	.text._RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill,"ax",@progbits
	.p2align	4
	.type	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill,@function
_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill:
.Lfunc_begin40:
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
	subq	$224, %rsp
	.cfi_def_cfa_offset 280
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, %rax
	movq	%rdi, %rcx
	leaq	16896(%rdi), %rsi
	movq	(%rax), %rdx
	movq	%rdx, 8(%rsp)
	movq	8(%rax), %rdx
	movq	16(%rax), %rax
	movq	%rax, (%rsp)
	movq	$0, 160(%rsp)
	movq	$3, 168(%rsp)
	movq	%rdi, 176(%rsp)
	addq	$33792, %rcx
	movq	$11, 184(%rsp)
	movq	%rsi, 192(%rsp)
	movq	$11, 200(%rsp)
	movq	%rcx, 208(%rsp)
	movq	$11, 216(%rsp)
	xorl	%ecx, %ecx
	jmp	.LBB40_1
	.p2align	4
.LBB40_6:
	movq	48(%rsp), %rcx
	incq	%rcx
	movq	8(%rsp), %rdx
	movq	(%rsp), %rax
	xorq	%rax, %rdx
	movq	%rax, 8(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, (%rsp)
	cmpq	$3, %rcx
	je	.LBB40_7
.LBB40_1:
	movq	%rdx, 16(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rcx, %rax
	shlq	$4, %rax
	leaq	176(%rsp), %rcx
	movq	8(%rcx,%rax), %rcx
	testq	%rcx, %rcx
	je	.LBB40_6
	leaq	176(%rsp), %rdx
	movq	(%rdx,%rax), %r8
	leaq	(%rcx,%rcx,2), %rax
	shlq	$9, %rax
	addq	%r8, %rax
	movq	%rax, 56(%rsp)
	leaq	16(%r8), %rbp
	movq	(%rsp), %r10
	movq	16(%rsp), %r13
	movq	8(%rsp), %r9
	.p2align	4
.LBB40_3:
	movq	%rbp, 152(%rsp)
	movq	$0, 16(%r8)
	movq	$0, 8(%r8)
	movq	$0, (%r8)
	movq	%r9, 24(%r8)
	movq	%r13, 32(%r8)
	movq	%r10, 40(%r8)
	leaq	(%r9,%r9), %rbp
	movq	%r9, %r12
	movq	%r9, %r11
	movq	%r9, 24(%rsp)
	sarq	$63, %r12
	andl	$27, %r12d
	xorq	%rbp, %r12
	leaq	(,%r13,2), %r9
	movq	%r13, %rdx
	sarq	$63, %rdx
	andl	$27, %edx
	xorq	%r9, %rdx
	leaq	(%r10,%r10), %rsi
	movq	%r10, %rax
	sarq	$63, %rax
	andl	$27, %eax
	xorq	%rsi, %rax
	movq	%r12, 48(%r8)
	movq	%rdx, 56(%r8)
	movq	%rax, 64(%r8)
	movq	%r10, %r15
	movq	%r10, 64(%rsp)
	xorq	%rax, %r10
	movq	%r13, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, 32(%rsp)
	movq	%r11, %rcx
	xorq	%r12, %rcx
	movq	%rcx, 40(%rsp)
	movq	%rcx, 72(%r8)
	movq	%rdi, 80(%r8)
	movq	%r10, 88(%r8)
	movq	%r10, 72(%rsp)
	leaq	(%r12,%r12), %r14
	sarq	$63, %rbp
	andl	$27, %ebp
	xorq	%r14, %rbp
	leaq	(%rdx,%rdx), %rbx
	sarq	$63, %r9
	andl	$27, %r9d
	xorq	%rbx, %r9
	leaq	(%rax,%rax), %r11
	sarq	$63, %rsi
	andl	$27, %esi
	xorq	%r11, %rsi
	movq	%rbp, 96(%r8)
	movq	%r9, 104(%r8)
	movq	%rsi, 112(%r8)
	movq	%r15, %rcx
	xorq	%rsi, %rcx
	movq	%rcx, 112(%rsp)
	movq	%r13, %rdi
	xorq	%r9, %rdi
	movq	%rdi, 104(%rsp)
	movq	24(%rsp), %r15
	xorq	%rbp, %r15
	movq	%r15, 96(%rsp)
	movq	%r15, 120(%r8)
	movq	%rdi, 128(%r8)
	movq	%rcx, 136(%r8)
	movq	%rax, %rcx
	xorq	%rsi, %rcx
	movq	%rcx, 144(%rsp)
	movq	%rdx, %rdi
	xorq	%r9, %rdi
	movq	%rdi, 128(%rsp)
	movq	%r12, %r15
	xorq	%rbp, %r15
	movq	%r15, 120(%rsp)
	movq	%r15, 144(%r8)
	movq	%rdi, 152(%r8)
	movq	%rcx, 160(%r8)
	movq	%r10, %rcx
	xorq	%rsi, %rcx
	movq	%rcx, %r10
	movq	%rcx, 80(%rsp)
	movq	32(%rsp), %rcx
	xorq	%r9, %rcx
	movq	40(%rsp), %rdi
	xorq	%rbp, %rdi
	movq	%rdi, 136(%rsp)
	movq	%rdi, 168(%r8)
	movq	%rcx, 176(%r8)
	movq	%r10, 184(%r8)
	sarq	$63, %r14
	andl	$27, %r14d
	leaq	(,%rbp,2), %rdi
	movq	%rdi, 88(%rsp)
	xorq	%rdi, %r14
	sarq	$63, %rbx
	andl	$27, %ebx
	movq	%r13, %r15
	leaq	(%r9,%r9), %rdi
	xorq	%rdi, %rbx
	sarq	$63, %r11
	andl	$27, %r11d
	movq	64(%rsp), %r13
	leaq	(%rsi,%rsi), %r10
	xorq	%r10, %r11
	movq	%r14, 192(%r8)
	movq	%rbx, 200(%r8)
	movq	%r11, 208(%r8)
	movq	24(%rsp), %rdi
	xorq	%r14, %rdi
	movq	%rdi, 216(%r8)
	xorq	%rbx, %r15
	movq	%r15, 224(%r8)
	xorq	%r11, %r13
	movq	%r13, 232(%r8)
	xorq	%r14, %r12
	movq	%r12, 240(%r8)
	leaq	(%r9,%r9), %r13
	xorq	%rbx, %rdx
	movq	%rdx, 248(%r8)
	xorq	%r11, %rax
	movq	%rax, 256(%r8)
	movq	40(%rsp), %rax
	xorq	%r14, %rax
	movq	%rax, 264(%r8)
	movq	32(%rsp), %rax
	xorq	%rbx, %rax
	movq	%rax, 272(%r8)
	movq	72(%rsp), %rax
	xorq	%r11, %rax
	movq	%rax, 280(%r8)
	xorq	%r14, %rbp
	movq	%rbp, 288(%r8)
	movq	152(%rsp), %rbp
	xorq	%rbx, %r9
	movq	%r9, 296(%r8)
	xorq	%r11, %rsi
	movq	%rsi, 304(%r8)
	movq	96(%rsp), %rax
	xorq	%r14, %rax
	movq	%rax, 312(%r8)
	movq	104(%rsp), %rax
	xorq	%rbx, %rax
	movq	%rax, 320(%r8)
	movq	112(%rsp), %rax
	xorq	%r11, %rax
	movq	%rax, 328(%r8)
	movq	120(%rsp), %rax
	xorq	%r14, %rax
	movq	%rax, 336(%r8)
	movq	128(%rsp), %rax
	xorq	%rbx, %rax
	movq	%rax, 344(%r8)
	movq	144(%rsp), %rax
	xorq	%r11, %rax
	movq	%rax, 352(%r8)
	movq	80(%rsp), %rax
	xorq	%r11, %rax
	xorq	%rbx, %rcx
	movq	136(%rsp), %rdx
	xorq	%r14, %rdx
	movq	%rdx, 360(%r8)
	movq	%rcx, 368(%r8)
	movq	%rax, 376(%r8)
	addq	%r14, %r14
	movq	88(%rsp), %rsi
	sarq	$63, %rsi
	andl	$27, %esi
	xorq	%r14, %rsi
	addq	%rbx, %rbx
	sarq	$63, %r13
	andl	$27, %r13d
	xorq	%rbx, %r13
	addq	%r11, %r11
	sarq	$63, %r10
	andl	$27, %r10d
	xorq	%r11, %r10
	movq	16(%r8), %rax
	xorq	%r10, %rax
	movq	8(%r8), %rcx
	xorq	%r13, %rcx
	movq	(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 384(%r8)
	movq	%rcx, 392(%r8)
	movq	%rax, 400(%r8)
	movq	40(%r8), %rax
	xorq	%r10, %rax
	movq	32(%r8), %rcx
	xorq	%r13, %rcx
	movq	24(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 408(%r8)
	movq	%rcx, 416(%r8)
	movq	%rax, 424(%r8)
	movq	64(%r8), %rax
	xorq	%r10, %rax
	movq	56(%r8), %rcx
	xorq	%r13, %rcx
	movq	48(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 432(%r8)
	movq	%rcx, 440(%r8)
	movq	%rax, 448(%r8)
	movq	88(%r8), %rax
	xorq	%r10, %rax
	movq	80(%r8), %rcx
	xorq	%r13, %rcx
	movq	72(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 456(%r8)
	movq	%rcx, 464(%r8)
	movq	%rax, 472(%r8)
	movq	112(%r8), %rax
	xorq	%r10, %rax
	movq	104(%r8), %rcx
	xorq	%r13, %rcx
	movq	96(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 480(%r8)
	movq	%rcx, 488(%r8)
	movq	%rax, 496(%r8)
	movq	136(%r8), %rax
	xorq	%r10, %rax
	movq	128(%r8), %rcx
	xorq	%r13, %rcx
	movq	120(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 504(%r8)
	movq	%rcx, 512(%r8)
	movq	%rax, 520(%r8)
	movq	160(%r8), %rax
	xorq	%r10, %rax
	movq	152(%r8), %rcx
	xorq	%r13, %rcx
	movq	144(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 528(%r8)
	movq	%rcx, 536(%r8)
	movq	%rax, 544(%r8)
	movq	184(%r8), %rax
	xorq	%r10, %rax
	movq	176(%r8), %rcx
	xorq	%r13, %rcx
	movq	168(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 552(%r8)
	movq	%rcx, 560(%r8)
	movq	%rax, 568(%r8)
	movq	208(%r8), %rax
	xorq	%r10, %rax
	movq	200(%r8), %rcx
	xorq	%r13, %rcx
	movq	192(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 576(%r8)
	movq	%rcx, 584(%r8)
	movq	%rax, 592(%r8)
	movq	232(%r8), %rax
	xorq	%r10, %rax
	movq	224(%r8), %rcx
	xorq	%r13, %rcx
	movq	216(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 600(%r8)
	movq	%rcx, 608(%r8)
	movq	%rax, 616(%r8)
	movq	256(%r8), %rax
	xorq	%r10, %rax
	movq	248(%r8), %rcx
	xorq	%r13, %rcx
	movq	240(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 624(%r8)
	movq	%rcx, 632(%r8)
	movq	%rax, 640(%r8)
	movq	280(%r8), %rax
	xorq	%r10, %rax
	movq	272(%r8), %rcx
	xorq	%r13, %rcx
	movq	264(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 648(%r8)
	movq	%rcx, 656(%r8)
	movq	%rax, 664(%r8)
	movq	304(%r8), %rax
	xorq	%r10, %rax
	movq	296(%r8), %rcx
	xorq	%r13, %rcx
	movq	288(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 672(%r8)
	movq	%rcx, 680(%r8)
	movq	%rax, 688(%r8)
	movq	328(%r8), %rax
	xorq	%r10, %rax
	movq	320(%r8), %rcx
	xorq	%r13, %rcx
	movq	312(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 696(%r8)
	movq	%rcx, 704(%r8)
	movq	%rax, 712(%r8)
	movq	352(%r8), %rax
	xorq	%r10, %rax
	movq	344(%r8), %rcx
	xorq	%r13, %rcx
	movq	336(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 720(%r8)
	movq	%rcx, 728(%r8)
	movq	%rax, 736(%r8)
	movq	376(%r8), %rax
	movq	368(%r8), %rcx
	movq	360(%r8), %rdx
	xorq	%rsi, %rdx
	movq	%rdx, 744(%r8)
	xorq	%r10, %rax
	xorq	%r13, %rcx
	movq	%rcx, 752(%r8)
	movq	%rax, 760(%r8)
	addq	%rsi, %rsi
	sarq	$63, %r14
	andl	$27, %r14d
	movq	%rsi, %r12
	xorq	%rsi, %r14
	addq	%r13, %r13
	sarq	$63, %rbx
	andl	$27, %ebx
	xorq	%r13, %rbx
	addq	%r10, %r10
	sarq	$63, %r11
	andl	$27, %r11d
	xorq	%r10, %r11
	movq	%rbp, %rax
	xorl	%ecx, %ecx
	.p2align	4
.LBB40_4:
	leaq	1(%rcx), %rdx
	orq	$32, %rcx
	movq	(%rax), %rsi
	xorq	%r11, %rsi
	movq	-8(%rax), %rdi
	xorq	%rbx, %rdi
	movq	-16(%rax), %r9
	xorq	%r14, %r9
	leaq	(%rcx,%rcx,2), %rcx
	movq	%r9, (%r8,%rcx,8)
	movq	%rdi, 8(%r8,%rcx,8)
	movq	%rsi, 16(%r8,%rcx,8)
	addq	$24, %rax
	movq	%rdx, %rcx
	cmpq	$32, %rdx
	jne	.LBB40_4
	addq	%r14, %r14
	movq	%r12, %r9
	sarq	$63, %r9
	andl	$27, %r9d
	xorq	%r14, %r9
	addq	%rbx, %rbx
	sarq	$63, %r13
	andl	$27, %r13d
	xorq	%rbx, %r13
	addq	%r11, %r11
	sarq	$63, %r10
	andl	$27, %r10d
	xorq	%r11, %r10
	addq	$1536, %r8
	addq	$1536, %rbp
	cmpq	56(%rsp), %r8
	jne	.LBB40_3
	jmp	.LBB40_6
.LBB40_7:
	addq	$224, %rsp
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
.Lfunc_end40:
	.size	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill, .Lfunc_end40-_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	.cfi_endproc

	.section	.text._RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement,"ax",@progbits
	.p2align	4
	.type	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement,@function
_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement:
.Lfunc_begin41:
	.cfi_startproc
	movq	248(%rdi), %rdx
	movq	%rdx, %rax
	testq	%rdx, %rdx
	je	.LBB41_2
	movq	264(%rdi), %rdx
	movq	256(%rdi), %rax
.LBB41_2:
	retq
.Lfunc_end41:
	.size	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement, .Lfunc_end41-_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement
	.cfi_endproc

	.section	.text._RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf,"ax",@progbits
	.p2align	4
	.type	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf,@function
_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf:
.Lfunc_begin42:
	.cfi_startproc
	movq	24(%rdi), %rcx
	testq	%rcx, %rcx
	je	.LBB42_1
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	16(%rdi), %r9
	shlq	$3, %rcx
	movq	$-8, %r11
	xorl	%eax, %eax
	xorl	%r8d, %r8d
	.p2align	4
.LBB42_4:
	cmpq	%rsi, (%r9,%r8,8)
	je	.LBB42_7
	incq	%r8
	leaq	(%rcx,%r11), %r10
	addq	$-8, %r10
	addq	$-8, %r11
	cmpq	$-8, %r10
	jne	.LBB42_4
	jmp	.LBB42_40
.LBB42_1:
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	.cfi_restore %r15
	xorl	%eax, %eax
	movq	%rcx, %rdx
	retq
.LBB42_7:
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	32(%rdi), %rcx
	cmpq	$64, %rcx
	ja	.LBB42_8
	movl	$1, %eax
	testq	%rcx, %rcx
	je	.LBB42_10
	leaq	(,%rcx,8), %rsi
	movq	%rdx, %rbx
	leaq	(%rdx,%rcx,8), %r9
	movq	%r8, %rax
	mulq	%rsi
	movq	8(%rdi), %r14
	seto	%r8b
	movq	%r14, %rdx
	subq	%rax, %rdx
	setb	%al
	orb	%r8b, %al
	cmpb	$1, %al
	jne	.LBB42_18
	addq	$-8, %rsi
	movl	%esi, %edx
	shrl	$3, %edx
	incl	%edx
	andl	$7, %edx
	je	.LBB42_13
	shll	$3, %edx
	movl	$1, %eax
	.p2align	4
.LBB42_15:
	movq	$0, (%rbx)
	addq	$8, %rbx
	addq	$-8, %rdx
	jne	.LBB42_15
	cmpq	$56, %rsi
	jae	.LBB42_17
	jmp	.LBB42_40
.LBB42_8:
	xorl	%eax, %eax
	jmp	.LBB42_40
.LBB42_10:
	xorl	%ecx, %ecx
	jmp	.LBB42_40
.LBB42_18:
	leaq	-8(%rsi), %r8
	movq	%r8, %r10
	shrq	$3, %r10
	incq	%r10
	cmpq	%rsi, %rdx
	jae	.LBB42_19
	andq	$7, %r10
	movl	$1, %eax
	je	.LBB42_24
	shll	$3, %r10d
	.p2align	4
.LBB42_23:
	movq	$0, (%rbx)
	addq	$8, %rbx
	addq	$-8, %r10
	jne	.LBB42_23
.LBB42_24:
	cmpq	$56, %r8
	jb	.LBB42_40
	.p2align	4
.LBB42_25:
	movq	$0, (%rbx)
	movq	$0, 8(%rbx)
	movq	$0, 16(%rbx)
	movq	$0, 24(%rbx)
	movq	$0, 32(%rbx)
	movq	$0, 40(%rbx)
	movq	$0, 48(%rbx)
	movq	$0, 56(%rbx)
	addq	$64, %rbx
	cmpq	%r9, %rbx
	jne	.LBB42_25
	jmp	.LBB42_40
.LBB42_19:
	movq	(%rdi), %r9
	testq	%r8, %r8
	movl	$1, %eax
	movq	%rbx, %rdi
	je	.LBB42_20
	andq	$-2, %r10
	addq	%r9, %r14
	imulq	%rcx, %r11
	leaq	(%r11,%r14), %rbx
	addq	$8, %rbx
	xorl	%r15d, %r15d
	xorl	%r11d, %r11d
	jmp	.LBB42_27
	.p2align	4
.LBB42_32:
	movq	(%rbx,%r14), %r15
.LBB42_33:
	addq	$2, %r11
	movq	%r15, 8(%rdi,%r14)
	leaq	16(%r14), %r15
	cmpq	%r11, %r10
	je	.LBB42_34
.LBB42_27:
	movq	%r15, %r14
	cmpq	%r15, %rsi
	jbe	.LBB42_28
	movq	-8(%rbx,%r14), %r15
	movq	%r15, (%rdi,%r14)
	leaq	8(%r14), %r15
	cmpq	%r15, %rsi
	ja	.LBB42_32
	jmp	.LBB42_31
	.p2align	4
.LBB42_28:
	xorl	%r15d, %r15d
	movq	%r15, (%rdi,%r14)
	leaq	8(%r14), %r15
	cmpq	%r15, %rsi
	ja	.LBB42_32
.LBB42_31:
	xorl	%r15d, %r15d
	jmp	.LBB42_33
.LBB42_13:
	movl	$1, %eax
	cmpq	$56, %rsi
	jb	.LBB42_40
	.p2align	4
.LBB42_17:
	movq	$0, (%rbx)
	movq	$0, 8(%rbx)
	movq	$0, 16(%rbx)
	movq	$0, 24(%rbx)
	movq	$0, 32(%rbx)
	movq	$0, 40(%rbx)
	movq	$0, 48(%rbx)
	movq	$0, 56(%rbx)
	addq	$64, %rbx
	cmpq	%r9, %rbx
	jne	.LBB42_17
	jmp	.LBB42_40
.LBB42_34:
	testb	$8, %r8b
	jne	.LBB42_40
	addq	%r14, %rdi
	addq	$16, %rdi
	jmp	.LBB42_36
.LBB42_20:
	xorl	%r11d, %r11d
.LBB42_36:
	shlq	$3, %r11
	cmpq	%r11, %rsi
	jbe	.LBB42_37
	subq	%rsi, %rdx
	addq	%rdx, %r9
	movq	(%r9,%r11), %rdx
	jmp	.LBB42_39
.LBB42_37:
	xorl	%edx, %edx
.LBB42_39:
	movq	%rdx, (%rdi)
.LBB42_40:
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	.cfi_restore %r15
	movq	%rcx, %rdx
	retq
.Lfunc_end42:
	.size	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf, .Lfunc_end42-_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim:
.Lfunc_begin43:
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
	subq	$1272, %rsp
	.cfi_def_cfa_offset 1328
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 88(%rsp)
	movq	%r8, 96(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rdx, 64(%rsp)
	movq	%rsi, 56(%rsp)
	movq	%rdi, 8(%rsp)
	movq	1336(%rsp), %rdi
	xorl	%eax, %eax
	.p2align	4
.LBB43_1:
	movq	$0, 16(%rdi,%rax)
	movq	$0, 8(%rdi,%rax)
	movq	$0, (%rdi,%rax)
	movq	$0, 24(%rdi,%rax)
	movq	$0, 32(%rdi,%rax)
	movq	$0, 40(%rdi,%rax)
	movq	$0, 48(%rdi,%rax)
	movq	$0, 56(%rdi,%rax)
	movq	$0, 64(%rdi,%rax)
	movq	$0, 72(%rdi,%rax)
	movq	$0, 80(%rdi,%rax)
	movq	$0, 88(%rdi,%rax)
	movq	$0, 96(%rdi,%rax)
	movq	$0, 104(%rdi,%rax)
	movq	$0, 112(%rdi,%rax)
	movq	$0, 136(%rdi,%rax)
	movq	$0, 128(%rdi,%rax)
	movq	$0, 120(%rdi,%rax)
	movq	$0, 160(%rdi,%rax)
	movq	$0, 152(%rdi,%rax)
	movq	$0, 144(%rdi,%rax)
	movq	$0, 168(%rdi,%rax)
	movq	$0, 176(%rdi,%rax)
	movq	$0, 184(%rdi,%rax)
	movq	$0, 192(%rdi,%rax)
	movq	$0, 200(%rdi,%rax)
	movq	$0, 208(%rdi,%rax)
	movq	$0, 216(%rdi,%rax)
	movq	$0, 224(%rdi,%rax)
	movq	$0, 232(%rdi,%rax)
	addq	$240, %rax
	cmpq	$38400, %rax
	jne	.LBB43_1
	xorl	%eax, %eax
	jmp	.LBB43_16
	.p2align	4
.LBB43_15:
	movq	112(%rsp), %rax
	cmpq	$64, %rax
	movq	1336(%rsp), %rdi
	je	.LBB43_3
.LBB43_16:
	movq	%rax, %rsi
	movq	%rax, %r8
	shlq	$6, %r8
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2(%rip), %rdx
	movq	(%r8,%rdx), %rcx
	movq	16(%r8,%rdx), %rax
	shlq	$6, %rcx
	addq	8(%r8,%rdx), %rcx
	leaq	(%rcx,%rax), %rdx
	cmpq	%rcx, %rdx
	jb	.LBB43_8
	cmpq	$1601, %rdx
	jae	.LBB43_8
	leaq	1(%rsi), %rdx
	movq	%rdx, 112(%rsp)
	movq	%rsi, 120(%rsp)
	leaq	(%rsi,%rsi,2), %rdx
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2(%rip), %rsi
	addq	%rsi, %r8
	movq	%r8, 104(%rsp)
	movq	96(%rsp), %rsi
	movq	(%rsi,%rdx,8), %r8
	movq	8(%rsi,%rdx,8), %rbp
	movq	16(%rsi,%rdx,8), %r13
	leaq	(%rcx,%rcx,2), %rcx
	leaq	(%rdi,%rcx,8), %r14
	leaq	(%rax,%rax,2), %rax
	leaq	(%r14,%rax,8), %rax
	movq	%rax, 16(%rsp)
	xorl	%ecx, %ecx
	movq	%r8, 80(%rsp)
	movq	%rbp, 72(%rsp)
	.p2align	4
.LBB43_19:
	leaq	1(%rcx), %rax
	movq	%rax, 40(%rsp)
	movq	(%r14), %r15
	movq	8(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	16(%r14), %rax
	movq	%rax, 32(%rsp)
	movl	$1, %ebx
	shlq	%cl, %rbx
	movq	%rbx, %rdi
	movq	%r8, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r12
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbp
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	80(%rsp), %r8
	xorq	%r15, %r12
	xorq	24(%rsp), %rbp
	xorq	32(%rsp), %rax
	movq	%r12, (%r14)
	movq	%rbp, 8(%r14)
	movq	72(%rsp), %rbp
	movq	%rax, 16(%r14)
	addq	$24, %r14
	movq	40(%rsp), %rcx
	cmpq	16(%rsp), %r14
	jne	.LBB43_19
	movabsq	$-96076792028200961, %rax
	movq	120(%rsp), %rcx
	btq	%rcx, %rax
	jb	.LBB43_15
	movq	104(%rsp), %r9
	movq	48(%r9), %rax
	movq	32(%r9), %rdx
	shlq	$6, %rdx
	leaq	(%rdx,%rax), %rcx
	cmpq	%rdx, %rcx
	movq	1336(%rsp), %rsi
	jb	.LBB43_8
	cmpq	$1600, %rcx
	ja	.LBB43_8
	movq	56(%r9), %rcx
	leaq	(%rdx,%rdx,2), %rdx
	leaq	(%rsi,%rdx,8), %r14
	leaq	(%rax,%rax,2), %rax
	leaq	(%r14,%rax,8), %rax
	movq	%rax, 24(%rsp)
	movq	%r13, 16(%rsp)
	.p2align	4
.LBB43_14:
	leaq	1(%rcx), %rax
	movq	%rax, 40(%rsp)
	movq	(%r14), %r13
	movq	8(%r14), %r15
	movq	16(%r14), %rax
	movq	%rax, 32(%rsp)
	movl	$1, %r12d
	shlq	%cl, %r12
	movq	%r12, %rdi
	movq	%r8, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbx
	movq	%r12, %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbp
	movq	%r12, %rdi
	movq	16(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	80(%rsp), %r8
	xorq	%r13, %rbx
	xorq	%r15, %rbp
	xorq	32(%rsp), %rax
	movq	%rbx, (%r14)
	movq	%rbp, 8(%r14)
	movq	72(%rsp), %rbp
	movq	%rax, 16(%r14)
	addq	$24, %r14
	movq	40(%rsp), %rcx
	cmpq	24(%rsp), %r14
	jne	.LBB43_14
	jmp	.LBB43_15
.LBB43_3:
	movq	$0, 152(%rsp)
	leaq	160(%rsp), %r14
	movl	$384, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	cmpq	$4, 64(%rsp)
	jb	.LBB43_8
	movl	$4, %esi
	movl	$16, %ecx
	movq	56(%rsp), %rdi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	testb	$1, %al
	je	.LBB43_8
	movq	%rdx, 152(%rsp)
	movq	64(%rsp), %rbx
	addq	$-4, %rbx
	movq	56(%rsp), %r15
	addq	$96, %r15
	leaq	544(%rsp), %r14
	movl	$728, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%r14, %rdi
	movq	%r15, %rsi
	movq	%rbx, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	testb	%al, %al
	je	.LBB43_8
	leaq	544(%rsp), %rdi
	movl	$1, %edx
	movq	48(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	testb	%al, %al
	je	.LBB43_8
	movq	1328(%rsp), %rax
	movq	(%rax), %rbx
	movq	8(%rax), %r14
	movq	16(%rax), %r15
	leaq	128(%rsp), %rdi
	movq	48(%rsp), %rsi
	movq	88(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	128(%rsp), %rbx
	xorq	136(%rsp), %r14
	xorq	144(%rsp), %r15
	movq	8(%rsp), %r13
	leaq	32(%r13), %rdi
	leaq	152(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %r12
	movl	$392, %edx
	callq	*%r12
	leaq	424(%r13), %rdi
	leaq	544(%rsp), %rsi
	movl	$728, %edx
	callq	*%r12
	movq	%rbx, 8(%r13)
	movq	%r14, 16(%r13)
	movq	%r15, 24(%r13)
	movq	$1, (%r13)
	jmp	.LBB43_9
.LBB43_8:
	movq	8(%rsp), %rax
	movq	$0, (%rax)
.LBB43_9:
	addq	$1272, %rsp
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
.Lfunc_end43:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim, .Lfunc_end43-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open:
.Lfunc_begin44:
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
	subq	$392, %rsp
	.cfi_def_cfa_offset 448
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %rbp
	movq	%r8, %rbx
	movq	%rcx, 8(%rsp)
	movq	%rdx, 136(%rsp)
	movq	%rsi, 240(%rsp)
	movq	%rdi, %rsi
	movq	%rdi, 16(%rsp)
	leaq	248(%rsp), %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	(%rbx), %r15
	movq	8(%rbx), %r13
	movq	%rbx, 128(%rsp)
	movq	16(%rbx), %r14
	movq	(%rbp), %r12
	movq	8(%rbp), %rbx
	movq	16(%rbp), %rbp
	leaq	24(%rsp), %rdi
	leaq	248(%rsp), %rsi
	movq	448(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	24(%rsp), %r12
	xorq	32(%rsp), %rbx
	xorq	40(%rsp), %rbp
	movq	%r12, 144(%rsp)
	movq	%rbx, 152(%rsp)
	movq	464(%rsp), %rbx
	movq	%rbp, 160(%rsp)
	leaq	24(%rsp), %rdi
	leaq	144(%rsp), %rdx
	leaq	248(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	24(%rsp), %r15
	xorq	32(%rsp), %r13
	xorq	40(%rsp), %r14
	movq	%r15, 272(%rsp)
	movq	136(%rsp), %r15
	movq	%r13, 280(%rsp)
	movq	%r14, 288(%rsp)
	leaq	8(%rbx), %r14
	leaq	6(%r15), %r9
	movq	%r9, (%rbx)
	leaq	24(%rsp), %rdi
	leaq	272(%rsp), %rdx
	movl	$3, %ecx
	movq	16(%rsp), %rsi
	movq	%rsi, %rbp
	movq	%r14, %r8
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	cmpl	$1, 24(%rsp)
	jne	.LBB44_9
	movq	%r14, 120(%rsp)
	movq	32(%rsp), %r14
	movq	40(%rsp), %rax
	movq	%rax, 232(%rsp)
	movq	48(%rsp), %r13
	leaq	872(%rbx), %r12
	movl	$64, %edx
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB44_9
	cmpq	$4, %r15
	jb	.LBB44_9
	movq	%r12, 224(%rsp)
	movq	128(%rsp), %rax
	movq	416(%rax), %r12
	leaq	424(%rax), %rcx
	xorl	%eax, %eax
	cmpq	$31, %r12
	movl	$8, %esi
	cmovbq	%rcx, %rsi
	leaq	-4(%r15), %rdx
	cmovaeq	%rax, %r12
	subq	%rdx, %r12
	jb	.LBB44_10
	movq	8(%rsp), %rax
	movq	416(%rax), %rcx
	xorl	%eax, %eax
	cmpq	$31, %rcx
	movl	$0, %ebp
	cmovbq	%rcx, %rbp
	subq	%rdx, %rbp
	jb	.LBB44_10
	movq	%rsi, 112(%rsp)
	movq	%rdx, 192(%rsp)
	movq	%rbx, 104(%rsp)
	movq	456(%rsp), %rsi
	leaq	(%r15,%r15,2), %rax
	movq	120(%rsp), %rdx
	leaq	(%rdx,%rax,8), %rdi
	movq	8(%rsp), %rax
	addq	$424, %rax
	cmpq	$31, %rcx
	movl	$8, %ebx
	cmovbq	%rax, %rbx
	leaq	161280(%rsi), %rdx
	movl	$6, %esi
	movl	$64, %ecx
	movq	%rdx, 64(%rsp)
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	cmpq	$1, %rax
	jne	.LBB44_9
	movq	%r14, 184(%rsp)
	leaq	-4(%r15), %rax
	leaq	(%rax,%rax,2), %r14
	movq	112(%rsp), %rax
	leaq	(%rax,%r14,8), %rdi
	movq	456(%rsp), %rax
	leaq	162816(%rax), %r9
	leaq	38400(%rax), %rdx
	movl	$50, %r8d
	movq	%r12, %rsi
	movq	64(%rsp), %r12
	movq	%r12, %rcx
	movq	%r9, 176(%rsp)
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights
	testb	%al, %al
	je	.LBB44_9
	leaq	(%rbx,%r14,8), %rdi
	movq	456(%rsp), %rbx
	leaq	164352(%rbx), %r9
	leaq	161880(%rbx), %rcx
	movl	$25, %r8d
	movq	%rbp, %rsi
	movq	%rbx, %rdx
	movq	%r9, 56(%rsp)
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights
	testb	%al, %al
	je	.LBB44_9
	movq	%r13, 168(%rsp)
	addq	$104, 104(%rsp)
	addq	$167424, %rbx
	xorl	%r14d, %r14d
	movq	%rbx, 200(%rsp)
	jmp	.LBB44_13
.LBB44_12:
	movq	208(%rsp), %r14
	cmpq	$100, %r14
	movq	200(%rsp), %rbx
	movq	64(%rsp), %r12
	je	.LBB44_26
.LBB44_13:
	leaq	(%r14,%r14,2), %rax
	leaq	(%rbx,%rax,8), %rdx
	movq	%r14, %r15
	shlq	$6, %r15
	leaq	144(%rsp), %rdi
	leaq	248(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3(%rip), %rcx
	movq	8(%r15,%rcx), %rax
	movq	16(%r15,%rcx), %rbx
	leaq	(%rbx,%rax), %rcx
	cmpq	%rax, %rcx
	jb	.LBB44_9
	cmpq	$64, %rcx
	ja	.LBB44_9
	incq	%r14
	movq	%r14, 208(%rsp)
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3(%rip), %rcx
	addq	%rcx, %r15
	movq	(%r15), %rcx
	movq	%r15, 216(%rsp)
	movq	24(%r15), %r15
	leaq	(%rax,%rax,2), %rax
	movq	56(%rsp), %rdx
	leaq	(%rdx,%rax,8), %r14
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%r12,%rax,8), %rdx
	leaq	24(%rsp), %rdi
	leaq	144(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	%r15, %rcx
	leaq	(%rbx,%rbx,2), %rax
	leaq	(%r14,%rax,8), %rax
	movq	%rax, 96(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	40(%rsp), %rax
	movq	%rax, 72(%rsp)
	.p2align	4
.LBB44_16:
	leaq	1(%rcx), %rax
	movq	%rax, 16(%rsp)
	movq	(%r14), %rbp
	movq	8(%r14), %r12
	movq	16(%r14), %rax
	movq	%rax, 8(%rsp)
	movl	$1, %ebx
	shlq	%cl, %rbx
	movq	%rbx, %rdi
	movq	88(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r15
	movq	%rbx, %rdi
	movq	80(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r13
	movq	%rbx, %rdi
	movq	72(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	xorq	%rbp, %r15
	xorq	%r12, %r13
	xorq	8(%rsp), %rax
	movq	%r15, (%r14)
	movq	%r13, 8(%r14)
	movq	%rax, 16(%r14)
	addq	$24, %r14
	movq	16(%rsp), %rcx
	cmpq	96(%rsp), %r14
	jne	.LBB44_16
	movq	216(%rsp), %rdx
	movq	48(%rdx), %r15
	testq	%r15, %r15
	je	.LBB44_12
	movq	40(%rdx), %rax
	leaq	(%r15,%rax), %rcx
	cmpq	%rax, %rcx
	movq	64(%rsp), %rsi
	jb	.LBB44_9
	cmpq	$64, %rcx
	ja	.LBB44_9
	movq	32(%rdx), %rcx
	movq	56(%rdx), %rbx
	leaq	(%rax,%rax,2), %rax
	movq	56(%rsp), %rdx
	leaq	(%rdx,%rax,8), %r14
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%rsi,%rax,8), %rdx
	leaq	24(%rsp), %rdi
	leaq	144(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	(%r15,%r15,2), %rax
	leaq	(%r14,%rax,8), %rax
	movq	%rax, 96(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	40(%rsp), %rax
	movq	%rax, 72(%rsp)
	.p2align	4
.LBB44_21:
	leaq	1(%rbx), %rax
	movq	%rax, 16(%rsp)
	movq	(%r14), %rbp
	movq	8(%r14), %r12
	movq	16(%r14), %rax
	movq	%rax, 8(%rsp)
	movl	$1, %r15d
	movl	%ebx, %ecx
	shlq	%cl, %r15
	movq	%r15, %rdi
	movq	88(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbx
	movq	%r15, %rdi
	movq	80(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r13
	movq	%r15, %rdi
	movq	72(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	xorq	%rbp, %rbx
	xorq	%r12, %r13
	xorq	8(%rsp), %rax
	movq	%rbx, (%r14)
	movq	%r13, 8(%r14)
	movq	%rax, 16(%r14)
	addq	$24, %r14
	movq	16(%rsp), %rbx
	cmpq	96(%rsp), %r14
	jne	.LBB44_21
	jmp	.LBB44_12
.LBB44_9:
	xorl	%eax, %eax
.LBB44_10:
	addq	$392, %rsp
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
.LBB44_26:
	.cfi_def_cfa_offset 448
	movq	128(%rsp), %rsi
	movq	24(%rsi), %rax
	addq	$32, %rsi
	xorl	%ecx, %ecx
	cmpq	$17, %rax
	movl	$8, %edx
	cmovbq	%rsi, %rdx
	cmovbq	%rax, %rcx
	leaq	144(%rsp), %rbx
	movl	$4, %r9d
	movq	%rbx, %rdi
	movq	%rcx, %rsi
	movq	120(%rsp), %r12
	movq	%r12, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	leaq	24(%rsp), %r14
	movq	%r14, %rdi
	movq	112(%rsp), %rsi
	movq	192(%rsp), %rdx
	movq	104(%rsp), %rcx
	movq	%rdx, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	leaq	344(%rsp), %r15
	movq	%r15, %rdi
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	368(%rsp), %rbx
	movq	%rbx, %rdi
	movq	240(%rsp), %rsi
	movq	136(%rsp), %rdx
	movq	%r12, %rcx
	movq	%rdx, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	leaq	24(%rsp), %r14
	movl	$64, %edx
	movl	$64, %r8d
	movq	%r14, %rdi
	movq	176(%rsp), %rsi
	movq	224(%rsp), %r12
	movq	%r12, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	leaq	296(%rsp), %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	144(%rsp), %r14
	leaq	248(%rsp), %rdx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	24(%rsp), %rbx
	movl	$64, %edx
	movl	$64, %r8d
	movq	%rbx, %rdi
	movq	56(%rsp), %rsi
	movq	%r12, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	leaq	320(%rsp), %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	320(%rsp), %rax
	xorq	296(%rsp), %rax
	movq	328(%rsp), %rcx
	xorq	184(%rsp), %rax
	xorq	304(%rsp), %rcx
	xorq	232(%rsp), %rcx
	movq	336(%rsp), %rdx
	xorq	312(%rsp), %rdx
	orq	%rax, %rcx
	xorq	168(%rsp), %rdx
	orq	%rcx, %rdx
	sete	%al
	jmp	.LBB44_10
.Lfunc_end44:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open, .Lfunc_end44-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase:
.Lfunc_begin45:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	pushq	%rax
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	%r8, %r10
	movq	%rcx, %rax
	movq	26600(%rdx), %rcx
	xorl	%r9d, %r9d
	cmpq	$31, %rcx
	cmovaeq	%r9, %rcx
	leaq	26608(%rdx), %r11
	movl	$8, %ebx
	cmovaeq	%rbx, %r11
	movq	27328(%rdx), %r14
	leaq	27336(%rdx), %r8
	cmpq	$192, %r14
	cmovaeq	%rbx, %r8
	cmovbq	%r14, %r9
	movq	%r11, %rdx
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak
	addq	$24, %rsp
	.cfi_adjust_cfa_offset -24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end45:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase, .Lfunc_end45-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights:
.Lfunc_begin46:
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
	subq	$296, %rsp
	.cfi_def_cfa_offset 352
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %rbx
	movq	%r8, %r14
	movq	%rcx, %r12
	movq	%rdx, %r13
	movq	$0, 72(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 48(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	leaq	32(%rsp), %rdx
	movl	$2, %ecx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	movq	%rax, 80(%rsp)
	cmpq	$1, %rax
	jne	.LBB46_10
	movq	$0, 16(%rbx)
	movq	$0, 8(%rbx)
	movq	$0, (%rbx)
	movq	$0, 24(%rbx)
	movq	$0, 32(%rbx)
	movq	$0, 40(%rbx)
	movq	$0, 48(%rbx)
	movq	$0, 56(%rbx)
	movq	$0, 64(%rbx)
	movq	$0, 72(%rbx)
	movq	$0, 80(%rbx)
	movq	$0, 88(%rbx)
	movq	$0, 96(%rbx)
	movq	$0, 104(%rbx)
	movq	$0, 112(%rbx)
	movq	$0, 136(%rbx)
	movq	$0, 128(%rbx)
	movq	$0, 120(%rbx)
	movq	$0, 160(%rbx)
	movq	$0, 152(%rbx)
	movq	$0, 144(%rbx)
	movq	$0, 184(%rbx)
	movq	$0, 176(%rbx)
	movq	$0, 168(%rbx)
	movq	$0, 208(%rbx)
	movq	$0, 200(%rbx)
	movq	$0, 192(%rbx)
	movq	$0, 232(%rbx)
	movq	$0, 224(%rbx)
	movq	$0, 216(%rbx)
	movq	$0, 256(%rbx)
	movq	$0, 248(%rbx)
	movq	$0, 240(%rbx)
	movq	$0, 264(%rbx)
	movq	$0, 272(%rbx)
	movq	$0, 280(%rbx)
	movq	$0, 304(%rbx)
	movq	$0, 296(%rbx)
	movq	$0, 288(%rbx)
	movq	$0, 328(%rbx)
	movq	$0, 320(%rbx)
	movq	$0, 312(%rbx)
	movq	$0, 352(%rbx)
	movq	$0, 344(%rbx)
	movq	$0, 336(%rbx)
	movq	$0, 376(%rbx)
	movq	$0, 368(%rbx)
	movq	$0, 360(%rbx)
	movq	$0, 400(%rbx)
	movq	$0, 392(%rbx)
	movq	$0, 384(%rbx)
	movq	$0, 424(%rbx)
	movq	$0, 416(%rbx)
	movq	$0, 408(%rbx)
	movq	$0, 448(%rbx)
	movq	$0, 440(%rbx)
	movq	$0, 432(%rbx)
	movq	$0, 472(%rbx)
	movq	$0, 464(%rbx)
	movq	$0, 456(%rbx)
	movq	$0, 496(%rbx)
	movq	$0, 488(%rbx)
	movq	$0, 480(%rbx)
	movq	$0, 520(%rbx)
	movq	$0, 512(%rbx)
	movq	$0, 504(%rbx)
	movq	$0, 544(%rbx)
	movq	$0, 536(%rbx)
	movq	$0, 528(%rbx)
	movq	$0, 568(%rbx)
	movq	$0, 560(%rbx)
	movq	$0, 552(%rbx)
	movq	$0, 592(%rbx)
	movq	$0, 584(%rbx)
	movq	$0, 576(%rbx)
	movq	$0, 616(%rbx)
	movq	$0, 608(%rbx)
	movq	$0, 600(%rbx)
	movq	$0, 640(%rbx)
	movq	$0, 632(%rbx)
	movq	$0, 624(%rbx)
	movq	$0, 664(%rbx)
	movq	$0, 656(%rbx)
	movq	$0, 648(%rbx)
	movq	$0, 688(%rbx)
	movq	$0, 680(%rbx)
	movq	$0, 672(%rbx)
	movq	$0, 712(%rbx)
	movq	$0, 704(%rbx)
	movq	$0, 696(%rbx)
	movq	$0, 736(%rbx)
	movq	$0, 728(%rbx)
	movq	$0, 720(%rbx)
	movq	$0, 760(%rbx)
	movq	$0, 752(%rbx)
	movq	$0, 744(%rbx)
	movq	$0, 784(%rbx)
	movq	$0, 776(%rbx)
	movq	$0, 768(%rbx)
	movq	$0, 808(%rbx)
	movq	$0, 800(%rbx)
	movq	$0, 792(%rbx)
	movq	$0, 832(%rbx)
	movq	$0, 824(%rbx)
	movq	$0, 816(%rbx)
	movq	$0, 856(%rbx)
	movq	$0, 848(%rbx)
	movq	$0, 840(%rbx)
	movq	$0, 880(%rbx)
	movq	$0, 872(%rbx)
	movq	$0, 864(%rbx)
	movq	$0, 904(%rbx)
	movq	$0, 896(%rbx)
	movq	$0, 888(%rbx)
	movq	$0, 928(%rbx)
	movq	$0, 920(%rbx)
	movq	$0, 912(%rbx)
	movq	$0, 952(%rbx)
	movq	$0, 944(%rbx)
	movq	$0, 936(%rbx)
	movq	$0, 976(%rbx)
	movq	$0, 968(%rbx)
	movq	$0, 960(%rbx)
	movq	$0, 1000(%rbx)
	movq	$0, 992(%rbx)
	movq	$0, 984(%rbx)
	movq	$0, 1024(%rbx)
	movq	$0, 1016(%rbx)
	movq	$0, 1008(%rbx)
	movq	$0, 1048(%rbx)
	movq	$0, 1040(%rbx)
	movq	$0, 1032(%rbx)
	movq	$0, 1072(%rbx)
	movq	$0, 1064(%rbx)
	movq	$0, 1056(%rbx)
	movq	$0, 1096(%rbx)
	movq	$0, 1088(%rbx)
	movq	$0, 1080(%rbx)
	movq	$0, 1120(%rbx)
	movq	$0, 1112(%rbx)
	movq	$0, 1104(%rbx)
	movq	$0, 1144(%rbx)
	movq	$0, 1136(%rbx)
	movq	$0, 1128(%rbx)
	movq	$0, 1168(%rbx)
	movq	$0, 1160(%rbx)
	movq	$0, 1152(%rbx)
	movq	$0, 1192(%rbx)
	movq	$0, 1184(%rbx)
	movq	$0, 1176(%rbx)
	movq	$0, 1216(%rbx)
	movq	$0, 1208(%rbx)
	movq	$0, 1200(%rbx)
	movq	$0, 1240(%rbx)
	movq	$0, 1232(%rbx)
	movq	$0, 1224(%rbx)
	movq	$0, 1264(%rbx)
	movq	$0, 1256(%rbx)
	movq	$0, 1248(%rbx)
	movq	$0, 1288(%rbx)
	movq	$0, 1280(%rbx)
	movq	$0, 1272(%rbx)
	movq	$0, 1312(%rbx)
	movq	$0, 1304(%rbx)
	movq	$0, 1296(%rbx)
	movq	$0, 1336(%rbx)
	movq	$0, 1328(%rbx)
	movq	$0, 1320(%rbx)
	movq	$0, 1360(%rbx)
	movq	$0, 1352(%rbx)
	movq	$0, 1344(%rbx)
	movq	$0, 1384(%rbx)
	movq	$0, 1376(%rbx)
	movq	$0, 1368(%rbx)
	movq	$0, 1408(%rbx)
	movq	$0, 1400(%rbx)
	movq	$0, 1392(%rbx)
	movq	$0, 1432(%rbx)
	movq	$0, 1424(%rbx)
	movq	$0, 1416(%rbx)
	movq	$0, 1456(%rbx)
	movq	$0, 1448(%rbx)
	movq	$0, 1440(%rbx)
	movq	$0, 1480(%rbx)
	movq	$0, 1472(%rbx)
	movq	$0, 1464(%rbx)
	movq	$0, 1504(%rbx)
	movq	$0, 1496(%rbx)
	movq	$0, 1488(%rbx)
	movq	$0, 1528(%rbx)
	movq	$0, 1520(%rbx)
	movq	$0, 1512(%rbx)
	leal	(%r14,%r14,4), %eax
	leal	(%r14,%rax,8), %eax
	movzwl	%ax, %eax
	shrl	$10, %eax
	leal	(%rax,%rax,4), %eax
	leal	(%rax,%rax,4), %eax
	movl	%r14d, %ecx
	subb	%al, %cl
	movzbl	%cl, %eax
	movq	%rax, 112(%rsp)
	subq	%rax, %r14
	leaq	(%r14,%r14,2), %rax
	leaq	(%r12,%rax,8), %rax
	movq	%rax, 104(%rsp)
	leaq	232(%rsp), %rsi
	movq	%r14, 128(%rsp)
	leaq	-25(%r14), %rax
	movq	%rax, 96(%rsp)
	leaq	600(%r12), %rax
	movq	%rax, 88(%rsp)
	movl	$1600, %r14d
	xorl	%ebp, %ebp
	leaq	176(%rsp), %rdx
	movq	%r12, 120(%rsp)
	movq	%rbx, 24(%rsp)
	.p2align	4
.LBB46_3:
	movq	72(%rsp), %rax
	movq	%rax, 40(%rsi)
	movq	64(%rsp), %rax
	movq	%rax, 32(%rsi)
	movq	56(%rsp), %rax
	movq	%rax, 24(%rsi)
	movq	48(%rsp), %rax
	movq	%rax, 16(%rsi)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 8(%rsi)
	movq	%rax, (%rsi)
	movq	%r12, 176(%rsp)
	movq	128(%rsp), %rax
	movq	%rax, 184(%rsp)
	movq	104(%rsp), %rcx
	movq	%rcx, 192(%rsp)
	movq	112(%rsp), %rcx
	movq	%rcx, 200(%rsp)
	movq	$25, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$2, 224(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	cmpq	$25, %rax
	jae	.LBB46_5
	xorl	%ecx, %ecx
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	movq	%rdx, %rsi
	jmp	.LBB46_8
	.p2align	4
.LBB46_5:
	leaq	(,%rbp,2), %r15
	addq	%rbp, %r15
	leaq	(%r12,%r15,8), %rdx
	movq	%rsp, %r12
	movq	%r12, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdi
	movq	16(%rsp), %r8
	cmpq	$25, 96(%rsp)
	jb	.LBB46_7
	movq	88(%rsp), %rax
	leaq	(%rax,%r15,8), %rdx
	movq	%rdi, %r15
	movq	%r12, %rdi
	leaq	256(%rsp), %rsi
	movq	%rcx, %rbx
	movq	%r8, %r12
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	%r12, %r8
	movq	%r15, %rdi
	movq	%rbx, %rcx
	movq	24(%rsp), %rbx
	xorq	(%rsp), %rcx
	xorq	8(%rsp), %rdi
	xorq	16(%rsp), %r8
.LBB46_7:
	leaq	176(%rsp), %rsi
.LBB46_8:
	leaq	1536(%r13), %rax
	movq	%rax, 136(%rsp)
	addq	$-64, %r14
	movq	%r14, 152(%rsp)
	incq	%rbp
	movq	%rbp, 144(%rsp)
	xorl	%r15d, %r15d
	movq	%r13, 168(%rsp)
	movq	%rdi, 160(%rsp)
	.p2align	4
.LBB46_9:
	leaq	(%r15,%r13), %rdx
	movq	(%rbx,%r15), %r13
	movq	8(%rbx,%r15), %r14
	movq	16(%rbx,%r15), %rbp
	movq	%rcx, 176(%rsp)
	movq	%rdi, 184(%rsp)
	movq	%r8, 192(%rsp)
	movq	%rsp, %rdi
	movq	%rcx, %rbx
	movq	%r8, %r12
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	%r12, %r8
	movq	160(%rsp), %rdi
	movq	%rbx, %rcx
	movq	24(%rsp), %rbx
	leaq	176(%rsp), %rsi
	xorq	(%rsp), %r13
	xorq	8(%rsp), %r14
	xorq	16(%rsp), %rbp
	movq	%r13, (%rbx,%r15)
	movq	168(%rsp), %r13
	movq	%r14, 8(%rbx,%r15)
	movq	%rbp, 16(%rbx,%r15)
	addq	$24, %r15
	cmpq	$1536, %r15
	jne	.LBB46_9
	movq	%rsi, %rdx
	movq	136(%rsp), %r13
	movq	152(%rsp), %r14
	testq	%r14, %r14
	movq	120(%rsp), %r12
	leaq	232(%rsp), %rsi
	movq	144(%rsp), %rbp
	jne	.LBB46_3
.LBB46_10:
	movq	80(%rsp), %rax
	andb	$1, %al
	addq	$296, %rsp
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
.Lfunc_end46:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights, .Lfunc_end46-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer:
.Lfunc_begin47:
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
	subq	$3864, %rsp
	.cfi_def_cfa_offset 3920
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, 104(%rsp)
	movq	%rcx, %r14
	movq	%rdx, %rbp
	movq	%rsi, %r12
	movq	%rdi, %r13
	leaq	2736(%rsp), %r15
	xorl	%ebx, %ebx
	movl	$1128, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$47, %edx
	movq	%r13, %rdi
	movq	%r15, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB47_40
	movq	%rbp, 32(%rsp)
	movq	%r13, 96(%rsp)
	addq	$-4, %r12
	movq	%r12, 40(%rsp)
	movq	24(%r14), %rdx
	leaq	32(%r14), %rax
	xorl	%ecx, %ecx
	cmpq	$17, %rdx
	movl	$8, %esi
	cmovbq	%rax, %rsi
	movq	%r14, 120(%rsp)
	leaq	24(%r14), %rax
	movq	%rax, 200(%rsp)
	movl	$0, %eax
	movq	%rax, 56(%rsp)
	cmovaeq	%rcx, %rdx
	movq	%rsi, 88(%rsp)
	leaq	16(%rsi), %rax
	movq	%rax, 112(%rsp)
	movq	%rdx, 48(%rsp)
	leaq	(,%rdx,8), %r13
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.4(%rip), %rbx
	xorl	%r15d, %r15d
	xorl	%r12d, %r12d
	xorl	%r14d, %r14d
	xorl	%ebp, %ebp
	jmp	.LBB47_4
	.p2align	4
.LBB47_2:
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	xorl	%esi, %esi
.LBB47_3:
	incq	%r12
	leaq	(%rsp,%r15), %rdx
	addq	$2736, %rdx
	addq	$24, %r15
	movq	%rax, 1360(%rsp)
	movq	%rcx, 1368(%rsp)
	movq	%rsi, 1376(%rsp)
	leaq	568(%rsp), %rdi
	leaq	1360(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	568(%rsp), %rbp
	xorq	576(%rsp), %r14
	movq	56(%rsp), %rax
	xorq	584(%rsp), %rax
	movq	%rax, 56(%rsp)
	cmpq	$1128, %r15
	movq	40(%rsp), %rcx
	je	.LBB47_9
.LBB47_4:
	cmpq	$0, 48(%rsp)
	je	.LBB47_2
	movl	$1, %edx
	movl	%r12d, %ecx
	shlq	%cl, %rdx
	movq	112(%rsp), %rdi
	xorl	%r8d, %r8d
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	xorl	%esi, %esi
	jmp	.LBB47_7
	.p2align	4
.LBB47_6:
	xorq	%r11, %rsi
	xorq	%r10, %rcx
	xorq	%r9, %rax
	addq	$8, %r8
	addq	$24, %rdi
	cmpq	%r8, %r13
	je	.LBB47_3
.LBB47_7:
	movq	(%r8,%rbx), %r9
	andq	%rdx, %r9
	movq	%r9, %r10
	movq	%r9, %r11
	je	.LBB47_6
	movq	-16(%rdi), %r9
	movq	-8(%rdi), %r10
	movq	(%rdi), %r11
	jmp	.LBB47_6
.LBB47_9:
	movq	120(%rsp), %r15
	leaq	424(%r15), %r13
	movq	$0, 536(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 448(%rsp)
	movq	416(%r15), %r12
	xorl	%ebx, %ebx
	cmpq	$31, %r12
	movl	$8, %eax
	cmovaeq	%rax, %r13
	cmovaeq	%rbx, %r12
	movq	%r12, %rsi
	subq	%rcx, %rsi
	leaq	(%rcx,%rcx,2), %rcx
	leaq	(%r13,%rcx,8), %rdi
	cmovbq	%rax, %rdi
	cmovbq	%rbx, %rsi
	leaq	448(%rsp), %rdx
	movl	$4, %ecx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	testb	$1, %al
	je	.LBB47_40
	leaq	416(%r15), %rax
	movq	%rax, 192(%rsp)
	movq	104(%rsp), %rax
	leaq	38400(%rax), %rcx
	movq	32(%rsp), %rdx
	testq	%rdx, %rdx
	movq	%rcx, 184(%rsp)
	cmoveq	%rax, %rcx
	movl	$11, %eax
	subl	%edx, %eax
	shll	$3, %eax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5(%rip), %rdx
	movq	(%rax,%rdx), %rax
	movq	%rcx, 40(%rsp)
	leaq	16(%rcx), %rdx
	xorl	%ecx, %ecx
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	jmp	.LBB47_13
	.p2align	4
.LBB47_11:
	movq	-16(%rdx), %r9
	movq	-8(%rdx), %r10
	movq	(%rdx), %r11
.LBB47_12:
	xorq	%r11, %rdi
	xorq	%r10, %rsi
	xorq	%r9, %rcx
	incq	%r8
	addq	$24, %rdx
	cmpq	$64, %r8
	je	.LBB47_15
.LBB47_13:
	btq	%r8, %rax
	jb	.LBB47_11
	xorl	%r9d, %r9d
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	jmp	.LBB47_12
.LBB47_15:
	movq	%r12, 112(%rsp)
	movq	%rcx, 1360(%rsp)
	movq	%rsi, 1368(%rsp)
	movq	%rdi, 1376(%rsp)
	leaq	568(%rsp), %rdi
	leaq	448(%rsp), %rsi
	leaq	1360(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	568(%rsp), %rbx
	movq	576(%rsp), %r12
	movq	584(%rsp), %r15
	movl	$23, %eax
	subl	32(%rsp), %eax
	shll	$3, %eax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5(%rip), %rcx
	movq	(%rax,%rcx), %rax
	movq	40(%rsp), %rcx
	leaq	16(%rcx), %rdx
	xorl	%ecx, %ecx
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	jmp	.LBB47_18
	.p2align	4
.LBB47_16:
	movq	-16(%rdx), %r9
	movq	-8(%rdx), %r10
	movq	(%rdx), %r11
.LBB47_17:
	xorq	%r11, %rdi
	xorq	%r10, %rsi
	xorq	%r9, %rcx
	incq	%r8
	addq	$24, %rdx
	cmpq	$64, %r8
	je	.LBB47_20
.LBB47_18:
	btq	%r8, %rax
	jb	.LBB47_16
	xorl	%r9d, %r9d
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	jmp	.LBB47_17
.LBB47_20:
	movq	%rcx, 1360(%rsp)
	movq	%rsi, 1368(%rsp)
	movq	%rdi, 1376(%rsp)
	leaq	568(%rsp), %rdi
	leaq	1360(%rsp), %rdx
	leaq	472(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	584(%rsp), %r15
	xorq	576(%rsp), %r12
	xorq	568(%rsp), %rbx
	movq	%r12, 312(%rsp)
	movq	%r15, 320(%rsp)
	movq	%rbx, 304(%rsp)
	leaq	568(%rsp), %rbx
	movq	%rbx, %rdi
	movq	88(%rsp), %rsi
	movq	48(%rsp), %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	leaq	1360(%rsp), %rdi
	leaq	304(%rsp), %rsi
	movq	%rbx, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	1360(%rsp), %rbp
	movq	120(%rsp), %rax
	cmpq	(%rax), %rbp
	jne	.LBB47_39
	xorq	1368(%rsp), %r14
	xorl	%ebx, %ebx
	cmpq	8(%rax), %r14
	jne	.LBB47_40
	movq	56(%rsp), %rcx
	xorq	1376(%rsp), %rcx
	cmpq	16(%rax), %rcx
	movq	112(%rsp), %r12
	jne	.LBB47_40
	leaq	424(%rsp), %rbx
	movq	%rbx, %rdi
	movq	96(%rsp), %rbp
	movq	%rbp, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	leaq	568(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	movq	576(%rsp), %rax
	movq	584(%rsp), %rcx
	xorq	432(%rsp), %rax
	xorq	440(%rsp), %rcx
	movq	424(%rsp), %rdx
	xorq	568(%rsp), %rdx
	movabsq	$2305843009213693952, %rsi
	xorq	%rdx, %rsi
	movq	%rsi, 568(%rsp)
	movq	%rax, 576(%rsp)
	movq	%rcx, 584(%rsp)
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.6(%rip), %rdx
	leaq	1336(%rsp), %rbx
	leaq	568(%rsp), %rsi
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	2344(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights
	movq	2344(%rsp), %rax
	xorl	%edx, %edx
	cmpq	$17, %rax
	leaq	2352(%rsp), %rcx
	movl	$8, %esi
	cmovbq	%rcx, %rsi
	cmovbq	%rax, %rdx
	leaq	280(%rsp), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	leaq	1360(%rsp), %r15
	movl	$720, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	2080(%rsp), %r14
	leaq	2736(%rsp), %rsi
	movl	$47, %edx
	movq	%r14, %rdi
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movq	%r12, (%rsp)
	leaq	568(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%r14, %rdx
	movq	%r13, %rcx
	movq	%r12, %r8
	movq	%r15, %r9
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_
	cmpl	$1, 568(%rsp)
	jne	.LBB47_39
	movq	592(%rsp), %rax
	movq	%rax, 344(%rsp)
	movq	576(%rsp), %rax
	movq	584(%rsp), %rcx
	movq	%rcx, 336(%rsp)
	movq	%rax, 328(%rsp)
	leaq	2080(%rsp), %rbx
	movl	$264, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	568(%rsp), %rdi
	leaq	328(%rsp), %rdx
	movl	$4, %ecx
	movl	$11, %r9d
	movq	%rbx, %r8
	movq	%rbp, %rsi
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	cmpb	$0, 568(%rsp)
	je	.LBB47_39
	movq	576(%rsp), %r12
	movq	584(%rsp), %r15
	movq	592(%rsp), %r14
	movq	$0, 272(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 208(%rsp)
	leaq	208(%rsp), %rsi
	movl	$3, %edx
	movq	%rbp, %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB47_39
	movq	104(%rsp), %rax
	leaq	161280(%rax), %rbx
	leaq	568(%rsp), %rdi
	movl	$768, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	2080(%rsp), %rdi
	movl	$6, %esi
	movl	$64, %ecx
	movq	%rbx, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	testb	$1, %al
	je	.LBB47_39
	leaq	2224(%rsp), %rdi
	leaq	568(%rsp), %rdx
	movl	$5, %esi
	movl	$32, %ecx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	testb	$1, %al
	je	.LBB47_39
	movq	%r12, 48(%rsp)
	movq	%r15, 32(%rsp)
	movq	%r14, 88(%rsp)
	xorl	%r15d, %r15d
	xorl	%r12d, %r12d
	xorl	%r14d, %r14d
	xorl	%r13d, %r13d
	movq	%rbx, 56(%rsp)
	movq	40(%rsp), %rbx
.LBB47_29:
	movl	$64, %edx
	movl	$64, %r8d
	leaq	8(%rsp), %rbp
	movq	%rbp, %rdi
	movq	56(%rsp), %rsi
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	leaq	64(%rsp), %rdi
	leaq	(%rsp,%r15), %rsi
	addq	$568, %rsi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	64(%rsp), %r12
	xorq	72(%rsp), %r14
	xorq	80(%rsp), %r13
	addq	$24, %r15
	addq	$1536, %rbx
	cmpq	$600, %r15
	jne	.LBB47_29
	movq	%r12, 352(%rsp)
	movq	%r14, 360(%rsp)
	movq	%r13, 368(%rsp)
	movq	208(%rsp), %rbx
	movq	216(%rsp), %r14
	movq	224(%rsp), %r15
	movq	232(%rsp), %r12
	movq	240(%rsp), %r13
	movq	248(%rsp), %rbp
	movq	%rbx, 8(%rsp)
	movq	%r14, 16(%rsp)
	movq	%r15, 24(%rsp)
	leaq	400(%rsp), %rdi
	leaq	280(%rsp), %rsi
	leaq	8(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	280(%rsp), %rax
	xorq	%r12, %rax
	movq	288(%rsp), %rcx
	xorq	%r13, %rcx
	movq	296(%rsp), %rdx
	xorq	%rbp, %rdx
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, 24(%rsp)
	leaq	64(%rsp), %rdi
	leaq	8(%rsp), %rsi
	leaq	256(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	64(%rsp), %rax
	movq	72(%rsp), %rcx
	xorq	400(%rsp), %rax
	xorq	408(%rsp), %rcx
	movq	80(%rsp), %rdx
	xorq	416(%rsp), %rdx
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, 24(%rsp)
	leaq	376(%rsp), %rdi
	leaq	352(%rsp), %rsi
	leaq	8(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	48(%rsp), %rax
	cmpq	%rax, 376(%rsp)
	jne	.LBB47_39
	movq	32(%rsp), %rax
	cmpq	%rax, 384(%rsp)
	jne	.LBB47_39
	movq	88(%rsp), %rax
	cmpq	%rax, 392(%rsp)
	jne	.LBB47_39
	movq	%rbp, 136(%rsp)
	movq	%r13, 144(%rsp)
	movq	%r12, 152(%rsp)
	movq	%r15, 160(%rsp)
	movq	%r14, 168(%rsp)
	movq	%rbx, 176(%rsp)
	leaq	544(%rsp), %rdi
	movq	96(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	104(%rsp), %rax
	leaq	76800(%rax), %r13
	movl	$1600, %eax
	xorl	%esi, %esi
	leaq	8(%rsp), %r14
	movq	%r13, 128(%rsp)
.LBB47_34:
	movq	%rax, 48(%rsp)
	leaq	(%rsi,%rsi,2), %rax
	movq	568(%rsp,%rax,8), %r15
	movq	576(%rsp,%rax,8), %rcx
	movq	%rcx, 88(%rsp)
	movq	584(%rsp,%rax,8), %rcx
	movq	%rcx, 32(%rsp)
	imull	$205, %esi, %ecx
	movzwl	%cx, %ecx
	shrl	$10, %ecx
	leal	(%rcx,%rcx,4), %ecx
	movl	%esi, %edx
	subb	%cl, %dl
	movzbl	%dl, %ecx
	leaq	-1(%rcx), %rdx
	testb	%cl, %cl
	movl	$4, %edi
	cmoveq	%rdi, %rdx
	movq	%rsi, 40(%rsp)
	subq	%rcx, %rsi
	leaq	(%rdx,%rdx,2), %rdx
	leaq	(%rsp,%rdx,8), %rdx
	addq	$568, %rdx
	leaq	(%rsi,%rsi,2), %rsi
	movq	(%rdx,%rsi,8), %rbp
	movq	8(%rdx,%rsi,8), %r12
	movq	16(%rdx,%rsi,8), %rdx
	movq	%rdx, 96(%rsp)
	cmpb	$2, %cl
	leaq	640(%rsp,%rax,8), %rcx
	leaq	520(%rsp,%rax,8), %rdx
	cmovbq	%rcx, %rdx
	movq	%r14, %rdi
	leaq	544(%rsp), %rbx
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %r12
	movq	96(%rsp), %rcx
	xorq	24(%rsp), %rcx
	movq	%rbp, 64(%rsp)
	movq	%r12, 72(%rsp)
	movq	%rcx, 80(%rsp)
	movq	%r14, %rdi
	movq	%rbx, %rsi
	leaq	64(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %r15
	movq	88(%rsp), %r12
	xorq	16(%rsp), %r12
	movq	32(%rsp), %r14
	xorq	24(%rsp), %r14
	xorl	%ebp, %ebp
	movq	56(%rsp), %rbx
	.p2align	4
.LBB47_35:
	leaq	(%rbx,%rbp), %rdx
	movq	%r15, 8(%rsp)
	movq	%r12, 16(%rsp)
	movq	%r14, 24(%rsp)
	leaq	64(%rsp), %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	80(%rsp), %rax
	movq	%rax, 16(%r13,%rbp)
	movq	64(%rsp), %rax
	movq	72(%rsp), %rcx
	movq	%rcx, 8(%r13,%rbp)
	movq	%rax, (%r13,%rbp)
	addq	$24, %rbp
	cmpq	$1536, %rbp
	jne	.LBB47_35
	addq	$1536, %r13
	movq	40(%rsp), %rsi
	incq	%rsi
	movq	48(%rsp), %rax
	addq	$-64, %rax
	leaq	8(%rsp), %r14
	jne	.LBB47_34
	movq	104(%rsp), %rdx
	leaq	115200(%rdx), %rsi
	addq	$153600, %rdx
	movq	128(%rsp), %rdi
	movq	184(%rsp), %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose
	leaq	8(%rsp), %rdi
	leaq	544(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	256(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	152(%rsp), %rax
	xorq	8(%rsp), %rax
	movq	144(%rsp), %rcx
	xorq	16(%rsp), %rcx
	movq	136(%rsp), %rdx
	xorq	24(%rsp), %rdx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	%rdx, 80(%rsp)
	leaq	8(%rsp), %rdi
	leaq	64(%rsp), %rdx
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	176(%rsp), %rax
	xorq	8(%rsp), %rax
	movq	168(%rsp), %rcx
	xorq	16(%rsp), %rcx
	movq	160(%rsp), %rdx
	xorq	24(%rsp), %rdx
	movq	120(%rsp), %rbx
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movq	%rdx, 16(%rbx)
	leaq	2344(%rsp), %rsi
	movl	$392, %edx
	movq	200(%rsp), %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movq	$0, 416(%rbx)
	leaq	1360(%rsp), %rsi
	movq	192(%rsp), %rdi
	movq	112(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	testb	%al, %al
	je	.LBB47_39
	movb	$1, %bl
	jmp	.LBB47_40
.LBB47_39:
	xorl	%ebx, %ebx
.LBB47_40:
	movl	%ebx, %eax
	addq	$3864, %rsp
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
.Lfunc_end47:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer, .Lfunc_end47-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak:
.Lfunc_begin48:
	.cfi_startproc
	cmpq	%rsi, %rcx
	setne	%al
	cmpq	$4, %rsi
	setb	%sil
	orb	%al, %sil
	jne	.LBB48_1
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
	subq	$3576, %rsp
	.cfi_def_cfa_offset 3632
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r12
	movq	%r8, %r13
	movq	%rdi, %rbx
	movq	%rdx, 8(%rsp)
	movq	%rcx, (%rsp)
	movq	3632(%rsp), %rbp
	leaq	88(%rsp), %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	%rbp, %r15
	addq	$165888, %rbp
	movl	$164, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	cmpq	$63, %r12
	jbe	.LBB48_3
	leaq	64(%rsp), %rdi
	movl	$64, %edx
	movl	$64, %r8d
	movq	%rbp, %rsi
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	cmpq	$164, %r12
	jb	.LBB48_3
	movq	%r15, %r14
	leaq	167424(%r15), %rsi
	addq	$1536, %r13
	leaq	112(%rsp), %r12
	movl	$100, %edx
	movl	$100, %r8d
	movq	%r12, %rdi
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	movq	$0, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	leaq	16(%rsp), %rsi
	movl	$1, %edx
	movq	%rbx, %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	leaq	136(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, 136(%rsp)
	jne	.LBB48_3
	movq	160(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	144(%rsp), %rax
	movq	152(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	%rax, 40(%rsp)
	leaq	40(%rsp), %rax
	leaq	136(%rsp), %rdi
	leaq	16(%rsp), %rcx
	leaq	64(%rsp), %r9
	movq	8(%rsp), %rsi
	movq	(%rsp), %rdx
	movq	%rbp, %r8
	pushq	%r14
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpb	$0, 136(%rsp)
	je	.LBB48_3
	movq	%r12, %rbp
	leaq	144(%rsp), %rsi
	leaq	2432(%rsp), %r14
	movq	memcpy@GOTPCREL(%rip), %r13
	movl	$1144, %edx
	movq	%r14, %rdi
	callq	*%r13
	leaq	1288(%rsp), %rdi
	movl	$1144, %edx
	movq	%r14, %rsi
	callq	*%r13
	leaq	136(%rsp), %r12
	movl	$1144, %edx
	movq	%r12, %rdi
	movq	%r14, %rsi
	callq	*%r13
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	xorl	%edx, %edx
	movq	%r12, %rcx
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$1, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$2, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$3, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$4, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$5, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$6, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$7, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$8, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$9, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$10, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	leaq	136(%rsp), %rcx
	movl	$11, %edx
	movq	%rbx, %rdi
	movq	(%rsp), %rsi
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	testb	%al, %al
	je	.LBB48_3
	subq	$8, %rsp
	.cfi_adjust_cfa_offset 8
	leaq	1296(%rsp), %rcx
	leaq	144(%rsp), %r8
	leaq	48(%rsp), %r9
	movq	%rbx, %rdi
	movq	16(%rsp), %rsi
	movq	8(%rsp), %rdx
	pushq	3648(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	%r15
	.cfi_adjust_cfa_offset 8
	pushq	%rbp
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open
	addq	$32, %rsp
	.cfi_adjust_cfa_offset -32
	jmp	.LBB48_4
.LBB48_1:
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %rbp
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	xorl	%eax, %eax
	retq
.LBB48_3:
	.cfi_def_cfa_offset 3632
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	xorl	%eax, %eax
.LBB48_4:
	addq	$3576, %rsp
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
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
	retq
.Lfunc_end48:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak, .Lfunc_end48-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights:
.Lfunc_begin49:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$976, %rsp
	.cfi_def_cfa_offset 1024
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %r14
	movq	%rdi, %rbx
	leaq	400(%rsp), %r15
	xorl	%r12d, %r12d
	movq	memset@GOTPCREL(%rip), %r13
	movl	$576, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*%r13
	movl	$24, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	movq	$16, 8(%rsp)
	leaq	16(%rsp), %r14
	movl	$384, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*%r13
	leaq	416(%rsp), %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.7(%rip), %rcx
	jmp	.LBB49_1
	.p2align	4
.LBB49_6:
	leaq	(%r12,%r12,2), %r8
	incq	%r12
	movq	%rdx, (%r14,%r8,8)
	movq	%rsi, 8(%r14,%r8,8)
	movq	%rdi, 16(%r14,%r8,8)
	cmpq	$16, %r12
	je	.LBB49_7
.LBB49_1:
	movq	(%rcx,%r12,8), %r8
	movq	%rax, %r9
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%r10d, %r10d
	jmp	.LBB49_2
	.p2align	4
.LBB49_4:
	movq	-16(%r9), %r11
	movq	-8(%r9), %r15
	movq	(%r9), %r13
.LBB49_5:
	xorq	%r13, %rdi
	xorq	%r15, %rsi
	xorq	%r11, %rdx
	incq	%r10
	addq	$24, %r9
	cmpq	$24, %r10
	je	.LBB49_6
.LBB49_2:
	btq	%r10, %r8
	jb	.LBB49_4
	xorl	%r11d, %r11d
	xorl	%r15d, %r15d
	xorl	%r13d, %r13d
	jmp	.LBB49_5
.LBB49_7:
	leaq	8(%rsp), %rsi
	movl	$392, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	addq	$976, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end49:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights, .Lfunc_end49-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose:
.Lfunc_begin50:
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
	pushq	%rax
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbx
	movq	%rdx, %r14
	movq	%rsi, %rbp
	movq	%rdi, %r12
	xorl	%r13d, %r13d
	movq	%rsi, %r15
	.p2align	4
.LBB50_1:
	movq	%r13, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.8(%rip), %rcx
	movl	(%rcx,%r13,4), %ecx
	leaq	(%rax,%rax,2), %rax
	shll	$9, %eax
	addq	%r12, %rax
	xorl	%edx, %edx
	.p2align	4
.LBB50_2:
	movl	%ecx, %esi
	andl	$63, %esi
	leaq	(%rsi,%rsi,2), %rsi
	movq	16(%rax,%rsi,8), %rdi
	movq	%rdi, 16(%r15,%rdx)
	movq	(%rax,%rsi,8), %rdi
	movq	8(%rax,%rsi,8), %rsi
	movq	%rsi, 8(%r15,%rdx)
	movq	%rdi, (%r15,%rdx)
	leal	1(%rcx), %esi
	andl	$63, %esi
	leaq	(%rsi,%rsi,2), %rsi
	movq	(%rax,%rsi,8), %rdi
	movq	8(%rax,%rsi,8), %r8
	movq	%rdi, 24(%r15,%rdx)
	movq	%r8, 32(%r15,%rdx)
	movq	16(%rax,%rsi,8), %rsi
	movq	%rsi, 40(%r15,%rdx)
	addq	$48, %rdx
	addq	$2, %rcx
	cmpq	$1536, %rdx
	jne	.LBB50_2
	incq	%r13
	addq	$1536, %r15
	cmpq	$25, %r13
	jne	.LBB50_1
	xorl	%eax, %eax
	.p2align	4
.LBB50_5:
	movq	7680(%rbp,%rax), %rcx
	movq	7688(%rbp,%rax), %rdx
	movq	7696(%rbp,%rax), %rsi
	xorq	(%rbp,%rax), %rcx
	xorq	8(%rbp,%rax), %rdx
	xorq	16(%rbp,%rax), %rsi
	xorq	15360(%rbp,%rax), %rcx
	xorq	15368(%rbp,%rax), %rdx
	xorq	15376(%rbp,%rax), %rsi
	xorq	23040(%rbp,%rax), %rcx
	xorq	23048(%rbp,%rax), %rdx
	xorq	23056(%rbp,%rax), %rsi
	xorq	30720(%rbp,%rax), %rcx
	xorq	30728(%rbp,%rax), %rdx
	xorq	30736(%rbp,%rax), %rsi
	movq	%rcx, (%r14,%rax)
	movq	%rdx, 8(%r14,%rax)
	movq	%rsi, 16(%r14,%rax)
	addq	$24, %rax
	cmpq	$1536, %rax
	jne	.LBB50_5
	xorl	%eax, %eax
	.p2align	4
.LBB50_7:
	movq	9216(%rbp,%rax), %rcx
	movq	9224(%rbp,%rax), %rdx
	movq	9232(%rbp,%rax), %rsi
	xorq	1536(%rbp,%rax), %rcx
	xorq	1544(%rbp,%rax), %rdx
	xorq	1552(%rbp,%rax), %rsi
	xorq	16896(%rbp,%rax), %rcx
	xorq	16904(%rbp,%rax), %rdx
	xorq	16912(%rbp,%rax), %rsi
	xorq	24576(%rbp,%rax), %rcx
	xorq	24584(%rbp,%rax), %rdx
	xorq	24592(%rbp,%rax), %rsi
	xorq	32256(%rbp,%rax), %rcx
	xorq	32264(%rbp,%rax), %rdx
	xorq	32272(%rbp,%rax), %rsi
	movq	%rcx, 1536(%r14,%rax)
	movq	%rdx, 1544(%r14,%rax)
	movq	%rsi, 1552(%r14,%rax)
	addq	$24, %rax
	cmpq	$1536, %rax
	jne	.LBB50_7
	xorl	%eax, %eax
	.p2align	4
.LBB50_9:
	movq	10752(%rbp,%rax), %rcx
	movq	10760(%rbp,%rax), %rdx
	movq	10768(%rbp,%rax), %rsi
	xorq	3072(%rbp,%rax), %rcx
	xorq	3080(%rbp,%rax), %rdx
	xorq	3088(%rbp,%rax), %rsi
	xorq	18432(%rbp,%rax), %rcx
	xorq	18440(%rbp,%rax), %rdx
	xorq	18448(%rbp,%rax), %rsi
	xorq	26112(%rbp,%rax), %rcx
	xorq	26120(%rbp,%rax), %rdx
	xorq	26128(%rbp,%rax), %rsi
	xorq	33792(%rbp,%rax), %rcx
	xorq	33800(%rbp,%rax), %rdx
	xorq	33808(%rbp,%rax), %rsi
	movq	%rcx, 3072(%r14,%rax)
	movq	%rdx, 3080(%r14,%rax)
	movq	%rsi, 3088(%r14,%rax)
	addq	$24, %rax
	cmpq	$1536, %rax
	jne	.LBB50_9
	xorl	%eax, %eax
	.p2align	4
.LBB50_11:
	movq	12288(%rbp,%rax), %rcx
	movq	12296(%rbp,%rax), %rdx
	movq	12304(%rbp,%rax), %rsi
	xorq	4608(%rbp,%rax), %rcx
	xorq	4616(%rbp,%rax), %rdx
	xorq	4624(%rbp,%rax), %rsi
	xorq	19968(%rbp,%rax), %rcx
	xorq	19976(%rbp,%rax), %rdx
	xorq	19984(%rbp,%rax), %rsi
	xorq	27648(%rbp,%rax), %rcx
	xorq	27656(%rbp,%rax), %rdx
	xorq	27664(%rbp,%rax), %rsi
	xorq	35328(%rbp,%rax), %rcx
	xorq	35336(%rbp,%rax), %rdx
	xorq	35344(%rbp,%rax), %rsi
	movq	%rcx, 4608(%r14,%rax)
	movq	%rdx, 4616(%r14,%rax)
	movq	%rsi, 4624(%r14,%rax)
	addq	$24, %rax
	cmpq	$1536, %rax
	jne	.LBB50_11
	xorl	%eax, %eax
	.p2align	4
.LBB50_13:
	movq	13824(%rbp,%rax), %rcx
	movq	13832(%rbp,%rax), %rdx
	movq	13840(%rbp,%rax), %rsi
	xorq	6144(%rbp,%rax), %rcx
	xorq	6152(%rbp,%rax), %rdx
	xorq	6160(%rbp,%rax), %rsi
	xorq	21504(%rbp,%rax), %rcx
	xorq	21512(%rbp,%rax), %rdx
	xorq	21520(%rbp,%rax), %rsi
	xorq	29184(%rbp,%rax), %rcx
	xorq	29192(%rbp,%rax), %rdx
	xorq	29200(%rbp,%rax), %rsi
	xorq	36864(%rbp,%rax), %rcx
	xorq	36872(%rbp,%rax), %rdx
	xorq	36880(%rbp,%rax), %rsi
	movq	%rcx, 6144(%r14,%rax)
	movq	%rdx, 6152(%r14,%rax)
	movq	%rsi, 6160(%r14,%rax)
	addq	$24, %rax
	cmpq	$1536, %rax
	jne	.LBB50_13
	xorl	%ecx, %ecx
	movabsq	$-3689348814741910323, %rsi
	movl	$6144, %edi
	.p2align	4
.LBB50_16:
	movq	%rcx, %rax
	mulq	%rsi
	shrq	$2, %rdx
	leaq	(%rdx,%rdx,4), %rax
	movq	%rcx, %rdx
	subq	%rax, %rdx
	negq	%rax
	addq	%rcx, %rax
	incq	%rax
	movl	%eax, %r8d
	shll	$6, %r8d
	cmpq	$5, %rax
	movl	$0, %eax
	cmovneq	%r8, %rax
	leaq	(%rax,%rax,2), %r8
	leaq	(%rdx,%rdx,2), %rax
	shlq	$9, %rax
	addq	$-1536, %rax
	testq	%rdx, %rdx
	cmoveq	%rdi, %rax
	leaq	(%r14,%r8,8), %rdx
	addq	%r14, %rax
	movl	$16, %r8d
	movl	$1, %r9d
	.p2align	4
.LBB50_17:
	movq	(%rdx,%r8), %r10
	xorq	(%rbp,%r8), %r10
	movl	%r9d, %r11d
	andl	$63, %r11d
	leaq	(%r11,%r11,2), %r11
	xorq	16(%rax,%r11,8), %r10
	movq	-16(%rdx,%r8), %r15
	movq	-8(%rdx,%r8), %r12
	xorq	-8(%rbp,%r8), %r12
	xorq	8(%rax,%r11,8), %r12
	xorq	-16(%rbp,%r8), %r15
	xorq	(%rax,%r11,8), %r15
	movq	%r15, -16(%rbx,%r8)
	movq	%r12, -8(%rbx,%r8)
	movq	%r10, (%rbx,%r8)
	addq	$24, %r8
	incq	%r9
	cmpq	$1552, %r8
	jne	.LBB50_17
	incq	%rcx
	addq	$1536, %rbx
	addq	$1536, %rbp
	cmpq	$25, %rcx
	jne	.LBB50_16
	addq	$8, %rsp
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
.Lfunc_end50:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose, .Lfunc_end50-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi:
.Lfunc_begin51:
	.cfi_startproc
	imull	$205, %edi, %eax
	movzwl	%ax, %esi
	shrl	$10, %esi
	movl	%esi, %eax
	shll	$3, %eax
	movq	%rsi, %rcx
	subq	%rax, %rcx
	leaq	(%rcx,%rdi,2), %rcx
	movabsq	$-3689348814741910323, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	shrq	$2, %rdx
	leaq	(%rdx,%rdx,4), %rax
	subq	%rax, %rcx
	leaq	(%rcx,%rcx,4), %rax
	addq	%rsi, %rax
	retq
.Lfunc_end51:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi, .Lfunc_end51-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d,@function
_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d:
.Lfunc_begin52:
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
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rcx
	movabsq	$2729787239607243065, %r14
	xorl	%r8d, %r8d
	testq	%rsi, %rsi
	je	.LBB52_1
	.p2align	4
.LBB52_7:
	movq	%r8, %rax
	mulq	%r14
	movq	%r8, %rax
	subq	%rdx, %rax
	shrq	%rax
	addq	%rdx, %rax
	shrq	$7, %rax
	imulq	$-1784, %rax, %rax
	addq	%rdi, %rax
	cmpq	%rcx, (%rax,%r8,8)
	jae	.LBB52_11
	incq	%r8
	cmpq	%r8, %rsi
	jne	.LBB52_7
	movq	%rsi, %r8
	jmp	.LBB52_10
.LBB52_11:
	je	.LBB52_12
.LBB52_1:
	cmpq	$222, %rsi
	movl	$222, %r10d
	cmovbq	%rsi, %r10
	cmpq	%r8, %r10
	jbe	.LBB52_10
	movl	%r10d, %eax
	subl	%r8d, %eax
	leaq	1(%r8), %r11
	movq	%r10, %r9
	testb	$1, %al
	je	.LBB52_4
	leaq	-1(%r10), %r9
	movq	%r9, %rax
	mulq	%r14
	movq	%r9, %rax
	subq	%rdx, %rax
	shrq	%rax
	addq	%rdx, %rax
	shrq	$7, %rax
	imull	$223, %eax, %eax
	movl	%r9d, %edx
	subl	%eax, %edx
	movq	(%rdi,%rdx,8), %rax
	movq	%rax, (%rdi,%r10,8)
.LBB52_4:
	cmpq	%r11, %r10
	je	.LBB52_10
	leaq	-2(%r9), %r10
	leaq	(%rdi,%r9,8), %r13
	addq	$-8, %r13
	leaq	-1(%r9), %r11
	xorl	%ebp, %ebp
	movq	%r9, %rbx
	.p2align	4
.LBB52_6:
	movq	%r10, %rax
	mulq	%r14
	movq	%r10, %rax
	subq	%rdx, %rax
	shrq	%rax
	addq	%rdx, %rax
	shrq	$7, %rax
	imulq	$-1784, %rax, %r15
	leaq	(%rdi,%r9,8), %rax
	addq	$-16, %rax
	addq	%rax, %r15
	movq	%rbx, %rax
	mulq	%r14
	movq	%rbx, %rax
	subq	%rdx, %rax
	shrq	%rax
	addq	%rdx, %rax
	shrq	$7, %rax
	imulq	$-1784, %rax, %r12
	leaq	(%rdi,%r9,8), %rax
	addq	%rax, %r12
	movq	%r11, %rax
	mulq	%r14
	movq	%r11, %rax
	subq	%rdx, %rax
	shrq	%rax
	addq	%rdx, %rax
	shrq	$7, %rax
	imulq	$-1784, %rax, %rax
	addq	%r13, %rax
	movq	(%rax,%rbp,8), %rdx
	movq	%rdx, (%r12,%rbp,8)
	addq	$-2, %rbx
	movq	(%r15,%rbp,8), %rdx
	movq	%rdx, (%rax,%rbp,8)
	leaq	(%r9,%rbp), %rax
	addq	$-2, %rax
	addq	$-2, %rbp
	addq	$-2, %r10
	addq	$-2, %r11
	cmpq	%r8, %rax
	ja	.LBB52_6
.LBB52_10:
	movq	%r8, %rax
	mulq	%r14
	movq	%r8, %rax
	subq	%rdx, %rax
	shrq	%rax
	addq	%rdx, %rax
	shrq	$7, %rax
	imull	$223, %eax, %eax
	subl	%eax, %r8d
	movq	%rcx, (%rdi,%r8,8)
	incq	%rsi
.LBB52_12:
	movq	%rsi, %rax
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
.Lfunc_end52:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d, .Lfunc_end52-_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch:
.Lfunc_begin53:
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
	subq	$408, %rsp
	.cfi_def_cfa_offset 464
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r13
	leaq	24(%rsp), %r15
	movq	memset@GOTPCREL(%rip), %rbp
	movl	$192, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*%rbp
	leaq	216(%rsp), %r12
	movl	$192, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*%rbp
	movl	$8, %edx
	movq	%r13, %rdi
	movq	%r15, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	movl	$8, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	leaq	24(%rbx), %rdx
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients
	movq	%rsp, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	movq	%r12, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target
	movq	16(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	addq	$408, %rsp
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
.Lfunc_end53:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch, .Lfunc_end53-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target:
.Lfunc_begin54:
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
	subq	$1656, %rsp
	.cfi_def_cfa_offset 1712
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbx
	movq	%rdx, %rbp
	movq	%rsi, %r15
	movq	%rdi, 112(%rsp)
	xorl	%r14d, %r14d
	leaq	80(%rsp), %r12
	movq	%rsp, %r13
	.p2align	4
.LBB54_1:
	movq	16(%r15,%r14), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15,%r14), %rax
	movq	8(%r15,%r14), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movq	%r12, %rdi
	movq	%r13, %rsi
	movq	%rbx, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi
	movq	80(%rsp), %rax
	movq	88(%rsp), %rcx
	movq	%rax, 120(%rsp,%r14)
	movq	%rcx, 128(%rsp,%r14)
	movq	96(%rsp), %rax
	movq	%rax, 136(%rsp,%r14)
	addq	$24, %r14
	cmpq	$1536, %r14
	jne	.LBB54_1
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$2, 24(%rsp)
	movq	%rsp, %rdi
	leaq	24(%rsp), %r15
	movl	$8, %esi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	leaq	168(%rbp), %rbx
	movq	%rsp, %r13
	leaq	120(%rsp), %rsi
	movl	$64, %edx
	movq	%r13, %rdi
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	leaq	80(%rsp), %r14
	movl	$56, %esi
	movq	%r14, %rdi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	48(%rsp), %r12
	movq	56(%rsp), %rbx
	movq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	leaq	144(%rbp), %rax
	movq	%rax, 72(%rsp)
	movl	$64, %edx
	movq	%r13, %rdi
	leaq	120(%rsp), %rsi
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movl	$48, %esi
	leaq	80(%rsp), %r15
	movq	%r15, %rdi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	movq	72(%rsp), %rsi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	leaq	24(%rsp), %r15
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	movl	$64, %edx
	movq	%r13, %rdi
	leaq	120(%rsp), %rsi
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movl	$40, %esi
	leaq	80(%rsp), %r15
	movq	%r15, %rdi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	leaq	120(%rbp), %rsi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	leaq	24(%rsp), %r13
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	leaq	96(%rbp), %rax
	movq	%rax, 72(%rsp)
	movq	%rbp, %r15
	movl	$64, %edx
	movq	%rsp, %rbp
	movq	%rbp, %rdi
	leaq	120(%rsp), %rsi
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movl	$32, %esi
	leaq	80(%rsp), %r13
	movq	%r13, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	movq	72(%rsp), %rsi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	leaq	24(%rsp), %r13
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	leaq	72(%r15), %rax
	movq	%rax, 72(%rsp)
	movq	%r15, %rbp
	movl	$64, %edx
	movq	%rsp, %r15
	movq	%r15, %rdi
	leaq	120(%rsp), %rsi
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movl	$24, %esi
	leaq	80(%rsp), %r13
	movq	%r13, %rdi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	movq	72(%rsp), %rsi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	leaq	24(%rsp), %r15
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	movq	%rbp, 104(%rsp)
	movl	$64, %edx
	movq	%rsp, %r13
	movq	%r13, %rdi
	leaq	120(%rsp), %rsi
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movl	$16, %esi
	leaq	80(%rsp), %r15
	movq	%r15, %rdi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	leaq	48(%rbp), %rsi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	leaq	24(%rsp), %r15
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	leaq	24(%rbp), %rax
	movq	%rax, 72(%rsp)
	movl	$64, %edx
	movq	%r13, %rdi
	leaq	120(%rsp), %rsi
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movl	$8, %esi
	leaq	80(%rsp), %rbp
	movq	%rbp, %rdi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	movq	72(%rsp), %rsi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movl	$8, %esi
	movq	%rsp, %rdi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	16(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	movq	%rax, 24(%rsp)
	movl	$64, %edx
	movq	%r13, %rdi
	leaq	120(%rsp), %rsi
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movq	%rbp, %rdi
	xorl	%esi, %esi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	leaq	48(%rsp), %rdi
	movq	104(%rsp), %rsi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	48(%rsp), %r12
	xorq	56(%rsp), %rbx
	xorq	64(%rsp), %r14
	movq	112(%rsp), %rax
	movq	%rbx, 8(%rax)
	movq	%r14, 16(%rax)
	movq	%r12, (%rax)
	addq	$1656, %rsp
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
.Lfunc_end54:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target, .Lfunc_end54-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients:
.Lfunc_begin55:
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
	subq	$248, %rsp
	.cfi_def_cfa_offset 304
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rdi, 48(%rsp)
	leaq	56(%rsp), %rdi
	movl	$192, %edx
	callq	*memcpy@GOTPCREL(%rip)
	xorl	%r12d, %r12d
	movq	%rsp, %rbp
	.p2align	4
.LBB55_1:
	movq	48(%rsp), %rax
	leaq	(%rax,%r12), %r14
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	56(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 16(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 8(%rbx,%r12,8)
	movq	%rax, (%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	80(%rsp), %r13
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 40(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 32(%rbx,%r12,8)
	movq	%rax, 24(%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	104(%rsp), %r15
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 64(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 56(%rbx,%r12,8)
	movq	%rax, 48(%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	128(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 88(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 80(%rbx,%r12,8)
	movq	%rax, 72(%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	152(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 112(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 104(%rbx,%r12,8)
	movq	%rax, 96(%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	176(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 136(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 128(%rbx,%r12,8)
	movq	%rax, 120(%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	200(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 160(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 152(%rbx,%r12,8)
	movq	%rax, 144(%rbx,%r12,8)
	movq	%rbp, %rdi
	movq	%r14, %rsi
	leaq	224(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %rax
	movq	%rax, 184(%rbx,%r12,8)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 176(%rbx,%r12,8)
	movq	%rax, 168(%rbx,%r12,8)
	movq	72(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	56(%rsp), %rax
	movq	64(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	leaq	24(%rsp), %r14
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rax, 56(%rsp)
	movq	%rcx, 64(%rsp)
	movq	40(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	16(%r13), %rax
	movq	%rax, 16(%rsp)
	movq	(%r13), %rax
	movq	8(%r13), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r13)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r13)
	movq	%rax, (%r13)
	movq	16(%r15), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	leaq	128(%rsp), %r15
	movq	16(%r15), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	leaq	152(%rsp), %r15
	movq	16(%r15), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	leaq	176(%rsp), %r15
	movq	16(%r15), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	leaq	200(%rsp), %r15
	movq	16(%r15), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	leaq	224(%rsp), %r15
	movq	16(%r15), %rax
	movq	%rax, 16(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	movl	$8, %esi
	movq	%r14, %rdi
	movq	%rbp, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	movq	40(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	addq	$24, %r12
	cmpq	$192, %r12
	jne	.LBB55_1
	addq	$248, %rsp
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
.Lfunc_end55:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients, .Lfunc_end55-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi:
.Lfunc_begin56:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rsi, %r14
	movq	%rdi, 32(%rsp)
	leaq	8(%rsp), %r13
	movq	%r13, %rdi
	movq	%rdx, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	8(%rsp), %rbp
	movq	16(%rsp), %rbx
	movq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	leaq	8(%rsp), %rsi
	movq	%r14, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	24(%r15), %rsi
	movq	%r13, %rdi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	48(%r15), %rsi
	movq	%r13, %rdi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	72(%r15), %rsi
	movq	%r13, %rdi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	96(%r15), %rsi
	movq	%r13, %rdi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	120(%r15), %rsi
	movq	%r13, %rdi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	144(%r15), %rsi
	movq	%r13, %rdi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	addq	$168, %r15
	movq	%r13, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %rbp
	xorq	16(%rsp), %rbx
	xorq	24(%rsp), %r12
	movq	16(%r14), %rax
	movq	%rax, 24(%rsp)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r14, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	movq	32(%rsp), %rax
	movq	%rbx, 8(%rax)
	movq	%r12, 16(%rax)
	movq	%rbp, (%rax)
	addq	$40, %rsp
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
.Lfunc_end56:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi, .Lfunc_end56-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus10block_form,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form:
.Lfunc_begin57:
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
	movq	%r8, %rbx
	movq	%rdx, 48(%rsp)
	movq	%rsi, %r15
	movq	16(%rcx), %rax
	movq	%rax, 26(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 18(%rsp)
	movq	%rax, 10(%rsp)
	movw	$0, 8(%r8)
	movl	$0, 10(%r8)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rax, 14(%r8)
	movq	%rcx, 22(%r8)
	movq	24(%rsp), %rax
	movq	%rax, 30(%r8)
	movzwl	32(%rsp), %eax
	movw	%ax, 38(%r8)
	movq	$1, (%r8)
	cmpq	$148, %rdi
	ja	.LBB57_1
	shlq	$4, %rdi
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.10(%rip), %rax
	movq	(%rdi,%rax), %rbp
	movq	8(%rdi,%rax), %r14
	addq	%rbp, %r14
	jmp	.LBB57_3
.LBB57_1:
	xorl	%r14d, %r14d
	xorl	%ebp, %ebp
.LBB57_3:
	xorl	%r13d, %r13d
	movq	%r14, 40(%rsp)
	subq	%rbp, %r14
	cmovbq	%r13, %r14
	jmp	.LBB57_4
	.p2align	4
.LBB57_7:
	movq	16(%r15), %rcx
	movq	%rcx, 24(%rsp)
	movq	(%r15), %rcx
	movq	8(%r15), %rsi
	movq	%rsi, 16(%rsp)
	movq	%rcx, 8(%rsp)
.LBB57_8:
	movq	%rbx, %rdi
	movq	%rax, %rsi
	leaq	8(%rsp), %rcx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled
	addq	$24, %r15
	incq	%r13
	testb	%al, %al
	je	.LBB57_9
.LBB57_4:
	movq	%rbp, %r12
	addq	%r13, %r12
	cmpq	%r13, %r14
	je	.LBB57_9
	movq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms
	cmpq	48(%rsp), %r13
	jb	.LBB57_7
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	jmp	.LBB57_8
.LBB57_9:
	cmpq	40(%rsp), %r12
	setae	%al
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
.Lfunc_end57:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form, .Lfunc_end57-_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout:
.Lfunc_begin58:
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
	subq	$1816, %rsp
	.cfi_def_cfa_offset 1872
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r12
	movq	%r8, %rbp
	movq	%rcx, %r13
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %rbx
	leaq	920(%rsp), %rdi
	movl	$448, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	testq	%r14, %r14
	je	.LBB58_5
	movq	(%r15), %rax
	movq	%rax, 920(%rsp)
	cmpq	$1, %r14
	je	.LBB58_5
	movq	8(%r15), %rax
	movq	%rax, 928(%rsp)
	cmpq	$2, %r14
	je	.LBB58_5
	movq	16(%r15), %rax
	movq	%rax, 936(%rsp)
	cmpq	$3, %r14
	je	.LBB58_5
	movq	24(%r15), %rax
	movq	%rax, 944(%rsp)
.LBB58_5:
	leaq	(%r14,%rbp), %r15
	leaq	(%rsp,%r14,8), %rax
	addq	$920, %rax
	movl	%ebp, %edx
	andl	$62, %edx
	leaq	16(%r13), %rsi
	xorl	%ecx, %ecx
	jmp	.LBB58_8
	.p2align	4
.LBB58_6:
	movq	32(%r12,%rdi,8), %rdi
.LBB58_7:
	movq	%rdi, 8(%rax,%rcx,8)
	addq	$2, %rcx
	addq	$32, %rsi
	cmpq	%rcx, %rdx
	je	.LBB58_12
.LBB58_8:
	movq	-16(%rsi), %rdi
	cmpq	$5, %rdi
	ja	.LBB58_10
	movq	32(%r12,%rdi,8), %rdi
	movq	%rdi, (%rax,%rcx,8)
	movq	(%rsi), %rdi
	cmpq	$5, %rdi
	jbe	.LBB58_6
	jmp	.LBB58_11
	.p2align	4
.LBB58_10:
	xorl	%edi, %edi
	movq	%rdi, (%rax,%rcx,8)
	movq	(%rsi), %rdi
	cmpq	$5, %rdi
	jbe	.LBB58_6
.LBB58_11:
	xorl	%edi, %edi
	jmp	.LBB58_7
.LBB58_12:
	testb	$1, %bpl
	je	.LBB58_17
	movq	%rcx, %rdx
	shlq	$4, %rdx
	movq	(%r13,%rdx), %rdx
	cmpq	$5, %rdx
	ja	.LBB58_15
	movq	32(%r12,%rdx,8), %rdx
	jmp	.LBB58_16
.LBB58_15:
	xorl	%edx, %edx
.LBB58_16:
	movq	%rdx, (%rax,%rcx,8)
.LBB58_17:
	leaq	1368(%rsp), %r12
	movl	$448, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	920(%rsp), %rdi
	movl	$56, %ecx
	movq	%r15, %rsi
	movq	%r12, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets
	cmpq	$1, %rax
	jne	.LBB58_26
	movq	%rdx, (%rsp)
	movq	$0, 8(%rsp)
	leaq	16(%rsp), %rax
	movq	$0, 16(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 48(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 912(%rsp)
	xorl	%ecx, %ecx
	movq	8(%rsp), %rdx
	jmp	.LBB58_20
	.p2align	4
.LBB58_19:
	incq	%rcx
	cmpq	%rcx, %r15
	je	.LBB58_27
.LBB58_20:
	movq	920(%rsp,%rcx,8), %rdi
	movq	1368(%rsp,%rcx,8), %rsi
	cmpq	%r14, %rcx
	jae	.LBB58_23
	cmpq	$4, %rdx
	jae	.LBB58_26
	movq	%rdx, %r8
	shlq	$4, %r8
	movq	%rdi, (%rax,%r8)
	movq	%rsi, 8(%rax,%r8)
	incq	%rdx
	jmp	.LBB58_19
	.p2align	4
.LBB58_23:
	movq	80(%rsp), %r8
	cmpq	$52, %r8
	jae	.LBB58_26
	movq	%r8, %r9
	shlq	$4, %r9
	movq	%rdi, 72(%rax,%r9)
	movq	%rsi, 80(%rax,%r9)
	incq	%r8
	movq	%r8, 80(%rsp)
	jmp	.LBB58_19
.LBB58_26:
	movq	$0, (%rbx)
	jmp	.LBB58_28
.LBB58_27:
	movq	%rdx, 8(%rsp)
	leaq	8(%rbx), %rdi
	movq	%rsp, %rsi
	movl	$920, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	$1, (%rbx)
.LBB58_28:
	addq	$1816, %rsp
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
.Lfunc_end58:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout, .Lfunc_end58-_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus11input_limbs,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus11input_limbs,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus11input_limbs:
.Lfunc_begin59:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	subq	$56, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %r14
	movq	%rdi, %rbx
	movq	(%rsi), %rax
	movq	8(%rsi), %r15
	movq	16(%rsi), %rcx
	movq	24(%rsi), %r12
	movq	%rax, 8(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 24(%rsp)
	movq	%rcx, 32(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 48(%rsp)
	leaq	8(%rsp), %rdx
	movl	$2, %esi
	movl	$2, %ecx
	movl	$1, %r9d
	movq	%r14, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	movq	%r15, 8(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 24(%rsp)
	movq	%r12, 32(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 48(%rsp)
	leaq	24(%rbx), %rdi
	leaq	8(%rsp), %rdx
	movl	$2, %esi
	movl	$2, %ecx
	movl	$1, %r9d
	movq	%r14, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	movq	$0, 64(%rbx)
	movq	$0, 56(%rbx)
	movq	$0, 48(%rbx)
	addq	$56, %rsp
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
.Lfunc_end59:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus11input_limbs, .Lfunc_end59-_RNvNtCsemcRClSg8DH_9native_vm3bus11input_limbs
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints:
.Lfunc_begin60:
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
	subq	$456, %rsp
	.cfi_def_cfa_offset 512
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r12
	movq	%r8, %r15
	movq	%rcx, %rbp
	movq	%rdx, %r13
	movq	%rsi, %r14
	movq	%rdi, %rbx
	movq	528(%rsp), %rax
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$1, 24(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 48(%rsp)
	movq	%rdx, 56(%rsp)
	movq	16(%rax), %rax
	movq	%rax, 64(%rsp)
	movq	$1, 72(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 88(%rsp)
	leaq	24(%rsp), %rcx
	movl	$3, %edx
	movl	$3, %r8d
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	movq	40(%r13), %rax
	movq	%rax, 280(%rsp)
	movq	24(%r13), %rax
	movq	32(%r13), %rcx
	movq	%rcx, 272(%rsp)
	movq	%rax, 264(%rsp)
	movq	48(%r13), %rax
	movq	56(%r13), %rcx
	movq	%rax, 288(%rsp)
	movq	%rcx, 296(%rsp)
	movq	64(%r13), %rax
	movq	%rax, 304(%rsp)
	movq	$2, 168(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 184(%rsp)
	movq	16(%rbp), %rax
	movq	%rax, 208(%rsp)
	movq	(%rbp), %rax
	movq	8(%rbp), %rcx
	movq	%rcx, 200(%rsp)
	movq	%rax, 192(%rsp)
	movq	536(%rsp), %rcx
	movq	16(%rcx), %rax
	movq	%rax, 232(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 224(%rsp)
	movq	%rax, 216(%rsp)
	movq	16(%r13), %rax
	movq	%rax, 256(%rsp)
	movq	(%r13), %rax
	movq	8(%r13), %rcx
	movq	%rcx, 248(%rsp)
	movq	%rax, 240(%rsp)
	leaq	24(%rbx), %rdi
	leaq	168(%rsp), %rcx
	movl	$6, %edx
	movl	$6, %r8d
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	movq	40(%r15), %rax
	movq	%rax, 424(%rsp)
	movq	24(%r15), %rax
	movq	32(%r15), %rcx
	movq	%rcx, 416(%rsp)
	movq	%rax, 408(%rsp)
	movq	48(%r15), %rax
	movq	56(%r15), %rcx
	movq	%rax, 432(%rsp)
	movq	%rcx, 440(%rsp)
	movq	64(%r15), %rax
	movq	%rax, 448(%rsp)
	movq	$2, 312(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 328(%rsp)
	movq	16(%r12), %rax
	movq	%rax, 352(%rsp)
	movq	(%r12), %rax
	movq	8(%r12), %rcx
	movq	%rcx, 344(%rsp)
	movq	%rax, 336(%rsp)
	movq	544(%rsp), %rcx
	movq	16(%rcx), %rax
	movq	%rax, 376(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 368(%rsp)
	movq	%rax, 360(%rsp)
	movq	16(%r15), %rax
	movq	%rax, 400(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 392(%rsp)
	movq	%rax, 384(%rsp)
	leaq	48(%rbx), %rdi
	leaq	312(%rsp), %rcx
	movl	$6, %edx
	movl	$6, %r8d
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	movq	$4, 96(%rsp)
	movq	512(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 120(%rsp)
	movq	%rcx, 128(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 136(%rsp)
	movq	552(%rsp), %rdx
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rax, 144(%rsp)
	movq	%rcx, 152(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 160(%rsp)
	movq	%rsp, %rdi
	leaq	96(%rsp), %rcx
	movl	$3, %edx
	movl	$3, %r8d
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	520(%rsp), %rsi
	xorq	(%rsi), %rax
	xorq	8(%rsi), %rcx
	movq	16(%rsp), %rdx
	xorq	16(%rsi), %rdx
	movq	%rax, 72(%rbx)
	movq	%rcx, 80(%rbx)
	movq	%rdx, 88(%rbx)
	addq	$456, %rsp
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
.Lfunc_end60:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints, .Lfunc_end60-_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side:
.Lfunc_begin61:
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
	subq	$232, %rsp
	.cfi_def_cfa_offset 288
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 56(%rsp)
	movq	%r8, 144(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, 72(%rsp)
	movq	%rsi, 136(%rsp)
	movq	%rdi, 128(%rsp)
	movq	344(%rsp), %r11
	movq	296(%rsp), %rcx
	movq	8(%rcx), %rdx
	xorl	%eax, %eax
	cmpq	$5, %rdx
	cmovaeq	%rax, %rdx
	leaq	16(%rcx), %r15
	movl	$8, %edi
	cmovaeq	%rdi, %r15
	movq	312(%rsp), %rsi
	cmpq	%rdx, %rsi
	movq	%rdx, 64(%rsp)
	cmovaeq	%rdx, %rsi
	movl	$0, %edx
	movl	$0, %ecx
	movq	%rsi, 8(%rsp)
	testq	%rsi, %rsi
	je	.LBB61_3
	movq	304(%rsp), %r14
	movq	336(%rsp), %rax
	movq	(%rax), %rcx
	movq	%rcx, 96(%rsp)
	movq	8(%rax), %rcx
	movq	%rcx, 88(%rsp)
	movq	16(%rax), %rax
	movq	%rax, 80(%rsp)
	addq	$16, %r14
	shlq	$4, 8(%rsp)
	xorl	%r13d, %r13d
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	xorl	%eax, %eax
	.p2align	4
.LBB61_2:
	movq	%rdx, 104(%rsp)
	movq	%rcx, 112(%rsp)
	movq	%rax, 120(%rsp)
	movq	(%r15,%r13), %rcx
	movq	8(%r15,%r13), %rdx
	movq	-16(%r14), %r12
	xorq	96(%rsp), %r12
	movq	-8(%r14), %rbx
	xorq	88(%rsp), %rbx
	movq	(%r14), %rbp
	xorq	80(%rsp), %rbp
	movq	352(%rsp), %rsi
	subq	%rcx, %rsi
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%r11,%rax,8), %rax
	cmovbq	%rdi, %rax
	movl	$0, %edi
	cmovbq	%rdi, %rsi
	shrq	%cl, %rdx
	cmpq	$64, %rcx
	cmovaeq	%rdi, %rdx
	leaq	184(%rsp), %rdi
	movq	%rax, %rcx
	movq	%rsi, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	movq	%r12, 24(%rsp)
	movq	%rbx, 32(%rsp)
	movq	%rbp, 40(%rsp)
	leaq	160(%rsp), %rdi
	leaq	184(%rsp), %rsi
	leaq	24(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	104(%rsp), %rdx
	movq	112(%rsp), %rcx
	movq	344(%rsp), %r11
	movl	$8, %edi
	movq	120(%rsp), %rax
	xorq	160(%rsp), %rax
	xorq	168(%rsp), %rdx
	xorq	176(%rsp), %rcx
	addq	$24, %r14
	addq	$16, %r13
	cmpq	%r13, 8(%rsp)
	jne	.LBB61_2
.LBB61_3:
	movq	%rdx, 104(%rsp)
	movq	64(%rsp), %r14
	testq	%r14, %r14
	movq	%rax, 120(%rsp)
	movq	%rcx, 112(%rsp)
	je	.LBB61_4
	shlq	$4, %r14
	addq	%r15, %r14
	movl	$1, %r13d
	xorl	%r12d, %r12d
	xorl	%ebx, %ebx
	xorl	%ebp, %ebp
	.p2align	4
.LBB61_6:
	movq	(%r15), %rcx
	movq	8(%r15), %rdx
	movq	352(%rsp), %rsi
	subq	%rcx, %rsi
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%r11,%rax,8), %rax
	movl	$8, %edi
	cmovbq	%rdi, %rax
	cmovbq	%r12, %rsi
	shrq	%cl, %rdx
	cmpq	$64, %rcx
	cmovaeq	%r12, %rdx
	leaq	24(%rsp), %rdi
	movq	%rax, %rcx
	movq	%rsi, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	movq	344(%rsp), %r11
	xorq	24(%rsp), %r13
	xorq	32(%rsp), %rbp
	xorq	40(%rsp), %rbx
	addq	$16, %r15
	cmpq	%r14, %r15
	jne	.LBB61_6
	jmp	.LBB61_7
.LBB61_4:
	movl	$1, %r13d
	xorl	%ebp, %ebp
	xorl	%ebx, %ebx
.LBB61_7:
	movq	296(%rsp), %rax
	movq	80(%rax), %rax
	movq	56(%rsp), %rcx
	cmpq	%rax, %rcx
	cmovaeq	%rax, %rcx
	decq	%rax
	cmpq	$51, %rax
	ja	.LBB61_8
	imulq	$21672, 16(%rsp), %rax
	addq	%rax, 136(%rsp)
	movq	72(%rsp), %rax
	addq	$8, %rax
	movq	%rax, 152(%rsp)
	shlq	$4, %rcx
	xorl	%r8d, %r8d
	movl	$8, %r10d
	leaq	208(%rsp), %rdi
	xorl	%r15d, %r15d
	xorl	%esi, %esi
	xorl	%r9d, %r9d
	xorl	%eax, %eax
	movq	352(%rsp), %r14
	movq	%rcx, 56(%rsp)
	movq	%r8, 48(%rsp)
	.p2align	4
.LBB61_12:
	movq	%rsi, 80(%rsp)
	movq	%r9, 88(%rsp)
	movq	%rax, 96(%rsp)
	movq	296(%rsp), %rax
	movq	88(%rax,%r15), %rcx
	movq	96(%rax,%r15), %rdx
	movq	%r14, %rsi
	subq	%rcx, %rsi
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%r11,%rax,8), %rax
	cmovbq	%r10, %rax
	cmovbq	%r8, %rsi
	shrq	%cl, %rdx
	cmpq	$64, %rcx
	cmovaeq	%r8, %rdx
	movq	%rax, %rcx
	movq	$0, 48(%rsp)
	movq	%rsi, %r8
	movq	%rdi, %r14
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	xorq	208(%rsp), %r13
	xorq	216(%rsp), %rbp
	xorq	224(%rsp), %rbx
	movq	144(%rsp), %rax
	movq	8(%rax,%r15), %rdi
	movq	320(%rsp), %rsi
	movq	328(%rsp), %rdx
	movq	336(%rsp), %rcx
	movq	72(%rsp), %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form
	testb	%al, %al
	je	.LBB61_10
	movq	%r14, %rcx
	movq	144(%rsp), %rax
	movq	(%rax,%r15), %r14
	cmpq	$5, %r14
	ja	.LBB61_14
	movq	%r14, %rax
	shlq	$5, %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12(%rip), %rdx
	movq	16(%rax,%rdx), %rdi
	movq	%rdi, 16(%rsp)
	movq	24(%rax,%rdx), %rax
	movq	%rax, 8(%rsp)
	imulq	$65016, %r14, %rdi
	addq	136(%rsp), %rdi
	movq	72(%rsp), %rax
	movq	%r15, 64(%rsp)
	movq	(%rax), %r15
	cmpq	$678, %r15
	movl	$8, %r12d
	cmovbq	152(%rsp), %r12
	movl	$0, %edx
	cmovaeq	%rdx, %r15
	movq	%r12, %rsi
	movq	%r15, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled
	testb	%al, %al
	je	.LBB61_10
	movq	8(%rsp), %rdx
	movq	16(%rsp), %rsi
	leaq	(%rdx,%rsi), %rax
	cmpq	%rsi, %rax
	setae	%cl
	cmpq	$257, %rax
	setb	%al
	testb	%al, %cl
	movl	$0, %eax
	cmoveq	%rax, %rdx
	movq	%rdx, 8(%rsp)
	leaq	(%rsi,%rsi,2), %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13(%rip), %rcx
	leaq	(%rcx,%rax,8), %rcx
	movl	$8, %eax
	cmoveq	%rax, %rcx
	movq	%rcx, 16(%rsp)
	movq	288(%rsp), %rax
	movq	32(%rax,%r14,8), %rdx
	movq	80(%rax,%r14,8), %rcx
	movq	352(%rsp), %r14
	cmpq	%r14, %rdx
	cmovaeq	%r14, %rdx
	leaq	24(%rsp), %rdi
	movq	344(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight
	leaq	160(%rsp), %rdi
	leaq	208(%rsp), %rsi
	leaq	24(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	24(%rsp), %rdi
	movq	%r12, %rsi
	movq	%r15, %rdx
	movq	16(%rsp), %rcx
	movq	8(%rsp), %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	movq	24(%rsp), %rax
	movq	32(%rsp), %rcx
	xorq	$1, %rax
	movq	40(%rsp), %rdx
	movq	%rax, 184(%rsp)
	movq	%rcx, 192(%rsp)
	movq	%rdx, 200(%rsp)
	leaq	24(%rsp), %rdi
	leaq	160(%rsp), %rsi
	leaq	184(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movl	$8, %r10d
	movq	344(%rsp), %r11
	movq	96(%rsp), %rax
	xorq	24(%rsp), %rax
	movq	88(%rsp), %r9
	xorq	32(%rsp), %r9
	movq	80(%rsp), %rsi
	xorq	40(%rsp), %rsi
	movq	64(%rsp), %r15
	addq	$16, %r15
	movq	56(%rsp), %rcx
	cmpq	%r15, %rcx
	movl	$0, %r8d
	leaq	208(%rsp), %rdi
	jne	.LBB61_12
	jmp	.LBB61_9
.LBB61_8:
	xorl	%eax, %eax
	xorl	%r9d, %r9d
	xorl	%esi, %esi
.LBB61_9:
	movq	112(%rsp), %rdx
	xorq	%rsi, %rdx
	xorq	%rbx, %rdx
	movq	104(%rsp), %rsi
	xorq	%r9, %rsi
	xorq	%rbp, %rsi
	movq	120(%rsp), %rcx
	xorq	%rax, %rcx
	xorq	%r13, %rcx
	movq	360(%rsp), %rax
	xorq	(%rax), %rcx
	xorq	8(%rax), %rsi
	xorq	16(%rax), %rdx
	movq	128(%rsp), %rax
	movq	%rcx, 8(%rax)
	movq	%rsi, 16(%rax)
	movq	%rdx, 24(%rax)
	movl	$1, %eax
	movq	%rax, 48(%rsp)
.LBB61_10:
	movq	128(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rcx, (%rax)
	addq	$232, %rsp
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
.LBB61_14:
	.cfi_def_cfa_offset 288
	movq	$0, 48(%rsp)
	jmp	.LBB61_10
.Lfunc_end61:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side, .Lfunc_end61-_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance:
.Lfunc_begin62:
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
	subq	$2840, %rsp
	.cfi_def_cfa_offset 6992
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, 24(%rsp)
	movq	%rcx, %rbx
	movq	%rdx, %r12
	movq	%rsi, %r14
	movq	%rdi, %r13
	movq	(%rsi), %r15
	movq	8(%rsi), %rbp
	movq	$0, 296(%rsp)
	movq	$1, 304(%rsp)
	movq	%r15, 312(%rsp)
	movq	%rbp, 320(%rsp)
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14(%rip), %rcx
	leaq	2200(%rsp), %rdi
	leaq	296(%rsp), %rsi
	movl	$4, %edx
	movl	$52, %r8d
	movq	%r14, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	cmpl	$1, 2200(%rsp)
	jne	.LBB62_28
	movq	%r13, 32(%rsp)
	movq	2208(%rsp), %r13
	leaq	2216(%rsp), %rsi
	leaq	4184(%rsp), %rdi
	movl	$912, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	%r13, 4176(%rsp)
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15(%rip), %rcx
	leaq	2200(%rsp), %rdi
	leaq	296(%rsp), %rsi
	movl	$4, %edx
	movl	$52, %r8d
	movq	%r14, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	cmpb	$0, 2200(%rsp)
	je	.LBB62_28
	leaq	2208(%rsp), %rsi
	leaq	5096(%rsp), %rdi
	movl	$920, %edx
	callq	*memcpy@GOTPCREL(%rip)
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16(%rip), %rcx
	leaq	2200(%rsp), %rdi
	movl	$8, %esi
	movl	$45, %r8d
	xorl	%edx, %edx
	movq	%r14, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	cmpb	$0, 2200(%rsp)
	je	.LBB62_28
	movq	%r13, (%rsp)
	movq	%r12, 144(%rsp)
	movq	%rbx, 16(%rsp)
	leaq	2208(%rsp), %rsi
	leaq	6016(%rsp), %rdi
	movl	$920, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	$0, 1928(%rsp)
	movq	$0, 1920(%rsp)
	movq	$0, 1912(%rsp)
	movq	$0, 1904(%rsp)
	movq	$0, 1896(%rsp)
	movq	$0, 1888(%rsp)
	movq	$0, 1880(%rsp)
	movq	$0, 1872(%rsp)
	movq	$0, 1864(%rsp)
	movq	$0, 1856(%rsp)
	movq	$0, 1848(%rsp)
	movq	$0, 1840(%rsp)
	leaq	1840(%rsp), %rbx
	movl	$4, %edx
	movq	32(%rsp), %rdi
	movq	%rdi, %r13
	movq	%rbx, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	leaq	3792(%rsp), %r12
	movl	$384, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$4, %esi
	movl	$16, %ecx
	movq	%rbx, %rdi
	movq	%r12, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	testb	$1, %al
	je	.LBB62_28
	leaq	2008(%rsp), %rdi
	movq	%r13, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 920(%rsp)
	movq	$0, 912(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 944(%rsp)
	movq	$0, 936(%rsp)
	movq	$0, 928(%rsp)
	movq	$0, 968(%rsp)
	movq	$0, 960(%rsp)
	movq	$0, 952(%rsp)
	movq	$0, 992(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 976(%rsp)
	movq	$0, 1016(%rsp)
	movq	$0, 1008(%rsp)
	movq	$0, 1000(%rsp)
	movq	$0, 1040(%rsp)
	movq	$0, 1032(%rsp)
	movq	$0, 1024(%rsp)
	movq	$0, 1064(%rsp)
	movq	$0, 1056(%rsp)
	movq	$0, 1048(%rsp)
	movq	$0, 1088(%rsp)
	movq	$0, 1080(%rsp)
	movq	$0, 1072(%rsp)
	movq	$0, 1112(%rsp)
	movq	$0, 1104(%rsp)
	movq	$0, 1096(%rsp)
	movq	$0, 1136(%rsp)
	movq	$0, 1128(%rsp)
	movq	$0, 1120(%rsp)
	movq	$0, 1160(%rsp)
	movq	$0, 1152(%rsp)
	movq	$0, 1144(%rsp)
	movq	$0, 1184(%rsp)
	movq	$0, 1176(%rsp)
	movq	$0, 1168(%rsp)
	movq	$0, 1208(%rsp)
	movq	$0, 1200(%rsp)
	movq	$0, 1192(%rsp)
	movq	$0, 1232(%rsp)
	movq	$0, 1224(%rsp)
	movq	$0, 1216(%rsp)
	movq	$0, 1256(%rsp)
	movq	$0, 1248(%rsp)
	movq	$0, 1240(%rsp)
	movq	$0, 1280(%rsp)
	movq	$0, 1272(%rsp)
	movq	$0, 1264(%rsp)
	movq	$0, 1304(%rsp)
	movq	$0, 1296(%rsp)
	movq	$0, 1288(%rsp)
	movq	$0, 1328(%rsp)
	movq	$0, 1320(%rsp)
	movq	$0, 1312(%rsp)
	movq	$0, 1352(%rsp)
	movq	$0, 1344(%rsp)
	movq	$0, 1336(%rsp)
	movq	$0, 1376(%rsp)
	movq	$0, 1368(%rsp)
	movq	$0, 1360(%rsp)
	movq	$0, 1400(%rsp)
	movq	$0, 1392(%rsp)
	movq	$0, 1384(%rsp)
	movq	$0, 1424(%rsp)
	movq	$0, 1416(%rsp)
	movq	$0, 1408(%rsp)
	movq	$0, 1448(%rsp)
	movq	$0, 1440(%rsp)
	movq	$0, 1432(%rsp)
	movq	$0, 1472(%rsp)
	movq	$0, 1464(%rsp)
	movq	$0, 1456(%rsp)
	movq	$0, 1496(%rsp)
	movq	$0, 1488(%rsp)
	movq	$0, 1480(%rsp)
	movq	$0, 1520(%rsp)
	movq	$0, 1512(%rsp)
	movq	$0, 1504(%rsp)
	movq	$0, 1544(%rsp)
	movq	$0, 1536(%rsp)
	movq	$0, 1528(%rsp)
	movq	$0, 1568(%rsp)
	movq	$0, 1560(%rsp)
	movq	$0, 1552(%rsp)
	movq	$0, 1592(%rsp)
	movq	$0, 1584(%rsp)
	movq	$0, 1576(%rsp)
	movq	$0, 1616(%rsp)
	movq	$0, 1608(%rsp)
	movq	$0, 1600(%rsp)
	movq	$0, 1640(%rsp)
	movq	$0, 1632(%rsp)
	movq	$0, 1624(%rsp)
	movq	$0, 1664(%rsp)
	movq	$0, 1656(%rsp)
	movq	$0, 1648(%rsp)
	movq	$0, 1688(%rsp)
	movq	$0, 1680(%rsp)
	movq	$0, 1672(%rsp)
	movq	$0, 1712(%rsp)
	movq	$0, 1704(%rsp)
	movq	$0, 1696(%rsp)
	movq	$0, 1736(%rsp)
	movq	$0, 1728(%rsp)
	movq	$0, 1720(%rsp)
	movq	$0, 1760(%rsp)
	movq	$0, 1752(%rsp)
	movq	$0, 1744(%rsp)
	movq	$0, 1784(%rsp)
	movq	$0, 1776(%rsp)
	movq	$0, 1768(%rsp)
	movq	$0, 1808(%rsp)
	movq	$0, 1800(%rsp)
	movq	$0, 1792(%rsp)
	movq	$0, 1832(%rsp)
	movq	$0, 1824(%rsp)
	movq	$0, 1816(%rsp)
	leaq	2280(%rsp), %r12
	leaq	328(%rsp), %rsi
	movl	$1512, %edx
	movq	%r12, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movq	$0, 2200(%rsp)
	movq	$0, 2208(%rsp)
	movq	$0, 2216(%rsp)
	movq	$0, 2224(%rsp)
	movq	$0, 2232(%rsp)
	movq	$0, 2240(%rsp)
	movq	$0, 2248(%rsp)
	movq	$0, 2256(%rsp)
	movq	$0, 2264(%rsp)
	movq	$0, 2272(%rsp)
	leaq	328(%rsp), %rdi
	leaq	2200(%rsp), %rcx
	movq	%r13, %rsi
	movq	(%rsp), %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products
	cmpb	$0, 328(%rsp)
	je	.LBB62_28
	cmpq	$0, 336(%rsp)
	jne	.LBB62_8
	cmpq	$0, 344(%rsp)
	jne	.LBB62_8
	cmpq	$0, 352(%rsp)
	je	.LBB62_28
.LBB62_8:
	movq	2272(%rsp), %rax
	xorl	%r13d, %r13d
	cmpq	$64, %rax
	cmovbq	%rax, %r13
	movl	$8, %ebx
	cmovbq	%r12, %rbx
	cmpq	%r13, %r15
	cmovaeq	%r13, %r15
	cmpq	%r13, %rbp
	movq	%r13, (%rsp)
	cmovbq	%rbp, %r13
	movq	$0, 288(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 224(%rsp)
	leaq	224(%rsp), %rsi
	movl	$3, %edx
	movq	32(%rsp), %r12
	movq	%r12, %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB62_28
	movq	%rbx, 8(%rsp)
	leaq	328(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpb	$0, 328(%rsp)
	je	.LBB62_28
	movq	352(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	336(%rsp), %rax
	movq	344(%rsp), %rcx
	movq	%rcx, 104(%rsp)
	movq	%rax, 96(%rsp)
	leaq	328(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpb	$0, 328(%rsp)
	je	.LBB62_28
	movq	352(%rsp), %rax
	movq	%rax, 136(%rsp)
	movq	336(%rsp), %rax
	movq	344(%rsp), %rcx
	movq	%rcx, 128(%rsp)
	movq	%rax, 120(%rsp)
	movq	24(%rsp), %rdi
	movq	$0, (%rdi)
	leaq	224(%rsp), %r8
	xorl	%esi, %esi
	movq	8(%rsp), %r12
	movq	%r12, %rdx
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	movq	32(%rsp), %rbx
	je	.LBB62_28
	leaq	248(%rsp), %r8
	movl	$1, %esi
	movq	24(%rsp), %rdi
	movq	%r12, %rdx
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB62_28
	leaq	272(%rsp), %r8
	movl	$2, %esi
	movq	24(%rsp), %rdi
	movq	%r12, %rdx
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB62_28
	leaq	96(%rsp), %r8
	movl	$3, %esi
	movq	24(%rsp), %rdi
	movq	%r12, %rdx
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB62_28
	leaq	120(%rsp), %r8
	movl	$4, %esi
	movq	24(%rsp), %rdi
	movq	%r12, %rdx
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB62_28
	leaq	328(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, 328(%rsp)
	jne	.LBB62_28
	movq	352(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	336(%rsp), %rax
	movq	344(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	%rax, 40(%rsp)
	movq	16(%rsp), %rax
	leaq	391688(%rax), %rbx
	movq	$0, 391688(%rax)
	movq	%rbx, %rdi
	movq	8(%rsp), %rsi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_
	testb	%al, %al
	je	.LBB62_28
	leaq	1840(%rsp), %rsi
	movl	$4, %edx
	movq	%rbx, %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_
	testb	%al, %al
	je	.LBB62_28
	movq	56(%rsp), %rax
	movq	16(%rsp), %rdx
	movq	%rax, 393320(%rdx)
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rcx, 393312(%rdx)
	movq	%rax, 393304(%rdx)
	cmpq	$0, (%rsp)
	je	.LBB62_22
	movq	8(%rsp), %rcx
	movq	16(%rcx), %rax
	movq	%rax, 344(%rsp)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 336(%rsp)
	movq	%rax, 328(%rsp)
	jmp	.LBB62_23
.LBB62_22:
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 328(%rsp)
.LBB62_23:
	xorl	%ebx, %ebx
	cmpq	$0, (%rsp)
	setne	%bl
	leaq	2032(%rsp), %rdi
	leaq	328(%rsp), %rdx
	movq	144(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus11input_limbs
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$2, 328(%rsp)
	leaq	1936(%rsp), %rdi
	leaq	328(%rsp), %rsi
	movq	8(%rsp), %r12
	movq	%r12, %rdx
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$2, 328(%rsp)
	leaq	1960(%rsp), %rdi
	leaq	328(%rsp), %rsi
	movq	%r12, %rdx
	movq	%r15, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$2, 328(%rsp)
	leaq	1984(%rsp), %rdi
	leaq	328(%rsp), %rsi
	movq	%r12, %rdx
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	movq	$-1, %rdi
	movl	%ebp, %ecx
	shlq	%cl, %rdi
	notq	%rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow
	movq	%rax, 24(%rsp)
	movq	16(%rsp), %r15
	movq	$0, (%r15)
	movq	$0, 21672(%r15)
	movq	$0, 43344(%r15)
	movq	$0, 65016(%r15)
	movq	$0, 86688(%r15)
	movq	$0, 108360(%r15)
	movq	$0, 130032(%r15)
	movq	$0, 151704(%r15)
	movq	$0, 173376(%r15)
	movq	$0, 195048(%r15)
	movq	$0, 216720(%r15)
	movq	$0, 238392(%r15)
	movq	$0, 260064(%r15)
	movq	$0, 281736(%r15)
	movq	$0, 303408(%r15)
	movq	$0, 325080(%r15)
	movq	$0, 346752(%r15)
	movq	$0, 368424(%r15)
	leaq	393328(%r15), %rbx
	movl	$1, %edi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow
	movq	$1, 328(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	leaq	352(%rsp), %r10
	movq	%rax, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	leaq	376(%rsp), %rax
	movq	$1, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 392(%rsp)
	leaq	400(%rsp), %r13
	movq	$1, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	leaq	40(%rsp), %r11
	leaq	2104(%rsp), %rdi
	leaq	224(%rsp), %r8
	leaq	3792(%rsp), %rbp
	movq	%rbp, %rsi
	leaq	2032(%rsp), %rdx
	leaq	1936(%rsp), %rcx
	leaq	1960(%rsp), %r9
	pushq	%r13
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	leaq	352(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%r11
	.cfi_adjust_cfa_offset 8
	leaq	2024(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints
	addq	$48, %rsp
	.cfi_adjust_cfa_offset -48
	leaq	4176(%rsp), %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14(%rip), %r8
	leaq	64(%rsp), %rdi
	movl	$52, %r9d
	movq	%r15, %rsi
	movq	%rbx, %r15
	movq	%rbx, %rdx
	xorl	%ecx, %ecx
	leaq	2200(%rsp), %r10
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	8(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	%r12
	.cfi_adjust_cfa_offset 8
	leaq	2032(%rsp), %r10
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	$16
	.cfi_adjust_cfa_offset 8
	pushq	%rbp
	.cfi_adjust_cfa_offset 8
	pushq	$4
	.cfi_adjust_cfa_offset 8
	leaq	2160(%rsp), %r10
	movq	%r10, %r12
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%r14
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	addq	$80, %rsp
	.cfi_adjust_cfa_offset -80
	cmpl	$1, 64(%rsp)
	jne	.LBB62_28
	movq	88(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	72(%rsp), %rax
	movq	80(%rsp), %rcx
	movq	%rcx, 160(%rsp)
	movq	%rax, 152(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 328(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	movq	$1, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rax, 376(%rsp)
	movq	%rcx, 384(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 392(%rsp)
	movq	120(%rsp), %rax
	movq	128(%rsp), %rcx
	movq	%rax, 400(%rsp)
	movq	%rcx, 408(%rsp)
	movq	136(%rsp), %rax
	movq	%rax, 416(%rsp)
	leaq	2032(%rsp), %rdx
	leaq	1936(%rsp), %rcx
	leaq	224(%rsp), %r8
	leaq	1960(%rsp), %r9
	movq	%r12, %rdi
	leaq	3792(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	400(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	leaq	384(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	leaq	368(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	leaq	352(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	leaq	72(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	leaq	2024(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints
	addq	$48, %rsp
	.cfi_adjust_cfa_offset -48
	leaq	2224(%rsp), %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15(%rip), %r8
	leaq	64(%rsp), %rdi
	movl	$1, %ecx
	movl	$52, %r9d
	movq	16(%rsp), %rsi
	movq	%r15, %rdx
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	8(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	leaq	2032(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	$16
	.cfi_adjust_cfa_offset 8
	pushq	%rbx
	.cfi_adjust_cfa_offset 8
	pushq	$4
	.cfi_adjust_cfa_offset 8
	pushq	%r12
	.cfi_adjust_cfa_offset 8
	leaq	5160(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%r14
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	addq	$80, %rsp
	.cfi_adjust_cfa_offset -80
	cmpb	$0, 64(%rsp)
	je	.LBB62_28
	movq	88(%rsp), %rax
	movq	%rax, 192(%rsp)
	movq	72(%rsp), %rax
	movq	80(%rsp), %rcx
	movq	%rcx, 184(%rsp)
	movq	%rax, 176(%rsp)
	leaq	2248(%rsp), %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.0(%rip), %r10
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.1(%rip), %r11
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16(%rip), %r8
	leaq	328(%rsp), %rdi
	movl	$2, %ecx
	movl	$45, %r9d
	movq	16(%rsp), %rsi
	movq	%r15, %rdx
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	8(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	$1
	.cfi_adjust_cfa_offset 8
	pushq	%r11
	.cfi_adjust_cfa_offset 8
	pushq	$0
	.cfi_adjust_cfa_offset 8
	pushq	$8
	.cfi_adjust_cfa_offset 8
	leaq	6080(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%r14
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	addq	$80, %rsp
	.cfi_adjust_cfa_offset -80
	cmpb	$0, 328(%rsp)
	je	.LBB62_28
	movq	16(%rsp), %rax
	leaq	390096(%rax), %rdi
	movq	352(%rsp), %rax
	movq	%rax, 216(%rsp)
	movq	336(%rsp), %rax
	movq	344(%rsp), %rcx
	movq	%rcx, 208(%rsp)
	movq	%rax, 200(%rsp)
	movq	$0, (%rdi)
	movq	8(%rsp), %rsi
	movq	(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_
	testb	%al, %al
	je	.LBB62_28
	movq	168(%rsp), %rax
	movq	16(%rsp), %rdx
	movq	%rax, 391632(%rdx)
	movq	152(%rsp), %rax
	movq	160(%rsp), %rcx
	movq	%rcx, 391624(%rdx)
	movq	%rax, 391616(%rdx)
	movq	176(%rsp), %rax
	movq	184(%rsp), %rcx
	movq	%rax, 391640(%rdx)
	movq	%rcx, 391648(%rdx)
	movq	192(%rsp), %rax
	movq	%rax, 391656(%rdx)
	movq	200(%rsp), %rax
	movq	208(%rsp), %rcx
	movq	%rax, 391664(%rdx)
	movq	%rcx, 391672(%rdx)
	movq	216(%rsp), %rax
	movq	%rax, 391680(%rdx)
	movb	$1, %al
	jmp	.LBB62_29
.LBB62_28:
	xorl	%eax, %eax
.LBB62_29:
	addq	$6936, %rsp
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
.Lfunc_end62:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance, .Lfunc_end62-_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers,@function
_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers:
.Lfunc_begin63:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	pushq	%rax
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movb	$1, %bl
	testq	%rsi, %rsi
	je	.LBB63_6
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	.p2align	4
.LBB63_2:
	testb	$1, %r15b
	jne	.LBB63_7
	movl	$2, %esi
	movq	%r12, %rdi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step
	movq	$-2, %rcx
	testb	%al, %al
	jne	.LBB63_8
	jmp	.LBB63_5
	.p2align	4
.LBB63_7:
	movl	$1, %esi
	movq	%r12, %rdi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step
	movq	$-1, %rcx
	testb	%al, %al
	je	.LBB63_5
.LBB63_8:
	addq	%rcx, %r15
	jne	.LBB63_2
	jmp	.LBB63_6
.LBB63_5:
	xorl	%ebx, %ebx
.LBB63_6:
	movl	%ebx, %eax
	addq	$8, %rsp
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
.Lfunc_end63:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers, .Lfunc_end63-_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products,@function
_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products:
.Lfunc_begin64:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	subq	$88, %rsp
	.cfi_def_cfa_offset 128
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rcx, %r14
	movq	%rdx, %r15
	movq	%rsi, %r12
	movq	%rdi, %rbx
	leaq	56(%rsp), %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, 56(%rsp)
	jne	.LBB64_5
	movq	80(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	64(%rsp), %rax
	movq	72(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	leaq	56(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpb	$0, 56(%rsp)
	je	.LBB64_5
	movq	80(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	64(%rsp), %rax
	movq	72(%rsp), %rcx
	movq	%rcx, 40(%rsp)
	movq	%rax, 32(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 16(%r14)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%r14)
	movq	%rax, (%r14)
	movq	24(%rsp), %rax
	movq	%rax, 40(%r14)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 32(%r14)
	movq	%rax, 24(%r14)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rax, 48(%r14)
	movq	%rcx, 56(%r14)
	movq	48(%rsp), %rax
	movq	%rax, 64(%r14)
	movq	$0, 72(%r14)
	movq	%r12, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers
	testb	%al, %al
	je	.LBB64_5
	movq	48(%rsp), %rax
	movq	%rax, 24(%rbx)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 16(%rbx)
	movq	%rax, 8(%rbx)
	movl	$1, %eax
	jmp	.LBB64_6
.LBB64_5:
	xorl	%eax, %eax
.LBB64_6:
	movq	%rax, (%rbx)
	addq	$88, %rsp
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
.Lfunc_end64:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products, .Lfunc_end64-_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step,@function
_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step:
.Lfunc_begin65:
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
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r15
	leaq	1688(%rsp), %r12
	movq	%r12, %rdi
	movq	%r15, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	leaq	2000(%rsp), %r13
	movl	$3, %edx
	movq	%r13, %rdi
	movq	%rbx, %rsi
	movq	%r12, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 912(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 936(%rsp)
	movq	$0, 928(%rsp)
	movq	$0, 920(%rsp)
	movq	$0, 960(%rsp)
	movq	$0, 952(%rsp)
	movq	$0, 944(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 976(%rsp)
	movq	$0, 968(%rsp)
	movq	$0, 1008(%rsp)
	movq	$0, 1000(%rsp)
	movq	$0, 992(%rsp)
	movq	$0, 1032(%rsp)
	movq	$0, 1024(%rsp)
	movq	$0, 1016(%rsp)
	movq	$0, 1056(%rsp)
	movq	$0, 1048(%rsp)
	movq	$0, 1040(%rsp)
	movq	$0, 1080(%rsp)
	movq	$0, 1072(%rsp)
	movq	$0, 1064(%rsp)
	movq	$0, 1104(%rsp)
	movq	$0, 1096(%rsp)
	movq	$0, 1088(%rsp)
	movq	$0, 1128(%rsp)
	movq	$0, 1120(%rsp)
	movq	$0, 1112(%rsp)
	movq	$0, 1152(%rsp)
	movq	$0, 1144(%rsp)
	movq	$0, 1136(%rsp)
	movq	$0, 1176(%rsp)
	movq	$0, 1168(%rsp)
	movq	$0, 1160(%rsp)
	movq	$0, 1200(%rsp)
	movq	$0, 1192(%rsp)
	movq	$0, 1184(%rsp)
	movq	$0, 1224(%rsp)
	movq	$0, 1216(%rsp)
	movq	$0, 1208(%rsp)
	movq	$0, 1248(%rsp)
	movq	$0, 1240(%rsp)
	movq	$0, 1232(%rsp)
	movq	$0, 1272(%rsp)
	movq	$0, 1264(%rsp)
	movq	$0, 1256(%rsp)
	movq	$0, 1296(%rsp)
	movq	$0, 1288(%rsp)
	movq	$0, 1280(%rsp)
	movq	$0, 1320(%rsp)
	movq	$0, 1312(%rsp)
	movq	$0, 1304(%rsp)
	movq	$0, 1344(%rsp)
	movq	$0, 1336(%rsp)
	movq	$0, 1328(%rsp)
	movq	$0, 1368(%rsp)
	movq	$0, 1360(%rsp)
	movq	$0, 1352(%rsp)
	movq	$0, 1392(%rsp)
	movq	$0, 1384(%rsp)
	movq	$0, 1376(%rsp)
	movq	$0, 1416(%rsp)
	movq	$0, 1408(%rsp)
	movq	$0, 1400(%rsp)
	movq	$0, 1440(%rsp)
	movq	$0, 1432(%rsp)
	movq	$0, 1424(%rsp)
	movq	$0, 1464(%rsp)
	movq	$0, 1456(%rsp)
	movq	$0, 1448(%rsp)
	movq	$0, 1488(%rsp)
	movq	$0, 1480(%rsp)
	movq	$0, 1472(%rsp)
	movq	$0, 1512(%rsp)
	movq	$0, 1504(%rsp)
	movq	$0, 1496(%rsp)
	movq	$0, 1536(%rsp)
	movq	$0, 1528(%rsp)
	movq	$0, 1520(%rsp)
	movq	$0, 1560(%rsp)
	movq	$0, 1552(%rsp)
	movq	$0, 1544(%rsp)
	movq	$0, 1584(%rsp)
	movq	$0, 1576(%rsp)
	movq	$0, 1568(%rsp)
	movq	$0, 1608(%rsp)
	movq	$0, 1600(%rsp)
	movq	$0, 1592(%rsp)
	movq	$0, 1632(%rsp)
	movq	$0, 1624(%rsp)
	movq	$0, 1616(%rsp)
	movq	$0, 1656(%rsp)
	movq	$0, 1648(%rsp)
	movq	$0, 1640(%rsp)
	movq	$0, 1680(%rsp)
	movq	$0, 1672(%rsp)
	leaq	80(%rbx), %rcx
	movq	72(%rbx), %rax
	xorl	%r12d, %r12d
	cmpq	$64, %rax
	movl	$8, %r8d
	cmovbq	%rcx, %r8
	cmovbq	%rax, %r12
	movq	$0, 1664(%rsp)
	movl	$1, %eax
	movl	$1, %ebp
	movl	%r14d, %ecx
	shlq	%cl, %rbp
	btsq	%r14, %rax
	leaq	176(%rsp), %r10
	leaq	1712(%rsp), %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	movq	%rax, %rcx
	movq	%r12, %r9
	pushq	%r12
	.cfi_adjust_cfa_offset 8
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpl	$1, 1712(%rsp)
	jne	.LBB65_14
	movq	1720(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	1728(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	1736(%rsp), %rax
	movq	%rax, 80(%rsp)
	leaq	1712(%rsp), %r13
	movl	$288, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%r15, %rdi
	movq	%r13, %rsi
	movq	%rbp, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB65_14
	leaq	1808(%rsp), %rsi
	movq	%r15, %rdi
	movq	%rbp, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB65_14
	leaq	1904(%rsp), %rsi
	movq	%r15, %rdi
	movq	%rbp, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB65_14
	leaq	8(%rsp), %r13
	leaq	1712(%rsp), %rsi
	movq	%r13, %rdi
	movq	%rbp, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	movq	24(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 112(%rsp)
	movq	%rax, 104(%rsp)
	movq	%r13, %rdi
	leaq	1808(%rsp), %rsi
	movq	%rbp, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	movq	24(%rsp), %rax
	movq	%rax, 144(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 136(%rsp)
	movq	%rax, 128(%rsp)
	movq	%r13, %rdi
	leaq	1904(%rsp), %r13
	movq	%r13, %rsi
	movq	%rbp, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	movq	24(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 160(%rsp)
	movq	%rax, 152(%rsp)
	leaq	8(%rsp), %rdi
	leaq	104(%rsp), %rsi
	leaq	1688(%rsp), %rcx
	movl	$3, %edx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	movq	96(%rsp), %rax
	cmpq	8(%rsp), %rax
	jne	.LBB65_14
	movq	88(%rsp), %rax
	cmpq	16(%rsp), %rax
	jne	.LBB65_14
	movq	80(%rsp), %rax
	cmpq	24(%rsp), %rax
	jne	.LBB65_14
	movq	$0, 48(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	leaq	8(%rsp), %rsi
	movq	%r15, %rdi
	movq	%rsi, %r15
	movq	%r14, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	leaq	56(%rsp), %rdi
	leaq	1712(%rsp), %rdx
	movq	%rbp, %rsi
	movq	%rbp, %rcx
	movq	%r15, %r8
	movq	%r14, %r9
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	movq	72(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	56(%rsp), %rax
	movq	64(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	leaq	56(%rsp), %rdi
	movq	%rbp, %rsi
	leaq	1808(%rsp), %rdx
	movq	%rbp, %rcx
	movq	%r15, %r8
	movq	%r14, %r9
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	movq	72(%rsp), %rax
	movq	%rax, 40(%rbx)
	movq	56(%rsp), %rax
	movq	64(%rsp), %rcx
	movq	%rcx, 32(%rbx)
	movq	%rax, 24(%rbx)
	leaq	56(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%r13, %rdx
	movq	%rbp, %rcx
	movq	%r15, %r8
	movq	%r14, %r9
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	movq	72(%rsp), %rax
	movq	%rax, 64(%rbx)
	movq	56(%rsp), %rax
	movq	64(%rsp), %rcx
	movq	%rcx, 56(%rbx)
	movq	%rax, 48(%rbx)
	leaq	(%r12,%r14), %rax
	cmpq	$64, %rax
	jae	.LBB65_14
	movq	%rax, 72(%rbx)
	movq	24(%rsp), %rax
	leaq	80(%rbx), %r10
	movq	%rax, 16(%r10)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%r10)
	movq	%rax, (%r10)
	cmpq	$1, %r14
	je	.LBB65_10
	movq	48(%rsp), %rax
	movq	%rax, 120(%rbx)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 112(%rbx)
	movq	%rax, 104(%rbx)
.LBB65_10:
	testq	%r12, %r12
	je	.LBB65_20
	leaq	(%r14,%r14,2), %rax
	cmpq	$1, %r12
	jne	.LBB65_16
	xorl	%ecx, %ecx
	jmp	.LBB65_19
.LBB65_14:
	xorl	%eax, %eax
.LBB65_15:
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
.LBB65_16:
	.cfi_def_cfa_offset 2080
	movl	%r12d, %edx
	andl	$62, %edx
	leaq	(%rbx,%rax,8), %rsi
	movl	$80, %edi
	xorl	%ecx, %ecx
.LBB65_17:
	movq	112(%rsp,%rdi), %r8
	movq	%r8, 16(%rsi,%rdi)
	movq	96(%rsp,%rdi), %r8
	movq	104(%rsp,%rdi), %r9
	movq	%r9, 8(%rsi,%rdi)
	movq	%r8, (%rsi,%rdi)
	addq	$2, %rcx
	movq	120(%rsp,%rdi), %r8
	movq	128(%rsp,%rdi), %r9
	movq	%r8, 24(%rsi,%rdi)
	movq	%r9, 32(%rsi,%rdi)
	movq	136(%rsp,%rdi), %r8
	movq	%r8, 40(%rsi,%rdi)
	addq	$48, %rdi
	cmpq	%rcx, %rdx
	jne	.LBB65_17
	testb	$1, %r12b
	je	.LBB65_20
.LBB65_19:
	leaq	(%r10,%rax,8), %rax
	shlq	$3, %rcx
	leaq	(%rcx,%rcx,2), %rcx
	movq	192(%rsp,%rcx), %rdx
	movq	%rdx, 16(%rax,%rcx)
	movq	176(%rsp,%rcx), %rdx
	movq	184(%rsp,%rcx), %rsi
	movq	%rsi, 8(%rax,%rcx)
	movq	%rdx, (%rax,%rcx)
.LBB65_20:
	movb	$1, %al
	jmp	.LBB65_15
.Lfunc_end65:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step, .Lfunc_end65-_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level:
.Lfunc_begin66:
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
	movq	800(%rdi), %r12
	cmpq	$5, %r12
	ja	.LBB66_2
	imulq	$2600, %r12, %rax
	movq	%rcx, (%rsp)
	movq	16(%rsi), %rcx
	movq	%rcx, 824(%rdi,%rax)
	movq	(%rsi), %rcx
	movq	8(%rsi), %r8
	movq	%r8, 816(%rdi,%rax)
	movq	%rcx, 808(%rdi,%rax)
	movq	24(%rdi), %rcx
	movq	%rcx, 832(%rdi,%rax)
	leaq	1(%r12), %rax
	movq	%rax, 800(%rdi)
	movq	(%rdi), %r13
	movq	8(%rdi), %rbp
	movq	16(%rdi), %rbx
	leaq	8(%rsp), %rax
	movq	%rdi, %r15
	movq	%rax, %rdi
	movq	%rsi, %r14
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	8(%rsp), %r13
	xorq	16(%rsp), %rbp
	xorq	24(%rsp), %rbx
	leaq	8(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	32(%rsp), %rdi
	leaq	8(%rsp), %rsi
	movq	(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	32(%rsp), %r13
	xorq	40(%rsp), %rbp
	xorq	48(%rsp), %rbx
	movq	%r13, (%r15)
	movq	%rbp, 8(%r15)
	movq	%rbx, 16(%r15)
.LBB66_2:
	cmpq	$6, %r12
	setb	%al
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
.Lfunc_end66:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level, .Lfunc_end66-_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval:
.Lfunc_begin67:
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
	subq	$152, %rsp
	.cfi_def_cfa_offset 208
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r12
	movq	%rdx, %r15
	movq	%rsi, %r14
	movq	%rdi, 16(%rsp)
	movq	32(%rsi), %r13
	addq	$40, %rsi
	xorl	%ebp, %ebp
	cmpq	$33, %r13
	movl	$8, %ebx
	cmovaeq	%rbx, %rsi
	cmovaeq	%rbp, %r13
	leaq	128(%rsp), %rdi
	movq	%r13, %rdx
	movq	%r15, %rcx
	movq	%r12, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	movq	808(%r14), %rax
	leaq	816(%r14), %rdx
	cmpq	$224, %rax
	cmovaeq	%rbx, %rdx
	cmovbq	%rax, %rbp
	movq	%r12, (%rsp)
	leaq	24(%rsp), %rdi
	movq	%r13, %rsi
	movq	%rbp, %rcx
	movq	%r14, %r8
	movq	%r15, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight
	cmpl	$1, 24(%rsp)
	jne	.LBB67_2
	movq	48(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 64(%rsp)
	movq	%rax, 56(%rsp)
	leaq	80(%rsp), %rdi
	leaq	128(%rsp), %rdx
	movq	%r14, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	leaq	24(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	leaq	104(%rsp), %rdi
	leaq	56(%rsp), %rdx
	movq	%r15, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	104(%rsp), %rax
	movq	112(%rsp), %rcx
	xorq	80(%rsp), %rax
	xorq	88(%rsp), %rcx
	movq	120(%rsp), %rdx
	xorq	96(%rsp), %rdx
	movq	16(%rsp), %rsi
	movq	%rax, 8(%rsi)
	movq	%rcx, 16(%rsi)
	movq	%rdx, 24(%rsi)
	movl	$1, %eax
	movq	%rsi, %rcx
	jmp	.LBB67_3
.LBB67_2:
	xorl	%eax, %eax
	movq	16(%rsp), %rcx
.LBB67_3:
	movq	%rax, (%rcx)
	addq	$152, %rsp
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
.Lfunc_end67:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval, .Lfunc_end67-_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10next_level,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level:
.Lfunc_begin68:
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
	subq	$184, %rsp
	.cfi_def_cfa_offset 240
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r12
	movq	%rdx, %r13
	movq	%rsi, %rbx
	movq	%rdi, %r15
	movl	$3, %edx
	movl	%r8d, %ecx
	shlq	%cl, %rdx
	movq	248(%rsp), %rbp
	xorl	%r14d, %r14d
	movq	%rbp, %rax
	subq	%r8, %rax
	movl	$0, %esi
	cmovaeq	%rax, %rsi
	addq	%r9, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment
	testb	%al, %al
	je	.LBB68_13
	movq	256(%rsp), %rcx
	movq	800(%rcx), %rax
	cmpq	$5, %rax
	ja	.LBB68_12
	cmpq	$32, %rbp
	ja	.LBB68_12
	imulq	$2600, %rax, %rax
	leaq	(%rcx,%rax), %r14
	addq	$808, %r14
	leaq	40(%r14), %rsi
	movq	%rbp, 32(%r14)
	movq	%r15, %rdi
	movq	%rbp, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	leaq	8(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, 8(%rsp)
	jne	.LBB68_12
	movq	32(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	16(%rsp), %rax
	movq	24(%rsp), %rcx
	movq	%rcx, 80(%rsp)
	movq	%rax, 72(%rsp)
	movq	%r15, %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind
	testb	%al, %al
	je	.LBB68_12
	addq	%r13, %rbp
	leaq	808(%r14), %rcx
	movq	%r15, %rdi
	movq	%rbp, %rsi
	movq	%r12, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries
	testb	%al, %al
	je	.LBB68_12
	leaq	160(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	808(%r14), %rax
	addq	$816, %r14
	xorl	%r13d, %r13d
	cmpq	$224, %rax
	cmovbq	%rax, %r13
	movl	$8, %ebp
	cmovbq	%r14, %rbp
	movq	256(%rsp), %r14
	leaq	18200(%r14), %r9
	leaq	8(%rsp), %r12
	movq	%r12, %rdi
	movq	%r15, %rsi
	movq	%rbx, %rdx
	movq	%rbp, %rcx
	movq	%r13, %r8
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings
	cmpq	$0, 8(%rsp)
	je	.LBB68_12
	movq	240(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 152(%rsp)
	movq	32(%rsp), %rcx
	movq	%rcx, 144(%rsp)
	movq	24(%rsp), %rcx
	movq	%rcx, 136(%rsp)
	movq	8(%rsp), %rcx
	movq	16(%rsp), %rdx
	movq	%rdx, 128(%rsp)
	movq	%rcx, 120(%rsp)
	movq	24(%r14), %rcx
	xorl	%r9d, %r9d
	cmpq	$33, %rcx
	cmovbq	%rcx, %r9
	subq	%rax, %r9
	jb	.LBB68_12
	leaq	32(%r14), %rdx
	cmpq	$33, %rcx
	movl	$8, %ecx
	cmovbq	%rdx, %rcx
	leaq	(%rax,%rax,2), %rax
	leaq	(%rcx,%rax,8), %r8
	movq	$0, 64(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 48(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 104(%rsp)
	movq	$1, 96(%rsp)
	leaq	48(%rsp), %rax
	movq	%rax, 8(%rsp)
	leaq	96(%rsp), %rax
	movq	%rax, 16(%rsp)
	leaq	160(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	%r12, (%rsp)
	leaq	120(%rsp), %rcx
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	movq	%r13, %rdx
	callq	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_
	testb	%al, %al
	je	.LBB68_12
	leaq	160(%rsp), %rsi
	leaq	72(%rsp), %rdx
	leaq	48(%rsp), %rcx
	movq	%r14, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level
	movl	%eax, %r14d
	jmp	.LBB68_13
.LBB68_12:
	xorl	%r14d, %r14d
.LBB68_13:
	movl	%r14d, %eax
	addq	$184, %rsp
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
.Lfunc_end68:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level, .Lfunc_end68-_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval:
.Lfunc_begin69:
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
	subq	$376, %rsp
	.cfi_def_cfa_offset 432
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, %r13
	movq	%rcx, %r12
	movq	%rdx, %rbp
	movq	%rsi, %r14
	movq	%rdi, %r15
	leaq	128(%rsp), %rdi
	xorl	%ebx, %ebx
	movl	$248, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	cmpq	$32, %rbp
	ja	.LBB69_19
	movq	$1, 120(%rsp)
	testq	%r13, %r13
	movq	%r15, 112(%rsp)
	je	.LBB69_7
	cmpq	$2, %rbp
	jb	.LBB69_7
	movq	(%r12), %rsi
	movl	$1, %edi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 128(%rsp)
	movl	$2, %edx
	cmpq	$1, %r13
	je	.LBB69_15
	movq	%rax, 8(%rsp)
	cmpq	$2, %rbp
	je	.LBB69_15
	movq	%rbp, %rbx
	movq	8(%r12), %rbp
	movl	$1, %edi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 16(%rsp)
	movq	%rax, 136(%rsp)
	movq	8(%rsp), %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 144(%rsp)
	movl	$4, %edx
	cmpq	$2, %r13
	jne	.LBB69_9
.LBB69_6:
	movq	%rbx, %rbp
	jmp	.LBB69_15
.LBB69_7:
	testq	%rbp, %rbp
	movl	$1, %ebp
	jne	.LBB69_16
	xorl	%r15d, %r15d
	xorl	%r13d, %r13d
	xorl	%ebp, %ebp
	jmp	.LBB69_18
.LBB69_9:
	movq	%rax, (%rsp)
	movq	%rbx, %rbp
	cmpq	$5, %rbx
	jb	.LBB69_15
	movq	16(%r12), %rbp
	movl	$1, %edi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 24(%rsp)
	movq	%rax, 152(%rsp)
	movq	8(%rsp), %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 48(%rsp)
	movq	%rax, 160(%rsp)
	movq	16(%rsp), %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 40(%rsp)
	movq	%rax, 168(%rsp)
	movq	(%rsp), %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 176(%rsp)
	movl	$8, %edx
	cmpq	$3, %r13
	je	.LBB69_6
	movq	%rax, 32(%rsp)
	movq	%rbx, %rbp
	cmpq	$9, %rbx
	jb	.LBB69_15
	movq	24(%r12), %rbx
	movl	$1, %edi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 56(%rsp)
	movq	%rax, 184(%rsp)
	movq	8(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 104(%rsp)
	movq	%rax, 192(%rsp)
	movq	16(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 96(%rsp)
	movq	%rax, 200(%rsp)
	movq	(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 88(%rsp)
	movq	%rax, 208(%rsp)
	movq	24(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 80(%rsp)
	movq	%rax, 216(%rsp)
	movq	48(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 72(%rsp)
	movq	%rax, 224(%rsp)
	movq	40(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 64(%rsp)
	movq	%rax, 232(%rsp)
	movq	32(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 240(%rsp)
	cmpq	$4, %r13
	setne	%dl
	cmpq	$17, %rbp
	setae	%cl
	andb	%dl, %cl
	movl	$16, %edx
	cmpb	$1, %cl
	jne	.LBB69_15
	movq	32(%r12), %r12
	movq	%rax, %r13
	movl	$1, %edi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 248(%rsp)
	movq	8(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 256(%rsp)
	movq	16(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 264(%rsp)
	movq	(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 272(%rsp)
	movq	24(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 280(%rsp)
	movq	48(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 288(%rsp)
	movq	40(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 296(%rsp)
	movq	32(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 304(%rsp)
	movq	56(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 312(%rsp)
	movq	104(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 320(%rsp)
	movq	96(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 328(%rsp)
	movq	88(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 336(%rsp)
	movq	80(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 344(%rsp)
	movq	72(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 352(%rsp)
	movq	64(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 360(%rsp)
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 368(%rsp)
	movl	$32, %edx
.LBB69_15:
	cmpq	%rbp, %rdx
	cmovbq	%rdx, %rbp
.LBB69_16:
	movq	%rbp, 24(%rsp)
	addq	$16, %r14
	xorl	%r15d, %r15d
	xorl	%r13d, %r13d
	xorl	%ebp, %ebp
	xorl	%ebx, %ebx
	.p2align	4
.LBB69_17:
	movq	120(%rsp,%rbx,8), %r12
	incq	%rbx
	movq	-16(%r14), %rsi
	movq	-8(%r14), %rax
	movq	%rax, (%rsp)
	movq	(%r14), %rax
	movq	%rax, 8(%rsp)
	movq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 16(%rsp)
	movq	%r12, %rdi
	movq	(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, (%rsp)
	movq	%r12, %rdi
	movq	8(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	xorq	16(%rsp), %r15
	xorq	(%rsp), %r13
	xorq	%rax, %rbp
	addq	$24, %r14
	cmpq	%rbx, 24(%rsp)
	jne	.LBB69_17
.LBB69_18:
	movq	112(%rsp), %rax
	movq	%r15, 8(%rax)
	movq	%rax, %r15
	movq	%r13, 16(%rax)
	movq	%rbp, 24(%rax)
	movl	$1, %ebx
.LBB69_19:
	movq	%rbx, (%r15)
	addq	$376, %rsp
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
.Lfunc_end69:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval, .Lfunc_end69-_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits:
.Lfunc_begin70:
	.cfi_startproc
	testq	%rsi, %rsi
	je	.LBB70_6
	cmpq	$64, %rsi
	jne	.LBB70_2
	movq	8(%rdi), %r8
	jmp	.LBB70_8
.LBB70_6:
	movq	(%rdi), %r8
	jmp	.LBB70_8
.LBB70_2:
	leaq	-1(%rsi), %rax
	cmpq	$63, %rax
	jae	.LBB70_3
	movq	(%rdi), %r8
	movq	8(%rdi), %rax
	jmp	.LBB70_10
.LBB70_3:
	leaq	-65(%rsi), %rax
	cmpq	$63, %rax
	jae	.LBB70_4
	addb	$-64, %sil
	movq	8(%rdi), %r8
	movq	16(%rdi), %rax
.LBB70_10:
	movl	%esi, %ecx
	shrdq	%cl, %rax, %r8
.LBB70_8:
	movq	$-1, %rax
	movl	%edx, %ecx
	shlq	%cl, %rax
	movq	$-1, %rcx
	cmpq	$64, %rdx
	notq	%rax
	cmovaeq	%rcx, %rax
	andq	%r8, %rax
	retq
.LBB70_4:
	movq	%rsi, %rax
	andq	$-64, %rax
	cmpq	$128, %rax
	jne	.LBB70_5
	movq	16(%rdi), %r8
	movl	%esi, %ecx
	shrq	%cl, %r8
	jmp	.LBB70_8
.LBB70_5:
	xorl	%r8d, %r8d
	jmp	.LBB70_8
.Lfunc_end70:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits, .Lfunc_end70-_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir11final_level,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level:
.Lfunc_begin71:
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
	subq	$2264, %rsp
	.cfi_def_cfa_offset 2320
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %rbx
	movq	%r8, %rbp
	movq	%rcx, %r14
	movq	%rdx, %r13
	movq	%rsi, 16(%rsp)
	movq	%rdi, %r12
	leaq	960(%rsp), %rdi
	xorl	%r15d, %r15d
	movl	$768, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	cmpq	$63, %rbx
	ja	.LBB71_26
	movl	$1, %r15d
	movl	%ebx, %ecx
	shlq	%cl, %r15
	cmpq	$5, %rbx
	ja	.LBB71_25
	leaq	960(%rsp), %rsi
	movq	%r12, %rdi
	movq	%r15, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB71_25
	movq	%r12, %rdi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind
	testb	%al, %al
	je	.LBB71_25
	movq	2336(%rsp), %rax
	addq	%rbx, %r13
	leaq	16408(%rax), %rcx
	movq	%r12, %rdi
	movq	%r13, %rsi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries
	testb	%al, %al
	je	.LBB71_25
	movq	2336(%rsp), %rdx
	movq	16408(%rdx), %rax
	leaq	16416(%rdx), %rcx
	xorl	%r14d, %r14d
	cmpq	$224, %rax
	cmovbq	%rax, %r14
	movl	$8, %r13d
	cmovaeq	%r13, %rcx
	leaq	18200(%rdx), %r9
	leaq	184(%rsp), %rdi
	movq	%r12, %rsi
	movq	16(%rsp), %rdx
	movq	%rcx, 8(%rsp)
	movq	%r14, %r8
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings
	cmpq	$0, 184(%rsp)
	movq	2336(%rsp), %rdx
	je	.LBB71_25
	movq	%r14, 24(%rsp)
	movq	%r15, 64(%rsp)
	movq	216(%rsp), %rax
	movq	%rax, 176(%rsp)
	movq	208(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	200(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	184(%rsp), %rax
	movq	192(%rsp), %rcx
	movq	%rcx, 152(%rsp)
	movq	%rax, 144(%rsp)
	movq	24(%rdx), %r14
	xorl	%r15d, %r15d
	cmpq	$33, %r14
	cmovaeq	%r15, %r14
	leaq	32(%rdx), %rax
	cmovbq	%rax, %r13
	subq	%rbp, %r14
	jb	.LBB71_26
	movq	%rax, 112(%rsp)
	leaq	184(%rsp), %r15
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table
	cmpl	$1, 184(%rsp)
	jne	.LBB71_25
	leaq	(,%rbp,2), %rax
	addq	%rbp, %rax
	leaq	(%r13,%rax,8), %r13
	leaq	192(%rsp), %rsi
	leaq	1728(%rsp), %rbp
	movl	$536, %edx
	movq	%rbp, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbp, 184(%rsp)
	leaq	960(%rsp), %rax
	movq	%rax, 192(%rsp)
	movq	64(%rsp), %rax
	movq	%rax, 200(%rsp)
	movq	%r15, (%rsp)
	leaq	144(%rsp), %rcx
	movq	16(%rsp), %rdi
	movq	8(%rsp), %rsi
	movq	24(%rsp), %rdx
	movq	%r13, %r8
	movq	%r14, %r9
	callq	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_
	testb	%al, %al
	movq	2336(%rsp), %rsi
	je	.LBB71_25
	movq	24(%rsi), %rax
	leaq	(%rax,%rbx), %rbp
	cmpq	$32, %rbp
	ja	.LBB71_25
	movq	%rbp, 24(%rsi)
	movq	16(%rsi), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsi), %rcx
	movq	8(%rsi), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	cmpq	%rax, %rbp
	jb	.LBB71_25
	leaq	(%rax,%rax,2), %rax
	leaq	32(%rsi), %rcx
	leaq	(%rcx,%rax,8), %r15
	leaq	184(%rsp), %rdi
	leaq	32(%rsp), %rdx
	movl	$3, %ecx
	movq	%r12, %rsi
	movq	%r15, %r8
	movq	%rbx, %r9
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	cmpb	$0, 184(%rsp)
	je	.LBB71_25
	movq	2320(%rsp), %r14
	movq	192(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	200(%rsp), %r13
	movq	208(%rsp), %r12
	movl	$768, %edx
	leaq	192(%rsp), %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%rbp, %rdx
	subq	%r14, %rdx
	jb	.LBB71_25
	leaq	(%r14,%r14,2), %rax
	movq	2336(%rsp), %rcx
	addq	$32, %rcx
	leaq	(%rcx,%rax,8), %rsi
	movq	$0, 184(%rsp)
	leaq	184(%rsp), %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_
	testb	%al, %al
	je	.LBB71_25
	leaq	184(%rsp), %rdi
	movq	2336(%rsp), %rax
	leaq	32(%rax), %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj20_E6extendB4_
	testb	%al, %al
	je	.LBB71_25
	movq	%r13, 104(%rsp)
	movq	%r12, 96(%rsp)
	movq	%r15, 24(%rsp)
	movq	184(%rsp), %rax
	xorl	%ecx, %ecx
	cmpq	$33, %rax
	cmovbq	%rax, %rcx
	movq	2328(%rsp), %rsi
	movl	$8, %r15d
	leaq	192(%rsp), %rdx
	cmovaeq	%r15, %rdx
	leaq	32(%rsp), %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval
	cmpl	$1, 32(%rsp)
	jne	.LBB71_25
	movq	56(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	40(%rsp), %rsi
	movq	48(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	2336(%rsp), %rdx
	movq	800(%rdx), %rax
	addq	$808, %rdx
	imulq	$2600, %rax, %rcx
	xorl	%r12d, %r12d
	cmpq	$7, %rax
	cmovbq	%rdx, %r15
	movq	%rsi, 8(%rsp)
	movq	%rsi, 72(%rsp)
	cmovbq	%rcx, %r12
	testq	%r12, %r12
	je	.LBB71_22
	movq	80(%rsp), %r14
	movq	88(%rsp), %r13
.LBB71_18:
	movq	24(%r15), %rax
	movq	%rbp, %rcx
	subq	%rax, %rcx
	jb	.LBB71_25
	leaq	(%rax,%rax,2), %rax
	movq	112(%rsp), %rdx
	leaq	(%rdx,%rax,8), %rdx
	leaq	32(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval
	cmpl	$1, 32(%rsp)
	jne	.LBB71_25
	movq	8(%rsp), %rax
	xorq	40(%rsp), %rax
	movq	%rax, 8(%rsp)
	xorq	48(%rsp), %r14
	addq	$2600, %r15
	xorq	56(%rsp), %r13
	addq	$-2600, %r12
	jne	.LBB71_18
	movq	%r14, 80(%rsp)
	movq	%r13, 88(%rsp)
.LBB71_22:
	movq	8(%rsp), %rax
	movq	%rax, 72(%rsp)
	leaq	32(%rsp), %r14
	leaq	960(%rsp), %rdx
	movq	%r14, %rdi
	movq	64(%rsp), %rcx
	movq	%rcx, %rsi
	movq	24(%rsp), %r8
	movq	%rbx, %r9
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	leaq	120(%rsp), %rdi
	leaq	72(%rsp), %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorl	%r15d, %r15d
	movq	16(%rsp), %rax
	cmpq	%rax, 120(%rsp)
	jne	.LBB71_26
	movq	104(%rsp), %rax
	cmpq	%rax, 128(%rsp)
	jne	.LBB71_26
	movq	96(%rsp), %rax
	cmpq	%rax, 136(%rsp)
	sete	%r15b
	jmp	.LBB71_26
.LBB71_25:
	xorl	%r15d, %r15d
.LBB71_26:
	movl	%r15d, %eax
	addq	$2264, %rsp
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
.Lfunc_end71:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level, .Lfunc_end71-_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds:
.Lfunc_begin72:
	.cfi_startproc
	movq	%rsi, %r9
	movq	24(%rdx), %rax
	leaq	(%rax,%rsi), %rcx
	cmpq	$32, %rcx
	ja	.LBB72_1
	movq	%rcx, 24(%rdx)
	cmpq	%rax, %rcx
	jae	.LBB72_4
.LBB72_1:
	xorl	%eax, %eax
	retq
.LBB72_4:
	pushq	%rbx
	.cfi_def_cfa_offset 16
	subq	$80, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -16
	movq	%rdi, %rsi
	leaq	32(%rdx), %rcx
	leaq	(%rax,%rax,2), %rax
	leaq	(%rcx,%rax,8), %r8
	movq	16(%rdx), %rax
	movq	%rax, 16(%rsp)
	movq	(%rdx), %rax
	movq	%rdx, %rbx
	movq	8(%rdx), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	24(%rsp), %rdi
	movq	%rsp, %rdx
	movl	$3, %ecx
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	cmpl	$1, 24(%rsp)
	jne	.LBB72_6
	movq	48(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	32(%rsp), %rcx
	movq	40(%rsp), %rdx
	movq	%rdx, 64(%rsp)
	movq	%rcx, 56(%rsp)
	movq	%rax, 16(%rbx)
	movq	%rdx, 8(%rbx)
	movq	%rcx, (%rbx)
	movb	$1, %al
	addq	$80, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	retq
.LBB72_6:
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -16
	xorl	%eax, %eax
	addq	$80, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	retq
.Lfunc_end72:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds, .Lfunc_end72-_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels:
.Lfunc_begin73:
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
	movq	%r8, %r14
	movq	%rcx, 24(%rsp)
	movq	%rdx, 32(%rsp)
	movq	%rsi, 48(%rsp)
	movq	%rdi, 8(%rsp)
	xorl	%ecx, %ecx
	movq	%r9, %rax
	subq	$1, %rax
	cmovaeq	%rax, %rcx
	movq	%rcx, 16(%rsp)
	movq	112(%rsp), %r13
	movl	$1, %eax
	cmovbq	%r9, %rax
	subq	%r9, %rax
	movq	%rax, 40(%rsp)
	shlq	$3, %r9
	leaq	(%r9,%r9,2), %rbp
	movq	$-1, %rbx
	.p2align	4
.LBB73_1:
	testq	%rbp, %rbp
	je	.LBB73_6
	movq	24(%r13), %r12
	movq	(%r14), %rsi
	movq	8(%rsp), %rdi
	movq	%r13, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	testb	%al, %al
	je	.LBB73_6
	movq	40(%rsp), %rax
	leaq	(%rax,%rbx), %rcx
	movq	48(%rsp), %rax
	subq	24(%r13), %rax
	cmpq	$-1, %rcx
	je	.LBB73_4
	leaq	24(%r14), %r15
	movq	8(%r14), %rdx
	movq	16(%r14), %rcx
	movq	24(%r14), %r8
	movq	32(%r14), %r9
	incq	%rbx
	addq	$-24, %rbp
	subq	$8, %rsp
	.cfi_adjust_cfa_offset 8
	movq	16(%rsp), %rdi
	movq	%rbx, %rsi
	pushq	%r13
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%r12
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	addq	$32, %rsp
	.cfi_adjust_cfa_offset -32
	movq	%r15, %r14
	testb	%al, %al
	jne	.LBB73_1
.LBB73_6:
	xorl	%eax, %eax
	addq	$56, %rsp
	.cfi_def_cfa_offset 56
	jmp	.LBB73_7
.LBB73_4:
	.cfi_def_cfa_offset 112
	movq	8(%r14), %rdx
	movq	16(%r14), %rcx
	subq	$8, %rsp
	.cfi_adjust_cfa_offset 8
	movq	16(%rsp), %rdi
	movq	24(%rsp), %rsi
	movq	%r12, %r8
	movq	%rax, %r9
	pushq	%r13
	.cfi_adjust_cfa_offset 8
	pushq	40(%rsp)
	.cfi_adjust_cfa_offset 8
	pushq	56(%rsp)
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level
	addq	$88, %rsp
	.cfi_adjust_cfa_offset -88
.LBB73_7:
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
.Lfunc_end73:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels, .Lfunc_end73-_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight:
.Lfunc_begin74:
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
	subq	$1288, %rsp
	.cfi_def_cfa_offset 1344
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 64(%rsp)
	movq	%r8, 96(%rsp)
	movq	%rcx, %rbx
	movq	%rdx, %r15
	movq	%rdi, %r14
	leaq	208(%rsp), %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table
	cmpl	$1, 208(%rsp)
	jne	.LBB74_3
	movq	%r14, 56(%rsp)
	movq	216(%rsp), %r12
	leaq	224(%rsp), %rsi
	leaq	760(%rsp), %r14
	movl	$528, %edx
	movq	%r14, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%r12, 752(%rsp)
	movq	$1, 8(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 24(%rsp)
	testq	%rbx, %rbx
	je	.LBB74_2
	movq	%r12, %rdx
	leaq	(%r15,%rbx,8), %rax
	movq	%rax, 80(%rsp)
	xorl	%ebx, %ebx
	cmpq	$34, %r12
	movl	$8, %eax
	cmovbq	%r14, %rax
	movq	%rax, 72(%rsp)
	cmovaeq	%rbx, %rdx
	leaq	144(%rsp), %rbp
	xorl	%r13d, %r13d
	xorl	%r12d, %r12d
	movq	%rdx, 88(%rsp)
	jmp	.LBB74_6
	.p2align	4
.LBB74_9:
	movq	128(%rsp), %r15
	addq	$8, %r15
	movq	104(%rsp), %r13
	xorq	32(%rsp), %r13
	movq	112(%rsp), %r12
	xorq	40(%rsp), %r12
	movq	120(%rsp), %rbx
	xorq	48(%rsp), %rbx
	movq	%rbp, %rdi
	leaq	8(%rsp), %rsi
	movq	96(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	160(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	144(%rsp), %rax
	movq	152(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	cmpq	80(%rsp), %r15
	movq	88(%rsp), %rdx
	je	.LBB74_10
.LBB74_6:
	movq	%r13, 104(%rsp)
	movq	%r12, 112(%rsp)
	movq	%rbx, 120(%rsp)
	movq	%r15, 128(%rsp)
	movq	(%r15), %rcx
	leaq	208(%rsp), %rdi
	movq	72(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table
	movq	208(%rsp), %r15
	cmpq	$34, %r15
	setae	%al
	movq	1344(%rsp), %rcx
	cmpq	%rcx, %r15
	cmovaeq	%rcx, %r15
	movq	24(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	8(%rsp), %rcx
	movq	16(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	testq	%r15, %r15
	sete	%cl
	orb	%al, %cl
	jne	.LBB74_9
	movq	64(%rsp), %r14
	leaq	216(%rsp), %r12
	.p2align	4
.LBB74_8:
	movq	48(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 152(%rsp)
	movq	%rax, 144(%rsp)
	movq	%r14, 168(%rsp)
	movq	%r12, 176(%rsp)
	movq	(%r12), %r13
	movq	(%r14), %rsi
	movq	8(%r14), %rbp
	movq	16(%r14), %rax
	movq	%rax, 136(%rsp)
	xorq	$1, %r13
	movq	%r13, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbx
	movq	%r13, %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbp
	movq	%r13, %rdi
	movq	136(%rsp), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	xorq	$1, %rbx
	movq	%rbx, 184(%rsp)
	leaq	184(%rsp), %rdx
	leaq	32(%rsp), %rdi
	movq	%rbp, 192(%rsp)
	leaq	144(%rsp), %rbp
	movq	%rax, 200(%rsp)
	movq	%rbp, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$8, %r12
	addq	$24, %r14
	decq	%r15
	jne	.LBB74_8
	jmp	.LBB74_9
.LBB74_3:
	xorl	%eax, %eax
	jmp	.LBB74_4
.LBB74_2:
	xorl	%r12d, %r12d
	xorl	%r13d, %r13d
	xorl	%ebx, %ebx
.LBB74_10:
	movq	56(%rsp), %r14
	movq	%r13, 8(%r14)
	movq	%r12, 16(%r14)
	movq	%rbx, 24(%r14)
	movl	$1, %eax
.LBB74_4:
	movq	%rax, (%r14)
	addq	$1288, %rsp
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
.Lfunc_end74:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight, .Lfunc_end74-_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries:
.Lfunc_begin75:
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
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbx
	movq	%rdx, %r12
	movq	%rsi, %r15
	movq	%rdi, %r13
	movq	$0, (%rcx)
	cmpq	$192, %rsi
	ja	.LBB75_2
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17(%rip), %rax
	movzbl	(%r15,%rax), %ebp
	movb	$1, %al
	testq	%r12, %r12
	jne	.LBB75_3
	jmp	.LBB75_13
.LBB75_2:
	xorl	%ebp, %ebp
	movb	$1, %al
	testq	%r12, %r12
	je	.LBB75_13
.LBB75_3:
	xorl	%eax, %eax
	movq	%r12, %rcx
	xorl	%r14d, %r14d
	movq	%r12, 40(%rsp)
	movq	%r13, 32(%rsp)
	movq	%rbp, 24(%rsp)
.LBB75_4:
	testq	%rcx, %rcx
	je	.LBB75_14
	movq	%rax, 8(%rsp)
	leaq	64(%rsp), %rdi
	movq	%r13, %rsi
	movq	%rcx, 16(%rsp)
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	16(%rsp), %rcx
	cmpq	%rbp, %rcx
	movq	%rbp, %rax
	cmovbq	%rcx, %rax
	testq	%rbp, %rbp
	movq	%rax, 48(%rsp)
	je	.LBB75_10
	leaq	(,%rax,8), %rax
	movq	%rax, 56(%rsp)
	cmpq	$223, %r14
	movl	$223, %eax
	cmovbq	%r14, %rax
	movl	%eax, %eax
	leaq	-1784(,%rax,8), %r12
	incq	%r14
	xorl	%ebp, %ebp
	xorl	%r13d, %r13d
	.p2align	4
.LBB75_7:
	cmpq	%r13, %r12
	je	.LBB75_12
	leaq	64(%rsp), %rdi
	movq	%rbp, %rsi
	movq	%r15, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits
	movq	%rax, (%rbx,%r14,8)
	movq	%r14, (%rbx)
	addq	$-8, %r13
	addq	%r15, %rbp
	incq	%r14
	movq	56(%rsp), %rax
	addq	%r13, %rax
	jne	.LBB75_7
	decq	%r14
	movq	40(%rsp), %r12
	movq	32(%rsp), %r13
	movq	24(%rsp), %rbp
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	incq	%rax
	subq	48(%rsp), %rcx
	cmpq	%r12, %rax
	jne	.LBB75_4
	jmp	.LBB75_14
	.p2align	4
.LBB75_10:
	movq	8(%rsp), %rax
	incq	%rax
	subq	48(%rsp), %rcx
	cmpq	%r12, %rax
	jne	.LBB75_4
.LBB75_14:
	movb	$1, %al
	jmp	.LBB75_13
.LBB75_12:
	xorl	%eax, %eax
.LBB75_13:
	addq	$88, %rsp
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
.Lfunc_end75:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries, .Lfunc_end75-_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table:
.Lfunc_begin76:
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
	subq	$840, %rsp
	.cfi_def_cfa_offset 896
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, %rbx
	movq	%rdi, (%rsp)
	leaq	576(%rsp), %r15
	movl	$264, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	testq	%rbx, %rbx
	je	.LBB76_8
	leaq	-1(%rbx), %rax
	movabsq	$2305843009213693951, %rcx
	andq	%rax, %rcx
	leaq	1(%rcx), %rsi
	movl	%esi, %eax
	andl	$7, %eax
	cmpq	$7, %rcx
	jae	.LBB76_3
	xorl	%edx, %edx
	jmp	.LBB76_6
.LBB76_3:
	andq	$-8, %rsi
	leaq	576(%rsp), %r15
	xorl	%edx, %edx
	.p2align	4
.LBB76_4:
	movl	%edx, %ecx
	movl	$2, %edi
	shlq	%cl, %rdi
	movl	$4, %r8d
	shlq	%cl, %r8
	movl	$8, %r9d
	shlq	%cl, %r9
	movq	%rdi, (%r15)
	movq	%r8, 8(%r15)
	movl	$16, %edi
	shlq	%cl, %rdi
	movl	$32, %r8d
	shlq	%cl, %r8
	movq	%r9, 16(%r15)
	movq	%rdi, 24(%r15)
	movl	$64, %edi
	shlq	%cl, %rdi
	movl	$128, %r9d
	shlq	%cl, %r9
	movq	%r8, 32(%r15)
	movq	%rdi, 40(%r15)
	movq	%r9, 48(%r15)
	movl	$256, %edi
	shlq	%cl, %rdi
	addq	$8, %rdx
	movq	%rdi, 56(%r15)
	addq	$64, %r15
	cmpq	%rdx, %rsi
	jne	.LBB76_4
	testq	%rax, %rax
	je	.LBB76_8
.LBB76_6:
	xorl	%esi, %esi
	.p2align	4
.LBB76_7:
	leal	(%rdx,%rsi), %ecx
	movl	$2, %edi
	shlq	%cl, %rdi
	movq	%rdi, (%r15,%rsi,8)
	incq	%rsi
	cmpq	%rsi, %rax
	jne	.LBB76_7
.LBB76_8:
	movq	$0, 40(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 568(%rsp)
	movl	$1, %r12d
	movl	$1, %edi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv
	movq	$1, 48(%rsp)
	movq	%rax, 56(%rsp)
	testq	%rbx, %rbx
	je	.LBB76_13
	leaq	(,%rbx,8), %rax
	movq	%rax, 8(%rsp)
	movl	$1, %r15d
	leaq	576(%rsp), %r14
	xorl	%r13d, %r13d
	movl	$1, %r12d
	movq	%rbx, 16(%rsp)
	.p2align	4
.LBB76_10:
	movq	%r12, 32(%rsp)
	cmpq	%r13, %rbx
	movq	%r13, 24(%rsp)
	movq	%r13, %rax
	cmovbq	%rbx, %rax
	shlq	$3, %rax
	movq	8(%rsp), %rbp
	subq	%rax, %rbp
	xorl	%ebx, %ebx
	.p2align	4
.LBB76_11:
	movq	(%r14,%rbx), %r12
	movq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	movq	%rax, %r13
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	xorq	%r13, %rax
	movq	%rax, (%r14,%rbx)
	addq	$8, %rbx
	cmpq	%rbx, %rbp
	jne	.LBB76_11
	movq	24(%rsp), %r13
	movq	576(%rsp,%r13,8), %r15
	movq	%r15, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv
	incq	%r13
	movq	32(%rsp), %r12
	movq	%r12, %rcx
	shlq	$4, %rcx
	leaq	48(%rsp), %rdx
	movq	%r15, (%rdx,%rcx)
	movq	%rax, 8(%rdx,%rcx)
	incq	%r12
	addq	$8, %r14
	movq	16(%rsp), %rbx
	cmpq	%rbx, %r13
	jne	.LBB76_10
.LBB76_13:
	movq	%r12, 40(%rsp)
	movq	(%rsp), %rbx
	leaq	8(%rbx), %rdi
	leaq	40(%rsp), %rsi
	movl	$536, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	$1, (%rbx)
	addq	$840, %rsp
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
.Lfunc_end76:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table, .Lfunc_end76-_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table:
.Lfunc_begin77:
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
	subq	$296, %rsp
	.cfi_def_cfa_offset 352
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r12
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, 16(%rsp)
	leaq	32(%rsp), %rdi
	movl	$264, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%rbx, 8(%rsp)
	testq	%rbx, %rbx
	je	.LBB77_3
	movq	8(%rsp), %rax
	leaq	(,%rax,8), %rbx
	xorl	%r14d, %r14d
	.p2align	4
.LBB77_2:
	movq	(%r15,%r14,2), %r13
	movq	8(%r15,%r14,2), %rsi
	movq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, 32(%rsp,%r14)
	movq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	movq	%rax, %rbp
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r12
	xorq	%rbp, %r12
	addq	$8, %r14
	cmpq	%r14, %rbx
	jne	.LBB77_2
.LBB77_3:
	movq	8(%rsp), %rax
	movq	%rax, 24(%rsp)
	leaq	24(%rsp), %rsi
	movl	$272, %edx
	movq	16(%rsp), %rdi
	callq	*memcpy@GOTPCREL(%rip)
	addq	$296, %rsp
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
.Lfunc_end77:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table, .Lfunc_end77-_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening:
.Lfunc_begin78:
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
	subq	$552, %rsp
	.cfi_def_cfa_offset 608
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r12
	movq	%rcx, 56(%rsp)
	movq	%rdx, %r15
	movq	%rdi, %rbx
	movq	(%r9), %rax
	leaq	8(%r9), %rcx
	xorl	%ebp, %ebp
	cmpq	$161, %rax
	cmovbq	%rax, %rbp
	movl	$8, %r14d
	cmovbq	%rcx, %r14
	testq	%rbp, %rbp
	movq	%rsi, 40(%rsp)
	je	.LBB78_3
	leaq	128(%rsi), %rax
	cmpq	$1, %rbp
	jne	.LBB78_4
	xorl	%ecx, %ecx
	xorl	%r13d, %r13d
	jmp	.LBB78_12
.LBB78_3:
	movq	%r8, 48(%rsp)
	leaq	360(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movl	$2, %r13d
	jmp	.LBB78_18
.LBB78_4:
	movl	%ebp, %edx
	andl	$254, %edx
	xorl	%ecx, %ecx
	movq	%r14, %rsi
	xorl	%r13d, %r13d
	jmp	.LBB78_7
	.p2align	4
.LBB78_5:
	leaq	(%r9,%r9,2), %r9
	xorl	%r10d, %r10d
	cmpq	$0, (%rax,%r9,8)
	setne	%r10b
.LBB78_6:
	addq	%rdi, %r13
	addq	%r10, %r13
	addq	$2, %rcx
	addq	$1808, %rsi
	cmpq	%rcx, %rdx
	je	.LBB78_11
.LBB78_7:
	movq	(%rsi), %rdi
	cmpq	$261, %rdi
	ja	.LBB78_9
	leaq	(%rdi,%rdi,2), %r9
	xorl	%edi, %edi
	cmpq	$0, (%rax,%r9,8)
	setne	%dil
	movq	904(%rsi), %r9
	cmpq	$261, %r9
	jbe	.LBB78_5
	jmp	.LBB78_10
	.p2align	4
.LBB78_9:
	xorl	%edi, %edi
	movq	904(%rsi), %r9
	cmpq	$261, %r9
	jbe	.LBB78_5
.LBB78_10:
	xorl	%r10d, %r10d
	jmp	.LBB78_6
.LBB78_11:
	testb	$1, %bpl
	je	.LBB78_16
.LBB78_12:
	imulq	$904, %rcx, %rcx
	movq	(%r14,%rcx), %rcx
	cmpq	$261, %rcx
	ja	.LBB78_14
	leaq	(%rcx,%rcx,2), %rdx
	xorl	%ecx, %ecx
	cmpq	$0, (%rax,%rdx,8)
	setne	%cl
	jmp	.LBB78_15
.LBB78_14:
	xorl	%ecx, %ecx
.LBB78_15:
	addq	%rcx, %r13
.LBB78_16:
	addq	$2, %r13
	cmpq	$512, %r13
	ja	.LBB78_41
	movq	%r8, 48(%rsp)
	leaq	360(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	cmpq	$162, %r13
	ja	.LBB78_41
.LBB78_18:
	movq	%r15, 104(%rsp)
	movq	%rbx, 72(%rsp)
	movq	616(%rsp), %r15
	leaq	8(%r15), %rbx
	movq	%r13, (%r15)
	leaq	360(%rsp), %rdi
	movq	%rbx, %rsi
	movq	%r13, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	movq	(%r15), %rax
	xorl	%ecx, %ecx
	cmpq	$163, %rax
	cmovbq	%rax, %rcx
	movl	$8, %esi
	cmovbq	%rbx, %rsi
	leaq	(%rcx,%rcx,2), %rax
	movq	%rcx, 88(%rsp)
	testq	%rcx, %rcx
	movq	%r12, 96(%rsp)
	je	.LBB78_21
	leaq	24(%rsi), %r15
	movq	16(%rsi), %rcx
	movq	%rcx, 192(%rsp)
	movq	(%rsi), %rcx
	movq	8(%rsi), %rdx
	movq	%rdx, 184(%rsp)
	movq	%rcx, 176(%rsp)
	jmp	.LBB78_22
.LBB78_21:
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
	movq	%rsi, %r15
.LBB78_22:
	movq	%rsi, 80(%rsp)
	leaq	(%rsi,%rax,8), %rax
	movq	%rax, 64(%rsp)
	leaq	16(%rsp), %rdi
	leaq	176(%rsp), %rsi
	movq	56(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	16(%rsp), %r12
	testq	%rbp, %rbp
	je	.LBB78_31
	imulq	$904, %rbp, %r13
	movq	40(%rsp), %rax
	addq	$128, %rax
	movq	%rax, 112(%rsp)
	movq	24(%rsp), %rbp
	movq	32(%rsp), %rbx
	addq	$880, %r14
	jmp	.LBB78_27
.LBB78_24:
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
.LBB78_25:
	leaq	384(%rsp), %rdi
	leaq	176(%rsp), %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	384(%rsp), %r12
	xorq	392(%rsp), %rbp
	xorq	400(%rsp), %rbx
	movq	%r12, 16(%rsp)
	movq	%rbp, 24(%rsp)
	movq	%rbx, 32(%rsp)
.LBB78_26:
	addq	$904, %r14
	addq	$-904, %r13
	je	.LBB78_32
.LBB78_27:
	movq	-880(%r14), %rax
	cmpq	$261, %rax
	ja	.LBB78_26
	leaq	(%rax,%rax,2), %rax
	movq	112(%rsp), %rcx
	cmpq	$0, (%rcx,%rax,8)
	je	.LBB78_26
	cmpq	64(%rsp), %r15
	je	.LBB78_24
	movq	16(%r15), %rax
	movq	%rax, 192(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	addq	$24, %r15
	movq	%rcx, 184(%rsp)
	movq	%rax, 176(%rsp)
	jmp	.LBB78_25
.LBB78_31:
	movq	24(%rsp), %rbp
	movq	32(%rsp), %rbx
.LBB78_32:
	movq	608(%rsp), %r14
	cmpq	64(%rsp), %r15
	je	.LBB78_34
	movq	16(%r15), %rax
	movq	%rax, 192(%rsp)
	movq	(%r15), %rax
	movq	8(%r15), %rcx
	movq	%rcx, 184(%rsp)
	movq	%rax, 176(%rsp)
	jmp	.LBB78_35
.LBB78_34:
	movq	$0, 192(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 176(%rsp)
.LBB78_35:
	movq	40(%rsp), %r15
	leaq	776(%r14), %rdx
	leaq	384(%rsp), %rdi
	leaq	176(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	384(%rsp), %r12
	xorq	392(%rsp), %rbp
	xorq	400(%rsp), %rbx
	movq	%r12, 16(%rsp)
	movq	%rbp, 24(%rsp)
	movq	%rbx, 32(%rsp)
	movq	80(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	88(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	%r15, 136(%rsp)
	movq	56(%rsp), %rax
	movq	%rax, 144(%rsp)
	movq	48(%rsp), %rax
	movq	%rax, 152(%rsp)
	movq	96(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	%r14, 168(%rsp)
	movq	16(%r15), %rbx
	leaq	176(%rsp), %rdi
	movq	%rbx, %rsi
	movq	104(%rsp), %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder
	cmpb	$0, 176(%rsp)
	je	.LBB78_41
	leaq	184(%rsp), %rsi
	leaq	384(%rsp), %rdi
	movl	$168, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	352(%rsp), %r9
	cmpq	$8, %r9
	jae	.LBB78_41
	movq	624(%rsp), %rax
	movq	%r9, %rdx
	testq	%r9, %r9
	je	.LBB78_39
	movq	384(%rsp), %rdx
.LBB78_39:
	movq	32(%rsp), %rcx
	movq	%rcx, 16(%rax)
	movq	16(%rsp), %rcx
	movq	24(%rsp), %rsi
	movq	%rsi, 8(%rax)
	movq	%rcx, (%rax)
	movq	$0, 24(%rax)
	movq	$0, 800(%rax)
	movq	%rax, (%rsp)
	leaq	120(%rsp), %rcx
	leaq	384(%rsp), %r8
	movq	72(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels
	jmp	.LBB78_42
.LBB78_41:
	xorl	%eax, %eax
.LBB78_42:
	addq	$552, %rsp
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
.Lfunc_end78:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening, .Lfunc_end78-_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir6ladder,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder:
.Lfunc_begin79:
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
	subq	$48, %rsp
	.cfi_def_cfa_offset 104
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	leaq	-16(%rsi), %r12
	cmpq	$17, %r12
	setb	%al
	leaq	-1(%rdx), %r13
	cmpq	$4, %r13
	setb	%cl
	testb	%cl, %al
	je	.LBB79_9
	cmpq	$20, %rsi
	jge	.LBB79_4
	movl	$3, %r8d
	xorl	%r9d, %r9d
	xorl	%r11d, %r11d
	xorl	%r10d, %r10d
	xorl	%r15d, %r15d
	xorl	%r14d, %r14d
.LBB79_3:
	xorl	%ebx, %ebx
	xorl	%ebp, %ebp
	movq	$0, (%rsp)
	jmp	.LBB79_6
.LBB79_4:
	leaq	9(%rdx), %r10
	cmpq	$24, %rsi
	jge	.LBB79_10
	movl	$4, %r15d
	xorl	%r9d, %r9d
	xorl	%r11d, %r11d
	xorl	%r14d, %r14d
	xorl	%ebx, %ebx
	xorl	%ebp, %ebp
	movq	$0, (%rsp)
	movl	$4, %r8d
.LBB79_6:
	movq	%r13, %rax
	shlq	$7, %rax
	leaq	(%rax,%r13,8), %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19(%rip), %rcx
	addq	%rax, %rcx
	cmpq	%r8, -128(%rcx,%rsi,8)
	jne	.LBB79_9
	movq	%rbp, 24(%rsp)
	movq	%r14, 32(%rsp)
	movq	%rbx, %rsi
	movq	%r11, 40(%rsp)
	leaq	3(%rdx), %rax
	movq	%rax, 8(%rsp)
	leaq	6(%rdx), %rax
	movq	%rax, 16(%rsp)
	imulq	$952, %r13, %rax
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18(%rip), %rcx
	addq	%rax, %rcx
	imulq	$56, %r12, %r11
	addq	%rcx, %r11
	leaq	-1(%r8), %rbx
	movq	(%r11), %rax
	movq	8(%r11), %r13
	movq	16(%r11), %r12
	movq	%r15, %rbp
	cmpq	$2, %rbx
	jne	.LBB79_12
	movq	%r10, %r15
	movq	%r9, %r14
	xorl	%r9d, %r9d
	xorl	%ecx, %ecx
	jmp	.LBB79_17
.LBB79_9:
	xorl	%eax, %eax
	jmp	.LBB79_20
.LBB79_10:
	leaq	12(%rdx), %r9
	cmpq	$28, %rsi
	jge	.LBB79_14
	movl	$5, %r8d
	movl	$4, %r11d
	xorl	%r14d, %r14d
	movl	$4, %r15d
	jmp	.LBB79_3
.LBB79_12:
	movq	%r9, %r14
	movq	24(%r11), %rcx
	movq	%r10, %r15
	cmpl	$3, %ebx
	jne	.LBB79_16
	xorl	%r9d, %r9d
	jmp	.LBB79_17
.LBB79_14:
	leaq	15(%rdx), %rbx
	cmpq	$32, %rsi
	jge	.LBB79_21
	movl	$6, %r8d
	movl	$4, %r11d
	xorl	%ebp, %ebp
	movl	$4, %r15d
	movl	$4, %r14d
	movq	$0, (%rsp)
	jmp	.LBB79_6
.LBB79_16:
	movq	32(%r11), %r9
	cmpl	$4, %ebx
	jne	.LBB79_22
.LBB79_17:
	xorl	%r10d, %r10d
.LBB79_18:
	xorl	%r11d, %r11d
.LBB79_19:
	movq	$6, 8(%rdi)
	movq	%rdx, 16(%rdi)
	movq	%rax, 24(%rdi)
	movq	$4, 32(%rdi)
	movq	8(%rsp), %rax
	movq	%rax, 40(%rdi)
	movq	%r13, 48(%rdi)
	movq	$4, 56(%rdi)
	movq	16(%rsp), %rax
	movq	%rax, 64(%rdi)
	movq	%r12, 72(%rdi)
	movq	%rbp, 80(%rdi)
	movq	%r15, 88(%rdi)
	movq	%rcx, 96(%rdi)
	movq	40(%rsp), %rax
	movq	%rax, 104(%rdi)
	movq	%r14, 112(%rdi)
	movq	%r9, 120(%rdi)
	movq	32(%rsp), %rax
	movq	%rax, 128(%rdi)
	movq	%rsi, 136(%rdi)
	movq	%r10, 144(%rdi)
	movq	24(%rsp), %rax
	movq	%rax, 152(%rdi)
	movq	(%rsp), %rax
	movq	%rax, 160(%rdi)
	movq	%r11, 168(%rdi)
	movq	%r8, 176(%rdi)
	movl	$1, %eax
.LBB79_20:
	movq	%rax, (%rdi)
	addq	$48, %rsp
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
.LBB79_21:
	.cfi_def_cfa_offset 104
	leaq	18(%rdx), %rax
	movq	%rax, (%rsp)
	movl	$7, %r8d
	movl	$4, %r11d
	movl	$4, %r15d
	movl	$4, %r14d
	movl	$4, %ebp
	jmp	.LBB79_6
.LBB79_22:
	movq	40(%r11), %r10
	cmpl	$5, %ebx
	je	.LBB79_18
	movq	48(%r11), %r11
	jmp	.LBB79_19
.Lfunc_end79:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder, .Lfunc_end79-_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row:
.Lfunc_begin80:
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
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, 8(%rsp)
	movq	%rdi, (%rsp)
	testq	%r8, %r8
	je	.LBB80_8
	movq	%rcx, %r9
	leaq	(%r8,%r8,2), %rax
	leaq	(%rcx,%rax,8), %rax
	movq	%rax, 16(%rsp)
	movq	8(%rsp), %r14
	jmp	.LBB80_2
	.p2align	4
.LBB80_7:
	addq	$24, %r9
	cmpq	16(%rsp), %r9
	je	.LBB80_8
.LBB80_2:
	shrq	%rdx
	je	.LBB80_7
	movl	$16, %ebx
	xorl	%r13d, %r13d
	movq	%rdx, 32(%rsp)
	movq	%r9, 24(%rsp)
	jmp	.LBB80_4
	.p2align	4
.LBB80_6:
	incq	%r13
	addq	$24, %rbx
	cmpq	%r13, %rdx
	je	.LBB80_7
.LBB80_4:
	cmpq	$31, %r13
	ja	.LBB80_6
	movq	-32(%r14,%rbx,2), %rbp
	movq	-24(%r14,%rbx,2), %r12
	movq	-16(%r14,%rbx,2), %r15
	movq	-8(%r14,%rbx,2), %rax
	xorq	%rbp, %rax
	movq	(%r14,%rbx,2), %rcx
	xorq	%r12, %rcx
	movq	8(%r14,%rbx,2), %rdx
	xorq	%r15, %rdx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	%rdx, 80(%rsp)
	leaq	40(%rsp), %rdi
	movq	%r9, %rsi
	leaq	64(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	24(%rsp), %r9
	movq	32(%rsp), %rdx
	xorq	56(%rsp), %r15
	xorq	48(%rsp), %r12
	xorq	40(%rsp), %rbp
	movq	%rbp, -16(%r14,%rbx)
	movq	%r12, -8(%r14,%rbx)
	movq	%r15, (%r14,%rbx)
	jmp	.LBB80_6
.LBB80_8:
	testq	%rdx, %rdx
	je	.LBB80_9
	movq	8(%rsp), %rcx
	movq	16(%rcx), %rax
	movq	(%rsp), %rdx
	movq	%rax, 16(%rdx)
	movq	(%rcx), %rax
	movq	8(%rcx), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	jmp	.LBB80_10
.LBB80_9:
	movq	(%rsp), %rax
	movq	$0, 16(%rax)
	movq	$0, 8(%rax)
	movq	$0, (%rax)
.LBB80_10:
	addq	$88, %rsp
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
.Lfunc_end80:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row, .Lfunc_end80-_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of:
.Lfunc_begin81:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	testq	%rdi, %rdi
	je	.LBB81_4
	imull	$171, %edx, %eax
	movzwl	%ax, %eax
	shrl	$9, %eax
	leal	(%rax,%rax,2), %edi
	testb	%dil, %dil
	je	.LBB81_19
	cmpq	$1, %rax
	movq	%rax, %rdi
	adcq	$0, %rdi
	cmpq	$6, %rdx
	jae	.LBB81_15
	xorl	%edx, %edx
	jmp	.LBB81_18
.LBB81_4:
	testq	%rdx, %rdx
	je	.LBB81_12
	cmpq	$1, %rdx
	jne	.LBB81_7
	xorl	%eax, %eax
	jmp	.LBB81_10
.LBB81_15:
	movl	%edi, %r8d
	andl	$62, %r8d
	movl	$40, %r9d
	xorl	%edx, %edx
	.p2align	4
.LBB81_16:
	movq	-40(%rsi,%r9), %r10
	movq	-32(%rsi,%r9), %r11
	movq	-24(%rsi,%r9), %rbx
	movq	%r10, -40(%rcx,%r9)
	movq	%r11, -32(%rcx,%r9)
	movq	%rbx, -24(%rcx,%r9)
	addq	$2, %rdx
	movq	-16(%rsi,%r9), %r10
	movq	-8(%rsi,%r9), %r11
	movq	(%rsi,%r9), %rbx
	movq	%r10, -16(%rcx,%r9)
	movq	%r11, -8(%rcx,%r9)
	movq	%rbx, (%rcx,%r9)
	addq	$48, %r9
	cmpq	%rdx, %r8
	jne	.LBB81_16
	testb	$1, %dil
	je	.LBB81_19
.LBB81_18:
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rdx
	movq	(%rsi,%rdx), %rdi
	movq	8(%rsi,%rdx), %r8
	movq	16(%rsi,%rdx), %rsi
	movq	%rdi, (%rcx,%rdx)
	movq	%r8, 8(%rcx,%rdx)
	movq	%rsi, 16(%rcx,%rdx)
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.LBB81_7:
	.cfi_def_cfa_offset 16
	movl	%edx, %edi
	andl	$126, %edi
	leaq	40(%rcx), %r8
	xorl	%eax, %eax
	.p2align	4
.LBB81_8:
	movq	(%rsi,%rax,8), %r9
	movq	%r9, -40(%r8)
	movq	$0, -32(%r8)
	movq	$0, -24(%r8)
	movq	8(%rsi,%rax,8), %r9
	addq	$2, %rax
	movq	%r9, -16(%r8)
	movq	$0, -8(%r8)
	movq	$0, (%r8)
	addq	$48, %r8
	cmpq	%rax, %rdi
	jne	.LBB81_8
	testb	$1, %dl
	je	.LBB81_11
.LBB81_10:
	leaq	(%rax,%rax,2), %rdi
	movq	(%rsi,%rax,8), %rax
	movq	%rax, (%rcx,%rdi,8)
	movq	$0, 8(%rcx,%rdi,8)
	movq	$0, 16(%rcx,%rdi,8)
.LBB81_11:
	movl	$64, %eax
	cmpq	$64, %rdx
	jne	.LBB81_12
.LBB81_19:
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.LBB81_12:
	.cfi_def_cfa_offset 16
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %rax
	.p2align	4
.LBB81_13:
	movq	$0, 16(%rcx,%rax)
	movq	$0, 8(%rcx,%rax)
	movq	$0, (%rcx,%rax)
	addq	$24, %rax
	cmpq	$1536, %rax
	jne	.LBB81_13
	movl	$64, %eax
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end81:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of, .Lfunc_end81-_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field10bit_length,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length,@function
_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length:
.Lfunc_begin82:
	.cfi_startproc
	xorl	%eax, %eax
	movq	%rdi, %rcx
	shrq	$32, %rcx
	setne	%al
	cmoveq	%rdi, %rcx
	shll	$5, %eax
	xorl	%edx, %edx
	movq	%rcx, %rsi
	shrq	$16, %rsi
	cmoveq	%rcx, %rsi
	setne	%dl
	shll	$4, %edx
	orl	%eax, %edx
	xorl	%eax, %eax
	movq	%rsi, %rcx
	shrq	$8, %rcx
	setne	%al
	leal	(%rdx,%rax,8), %eax
	cmoveq	%rsi, %rcx
	xorl	%edx, %edx
	movq	%rcx, %rsi
	shrq	$4, %rsi
	setne	%dl
	cmoveq	%rcx, %rsi
	leal	(%rax,%rdx,4), %eax
	xorl	%ecx, %ecx
	movq	%rsi, %rdx
	shrq	$2, %rdx
	setne	%cl
	leal	(%rax,%rcx,2), %ecx
	cmoveq	%rsi, %rdx
	xorl	%eax, %eax
	cmpq	$2, %rdx
	setae	%al
	orq	%rcx, %rax
	cmpq	$1, %rdx
	sbbq	$-1, %rax
	retq
.Lfunc_end82:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length, .Lfunc_end82-_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from,@function
_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from:
.Lfunc_begin83:
	.cfi_startproc
	movq	$0, 16(%rdi)
	movq	$0, 8(%rdi)
	movq	$1, (%rdi)
	testq	%rcx, %rcx
	je	.LBB83_4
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
	movq	%rsi, %rbx
	movq	%rdi, %r14
	shlq	$3, %rcx
	leaq	(%rcx,%rcx,2), %r13
	leaq	32(%rsp), %r15
	leaq	8(%rsp), %r12
	.p2align	4
.LBB83_2:
	leaq	24(%rdx), %rbp
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	16(%rbx), %rsi
	xorq	$1, %rax
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rsi, 24(%rsp)
	movq	%r15, %rdi
	movq	%rdx, %rsi
	movq	%r12, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	xorq	$1, %rax
	movq	48(%rsp), %rdx
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rdx, 24(%rsp)
	movq	%r15, %rdi
	movq	%r14, %rsi
	movq	%r12, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	48(%rsp), %rax
	movq	%rax, 16(%r14)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 8(%r14)
	movq	%rax, (%r14)
	movq	16(%rbx), %rax
	movq	%rax, 24(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	movq	%rbp, %rdx
	addq	$-24, %r13
	jne	.LBB83_2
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
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
.LBB83_4:
	retq
.Lfunc_end83:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from, .Lfunc_end83-_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight:
.Lfunc_begin84:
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
	subq	$136, %rsp
	.cfi_def_cfa_offset 192
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r15
	movq	%rdi, 88(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 48(%rsp)
	movq	$1, 40(%rsp)
	movq	%rdx, 32(%rsp)
	testq	%rdx, %rdx
	je	.LBB84_3
	movq	%rsi, %r12
	movq	32(%rsp), %rax
	leaq	(%rax,%rax,2), %rax
	leaq	(%rsi,%rax,8), %rax
	movq	%rax, 96(%rsp)
	xorl	%ecx, %ecx
	.p2align	4
.LBB84_2:
	leaq	1(%rcx), %rax
	movq	%rax, 104(%rsp)
	movq	(%r12), %r13
	movq	8(%r12), %rbp
	movq	16(%r12), %rbx
	movq	%r15, %r14
	shrq	%cl, %r14
	notl	%r14d
	andl	$1, %r14d
	movq	%r14, 64(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 80(%rsp)
	movq	%r13, 8(%rsp)
	movq	%rbp, 16(%rsp)
	movq	%rbx, 24(%rsp)
	leaq	112(%rsp), %rdi
	leaq	64(%rsp), %rsi
	leaq	8(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	%r14, %r13
	movq	%r13, 8(%rsp)
	movq	%rbp, 16(%rsp)
	movq	%rbx, 24(%rsp)
	leaq	64(%rsp), %rdi
	leaq	8(%rsp), %rsi
	leaq	40(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	64(%rsp), %rax
	xorq	112(%rsp), %rax
	movq	72(%rsp), %rcx
	xorq	120(%rsp), %rcx
	movq	80(%rsp), %rdx
	xorq	128(%rsp), %rdx
	movq	%rax, 40(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rdx, 56(%rsp)
	addq	$24, %r12
	movq	104(%rsp), %rcx
	cmpq	96(%rsp), %r12
	jne	.LBB84_2
.LBB84_3:
	movq	32(%rsp), %rcx
	shrq	%cl, %r15
	notl	%r15d
	andl	$1, %r15d
	movq	%r15, 8(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 24(%rsp)
	leaq	8(%rsp), %rsi
	leaq	40(%rsp), %rdx
	movq	88(%rsp), %rdi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$136, %rsp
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
.Lfunc_end84:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight, .Lfunc_end84-_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field14selector_point,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point,@function
_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point:
.Lfunc_begin85:
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB85_8
	leaq	(%rdx,%rdx,2), %rax
	leaq	-24(,%rax,8), %rcx
	movabsq	$-6148914691236517205, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	cmpq	$23, %rcx
	ja	.LBB85_3
	andl	$1, %edi
	jmp	.LBB85_7
.LBB85_3:
	shrq	$4, %rdx
	leaq	1(%rdx), %rax
	andq	$-2, %rax
	xorl	%ecx, %ecx
	xorl	%r8d, %r8d
	.p2align	4
.LBB85_4:
	xorl	%r9d, %r9d
	btq	%r8, %rdi
	setb	%r9b
	leal	1(%r8), %r10d
	movzbl	%r10b, %r10d
	xorl	%r11d, %r11d
	btq	%r10, %rdi
	setb	%r11b
	cmpq	$64, %r8
	cmovaeq	%rcx, %r9
	movq	%r9, (%rsi)
	movq	$0, 8(%rsi)
	movq	$0, 16(%rsi)
	cmovaeq	%rcx, %r11
	movq	%r11, 24(%rsi)
	movq	$0, 32(%rsi)
	movq	$0, 40(%rsi)
	addq	$48, %rsi
	addq	$2, %r8
	cmpq	%rax, %r8
	jne	.LBB85_4
	testb	$1, %dl
	jne	.LBB85_8
	xorl	%eax, %eax
	btq	%r8, %rdi
	setb	%al
	xorl	%edi, %edi
	cmpq	$64, %r8
	cmovbq	%rax, %rdi
.LBB85_7:
	movq	%rdi, (%rsi)
	movq	$0, 8(%rsi)
	movq	$0, 16(%rsi)
.LBB85_8:
	retq
.Lfunc_end85:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point, .Lfunc_end85-_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled,@function
_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled:
.Lfunc_begin86:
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
	movq	%rcx, %rbx
	movq	%rsi, %rbp
	movq	%rdi, %r13
	cmpq	$8, %rsi
	movl	$8, %r14d
	cmovbq	%rsi, %r14
	movl	$8192, %ecx
	movq	%r14, %rsi
	movq	%rdx, 8(%rsp)
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	cmpq	$1, %rax
	jne	.LBB86_1
	movq	%rdx, %r12
	movl	$1, %eax
	movl	$1, %edx
	movl	%ebp, %ecx
	shlq	%cl, %rdx
	cmpq	$9, %rbp
	jb	.LBB86_11
	movq	%rdx, (%rsp)
	leaq	(,%rbp,2), %rax
	addq	%rbp, %rax
	leaq	(%r13,%rax,8), %rax
	movq	%rax, 16(%rsp)
	leaq	(%r14,%r14,2), %rax
	leaq	(,%rax,8), %r14
	addq	%r13, %r14
	leaq	32(%rsp), %rbp
	jmp	.LBB86_4
	.p2align	4
.LBB86_9:
	movq	24(%rsp), %r14
	addq	$24, %r14
	addq	%r12, %r12
	cmpq	16(%rsp), %r14
	je	.LBB86_10
.LBB86_4:
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	cmpq	$8192, %r12
	ja	.LBB86_5
	movq	%r14, 24(%rsp)
	leaq	(,%r12,8), %rax
	leaq	(%rax,%rax,2), %r15
	movl	$196608, %eax
	subl	%r15d, %eax
	shrl	$3, %eax
	imull	$-1431655765, %eax, %r13d
	cmpq	%r12, %r13
	cmovaeq	%r12, %r13
	testq	%r13, %r13
	je	.LBB86_9
	movq	8(%rsp), %r14
	.p2align	4
.LBB86_8:
	movq	%rbp, %rdi
	movq	%rbx, %rsi
	movq	%r14, %rdx
	callq	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	movq	48(%rsp), %rax
	movq	%rax, 16(%r14,%r15)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 8(%r14,%r15)
	movq	%rax, (%r14,%r15)
	movq	(%r14,%r15), %rax
	movq	8(%r14,%r15), %rcx
	movq	16(%r14,%r15), %rdx
	xorq	%rax, (%r14)
	xorq	%rcx, 8(%r14)
	xorq	%rdx, 16(%r14)
	addq	$24, %r14
	decq	%r13
	jne	.LBB86_8
	jmp	.LBB86_9
.LBB86_1:
	xorl	%eax, %eax
	jmp	.LBB86_11
.LBB86_5:
	xorl	%eax, %eax
	jmp	.LBB86_11
.LBB86_10:
	movl	$1, %eax
	movq	(%rsp), %rdx
.LBB86_11:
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
.Lfunc_end86:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled, .Lfunc_end86-_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field3dot,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field3dot,@function
_RNvNtCsemcRClSg8DH_9native_vm5field3dot:
.Lfunc_begin87:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %r14
	movq	%rdx, %r15
	movq	%rsi, %r12
	movq	%rdi, 8(%rsp)
	cmpq	%rdx, %r8
	cmovbq	%r8, %r15
	xorl	%ebp, %ebp
	xorl	%ebx, %ebx
	xorl	%r13d, %r13d
	.p2align	4
.LBB87_1:
	leaq	16(%rsp), %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	16(%rsp), %rbp
	xorq	24(%rsp), %rbx
	xorq	32(%rsp), %r13
	addq	$24, %r14
	addq	$24, %r12
	decq	%r15
	jne	.LBB87_1
	movq	8(%rsp), %rax
	movq	%rbp, (%rax)
	movq	%rbx, 8(%rax)
	movq	%r13, 16(%rax)
	addq	$40, %rsp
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
.Lfunc_end87:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field3dot, .Lfunc_end87-_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field4kinv,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv,@function
_RNvNtCsemcRClSg8DH_9native_vm5field4kinv:
.Lfunc_begin88:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdi, %rbx
	movl	$1, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rdi
	movl	$1, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rbx
	movq	%rax, %rdi
	movl	$3, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r14
	movq	%rax, %rdi
	movl	$6, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r14
	movq	%rax, %rdi
	movl	$12, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r15
	movq	%rax, %rdi
	movl	$24, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rdi
	movl	$12, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rdi
	movl	$3, %esi
	callq	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	movq	%rax, %rdi
	movq	%rbx, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %rdi
	movl	$1, %esi
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	jmp	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
.Lfunc_end88:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv, .Lfunc_end88-_RNvNtCsemcRClSg8DH_9native_vm5field4kinv
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field4kmul,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul,@function
_RNvNtCsemcRClSg8DH_9native_vm5field4kmul:
.Lfunc_begin89:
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
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movabsq	$1229782938247303441, %rdx
	movq	%rdi, %r10
	andq	%rdx, %r10
	movabsq	$2459565876494606882, %rax
	movq	%rdi, %rbx
	andq	%rax, %rbx
	movabsq	$4919131752989213764, %r9
	movq	%rdi, %r11
	andq	%r9, %r11
	movabsq	$-8608480567731124088, %rcx
	movq	%rdi, %r14
	andq	%rcx, %r14
	movq	%rsi, %r8
	andq	%rdx, %r8
	movq	%rsi, %r15
	andq	%rax, %r15
	movq	%rsi, %rax
	andq	%rcx, %rax
	movq	%r8, %rcx
	imulq	%r10, %rcx
	movq	%rax, %rdx
	imulq	%rbx, %rdx
	xorq	%rcx, %rdx
	movq	%rsi, %r13
	andq	%r9, %r13
	movq	%r13, %rcx
	imulq	%r11, %rcx
	movq	%r15, %r12
	imulq	%r14, %r12
	xorq	%rcx, %r12
	xorq	%rdx, %r12
	movq	%r15, %rcx
	imulq	%r10, %rcx
	movq	%r8, %rdx
	imulq	%rbx, %rdx
	xorq	%rcx, %rdx
	movq	%rax, %r9
	imulq	%r11, %r9
	movq	%r13, %rcx
	imulq	%r14, %rcx
	xorq	%r9, %rcx
	xorq	%rdx, %rcx
	movq	%r13, %rdx
	imulq	%r10, %rdx
	movq	%r15, %r9
	imulq	%rbx, %r9
	xorq	%rdx, %r9
	movq	%r8, %rbp
	imulq	%r11, %rbp
	movq	%rax, %rdx
	imulq	%r14, %rdx
	xorq	%rbp, %rdx
	xorq	%r9, %rdx
	imulq	%r10, %rax
	imulq	%rbx, %r13
	xorq	%rax, %r13
	imulq	%r11, %r15
	movq	%r8, %r10
	imulq	%r14, %r10
	xorq	%r15, %r10
	xorq	%r13, %r10
	movabsq	$1229782938247303441, %r8
	andq	%r8, %r12
	movabsq	$2459565876494606882, %r13
	andq	%r13, %rcx
	orq	%r12, %rcx
	movabsq	$4919131752989213764, %rbp
	andq	%rbp, %rdx
	orq	%rcx, %rdx
	movabsq	$-8608480567731124088, %rbx
	andq	%rbx, %r10
	orq	%rdx, %r10
	bswapq	%rdi
	movq	%rdi, %rax
	shrq	$4, %rax
	movabsq	$1085102592571150095, %r11
	andq	%r11, %rax
	andq	%r11, %rdi
	shlq	$4, %rdi
	orq	%rax, %rdi
	movabsq	$3689348814741910323, %rdx
	movq	%rdi, %rax
	andq	%rdx, %rax
	shrq	$2, %rdi
	andq	%rdx, %rdi
	leaq	(%rdi,%rax,4), %rax
	movabsq	$6148914691236517205, %rdi
	movq	%rax, %rcx
	andq	%rdi, %rcx
	shrq	%rax
	andq	%rdi, %rax
	bswapq	%rsi
	leaq	(%rax,%rcx,2), %r15
	movq	%rsi, %rax
	shrq	$4, %rax
	andq	%r11, %rax
	andq	%r11, %rsi
	shlq	$4, %rsi
	orq	%rax, %rsi
	movq	%rsi, %rax
	andq	%rdx, %rax
	shrq	$2, %rsi
	andq	%rdx, %rsi
	leaq	(%rsi,%rax,4), %rax
	movq	%rax, %rcx
	andq	%rdi, %rcx
	shrq	%rax
	andq	%rdi, %rax
	leaq	(%rax,%rcx,2), %rcx
	movq	%r15, %r9
	andq	%r8, %r9
	movq	%r15, %r12
	andq	%r13, %r12
	movq	%rcx, %rsi
	andq	%r8, %rsi
	movq	%rcx, %r8
	movq	%rcx, %rdx
	movq	%rbx, %rdi
	andq	%rbx, %rcx
	movq	%rsi, %rbx
	imulq	%r9, %rbx
	movq	%rcx, %r14
	imulq	%r12, %r14
	xorq	%rbx, %r14
	movq	%r15, %rbx
	andq	%rbp, %rbx
	andq	%rdi, %r15
	andq	%r13, %r8
	andq	%rbp, %rdx
	movq	%rdx, %r13
	imulq	%rbx, %r13
	movq	%r8, %rbp
	imulq	%r15, %rbp
	xorq	%r13, %rbp
	xorq	%r14, %rbp
	movq	%r8, %r14
	imulq	%r9, %r14
	movq	%rsi, %rax
	imulq	%r12, %rax
	xorq	%r14, %rax
	movq	%rcx, %r14
	imulq	%rbx, %r14
	movq	%rdx, %r13
	imulq	%r15, %r13
	xorq	%r14, %r13
	xorq	%rax, %r13
	movq	%rdx, %rax
	imulq	%r9, %rax
	movq	%r8, %rdi
	imulq	%r12, %rdi
	xorq	%rax, %rdi
	movq	%rsi, %rax
	imulq	%rbx, %rax
	movq	%rcx, %r14
	imulq	%r15, %r14
	xorq	%rax, %r14
	xorq	%rdi, %r14
	imulq	%r9, %rcx
	imulq	%r12, %rdx
	xorq	%rcx, %rdx
	imulq	%rbx, %r8
	imulq	%r15, %rsi
	xorq	%r8, %rsi
	xorq	%rdx, %rsi
	movabsq	$1229782938247303441, %rax
	andq	%rax, %rbp
	movabsq	$2459565876494606882, %rax
	andq	%rax, %r13
	orq	%rbp, %r13
	movabsq	$4919131752989213764, %rax
	andq	%rax, %r14
	orq	%r13, %r14
	movabsq	$-8608480567731124088, %rax
	andq	%rax, %rsi
	orq	%r14, %rsi
	bswapq	%rsi
	movq	%rsi, %rax
	shrq	$4, %rax
	andq	%r11, %rax
	andq	%r11, %rsi
	shlq	$4, %rsi
	orq	%rax, %rsi
	movq	%rsi, %rax
	movabsq	$3689348814741910323, %rcx
	andq	%rcx, %rax
	shrq	$2, %rsi
	andq	%rcx, %rsi
	leaq	(%rsi,%rax,4), %rax
	movq	%rax, %rcx
	movabsq	$6148914691236517205, %rdx
	andq	%rdx, %rcx
	shrq	%rax
	andq	%rdx, %rax
	leaq	(%rax,%rcx,2), %rcx
	movq	%rcx, %rax
	shrq	%rax
	movq	%rcx, %rdx
	shrq	$62, %rdx
	shrq	$61, %rcx
	xorq	%rdx, %rcx
	xorq	%rax, %rcx
	leaq	(%rcx,%rcx), %rdx
	xorq	%r10, %rdx
	leaq	(,%rcx,8), %rsi
	movq	%rcx, %rax
	shlq	$4, %rax
	xorq	%rsi, %rax
	xorq	%rdx, %rax
	xorq	%rcx, %rax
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
.Lfunc_end89:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul, .Lfunc_end89-_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field4kpow,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow,@function
_RNvNtCsemcRClSg8DH_9native_vm5field4kpow:
.Lfunc_begin90:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	testq	%rdi, %rdi
	je	.LBB90_1
	movq	%rdi, %rbx
	movl	$1, %r14d
	movl	$2, %r15d
	jmp	.LBB90_4
	.p2align	4
.LBB90_6:
	movq	%r15, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	movq	%rax, %r15
	shrq	%rbx
	je	.LBB90_2
.LBB90_4:
	testb	$1, %bl
	je	.LBB90_6
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	movq	%rax, %r14
	jmp	.LBB90_6
.LBB90_1:
	movl	$1, %r14d
.LBB90_2:
	movq	%r14, %rax
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end90:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow, .Lfunc_end90-_RNvNtCsemcRClSg8DH_9native_vm5field4kpow
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field5clmul,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul,@function
_RNvNtCsemcRClSg8DH_9native_vm5field5clmul:
.Lfunc_begin91:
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
	pushq	%rax
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movabsq	$1229782938247303441, %r8
	movq	%rdi, %r11
	andq	%r8, %r11
	movabsq	$2459565876494606882, %rcx
	movq	%rdi, %rax
	andq	%rcx, %rax
	movabsq	$4919131752989213764, %r10
	movq	%rdi, %rbx
	andq	%r10, %rbx
	movabsq	$-8608480567731124088, %rdx
	movq	%rdi, %r14
	andq	%rdx, %r14
	movq	%rsi, %r9
	andq	%r8, %r9
	movq	%rsi, %r15
	andq	%rcx, %r15
	movq	%rsi, %rcx
	andq	%rdx, %rcx
	movq	%r9, %rdx
	imulq	%r11, %rdx
	movq	%rcx, %r8
	imulq	%rax, %r8
	xorq	%rdx, %r8
	movq	%rsi, %r13
	andq	%r10, %r13
	movq	%r13, %rdx
	imulq	%rbx, %rdx
	movq	%r15, %r12
	imulq	%r14, %r12
	xorq	%rdx, %r12
	xorq	%r8, %r12
	movq	%r15, %rdx
	imulq	%r11, %rdx
	movq	%r9, %r8
	imulq	%rax, %r8
	xorq	%rdx, %r8
	movq	%rcx, %r10
	imulq	%rbx, %r10
	movq	%r13, %rdx
	imulq	%r14, %rdx
	xorq	%r10, %rdx
	xorq	%r8, %rdx
	movq	%r13, %r8
	imulq	%r11, %r8
	movq	%r15, %rbp
	imulq	%rax, %rbp
	xorq	%r8, %rbp
	movq	%r9, %r8
	imulq	%rbx, %r8
	movq	%rcx, %r10
	imulq	%r14, %r10
	xorq	%r8, %r10
	xorq	%rbp, %r10
	imulq	%r11, %rcx
	imulq	%rax, %r13
	xorq	%rcx, %r13
	imulq	%rbx, %r15
	movq	%r9, %rbx
	imulq	%r14, %rbx
	xorq	%r15, %rbx
	xorq	%r13, %rbx
	movabsq	$1229782938247303441, %r14
	andq	%r14, %r12
	movabsq	$2459565876494606882, %r8
	andq	%r8, %rdx
	orq	%r12, %rdx
	movabsq	$4919131752989213764, %rbp
	andq	%rbp, %r10
	orq	%rdx, %r10
	movq	%r10, (%rsp)
	bswapq	%rdi
	movq	%rdi, %rax
	shrq	$4, %rax
	movabsq	$1085102592571150095, %r9
	andq	%r9, %rax
	andq	%r9, %rdi
	shlq	$4, %rdi
	orq	%rax, %rdi
	movabsq	$3689348814741910323, %rdx
	movq	%rdi, %rax
	andq	%rdx, %rax
	shrq	$2, %rdi
	andq	%rdx, %rdi
	leaq	(%rdi,%rax,4), %rax
	movabsq	$6148914691236517205, %r11
	movq	%rax, %rcx
	andq	%r11, %rcx
	shrq	%rax
	andq	%r11, %rax
	leaq	(%rax,%rcx,2), %r12
	bswapq	%rsi
	movq	%rsi, %rax
	shrq	$4, %rax
	andq	%r9, %rax
	andq	%r9, %rsi
	shlq	$4, %rsi
	orq	%rax, %rsi
	movq	%rsi, %rax
	andq	%rdx, %rax
	shrq	$2, %rsi
	andq	%rdx, %rsi
	leaq	(%rsi,%rax,4), %rax
	movq	%rax, %rcx
	andq	%r11, %rcx
	shrq	%rax
	andq	%r11, %rax
	leaq	(%rax,%rcx,2), %rcx
	movq	%r12, %r10
	andq	%r14, %r10
	movq	%r12, %r13
	andq	%r8, %r13
	movq	%rcx, %rsi
	andq	%r14, %rsi
	movq	%rcx, %r9
	movq	%rcx, %rdx
	movabsq	$-8608480567731124088, %rdi
	andq	%rdi, %rcx
	movq	%rsi, %rax
	imulq	%r10, %rax
	movq	%rcx, %r15
	imulq	%r13, %r15
	xorq	%rax, %r15
	movq	%r12, %r14
	andq	%rbp, %r14
	andq	%rdi, %r12
	andq	%r8, %r9
	andq	%rbp, %rdx
	movq	%rdx, %rbp
	imulq	%r14, %rbp
	movq	%r9, %rdi
	imulq	%r12, %rdi
	xorq	%rbp, %rdi
	xorq	%r15, %rdi
	movq	%r9, %r15
	imulq	%r10, %r15
	movq	%rsi, %rax
	imulq	%r13, %rax
	xorq	%r15, %rax
	movq	%rcx, %r15
	imulq	%r14, %r15
	movq	%rdx, %rbp
	imulq	%r12, %rbp
	xorq	%r15, %rbp
	xorq	%rax, %rbp
	movq	%rdx, %rax
	imulq	%r10, %rax
	movq	%r9, %r8
	imulq	%r13, %r8
	xorq	%rax, %r8
	movq	%rsi, %rax
	imulq	%r14, %rax
	movq	%rcx, %r15
	imulq	%r12, %r15
	xorq	%rax, %r15
	xorq	%r8, %r15
	imulq	%r10, %rcx
	imulq	%r13, %rdx
	xorq	%rcx, %rdx
	imulq	%r14, %r9
	imulq	%r12, %rsi
	xorq	%r9, %rsi
	xorq	%rdx, %rsi
	movabsq	$1229782938247303441, %rax
	andq	%rax, %rdi
	movabsq	$2459565876494606882, %rax
	andq	%rax, %rbp
	orq	%rdi, %rbp
	movabsq	$4919131752989213764, %rax
	andq	%rax, %r15
	orq	%rbp, %r15
	movabsq	$-8608480567731124088, %rax
	andq	%rax, %rbx
	andq	%rax, %rsi
	orq	%r15, %rsi
	bswapq	%rsi
	addq	(%rsp), %rbx
	movq	%rsi, %rax
	shrq	$4, %rax
	movabsq	$1085102592571150095, %rcx
	andq	%rcx, %rax
	andq	%rcx, %rsi
	shlq	$4, %rsi
	orq	%rax, %rsi
	movq	%rsi, %rax
	movabsq	$3689348814741910323, %rcx
	andq	%rcx, %rax
	shrq	$2, %rsi
	andq	%rcx, %rsi
	leaq	(%rsi,%rax,4), %rax
	andq	%rax, %r11
	shrq	%rax
	movabsq	$6148914691236517204, %rcx
	andq	%rax, %rcx
	leaq	(%rcx,%r11,2), %rdx
	shrq	%rdx
	movq	%rbx, %rax
	addq	$8, %rsp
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
.Lfunc_end91:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul, .Lfunc_end91-_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field5sum_e,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e,@function
_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e:
.Lfunc_begin92:
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB92_1
	cmpq	$1, %rdx
	jne	.LBB92_4
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	jmp	.LBB92_7
.LBB92_1:
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	xorl	%r8d, %r8d
.LBB92_8:
	movq	%r8, (%rdi)
	movq	%rcx, 8(%rdi)
	movq	%rax, 16(%rdi)
	retq
.LBB92_4:
	movl	%edx, %r10d
	andl	$30, %r10d
	leaq	40(%rsi), %r11
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	.p2align	4
.LBB92_5:
	xorq	-40(%r11), %r8
	xorq	-32(%r11), %rcx
	xorq	-24(%r11), %rax
	xorq	-16(%r11), %r8
	xorq	-8(%r11), %rcx
	xorq	(%r11), %rax
	addq	$2, %r9
	addq	$48, %r11
	cmpq	%r9, %r10
	jne	.LBB92_5
	testb	$1, %dl
	je	.LBB92_8
.LBB92_7:
	leaq	(%r9,%r9,2), %rdx
	xorq	(%rsi,%rdx,8), %r8
	xorq	8(%rsi,%rdx,8), %rcx
	xorq	16(%rsi,%rdx,8), %rax
	movq	%r8, (%rdi)
	movq	%rcx, 8(%rdi)
	movq	%rax, 16(%rdi)
	retq
.Lfunc_end92:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e, .Lfunc_end92-_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field6powers,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field6powers,@function
_RNvNtCsemcRClSg8DH_9native_vm5field6powers:
.Lfunc_begin93:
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
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$1, 8(%rsp)
	testq	%rdx, %rdx
	je	.LBB93_3
	movq	%rsi, %rbx
	movq	%rdi, %r14
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %r13
	xorl	%ebp, %ebp
	leaq	32(%rsp), %r15
	leaq	8(%rsp), %r12
	.p2align	4
.LBB93_2:
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx,%rbp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rbx,%rbp)
	movq	%rax, (%rbx,%rbp)
	movq	%r15, %rdi
	movq	%r12, %rsi
	movq	%r14, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	48(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	addq	$24, %rbp
	cmpq	%rbp, %r13
	jne	.LBB93_2
.LBB93_3:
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
.Lfunc_end93:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field6powers, .Lfunc_end93-_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field6prod_e,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e,@function
_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e:
.Lfunc_begin94:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$64, %rsp
	.cfi_def_cfa_offset 112
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %rbx
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$1, 8(%rsp)
	leaq	8(%rsp), %r12
	leaq	32(%rsp), %r13
	.p2align	4
.LBB94_1:
	movq	24(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 40(%rsp)
	movq	%rax, 32(%rsp)
	movq	%r15, 56(%rsp)
	movq	%r12, %rdi
	movq	%r13, %rsi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$24, %r15
	decq	%r14
	jne	.LBB94_1
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	addq	$64, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end94:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e, .Lfunc_end94-_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval:
.Lfunc_begin95:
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
	subq	$104, %rsp
	.cfi_def_cfa_offset 160
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rdi, 32(%rsp)
	cmpq	%rdx, %r8
	cmovbq	%r8, %r15
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$1, 8(%rsp)
	testq	%r15, %r15
	je	.LBB95_3
	movq	%rcx, %r14
	movq	%rsi, %r12
	leaq	8(%rsp), %r13
	leaq	64(%rsp), %rbp
	leaq	40(%rsp), %rbx
	.p2align	4
.LBB95_2:
	movq	24(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 72(%rsp)
	movq	%rax, 64(%rsp)
	movq	%r12, 88(%rsp)
	movq	%r14, 96(%rsp)
	movq	(%r12), %rax
	movq	8(%r14), %rcx
	movq	16(%r14), %rdx
	xorq	(%r14), %rax
	xorq	8(%r12), %rcx
	xorq	16(%r12), %rdx
	xorq	$1, %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rdx, 56(%rsp)
	movq	%r13, %rdi
	movq	%rbp, %rsi
	movq	%rbx, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$24, %r14
	addq	$24, %r12
	decq	%r15
	jne	.LBB95_2
.LBB95_3:
	movq	24(%rsp), %rax
	movq	32(%rsp), %rdx
	movq	%rax, 16(%rdx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	addq	$104, %rsp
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
.Lfunc_end95:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval, .Lfunc_end95-_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field7ksquare,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare,@function
_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare:
.Lfunc_begin96:
	.cfi_startproc
	movzwl	%di, %eax
	movq	%rdi, %rcx
	shlq	$16, %rcx
	orq	%rax, %rcx
	movabsq	$281470681808895, %rdx
	andq	%rdx, %rcx
	movq	%rcx, %rax
	shlq	$8, %rax
	orq	%rcx, %rax
	movabsq	$71777214294589695, %rsi
	andq	%rsi, %rax
	movq	%rax, %rcx
	shlq	$4, %rcx
	orq	%rax, %rcx
	movabsq	$1085102592571150095, %r8
	andq	%r8, %rcx
	leaq	(,%rcx,4), %r10
	orq	%rcx, %r10
	movabsq	$3689348814741910323, %r9
	andq	%r9, %r10
	leaq	(%r10,%r10), %rax
	orq	%r10, %rax
	movabsq	$6148914691236517205, %rcx
	andq	%rcx, %rax
	shrq	$32, %rdi
	movq	%rdi, %r10
	shlq	$16, %r10
	orq	%rdi, %r10
	andq	%rdx, %r10
	movq	%r10, %rdx
	shlq	$8, %rdx
	orq	%r10, %rdx
	andq	%rsi, %rdx
	movq	%rdx, %rsi
	shlq	$4, %rsi
	orq	%rdx, %rsi
	andq	%r8, %rsi
	leaq	(,%rsi,4), %rdx
	orq	%rsi, %rdx
	andq	%r9, %rdx
	leaq	(%rdx,%rdx), %rsi
	orq	%rdx, %rsi
	andq	%rsi, %rcx
	shrq	$62, %rsi
	movq	%rcx, %rdx
	shrq	$60, %rdx
	leaq	(%rdx,%rsi,2), %rdx
	xorq	%rcx, %rdx
	leaq	(%rdx,%rdx), %rcx
	xorq	%rax, %rcx
	leaq	(,%rdx,8), %rsi
	movq	%rdx, %rax
	shlq	$4, %rax
	xorq	%rsi, %rax
	xorq	%rcx, %rax
	xorq	%rdx, %rax
	retq
.Lfunc_end96:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare, .Lfunc_end96-_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel,@function
_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel:
.Lfunc_begin97:
	.cfi_startproc
	movq	%rcx, %r8
	movq	%rdx, %r9
	movq	%rsi, %rcx
	movl	$1, %eax
	movl	$1, %edx
	shlq	%cl, %rdx
	cmpq	%rdx, %r8
	jae	.LBB97_3
	xorl	%eax, %eax
	jmp	.LBB97_2
.LBB97_3:
	movq	$0, 16(%r9)
	movq	$0, 8(%r9)
	movq	$1, (%r9)
	testq	%rcx, %rcx
	je	.LBB97_2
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
	movq	%rdi, %r13
	movq	%r9, 8(%rsp)
	movq	%rdx, (%rsp)
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%rdi,%rax,8), %rax
	movq	%rax, 16(%rsp)
	movl	$1, %r14d
	leaq	32(%rsp), %rbp
	movq	%r8, 24(%rsp)
	jmp	.LBB97_5
	.p2align	4
.LBB97_10:
	addq	$24, %r13
	addq	%r14, %r14
	cmpq	16(%rsp), %r13
	movq	24(%rsp), %r8
	je	.LBB97_11
.LBB97_5:
	movq	%r8, %r15
	subq	%r14, %r15
	jb	.LBB97_6
	cmpq	%r14, %r15
	cmovaeq	%r14, %r15
	cmpq	%r14, %r8
	je	.LBB97_10
	leaq	(,%r14,8), %rax
	leaq	(%rax,%rax,2), %rbx
	movq	8(%rsp), %r12
	.p2align	4
.LBB97_9:
	movq	%rbp, %rdi
	movq	%r12, %rsi
	movq	%r13, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	48(%rsp), %rax
	movq	%rax, 16(%r12,%rbx)
	movq	32(%rsp), %rax
	movq	40(%rsp), %rcx
	movq	%rcx, 8(%r12,%rbx)
	movq	%rax, (%r12,%rbx)
	movq	(%r12,%rbx), %rax
	movq	8(%r12,%rbx), %rcx
	movq	16(%r12,%rbx), %rdx
	xorq	%rax, (%r12)
	xorq	%rcx, 8(%r12)
	xorq	%rdx, 16(%r12)
	addq	$24, %r12
	decq	%r15
	jne	.LBB97_9
	jmp	.LBB97_10
.LBB97_2:
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %rbp
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	retq
.LBB97_6:
	.cfi_def_cfa_offset 112
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	(%rsp), %rdx
	xorl	%eax, %eax
	jmp	.LBB97_12
.LBB97_11:
	movl	$1, %eax
	movq	(%rsp), %rdx
.LBB97_12:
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
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
	retq
.Lfunc_end97:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel, .Lfunc_end97-_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval:
.Lfunc_begin98:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, 8(%rsp)
	movq	%rsi, %r14
	movq	%rdi, %r15
	movq	$0, 16(%rdi)
	movq	$0, 8(%rdi)
	movq	$0, (%rdi)
	shlq	$3, %rdx
	leaq	(%rdx,%rdx,2), %r13
	.p2align	4
.LBB98_1:
	movq	-24(%r14,%r13), %rbp
	movq	-16(%r14,%r13), %r12
	movq	-8(%r14,%r13), %rbx
	leaq	16(%rsp), %rdi
	movq	%r15, %rsi
	movq	8(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	xorq	16(%rsp), %rbp
	xorq	24(%rsp), %r12
	xorq	32(%rsp), %rbx
	movq	%rbp, (%r15)
	movq	%r12, 8(%r15)
	movq	%rbx, 16(%r15)
	addq	$-24, %r13
	jne	.LBB98_1
	addq	$40, %rsp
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
.Lfunc_end98:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval, .Lfunc_end98-_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim:
.Lfunc_begin99:
	.cfi_startproc
	movq	(%rdi), %rax
	cmpq	$159, %rax
	ja	.LBB99_3
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%r8, %rbx
	movq	%rdi, %r14
	imulq	$904, %rax, %r15
	movq	%rsi, 8(%rdi,%r15)
	addq	%r15, %rdi
	addq	$16, %rdi
	movq	$0, 16(%r14,%r15)
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_
	testb	%al, %al
	je	.LBB99_4
	leaq	(%r14,%r15), %rax
	addq	$8, %rax
	movq	16(%rbx), %rcx
	movq	%rcx, 896(%rax)
	movq	(%rbx), %rcx
	movq	8(%rbx), %rdx
	movq	%rdx, 888(%rax)
	movq	%rcx, 880(%rax)
	incq	(%r14)
	movb	$1, %al
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	.cfi_restore %r15
	retq
.LBB99_3:
	xorl	%eax, %eax
	retq
.LBB99_4:
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	xorl	%eax, %eax
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	.cfi_restore %r15
	retq
.Lfunc_end99:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim, .Lfunc_end99-_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight:
.Lfunc_begin100:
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
	subq	$1048, %rsp
	.cfi_def_cfa_offset 1104
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r12
	movq	%r8, %rbx
	movq	%rcx, 136(%rsp)
	movq	%rdx, %r13
	movq	%rsi, %r15
	movq	%rdi, %r14
	leaq	184(%rsp), %rdi
	movl	$864, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	testq	%r13, %r13
	movq	%r14, 120(%rsp)
	je	.LBB100_13
	leaq	(,%r13,8), %rax
	cmpq	$1, %r13
	jne	.LBB100_19
	xorl	%ecx, %ecx
	jmp	.LBB100_4
.LBB100_13:
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%eax, %eax
	.p2align	4
.LBB100_14:
	xorq	(%r12,%rax), %rsi
	xorq	8(%r12,%rax), %rdx
	xorq	16(%r12,%rax), %rcx
	xorq	24(%r12,%rax), %rsi
	xorq	32(%r12,%rax), %rdx
	xorq	40(%r12,%rax), %rcx
	addq	$48, %rax
	cmpq	$1536, %rax
	jne	.LBB100_14
	jmp	.LBB100_12
.LBB100_19:
	movl	%r13d, %edx
	andl	$62, %edx
	movl	$24, %esi
	xorl	%ecx, %ecx
	.p2align	4
.LBB100_20:
	movq	-8(%r15,%rsi), %rdi
	movq	%rdi, 176(%rsp,%rsi)
	movq	-24(%r15,%rsi), %rdi
	movq	-16(%r15,%rsi), %r8
	movq	%r8, 168(%rsp,%rsi)
	movq	%rdi, 160(%rsp,%rsi)
	addq	$2, %rcx
	movq	(%r15,%rsi), %rdi
	movq	8(%r15,%rsi), %r8
	movq	%rdi, 184(%rsp,%rsi)
	movq	%r8, 192(%rsp,%rsi)
	movq	16(%r15,%rsi), %rdi
	movq	%rdi, 200(%rsp,%rsi)
	addq	$48, %rsi
	cmpq	%rcx, %rdx
	jne	.LBB100_20
	testb	$1, %r13b
	je	.LBB100_5
.LBB100_4:
	shlq	$3, %rcx
	leaq	(%rcx,%rcx,2), %rcx
	movq	16(%r15,%rcx), %rdx
	movq	%rdx, 200(%rsp,%rcx)
	movq	(%r15,%rcx), %rdx
	movq	8(%r15,%rcx), %rsi
	movq	%rsi, 192(%rsp,%rcx)
	movq	%rdx, 184(%rsp,%rcx)
.LBB100_5:
	leaq	(%rax,%rax,2), %rax
	movq	%rax, 64(%rsp)
	cmpq	%r13, %rbx
	cmovbq	%rbx, %r13
	testq	%rbx, %rbx
	movq	%r12, 72(%rsp)
	je	.LBB100_15
	xorl	%ecx, %ecx
	movq	%rsp, %rbp
	leaq	80(%rsp), %rbx
	leaq	160(%rsp), %r15
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%edi, %edi
	movq	%r13, 128(%rsp)
	.p2align	4
.LBB100_7:
	movq	%rsi, 40(%rsp)
	movq	%rdx, 48(%rsp)
	movq	%rcx, 56(%rsp)
	movq	16(%r12,%rdi), %rax
	movq	%rax, 16(%rsp)
	movq	(%r12,%rdi), %rax
	movq	%rdi, 32(%rsp)
	movq	8(%r12,%rdi), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	184(%rsp), %r14
	movq	136(%rsp), %r12
	.p2align	4
.LBB100_8:
	movq	16(%rsp), %rax
	movq	%rax, 96(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 88(%rsp)
	movq	%rax, 80(%rsp)
	movq	%r14, 104(%rsp)
	movq	%r12, 112(%rsp)
	movq	(%r14), %rax
	movq	8(%r12), %rcx
	movq	16(%r12), %rdx
	xorq	(%r12), %rax
	xorq	8(%r14), %rcx
	xorq	16(%r14), %rdx
	xorq	$1, %rax
	movq	%rax, 160(%rsp)
	movq	%rcx, 168(%rsp)
	movq	%rdx, 176(%rsp)
	movq	%rbp, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$24, %r12
	addq	$24, %r14
	decq	%r13
	jne	.LBB100_8
	movq	(%rsp), %rax
	movq	%rax, 144(%rsp)
	movq	8(%rsp), %rax
	movq	%rax, 152(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	64(%rsp), %r12
	leaq	184(%rsp), %r13
	.p2align	4
.LBB100_10:
	leaq	24(%r13), %r14
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	movq	96(%rsp), %rax
	movq	%rax, 16(%r13)
	movq	80(%rsp), %rax
	movq	88(%rsp), %rcx
	movq	%rcx, 8(%r13)
	movq	%rax, (%r13)
	movq	%r14, %r13
	addq	$-24, %r12
	jne	.LBB100_10
	movq	32(%rsp), %rdi
	addq	$24, %rdi
	movq	40(%rsp), %rsi
	xorq	144(%rsp), %rsi
	movq	48(%rsp), %rdx
	xorq	152(%rsp), %rdx
	movq	56(%rsp), %rcx
	xorq	24(%rsp), %rcx
	cmpq	$1536, %rdi
	movq	72(%rsp), %r12
	movq	128(%rsp), %r13
	jne	.LBB100_7
	jmp	.LBB100_12
.LBB100_15:
	xorl	%ecx, %ecx
	leaq	80(%rsp), %rbx
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%ebp, %ebp
	.p2align	4
.LBB100_16:
	movq	%rsi, 40(%rsp)
	movq	%rdx, 48(%rsp)
	movq	%rcx, 56(%rsp)
	movq	16(%r12,%rbp), %rax
	movq	%rax, 32(%rsp)
	movq	%rax, 16(%rsp)
	movq	(%r12,%rbp), %r13
	movq	8(%r12,%rbp), %rax
	movq	%rax, 24(%rsp)
	movq	%rax, 8(%rsp)
	movq	%r13, (%rsp)
	movq	64(%rsp), %r14
	leaq	184(%rsp), %r15
	.p2align	4
.LBB100_17:
	leaq	24(%r15), %r12
	movq	%rbx, %rdi
	movq	%r15, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	movq	96(%rsp), %rax
	movq	%rax, 16(%r15)
	movq	80(%rsp), %rax
	movq	88(%rsp), %rcx
	movq	%rcx, 8(%r15)
	movq	%rax, (%r15)
	movq	%r12, %r15
	addq	$-24, %r14
	jne	.LBB100_17
	addq	$24, %rbp
	movq	40(%rsp), %rsi
	xorq	%r13, %rsi
	movq	48(%rsp), %rdx
	xorq	24(%rsp), %rdx
	movq	56(%rsp), %rcx
	xorq	32(%rsp), %rcx
	cmpq	$1536, %rbp
	movq	72(%rsp), %r12
	jne	.LBB100_16
.LBB100_12:
	movq	120(%rsp), %rax
	movq	%rsi, 8(%rax)
	movq	%rdx, 16(%rax)
	movq	%rcx, 24(%rax)
	movq	$1, (%rax)
	addq	$1048, %rsp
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
.Lfunc_end100:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight, .Lfunc_end100-_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack:
.Lfunc_begin101:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$192, %rsp
	.cfi_def_cfa_offset 224
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, %r14
	leaq	8(%rsp), %rdi
	movq	%rcx, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder
	cmpl	$1, 8(%rsp)
	jne	.LBB101_2
	movq	184(%rsp), %rax
	addq	$-8, %rax
	cmpq	$-7, %rax
	jae	.LBB101_3
.LBB101_2:
	xorl	%eax, %eax
	addq	$192, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.LBB101_3:
	.cfi_def_cfa_offset 224
	xorl	%esi, %esi
	subq	16(%rsp), %r15
	cmovaeq	%r15, %rsi
	addq	24(%rsp), %rsi
	movq	%r14, %rdi
	movq	%rbx, %rdx
	addq	$192, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	jmp	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment
.Lfunc_end101:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack, .Lfunc_end101-_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight:
.Lfunc_begin102:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	subq	$1632, %rsp
	.cfi_def_cfa_offset 1648
	.cfi_offset %rbx, -16
	movq	%r9, %rax
	movq	%rdi, %rbx
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	movq	$0, (%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 48(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 88(%rsp)
	movq	$0, 96(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 112(%rsp)
	movq	$0, 120(%rsp)
	movq	$0, 128(%rsp)
	movq	$0, 136(%rsp)
	movq	$0, 160(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 144(%rsp)
	movq	$0, 168(%rsp)
	movq	$0, 176(%rsp)
	movq	$0, 184(%rsp)
	movq	$0, 192(%rsp)
	movq	$0, 200(%rsp)
	movq	$0, 208(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$0, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 400(%rsp)
	movq	$0, 392(%rsp)
	movq	$0, 384(%rsp)
	movq	$0, 408(%rsp)
	movq	$0, 416(%rsp)
	movq	$0, 424(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 784(%rsp)
	movq	$0, 776(%rsp)
	movq	$0, 768(%rsp)
	movq	$0, 808(%rsp)
	movq	$0, 800(%rsp)
	movq	$0, 792(%rsp)
	movq	$0, 832(%rsp)
	movq	$0, 824(%rsp)
	movq	$0, 816(%rsp)
	movq	$0, 856(%rsp)
	movq	$0, 848(%rsp)
	movq	$0, 840(%rsp)
	movq	$0, 880(%rsp)
	movq	$0, 872(%rsp)
	movq	$0, 864(%rsp)
	movq	$0, 904(%rsp)
	movq	$0, 896(%rsp)
	movq	$0, 888(%rsp)
	movq	$0, 928(%rsp)
	movq	$0, 920(%rsp)
	movq	$0, 912(%rsp)
	movq	$0, 952(%rsp)
	movq	$0, 944(%rsp)
	movq	$0, 936(%rsp)
	movq	$0, 976(%rsp)
	movq	$0, 968(%rsp)
	movq	$0, 960(%rsp)
	movq	$0, 1000(%rsp)
	movq	$0, 992(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 1024(%rsp)
	movq	$0, 1016(%rsp)
	movq	$0, 1008(%rsp)
	movq	$0, 1048(%rsp)
	movq	$0, 1040(%rsp)
	movq	$0, 1032(%rsp)
	movq	$0, 1072(%rsp)
	movq	$0, 1064(%rsp)
	movq	$0, 1056(%rsp)
	movq	$0, 1096(%rsp)
	movq	$0, 1088(%rsp)
	movq	$0, 1080(%rsp)
	movq	$0, 1120(%rsp)
	movq	$0, 1112(%rsp)
	movq	$0, 1104(%rsp)
	movq	$0, 1144(%rsp)
	movq	$0, 1136(%rsp)
	movq	$0, 1128(%rsp)
	movq	$0, 1168(%rsp)
	movq	$0, 1160(%rsp)
	movq	$0, 1152(%rsp)
	movq	$0, 1192(%rsp)
	movq	$0, 1184(%rsp)
	movq	$0, 1176(%rsp)
	movq	$0, 1216(%rsp)
	movq	$0, 1208(%rsp)
	movq	$0, 1200(%rsp)
	movq	$0, 1240(%rsp)
	movq	$0, 1232(%rsp)
	movq	$0, 1224(%rsp)
	movq	$0, 1264(%rsp)
	movq	$0, 1256(%rsp)
	movq	$0, 1248(%rsp)
	movq	$0, 1288(%rsp)
	movq	$0, 1280(%rsp)
	movq	$0, 1272(%rsp)
	movq	$0, 1312(%rsp)
	movq	$0, 1304(%rsp)
	movq	$0, 1296(%rsp)
	movq	$0, 1336(%rsp)
	movq	$0, 1328(%rsp)
	movq	$0, 1320(%rsp)
	movq	$0, 1360(%rsp)
	movq	$0, 1352(%rsp)
	movq	$0, 1344(%rsp)
	movq	$0, 1384(%rsp)
	movq	$0, 1376(%rsp)
	movq	$0, 1368(%rsp)
	movq	$0, 1408(%rsp)
	movq	$0, 1400(%rsp)
	movq	$0, 1392(%rsp)
	movq	$0, 1432(%rsp)
	movq	$0, 1424(%rsp)
	movq	$0, 1416(%rsp)
	movq	$0, 1456(%rsp)
	movq	$0, 1448(%rsp)
	movq	$0, 1440(%rsp)
	movq	$0, 1480(%rsp)
	movq	$0, 1472(%rsp)
	movq	$0, 1464(%rsp)
	movq	$0, 1504(%rsp)
	movq	$0, 1496(%rsp)
	movq	$0, 1488(%rsp)
	movq	$0, 1528(%rsp)
	movq	$0, 1520(%rsp)
	movq	$0, 1512(%rsp)
	movq	$0, 1552(%rsp)
	movq	$0, 1544(%rsp)
	movq	$0, 1536(%rsp)
	movq	$0, 1576(%rsp)
	movq	$0, 1568(%rsp)
	movq	$0, 1560(%rsp)
	movq	$0, 1600(%rsp)
	movq	$0, 1592(%rsp)
	movq	$0, 1584(%rsp)
	movq	$0, 1624(%rsp)
	movq	$0, 1616(%rsp)
	movq	$0, 1608(%rsp)
	movq	%rsp, %r9
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	movq	%r8, %rcx
	movq	%rax, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point
	cmpq	$1, %rax
	jne	.LBB102_1
	movq	1656(%rsp), %r8
	movq	1648(%rsp), %rcx
	leaq	8(%rbx), %rdi
	movq	%rsp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	movl	$1, %eax
	movq	%rax, (%rbx)
	addq	$1632, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.LBB102_1:
	.cfi_def_cfa_offset 1648
	xorl	%eax, %eax
	movq	%rax, (%rbx)
	addq	$1632, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end102:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight, .Lfunc_end102-_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight:
.Lfunc_begin103:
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
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r14
	movq	%r8, %r15
	movq	%rcx, %r12
	movq	%rsi, %rcx
	movq	144(%rsp), %r13
	movq	152(%rsp), %rsi
	cmpq	%rsi, %rcx
	movq	%rsi, %rbp
	cmovbq	%rcx, %rbp
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%r13,%rax,8), %r8
	movl	$8, %eax
	cmovbeq	%r8, %rax
	xorl	%r8d, %r8d
	subq	%rcx, %rsi
	cmovbq	%r8, %rsi
	shrq	%cl, %rdx
	movq	%rdi, %rbx
	cmpq	$64, %rcx
	cmovaeq	%r8, %rdx
	leaq	64(%rsp), %rdi
	movq	%rax, %rcx
	movq	%rsi, %r8
	callq	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	leaq	32(%rsp), %rdi
	movq	%r12, %rsi
	movq	%r15, %rdx
	movq	%r13, %rcx
	movq	%rbp, %r8
	movq	%r14, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight
	cmpl	$1, 32(%rsp)
	jne	.LBB103_2
	movq	56(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	40(%rsp), %rax
	movq	48(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	leaq	8(%rbx), %rdi
	leaq	64(%rsp), %rsi
	leaq	8(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movl	$1, %eax
	jmp	.LBB103_3
.LBB103_2:
	xorl	%eax, %eax
.LBB103_3:
	movq	%rax, (%rbx)
	addq	$88, %rsp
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
.Lfunc_end103:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight, .Lfunc_end103-_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood:
.Lfunc_begin104:
	.cfi_startproc
	cmpq	$32, %rsi
	ja	.LBB104_3
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	subq	$56, %rsp
	.cfi_def_cfa_offset 80
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	%rdx, %rbx
	movq	%rsi, %rdx
	leaq	8(%rbx), %rsi
	movq	%rdx, (%rbx)
	movq	%rdi, %r14
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	movq	%rsp, %rdi
	movq	%r14, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	cmpl	$1, (%rsp)
	jne	.LBB104_4
	movq	24(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	8(%rsp), %rcx
	movq	16(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	%rax, 792(%rbx)
	movq	%rdx, 784(%rbx)
	movq	%rcx, 776(%rbx)
	movb	$1, %al
	addq	$56, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	retq
.LBB104_3:
	xorl	%eax, %eax
	retq
.LBB104_4:
	.cfi_def_cfa_offset 80
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	xorl	%eax, %eax
	addq	$56, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r14
	retq
.Lfunc_end104:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood, .Lfunc_end104-_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f,@function
_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f:
.Lfunc_begin105:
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
	subq	$424, %rsp
	.cfi_def_cfa_offset 480
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %rbx
	leaq	232(%rsp), %rdi
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5(%rip), %rsi
	movl	$192, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	(%rbx), %rax
	movq	%rax, 32(%rsp)
	movq	8(%rbx), %rax
	movq	%rax, 104(%rsp)
	movq	80(%rbx), %rax
	movq	%rax, 24(%rsp)
	movq	120(%rbx), %r8
	movq	160(%rbx), %rax
	movq	%rax, 88(%rsp)
	movq	48(%rbx), %r15
	movq	88(%rbx), %r11
	movq	128(%rbx), %rsi
	movq	168(%rbx), %rax
	movq	%rax, 64(%rsp)
	movq	56(%rbx), %r14
	movq	96(%rbx), %rbp
	movq	136(%rbx), %r9
	movq	176(%rbx), %rax
	movq	%rax, 80(%rsp)
	movq	64(%rbx), %r13
	movq	104(%rbx), %rdi
	movq	144(%rbx), %r10
	movq	184(%rbx), %rax
	movq	%rax, 72(%rsp)
	movq	72(%rbx), %rax
	movq	%rax, 40(%rsp)
	movq	112(%rbx), %rax
	movq	%rax, (%rsp)
	movq	152(%rbx), %rax
	movq	%rax, 8(%rsp)
	movq	192(%rbx), %rax
	movq	%rax, 16(%rsp)
	movq	40(%rbx), %rax
	movq	%rax, 48(%rsp)
	movq	16(%rbx), %rax
	movq	%rax, 96(%rsp)
	movq	24(%rbx), %r12
	movq	%rbx, 176(%rsp)
	movq	32(%rbx), %rax
	movq	%rax, 112(%rsp)
	movl	$2, %eax
	.p2align	4
.LBB105_1:
	movq	%rsi, 56(%rsp)
	movq	%r11, 168(%rsp)
	movq	%rax, 208(%rsp)
	movq	%r9, %rax
	movq	%r9, 160(%rsp)
	movq	24(%rsp), %r9
	xorq	%r8, %r9
	movq	%rdi, %rdx
	movq	%rdi, 152(%rsp)
	movq	88(%rsp), %rdi
	movq	32(%rsp), %rcx
	xorq	%rcx, %rdi
	xorq	%r9, %rdi
	movq	%r11, %r9
	xorq	%rsi, %r9
	movq	64(%rsp), %rbx
	xorq	104(%rsp), %rbx
	xorq	%r9, %rbx
	movq	%r14, %r11
	movq	%rbp, %r14
	xorq	%rax, %r14
	movq	80(%rsp), %r9
	xorq	96(%rsp), %r9
	xorq	%r14, %r9
	movq	%r13, %rax
	xorq	%rdx, %rax
	movq	%r10, %r14
	xorq	72(%rsp), %r14
	xorq	%rax, %r14
	movq	40(%rsp), %rax
	xorq	(%rsp), %rax
	movq	8(%rsp), %rsi
	xorq	16(%rsp), %rsi
	xorq	%rax, %rsi
	xorq	%r15, %rbx
	movq	%r11, 144(%rsp)
	xorq	%r11, %r9
	xorq	%r12, %r14
	movq	%r14, %rdx
	rolq	%rdx
	xorq	%rbx, %rdx
	movq	%rbx, %rax
	rolq	%rax
	xorq	112(%rsp), %rsi
	xorq	%rsi, %rax
	rolq	%rsi
	xorq	%r9, %rsi
	movq	%r9, %rbx
	rolq	%rbx
	movq	48(%rsp), %r9
	xorq	%r9, %rdi
	xorq	%rdi, %rbx
	rolq	%rdi
	xorq	%r14, %rdi
	movq	%rcx, %r11
	xorq	%rax, %r11
	movq	%r11, %r14
	xorq	%rax, %r9
	movq	%r9, 48(%rsp)
	xorq	%rax, 24(%rsp)
	xorq	%rax, %r8
	xorq	88(%rsp), %rax
	movq	%rax, 200(%rsp)
	movq	%rbx, %r9
	movq	104(%rsp), %rcx
	xorq	%rbx, %rcx
	xorq	%rbx, %r15
	xorq	%rbx, 168(%rsp)
	xorq	%rbx, 56(%rsp)
	xorq	64(%rsp), %r9
	movq	%r8, %r11
	movq	96(%rsp), %r8
	xorq	%rdx, %r8
	xorq	%rdx, 144(%rsp)
	xorq	%rdx, %rbp
	xorq	%rdx, 160(%rsp)
	xorq	80(%rsp), %rdx
	movq	%rdx, 192(%rsp)
	xorq	%rsi, %r12
	xorq	%rsi, %r13
	xorq	%rsi, 152(%rsp)
	xorq	%rsi, %r10
	xorq	72(%rsp), %rsi
	movq	%rsi, 128(%rsp)
	movq	112(%rsp), %rax
	xorq	%rdi, %rax
	xorq	%rdi, 40(%rsp)
	movq	(%rsp), %rbx
	xorq	%rdi, %rbx
	xorq	%rdi, 8(%rsp)
	xorq	16(%rsp), %rdi
	movq	%rdi, %rdx
	movq	%rcx, (%rsp)
	movq	%r8, %rdi
	rolq	$62, %rdi
	rolq	$28, %r12
	rolq	$44, %r15
	rolq	$43, %rbp
	rolq	$21, %r10
	movq	%rax, 120(%rsp)
	rolq	$14, %rdx
	movq	%r15, %rax
	notq	%rax
	andq	%rbp, %rax
	movq	%rax, 32(%rsp)
	movq	%r10, %rax
	notq	%rax
	andq	%rdx, %rax
	xorq	%rbp, %rax
	movq	%rax, 96(%rsp)
	notq	%rbp
	andq	%r10, %rbp
	xorq	%r15, %rbp
	movq	%rbp, 104(%rsp)
	movq	%r14, 136(%rsp)
	notq	%r14
	andq	%r15, %r14
	rolq	$55, %r13
	rolq	$39, %rbx
	movq	%r11, %r8
	rolq	$41, %r8
	rolq	$2, %r9
	movq	%r13, %r15
	notq	%r15
	andq	%rbx, %r15
	xorq	%rdi, %r15
	movq	%r15, 88(%rsp)
	movq	%r8, %r15
	notq	%r15
	movq	%r9, 184(%rsp)
	andq	%r9, %r15
	xorq	%rbx, %r15
	movq	%r15, 80(%rsp)
	notq	%rbx
	andq	%r8, %rbx
	xorq	%r13, %rbx
	movq	%rbx, 64(%rsp)
	movq	%r9, %rbp
	notq	%rbp
	andq	%rdi, %rbp
	notq	%rdi
	andq	%r13, %rdi
	movq	%rdi, 16(%rsp)
	movq	48(%rsp), %rsi
	movq	40(%rsp), %r9
	rolq	$20, %r9
	movq	24(%rsp), %rcx
	rolq	$3, %rcx
	movq	56(%rsp), %rbx
	rolq	$45, %rbx
	movq	192(%rsp), %r11
	rolq	$61, %r11
	movq	%r9, %rax
	notq	%rax
	andq	%rcx, %rax
	xorq	%r12, %rax
	movq	%rax, 48(%rsp)
	movq	%rcx, %r15
	movq	%rcx, %rdi
	notq	%r15
	andq	%rbx, %r15
	xorq	%r9, %r15
	movq	%r11, %r13
	notq	%r13
	andq	%r12, %r13
	notq	%r12
	andq	%r12, %r9
	movq	%rdx, %r12
	notq	%r12
	andq	136(%rsp), %r12
	xorq	%r10, %r12
	xorq	%rdx, %r14
	movq	%r14, 112(%rsp)
	movq	144(%rsp), %rcx
	movq	%rbx, %r14
	notq	%r14
	andq	%r11, %r14
	xorq	%rdi, %r14
	xorq	%rbx, %r13
	xorq	%r11, %r9
	movq	%r9, 40(%rsp)
	xorq	%r8, %rbp
	movq	%rbp, 72(%rsp)
	movq	120(%rsp), %rdx
	rolq	$27, %rdx
	movq	%rdx, 120(%rsp)
	rolq	$36, %rsi
	movq	%rsi, 56(%rsp)
	movq	168(%rsp), %rax
	rolq	$10, %rax
	movq	160(%rsp), %r9
	rolq	$15, %r9
	movq	128(%rsp), %rdi
	rolq	$56, %rdi
	movq	%rdi, 128(%rsp)
	movq	%rsi, %r8
	notq	%r8
	andq	%rax, %r8
	movq	%rax, %rsi
	notq	%rsi
	andq	%r9, %rsi
	movq	%rdi, %r10
	notq	%r10
	andq	%rdx, %r10
	xorq	%r9, %r10
	notq	%r9
	andq	%rdi, %r9
	xorq	%rax, %r9
	rolq	(%rsp)
	rolq	$6, %rcx
	movq	152(%rsp), %rdi
	rolq	$25, %rdi
	movq	8(%rsp), %rax
	rolq	$8, %rax
	movq	%rax, 8(%rsp)
	movq	200(%rsp), %rbx
	rolq	$18, %rbx
	movq	%rcx, %rdx
	notq	%rdx
	andq	%rdi, %rdx
	movq	%rax, %rbp
	notq	%rbp
	andq	%rbx, %rbp
	xorq	%rdi, %rbp
	movq	%rdi, %r11
	notq	%r11
	andq	%rax, %r11
	movq	%rbx, %rdi
	notq	%rdi
	movq	(%rsp), %rax
	andq	%rax, %rdi
	xorq	8(%rsp), %rdi
	xorq	%rax, %rdx
	movq	%rdx, 24(%rsp)
	xorq	%rcx, %r11
	notq	%rax
	andq	%rcx, %rax
	xorq	%rbx, %rax
	movq	%rax, (%rsp)
	movq	120(%rsp), %rax
	xorq	%rax, %r8
	movq	56(%rsp), %rcx
	xorq	%rcx, %rsi
	notq	%rax
	andq	%rcx, %rax
	xorq	128(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	208(%rsp), %rax
	movq	32(%rsp), %rcx
	xorq	216(%rsp,%rax,8), %rcx
	movq	16(%rsp), %rdx
	xorq	184(%rsp), %rdx
	movq	%rdx, 16(%rsp)
	xorq	136(%rsp), %rcx
	movq	%rcx, 32(%rsp)
	incq	%rax
	cmpq	$26, %rax
	jne	.LBB105_1
	movq	176(%rsp), %rax
	movq	%r13, 64(%rax)
	movq	40(%rsp), %rdx
	movq	%rdx, 72(%rax)
	movq	24(%rsp), %rcx
	movq	%rcx, 80(%rax)
	movq	%r11, 88(%rax)
	movq	%rbp, 96(%rax)
	movq	%rdi, 104(%rax)
	movq	(%rsp), %rdx
	movq	%rdx, 112(%rax)
	movq	%r8, 120(%rax)
	movq	%rsi, 128(%rax)
	movq	%r9, 136(%rax)
	movq	%r10, 144(%rax)
	movq	8(%rsp), %rcx
	movq	%rcx, 152(%rax)
	movq	88(%rsp), %rcx
	movq	%rcx, 160(%rax)
	movq	64(%rsp), %rcx
	movq	%rcx, 168(%rax)
	movq	80(%rsp), %rcx
	movq	%rcx, 176(%rax)
	movq	72(%rsp), %rcx
	movq	%rcx, 184(%rax)
	movq	16(%rsp), %rcx
	movq	%rcx, 192(%rax)
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rax)
	movq	96(%rsp), %rcx
	movq	%rcx, 16(%rax)
	movq	%r12, 24(%rax)
	movq	112(%rsp), %rcx
	movq	%rcx, 32(%rax)
	movq	48(%rsp), %rcx
	movq	%rcx, 40(%rax)
	movq	%r15, 48(%rax)
	movq	%r14, 56(%rax)
	movq	32(%rsp), %rcx
	movq	%rcx, (%rax)
	addq	$424, %rsp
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
.Lfunc_end105:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f, .Lfunc_end105-_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair,@function
_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair:
.Lfunc_begin106:
	.cfi_startproc
	subq	$72, %rsp
	.cfi_def_cfa_offset 80
	movq	(%rsi), %rax
	movq	8(%rsi), %rcx
	movq	16(%rsi), %r8
	movq	24(%rsi), %rsi
	movq	(%rdx), %r9
	movq	8(%rdx), %r10
	movq	16(%rdx), %r11
	movq	24(%rdx), %rdx
	movq	%rax, 8(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%r8, 24(%rsp)
	movq	%rsi, 32(%rsp)
	movq	%r9, 40(%rsp)
	movq	%r10, 48(%rsp)
	movq	%r11, 56(%rsp)
	movq	%rdx, 64(%rsp)
	leaq	8(%rsp), %rsi
	callq	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_
	addq	$72, %rsp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end106:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair, .Lfunc_end106-_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms:
.Lfunc_begin107:
	.cfi_startproc
	cmpq	$676, %rdi
	ja	.LBB107_1
	shlq	$4, %rdi
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20(%rip), %rax
	movq	(%rdi,%rax), %rcx
	movq	8(%rdi,%rax), %rax
	leaq	(%rax,%rcx), %rdx
	cmpq	%rcx, %rdx
	setae	%sil
	cmpq	$1714, %rdx
	setb	%dil
	shlq	$5, %rcx
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21(%rip), %r8
	addq	%rcx, %r8
	xorl	%edx, %edx
	testb	%dil, %sil
	cmovneq	%rax, %rdx
	movl	$8, %eax
	cmovneq	%r8, %rax
	retq
.LBB107_1:
	movl	$8, %eax
	xorl	%edx, %edx
	retq
.Lfunc_end107:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms, .Lfunc_end107-_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point:
.Lfunc_begin108:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	pushq	%rax
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	xorl	%eax, %eax
	subq	%rdi, %r8
	cmovbq	%rax, %r8
	leaq	(%r8,%rcx), %rbx
	cmpq	%rcx, %rbx
	setb	%r10b
	cmpq	$69, %rbx
	setae	%r11b
	orb	%r10b, %r11b
	jne	.LBB108_9
	leaq	(%rcx,%rcx,2), %rax
	leaq	(%r9,%rax,8), %rax
	testq	%rcx, %rcx
	je	.LBB108_8
	cmpq	$1, %rcx
	jne	.LBB108_4
	xorl	%r10d, %r10d
	jmp	.LBB108_7
.LBB108_4:
	movl	%ecx, %r11d
	andl	$62, %r11d
	movl	$24, %r14d
	xorl	%r10d, %r10d
	.p2align	4
.LBB108_5:
	movq	-8(%rdx,%r14), %r15
	movq	%r15, -8(%r9,%r14)
	movq	-24(%rdx,%r14), %r15
	movq	-16(%rdx,%r14), %r12
	movq	%r12, -16(%r9,%r14)
	movq	%r15, -24(%r9,%r14)
	addq	$2, %r10
	movq	(%rdx,%r14), %r15
	movq	8(%rdx,%r14), %r12
	movq	%r15, (%r9,%r14)
	movq	%r12, 8(%r9,%r14)
	movq	16(%rdx,%r14), %r15
	movq	%r15, 16(%r9,%r14)
	addq	$48, %r14
	cmpq	%r10, %r11
	jne	.LBB108_5
	testb	$1, %cl
	je	.LBB108_8
.LBB108_7:
	shlq	$3, %r10
	leaq	(%r10,%r10,2), %rcx
	movq	16(%rdx,%rcx), %r10
	movq	%r10, 16(%r9,%rcx)
	movq	(%rdx,%rcx), %r10
	movq	8(%rdx,%rcx), %rdx
	movq	%rdx, 8(%r9,%rcx)
	movq	%r10, (%r9,%rcx)
.LBB108_8:
	movl	%edi, %ecx
	shrq	%cl, %rsi
	xorl	%ecx, %ecx
	cmpq	$64, %rdi
	cmovbq	%rsi, %rcx
	movq	%rcx, %rdi
	movq	%rax, %rsi
	movq	%r8, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point
	movl	$1, %eax
.LBB108_9:
	movq	%rbx, %rdx
	addq	$8, %rsp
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
.Lfunc_end108:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point, .Lfunc_end108-_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout:
.Lfunc_begin109:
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
	subq	$2152, %rsp
	.cfi_def_cfa_offset 2208
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r14
	leaq	-1(%rdi), %rax
	movq	%rdi, %rdx
	xorq	%rax, %rdx
	cmpq	%rax, %rdx
	jbe	.LBB109_17
	movq	%rsi, %rbx
	movq	%rcx, %r13
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	addq	$-5, %rax
	cmpq	$-4, %rax
	setae	%cl
	leaq	-1(%rbx), %rdx
	cmpq	$30, %rdx
	setae	%dl
	orb	%cl, %dl
	jne	.LBB109_17
	movq	(%r14), %r12
	cmpq	$1073741824, %r12
	ja	.LBB109_17
	movq	8(%r14), %rbp
	cmpq	$1073741824, %rbp
	ja	.LBB109_17
	movq	16(%r14), %r15
	cmpq	$1073741824, %r15
	ja	.LBB109_17
	movq	24(%r14), %r8
	cmpq	$1073741824, %r8
	ja	.LBB109_17
	movq	32(%r14), %rdi
	cmpq	$1073741824, %rdi
	ja	.LBB109_17
	movq	40(%r14), %rsi
	cmpq	$1073741825, %rsi
	setae	%cl
	cmpl	$31, %eax
	setae	%dl
	orb	%cl, %dl
	jne	.LBB109_17
	movq	%rbx, (%r13)
	movq	%rax, 8(%r13)
	xorl	%ecx, %ecx
	movq	%rsi, 16(%rsp)
	movq	%rdi, 8(%rsp)
	movq	%r12, %rdi
	subq	$1, %rdi
	cmovbq	%rcx, %rdi
	movq	%rax, 24(%rsp)
	movq	%r8, (%rsp)
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	movq	%rax, 32(%r13)
	movq	%r12, 80(%r13)
	movq	%rbp, %rdi
	subq	$1, %rdi
	movl	$0, %eax
	cmovbq	%rax, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	movq	%rax, 40(%r13)
	movq	%rbp, 88(%r13)
	movq	%r15, %rdi
	subq	$1, %rdi
	movl	$0, %r12d
	cmovbq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	movq	%rax, 48(%r13)
	movq	%r15, 96(%r13)
	movq	(%rsp), %r15
	movq	%r15, %rdi
	subq	$1, %rdi
	cmovbq	%r12, %rdi
	xorl	%r12d, %r12d
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	movq	%rax, 56(%r13)
	movq	%r15, 104(%r13)
	movq	8(%rsp), %r15
	movq	%r15, %rdi
	subq	$1, %rdi
	cmovbq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	movq	%rax, 64(%r13)
	movq	%r15, 112(%r13)
	movq	16(%rsp), %r15
	movq	%r15, %rdi
	subq	$1, %rdi
	cmovbq	%r12, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	cmpq	$10, %rax
	movl	$9, %ecx
	cmovaeq	%rax, %rcx
	movq	%rcx, 72(%r13)
	movq	%r15, 120(%r13)
	leaq	56(%rsp), %r12
	movq	%r12, %rdi
	movq	%rbx, %rsi
	movq	24(%rsp), %rdx
	leaq	32(%r13), %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas
	leaq	128(%r13), %rdx
	leaq	32(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of
	movq	32(%rsp), %rax
	cmpq	$1, %rax
	jne	.LBB109_18
	movq	40(%rsp), %rcx
	movq	48(%rsp), %rdx
	movq	%rcx, 16(%r13)
	movq	%rdx, 24(%r13)
	jmp	.LBB109_18
.LBB109_17:
	xorl	%eax, %eax
.LBB109_18:
	addq	$2152, %rsp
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
.Lfunc_end109:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout, .Lfunc_end109-_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas:
.Lfunc_begin110:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r12
	.cfi_def_cfa_offset 32
	pushq	%rbx
	.cfi_def_cfa_offset 40
	subq	$2104, %rsp
	.cfi_def_cfa_offset 2144
	.cfi_offset %rbx, -40
	.cfi_offset %r12, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rcx, %r14
	movq	%rdx, %r15
	movq	%rsi, %r12
	movq	%rdi, %rbx
	leaq	576(%rsp), %rdi
	movl	$1528, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%r12, 8(%rsp)
	movq	%r12, 16(%rsp)
	movq	%r12, 24(%rsp)
	movq	%r12, 32(%rsp)
	movq	%r15, 40(%rsp)
	movq	40(%r14), %rax
	addq	$6, %rax
	movq	%rax, 48(%rsp)
	movq	(%r14), %rax
	movq	%rax, 56(%rsp)
	movq	%rax, 64(%rsp)
	movq	%rax, 72(%rsp)
	movq	%rax, 80(%rsp)
	movq	%rax, 88(%rsp)
	movq	%rax, 96(%rsp)
	movq	%rax, 104(%rsp)
	movq	%rax, 112(%rsp)
	movq	%rax, 120(%rsp)
	movq	%rax, 128(%rsp)
	movq	%rax, 136(%rsp)
	movq	%rax, 144(%rsp)
	movq	%rax, 152(%rsp)
	movq	%rax, 160(%rsp)
	movq	%rax, 168(%rsp)
	movq	8(%r14), %rax
	movq	%rax, 176(%rsp)
	movq	%rax, 184(%rsp)
	movq	%rax, 192(%rsp)
	movq	%rax, 200(%rsp)
	movq	%rax, 208(%rsp)
	movq	%rax, 216(%rsp)
	movq	%rax, 224(%rsp)
	movq	%rax, 232(%rsp)
	movq	%rax, 240(%rsp)
	movq	%rax, 248(%rsp)
	movq	%rax, 256(%rsp)
	movq	%rax, 264(%rsp)
	movq	%rax, 272(%rsp)
	movq	%rax, 280(%rsp)
	movq	%rax, 288(%rsp)
	movq	16(%r14), %rax
	movq	%rax, 296(%rsp)
	movq	%rax, 304(%rsp)
	movq	%rax, 312(%rsp)
	movq	%rax, 320(%rsp)
	movq	%rax, 328(%rsp)
	movq	%rax, 336(%rsp)
	movq	%rax, 344(%rsp)
	movq	%rax, 352(%rsp)
	movq	24(%r14), %rax
	movq	%rax, 360(%rsp)
	movq	%rax, 368(%rsp)
	movq	%rax, 376(%rsp)
	movq	%rax, 384(%rsp)
	movq	%rax, 392(%rsp)
	movq	%rax, 400(%rsp)
	movq	%rax, 408(%rsp)
	movq	%rax, 416(%rsp)
	movq	%rax, 424(%rsp)
	movq	%rax, 432(%rsp)
	movq	%rax, 440(%rsp)
	movq	%rax, 448(%rsp)
	movq	%rax, 456(%rsp)
	movq	32(%r14), %rax
	movq	%rax, 464(%rsp)
	movq	%rax, 472(%rsp)
	movq	%rax, 480(%rsp)
	movq	%rax, 488(%rsp)
	movq	%rax, 496(%rsp)
	movq	%rax, 504(%rsp)
	movq	%rax, 512(%rsp)
	movq	%rax, 520(%rsp)
	movq	%rax, 528(%rsp)
	movq	%rax, 536(%rsp)
	movq	%rax, 544(%rsp)
	movq	%rax, 552(%rsp)
	movq	%rax, 560(%rsp)
	movq	%rax, 568(%rsp)
	movq	40(%r14), %rax
	movl	$78, %ecx
	.p2align	4
.LBB110_1:
	movq	%rax, -48(%rsp,%rcx,8)
	movq	%rax, -40(%rsp,%rcx,8)
	movq	%rax, -32(%rsp,%rcx,8)
	movq	%rax, -24(%rsp,%rcx,8)
	movq	%rax, -16(%rsp,%rcx,8)
	movq	%rax, -8(%rsp,%rcx,8)
	movq	%rax, (%rsp,%rcx,8)
	cmpq	$262, %rcx
	je	.LBB110_3
	movq	%rax, 8(%rsp,%rcx,8)
	addq	$8, %rcx
	jmp	.LBB110_1
.LBB110_3:
	leaq	8(%rsp), %rsi
	movl	$2096, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	addq	$2104, %rsp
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
.Lfunc_end110:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas, .Lfunc_end110-_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of:
.Lfunc_begin111:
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
	subq	$360, %rsp
	.cfi_def_cfa_offset 4512
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rsi, %r12
	movq	%rdi, %rbx
	leaq	792(%rsp), %rdi
	xorl	%r14d, %r14d
	movq	memset@GOTPCREL(%rip), %r13
	movl	$784, %edx
	xorl	%esi, %esi
	callq	*%r13
	leaq	8(%rsp), %rdi
	movl	$784, %edx
	xorl	%esi, %esi
	callq	*%r13
	movl	$2096, %eax
	movl	$1, %ecx
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rbp
	jmp	.LBB111_2
	.p2align	4
.LBB111_1:
	addq	$2, %rcx
	addq	$-16, %rax
	je	.LBB111_9
.LBB111_2:
	cmpb	$0, -1(%rcx,%rbp)
	jne	.LBB111_5
	cmpq	$98, %r14
	jae	.LBB111_31
	leaq	-1(%rcx), %rdx
	movq	-8(%r12,%rcx,8), %rsi
	movq	%rdx, 792(%rsp,%r14,8)
	movq	%rsi, 8(%rsp,%r14,8)
	incq	%r14
.LBB111_5:
	cmpb	$0, (%rcx,%rbp)
	jne	.LBB111_1
	cmpq	$97, %r14
	ja	.LBB111_31
	movq	(%r12,%rcx,8), %rdx
	movq	%rcx, 792(%rsp,%r14,8)
	movq	%rdx, 8(%rsp,%r14,8)
	incq	%r14
	jmp	.LBB111_1
.LBB111_9:
	leaq	1576(%rsp), %rdi
	movl	$784, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	cmpq	$99, %r14
	jae	.LBB111_31
	leaq	8(%rsp), %rdi
	leaq	1576(%rsp), %rdx
	movl	$98, %ecx
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets
	cmpq	$1, %rax
	jne	.LBB111_31
	movq	%rdx, %r13
	leaq	2360(%rsp), %rdi
	movl	$2096, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	testq	%r14, %r14
	je	.LBB111_15
	xorl	%eax, %eax
	.p2align	4
.LBB111_13:
	movq	792(%rsp,%rax,8), %rcx
	cmpq	$262, %rcx
	jae	.LBB111_31
	movq	1576(%rsp,%rax,8), %rdx
	incq	%rax
	movq	%rdx, 2360(%rsp,%rcx,8)
	cmpq	%rax, %r14
	jne	.LBB111_13
.LBB111_15:
	addq	$40, %r15
	movl	$1, %eax
	jmp	.LBB111_18
	.p2align	4
.LBB111_16:
	movq	(%r12,%rax,8), %rcx
	movq	2360(%rsp,%rax,8), %rdx
	movl	$1, %esi
.LBB111_17:
	movq	%rsi, -16(%r15)
	movq	%rcx, -8(%r15)
	movq	%rdx, (%r15)
	addq	$2, %rax
	addq	$48, %r15
	cmpq	$263, %rax
	je	.LBB111_24
.LBB111_18:
	cmpb	$0, -1(%rax,%rbp)
	je	.LBB111_20
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	jmp	.LBB111_21
	.p2align	4
.LBB111_20:
	movq	-8(%r12,%rax,8), %rcx
	movq	2352(%rsp,%rax,8), %rdx
	movl	$1, %esi
.LBB111_21:
	movq	%rsi, -40(%r15)
	movq	%rcx, -32(%r15)
	movq	%rdx, -24(%r15)
	cmpb	$0, (%rax,%rbp)
	je	.LBB111_16
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	jmp	.LBB111_17
.LBB111_24:
	cmpq	$17, %r13
	movl	$16, %eax
	cmovaeq	%r13, %rax
	shlq	$3, %r14
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB111_25:
	cmpq	%rsi, %r14
	je	.LBB111_28
	movq	8(%rsp,%rsi), %rcx
	cmpq	$64, %rcx
	jae	.LBB111_31
	movl	$1, %edi
	shlq	%cl, %rdi
	addq	$8, %rsi
	addq	%rdi, %rdx
	jae	.LBB111_25
	jmp	.LBB111_31
.LBB111_28:
	leaq	-6(%rax), %rcx
	cmpq	$64, %rcx
	jae	.LBB111_31
	movq	$-1, %rsi
	shlq	%cl, %rsi
	notq	%rsi
	addq	%rsi, %rdx
	jb	.LBB111_31
	shrq	%cl, %rdx
	movq	%rax, 8(%rbx)
	movq	%rdx, 16(%rbx)
	movq	$1, (%rbx)
	jmp	.LBB111_32
.LBB111_31:
	movq	$0, (%rbx)
.LBB111_32:
	addq	$4456, %rsp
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
.Lfunc_end111:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of, .Lfunc_end111-_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets:
.Lfunc_begin112:
	.cfi_startproc
	cmpq	%rsi, %rcx
	jae	.LBB112_3
	xorl	%eax, %eax
	retq
.LBB112_3:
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
	subq	$792, %rsp
	.cfi_def_cfa_offset 848
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbx
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	leaq	8(%rsp), %r13
	movl	$784, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	leaq	(,%r15,8), %rbp
	testq	%r15, %r15
	je	.LBB112_6
	leaq	-8(%rbp), %rcx
	movq	%rcx, %rdx
	shrq	$3, %rdx
	incq	%rdx
	movl	%edx, %eax
	andl	$7, %eax
	cmpq	$56, %rcx
	jae	.LBB112_7
	xorl	%ecx, %ecx
	jmp	.LBB112_10
.LBB112_6:
	leaq	8(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	xorl	%ecx, %ecx
	jmp	.LBB112_13
.LBB112_7:
	andq	$-8, %rdx
	leaq	8(%rsp), %r13
	xorl	%ecx, %ecx
	.p2align	4
.LBB112_8:
	movq	%rcx, %rsi
	movq	%rcx, (%r13)
	incq	%rcx
	movq	%rcx, 8(%r13)
	leaq	2(%rsi), %rcx
	movq	%rcx, 16(%r13)
	leaq	3(%rsi), %rcx
	movq	%rcx, 24(%r13)
	leaq	4(%rsi), %rcx
	movq	%rcx, 32(%r13)
	leaq	5(%rsi), %rcx
	movq	%rcx, 40(%r13)
	leaq	6(%rsi), %rcx
	movq	%rcx, 48(%r13)
	leaq	8(%rsi), %rcx
	addq	$7, %rsi
	movq	%rsi, 56(%r13)
	addq	$64, %r13
	cmpq	%rdx, %rcx
	jne	.LBB112_8
	testq	%rax, %rax
	je	.LBB112_12
.LBB112_10:
	xorl	%edx, %edx
	.p2align	4
.LBB112_11:
	leaq	(%rcx,%rdx), %rsi
	movq	%rsi, (%r13,%rdx,8)
	incq	%rdx
	cmpq	%rdx, %rax
	jne	.LBB112_11
.LBB112_12:
	leaq	8(%rsp), %rdi
	movq	%r15, %rsi
	movq	%r12, %rdx
	movq	%r15, %rcx
.LBB112_13:
	callq	_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_
	xorl	%eax, %eax
	xorl	%esi, %esi
	xorl	%edx, %edx
	jmp	.LBB112_14
	.p2align	4
.LBB112_17:
	xorl	%ecx, %ecx
.LBB112_19:
	movl	$1, %edi
	shlq	%cl, %rdi
	addq	$8, %rsi
	addq	%rdi, %rdx
	jb	.LBB112_20
.LBB112_14:
	cmpq	%rsi, %rbp
	je	.LBB112_22
	movq	8(%rsp,%rsi), %rcx
	cmpq	%rbx, %rcx
	jae	.LBB112_20
	movq	%rdx, (%r14,%rcx,8)
	cmpq	%r15, %rcx
	jae	.LBB112_17
	movq	(%r12,%rcx,8), %rcx
	cmpq	$63, %rcx
	jbe	.LBB112_19
.LBB112_20:
	jmp	.LBB112_21
.LBB112_22:
	xorl	%edi, %edi
	subq	$1, %rdx
	cmovaeq	%rdx, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	movq	%rax, %rdx
	movl	$1, %eax
.LBB112_21:
	addq	$792, %rsp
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
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
	retq
.Lfunc_end112:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets, .Lfunc_end112-_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes:
.Lfunc_begin113:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$240, %rsp
	.cfi_def_cfa_offset 288
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, %r12
	leaq	48(%rsp), %r13
	xorl	%r14d, %r14d
	movl	$192, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$8, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB113_14
	movq	64(%rsp), %rax
	orq	56(%rsp), %rax
	jne	.LBB113_13
	movq	88(%rsp), %rax
	orq	80(%rsp), %rax
	jne	.LBB113_13
	movq	112(%rsp), %rax
	orq	104(%rsp), %rax
	jne	.LBB113_13
	movq	136(%rsp), %rax
	orq	128(%rsp), %rax
	jne	.LBB113_13
	movq	160(%rsp), %rax
	orq	152(%rsp), %rax
	jne	.LBB113_13
	movq	184(%rsp), %rax
	orq	176(%rsp), %rax
	jne	.LBB113_13
	movq	208(%rsp), %rax
	orq	200(%rsp), %rax
	jne	.LBB113_13
	movq	232(%rsp), %rax
	orq	224(%rsp), %rax
	jne	.LBB113_13
	movq	48(%rsp), %rsi
	movq	72(%rsp), %rax
	movq	96(%rsp), %rcx
	movq	120(%rsp), %rdx
	movq	144(%rsp), %rdi
	movq	168(%rsp), %r8
	movq	192(%rsp), %r9
	movq	%rax, (%rsp)
	movq	%rcx, 8(%rsp)
	movq	%rdx, 16(%rsp)
	movq	%rdi, 24(%rsp)
	movq	%r8, 32(%rsp)
	movq	%r9, 40(%rsp)
	movq	216(%rsp), %r12
	leaq	-1(%r12), %rax
	cmpq	$3, %rax
	ja	.LBB113_17
	movq	%rsp, %rdx
	movq	%r15, %rdi
	movq	%rbx, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout
	testb	%al, %al
	je	.LBB113_17
	movq	16(%rbx), %rax
	addq	$-16, %rax
	xorl	%r14d, %r14d
	cmpq	$17, %rax
	setb	%r14b
	jmp	.LBB113_15
.LBB113_13:
	xorl	%r14d, %r14d
.LBB113_14:
.LBB113_15:
	movq	%r14, %rax
	movq	%r12, %rdx
	addq	$240, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.LBB113_17:
	.cfi_def_cfa_offset 288
	xorl	%r14d, %r14d
	jmp	.LBB113_15
.Lfunc_end113:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes, .Lfunc_end113-_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate:
.Lfunc_begin114:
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
	subq	$136, %rsp
	.cfi_def_cfa_offset 192
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, 64(%rsp)
	movq	%rdi, 56(%rsp)
	movq	%rdx, 72(%rsp)
	testq	%rdx, %rdx
	je	.LBB114_1
	movq	%r8, %r14
	movq	%rcx, %r15
	xorl	%ecx, %ecx
	leaq	32(%rsp), %r12
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%r13d, %r13d
	jmp	.LBB114_3
	.p2align	4
.LBB114_8:
	movq	80(%rsp), %rsi
	xorq	8(%rsp), %rsi
	movq	88(%rsp), %rdx
	xorq	16(%rsp), %rdx
	movq	96(%rsp), %rcx
	xorq	24(%rsp), %rcx
	incq	%r13
	cmpq	72(%rsp), %r13
	je	.LBB114_9
.LBB114_3:
	movq	%rsi, 80(%rsp)
	movq	%rdx, 88(%rsp)
	movq	%rcx, 96(%rsp)
	movq	%r13, %rax
	shlq	$5, %rax
	movq	64(%rsp), %rsi
	movzwl	(%rsi,%rax), %ebp
	cmpq	$3, %rbp
	setae	%cl
	leaq	2(%rsi,%rax), %rbx
	movl	$2, %edx
	cmovaeq	%rdx, %rbx
	movq	24(%rsi,%rax), %rdx
	movq	%rdx, 24(%rsp)
	movq	8(%rsi,%rax), %rdx
	movq	16(%rsi,%rax), %rax
	movq	%rax, 16(%rsp)
	movq	%rdx, 8(%rsp)
	testl	$32767, %ebp
	sete	%al
	orb	%cl, %al
	je	.LBB114_4
	jmp	.LBB114_8
	.p2align	4
.LBB114_6:
	leaq	(%rax,%rax,2), %rax
	movq	16(%r15,%rax,8), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%r15,%rax,8), %rcx
	movq	8(%r15,%rax,8), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
.LBB114_7:
	leaq	8(%rsp), %rdi
	leaq	104(%rsp), %rsi
	movq	%r12, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	addq	$2, %rbx
	decq	%rbp
	je	.LBB114_8
.LBB114_4:
	movq	24(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 112(%rsp)
	movq	%rax, 104(%rsp)
	movq	%rbx, 128(%rsp)
	movzwl	(%rbx), %eax
	cmpq	%rax, %r14
	ja	.LBB114_6
	movq	$0, 48(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	jmp	.LBB114_7
.LBB114_1:
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	xorl	%esi, %esi
.LBB114_9:
	movq	56(%rsp), %rax
	movq	%rsi, (%rax)
	movq	%rdx, 8(%rax)
	movq	%rcx, 16(%rax)
	addq	$136, %rsp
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
.Lfunc_end114:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate, .Lfunc_end114-_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase:
.Lfunc_begin115:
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
	subq	$120, %rsp
	.cfi_def_cfa_offset 176
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbx
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	leaq	72(%rsp), %r13
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	movq	$0, 64(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 48(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	movq	$0, (%rsp)
	movq	%rsp, %rbp
	movl	$3, %edx
	movq	%r13, %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	leaq	391616(%r14), %rcx
	leaq	96(%rsp), %r13
	movl	$3, %edx
	movl	$3, %r8d
	movq	%r13, %rdi
	movq	%rbp, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	addq	$32, %r15
	movq	%r12, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	movq	%rbp, %rcx
	movq	%r13, %r8
	movq	%rbx, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck
	addq	$120, %rsp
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
.Lfunc_end115:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase, .Lfunc_end115-_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms:
.Lfunc_begin116:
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
	subq	$216, %rsp
	.cfi_def_cfa_offset 272
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 40(%rsp)
	movq	%r8, 64(%rsp)
	movq	%rcx, 56(%rsp)
	movq	%rdx, 48(%rsp)
	movq	%rsi, 72(%rsp)
	movq	%rdi, (%rsp)
	movq	288(%rsp), %r13
	movq	280(%rsp), %rax
	movq	%rax, 32(%rsp)
	movl	$43352, %ebx
	addq	272(%rsp), %rbx
	xorl	%esi, %esi
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	xorl	%edi, %edi
	.p2align	4
.LBB116_1:
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12(%rip), %rax
	movq	8(%rsi,%rax), %rbp
	cmpq	$192, %rbp
	jae	.LBB116_6
	movq	%rdi, 88(%rsp)
	movq	%rsi, 96(%rsp)
	movq	%rdx, 104(%rsp)
	movq	%rcx, 112(%rsp)
	leaq	736(%r13), %r15
	movq	%rbp, 728(%r13)
	movq	72(%rsp), %rdi
	movq	%r15, %rsi
	movq	%rbp, %rdx
	callq	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	testb	%al, %al
	je	.LBB116_6
	movq	-43352(%rbx), %rdx
	leaq	-43344(%rbx), %rsi
	cmpq	$678, %rdx
	movl	$8, %r14d
	cmovaeq	%r14, %rsi
	movl	$0, %eax
	cmovaeq	%rax, %rdx
	leaq	8(%rsp), %r12
	movq	%r12, %rdi
	movq	%r15, %rcx
	movq	%rbp, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	movq	24(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 152(%rsp)
	movq	%rax, 144(%rsp)
	movq	-21680(%rbx), %rdx
	leaq	-21672(%rbx), %rsi
	cmpq	$678, %rdx
	cmovaeq	%r14, %rsi
	movl	$0, %r14d
	cmovaeq	%r14, %rdx
	movq	%r12, %rdi
	movq	%r15, %rcx
	movq	%rbp, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	movq	24(%rsp), %rax
	leaq	168(%rsp), %rcx
	movq	%rbx, %rdi
	movq	%rcx, %rbx
	movq	%rax, 16(%rcx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	%rax, (%rbx)
	movq	-8(%rdi), %rdx
	cmpq	$678, %rdx
	movl	$8, %esi
	movq	%rdi, 80(%rsp)
	cmovbq	%rdi, %rsi
	cmovaeq	%r14, %rdx
	movq	%r12, %rdi
	movq	%r15, %rcx
	movq	%rbp, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	movq	24(%rsp), %rax
	movq	%rax, 40(%rbx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 32(%rbx)
	movq	%rax, 24(%rbx)
	movl	$3, %edx
	movl	$3, %r8d
	movq	%r12, %rdi
	movq	48(%rsp), %rsi
	leaq	144(%rsp), %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	leaq	120(%rsp), %rdi
	movq	32(%rsp), %r14
	movq	%r14, %rsi
	movq	%r12, %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	120(%rsp), %r15
	movq	128(%rsp), %rbp
	movq	40(%rsp), %r12
	movq	136(%rsp), %rbx
	movq	(%r12), %rdx
	movq	64(%rsp), %rax
	cmpq	%rax, %rdx
	cmovaeq	%rax, %rdx
	movq	$0, (%r13)
	movq	%r13, %rdi
	movq	56(%rsp), %rsi
	callq	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	testb	%al, %al
	je	.LBB116_6
	movq	96(%rsp), %rsi
	addq	$32, %rsi
	movq	112(%rsp), %rcx
	xorq	%rbx, %rcx
	movq	104(%rsp), %rdx
	xorq	%rbp, %rdx
	movq	88(%rsp), %rdi
	xorq	%r15, %rdi
	addq	$8, %r12
	movq	%r12, 40(%rsp)
	addq	$24, %r14
	movq	%r14, 32(%rsp)
	movq	80(%rsp), %rbx
	addq	$65016, %rbx
	addq	$5320, %r13
	cmpq	$192, %rsi
	jne	.LBB116_1
	movq	(%rsp), %rax
	movq	%rdi, 8(%rax)
	movq	%rdx, 16(%rax)
	movq	%rcx, 24(%rax)
	movq	$1, (%rax)
	jmp	.LBB116_7
.LBB116_6:
	movq	(%rsp), %rax
	movq	$0, (%rax)
.LBB116_7:
	addq	$216, %rsp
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
.Lfunc_end116:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms, .Lfunc_end116-_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights:
.Lfunc_begin117:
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
	subq	$344, %rsp
	.cfi_def_cfa_offset 400
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, 160(%rsp)
	movq	%rdx, 88(%rsp)
	movq	%rdi, 80(%rsp)
	movq	$0, 216(%rsp)
	movq	$0, 208(%rsp)
	movq	$1, 200(%rsp)
	movq	$1, 224(%rsp)
	movq	$0, 232(%rsp)
	movq	$0, 240(%rsp)
	movq	$1, 248(%rsp)
	movq	$0, 256(%rsp)
	movq	$0, 264(%rsp)
	movq	$1, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$1, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 312(%rsp)
	movq	$1, 320(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 336(%rsp)
	testq	%r9, %r9
	je	.LBB117_5
	leaq	(%r9,%r9,2), %rax
	leaq	(%r8,%rax,8), %rax
	movq	%rax, 144(%rsp)
	movq	(%rsi), %rax
	movq	%rax, 136(%rsp)
	movq	8(%rsi), %rax
	movq	%rax, 128(%rsp)
	movq	16(%rsi), %rax
	movq	%rax, 120(%rsp)
	movq	24(%rsi), %rax
	movq	%rax, 112(%rsp)
	movq	32(%rsi), %rax
	movq	%rax, 104(%rsp)
	movq	40(%rsi), %rax
	movq	%rax, 96(%rsp)
	xorl	%ecx, %ecx
	xorl	%r10d, %r10d
	movq	%r8, 152(%rsp)
	jmp	.LBB117_2
	.p2align	4
.LBB117_4:
	movq	(%r8,%rcx), %r15
	xorq	%r15, %rbp
	cmpq	136(%rsp), %r10
	movq	%r15, %rax
	cmovbq	%rbp, %rax
	movq	%rcx, 72(%rsp)
	movq	%r13, %rcx
	cmovbq	%r14, %rcx
	movq	%r9, %rdx
	cmovbq	%rsi, %rdx
	movq	%rsi, %rbx
	movq	%rsi, 176(%rsp)
	movq	72(%rsp), %rsi
	leaq	(%r8,%rsi), %rsi
	movq	%rsi, 192(%rsp)
	movq	%rax, 32(%rsp)
	movq	%rcx, 40(%rsp)
	movq	%rdx, 48(%rsp)
	leaq	8(%rsp), %rdi
	leaq	200(%rsp), %rsi
	leaq	32(%rsp), %rdx
	movq	%r9, %r12
	movq	%r10, 56(%rsp)
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rax, 200(%rsp)
	movq	56(%rsp), %rax
	cmpq	128(%rsp), %rax
	movq	%r15, %rax
	cmovbq	%rbp, %rax
	movq	%rcx, 208(%rsp)
	movq	%r13, %rcx
	movq	%r14, 168(%rsp)
	cmovbq	%r14, %rcx
	movq	24(%rsp), %rdx
	movq	%r12, %rsi
	movq	%r12, 64(%rsp)
	cmovbq	%rbx, %rsi
	movq	%rdx, 216(%rsp)
	movq	%rax, 32(%rsp)
	movq	%rcx, 40(%rsp)
	movq	%rsi, 48(%rsp)
	leaq	8(%rsp), %rdi
	leaq	224(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	32(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	8(%rsp), %rax
	movq	56(%rsp), %rcx
	cmpq	120(%rsp), %rcx
	movq	%r15, %rcx
	cmovbq	%rbp, %rcx
	movq	16(%rsp), %rdx
	movq	%r13, %rsi
	cmovbq	%r14, %rsi
	movq	%rdx, 8(%rbx)
	movq	%r12, %rdx
	movq	176(%rsp), %r12
	cmovbq	%r12, %rdx
	movq	%rax, (%rbx)
	movq	%rcx, 32(%rsp)
	movq	%rsi, 40(%rsp)
	movq	%rdx, 48(%rsp)
	leaq	8(%rsp), %rdi
	leaq	248(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	32(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	8(%rsp), %rax
	movq	56(%rsp), %rcx
	cmpq	112(%rsp), %rcx
	movq	%r15, %r14
	movq	%r15, 184(%rsp)
	movq	%r15, %rcx
	cmovbq	%rbp, %rcx
	movq	16(%rsp), %rdx
	movq	%r13, %rsi
	movq	%r13, %r15
	movq	168(%rsp), %r13
	cmovbq	%r13, %rsi
	movq	%rdx, 8(%rbx)
	movq	64(%rsp), %rdx
	cmovbq	%r12, %rdx
	movq	%rax, (%rbx)
	movq	%rcx, 32(%rsp)
	movq	%rsi, 40(%rsp)
	movq	%rdx, 48(%rsp)
	leaq	8(%rsp), %rdi
	leaq	272(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	32(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	8(%rsp), %rax
	movq	56(%rsp), %rcx
	cmpq	104(%rsp), %rcx
	movq	%r14, %rcx
	cmovbq	%rbp, %rcx
	movq	16(%rsp), %rdx
	movq	%r15, %rsi
	movq	%r15, %r14
	cmovbq	%r13, %rsi
	movq	%rdx, 8(%rbx)
	movq	64(%rsp), %r15
	movq	%r15, %rdx
	cmovbq	%r12, %rdx
	movq	%rax, (%rbx)
	movq	%rcx, 32(%rsp)
	movq	%rsi, 40(%rsp)
	movq	%rdx, 48(%rsp)
	leaq	8(%rsp), %rdi
	leaq	296(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	32(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	56(%rsp), %rcx
	cmpq	96(%rsp), %rcx
	cmovaeq	184(%rsp), %rbp
	cmovbq	%r13, %r14
	cmovbq	%r12, %r15
	movq	%rax, (%rbx)
	movq	%rbp, 32(%rsp)
	movq	%r14, 40(%rsp)
	movq	%r15, 48(%rsp)
	leaq	8(%rsp), %rdi
	leaq	320(%rsp), %rbx
	movq	%rbx, %rsi
	leaq	32(%rsp), %rdx
	callq	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	movq	56(%rsp), %r10
	movq	152(%rsp), %r8
	movq	24(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 8(%rbx)
	movq	72(%rsp), %rcx
	movq	%rax, (%rbx)
	addq	$24, %rcx
	movq	192(%rsp), %rax
	addq	$24, %rax
	incq	%r10
	cmpq	144(%rsp), %rax
	je	.LBB117_5
.LBB117_2:
	movq	8(%r8,%rcx), %r13
	movq	16(%r8,%rcx), %r9
	movl	$1, %ebp
	movq	%r13, %r14
	movq	%r9, %rsi
	cmpq	160(%rsp), %r10
	jae	.LBB117_4
	movq	88(%rsp), %rax
	movq	(%rax,%rcx), %rbp
	xorq	$1, %rbp
	movq	8(%rax,%rcx), %r14
	xorq	%r13, %r14
	movq	16(%rax,%rcx), %rsi
	xorq	%r9, %rsi
	jmp	.LBB117_4
.LBB117_5:
	leaq	200(%rsp), %rsi
	movl	$144, %edx
	movq	80(%rsp), %rdi
	callq	*memcpy@GOTPCREL(%rip)
	addq	$344, %rsp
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
.Lfunc_end117:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights, .Lfunc_end117-_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck:
.Lfunc_begin118:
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
	subq	$920, %rsp
	.cfi_def_cfa_offset 976
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 16(%rsp)
	movq	%r8, %r14
	movq	%rcx, 8(%rsp)
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, %rbp
	movq	(%rsi), %r13
	movq	8(%rsi), %rax
	movq	16(%rsi), %rcx
	movq	24(%rsi), %rdx
	movq	32(%rsi), %rsi
	movq	40(%r15), %rdi
	cmpq	%r13, %rax
	cmovaq	%rax, %r13
	cmpq	%r13, %rcx
	cmovaq	%rcx, %r13
	cmpq	%r13, %rdx
	cmovaq	%rdx, %r13
	cmpq	%r13, %rsi
	cmovaq	%rsi, %r13
	cmpq	%r13, %rdi
	cmovaq	%rdi, %r13
	leaq	200(%rsp), %rdi
	xorl	%r12d, %r12d
	movl	$720, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	cmpq	$30, %r13
	ja	.LBB118_8
	leaq	56(%rsp), %r12
	leaq	200(%rsp), %r8
	movl	$4, %ecx
	movq	%r12, %rdi
	movq	%rbp, %rsi
	movq	%r14, %rdx
	movq	%r13, %r9
	callq	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	cmpl	$1, 56(%rsp)
	jne	.LBB118_7
	movq	%r12, %r9
	movq	%r13, %rax
	shrq	%rax
	je	.LBB118_5
	leaq	216(%rsp), %rcx
	leaq	(,%r13,2), %rdx
	addq	%r13, %rdx
	leaq	(%rsp,%rdx,8), %rdx
	addq	$192, %rdx
	.p2align	4
.LBB118_4:
	movq	-16(%rcx), %rsi
	movq	-16(%rdx), %rdi
	movq	%rdi, -16(%rcx)
	movq	%rsi, -16(%rdx)
	movq	-8(%rcx), %rsi
	movq	-8(%rdx), %rdi
	movq	%rdi, -8(%rcx)
	movq	%rsi, -8(%rdx)
	movq	(%rcx), %rsi
	movq	(%rdx), %rdi
	movq	%rdi, (%rcx)
	movq	%rsi, (%rdx)
	addq	$24, %rcx
	addq	$-24, %rdx
	decq	%rax
	jne	.LBB118_4
.LBB118_5:
	movq	64(%rsp), %rax
	movq	%rax, (%rsp)
	movq	72(%rsp), %r12
	movq	80(%rsp), %r14
	movq	390096(%rbx), %rax
	leaq	390104(%rbx), %rsi
	xorl	%ecx, %ecx
	cmpq	$64, %rax
	movl	$8, %edx
	cmovbq	%rsi, %rdx
	cmovbq	%rax, %rcx
	leaq	200(%rsp), %r8
	movq	%r9, %rdi
	movq	%r15, %rsi
	movq	%r13, %r9
	callq	_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights
	subq	$8, %rsp
	.cfi_adjust_cfa_offset 8
	leaq	32(%rsp), %rdi
	movq	%rbp, %rsi
	movq	16(%rsp), %rdx
	leaq	208(%rsp), %rcx
	movq	%r13, %r8
	movq	%r15, %r9
	pushq	24(%rsp)
	.cfi_adjust_cfa_offset 8
	leaq	72(%rsp), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	pushq	%rbx
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms
	addq	$32, %rsp
	.cfi_adjust_cfa_offset -32
	cmpb	$0, 24(%rsp)
	je	.LBB118_7
	movq	(%rsp), %rax
	xorq	32(%rsp), %rax
	xorq	40(%rsp), %r12
	orq	%rax, %r12
	xorq	48(%rsp), %r14
	orq	%r12, %r14
	sete	%r12b
	jmp	.LBB118_8
.LBB118_7:
	xorl	%r12d, %r12d
.LBB118_8:
	movl	%r12d, %eax
	addq	$920, %rsp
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
.Lfunc_end118:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck, .Lfunc_end118-_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims:
.Lfunc_begin119:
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
	subq	$24, %rsp
	.cfi_def_cfa_offset 80
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, 16(%rsp)
	movq	728(%rdi), %rax
	movq	%rdi, 8(%rsp)
	leaq	736(%rdi), %r12
	leaq	(,%rax,8), %rcx
	xorl	%r14d, %r14d
	cmpq	$192, %rax
	movl	$8, %r15d
	cmovaeq	%r15, %r12
	leaq	(%rcx,%rcx,2), %rax
	cmovbq	%rax, %r14
	testq	%r14, %r14
	je	.LBB119_1
	movq	8(%rsp), %rax
	leaq	8(%rax), %r13
	movq	(%rax), %rbp
	xorl	%ebx, %ebx
	cmpq	$31, %rbp
	cmovaeq	%r15, %r13
	cmovaeq	%rbx, %rbp
	jmp	.LBB119_32
	.p2align	4
.LBB119_34:
	leaq	6(%rbx), %rsi
	movq	16(%rsp), %rdi
	movq	%r13, %rdx
	movq	%rbp, %rcx
	movq	%r12, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB119_35
.LBB119_37:
	addq	$24, %r12
	incq	%rbx
	addq	$-24, %r14
	je	.LBB119_1
.LBB119_32:
	cmpq	$255, %rbx
	ja	.LBB119_34
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rax
	cmpb	$0, 6(%rbx,%rax)
	je	.LBB119_34
	jmp	.LBB119_37
.LBB119_1:
	movq	8(%rsp), %rcx
	movq	6048(%rcx), %rax
	addq	$6056, %rcx
	leaq	(,%rax,8), %rdx
	xorl	%ebp, %ebp
	cmpq	$192, %rax
	cmovbq	%rcx, %r15
	leaq	(%rdx,%rdx,2), %rax
	cmovbq	%rax, %rbp
	testq	%rbp, %rbp
	je	.LBB119_7
	movq	8(%rsp), %rcx
	leaq	5328(%rcx), %rax
	movq	5320(%rcx), %r12
	xorl	%r14d, %r14d
	cmpq	$31, %r12
	movl	$8, %r13d
	cmovbq	%rax, %r13
	cmovaeq	%r14, %r12
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rbx
	jmp	.LBB119_3
	.p2align	4
.LBB119_5:
	leaq	21(%r14), %rsi
	movq	16(%rsp), %rdi
	movq	%r13, %rdx
	movq	%r12, %rcx
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB119_35
.LBB119_6:
	addq	$24, %r15
	incq	%r14
	addq	$-24, %rbp
	je	.LBB119_7
.LBB119_3:
	cmpq	$240, %r14
	ja	.LBB119_5
	cmpb	$0, 21(%r14,%rbx)
	je	.LBB119_5
	jmp	.LBB119_6
.LBB119_7:
	movq	8(%rsp), %rcx
	movq	11368(%rcx), %rax
	leaq	11376(%rcx), %r12
	leaq	(,%rax,8), %rcx
	xorl	%r14d, %r14d
	cmpq	$192, %rax
	movl	$8, %r15d
	cmovaeq	%r15, %r12
	leaq	(%rcx,%rcx,2), %rax
	cmovbq	%rax, %r14
	testq	%r14, %r14
	je	.LBB119_13
	movq	8(%rsp), %rax
	leaq	10648(%rax), %r13
	movq	10640(%rax), %rbp
	xorl	%ebx, %ebx
	cmpq	$31, %rbp
	cmovaeq	%r15, %r13
	cmovaeq	%rbx, %rbp
	jmp	.LBB119_9
	.p2align	4
.LBB119_11:
	leaq	36(%rbx), %rsi
	movq	16(%rsp), %rdi
	movq	%r13, %rdx
	movq	%rbp, %rcx
	movq	%r12, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB119_35
.LBB119_12:
	addq	$24, %r12
	incq	%rbx
	addq	$-24, %r14
	je	.LBB119_13
.LBB119_9:
	cmpq	$225, %rbx
	ja	.LBB119_11
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rax
	cmpb	$0, 36(%rbx,%rax)
	je	.LBB119_11
	jmp	.LBB119_12
.LBB119_13:
	movq	8(%rsp), %rcx
	movq	16688(%rcx), %rax
	addq	$16696, %rcx
	leaq	(,%rax,8), %rdx
	xorl	%r14d, %r14d
	cmpq	$192, %rax
	cmovbq	%rcx, %r15
	leaq	(%rdx,%rdx,2), %rax
	cmovbq	%rax, %r14
	testq	%r14, %r14
	je	.LBB119_19
	movq	8(%rsp), %rcx
	leaq	15968(%rcx), %rax
	movq	15960(%rcx), %r12
	xorl	%ebp, %ebp
	cmpq	$31, %r12
	movl	$8, %r13d
	cmovbq	%rax, %r13
	cmovaeq	%rbp, %r12
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rbx
	jmp	.LBB119_15
	.p2align	4
.LBB119_17:
	leaq	44(%rbp), %rsi
	movq	16(%rsp), %rdi
	movq	%r13, %rdx
	movq	%r12, %rcx
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB119_35
.LBB119_18:
	addq	$24, %r15
	incq	%rbp
	addq	$-24, %r14
	je	.LBB119_19
.LBB119_15:
	cmpq	$217, %rbp
	ja	.LBB119_17
	cmpb	$0, 44(%rbp,%rbx)
	je	.LBB119_17
	jmp	.LBB119_18
.LBB119_19:
	movq	8(%rsp), %rcx
	movq	22008(%rcx), %rax
	leaq	22016(%rcx), %r12
	leaq	(,%rax,8), %rcx
	xorl	%r14d, %r14d
	cmpq	$192, %rax
	movl	$8, %r15d
	cmovaeq	%r15, %r12
	leaq	(%rcx,%rcx,2), %rax
	cmovbq	%rax, %r14
	testq	%r14, %r14
	je	.LBB119_25
	movq	8(%rsp), %rax
	leaq	21288(%rax), %r13
	movq	21280(%rax), %rbp
	xorl	%ebx, %ebx
	cmpq	$31, %rbp
	cmovaeq	%r15, %r13
	cmovaeq	%rbx, %rbp
	jmp	.LBB119_21
	.p2align	4
.LBB119_23:
	leaq	57(%rbx), %rsi
	movq	16(%rsp), %rdi
	movq	%r13, %rdx
	movq	%rbp, %rcx
	movq	%r12, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB119_35
.LBB119_24:
	addq	$24, %r12
	incq	%rbx
	addq	$-24, %r14
	je	.LBB119_25
.LBB119_21:
	cmpq	$204, %rbx
	ja	.LBB119_23
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rax
	cmpb	$0, 57(%rbx,%rax)
	je	.LBB119_23
	jmp	.LBB119_24
.LBB119_25:
	movq	8(%rsp), %rsi
	movq	27328(%rsi), %rax
	leaq	27336(%rsi), %rcx
	leaq	(,%rax,8), %rdx
	xorl	%r14d, %r14d
	cmpq	$192, %rax
	cmovbq	%rcx, %r15
	leaq	(%rdx,%rdx,2), %rax
	cmovbq	%rax, %r14
	movb	$1, %bpl
	testq	%r14, %r14
	je	.LBB119_36
	movq	26600(%rsi), %r12
	addq	$26608, %rsi
	xorl	%ebx, %ebx
	cmpq	$31, %r12
	movl	$8, %r13d
	cmovbq	%rsi, %r13
	cmovaeq	%rbx, %r12
	jmp	.LBB119_27
	.p2align	4
.LBB119_29:
	leaq	71(%rbx), %rsi
	movq	16(%rsp), %rdi
	movq	%r13, %rdx
	movq	%r12, %rcx
	movq	%r15, %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	testb	%al, %al
	je	.LBB119_35
.LBB119_30:
	addq	$24, %r15
	incq	%rbx
	addq	$-24, %r14
	je	.LBB119_36
.LBB119_27:
	cmpq	$190, %rbx
	ja	.LBB119_29
	leaq	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22(%rip), %rax
	cmpb	$0, 71(%rbx,%rax)
	je	.LBB119_29
	jmp	.LBB119_30
.LBB119_35:
	xorl	%ebp, %ebp
.LBB119_36:
	movl	%ebp, %eax
	addq	$24, %rsp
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
.Lfunc_end119:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims, .Lfunc_end119-_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution,@function
_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution:
.Lfunc_begin120:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r8, %rbx
	movq	%rcx, %rbp
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	movq	32(%rsi), %rsi
	movq	%r8, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes
	cmpq	$1, %rax
	jne	.LBB120_12
	movq	%rdx, %r13
	movq	%r14, (%rsp)
	movq	16(%rbx), %r14
	movq	24(%rbx), %rdx
	movq	%r12, %rdi
	movq	%r14, %rsi
	movq	%r13, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack
	testb	%al, %al
	je	.LBB120_12
	leaq	6416(%rbx), %rdx
	movq	%r12, %rdi
	movq	%r14, %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood
	testb	%al, %al
	je	.LBB120_12
	leaq	7216(%rbx), %rcx
	leaq	454136(%rbx), %r8
	movq	%r12, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	movq	%rcx, %r14
	callq	_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance
	testb	%al, %al
	je	.LBB120_12
	leaq	422216(%rbx), %rbp
	movq	%r12, %rdi
	movq	%rbx, %rsi
	movq	%r14, %rdx
	movq	%rbp, %rcx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase
	testb	%al, %al
	je	.LBB120_12
	movq	%rbp, %rdi
	leaq	454136(%rbx), %rsi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims
	testb	%al, %al
	je	.LBB120_12
	leaq	644472(%rbx), %rcx
	leaq	598784(%rbx), %r8
	movq	72(%rbx), %rsi
	movq	%r12, %rdi
	movq	%rbp, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase
	testb	%al, %al
	je	.LBB120_12
	leaq	599656(%rbx), %rsi
	leaq	601192(%rbx), %rbp
	movq	%r12, %rdi
	movq	%rbp, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch
	leaq	602752(%rbx), %rax
	leaq	606648(%rbx), %r10
	subq	$8, %rsp
	.cfi_adjust_cfa_offset 8
	movq	%r12, %rdi
	movq	%rbx, %rsi
	movq	%r13, %rdx
	movq	%rbp, %rcx
	leaq	598784(%rbx), %r8
	leaq	454136(%rbx), %r9
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	leaq	6416(%rbx), %rax
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening
	addq	$32, %rsp
	.cfi_adjust_cfa_offset -32
	testb	%al, %al
	je	.LBB120_12
	leaq	1010904(%rbx), %rax
	movq	398904(%rbx), %rcx
	leaq	398912(%rbx), %rdx
	xorl	%r8d, %r8d
	cmpq	$68, %rcx
	cmovbq	%rcx, %r8
	movl	$8, %ecx
	cmovbq	%rdx, %rcx
	leaq	814296(%rbx), %r9
	subq	$8, %rsp
	.cfi_adjust_cfa_offset 8
	leaq	16(%rsp), %rdi
	movq	%r15, %rsi
	movq	8(%rsp), %rdx
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpl	$1, 8(%rsp)
	jne	.LBB120_12
	movq	16(%rsp), %rcx
	xorl	%eax, %eax
	cmpq	400520(%rbx), %rcx
	jne	.LBB120_13
	movq	400528(%rbx), %rcx
	cmpq	%rcx, 24(%rsp)
	jne	.LBB120_13
	movq	32(%rsp), %rax
	cmpq	400536(%rbx), %rax
	sete	%al
	jmp	.LBB120_13
.LBB120_12:
	xorl	%eax, %eax
.LBB120_13:
	addq	$40, %rsp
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
.Lfunc_end120:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution, .Lfunc_end120-_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6verify4seed,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6verify4seed,@function
_RNvNtCsemcRClSg8DH_9native_vm6verify4seed:
.Lfunc_begin121:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	subq	$200, %rsp
	.cfi_def_cfa_offset 224
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	%rdx, %r14
	movq	%rdi, %rbx
	movq	24(%rsi), %rax
	movq	%rax, 24(%rsp)
	movq	16(%rsi), %rax
	movq	%rax, 16(%rsp)
	movq	(%rsi), %rax
	movq	8(%rsi), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	64(%rsp), %rdi
	movl	$136, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	(%r14), %rax
	movq	8(%r14), %rcx
	movq	%rax, 32(%rsp)
	movq	%rcx, 40(%rsp)
	movq	16(%r14), %rax
	movq	%rax, 48(%rsp)
	movq	24(%r14), %rax
	movq	%rax, 56(%rsp)
	movq	%rsp, %r14
	movq	%r14, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	movl	$200, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	addq	$200, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end121:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6verify4seed, .Lfunc_end121-_RNvNtCsemcRClSg8DH_9native_vm6verify4seed
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6verify6verify,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsemcRClSg8DH_9native_vm6verify6verify,@function
_RNvNtCsemcRClSg8DH_9native_vm6verify6verify:
.Lfunc_begin122:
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
	subq	$1000, %rsp
	.cfi_def_cfa_offset 1056
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, 8(%rsp)
	movq	%r8, %rbp
	movq	%rcx, %r13
	movq	%rdx, %r14
	movq	%rsi, %r15
	movq	%rdi, %r12
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	16(%rdi), %rdx
	movq	24(%rdi), %rsi
	movq	%rax, 16(%rsp)
	movq	%rcx, 24(%rsp)
	movq	%rdx, 32(%rsp)
	movq	%rsi, 40(%rsp)
	leaq	776(%rsp), %rbx
	leaq	16(%rsp), %rsi
	movq	%rbx, %rdi
	movq	%r14, %rdx
	callq	_RNvNtCsemcRClSg8DH_9native_vm6verify4seed
	movq	$0, 992(%rsp)
	movq	$0, 984(%rsp)
	movq	$0, 976(%rsp)
	leaq	48(%rsp), %rdi
	movl	$224, %edx
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movq	$0, 272(%rsp)
	movq	$0, 280(%rsp)
	movq	$0, 288(%rsp)
	movq	$0, 296(%rsp)
	movq	$0, 304(%rsp)
	movq	$0, 312(%rsp)
	movq	$0, 320(%rsp)
	movq	$0, 328(%rsp)
	movq	$0, 336(%rsp)
	movq	$0, 344(%rsp)
	movq	$0, 352(%rsp)
	movq	$0, 360(%rsp)
	movq	$0, 368(%rsp)
	movq	$0, 376(%rsp)
	movq	$0, 384(%rsp)
	movq	%r13, 416(%rsp)
	movq	%rbp, 424(%rsp)
	movq	$0, 432(%rsp)
	movq	$0, 440(%rsp)
	movq	$0, 448(%rsp)
	movq	$0, 456(%rsp)
	movq	$0, 464(%rsp)
	movq	$0, 472(%rsp)
	movq	$0, 480(%rsp)
	movq	$0, 488(%rsp)
	movq	$0, 496(%rsp)
	movq	$0, 504(%rsp)
	movq	$0, 512(%rsp)
	movq	$0, 520(%rsp)
	movq	$0, 528(%rsp)
	movq	$0, 536(%rsp)
	movq	$0, 544(%rsp)
	movq	$0, 552(%rsp)
	movq	$0, 560(%rsp)
	movq	$0, 568(%rsp)
	movq	$0, 576(%rsp)
	movq	$0, 584(%rsp)
	movq	$0, 592(%rsp)
	movq	$0, 600(%rsp)
	movq	$0, 608(%rsp)
	movq	$0, 616(%rsp)
	movq	$0, 624(%rsp)
	movq	$0, 632(%rsp)
	movq	$0, 640(%rsp)
	movq	$0, 648(%rsp)
	movq	$0, 656(%rsp)
	movq	$0, 664(%rsp)
	movq	$0, 672(%rsp)
	movq	$0, 680(%rsp)
	movq	$0, 688(%rsp)
	movq	$0, 696(%rsp)
	movq	$0, 704(%rsp)
	movq	$0, 712(%rsp)
	movq	$0, 720(%rsp)
	movq	$0, 728(%rsp)
	movq	$0, 736(%rsp)
	movq	$0, 744(%rsp)
	movq	$0, 752(%rsp)
	movq	$0, 760(%rsp)
	movq	$0, 768(%rsp)
	leaq	48(%rsp), %rdi
	movq	%r12, %rsi
	movq	%r15, %rdx
	movq	%r14, %rcx
	movq	8(%rsp), %r8
	callq	_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution
	cmpq	$0, 424(%rsp)
	sete	%cl
	andb	%cl, %al
	addq	$1000, %rsp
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
.Lfunc_end122:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6verify6verify, .Lfunc_end122-_RNvNtCsemcRClSg8DH_9native_vm6verify6verify
	.cfi_endproc

	.section	.text._RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq,"ax",@progbits
	.p2align	4
	.type	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq,@function
_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq:
.Lfunc_begin123:
	.cfi_startproc
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset %rbx, -16
	movl	%esi, %ebx
	movq	%rdi, %rax
	.p2align	4
.LBB123_1:
	movq	%rax, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	decl	%ebx
	jne	.LBB123_1
	popq	%rbx
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end123:
	.size	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq, .Lfunc_end123-_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	.cfi_endproc

	.section	.text.leanvm_verify,"ax",@progbits
	.globl	leanvm_verify
	.p2align	4
	.type	leanvm_verify,@function
leanvm_verify:
.Lfunc_begin124:
	.cfi_startproc
	movq	8(%rdi), %r8
	movq	24(%rdi), %rsi
	movq	%rsi, %rcx
	orq	%r8, %rcx
	xorl	%eax, %eax
	shrq	$32, %rcx
	jne	.LBB124_4
	cmpq	$133000, 72(%rdi)
	jb	.LBB124_4
	movq	64(%rdi), %r9
	testq	%r9, %r9
	sete	%al
	testb	$7, %r9b
	setne	%cl
	orb	%al, %cl
	jne	.LBB124_3
	movq	16(%rdi), %rax
	testq	%rax, %rax
	sete	%cl
	testb	$7, %al
	setne	%dl
	orb	%cl, %dl
	jne	.LBB124_3
	pushq	%rbx
	.cfi_def_cfa_offset 16
	subq	$32, %rsp
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -16
	movq	32(%rdi), %rdx
	movq	40(%rdi), %r10
	movq	48(%rdi), %r11
	movq	56(%rdi), %rbx
	testq	%r8, %r8
	je	.LBB124_7
	movq	(%rdi), %rcx
	testq	%rcx, %rcx
	jne	.LBB124_8
	xorl	%eax, %eax
	addq	$32, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	retq
.LBB124_3:
	xorl	%eax, %eax
.LBB124_4:
	retq
.LBB124_7:
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -16
	movl	$1, %ecx
.LBB124_8:
	cmpq	$5, %rsi
	jae	.LBB124_12
	xorl	%eax, %eax
	addq	$32, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	retq
.LBB124_12:
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -16
	movq	%rdx, (%rsp)
	movq	%r10, 8(%rsp)
	movq	%r11, 16(%rsp)
	movq	%rbx, 24(%rsp)
	movq	%rsp, %rdx
	movq	%rax, %rdi
	callq	_RNvNtCsemcRClSg8DH_9native_vm6verify6verify
	movzbl	%al, %eax
	addq	$32, %rsp
	.cfi_def_cfa_offset 16
	popq	%rbx
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	retq
.Lfunc_end124:
	.size	leanvm_verify, .Lfunc_end124-leanvm_verify
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	4
	.type	memcpy,@function
memcpy:
.Lfunc_begin125:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%esi, %ecx
	orl	%eax, %ecx
	movl	%edx, %edi
	orl	%ecx, %edi
	testb	$7, %dil
	je	.LBB125_4
	testq	%rdx, %rdx
	je	.LBB125_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB125_3:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB125_3
	jmp	.LBB125_7
.LBB125_4:
	testq	%rdx, %rdx
	je	.LBB125_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB125_6:
	movq	(%rsi,%rcx), %rdi
	movq	%rdi, (%rax,%rcx)
	addq	$8, %rcx
	#APP
	#NO_APP
	cmpq	%rdx, %rcx
	jb	.LBB125_6
.LBB125_7:
	retq
.Lfunc_end125:
	.size	memcpy, .Lfunc_end125-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	4
	.type	memset,@function
memset:
.Lfunc_begin126:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%edx, %ecx
	orl	%eax, %ecx
	testb	$7, %cl
	je	.LBB126_4
	testq	%rdx, %rdx
	je	.LBB126_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB126_3:
	movb	%sil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB126_3
	jmp	.LBB126_7
.LBB126_4:
	testq	%rdx, %rdx
	je	.LBB126_7
	movzbl	%sil, %esi
	movabsq	$72340172838076673, %rcx
	imulq	%rsi, %rcx
	xorl	%esi, %esi
	.p2align	4
.LBB126_6:
	movq	%rcx, (%rax,%rsi)
	addq	$8, %rsi
	#APP
	#NO_APP
	cmpq	%rdx, %rsi
	jb	.LBB126_6
.LBB126_7:
	retq
.Lfunc_end126:
	.size	memset, .Lfunc_end126-memset
	.cfi_endproc

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.0,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.0,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.0:
	.zero	24
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.0, 24

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.1,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.1,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.1:
	.asciz	"\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.1, 24

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.2,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2, 4096

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3:
	.asciz	"4\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0009\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000:\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000;\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000=\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000?\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3, 6400

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.4,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.4,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.4:
	.asciz	"\001\000\000\000\000\000\000\000\377\377\377\377\377\177\000\000\351t:\235N'\000\000\247\323\351t:\035\000\000\271\\.\227\313e\000\000\227\313\345r\271\\\000\000!\315\307\256\220f\000\000\037\273B\232\217]\000\000\220\346cWHs\000\000\241n|\226P7\000\000\237%\324\215\317\022\000\000P7>K\250\033\000\000\241\025\367\311\320\n\000\000\237\f\255\270O\006\000\000\320\212\373dhE\000\000\000\000\000\000\000@\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.4, 128

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.5,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5, 192

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.6,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.6,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.6:
	.asciz	"\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.6, 24

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.7,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.7,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.7:
	.asciz	"\013\305@\000\000\000\000\000\362y\177\000\000\000\000\000\nNK\000\000\000\000\000\ftr\000\000\000\000\000\332WS\000\000\000\000\000\236\034\035\000\000\000\000\000n\276\004\000\000\000\000\000FRx\000\000\000\000\000\334|\t\000\000\000\000\000~\236\020\000\000\000\000\000T\024\037\000\000\000\000\000\374<!\000\000\000\000\000\310\374L\000\000\000\000\000pWw\000\000\000\000\000\206s\030\000\000\000\000\000\026\212\201\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.7, 128

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.8,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.8,"a",@progbits
	.p2align	2, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.8:
	.asciz	"\000\000\000\000\001\000\000\000>\000\000\000\034\000\000\000\033\000\000\000$\000\000\000,\000\000\000\006\000\000\0007\000\000\000\024\000\000\000\003\000\000\000\n\000\000\000+\000\000\000\031\000\000\000'\000\000\000)\000\000\000-\000\000\000\017\000\000\000\025\000\000\000\b\000\000\000\022\000\000\000\002\000\000\000=\000\000\0008\000\000\000\016\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.8, 100

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.9,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.9,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.9:
	.asciz	"\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.9, 24

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.10,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.10,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.10:
	.asciz	"\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000*\000\000\000\000\000\000\000\006\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000L\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000R\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000X\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000^\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000a\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000j\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000p\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000v\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000|\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000}\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\200\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\203\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\214\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\222\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\225\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\236\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\244\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\245\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\251\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\262\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\270\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\276\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\304\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\307\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\320\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\326\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\334\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\342\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\344\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\345\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\346\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\351\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\362\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\370\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\376\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\004\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\007\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\n\001\000\000\000\000\000\000\t\000\000\000\000\000\000\000\023\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\031\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\037\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000%\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000(\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000/\001\000\000\000\000\000\000\020\000\000\000\000\000\000\000?\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000E\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000K\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000Q\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000W\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000]\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000c\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000i\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000o\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000u\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000{\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\201\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\207\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\215\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\223\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\231\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\237\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\245\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\253\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\261\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\267\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\275\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\303\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\311\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\317\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\325\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\333\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\336\001\000\000\000\000\000\000\020\000\000\000\000\000\000\000\356\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\364\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\372\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\f\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\022\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\030\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\036\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000$\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000*\002\000\000\000\000\000\000\006\000\000\000\000\000\000\0000\002\000\000\000\000\000\000\006\000\000\000\000\000\000\0006\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000<\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000B\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000H\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000N\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000T\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000Z\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000`\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000f\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000l\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000r\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000x\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000~\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\204\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\212\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\213\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\214\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\215\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\216\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\217\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\220\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\221\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\222\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\223\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\224\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\226\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\227\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\230\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\231\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\232\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\233\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\234\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\235\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\236\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\237\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\240\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\241\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\242\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\243\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\244\002\000\000\000\000\000\000\001\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.10, 2384

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.11,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.11,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.11:
	.asciz	"\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.11, 24

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.12,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12:
	.asciz	"\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\016\000\000\000\000\000\000\0003\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\277\000\000\000\000\000\000\000A\000\000\000\000\000\000\000\277\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12, 192

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.13,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\347\335\341@y\217%\361\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\212G\3003\371\314\325\204\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\356\251Z\246\036&\230\325\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000MI\200o0G\025\275\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000W\320Sb\005N(\213\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\324o\216\177-\244\227\377\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\304GF\244\240\345\376\220\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000v.\031\326\f\332[\214\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\234\005\031\033\367\2460\255\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000d\374\217\320\267Z\2230\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0005\326\027#?\251Z\353\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003!q\r&\346\246\251\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000_U\317\333\026|\245\201\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000&\310G\003\3151\270C\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\237V\245\021\032/\362\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000a\256\331!Zc\345\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\362p\311\214\362\376\276d\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\021f\304{\225p6a\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\313\016\320OUZ|\270\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\3102\317\034\212\350>\214\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\024&:\256\"y\f\224\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\344\t\305\242$\371A\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\302e\004\347&5\365\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000;\2410\177\351D\366u\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000I\242\354\\{\377\361\352\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\341@y\217\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000%\361\212G\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\3003\371\314\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\325\204\356\251\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000Z\246\036&\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\230\325MI\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\200o0G\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\025\275W\320\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000Sb\005N\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000(\213\324o\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\216\177-\244\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\227\377\304G\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000F\244\240\345\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\376\220v.\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\031\326\f\332\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000[\214\234\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\031\033\367\246\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\255d\374\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\217\320\267Z\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\22305\326\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\027#?\251\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000Z\353\003!\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000q\r&\346\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\246\251_U\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\317\333\026|\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\245\201&\310\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000G\003\3151\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\270C\237V\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\245\021\032/\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\362\001a\256\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\331!Zc\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\345\005\362p\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\311\214\362\376\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\276d\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\347\335\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\212G\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\356\251\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000W\320\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000Z\246\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13, 6144

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.14,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\035\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000$\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000'\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000(\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0002\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0007\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000B\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000D\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000E\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000F\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000G\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000H\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000I\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000J\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000K\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000L\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000M\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000N\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000O\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000P\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000Q\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000R\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000S\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000T\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000U\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000V\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000W\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000X\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000Y\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000Z\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000[\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\\\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000]\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14, 832

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.15,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15:
	.asciz	"\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\037\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\002\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000)\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000*\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000+\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000,\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0009\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000:\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000;\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000=\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000^\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000_\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000`\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000a\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000b\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000c\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000d\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000e\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000f\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000g\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000h\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000i\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000j\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000k\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000l\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000m\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000n\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000o\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000p\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000q\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000r\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000s\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000t\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000u\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000v\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000w\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000x\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000y\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15, 832

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.16,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16:
	.asciz	"\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\"\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000#\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000.\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000/\000\000\000\000\000\000\000\003\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\0001\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000?\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000A\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000z\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000{\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000|\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000}\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000~\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\177\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\200\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\201\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\202\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\203\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\204\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\205\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\206\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\207\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\211\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\212\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\213\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\214\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\215\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\216\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\217\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\220\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\221\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\222\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\223\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\224\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16, 720

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.17,"a",@progbits
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17:
	.ascii	"\000\300`@0& \033\030\025\023\021\020\016\r\f\f\013\n\n\t\t\b\b\b\007\007\007\006\006\006\006\006\005\005\005\005\005\005\004\004\004\004\004\004\004\004\004\004\003\003\003\003\003\003\003\003\003\003\003\003\003\003\003\003\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17, 193

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.18,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18:
	.asciz	"\336\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\336\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\037\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\336\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\336\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\336\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000o\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\033\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000o\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000J\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000J\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\013\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\n\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18, 3808

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.19,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19:
	.asciz	"\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\007\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19, 544

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.20,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20:
	.asciz	"\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\035\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\037\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000(\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000/\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0002\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0003\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000B\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000G\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000H\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000P\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000Q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000R\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000S\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000T\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000X\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000Y\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000Z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000[\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\\\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000]\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000^\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000_\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000a\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000d\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000i\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000m\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000o\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000p\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000u\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000w\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000y\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000{\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000|\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000}\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\200\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\201\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\202\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\203\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\204\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\205\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\206\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\207\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\213\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\220\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\224\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\226\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\227\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\230\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\231\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\232\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\233\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\234\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\235\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\236\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\237\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\240\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\241\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\242\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\243\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\244\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\245\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\247\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\250\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\251\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\252\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\253\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\254\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\255\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\256\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\257\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\260\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\261\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\262\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\263\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\264\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\265\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\266\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\267\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\270\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\271\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\272\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\273\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\274\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\275\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\276\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\277\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\300\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\301\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\302\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\303\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\304\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\305\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\306\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\307\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\311\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\312\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\313\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\314\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\315\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\316\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\317\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\320\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\321\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\322\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\323\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\324\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\325\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\326\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\327\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\331\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\332\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\333\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\334\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\335\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\336\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\337\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\340\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\341\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\342\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\344\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\345\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\346\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\347\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\350\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\351\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\352\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\353\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\354\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\355\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\356\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\357\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\360\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\361\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\362\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\363\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\364\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\365\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\366\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\370\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\371\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\372\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\373\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\374\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\375\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\376\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\377\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\002\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\005\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\006\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\007\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\b\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\t\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\n\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\013\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\f\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\r\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\021\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\022\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\034\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\035\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\036\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\037\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000 \001\000\000\000\000\000\000\001\000\000\000\000\000\000\000!\001\000\000\000\000\000\000\002\000\000\000\000\000\000\000#\001\000\000\000\000\000\000\002\000\000\000\000\000\000\000%\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000(\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000/\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0001\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0002\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0003\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0004\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000<\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000A\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000B\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000G\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000H\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000M\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000N\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000O\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000P\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000Q\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000R\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000S\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000T\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000X\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000Y\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000Z\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000[\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\\\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000]\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000^\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000_\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000`\001\000\000\000\000\000\000\t\000\000\000\000\000\000\000i\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000o\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000p\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000q\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000r\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000s\001\000\000\000\000\000\000\r\000\000\000\000\000\000\000\200\001\000\000\000\000\000\000\r\000\000\000\000\000\000\000\215\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\223\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\224\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\226\001\000\000\000\000\000\000\016\000\000\000\000\000\000\000\244\001\000\000\000\000\000\000\f\000\000\000\000\000\000\000\260\001\000\000\000\000\000\000\005\000\000\000\000\000\000\000\265\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\266\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\267\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\270\001\000\000\000\000\000\000\016\000\000\000\000\000\000\000\306\001\000\000\000\000\000\000\016\000\000\000\000\000\000\000\324\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\332\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\333\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\334\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\335\001\000\000\000\000\000\000\016\000\000\000\000\000\000\000\353\001\000\000\000\000\000\000\016\000\000\000\000\000\000\000\371\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\377\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\002\000\000\000\000\000\000\016\000\000\000\000\000\000\000\020\002\000\000\000\000\000\000\016\000\000\000\000\000\000\000\036\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000$\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\002\000\000\000\000\000\000\016\000\000\000\000\000\000\0005\002\000\000\000\000\000\000\016\000\000\000\000\000\000\000C\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000I\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\002\000\000\000\000\000\000\013\000\000\000\000\000\000\000W\002\000\000\000\000\000\000\007\000\000\000\000\000\000\000^\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000^\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000_\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000`\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000a\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000c\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000d\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000d\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000e\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000f\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000g\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000h\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000i\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000j\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000k\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000l\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000m\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000n\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000o\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000p\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000q\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000r\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000s\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000t\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000u\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000v\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000w\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000x\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000y\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000z\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000{\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000|\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000}\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\002\000\000\000\000\000\000\021\000\000\000\000\000\000\000\220\002\000\000\000\000\000\000\f\000\000\000\000\000\000\000\234\002\000\000\000\000\000\000\004\000\000\000\000\000\000\000\240\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\241\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\242\002\000\000\000\000\000\000\017\000\000\000\000\000\000\000\261\002\000\000\000\000\000\000\027\000\000\000\000\000\000\000\310\002\000\000\000\000\000\000\023\000\000\000\000\000\000\000\333\002\000\000\000\000\000\000\007\000\000\000\000\000\000\000\342\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\344\002\000\000\000\000\000\000\t\000\000\000\000\000\000\000\355\002\000\000\000\000\000\000\016\000\000\000\000\000\000\000\373\002\000\000\000\000\000\000\f\000\000\000\000\000\000\000\007\003\000\000\000\000\000\000\005\000\000\000\000\000\000\000\f\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\r\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000\027\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000%\003\000\000\000\000\000\000\016\000\000\000\000\000\000\0003\003\000\000\000\000\000\000\006\000\000\000\000\000\000\0009\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000D\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000R\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000`\003\000\000\000\000\000\000\006\000\000\000\000\000\000\000f\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000g\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000h\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000q\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000\177\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000\215\003\000\000\000\000\000\000\006\000\000\000\000\000\000\000\223\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\224\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000\236\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000\254\003\000\000\000\000\000\000\016\000\000\000\000\000\000\000\272\003\000\000\000\000\000\000\006\000\000\000\000\000\000\000\300\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\301\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\302\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000\313\003\000\000\000\000\000\000\013\000\000\000\000\000\000\000\326\003\000\000\000\000\000\000\007\000\000\000\000\000\000\000\335\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\335\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\336\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\337\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000\350\003\000\000\000\000\000\000\002\000\000\000\000\000\000\000\352\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\353\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\353\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\354\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\355\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000\366\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\370\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\371\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\372\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\373\003\000\000\000\000\000\000\t\000\000\000\000\000\000\000\004\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\005\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\006\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\007\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\b\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\t\004\000\000\000\000\000\000\t\000\000\000\000\000\000\000\022\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\004\000\000\000\000\000\000\t\000\000\000\000\000\000\000 \004\000\000\000\000\000\000\001\000\000\000\000\000\000\000!\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000(\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000/\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0001\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0002\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0003\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0004\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\004\000\000\000\000\000\000\t\000\000\000\000\000\000\000B\004\000\000\000\000\000\000\006\000\000\000\000\000\000\000H\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\004\000\000\000\000\000\000\r\000\000\000\000\000\000\000Y\004\000\000\000\000\000\000\r\000\000\000\000\000\000\000f\004\000\000\000\000\000\000\006\000\000\000\000\000\000\000l\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000m\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000n\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000o\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000}\004\000\000\000\000\000\000\f\000\000\000\000\000\000\000\211\004\000\000\000\000\000\000\005\000\000\000\000\000\000\000\216\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\217\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\220\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\221\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000\237\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000\255\004\000\000\000\000\000\000\006\000\000\000\000\000\000\000\263\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\264\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\265\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\266\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000\304\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000\322\004\000\000\000\000\000\000\006\000\000\000\000\000\000\000\330\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\331\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\332\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\333\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000\351\004\000\000\000\000\000\000\016\000\000\000\000\000\000\000\367\004\000\000\000\000\000\000\006\000\000\000\000\000\000\000\375\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\376\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\377\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\016\000\000\000\000\000\000\000\016\005\000\000\000\000\000\000\016\000\000\000\000\000\000\000\034\005\000\000\000\000\000\000\006\000\000\000\000\000\000\000\"\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\005\000\000\000\000\000\000\013\000\000\000\000\000\000\0000\005\000\000\000\000\000\000\007\000\000\000\000\000\000\0007\005\000\000\000\000\000\000\000\000\000\000\000\000\000\0007\005\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\005\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\005\000\000\000\000\000\000\002\000\000\000\000\000\000\000<\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000=\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000A\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000B\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000G\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000H\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000M\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000N\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000O\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000P\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000Q\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000R\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000S\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000T\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000X\005\000\000\000\000\000\000\021\000\000\000\000\000\000\000i\005\000\000\000\000\000\000\f\000\000\000\000\000\000\000u\005\000\000\000\000\000\000\004\000\000\000\000\000\000\000y\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000z\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000{\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000|\005\000\000\000\000\000\000\027\000\000\000\000\000\000\000\223\005\000\000\000\000\000\000\023\000\000\000\000\000\000\000\246\005\000\000\000\000\000\000\007\000\000\000\000\000\000\000\255\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\256\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\257\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\260\005\000\000\000\000\000\000\016\000\000\000\000\000\000\000\276\005\000\000\000\000\000\000\f\000\000\000\000\000\000\000\312\005\000\000\000\000\000\000\005\000\000\000\000\000\000\000\317\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\320\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\321\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\322\005\000\000\000\000\000\000\016\000\000\000\000\000\000\000\340\005\000\000\000\000\000\000\016\000\000\000\000\000\000\000\356\005\000\000\000\000\000\000\006\000\000\000\000\000\000\000\364\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\365\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\366\005\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\005\000\000\000\000\000\000\016\000\000\000\000\000\000\000\005\006\000\000\000\000\000\000\016\000\000\000\000\000\000\000\023\006\000\000\000\000\000\000\006\000\000\000\000\000\000\000\031\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\034\006\000\000\000\000\000\000\016\000\000\000\000\000\000\000*\006\000\000\000\000\000\000\016\000\000\000\000\000\000\0008\006\000\000\000\000\000\000\006\000\000\000\000\000\000\000>\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000A\006\000\000\000\000\000\000\016\000\000\000\000\000\000\000O\006\000\000\000\000\000\000\016\000\000\000\000\000\000\000]\006\000\000\000\000\000\000\006\000\000\000\000\000\000\000c\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000d\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000e\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000f\006\000\000\000\000\000\000\013\000\000\000\000\000\000\000q\006\000\000\000\000\000\000\007\000\000\000\000\000\000\000x\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000x\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000y\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000z\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000{\006\000\000\000\000\000\000\002\000\000\000\000\000\000\000}\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000~\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\200\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\201\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\202\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\203\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\204\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\205\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\206\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\207\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\210\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\211\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\212\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\213\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\214\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\215\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\216\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\217\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\220\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\221\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\222\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\223\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\224\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\226\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\227\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\230\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\231\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\232\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\233\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\234\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\235\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\236\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\237\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\240\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\241\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\242\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\243\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\244\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\245\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\247\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\250\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\251\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\252\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\253\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\254\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\255\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\256\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\257\006\000\000\000\000\000\000\001\000\000\000\000\000\000\000\260\006\000\000\000\000\000\000\001\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20, 10832

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.21,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21:
	.asciz	"\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000\005\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000\005\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\r\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\226\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\227\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\226\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\276\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\231\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\232\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\233\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\234\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\235\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\236\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\237\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\240\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\241\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\242\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\243\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\230\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\231\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\244\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000W\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000Y\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000{\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\232\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\245\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\177\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000\177\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000X\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000Y\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000Z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000[\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000\\\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\200\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\177\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000\200\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000Z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000[\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000\\\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000]\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000^\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000|\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\233\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\246\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\201\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\200\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000]\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000^\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000_\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000a\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\202\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\201\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000_\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000a\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000c\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\234\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\247\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\203\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\202\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000c\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000d\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000e\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\204\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\203\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000d\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000d\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000e\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000g\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000h\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\235\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\250\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\205\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\204\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000g\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000g\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000h\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000i\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000j\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000k\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\206\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\205\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000i\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000i\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000j\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000k\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000l\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000l\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000m\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000l\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\236\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\251\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\207\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\206\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000l\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000l\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000l\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000m\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000o\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000p\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\210\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\207\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000o\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000p\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000s\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\237\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\252\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\211\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\210\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000s\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000u\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\212\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\211\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000s\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000u\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000v\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000w\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000v\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000x\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\240\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\253\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\213\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\212\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000v\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000w\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000x\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\214\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\213\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000x\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\241\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\254\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\215\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\214\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\215\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\255\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\216\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\217\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\256\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\220\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\221\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\257\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\222\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\223\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\260\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\224\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\225\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\261\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000L\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000S\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000S\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000N\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000U\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000=\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000=\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000Q\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000=\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\262\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000P\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000S\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000T\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000U\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000V\000\262\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000R\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000S\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000S\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000T\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000U\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000R\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000S\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000S\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000>\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\263\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\263\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\264\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\264\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\265\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\265\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\b\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\t\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\b\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\266\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\266\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\n\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\t\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\013\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\n\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\267\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\267\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\f\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\013\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\r\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\f\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\200\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\270\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\270\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\016\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\r\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\016\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\271\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\271\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\272\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\272\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\021\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\022\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\273\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\273\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\023\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\024\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\274\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\274\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\025\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\026\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\275\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000O\000\275\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\027\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\030\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\226\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\227\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\226\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\276\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\231\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\232\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\233\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\234\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\235\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\236\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\237\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\240\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\241\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\242\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\243\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\230\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\231\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\244\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000W\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000}\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000Y\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000{\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\232\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\245\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\177\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000~\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000\177\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000X\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000Y\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000Z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000[\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000\\\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\200\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\177\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000\200\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000Z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000[\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000\\\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000]\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000^\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000|\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\233\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\246\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\201\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\200\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000]\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000^\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000_\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000a\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\202\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\201\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000_\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000a\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000c\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\234\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\247\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\203\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\202\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000c\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000d\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000e\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\204\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\203\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000d\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000d\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000e\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000g\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000h\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\235\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\250\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\205\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\204\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000g\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000g\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000h\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000i\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000j\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000k\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\206\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\205\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000i\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000i\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000j\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000k\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000l\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000l\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000m\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000j\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000l\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\236\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\251\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\207\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\206\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000l\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000k\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000l\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000l\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000m\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000o\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000p\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\210\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\207\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000m\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000o\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000p\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000o\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000s\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\237\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\252\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\211\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\210\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000p\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000s\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000u\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\212\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\211\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000s\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000u\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000v\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000w\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000v\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000x\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\240\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\253\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\213\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\212\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000u\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000v\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000w\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000x\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\214\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\213\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000B\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000w\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000C\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000x\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\241\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\254\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000@\000\215\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\214\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000A\000\215\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\255\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\216\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\217\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\256\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\220\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\221\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\257\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\222\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\223\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\242\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\260\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\224\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\225\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\261\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000L\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000S\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000S\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000N\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000<\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000U\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000=\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000=\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000Q\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000=\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\262\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000R\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000S\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000S\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000T\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000U\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\002\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000R\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000S\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000S\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000>\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000?\000R\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\263\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\264\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000#\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000$\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000%\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000&\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000'\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\265\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\b\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000(\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000)\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\t\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\b\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000*\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\266\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\n\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\t\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\013\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\n\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\267\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\f\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\013\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\r\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\f\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\200\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\270\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\016\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\r\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000M\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000N\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\016\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000J\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000K\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000L\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\271\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000H\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000I\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\272\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\021\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\022\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\273\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\023\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\024\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\274\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\025\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\026\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\227\000\243\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\275\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\027\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\030\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\244\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\245\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\246\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\247\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\250\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\251\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\252\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\253\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\254\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\255\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\256\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\257\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\260\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\261\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\262\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\263\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\264\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\265\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\266\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\267\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\270\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\271\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\272\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\273\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\274\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\275\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\276\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21, 54816

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.22,"a",@progbits
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22, 262

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
