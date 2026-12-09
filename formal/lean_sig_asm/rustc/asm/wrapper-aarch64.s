	.file	"sphincs_wrapper.f57292d4c404325-cgu.0"
	.section	.text.sphincs_verify_bool,"ax",@progbits
	.globl	sphincs_verify_bool
	.p2align	2
	.type	sphincs_verify_bool,@function
sphincs_verify_bool:
	.cfi_startproc
	stp	x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	bl	sphincs_verify
	cmp	x0, #1
	cset	w0, eq
	.cfi_def_cfa wsp, 16
	ldp	x29, x30, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end0:
	.size	sphincs_verify_bool, .Lfunc_end0-sphincs_verify_bool
	.cfi_endproc

	.section	.text.sphincs_verify_checked,"ax",@progbits
	.globl	sphincs_verify_checked
	.p2align	2
	.type	sphincs_verify_checked,@function
sphincs_verify_checked:
	.cfi_startproc
	cbz	x1, .LBB1_10
	cbz	x0, .LBB1_11
	cmp	x1, #36
	b.ne	.LBB1_10
	cbz	x3, .LBB1_12
	cbz	x2, .LBB1_13
	cmp	x3, #36
	b.ne	.LBB1_12
	cbz	x5, .LBB1_14
	cbz	x4, .LBB1_15
	mov	w8, #9930
	cmp	x5, x8
	b.ne	.LBB1_14
	stp	x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	mov	x1, x2
	mov	x2, x4
	bl	sphincs_verify
	cmp	x0, #1
	cset	w0, ne
	.cfi_def_cfa wsp, 16
	ldp	x29, x30, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB1_10:
	mov	w0, #3
	ret
.LBB1_11:
	mov	w0, #2
	ret
.LBB1_12:
	mov	w0, #5
	ret
.LBB1_13:
	mov	w0, #4
	ret
.LBB1_14:
	mov	w0, #7
	ret
.LBB1_15:
	mov	w0, #6
	ret
.Lfunc_end1:
	.size	sphincs_verify_checked, .Lfunc_end1-sphincs_verify_checked
	.cfi_endproc

	.section	.text.xmss_verify_bool,"ax",@progbits
	.globl	xmss_verify_bool
	.p2align	2
	.type	xmss_verify_bool,@function
xmss_verify_bool:
	.cfi_startproc
	stp	x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	bl	xmss_verify
	cmp	x0, #1
	cset	w0, eq
	.cfi_def_cfa wsp, 16
	ldp	x29, x30, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end2:
	.size	xmss_verify_bool, .Lfunc_end2-xmss_verify_bool
	.cfi_endproc

	.section	.text.xmss_verify_checked,"ax",@progbits
	.globl	xmss_verify_checked
	.p2align	2
	.type	xmss_verify_checked,@function
xmss_verify_checked:
	.cfi_startproc
	cbz	x1, .LBB3_10
	cbz	x0, .LBB3_11
	cmp	x1, #36
	b.ne	.LBB3_10
	cbz	x3, .LBB3_12
	cbz	x2, .LBB3_13
	cmp	x3, #36
	b.ne	.LBB3_12
	cbz	x5, .LBB3_14
	cbz	x4, .LBB3_15
	cmp	x5, #1894
	b.ne	.LBB3_14
	stp	x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	mov	x1, x2
	mov	x2, x4
	bl	xmss_verify
	cmp	x0, #1
	cset	w0, ne
	.cfi_def_cfa wsp, 16
	ldp	x29, x30, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB3_10:
	mov	w0, #3
	ret
.LBB3_11:
	mov	w0, #2
	ret
.LBB3_12:
	mov	w0, #5
	ret
.LBB3_13:
	mov	w0, #4
	ret
.LBB3_14:
	mov	w0, #7
	ret
.LBB3_15:
	mov	w0, #6
	ret
.Lfunc_end3:
	.size	xmss_verify_checked, .Lfunc_end3-xmss_verify_checked
	.cfi_endproc

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
