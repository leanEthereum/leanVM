	.file	"transcript.20ca6345f828afc2-cgu.0"
	.section	.text._RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind,"ax",@progbits
	.p2align	2
	.type	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind,@function
_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind:
.Lfunc_begin0:
	.cfi_startproc
	//APP
	udf	#0
	//NO_APP
	brk	#0x1
.Lfunc_end0:
	.size	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind, .Lfunc_end0-_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
	.cfi_endproc

	.section	.text._RNvCsndc0WgnAaH_9keccak2568keccak_f,"ax",@progbits
	.p2align	2
	.type	_RNvCsndc0WgnAaH_9keccak2568keccak_f,@function
_RNvCsndc0WgnAaH_9keccak2568keccak_f:
.Lfunc_begin1:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	stp	x28, x27, [sp, #112]
	stp	x26, x25, [sp, #128]
	stp	x24, x23, [sp, #144]
	stp	x22, x21, [sp, #160]
	stp	x20, x19, [sp, #176]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w27, -72
	.cfi_offset w28, -80
	.cfi_offset w30, -96
	ldp	x15, x8, [x0, #32]
	mov	x17, xzr
	ldp	x5, x18, [x0, #112]
	ldr	x27, [x0, #192]
	ldp	x9, x10, [x0]
	str	x0, [sp, #8]
	mov	x22, x15
	str	x8, [sp, #72]
	ldp	x11, x2, [x0, #80]
	ldp	x4, x13, [x0, #48]
	eor	x8, x8, x9
	ldp	x19, x3, [x0, #128]
	stp	x10, x30, [sp, #88]
	stp	x11, x9, [sp, #40]
	eor	x9, x11, x18
	ldp	x11, x14, [x0, #16]
	eor	x8, x8, x9
	ldp	x1, x7, [x0, #96]
	eor	x9, x4, x10
	ldp	x25, x20, [x0, #144]
	eor	x10, x2, x19
	ldp	x12, x6, [x0, #64]
	eor	x9, x9, x10
	str	x11, [sp, #80]
	eor	x10, x13, x11
	eor	x11, x1, x3
	ldp	x23, x21, [x0, #160]
	eor	x10, x10, x11
	stp	x14, x13, [sp, #56]
	ldp	x16, x24, [x0, #176]
	eor	x11, x12, x14
	eor	x13, x7, x25
	eor	x14, x5, x20
	eor	x11, x11, x13
	eor	x13, x6, x15
	eor	x28, x8, x23
	eor	x13, x13, x14
	eor	x30, x9, x21
	eor	x8, x10, x16
	eor	x15, x11, x24
	eor	x0, x13, x27
.LBB1_1:
	stp	x24, x5, [sp, #16]
	mov	x24, x2
	eor	x2, x0, x30, ror #63
	mov	x26, x3
	eor	x3, x30, x15, ror #63
	eor	x30, x28, x8, ror #63
	eor	x5, x8, x0, ror #63
	ldr	x8, [sp, #48]
	str	x21, [sp, #32]
	mov	x21, x12
	eor	x15, x15, x28, ror #63
	eor	x9, x1, x3
	eor	x12, x8, x2
	eor	x8, x4, x30
	eor	x10, x25, x5
	ror	x4, x8, #20
	ldr	x8, [sp, #56]
	ror	x1, x10, #43
	ldr	x10, [sp, #40]
	str	x17, [sp, #104]
	eor	x11, x27, x15
	ror	x17, x9, #21
	eor	x8, x8, x5
	eor	x9, x6, x15
	ldr	x13, [sp, #88]
	mov	x28, x18
	ror	x18, x11, #50
	eor	x11, x10, x2
	ror	x6, x8, #36
	ror	x10, x9, #44
	eor	x8, x19, x30
	eor	x9, x16, x3
	eor	x16, x13, x30
	ror	x13, x8, #19
	ror	x14, x9, #3
	eor	x9, x7, x5
	ror	x19, x16, #63
	eor	x0, x20, x15
	ror	x16, x9, #39
	ldp	x8, x9, [sp, #64]
	eor	x8, x8, x3
	ldr	x7, [sp, #16]
	ror	x25, x8, #58
	ror	x20, x0, #56
	eor	x8, x23, x2
	eor	x0, x22, x15
	eor	x22, x9, x2
	ror	x9, x8, #46
	ror	x8, x0, #37
	ror	x0, x22, #28
	eor	x22, x24, x30
	eor	x24, x7, x5
	ldr	x7, [sp, #80]
	eor	x23, x26, x3
	eor	x5, x21, x5
	ror	x26, x22, #54
	eor	x3, x7, x3
	ldr	x7, [sp, #24]
	ror	x22, x23, #49
	ror	x23, x24, #8
	ror	x24, x3, #2
	ror	x27, x5, #9
	eor	x15, x7, x15
	bic	x5, x1, x17
	eor	x2, x28, x2
	ror	x21, x15, #25
	ldr	x15, [sp, #32]
	eor	x7, x5, x4
	adrp	x5, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.0
	add	x5, x5, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.0
	ror	x11, x11, #61
	eor	x3, x15, x30
	ldr	x15, [sp, #104]
	ror	x28, x2, #23
	ror	x30, x3, #62
	bic	x2, x18, x1
	bic	x3, x12, x18
	ldr	x5, [x5, x15]
	eor	x2, x2, x17
	eor	x3, x3, x1
	bic	x1, x4, x12
	bic	x17, x17, x4
	str	x7, [sp, #88]
	eor	x12, x5, x12
	eor	x15, x18, x1
	bic	x18, x13, x11
	eor	x5, x17, x12
	bic	x17, x11, x10
	eor	x4, x18, x10
	eor	x1, x17, x6
	bic	x17, x14, x13
	bic	x10, x10, x6
	eor	x17, x17, x11
	bic	x11, x6, x14
	eor	x6, x14, x10
	bic	x14, x19, x9
	eor	x12, x11, x13
	eor	x11, x7, x4
	eor	x7, x14, x20
	bic	x14, x20, x16
	stp	x1, x2, [sp, #72]
	eor	x13, x2, x17
	eor	x2, x14, x25
	bic	x14, x25, x19
	stp	x5, x3, [sp, #48]
	eor	x10, x5, x1
	bic	x18, x9, x20
	eor	x5, x9, x14
	bic	x9, x26, x0
	eor	x1, x18, x16
	bic	x16, x16, x25
	eor	x18, x9, x8
	bic	x9, x22, x26
	eor	x16, x16, x19
	bic	x14, x23, x22
	eor	x19, x9, x0
	bic	x9, x0, x8
	bic	x8, x8, x23
	str	x17, [sp, #64]
	eor	x17, x3, x12
	eor	x3, x14, x26
	eor	x25, x8, x22
	eor	x8, x16, x18
	eor	x20, x23, x9
	eor	x9, x2, x19
	eor	x8, x10, x8
	eor	x10, x1, x3
	eor	x14, x5, x20
	eor	x10, x13, x10
	eor	x13, x15, x6
	eor	x9, x11, x9
	eor	x11, x7, x25
	eor	x13, x13, x14
	bic	x14, x21, x27
	eor	x11, x17, x11
	bic	x17, x30, x28
	eor	x23, x14, x24
	bic	x14, x28, x21
	str	x16, [sp, #40]
	eor	x16, x17, x21
	eor	x21, x14, x27
	bic	x14, x27, x24
	mov	x22, x15
	eor	x27, x30, x14
	ldr	x14, [sp, #104]
	bic	x15, x24, x30
	eor	x24, x15, x28
	eor	x28, x8, x23
	eor	x30, x9, x21
	add	x17, x14, #8
	eor	x8, x10, x16
	eor	x15, x11, x24
	cmp	x17, #192
	eor	x0, x13, x27
	b.ne	.LBB1_1
	ldp	x9, x11, [sp, #80]
	ldr	x8, [sp, #8]
	ldr	x30, [sp, #96]
	stp	x18, x19, [x8, #120]
	str	x9, [x8, #16]
	ldp	x10, x9, [sp, #48]
	stp	x10, x11, [x8]
	stp	x9, x22, [x8, #24]
	ldp	x9, x10, [sp, #64]
	stp	x3, x25, [x8, #136]
	ldp	x26, x25, [sp, #128]
	stp	x20, x23, [x8, #152]
	ldp	x20, x19, [sp, #176]
	stp	x9, x12, [x8, #56]
	ldr	x9, [sp, #40]
	stp	x21, x16, [x8, #168]
	ldp	x22, x21, [sp, #160]
	stp	x24, x27, [x8, #184]
	ldp	x24, x23, [sp, #144]
	stp	x10, x4, [x8, #40]
	ldp	x28, x27, [sp, #112]
	stp	x6, x9, [x8, #72]
	stp	x2, x1, [x8, #88]
	stp	x7, x5, [x8, #104]
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w27
	.cfi_restore w28
	.cfi_restore w30
	ret
.Lfunc_end1:
	.size	_RNvCsndc0WgnAaH_9keccak2568keccak_f, .Lfunc_end1-_RNvCsndc0WgnAaH_9keccak2568keccak_f
	.cfi_endproc

	.section	.text.bcmp,"ax",@progbits
	.globl	bcmp
	.p2align	2
	.type	bcmp,@function
bcmp:
.Lfunc_begin2:
	.cfi_startproc
	cbz	x2, .LBB2_3
.LBB2_1:
	ldrb	w8, [x0], #1
	ldrb	w9, [x1], #1
	cmp	w8, w9
	b.ne	.LBB2_4
	subs	x2, x2, #1
	//APP
	//NO_APP
	b.ne	.LBB2_1
.LBB2_3:
	mov	w0, wzr
	ret
.LBB2_4:
	mov	w0, #1
	ret
.Lfunc_end2:
	.size	bcmp, .Lfunc_end2-bcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	2
	.type	memcpy,@function
memcpy:
.Lfunc_begin3:
	.cfi_startproc
	orr	w8, w1, w0
	orr	w8, w8, w2
	tst	x8, #0x7
	b.eq	.LBB3_4
	cbz	x2, .LBB3_7
	mov	x8, x0
.LBB3_3:
	ldrb	w9, [x1], #1
	subs	x2, x2, #1
	strb	w9, [x8], #1
	//APP
	//NO_APP
	b.ne	.LBB3_3
	b	.LBB3_7
.LBB3_4:
	cbz	x2, .LBB3_7
	mov	x8, xzr
.LBB3_6:
	ldr	x9, [x1, x8]
	str	x9, [x0, x8]
	add	x8, x8, #8
	//APP
	//NO_APP
	cmp	x8, x2
	b.lo	.LBB3_6
.LBB3_7:
	ret
.Lfunc_end3:
	.size	memcpy, .Lfunc_end3-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	2
	.type	memset,@function
memset:
.Lfunc_begin4:
	.cfi_startproc
	orr	w8, w2, w0
	tst	x8, #0x7
	b.eq	.LBB4_4
	cbz	x2, .LBB4_7
	mov	x8, x0
.LBB4_3:
	subs	x2, x2, #1
	strb	w1, [x8], #1
	//APP
	//NO_APP
	b.ne	.LBB4_3
	b	.LBB4_7
.LBB4_4:
	cbz	x2, .LBB4_7
	and	w8, w1, #0xff
	mov	x9, #72340172838076673
	mul	x8, x8, x9
	mov	x9, xzr
.LBB4_6:
	str	x8, [x0, x9]
	add	x9, x9, #8
	//APP
	//NO_APP
	cmp	x9, x2
	b.lo	.LBB4_6
.LBB4_7:
	ret
.Lfunc_end4:
	.size	memset, .Lfunc_end4-memset
	.cfi_endproc

	.section	.text.transcript_absorb_nonce,"ax",@progbits
	.globl	transcript_absorb_nonce
	.p2align	2
	.type	transcript_absorb_nonce,@function
transcript_absorb_nonce:
.Lfunc_begin5:
	.cfi_startproc
	stp	x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	mov	x29, sp
	.cfi_def_cfa w29, 32
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -24
	.cfi_offset w29, -32
	.cfi_remember_state
	ldr	x8, [x0]
	cbnz	x8, .LBB5_6
	ldr	x8, [x0, #232]
	mov	x19, x0
	mov	x20, x1
	cmp	x8, #4
	b.ne	.LBB5_3
	add	x0, x19, #32
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	stp	xzr, xzr, [x19, #144]
	stp	xzr, xzr, [x19, #128]
	stp	xzr, xzr, [x19, #112]
	stp	xzr, xzr, [x19, #96]
	stp	xzr, xzr, [x19, #80]
	stp	xzr, xzr, [x19, #64]
	stp	xzr, xzr, [x19, #48]
	stp	xzr, xzr, [x19, #32]
	str	xzr, [x19, #232]
	b	.LBB5_4
.LBB5_3:
	lsl	x0, x8, #2
	cmp	x0, #22
	b.hs	.LBB5_5
.LBB5_4:
	add	x8, x19, #32
	mov	w10, #4
	add	x8, x8, x0, lsl #3
	add	x0, x19, #32
	stp	x20, xzr, [x8]
	ldr	x9, [x19, #232]
	stp	xzr, x10, [x8, #16]
	add	x8, x9, #1
	str	x8, [x19, #232]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldp	x12, x8, [x19, #48]
	mov	w11, #1
	ldp	x9, x10, [x19, #32]
	stp	xzr, xzr, [x19, #64]
	stp	xzr, xzr, [x19, #80]
	stp	xzr, xzr, [x19, #96]
	eor	x9, x8, x9
	eor	x8, x10, x8
	stp	xzr, xzr, [x19, #112]
	stp	x11, x9, [x19]
	stp	xzr, xzr, [x19, #128]
	stp	xzr, xzr, [x19, #144]
	stp	xzr, xzr, [x19, #32]
	stp	xzr, xzr, [x19, #48]
	str	xzr, [x19, #232]
	stp	x8, x12, [x19, #16]
	.cfi_def_cfa wsp, 32
	ldp	x20, x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB5_5:
	.cfi_restore_state
	add	x1, x0, #4
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB5_6:
	adrp	x0, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.2
	add	x0, x0, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.2
	adrp	x2, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.3
	add	x2, x2, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.3
	mov	w1, #69
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Lfunc_end5:
	.size	transcript_absorb_nonce, .Lfunc_end5-transcript_absorb_nonce
	.cfi_endproc

	.section	.text.transcript_keccak_f,"ax",@progbits
	.globl	transcript_keccak_f
	.p2align	2
	.type	transcript_keccak_f,@function
transcript_keccak_f:
.Lfunc_begin6:
	.cfi_startproc
	b	_RNvCsndc0WgnAaH_9keccak2568keccak_f
.Lfunc_end6:
	.size	transcript_keccak_f, .Lfunc_end6-transcript_keccak_f
	.cfi_endproc

	.section	.text.transcript_new,"ax",@progbits
	.globl	transcript_new
	.p2align	2
	.type	transcript_new,@function
transcript_new:
.Lfunc_begin7:
	.cfi_startproc
	sub	sp, sp, #336
	.cfi_def_cfa_offset 336
	stp	x29, x30, [sp, #304]
	stp	x28, x19, [sp, #320]
	add	x29, sp, #304
	.cfi_def_cfa w29, 32
	.cfi_offset w19, -8
	.cfi_offset w28, -16
	.cfi_offset w30, -24
	.cfi_offset w29, -32
	ldp	x8, x9, [x1]
	mov	x19, x0
	stp	xzr, xzr, [sp, #224]
	stp	xzr, xzr, [sp, #208]
	stp	x8, x9, [x29, #-64]
	ldp	x8, x10, [x1, #16]
	stp	xzr, xzr, [sp, #192]
	stp	xzr, xzr, [sp, #176]
	stp	x8, x10, [x29, #-48]
	ldp	x9, x8, [x2]
	stp	xzr, xzr, [sp, #160]
	stp	xzr, xzr, [sp, #144]
	stp	x9, x8, [x29, #-32]
	ldp	x10, x8, [x2, #16]
	stp	xzr, xzr, [sp, #128]
	stp	xzr, xzr, [sp, #112]
	stp	x10, x8, [x29, #-16]
	str	x9, [sp, #64]
	ldp	x9, x8, [x29, #-24]
	ldur	x11, [x29, #-8]
	str	xzr, [sp]
	str	xzr, [sp, #104]
	stp	x9, x8, [sp, #72]
	ldp	x8, x9, [x29, #-64]
	stp	x11, xzr, [sp, #88]
	stp	x8, x9, [sp, #32]
	ldp	x8, x10, [x29, #-48]
	stp	x8, x10, [sp, #48]
	mov	x8, sp
	add	x0, x8, #32
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x1, sp
	mov	x0, x19
	mov	w2, #240
	stp	xzr, xzr, [sp, #144]
	stp	xzr, xzr, [sp, #128]
	stp	xzr, xzr, [sp, #112]
	stp	xzr, xzr, [sp, #96]
	stp	xzr, xzr, [sp, #80]
	stp	xzr, xzr, [sp, #64]
	stp	xzr, xzr, [sp, #48]
	stp	xzr, xzr, [sp, #32]
	str	xzr, [sp, #232]
	bl	memcpy
	.cfi_def_cfa wsp, 336
	ldp	x28, x19, [sp, #320]
	ldp	x29, x30, [sp, #304]
	add	sp, sp, #336
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w28
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end7:
	.size	transcript_new, .Lfunc_end7-transcript_new
	.cfi_endproc

	.section	.text.transcript_observe,"ax",@progbits
	.globl	transcript_observe
	.p2align	2
	.type	transcript_observe,@function
transcript_observe:
.Lfunc_begin8:
	.cfi_startproc
	stp	x29, x30, [sp, #-48]!
	.cfi_def_cfa_offset 48
	stp	x22, x21, [sp, #16]
	stp	x20, x19, [sp, #32]
	mov	x29, sp
	.cfi_def_cfa w29, 48
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -40
	.cfi_offset w29, -48
	.cfi_remember_state
	ldr	x8, [x0]
	cbnz	x8, .LBB8_6
	ldr	x8, [x0, #232]
	ldp	x21, x22, [x1]
	ldr	x20, [x1, #16]
	mov	x19, x0
	cmp	x8, #4
	b.ne	.LBB8_3
	add	x0, x19, #32
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	stp	xzr, xzr, [x19, #144]
	stp	xzr, xzr, [x19, #128]
	stp	xzr, xzr, [x19, #112]
	stp	xzr, xzr, [x19, #96]
	stp	xzr, xzr, [x19, #80]
	stp	xzr, xzr, [x19, #64]
	stp	xzr, xzr, [x19, #48]
	stp	xzr, xzr, [x19, #32]
	str	xzr, [x19, #232]
	b	.LBB8_4
.LBB8_3:
	lsl	x0, x8, #2
	cmp	x0, #22
	b.hs	.LBB8_5
.LBB8_4:
	add	x8, x19, x0, lsl #3
	mov	w10, #1
	stp	x21, x22, [x8, #32]
	ldr	x9, [x19, #232]
	stp	x20, x10, [x8, #48]
	add	x8, x9, #1
	str	x8, [x19, #232]
	.cfi_def_cfa wsp, 48
	ldp	x20, x19, [sp, #32]
	ldp	x22, x21, [sp, #16]
	ldp	x29, x30, [sp], #48
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB8_5:
	.cfi_restore_state
	add	x1, x0, #4
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB8_6:
	adrp	x0, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.2
	add	x0, x0, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.2
	adrp	x2, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.3
	add	x2, x2, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.3
	mov	w1, #69
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Lfunc_end8:
	.size	transcript_observe, .Lfunc_end8-transcript_observe
	.cfi_endproc

	.section	.text.transcript_sample,"ax",@progbits
	.globl	transcript_sample
	.p2align	2
	.type	transcript_sample,@function
transcript_sample:
.Lfunc_begin9:
	.cfi_startproc
	stp	x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	mov	x29, sp
	.cfi_def_cfa w29, 32
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -24
	.cfi_offset w29, -32
	.cfi_remember_state
	ldr	x8, [x0]
	mov	x19, x1
	str	xzr, [x0]
	cmp	x8, #1
	b.ne	.LBB9_2
	ldp	x9, x10, [x0, #8]
	ldr	x8, [x0, #24]
	stp	x9, x10, [x19]
	str	x8, [x19, #16]
	.cfi_def_cfa wsp, 32
	ldp	x20, x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB9_2:
	.cfi_restore_state
	mov	x20, x0
	add	x0, x0, #32
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldp	x9, x10, [x20, #32]
	stp	xzr, xzr, [x20, #64]
	ldp	x8, x11, [x20, #48]
	stp	xzr, xzr, [x20, #80]
	stp	xzr, xzr, [x20, #96]
	stp	xzr, xzr, [x20, #112]
	eor	x9, x11, x9
	eor	x10, x10, x11
	stp	xzr, xzr, [x20, #128]
	stp	xzr, xzr, [x20, #144]
	stp	xzr, xzr, [x20, #32]
	stp	xzr, xzr, [x20, #48]
	str	xzr, [x20, #232]
	stp	x9, x10, [x19]
	str	x8, [x19, #16]
	.cfi_def_cfa wsp, 32
	ldp	x20, x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end9:
	.size	transcript_sample, .Lfunc_end9-transcript_sample
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt,"ax",@progbits
	.p2align	2
	.type	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt,@function
_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt:
.Lfunc_begin10:
	.file	1 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panicking.rs"
	.loc	1 60 0
	.cfi_startproc
	stp	x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
.Ltmp0:
	.loc	1 80 14 prologue_end
	bl	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
.Ltmp1:
.Lfunc_end10:
	.size	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt, .Lfunc_end10-_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
	.cfi_endproc

	.section	.text.unlikely._RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail,@function
_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail:
.Lfunc_begin11:
	.file	2 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/slice/index.rs"
	.loc	2 39 0
	.cfi_startproc
	sub	sp, sp, #48
	.cfi_def_cfa_offset 48
	stp	x29, x30, [sp, #32]
	add	x29, sp, #32
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
.Ltmp2:
	.loc	2 40 8 prologue_end
	cmp	x0, #25
	b.ls	.LBB11_2
.Ltmp3:
	.file	3 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panic.rs"
	.loc	3 172 21
	adrp	x0, .Lanon.46a40f786ce4ddedc5d90764d599cb89.205
	add	x0, x0, :lo12:.Lanon.46a40f786ce4ddedc5d90764d599cb89.205
.Ltmp4:
	.loc	3 177 9
	adrp	x2, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.4
	add	x2, x2, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.4
	mov	x1, sp
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.LBB11_2:
	.loc	2 49 8
	cmp	x1, #25
	b.ls	.LBB11_4
.Ltmp5:
	.loc	3 172 21
	adrp	x0, .Lanon.46a40f786ce4ddedc5d90764d599cb89.203
	add	x0, x0, :lo12:.Lanon.46a40f786ce4ddedc5d90764d599cb89.203
.Ltmp6:
	.loc	3 177 9
	adrp	x2, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.4
	add	x2, x2, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.4
	mov	x1, sp
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.LBB11_4:
.Ltmp7:
	.loc	3 172 21
	adrp	x0, .Lanon.46a40f786ce4ddedc5d90764d599cb89.204
	add	x0, x0, :lo12:.Lanon.46a40f786ce4ddedc5d90764d599cb89.204
.Ltmp8:
	.loc	3 177 9
	adrp	x2, .Lanon.3cdf12a036b4b15431aa5677f9711c1a.4
	add	x2, x2, :lo12:.Lanon.3cdf12a036b4b15431aa5677f9711c1a.4
	mov	x1, sp
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Ltmp9:
.Lfunc_end11:
	.size	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail, .Lfunc_end11-_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
	.cfi_endproc
	.file	4 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/intrinsics/mod.rs"

	.type	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.0,@object
	.section	.rodata..Lanon.3cdf12a036b4b15431aa5677f9711c1a.0,"a",@progbits
	.p2align	3, 0x0
.Lanon.3cdf12a036b4b15431aa5677f9711c1a.0:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.0, 192

	.type	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.1,@object
	.section	.rodata.str1.1,"aMS",@progbits,1
.Lanon.3cdf12a036b4b15431aa5677f9711c1a.1:
	.asciz	"formal/lean_prover_asm/rustc/../../../crates/fiat_shamir_prover/src/state.rs"
	.size	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.1, 77

	.type	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.2,@object
	.section	.rodata..Lanon.3cdf12a036b4b15431aa5677f9711c1a.2,"a",@progbits
.Lanon.3cdf12a036b4b15431aa5677f9711c1a.2:
	.ascii	"a grind is followed by a challenge"
	.size	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.2, 34

	.type	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.3,@object
	.section	.data.rel.ro..Lanon.3cdf12a036b4b15431aa5677f9711c1a.3,"aw",@progbits
	.p2align	3, 0x0
.Lanon.3cdf12a036b4b15431aa5677f9711c1a.3:
	.xword	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.1
	.asciz	"L\000\000\000\000\000\000\000O\000\000\000\t\000\000"
	.size	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.3, 24

	.type	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.4,@object
	.section	.data.rel.ro..Lanon.3cdf12a036b4b15431aa5677f9711c1a.4,"aw",@progbits
	.p2align	3, 0x0
.Lanon.3cdf12a036b4b15431aa5677f9711c1a.4:
	.xword	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.1
	.asciz	"L\000\000\000\000\000\000\000U\000\000\000\023\000\000"
	.size	.Lanon.3cdf12a036b4b15431aa5677f9711c1a.4, 24

	.type	.Lanon.46a40f786ce4ddedc5d90764d599cb89.203,@object
	.section	.rodata.str1.1,"aMS",@progbits,1
.Lanon.46a40f786ce4ddedc5d90764d599cb89.203:
	.asciz	"\020range end index \300\" out of range for slice of length \300"
	.size	.Lanon.46a40f786ce4ddedc5d90764d599cb89.203, 55

	.type	.Lanon.46a40f786ce4ddedc5d90764d599cb89.204,@object
.Lanon.46a40f786ce4ddedc5d90764d599cb89.204:
	.asciz	"\026slice index starts at \300\r but ends at \300"
	.size	.Lanon.46a40f786ce4ddedc5d90764d599cb89.204, 40

	.type	.Lanon.46a40f786ce4ddedc5d90764d599cb89.205,@object
.Lanon.46a40f786ce4ddedc5d90764d599cb89.205:
	.asciz	"\022range start index \300\" out of range for slice of length \300"
	.size	.Lanon.46a40f786ce4ddedc5d90764d599cb89.205, 57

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
	.byte	63
	.byte	25
	.ascii	"\207\001"
	.byte	25
	.byte	0
	.byte	0
	.byte	4
	.byte	46
	.byte	0
	.byte	110
	.byte	14
	.byte	3
	.byte	14
	.byte	58
	.byte	11
	.byte	59
	.byte	5
	.ascii	"\207\001"
	.byte	25
	.byte	32
	.byte	11
	.byte	0
	.byte	0
	.byte	5
	.byte	46
	.byte	0
	.byte	110
	.byte	14
	.byte	3
	.byte	14
	.byte	58
	.byte	11
	.byte	59
	.byte	11
	.ascii	"\207\001"
	.byte	25
	.byte	32
	.byte	11
	.byte	0
	.byte	0
	.byte	6
	.byte	46
	.byte	1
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
	.byte	7
	.byte	29
	.byte	1
	.byte	49
	.byte	19
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	88
	.byte	11
	.byte	89
	.byte	11
	.byte	87
	.byte	11
	.byte	0
	.byte	0
	.byte	8
	.byte	29
	.byte	0
	.byte	49
	.byte	19
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	88
	.byte	11
	.byte	89
	.byte	5
	.byte	87
	.byte	11
	.byte	0
	.byte	0
	.byte	9
	.byte	29
	.byte	1
	.byte	49
	.byte	19
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	88
	.byte	11
	.byte	89
	.byte	11
	.byte	87
	.byte	11
	.ascii	"\266B"
	.byte	11
	.byte	0
	.byte	0
	.byte	10
	.byte	29
	.byte	0
	.byte	49
	.byte	19
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	88
	.byte	11
	.byte	89
	.byte	5
	.byte	87
	.byte	11
	.ascii	"\266B"
	.byte	11
	.byte	0
	.byte	0
	.byte	0
	.section	.debug_info,"",@progbits
.Lcu_begin0:
	.word	.Ldebug_info_end0-.Ldebug_info_start0
.Ldebug_info_start0:
	.hword	4
	.word	.debug_abbrev
	.byte	8
	.byte	1
	.word	.Linfo_string0
	.hword	28
	.word	.Linfo_string1
	.word	.Lline_table_start0
	.word	.Linfo_string2
	.xword	0
	.word	.Ldebug_ranges0
	.byte	2
	.word	.Linfo_string3
	.byte	2
	.word	.Linfo_string4
	.byte	3
	.xword	.Lfunc_begin10
	.word	.Lfunc_end10-.Lfunc_begin10
	.byte	1
	.byte	109
	.word	.Linfo_string16
	.word	.Linfo_string17
	.byte	1
	.byte	60


	.byte	0
	.byte	2
	.word	.Linfo_string5
	.byte	2
	.word	.Linfo_string6
	.byte	2
	.word	.Linfo_string7
	.byte	2
	.word	.Linfo_string8
	.byte	4
	.word	.Linfo_string9
	.word	.Linfo_string10
	.byte	4
	.hword	2623

	.byte	1
	.byte	4
	.word	.Linfo_string12
	.word	.Linfo_string10
	.byte	4
	.hword	2623

	.byte	1
	.byte	4
	.word	.Linfo_string14
	.word	.Linfo_string10
	.byte	4
	.hword	2623

	.byte	1
	.byte	0
	.byte	5
	.word	.Linfo_string11
	.word	.Linfo_string8
	.byte	3
	.byte	166

	.byte	1
	.byte	5
	.word	.Linfo_string13
	.word	.Linfo_string8
	.byte	3
	.byte	166

	.byte	1
	.byte	5
	.word	.Linfo_string15
	.word	.Linfo_string8
	.byte	3
	.byte	166

	.byte	1
	.byte	0
	.byte	6
	.xword	.Lfunc_begin11
	.word	.Lfunc_end11-.Lfunc_begin11
	.byte	1
	.byte	109
	.word	.Linfo_string18
	.word	.Linfo_string7
	.byte	2
	.byte	39
	.byte	3


	.byte	7
	.word	138
	.xword	.Ltmp3
	.word	.Ltmp4-.Ltmp3
	.byte	3
	.byte	177
	.byte	9
	.byte	8
	.word	98
	.xword	.Ltmp3
	.word	.Ltmp4-.Ltmp3
	.byte	4
	.hword	2636
	.byte	9
	.byte	0
	.byte	9
	.word	150
	.xword	.Ltmp5
	.word	.Ltmp6-.Ltmp5
	.byte	3
	.byte	177
	.byte	9
	.byte	2
	.byte	10
	.word	111
	.xword	.Ltmp5
	.word	.Ltmp6-.Ltmp5
	.byte	4
	.hword	2636
	.byte	9
	.byte	2
	.byte	0
	.byte	9
	.word	162
	.xword	.Ltmp7
	.word	.Ltmp8-.Ltmp7
	.byte	3
	.byte	177
	.byte	9
	.byte	4
	.byte	10
	.word	124
	.xword	.Ltmp7
	.word	.Ltmp8-.Ltmp7
	.byte	4
	.hword	2636
	.byte	9
	.byte	4
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
.Ldebug_info_end0:
	.section	.text.unlikely._RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt,"ax",@progbits
.Lsec_end0:
	.section	.text.unlikely._RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail,"ax",@progbits
.Lsec_end1:
	.section	.debug_aranges,"",@progbits
	.word	60
	.hword	2
	.word	.Lcu_begin0
	.byte	8
	.byte	0
	.zero	4,255
	.xword	.Lfunc_begin10
	.xword	.Lsec_end0-.Lfunc_begin10
	.xword	.Lfunc_begin11
	.xword	.Lsec_end1-.Lfunc_begin11
	.xword	0
	.xword	0
	.section	.debug_ranges,"",@progbits
.Ldebug_ranges0:
	.xword	.Lfunc_begin10
	.xword	.Lfunc_end10
	.xword	.Lfunc_begin11
	.xword	.Lfunc_end11
	.xword	0
	.xword	0
	.section	.debug_str,"MS",@progbits,1
.Linfo_string0:
	.asciz	"clang LLVM (rustc version 1.99.1 (58cf8f9c3 2026-10-13))"
.Linfo_string1:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/lib.rs/@/core.6121d71b78da2427-cgu.0"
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
	.asciz	"slice_index_fail"
.Linfo_string8:
	.asciz	"do_panic"
.Linfo_string9:
	.asciz	"_RNvNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail8do_panic7runtime"
.Linfo_string10:
	.asciz	"runtime"
.Linfo_string11:
	.asciz	"_RNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail8do_panic"
.Linfo_string12:
	.asciz	"_RNvNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fails_8do_panic7runtime"
.Linfo_string13:
	.asciz	"_RNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fails_8do_panic"
.Linfo_string14:
	.asciz	"_RNvNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fails0_8do_panic7runtime"
.Linfo_string15:
	.asciz	"_RNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fails0_8do_panic"
.Linfo_string16:
	.asciz	"_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt"
.Linfo_string17:
	.asciz	"panic_fmt"
.Linfo_string18:
	.asciz	"_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail"
	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
	.section	.debug_line,"",@progbits
.Lline_table_start0:
