	.file	"signatures.2a34a834e9d96c0-cgu.0"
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

	.section	.text.bcmp,"ax",@progbits
	.globl	bcmp
	.p2align	2
	.type	bcmp,@function
bcmp:
.Lfunc_begin1:
	.cfi_startproc
	cbz	x2, .LBB1_3
.LBB1_1:
	ldrb	w8, [x0], #1
	ldrb	w9, [x1], #1
	cmp	w8, w9
	b.ne	.LBB1_4
	subs	x2, x2, #1
	//APP
	//NO_APP
	b.ne	.LBB1_1
.LBB1_3:
	mov	w0, wzr
	ret
.LBB1_4:
	mov	w0, #1
	ret
.Lfunc_end1:
	.size	bcmp, .Lfunc_end1-bcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	2
	.type	memcpy,@function
memcpy:
.Lfunc_begin2:
	.cfi_startproc
	orr	w8, w1, w0
	orr	w8, w8, w2
	tst	x8, #0x7
	b.eq	.LBB2_4
	cbz	x2, .LBB2_7
	mov	x8, x0
.LBB2_3:
	ldrb	w9, [x1], #1
	subs	x2, x2, #1
	strb	w9, [x8], #1
	//APP
	//NO_APP
	b.ne	.LBB2_3
	b	.LBB2_7
.LBB2_4:
	cbz	x2, .LBB2_7
	mov	x8, xzr
.LBB2_6:
	ldr	x9, [x1, x8]
	str	x9, [x0, x8]
	add	x8, x8, #8
	//APP
	//NO_APP
	cmp	x8, x2
	b.lo	.LBB2_6
.LBB2_7:
	ret
.Lfunc_end2:
	.size	memcpy, .Lfunc_end2-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	2
	.type	memset,@function
memset:
.Lfunc_begin3:
	.cfi_startproc
	orr	w8, w2, w0
	tst	x8, #0x7
	b.eq	.LBB3_4
	cbz	x2, .LBB3_7
	mov	x8, x0
.LBB3_3:
	subs	x2, x2, #1
	strb	w1, [x8], #1
	//APP
	//NO_APP
	b.ne	.LBB3_3
	b	.LBB3_7
.LBB3_4:
	cbz	x2, .LBB3_7
	and	w8, w1, #0xff
	mov	x9, #72340172838076673
	mul	x8, x8, x9
	mov	x9, xzr
.LBB3_6:
	str	x8, [x0, x9]
	add	x9, x9, #8
	//APP
	//NO_APP
	cmp	x9, x2
	b.lo	.LBB3_6
.LBB3_7:
	ret
.Lfunc_end3:
	.size	memset, .Lfunc_end3-memset
	.cfi_endproc

	.section	.text.sphincs_verify,"ax",@progbits
	.globl	sphincs_verify
	.p2align	2
	.type	sphincs_verify,@function
sphincs_verify:
.Lfunc_begin4:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	mov	x29, sp
	.cfi_def_cfa w29, 96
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
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	sub	x9, sp, #6, lsl #12
.LBB4_1:
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp]
	cmp	sp, x9
	b.ne	.LBB4_1
	sub	sp, sp, #1456
	ldr	xzr, [sp]
	ldp	x8, x9, [x0]
	ldrh	w10, [x0, #16]
	add	x21, sp, #5, lsl #12
	add	x27, sp, #3, lsl #12
	add	x26, sp, #2, lsl #12
	add	x24, sp, #2, lsl #12
	add	x22, sp, #5, lsl #12
	stp	x1, x8, [sp, #56]
	ldur	x8, [x0, #18]
	mov	x20, x2
	str	x9, [sp, #72]
	ldur	x9, [x0, #26]
	add	x21, x21, #2072
	stur	x8, [sp, #82]
	ldrh	w8, [x0, #34]
	add	x27, x27, #3784
	stur	x9, [sp, #90]
	add	x26, x26, #2336
	add	x24, x24, #1840
	strh	w8, [sp, #98]
	ldp	x9, x8, [x2]
	strh	w10, [sp, #80]
	mov	w10, #5562
	add	x23, sp, #100
	add	x10, x2, x10
	add	x22, x22, #3368
	add	x25, x2, #108
	str	x9, [sp, #10032]
	ldrh	w9, [x2, #16]
	mov	x28, #-5544
	mov	w19, #5544
	str	x10, [sp, #40]
	str	x8, [sp, #10040]
	strh	w9, [x24, #16]
.LBB4_3:
	ldp	x8, x9, [x25, #-72]
	add	x1, sp, #5, lsl #12
	ldurh	w10, [x25, #-56]
	add	x0, sp, #100
	add	x1, x1, #3368
	mov	w2, #180
	str	x8, [sp, #23848]
	ldur	x8, [x25, #-54]
	str	x9, [sp, #23856]
	ldur	x9, [x25, #-46]
	stur	x8, [x22, #18]
	ldurh	w8, [x25, #-38]
	stur	x9, [x22, #26]
	ldur	x9, [x25, #-36]
	sturh	w8, [x22, #34]
	ldur	x8, [x25, #-28]
	stur	x9, [x22, #36]
	ldurh	w9, [x25, #-20]
	stur	x8, [x22, #44]
	ldurh	w8, [x25, #-2]
	sturh	w9, [x22, #52]
	ldur	x9, [x25, #-10]
	sturh	w8, [x22, #70]
	ldur	x8, [x25, #-18]
	stur	x9, [x22, #62]
	ldrh	w9, [x25, #16]
	stur	x8, [x22, #54]
	sturh	w9, [x22, #88]
	ldp	x9, x8, [x25]
	strh	w10, [x21, #1312]
	ldur	x10, [x25, #18]
	stp	x9, x8, [x22, #72]
	ldrh	w9, [x25, #34]
	ldur	x8, [x25, #26]
	stur	x10, [x22, #90]
	ldur	x10, [x25, #36]
	sturh	w9, [x22, #106]
	ldur	x9, [x25, #44]
	stur	x8, [x22, #98]
	ldrh	w8, [x25, #52]
	stur	x9, [x22, #116]
	ldur	x9, [x25, #62]
	stur	x10, [x22, #108]
	ldur	x10, [x25, #54]
	sturh	w8, [x22, #124]
	ldrh	w8, [x25, #70]
	stur	x9, [x22, #134]
	stur	x10, [x22, #126]
	ldp	x10, x9, [x25, #72]
	sturh	w8, [x22, #142]
	ldrh	w8, [x25, #88]
	sturh	w8, [x22, #160]
	ldrh	w8, [x25, #106]
	stp	x10, x9, [x22, #144]
	ldur	x9, [x25, #98]
	ldur	x10, [x25, #90]
	sturh	w8, [x22, #178]
	stur	x9, [x22, #170]
	stur	x10, [x22, #162]
	bl	memcpy
	ldur	x8, [x25, #-90]
	ldur	x9, [x25, #-82]
	add	x0, sp, #5, lsl #12
	ldurh	w10, [x25, #-74]
	add	x0, x0, #3368
	add	x1, sp, #100
	mov	w2, #198
	stur	x8, [x23, #180]
	stur	x9, [x23, #188]
	sturh	w10, [x23, #196]
	bl	memcpy
	add	x8, x26, x28
	add	x1, sp, #5, lsl #12
	mov	w2, #198
	add	x0, x8, x19
	add	x1, x1, #3368
	bl	memcpy
	adds	x28, x28, #198
	add	x25, x25, #198
	b.ne	.LBB4_3
	add	x22, sp, #2, lsl #12
	mov	w1, wzr
	mov	w2, #324
	add	x22, x22, #1864
	add	x0, x22, #144
	bl	memset
	ldr	x21, [sp, #40]
	mov	x8, xzr
	add	x10, sp, #100
	ldr	w9, [x21]
	str	w9, [sp, #48]
	mov	w9, #5566
	add	x9, x20, x9
.LBB4_5:
	add	x11, x9, x8
	add	x13, x10, x8
	add	x8, x8, #18
	ldp	x12, x14, [x11]
	ldrh	w11, [x11, #16]
	cmp	x8, #1296
	strh	w11, [x13, #16]
	stp	x12, x14, [x13]
	b.ne	.LBB4_5
	add	x0, sp, #5, lsl #12
	add	x1, sp, #100
	mov	w2, #1296
	add	x0, x0, #3368
	add	x25, sp, #100
	bl	memcpy
	mov	w8, #6862
	ldrh	w9, [x20, #6878]
	ldr	x10, [x20, #6880]
	add	x8, x20, x8
	mov	w11, #6898
	add	x0, sp, #5, lsl #12
	strh	w9, [x24, #40]
	ldp	x9, x8, [x8]
	stur	x10, [x24, #42]
	ldr	x10, [x20, #6888]
	add	x1, sp, #5, lsl #12
	add	x0, x0, #776
	add	x1, x1, #3368
	mov	w2, #1296
	str	x8, [sp, #10064]
	ldrh	w8, [x20, #6896]
	str	x9, [sp, #10056]
	add	x9, x20, x11
	stur	x10, [x24, #50]
	strh	w8, [x24, #58]
	ldp	x10, x8, [x9]
	mov	w9, #6916
	add	x9, x20, x9
	stur	x10, [x24, #60]
	ldrh	w10, [x20, #6914]
	stur	x8, [x24, #68]
	ldrh	w8, [x20, #6932]
	strh	w10, [x24, #76]
	ldp	x9, x10, [x9]
	strh	w8, [x24, #94]
	mov	w8, #6934
	add	x8, x20, x8
	stur	x10, [x24, #86]
	ldrh	w10, [x20, #6950]
	stur	x9, [x24, #78]
	ldp	x8, x9, [x8]
	strh	w10, [x24, #112]
	ldr	x10, [x20, #6952]
	str	x8, [sp, #10128]
	ldr	x8, [x20, #6960]
	str	x9, [sp, #10136]
	mov	w9, #6970
	stur	x10, [x24, #114]
	ldrh	w10, [x20, #6968]
	add	x9, x20, x9
	stur	x8, [x24, #122]
	ldrh	w8, [x20, #6986]
	strh	w10, [x24, #130]
	ldp	x9, x10, [x9]
	strh	w8, [x24, #148]
	mov	w8, #6988
	add	x8, x20, x8
	stur	x9, [x24, #132]
	ldp	x8, x9, [x8]
	stur	x10, [x24, #140]
	ldrh	w10, [x20, #7004]
	strh	w10, [x24, #166]
	stur	x9, [x24, #158]
	stur	x8, [x24, #150]
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #3576
	add	x1, x1, #776
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2280
	add	x1, x1, #3576
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2072
	add	x1, x1, #2280
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #984
	add	x1, x1, #2072
	bl	memcpy
	ldr	w9, [x21, #1444]
	mov	x8, xzr
	str	w9, [sp, #32]
	mov	w9, #7010
	add	x9, x20, x9
.LBB4_7:
	add	x10, x9, x8
	add	x12, x25, x8
	add	x8, x8, #18
	ldp	x11, x13, [x10]
	ldrh	w10, [x10, #16]
	cmp	x8, #1296
	strh	w10, [x12, #16]
	stp	x11, x13, [x12]
	b.ne	.LBB4_7
	add	x8, sp, #2, lsl #12
	add	x0, sp, #5, lsl #12
	add	x1, sp, #100
	add	x8, x8, #1864
	add	x0, x0, #3368
	mov	w2, #1296
	add	x28, x8, #252
	add	x19, x8, #270
	add	x25, sp, #100
	bl	memcpy
	mov	w8, #8306
	mov	w10, #8324
	add	x12, sp, #2, lsl #12
	add	x8, x20, x8
	add	x10, x20, x10
	add	x12, x12, #1864
	ldp	x9, x11, [x8]
	ldrh	w8, [x8, #16]
	add	x0, sp, #5, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	sturh	w8, [x22, #160]
	mov	w8, #8342
	add	x0, x0, #776
	stp	x9, x11, [x22, #144]
	ldp	x9, x11, [x10]
	ldrh	w10, [x10, #16]
	add	x8, x20, x8
	add	x1, x1, #3368
	stur	x9, [x24, #186]
	strh	w10, [x24, #202]
	ldp	x9, x10, [x8]
	stur	x11, [x24, #194]
	mov	w11, #8360
	ldrh	w8, [x8, #16]
	stur	x9, [x24, #204]
	add	x9, x20, x11
	mov	w11, #8396
	stur	x10, [x24, #212]
	ldrh	w9, [x9, #16]
	mov	w10, #8378
	strh	w8, [x24, #220]
	ldr	x8, [x20, #8368]
	add	x10, x20, x10
	strh	w9, [x24, #238]
	ldr	x9, [x20, #8360]
	add	x11, x20, x11
	stur	x8, [x24, #230]
	ldrh	w8, [x10, #16]
	stur	x9, [x24, #222]
	strh	w8, [x24, #256]
	ldp	x8, x9, [x10]
	mov	w10, #8414
	str	x9, [sp, #10280]
	str	x8, [sp, #10272]
	ldp	x9, x8, [x11]
	stur	x9, [x12, #234]
	add	x9, x20, x10
	ldrh	w10, [x11, #16]
	stur	x8, [x12, #242]
	strh	w10, [x12, #250]
	ldrh	w10, [x9, #16]
	ldp	x9, x8, [x9]
	strh	w10, [x12, #268]
	ldr	x10, [x20, #8440]
	str	x8, [x28, #8]
	mov	w8, #8432
	add	x8, x20, x8
	stur	x9, [x12, #252]
	ldr	x9, [x20, #8432]
	ldrh	w8, [x8, #16]
	stp	x9, x10, [x19]
	strh	w8, [x12, #286]
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #3576
	add	x1, x1, #776
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2280
	add	x1, x1, #3576
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2072
	add	x1, x1, #2280
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #3784
	add	x1, x1, #2072
	bl	memcpy
	ldr	w9, [x21, #2888]
	mov	x8, xzr
	str	w9, [sp, #40]
	mov	w9, #8454
	add	x9, x20, x9
.LBB4_9:
	add	x10, x9, x8
	add	x12, x25, x8
	add	x8, x8, #18
	ldp	x11, x13, [x10]
	ldrh	w10, [x10, #16]
	cmp	x8, #1296
	strh	w10, [x12, #16]
	stp	x11, x13, [x12]
	b.ne	.LBB4_9
	add	x8, sp, #2, lsl #12
	add	x0, sp, #5, lsl #12
	add	x1, sp, #100
	add	x8, x8, #1864
	add	x0, x0, #3368
	mov	w2, #1296
	add	x9, x8, #414
	add	x26, x8, #396
	add	x28, x8, #378
	add	x22, x8, #342
	add	x21, x8, #324
	add	x25, x8, #306
	add	x8, x8, #450
	stp	x9, x8, [sp, #16]
	bl	memcpy
	mov	w8, #9750
	add	x19, sp, #2, lsl #12
	mov	w11, #9768
	add	x8, x20, x8
	add	x19, x19, #1864
	add	x11, x20, x11
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	ldrh	w11, [x11, #16]
	ldr	x12, [sp, #16]
	add	x0, sp, #5, lsl #12
	strh	w8, [x19, #304]
	mov	w8, #9786
	add	x1, sp, #5, lsl #12
	str	x9, [sp, #10344]
	ldr	x9, [x20, #9768]
	add	x8, x20, x8
	str	x10, [sp, #10352]
	ldr	x10, [x20, #9776]
	add	x0, x0, #776
	strh	w11, [x19, #322]
	mov	w11, #9804
	add	x1, x1, #3368
	stp	x9, x10, [x25]
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	add	x11, x20, x11
	mov	w2, #1296
	stp	x9, x10, [x21]
	mov	w10, #9822
	mov	w21, #9912
	strh	w8, [x19, #340]
	ldp	x9, x8, [x11]
	add	x10, x20, x10
	ldrh	w11, [x11, #16]
	stp	x9, x8, [x22]
	ldp	x8, x9, [x10]
	strh	w11, [x19, #358]
	mov	w11, #9840
	str	x8, [sp, #10416]
	ldrh	w8, [x10, #16]
	add	x10, x20, x11
	str	x9, [sp, #10424]
	ldr	x9, [x20, #9840]
	mov	w11, #9858
	strh	w8, [x19, #376]
	ldr	x8, [x20, #9848]
	ldrh	w10, [x10, #16]
	add	x11, x20, x11
	stp	x9, x8, [x28]
	mov	w9, #9876
	strh	w10, [x19, #394]
	ldp	x10, x8, [x11]
	ldrh	w11, [x11, #16]
	add	x9, x20, x9
	stp	x10, x8, [x26]
	mov	w10, #9894
	strh	w11, [x19, #412]
	ldp	x11, x8, [x9]
	ldrh	w9, [x9, #16]
	add	x10, x20, x10
	stp	x11, x8, [x12]
	ldr	x11, [sp, #24]
	strh	w9, [x19, #430]
	ldp	x8, x9, [x10]
	str	x8, [sp, #10488]
	ldrh	w8, [x10, #16]
	add	x10, x20, x21
	str	x9, [sp, #10496]
	ldr	x9, [x20, #9920]
	ldrh	w10, [x10, #16]
	strh	w8, [x19, #448]
	ldr	x8, [x20, #9912]
	add	x20, sp, #5, lsl #12
	strh	w10, [x19, #466]
	add	x20, x20, #776
	stp	x8, x9, [x11]
	ldr	w8, [sp, #48]
	ldr	w9, [sp, #32]
	rev	w22, w8
	ldr	w8, [sp, #40]
	rev	w26, w9
	rev	w25, w8
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #3576
	add	x1, x1, #776
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2280
	add	x1, x1, #3576
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2072
	add	x1, x1, #2280
	bl	memcpy
	ldrh	w8, [x24, #16]
	add	x28, sp, #100
	ldr	x9, [sp, #10032]
	ldr	x10, [sp, #10040]
	add	x1, sp, #2, lsl #12
	add	x21, x28, x21
	add	x0, sp, #100
	add	x1, x1, #2336
	mov	w2, #5544
	strh	w8, [x21, #16]
	mov	w24, #5544
	str	x9, [x23, #9912]
	str	x10, [x23, #9920]
	bl	memcpy
	add	x1, sp, #4, lsl #12
	add	x0, x28, x24
	mov	w2, #1296
	add	x1, x1, #984
	bl	memcpy
	mov	w8, #6844
	add	x1, sp, #3, lsl #12
	mov	w2, #1296
	add	x0, x28, x8
	add	x1, x1, #3784
	str	w22, [sp, #6940]
	bl	memcpy
	mov	w8, #8144
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x28, x8
	add	x1, x1, #2072
	str	w26, [sp, #8240]
	add	x22, sp, #100
	bl	memcpy
	mov	w8, #9444
	add	x1, sp, #2, lsl #12
	mov	w2, #468
	add	x0, x22, x8
	add	x1, x1, #1864
	str	w25, [sp, #9540]
	bl	memcpy
	ldr	x8, [x23, #9912]
	ldr	x9, [x23, #9920]
	add	x11, sp, #2, lsl #12
	ldrh	w10, [x21, #16]
	add	x11, x11, #2336
	ldr	x12, [sp, #56]
	str	x8, [sp, #10528]
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	str	x9, [sp, #10536]
	ldp	x8, x9, [sp, #64]
	strh	w10, [x19, #488]
	add	x10, sp, #64
	add	x0, x0, #3368
	add	x1, x1, #2336
	mov	w2, #132
	stur	x9, [x11, #26]
	ldur	x9, [x10, #18]
	stur	x8, [x11, #18]
	ldrh	w8, [sp, #80]
	stur	x9, [x11, #36]
	ldurh	w9, [x10, #34]
	strh	w8, [x11, #34]
	ldur	x8, [x10, #26]
	adrp	x10, .Lanon.cb197ab33080babb539ef87787977ec7.5
	add	x10, x10, :lo12:.Lanon.cb197ab33080babb539ef87787977ec7.5
	strh	w9, [x11, #52]
	ldr	x9, [x10, #32]
	stur	x8, [x11, #44]
	mov	w8, #12852
	strh	w8, [x11, #94]
	stur	x9, [x11, #86]
	ldp	x8, x9, [x10]
	stur	x8, [x11, #54]
	stur	x9, [x11, #62]
	ldp	x8, x9, [x10, #16]
	stur	x8, [x11, #70]
	ldr	w8, [x12, #32]
	stur	x9, [x11, #78]
	str	w8, [sp, #10656]
	ldp	x9, x8, [x12]
	str	x8, [sp, #10632]
	ldp	x10, x8, [x12, #16]
	str	x9, [sp, #10624]
	str	x10, [sp, #10640]
	str	x8, [sp, #10648]
	bl	memcpy
	add	x0, sp, #2, lsl #12
	mov	w1, wzr
	mov	w2, #344
	add	x0, x0, #2336
	bl	memset
	add	x0, sp, #2, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #132
	add	x0, x0, #2336
	add	x1, x1, #3368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	add	x0, x0, #776
	add	x1, x1, #2336
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	add	x0, sp, #2, lsl #12
	adrp	x1, .Lanon.cb197ab33080babb539ef87787977ec7.6
	add	x1, x1, :lo12:.Lanon.cb197ab33080babb539ef87787977ec7.6
	add	x0, x0, #2336
	mov	w2, #1
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	add	x0, x0, #2072
	add	x1, x1, #2336
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	add	x23, sp, #5, lsl #12
	add	x10, sp, #5, lsl #12
	mov	x8, xzr
	add	x23, x23, #776
	add	x10, x10, #2072
	ldr	w9, [x23, #1296]
	ldur	w10, [x10, #3]
	str	w9, [x27, #5216]
	add	x9, sp, #2, lsl #12
	stur	w10, [x23, #35]
	add	x9, x9, #2336
	mov	w10, #6
.LBB4_11:
	lsr	x13, x8, #3
	add	x14, x8, #2
	and	x18, x8, #0x6
	lsr	x16, x14, #3
	eor	x11, x18, #0x7
	eor	w18, w18, #0x6
	ldrb	w13, [x20, x13]
	and	w14, w14, #0x6
	add	x0, x8, #3
	ldrb	w16, [x20, x16]
	add	x15, x8, #4
	eor	w14, w14, #0x7
	lsr	w18, w13, w18
	lsr	x1, x0, #3
	lsr	x17, x15, #3
	lsr	w13, w13, w11
	lsr	w14, w16, w14
	bic	w16, w10, w0
	ldrb	w0, [x20, x1]
	and	w18, w18, #0x1
	ldrb	w17, [x20, x17]
	bfi	w18, w13, #1, #1
	ubfiz	w13, w14, #1, #1
	and	w14, w15, #0x6
	add	x12, x8, #6
	eor	w14, w14, #0x7
	lsr	w15, w0, w16
	add	x16, x8, #5
	lsr	w14, w17, w14
	orr	w13, w13, w18, lsl #2
	lsr	x17, x16, #3
	lsr	x0, x12, #3
	and	w12, w12, #0x6
	ubfiz	w14, w14, #1, #1
	bfxil	w13, w15, #0, #1
	bic	w16, w10, w16
	ldrb	w17, [x20, x17]
	ldrb	w15, [x20, x0]
	add	x0, x8, #7
	eor	w12, w12, #0x7
	lsr	x1, x0, #3
	orr	w13, w14, w13, lsl #2
	lsr	w14, w17, w16
	lsr	w12, w15, w12
	add	x18, x8, #8
	ldrb	w17, [x20, x1]
	lsr	x15, x18, #3
	add	x16, x8, #9
	bfxil	w13, w14, #0, #1
	ubfiz	w12, w12, #2, #1
	bic	w14, w10, w0
	lsr	x18, x16, #3
	lsr	w14, w17, w14
	mvn	w16, w16
	orr	w12, w12, w13, lsl #3
	ldrb	w13, [x20, x15]
	add	x8, x8, #10
	ubfiz	w14, w14, #1, #1
	ldrb	w15, [x20, x18]
	cmp	x8, #280
	and	x12, x12, #0x3fc
	lsr	x11, x13, x11
	and	x13, x16, #0x6
	orr	x12, x12, x14
	lsr	x13, x15, x13
	bfxil	x12, x11, #0, #1
	and	x11, x13, #0x1
	orr	x11, x11, x12, lsl #1
	str	x11, [x9], #8
	b.ne	.LBB4_11
	ldrb	w8, [x23, #36]
	ldrb	w9, [x23, #35]
	add	x1, sp, #2, lsl #12
	ldrb	w10, [x23, #37]
	ldrb	w21, [x23, #38]
	add	x1, x1, #2336
	lsl	x8, x8, #8
	mov	w2, #224
	add	x19, sp, #2, lsl #12
	add	x19, x19, #2336
	orr	x8, x8, x9, lsl #16
	mov	x9, x21
	orr	x8, x8, x10
	lsl	x20, x8, #8
	bfi	x9, x8, #8, #18
	add	x8, sp, #5, lsl #12
	add	x8, x8, #2072
	add	x24, x8, #8
	and	x8, x20, #0x3ffff00
	str	x9, [sp, #22552]
	mov	x0, x24
	str	x8, [sp, #8]
	bl	memcpy
	ubfx	x9, x20, #8, #18
	add	x8, sp, #5, lsl #12
	mov	x28, xzr
	add	x8, x8, #3368
	str	x20, [sp]
	add	x25, x19, #200
	stp	x9, x21, [sp, #16]
	lsl	w21, w21, #24
	mov	w10, #198
	add	x20, x8, #200
	rev	x26, x9
	add	x8, sp, #100
	mov	w9, #3
	mov	w19, #136
	stp	x24, x26, [sp, #32]
.LBB4_13:
	ldr	x11, [x24, x28, lsl #3]
	madd	x22, x28, x10, x8
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2336
	mov	w1, wzr
	mov	w2, #344
	orr	w8, w11, w28, lsl #10
	strb	wzr, [x23]
	stur	x26, [x23, #1]
	rev	w8, w8
	str	x11, [sp, #56]
	strb	w9, [x23, #9]
	stur	w21, [x23, #10]
	stur	wzr, [x23, #14]
	stur	w8, [x23, #18]
	bl	memset
	add	x0, sp, #2, lsl #12
	add	x1, sp, #64
	mov	w2, #18
	add	x0, x0, #2336
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #22
	add	x0, x0, #2336
	add	x1, x1, #776
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #344
	add	x0, x0, #3368
	add	x1, x1, #2336
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, x22, #180
	mov	w2, #18
	add	x0, x0, #3368
	str	x22, [sp, #48]
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	add	x0, x0, #984
	add	x1, x1, #3368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	mov	x24, xzr
.LBB4_14:
	mov	w8, #18
	ldp	x9, x13, [sp, #48]
	madd	x8, x24, x8, x9
	mov	w11, #1
	ldrh	w12, [x27, #1312]
	lsl	x11, x11, x24
	ldr	x9, [sp, #17368]
	ldr	x10, [sp, #17376]
	strh	w12, [x27, #3904]
	add	x12, sp, #4, lsl #12
	add	x0, sp, #2, lsl #12
	tst	x11, x13
	add	x12, x12, #3576
	str	x9, [sp, #19960]
	str	x10, [sp, #19968]
	add	x0, x0, #2336
	mov	w1, wzr
	csel	x9, x12, x8, eq
	csel	x8, x8, x12, eq
	mov	w2, #344
	ldp	x10, x11, [x9]
	ldrh	w9, [x9, #16]
	strb	wzr, [x27]
	strh	w9, [x27, #2608]
	str	x10, [sp, #18664]
	ldp	x10, x9, [x8]
	str	x11, [sp, #18672]
	ldrh	w8, [x8, #16]
	add	x11, sp, #4, lsl #12
	add	x11, x11, #2280
	stur	x26, [x27, #1]
	mov	w26, w21
	stur	x9, [x11, #26]
	lsr	x9, x13, x24
	sturh	w8, [x11, #34]
	mov	w8, #9
	sub	w8, w8, w24
	lsr	x9, x9, #1
	stur	x10, [x11, #18]
	lsl	w8, w28, w8
	add	w10, w24, #1
	mov	w11, #3
	strb	w11, [x27, #9]
	orr	w8, w8, w9
	rev	w9, w10
	stur	w21, [x27, #10]
	rev	w8, w8
	stur	w9, [x27, #14]
	stur	w8, [x27, #18]
	bl	memset
	ldr	x10, [sp, #10864]
	ldp	x8, x9, [sp, #64]
	ldrh	w11, [sp, #80]
	add	x0, x10, #18
	cmp	x0, #136
	stp	x8, x9, [x25]
	strh	w11, [x25, #16]
	str	x0, [sp, #10864]
	b.ne	.LBB4_16
	ldr	x9, [sp, #10728]
	ldr	x14, [sp, #10528]
	ldr	x10, [sp, #10736]
	ldr	x15, [sp, #10536]
	ldr	x8, [sp, #10744]
	ldr	x16, [sp, #10752]
	eor	x9, x14, x9
	ldr	x14, [sp, #10552]
	ldr	x12, [sp, #10760]
	eor	x10, x15, x10
	str	x9, [sp, #10528]
	ldr	x9, [sp, #10544]
	str	x10, [sp, #10536]
	ldr	x10, [sp, #10560]
	ldr	x13, [sp, #10768]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #10776]
	str	x8, [sp, #10544]
	ldr	x8, [sp, #10568]
	ldr	x15, [sp, #10784]
	str	x9, [sp, #10552]
	eor	x9, x10, x12
	ldr	x10, [sp, #10576]
	eor	x8, x8, x13
	ldr	x18, [sp, #10792]
	ldr	x12, [sp, #10584]
	ldr	x13, [sp, #10592]
	ldr	x14, [sp, #10800]
	ldr	x0, [sp, #10600]
	str	x8, [sp, #10568]
	eor	x8, x10, x11
	ldr	x16, [sp, #10808]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2336
	str	x9, [sp, #10560]
	eor	x9, x12, x15
	ldr	x13, [sp, #10816]
	str	x8, [sp, #10576]
	ldr	x8, [sp, #10616]
	ldr	x12, [sp, #10608]
	ldr	x14, [sp, #10824]
	str	x9, [sp, #10584]
	eor	x8, x8, x13
	ldr	x9, [sp, #10624]
	str	x10, [sp, #10592]
	eor	x12, x12, x16
	ldr	x10, [sp, #10832]
	str	x11, [sp, #10600]
	eor	x9, x9, x14
	ldr	x11, [sp, #10632]
	ldr	x13, [sp, #10840]
	str	x8, [sp, #10616]
	ldr	x8, [sp, #10640]
	ldr	x17, [sp, #10656]
	eor	x10, x11, x10
	str	x12, [sp, #10608]
	ldr	x11, [sp, #10848]
	eor	x8, x8, x13
	str	x9, [sp, #10624]
	ldr	x9, [sp, #10648]
	ldr	x12, [sp, #10856]
	str	x8, [sp, #10640]
	eor	x9, x9, x11
	str	x10, [sp, #10632]
	eor	x8, x17, x12
	str	x9, [sp, #10648]
	str	x8, [sp, #10656]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [sp, #10864]
.LBB4_16:
	add	x21, sp, #3, lsl #12
	mov	w23, #22
	add	x21, x21, #3784
	b	.LBB4_18
.LBB4_17:
	sub	x23, x23, x22
	add	x21, x21, x22
	cbz	x23, .LBB4_22
.LBB4_18:
	sub	x8, x19, x0
	cmp	x23, x8
	csel	x22, x23, x8, lo
	add	x1, x22, x0
	cmp	x1, x0
	b.lo	.LBB4_53
	cmp	x1, #137
	b.hs	.LBB4_53
	add	x0, x25, x0
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #10864]
	add	x0, x8, x22
	cmp	x0, #136
	str	x0, [sp, #10864]
	b.ne	.LBB4_17
	ldr	x9, [sp, #10728]
	ldr	x14, [sp, #10528]
	ldr	x10, [sp, #10736]
	ldr	x15, [sp, #10536]
	ldr	x8, [sp, #10744]
	ldr	x16, [sp, #10752]
	eor	x9, x14, x9
	ldr	x14, [sp, #10552]
	ldr	x12, [sp, #10760]
	eor	x10, x15, x10
	str	x9, [sp, #10528]
	ldr	x9, [sp, #10544]
	str	x10, [sp, #10536]
	ldr	x10, [sp, #10560]
	ldr	x13, [sp, #10768]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #10776]
	str	x8, [sp, #10544]
	ldr	x8, [sp, #10568]
	ldr	x15, [sp, #10784]
	str	x9, [sp, #10552]
	eor	x9, x10, x12
	ldr	x10, [sp, #10576]
	eor	x8, x8, x13
	ldr	x18, [sp, #10792]
	ldr	x12, [sp, #10584]
	ldr	x13, [sp, #10592]
	ldr	x14, [sp, #10800]
	ldr	x0, [sp, #10600]
	str	x8, [sp, #10568]
	eor	x8, x10, x11
	ldr	x16, [sp, #10808]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2336
	str	x9, [sp, #10560]
	eor	x9, x12, x15
	ldr	x13, [sp, #10816]
	str	x8, [sp, #10576]
	ldr	x8, [sp, #10616]
	ldr	x12, [sp, #10608]
	ldr	x14, [sp, #10824]
	str	x9, [sp, #10584]
	eor	x8, x8, x13
	ldr	x9, [sp, #10624]
	str	x10, [sp, #10592]
	eor	x12, x12, x16
	ldr	x10, [sp, #10832]
	str	x11, [sp, #10600]
	eor	x9, x9, x14
	ldr	x11, [sp, #10632]
	ldr	x13, [sp, #10840]
	str	x8, [sp, #10616]
	ldr	x8, [sp, #10640]
	ldr	x17, [sp, #10656]
	eor	x10, x11, x10
	str	x12, [sp, #10608]
	ldr	x11, [sp, #10848]
	eor	x8, x8, x13
	str	x9, [sp, #10624]
	ldr	x9, [sp, #10648]
	ldr	x12, [sp, #10856]
	str	x8, [sp, #10640]
	eor	x9, x9, x11
	str	x10, [sp, #10632]
	eor	x8, x17, x12
	str	x9, [sp, #10648]
	str	x8, [sp, #10656]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [sp, #10864]
	b	.LBB4_17
.LBB4_22:
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #344
	add	x0, x0, #3368
	add	x1, x1, #2336
	mov	x27, x28
	bl	memcpy
	ldr	x23, [sp, #24184]
	add	x21, sp, #4, lsl #12
	mov	w28, #36
	add	x21, x21, #2280
	b	.LBB4_24
.LBB4_23:
	sub	x28, x28, x22
	add	x21, x21, x22
	cbz	x28, .LBB4_28
.LBB4_24:
	sub	x8, x19, x23
	cmp	x28, x8
	csel	x22, x28, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_54
	cmp	x1, #137
	b.hs	.LBB4_54
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #24184]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #24184]
	b.ne	.LBB4_23
	ldr	x9, [sp, #24048]
	ldr	x14, [sp, #23848]
	ldr	x10, [sp, #24056]
	ldr	x15, [sp, #23856]
	ldr	x8, [sp, #24064]
	ldr	x16, [sp, #24072]
	eor	x9, x14, x9
	ldr	x14, [sp, #23872]
	ldr	x12, [sp, #24080]
	eor	x10, x15, x10
	str	x9, [sp, #23848]
	ldr	x9, [sp, #23864]
	str	x10, [sp, #23856]
	ldr	x10, [sp, #23880]
	ldr	x13, [sp, #24088]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #24096]
	str	x8, [sp, #23864]
	ldr	x8, [sp, #23888]
	ldr	x15, [sp, #24104]
	str	x9, [sp, #23872]
	eor	x9, x10, x12
	ldr	x10, [sp, #23896]
	eor	x8, x8, x13
	ldr	x18, [sp, #24112]
	ldr	x12, [sp, #23904]
	ldr	x13, [sp, #23912]
	ldr	x14, [sp, #24120]
	ldr	x0, [sp, #23920]
	str	x8, [sp, #23888]
	eor	x8, x10, x11
	ldr	x16, [sp, #24128]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #5, lsl #12
	add	x0, x0, #3368
	str	x9, [sp, #23880]
	eor	x9, x12, x15
	ldr	x13, [sp, #24136]
	str	x8, [sp, #23896]
	ldr	x8, [sp, #23936]
	ldr	x12, [sp, #23928]
	ldr	x14, [sp, #24144]
	str	x9, [sp, #23904]
	eor	x8, x8, x13
	ldr	x9, [sp, #23944]
	str	x10, [sp, #23912]
	eor	x12, x12, x16
	ldr	x10, [sp, #24152]
	str	x11, [sp, #23920]
	eor	x9, x9, x14
	ldr	x11, [sp, #23952]
	ldr	x13, [sp, #24160]
	str	x8, [sp, #23936]
	ldr	x8, [sp, #23960]
	ldr	x17, [sp, #23976]
	eor	x10, x11, x10
	str	x12, [sp, #23928]
	ldr	x11, [sp, #24168]
	eor	x8, x8, x13
	str	x9, [sp, #23944]
	ldr	x9, [sp, #23968]
	ldr	x12, [sp, #24176]
	str	x8, [sp, #23960]
	eor	x9, x9, x11
	str	x10, [sp, #23952]
	eor	x8, x17, x12
	str	x9, [sp, #23968]
	str	x8, [sp, #23976]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #24184]
	b	.LBB4_23
.LBB4_28:
	add	x0, sp, #2, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #200
	add	x0, x0, #2336
	add	x1, x1, #3368
	bl	memcpy
	cmp	x23, #137
	b.hs	.LBB4_55
	add	x0, sp, #5, lsl #12
	mov	x1, x20
	mov	x2, x23
	add	x0, x0, #776
	mov	x28, x27
	str	xzr, [sp, #21384]
	str	xzr, [sp, #21376]
	str	xzr, [sp, #21368]
	str	xzr, [sp, #21360]
	str	xzr, [sp, #21352]
	str	xzr, [sp, #21344]
	str	xzr, [sp, #21336]
	str	xzr, [sp, #21328]
	str	xzr, [sp, #21320]
	str	xzr, [sp, #21312]
	str	xzr, [sp, #21304]
	str	xzr, [sp, #21296]
	str	xzr, [sp, #21288]
	str	xzr, [sp, #21280]
	str	xzr, [sp, #21272]
	str	xzr, [sp, #21264]
	str	xzr, [sp, #21256]
	bl	memcpy
	add	x9, sp, #5, lsl #12
	ldr	x0, [sp, #10536]
	add	x9, x9, #776
	ldrb	w8, [x9, x23]
	eor	w8, w8, #0x1
	strb	w8, [x9, x23]
	add	x23, sp, #5, lsl #12
	ldr	x8, [sp, #10528]
	ldr	x10, [sp, #21256]
	ldr	x11, [sp, #21264]
	add	x23, x23, #776
	ldr	x12, [sp, #21272]
	ldr	x13, [sp, #21280]
	eor	x8, x8, x10
	ldr	x10, [sp, #10544]
	ldrb	w9, [x23, #135]
	eor	x11, x0, x11
	ldr	x0, [sp, #10552]
	ldr	x14, [sp, #21288]
	ldr	x15, [sp, #21296]
	str	x8, [sp, #10528]
	eor	x8, x10, x12
	ldr	x10, [sp, #10560]
	ldr	x12, [sp, #10568]
	eor	w9, w9, #0x80
	str	x11, [sp, #10536]
	eor	x11, x0, x13
	ldr	x16, [sp, #21304]
	ldr	x17, [sp, #21312]
	strb	w9, [x23, #135]
	ldr	x9, [sp, #21320]
	str	x8, [sp, #10544]
	eor	x8, x10, x14
	ldr	x10, [sp, #10576]
	str	x11, [sp, #10552]
	eor	x11, x12, x15
	ldr	x12, [sp, #10584]
	ldr	x13, [sp, #10592]
	ldr	x14, [sp, #21344]
	str	x11, [sp, #10568]
	ldr	x11, [sp, #10616]
	str	x8, [sp, #10560]
	eor	x8, x10, x16
	eor	x12, x12, x17
	eor	x9, x13, x9
	ldr	x18, [sp, #21328]
	ldr	x1, [sp, #21336]
	ldr	x10, [sp, #10600]
	ldr	x13, [sp, #10608]
	str	x8, [sp, #10576]
	ldr	x8, [sp, #21352]
	eor	x11, x11, x14
	str	x12, [sp, #10584]
	ldr	x12, [sp, #10624]
	ldr	x14, [sp, #21360]
	str	x9, [sp, #10592]
	ldr	x9, [sp, #10632]
	eor	x10, x10, x18
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x10, [sp, #10600]
	eor	x9, x9, x14
	ldr	x10, [sp, #21368]
	str	x13, [sp, #10608]
	ldr	x12, [sp, #10640]
	ldr	x13, [sp, #21376]
	str	x11, [sp, #10616]
	ldr	x11, [sp, #10648]
	str	x8, [sp, #10624]
	ldr	x8, [sp, #21384]
	str	x9, [sp, #10632]
	ldr	x9, [sp, #10656]
	add	x0, sp, #2, lsl #12
	eor	x10, x12, x10
	eor	x11, x11, x13
	add	x0, x0, #2336
	eor	x8, x9, x8
	str	x10, [sp, #10640]
	str	x11, [sp, #10648]
	str	x8, [sp, #10656]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #10544]
	ldr	x9, [sp, #10536]
	add	x24, x24, #1
	ldr	x10, [sp, #10528]
	add	x27, sp, #3, lsl #12
	mov	w21, w26
	ldr	x26, [sp, #40]
	cmp	x24, #10
	add	x27, x27, #3784
	str	x8, [sp, #21272]
	str	x9, [sp, #21264]
	str	x10, [sp, #21256]
	str	x10, [sp, #17368]
	str	x9, [sp, #17376]
	strh	w8, [x27, #1312]
	b.ne	.LBB4_14
	mov	w8, #18
	add	x9, sp, #6, lsl #12
	ldr	x10, [sp, #17376]
	add	x9, x9, #568
	madd	x8, x28, x8, x9
	ldrh	w11, [x27, #1312]
	ldr	x9, [sp, #17368]
	add	x22, sp, #2, lsl #12
	add	x28, x28, #1
	ldr	x24, [sp, #32]
	str	x10, [sp, #10536]
	add	x22, x22, #2336
	str	x9, [sp, #10528]
	cmp	x28, #28
	strh	w11, [x22, #16]
	stp	x9, x10, [x8]
	mov	w10, #198
	mov	w9, #3
	strh	w11, [x8, #16]
	add	x8, sp, #100
	b.ne	.LBB4_13
	add	x0, sp, #6, lsl #12
	mov	w8, #4
	mov	w1, wzr
	add	x0, x0, #1104
	mov	w2, #344
	strb	wzr, [x22]
	stur	x26, [x22, #1]
	strb	w8, [x22, #9]
	stur	w21, [x22, #10]
	stur	xzr, [x22, #14]
	bl	memset
	add	x0, sp, #6, lsl #12
	add	x1, sp, #64
	mov	w2, #18
	add	x0, x0, #1104
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #6, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #22
	add	x0, x0, #1104
	add	x1, x1, #2336
	add	x19, sp, #2, lsl #12
	add	x19, x19, #2336
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #6, lsl #12
	add	x1, sp, #6, lsl #12
	mov	w2, #504
	add	x0, x0, #1104
	add	x1, x1, #568
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #6, lsl #12
	add	x1, sp, #6, lsl #12
	add	x0, x0, #1072
	add	x1, x1, #1104
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x9, x8, [sp, #16]
	add	x21, sp, #5, lsl #12
	add	x21, x21, #2072
	ldr	w4, [sp, #6940]
	add	x0, sp, #2, lsl #12
	add	x2, sp, #5, lsl #12
	add	x3, sp, #6, lsl #12
	add	x24, sp, #100
	str	w8, [x21, #1312]
	mov	w8, #5544
	add	x0, x0, #2336
	add	x1, sp, #64
	add	x2, x2, #3368
	add	x3, x3, #1072
	add	x5, x24, x8
	str	xzr, [sp, #23848]
	str	x9, [sp, #23856]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_56
	ldur	x8, [x19, #73]
	ldur	x9, [x19, #81]
	add	x0, sp, #2, lsl #12
	ldurh	w10, [x19, #89]
	add	x2, sp, #5, lsl #12
	add	x3, sp, #5, lsl #12
	str	x8, [sp, #21256]
	mov	w8, #9444
	add	x0, x0, #2336
	add	x1, sp, #64
	add	x2, x2, #3368
	add	x3, x3, #776
	add	x4, x24, x8
	mov	w5, #8
	str	x9, [sp, #21264]
	strh	w10, [x23, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #10528]
	ldr	x11, [sp, #8]
	add	x0, sp, #2, lsl #12
	ldrh	w10, [x22, #16]
	ldr	x9, [sp, #10536]
	add	x2, sp, #5, lsl #12
	str	x8, [sp, #25648]
	lsr	x8, x11, #16
	ldr	w4, [sp, #8240]
	strh	w10, [x21, #3112]
	ubfx	w10, w11, #8, #8
	add	x3, sp, #6, lsl #12
	str	x8, [sp, #23856]
	mov	w8, #6844
	add	x0, x0, #2336
	str	x9, [sp, #25656]
	mov	w9, #1
	add	x1, sp, #64
	add	x2, x2, #3368
	add	x3, x3, #1072
	add	x5, x24, x8
	str	x9, [sp, #23848]
	str	w10, [x21, #1312]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_56
	ldur	x8, [x19, #73]
	ldur	x9, [x19, #81]
	add	x20, sp, #100
	ldurh	w10, [x19, #89]
	add	x0, sp, #2, lsl #12
	add	x2, sp, #5, lsl #12
	str	x8, [sp, #21256]
	mov	w8, #9588
	add	x3, sp, #5, lsl #12
	add	x0, x0, #2336
	add	x1, sp, #64
	add	x2, x2, #3368
	add	x3, x3, #776
	add	x4, x20, x8
	mov	w5, #8
	str	x9, [sp, #21264]
	strh	w10, [x23, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x9, [sp, #10536]
	ldr	x8, [sp, #10528]
	add	x0, sp, #2, lsl #12
	ldrh	w10, [x22, #16]
	ldr	w4, [sp, #9540]
	add	x2, sp, #5, lsl #12
	str	x9, [sp, #25656]
	ldr	x9, [sp]
	add	x3, sp, #6, lsl #12
	str	x8, [sp, #25648]
	mov	w8, #2
	add	x0, x0, #2336
	ubfx	w9, w9, #16, #10
	str	x8, [sp, #23848]
	mov	w8, #8144
	add	x1, sp, #64
	add	x2, x2, #3368
	add	x3, x3, #1072
	add	x5, x24, x8
	strh	w10, [x21, #3112]
	str	xzr, [sp, #23856]
	str	w9, [x21, #1312]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_56
	ldur	x8, [x19, #73]
	ldur	x9, [x19, #81]
	add	x0, sp, #2, lsl #12
	ldurh	w10, [x19, #89]
	add	x2, sp, #5, lsl #12
	add	x3, sp, #5, lsl #12
	str	x8, [sp, #21256]
	mov	w8, #9732
	add	x0, x0, #2336
	add	x1, sp, #64
	add	x2, x2, #3368
	add	x3, x3, #776
	add	x4, x20, x8
	mov	w5, #10
	str	x9, [sp, #21264]
	strh	w10, [x23, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #10528]
	ldrb	w10, [sp, #82]
	ldr	x9, [sp, #10536]
	ldrh	w11, [x22, #16]
	str	x8, [sp, #25648]
	ldrb	w8, [x21, #3096]
	str	x9, [sp, #25656]
	strh	w11, [x21, #3112]
	cmp	w8, w10
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x21, #3097]
	ldrb	w9, [sp, #83]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x21, #3098]
	ldrb	w9, [sp, #84]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x21, #3099]
	ldrb	w9, [sp, #85]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x21, #3100]
	ldrb	w9, [sp, #86]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x21, #3101]
	ldrb	w9, [sp, #87]
	add	x10, sp, #5, lsl #12
	add	x10, x10, #2072
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3102]
	ldrb	w9, [sp, #88]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3103]
	ldrb	w9, [sp, #89]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3104]
	ldrb	w9, [sp, #90]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3105]
	ldrb	w9, [sp, #91]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3106]
	ldrb	w9, [sp, #92]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3107]
	ldrb	w9, [sp, #93]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3108]
	ldrb	w9, [sp, #94]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3109]
	ldrb	w9, [sp, #95]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3110]
	ldrb	w9, [sp, #96]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3111]
	ldrb	w9, [sp, #97]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3112]
	ldrb	w9, [sp, #98]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	ldrb	w8, [x10, #3113]
	ldrb	w9, [sp, #99]
	cmp	w8, w9
	b.ne	.LBB4_56
	//APP
	//NO_APP
	mov	w0, #1
	b	.LBB4_57
.LBB4_53:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_54:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	mov	x0, x23
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_55:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	mov	x0, xzr
	mov	x1, x23
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_56:
	mov	x0, xzr
.LBB4_57:
	add	sp, sp, #6, lsl #12
	add	sp, sp, #1456
	.cfi_def_cfa wsp, 96
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x26, x25, [sp, #32]
	ldp	x28, x27, [sp, #16]
	ldp	x29, x30, [sp], #96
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
	.cfi_restore w29
	ret
.Lfunc_end4:
	.size	sphincs_verify, .Lfunc_end4-sphincs_verify
	.cfi_endproc

	.section	.text.xmss_verify,"ax",@progbits
	.globl	xmss_verify
	.p2align	2
	.type	xmss_verify,@function
xmss_verify:
.Lfunc_begin5:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	mov	x29, sp
	.cfi_def_cfa w29, 96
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
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	.cfi_remember_state
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp]
	sub	sp, sp, #3392
	add	x25, sp, #48
	ldr	xzr, [sp]
	mov	x19, x0
	add	x0, x25, #4
	mov	w1, wzr
	mov	w2, #1890
	mov	w26, #1890
	bl	memset
	ldr	x9, [x19, #1064]
	ldr	x8, [x19, #1072]
	add	x24, x19, #1112
	ldr	x10, [x19, #1056]
	ldr	x20, [x19, #1024]
	mov	w23, #8
	stp	x8, x9, [sp, #32]
	ldr	x9, [x19, #1088]
	ldr	x21, [x19, #1032]
	ldr	x28, [x19, #1040]
	ldr	x27, [x19, #1048]
	ldr	x11, [x19, #1080]
	ldr	x8, [x19, #1104]
	stp	x10, x9, [sp]
	ldr	x9, [x19, #1096]
	mov	w19, #4
	stp	x9, x11, [sp, #16]
	str	w8, [sp, #48]
.LBB5_1:
	ldr	x8, [x24], #8
	subs	x22, x26, #8
	csel	x2, x26, x23, lo
	add	x0, x25, x19
	add	x1, sp, #1984
	str	x8, [sp, #1984]
	bl	memcpy
	cmn	x22, #6
	add	x19, x19, #8
	mov	x26, x22
	b.ne	.LBB5_1
	lsr	x8, x28, #48
	lsr	x9, x28, #16
	add	x10, sp, #1707
	str	x21, [sp, #1952]
	ldr	w21, [sp, #48]
	strh	w8, [sp, #1966]
	add	x8, sp, #48
	stur	w9, [x10, #255]
	add	x11, x8, #22
	add	x10, sp, #1, lsl #12
	ldr	x8, [sp]
	str	x20, [sp, #1944]
	add	x20, sp, #1944
	mov	w9, #22
	add	x10, x10, #1152
	strh	w28, [sp, #1960]
	str	x27, [sp, #1968]
	str	w8, [sp, #1976]
.LBB5_3:
	mov	x8, x11
	ldr	x11, [x11]
	add	x12, x10, x9
	ldr	x13, [x8, #8]
	add	x9, x9, #18
	ldrh	w14, [x8, #16]
	stur	x11, [x12, #-22]
	cmp	x9, #1318
	add	x11, x8, #18
	stur	x13, [x12, #-14]
	sturh	w14, [x12, #-6]
	b.ne	.LBB5_3
	ldp	x9, x10, [x11]
	add	x19, sp, #3880
	ldrh	w11, [x11, #16]
	add	x1, sp, #1, lsl #12
	mov	w2, #1296
	add	x1, x1, #1152
	str	w21, [sp, #3856]
	str	x9, [sp, #3880]
	ldur	x9, [x8, #36]
	str	x10, [sp, #3888]
	ldur	x10, [x8, #44]
	stur	x9, [x19, #18]
	ldrh	w9, [x8, #52]
	stur	x10, [x19, #26]
	ldrh	w10, [x8, #70]
	strh	w9, [sp, #3914]
	ldur	x9, [x8, #62]
	strh	w10, [sp, #3932]
	ldur	x10, [x8, #54]
	stur	x9, [x19, #44]
	ldrh	w9, [x8, #88]
	stur	x10, [x19, #36]
	strh	w9, [sp, #3950]
	ldp	x9, x10, [x8, #72]
	strh	w11, [sp, #3896]
	ldur	x11, [x8, #108]
	stur	x10, [x19, #62]
	ldrh	w10, [x8, #106]
	stur	x9, [x19, #54]
	ldur	x9, [x8, #98]
	strh	w10, [sp, #3968]
	ldur	x10, [x8, #90]
	str	x9, [sp, #3960]
	ldur	x9, [x8, #116]
	str	x10, [sp, #3952]
	ldrh	w10, [x8, #124]
	stur	x11, [x19, #90]
	ldur	x11, [x8, #126]
	strh	w10, [sp, #3986]
	ldur	x10, [x8, #134]
	stur	x9, [x19, #98]
	ldrh	w9, [x8, #142]
	stur	x10, [x19, #116]
	stur	x11, [x19, #108]
	ldp	x11, x10, [x8, #144]
	strh	w9, [sp, #4004]
	ldrh	w9, [x8, #160]
	stur	x10, [x19, #134]
	ldur	x10, [x8, #170]
	stur	x11, [x19, #126]
	ldur	x11, [x8, #162]
	strh	w9, [sp, #4022]
	ldrh	w9, [x8, #178]
	str	x10, [sp, #4032]
	ldur	x10, [x8, #188]
	str	x11, [sp, #4024]
	ldur	x11, [x8, #180]
	strh	w9, [sp, #4040]
	ldrh	w9, [x8, #196]
	stur	x10, [x19, #170]
	ldur	x10, [x8, #206]
	stur	x11, [x19, #162]
	ldur	x11, [x8, #198]
	strh	w9, [sp, #4058]
	ldrh	w9, [x8, #214]
	stur	x10, [x19, #188]
	stur	x11, [x19, #180]
	ldp	x11, x10, [x8, #216]
	strh	w9, [sp, #4076]
	ldrh	w9, [x8, #232]
	strh	w9, [sp, #4094]
	ldrh	w9, [x8, #250]
	stur	x10, [x19, #206]
	ldur	x10, [x8, #234]
	stur	x11, [x19, #198]
	ldur	x11, [x8, #242]
	strh	w9, [sp, #4112]
	ldr	x12, [x8, #252]!
	ldrh	w9, [x8, #16]
	str	x10, [sp, #4096]
	ldr	x10, [x8, #8]
	stur	x12, [x19, #234]
	ldrh	w12, [x8, #34]
	ldur	x13, [x8, #18]
	strh	w9, [sp, #4130]
	add	x9, sp, #3880
	ldrh	w14, [x8, #250]
	stur	x10, [x19, #242]
	ldur	x10, [x8, #26]
	str	x11, [sp, #4104]
	add	x11, x9, #252
	str	x10, [x11, #8]
	ldur	x10, [x8, #44]
	add	x11, x9, #270
	strh	w12, [sp, #4148]
	ldur	x12, [x8, #36]
	stur	x13, [x19, #252]
	ldrh	w13, [x8, #52]
	stp	x12, x10, [x11]
	ldrh	w10, [x8, #70]
	ldur	x11, [x8, #62]
	ldur	x12, [x8, #54]
	strh	w13, [sp, #4166]
	add	x13, x9, #306
	strh	w10, [sp, #4184]
	str	x11, [sp, #4176]
	ldp	x11, x10, [x8, #72]
	str	x12, [sp, #4168]
	ldrh	w12, [x8, #88]
	strh	w14, [sp, #4364]
	ldrh	w14, [x8, #304]
	stp	x11, x10, [x13]
	ldur	x10, [x8, #98]
	add	x11, x9, #324
	strh	w12, [sp, #4202]
	ldur	x12, [x8, #90]
	ldrh	w13, [x8, #106]
	strh	w14, [sp, #4418]
	ldrh	w14, [x8, #322]
	stp	x12, x10, [x11]
	ldur	x10, [x8, #116]
	ldur	x12, [x8, #108]
	add	x11, x9, #342
	strh	w13, [sp, #4220]
	ldrh	w13, [x8, #124]
	stp	x12, x10, [x11]
	ldrh	w10, [x8, #142]
	ldur	x11, [x8, #134]
	ldur	x12, [x8, #126]
	strh	w13, [sp, #4238]
	add	x13, x9, #378
	strh	w10, [sp, #4256]
	str	x11, [sp, #4248]
	ldp	x11, x10, [x8, #144]
	str	x12, [sp, #4240]
	ldrh	w12, [x8, #160]
	strh	w14, [sp, #4436]
	stp	x11, x10, [x13]
	ldur	x10, [x8, #170]
	add	x11, x9, #396
	strh	w12, [sp, #4274]
	ldur	x12, [x8, #162]
	ldrh	w13, [x8, #178]
	stp	x12, x10, [x11]
	ldur	x10, [x8, #188]
	ldur	x12, [x8, #180]
	add	x11, x9, #414
	strh	w13, [sp, #4292]
	ldrh	w13, [x8, #196]
	stp	x12, x10, [x11]
	ldrh	w10, [x8, #214]
	ldur	x11, [x8, #206]
	ldur	x12, [x8, #198]
	strh	w13, [sp, #4310]
	add	x13, x9, #450
	strh	w10, [sp, #4328]
	str	x11, [sp, #4320]
	ldp	x11, x10, [x8, #216]
	str	x12, [sp, #4312]
	ldrh	w12, [x8, #232]
	stp	x11, x10, [x13]
	ldur	x10, [x8, #242]
	add	x11, x9, #468
	strh	w12, [sp, #4346]
	ldur	x12, [x8, #234]
	add	x13, x8, #260
	stp	x12, x10, [x11]
	ldr	x10, [x13]
	ldur	x12, [x8, #252]
	add	x11, x9, #486
	ldrh	w13, [x8, #268]
	stp	x12, x10, [x11]
	add	x10, x8, #270
	ldrh	w11, [x8, #286]
	ldp	x10, x12, [x10]
	strh	w13, [sp, #4382]
	strh	w11, [sp, #4400]
	add	x13, x9, #522
	str	x12, [sp, #4392]
	ldp	x12, x11, [x8, #288]
	str	x10, [sp, #4384]
	add	x10, x8, #306
	stp	x12, x11, [x13]
	ldp	x10, x11, [x10]
	add	x12, x9, #540
	add	x13, x8, #332
	add	x9, x9, #558
	stp	x10, x11, [x12]
	add	x11, x8, #324
	ldr	x10, [x13]
	ldr	x11, [x11]
	ldrh	w8, [x8, #340]
	ldurh	w12, [x25, #20]
	stp	x11, x10, [x9]
	add	x9, sp, #1984
	ldur	x11, [x25, #4]
	strh	w8, [sp, #4454]
	ldur	x8, [x25, #12]
	add	x10, x9, #1876
	add	x0, x9, #576
	add	x22, x9, #576
	strh	w12, [sp, #3876]
	stp	x11, x8, [x10]
	bl	memcpy
	add	x0, sp, #1984
	add	x1, sp, #3880
	mov	w2, #576
	bl	memcpy
	ldur	x8, [x25, #4]
	ldur	x9, [x25, #12]
	add	x0, sp, #1, lsl #12
	ldurh	w10, [x25, #20]
	add	x1, sp, #1, lsl #12
	add	x0, x0, #2904
	str	x8, [sp, #3880]
	ldur	x8, [x20, #18]
	add	x1, x1, #1152
	str	x9, [sp, #3888]
	ldur	x9, [x20, #26]
	mov	w2, #122
	stur	x8, [x19, #18]
	ldurh	w8, [x20, #34]
	stur	x9, [x19, #26]
	ldrh	w9, [sp, #1960]
	strh	w8, [sp, #3914]
	ldr	x8, [sp, #1952]
	strh	w9, [sp, #3932]
	ldr	x9, [sp, #1944]
	stur	x8, [x19, #44]
	mov	w8, #12628
	strh	w10, [sp, #3896]
	adrp	x10, .Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	add	x10, x10, :lo12:.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	movk	w8, #14132, lsl #16
	stur	x9, [x19, #36]
	stur	w8, [x19, #78]
	ldp	x8, x9, [x10, #8]
	ldr	x10, [x10]
	stur	x8, [x19, #62]
	ldr	x8, [sp, #3904]
	stur	x9, [x19, #70]
	ldr	x9, [sp, #3896]
	str	x8, [sp, #5272]
	ldr	x8, [sp, #3888]
	stur	x10, [x19, #54]
	ldr	x10, [sp, #3880]
	str	x8, [sp, #5256]
	ldr	x8, [sp, #3936]
	str	x9, [sp, #5264]
	ldr	x9, [sp, #3928]
	str	x10, [sp, #5248]
	ldr	x10, [sp, #3912]
	str	x8, [sp, #5304]
	ldr	x8, [sp, #3920]
	str	x9, [sp, #5296]
	ldrh	w9, [sp, #3960]
	str	x10, [sp, #5280]
	ldr	x10, [sp, #3944]
	str	x8, [sp, #5288]
	ldr	x8, [sp, #3952]
	strh	w9, [sp, #5328]
	str	x10, [sp, #5312]
	ldp	x9, x10, [sp, #32]
	str	x8, [sp, #5320]
	add	x8, sp, #1, lsl #12
	add	x8, x8, #1080
	stur	x10, [x8, #154]
	stur	x9, [x8, #162]
	ldp	x10, x9, [sp, #16]
	stur	x9, [x8, #170]
	ldr	x9, [sp, #8]
	stur	w10, [x8, #186]
	stur	x9, [x8, #178]
	rev	w9, w21
	str	w9, [sp, #40]
	stur	w9, [x8, #190]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	ldr	x8, [sp, #7000]
	ldr	x9, [sp, #7008]
	add	x23, sp, #1, lsl #12
	ldrh	w10, [sp, #7016]
	add	x23, x23, #2880
	lsr	x12, x8, #2
	and	x14, x9, #0xaaaaaaaaaaaaaaaa
	lsr	x13, x9, #2
	lsl	x10, x10, #48
	sub	x14, x14, x14, lsr #1
	and	x11, x8, #0x1111111111111111
	and	x12, x12, #0x1111111111111111
	and	x9, x9, #0x1111111111111111
	and	x13, x13, #0x1111111111111111
	and	x15, x10, #0x5555555555555555
	add	x11, x11, x12
	lsr	x12, x14, #2
	add	x9, x9, x13
	lsr	x13, x15, #1
	and	x8, x8, #0xaaaaaaaaaaaaaaaa
	and	x14, x14, #0x3333333333333333
	and	x12, x12, #0x3333333333333333
	and	x10, x10, #0xaaaaaaaaaaaaaaaa
	sub	x8, x8, x8, lsr #1
	and	x13, x13, #0x5555555555555555
	add	x12, x14, x12
	lsr	x14, x10, #1
	sub	x13, x15, x13
	add	x9, x9, x9, lsr #4
	lsr	x16, x8, #2
	lsr	x15, x13, #2
	and	x8, x8, #0x3333333333333333
	and	x14, x14, #0x5555555555555555
	add	x12, x12, x12, lsr #4
	and	x13, x13, #0x3333333333333333
	sub	x10, x10, x14
	and	x16, x16, #0x3333333333333333
	and	x14, x15, #0x3333333333333333
	lsr	x15, x10, #2
	add	x8, x8, x16
	mov	x16, #72340172838076673
	add	x11, x11, x11, lsr #4
	add	x8, x8, x8, lsr #4
	and	x9, x9, #0xf0f0f0f0f0f0f0f
	add	x13, x13, x14
	and	x12, x12, #0xf0f0f0f0f0f0f0f
	and	x10, x10, #0x3333333333333333
	and	x14, x15, #0x3333333333333333
	mul	x9, x9, x16
	and	x11, x11, #0xf0f0f0f0f0f0f0f
	add	x10, x10, x14
	and	x8, x8, #0xf0f0f0f0f0f0f0f
	add	x13, x13, x13, lsr #4
	mul	x12, x12, x16
	add	x10, x10, x10, lsr #4
	and	x13, x13, #0xf0f0f0f0f0f0f0f
	mul	x11, x11, x16
	and	x10, x10, #0xf0f0f0f0f0f0f0f
	lsr	x9, x9, #56
	mul	x8, x8, x16
	lsr	x12, x12, #56
	mul	x13, x13, x16
	add	x9, x9, x11, lsr #56
	mul	x10, x10, x16
	add	x8, x12, x8, lsr #56
	add	x9, x9, x13, lsr #56
	add	x8, x8, x10, lsr #56
	add	w8, w9, w8, lsl #1
	cmp	w8, #147
	b.ne	.LBB5_50
	add	x8, sp, #1, lsl #12
	add	x9, sp, #1, lsl #12
	mov	w10, #72
	add	x8, x8, #1080
	add	x9, x9, #2904
	str	x21, [sp, #24]
	orr	x8, x8, #0x3
.LBB5_6:
	ldrb	w11, [x9], #1
	subs	x10, x10, #4
	lsr	w12, w11, #6
	ubfx	w13, w11, #4, #2
	ubfx	w14, w11, #2, #2
	and	w11, w11, #0x3
	sturb	w12, [x8, #-3]
	sturb	w13, [x8, #-2]
	sturb	w14, [x8, #-1]
	strb	w11, [x8], #4
	b.ne	.LBB5_6
	add	x9, sp, #1, lsl #12
	add	x8, sp, #3880
	add	x10, sp, #1, lsl #12
	add	x9, x9, #2904
	mov	x27, xzr
	add	x10, x10, #1080
	add	x26, x8, #200
	add	x19, x9, #200
	mov	w12, #18
	mov	w25, #136
	str	x22, [sp]
	b	.LBB5_9
.LBB5_8:
	add	x8, sp, #1, lsl #12
	mov	w12, #18
	ldr	x9, [sp, #6920]
	add	x8, x8, #1152
	ldr	x10, [sp, #6928]
	ldrh	w11, [sp, #6936]
	madd	x8, x27, x12, x8
	add	x27, x27, #1
	ldr	x22, [sp]
	str	x10, [sp, #3888]
	cmp	x27, #72
	str	x9, [sp, #3880]
	strh	w11, [sp, #3896]
	stp	x9, x10, [x8]
	add	x10, sp, #1, lsl #12
	add	x10, x10, #1080
	strh	w11, [x8, #16]
	b.eq	.LBB5_29
.LBB5_9:
	madd	x8, x27, x12, x22
	ldrb	w28, [x10, x27]
	cmp	x28, #2
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	strh	w8, [sp, #6936]
	str	x9, [sp, #6920]
	str	x10, [sp, #6928]
	b.hi	.LBB5_8
	rev	w8, w27
	str	w8, [sp, #32]
.LBB5_11:
	ldr	x8, [sp, #6920]
	ldr	x9, [sp, #6928]
	add	x0, sp, #3880
	ldrh	w10, [sp, #6936]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [sp, #6944]
	add	x8, sp, #1, lsl #12
	add	x8, x8, #1080
	str	x9, [sp, #6952]
	ldr	w9, [sp, #32]
	strb	wzr, [x8, #1800]
	ldr	w8, [sp, #40]
	strh	w10, [sp, #6960]
	stur	w8, [x23, #10]
	rev	w8, w28
	str	x28, [sp, #6968]
	stur	xzr, [x23, #1]
	strb	wzr, [x23, #9]
	stur	w9, [x23, #14]
	stur	w8, [x23, #18]
	bl	memset
	ldr	x10, [sp, #4216]
	add	x11, sp, #1944
	ldur	x8, [x11, #18]
	ldur	x9, [x11, #26]
	ldurh	w11, [x11, #34]
	add	x0, x10, #18
	cmp	x0, #136
	stp	x8, x9, [x26]
	strh	w11, [x26, #16]
	str	x0, [sp, #4216]
	b.ne	.LBB5_13
	ldr	x9, [sp, #4080]
	ldr	x14, [sp, #3880]
	ldr	x10, [sp, #4088]
	ldr	x15, [sp, #3888]
	ldr	x8, [sp, #4096]
	ldr	x16, [sp, #4104]
	eor	x9, x14, x9
	ldr	x14, [sp, #3904]
	ldr	x12, [sp, #4112]
	eor	x10, x15, x10
	str	x9, [sp, #3880]
	ldr	x9, [sp, #3896]
	str	x10, [sp, #3888]
	ldr	x10, [sp, #3912]
	ldr	x13, [sp, #4120]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #4128]
	str	x8, [sp, #3896]
	ldr	x8, [sp, #3920]
	ldr	x15, [sp, #4136]
	str	x9, [sp, #3904]
	eor	x9, x10, x12
	ldr	x10, [sp, #3928]
	eor	x8, x8, x13
	ldr	x18, [sp, #4144]
	ldr	x12, [sp, #3936]
	ldr	x13, [sp, #3944]
	ldr	x14, [sp, #4152]
	ldr	x0, [sp, #3952]
	str	x8, [sp, #3920]
	eor	x8, x10, x11
	ldr	x16, [sp, #4160]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #3880
	str	x9, [sp, #3912]
	eor	x9, x12, x15
	ldr	x13, [sp, #4168]
	str	x8, [sp, #3928]
	ldr	x8, [sp, #3968]
	ldr	x12, [sp, #3960]
	ldr	x14, [sp, #4176]
	str	x9, [sp, #3936]
	ldr	x9, [sp, #3976]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #3944]
	eor	x9, x9, x14
	ldr	x10, [sp, #4184]
	str	x11, [sp, #3952]
	ldr	x11, [sp, #3984]
	ldr	x13, [sp, #4192]
	str	x8, [sp, #3968]
	ldr	x8, [sp, #3992]
	ldr	x17, [sp, #4008]
	str	x12, [sp, #3960]
	eor	x10, x11, x10
	ldr	x11, [sp, #4200]
	str	x9, [sp, #3976]
	eor	x8, x8, x13
	ldr	x9, [sp, #4000]
	ldr	x12, [sp, #4208]
	str	x8, [sp, #3992]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #3984]
	str	x9, [sp, #4000]
	str	x8, [sp, #4008]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [sp, #4216]
.LBB5_13:
	add	x20, sp, #1, lsl #12
	add	x28, x28, #1
	mov	w22, #22
	add	x20, x20, #2880
	b	.LBB5_15
.LBB5_14:
	sub	x22, x22, x21
	add	x20, x20, x21
	cbz	x22, .LBB5_19
.LBB5_15:
	sub	x8, x25, x0
	cmp	x22, x8
	csel	x21, x22, x8, lo
	add	x1, x21, x0
	cmp	x1, x0
	b.lo	.LBB5_27
	cmp	x1, #137
	b.hs	.LBB5_27
	add	x0, x26, x0
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #4216]
	add	x0, x8, x21
	cmp	x0, #136
	str	x0, [sp, #4216]
	b.ne	.LBB5_14
	ldr	x9, [sp, #4080]
	ldr	x14, [sp, #3880]
	ldr	x10, [sp, #4088]
	ldr	x15, [sp, #3888]
	ldr	x8, [sp, #4096]
	ldr	x16, [sp, #4104]
	eor	x9, x14, x9
	ldr	x14, [sp, #3904]
	ldr	x12, [sp, #4112]
	eor	x10, x15, x10
	str	x9, [sp, #3880]
	ldr	x9, [sp, #3896]
	str	x10, [sp, #3888]
	ldr	x10, [sp, #3912]
	ldr	x13, [sp, #4120]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #4128]
	str	x8, [sp, #3896]
	ldr	x8, [sp, #3920]
	ldr	x15, [sp, #4136]
	str	x9, [sp, #3904]
	eor	x9, x10, x12
	ldr	x10, [sp, #3928]
	eor	x8, x8, x13
	ldr	x18, [sp, #4144]
	ldr	x12, [sp, #3936]
	ldr	x13, [sp, #3944]
	ldr	x14, [sp, #4152]
	ldr	x0, [sp, #3952]
	str	x8, [sp, #3920]
	eor	x8, x10, x11
	ldr	x16, [sp, #4160]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #3880
	str	x9, [sp, #3912]
	eor	x9, x12, x15
	ldr	x13, [sp, #4168]
	str	x8, [sp, #3928]
	ldr	x8, [sp, #3968]
	ldr	x12, [sp, #3960]
	ldr	x14, [sp, #4176]
	str	x9, [sp, #3936]
	ldr	x9, [sp, #3976]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #3944]
	eor	x9, x9, x14
	ldr	x10, [sp, #4184]
	str	x11, [sp, #3952]
	ldr	x11, [sp, #3984]
	ldr	x13, [sp, #4192]
	str	x8, [sp, #3968]
	ldr	x8, [sp, #3992]
	ldr	x17, [sp, #4008]
	str	x12, [sp, #3960]
	eor	x10, x11, x10
	ldr	x11, [sp, #4200]
	str	x9, [sp, #3976]
	eor	x8, x8, x13
	ldr	x9, [sp, #4000]
	ldr	x12, [sp, #4208]
	str	x8, [sp, #3992]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #3984]
	str	x9, [sp, #4000]
	str	x8, [sp, #4008]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [sp, #4216]
	b	.LBB5_14
.LBB5_19:
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3880
	mov	w2, #344
	add	x0, x0, #2904
	bl	memcpy
	ldr	x22, [sp, #7336]
	add	x20, sp, #1, lsl #12
	mov	w24, #18
	add	x20, x20, #2848
	b	.LBB5_21
.LBB5_20:
	sub	x24, x24, x21
	add	x20, x20, x21
	cbz	x24, .LBB5_25
.LBB5_21:
	sub	x8, x25, x22
	cmp	x24, x8
	csel	x21, x24, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB5_28
	cmp	x1, #137
	b.hs	.LBB5_28
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #7336]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #7336]
	b.ne	.LBB5_20
	ldr	x9, [sp, #7200]
	ldr	x14, [sp, #7000]
	ldr	x10, [sp, #7208]
	ldr	x15, [sp, #7008]
	ldr	x8, [sp, #7216]
	ldr	x16, [sp, #7224]
	eor	x9, x14, x9
	ldr	x14, [sp, #7024]
	ldr	x12, [sp, #7232]
	eor	x10, x15, x10
	str	x9, [sp, #7000]
	ldr	x9, [sp, #7016]
	str	x10, [sp, #7008]
	ldr	x10, [sp, #7032]
	ldr	x13, [sp, #7240]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7248]
	str	x8, [sp, #7016]
	ldr	x8, [sp, #7040]
	ldr	x15, [sp, #7256]
	str	x9, [sp, #7024]
	eor	x9, x10, x12
	ldr	x10, [sp, #7048]
	eor	x8, x8, x13
	ldr	x18, [sp, #7264]
	ldr	x12, [sp, #7056]
	ldr	x13, [sp, #7064]
	ldr	x14, [sp, #7272]
	ldr	x0, [sp, #7072]
	str	x8, [sp, #7040]
	eor	x8, x10, x11
	ldr	x16, [sp, #7280]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #2904
	str	x9, [sp, #7032]
	eor	x9, x12, x15
	ldr	x13, [sp, #7288]
	str	x8, [sp, #7048]
	ldr	x8, [sp, #7088]
	ldr	x12, [sp, #7080]
	ldr	x14, [sp, #7296]
	str	x9, [sp, #7056]
	eor	x8, x8, x13
	ldr	x9, [sp, #7096]
	str	x10, [sp, #7064]
	eor	x12, x12, x16
	ldr	x10, [sp, #7304]
	str	x11, [sp, #7072]
	eor	x9, x9, x14
	ldr	x11, [sp, #7104]
	ldr	x13, [sp, #7312]
	str	x8, [sp, #7088]
	ldr	x8, [sp, #7112]
	ldr	x17, [sp, #7128]
	eor	x10, x11, x10
	str	x12, [sp, #7080]
	ldr	x11, [sp, #7320]
	eor	x8, x8, x13
	str	x9, [sp, #7096]
	ldr	x9, [sp, #7120]
	ldr	x12, [sp, #7328]
	str	x8, [sp, #7112]
	eor	x9, x9, x11
	str	x10, [sp, #7104]
	eor	x8, x17, x12
	str	x9, [sp, #7120]
	str	x8, [sp, #7128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #7336]
	b	.LBB5_20
.LBB5_25:
	add	x1, sp, #1, lsl #12
	add	x0, sp, #3880
	mov	w2, #200
	add	x1, x1, #2904
	bl	memcpy
	cmp	x22, #137
	b.hs	.LBB5_52
	sub	x0, x29, #144
	mov	x1, x19
	mov	x2, x22
	stp	xzr, xzr, [x29, #-24]
	stp	xzr, xzr, [x29, #-40]
	stp	xzr, xzr, [x29, #-56]
	stp	xzr, xzr, [x29, #-72]
	stp	xzr, xzr, [x29, #-88]
	stp	xzr, xzr, [x29, #-104]
	stp	xzr, xzr, [x29, #-120]
	stp	xzr, xzr, [x29, #-136]
	stur	xzr, [x29, #-144]
	bl	memcpy
	sub	x9, x29, #144
	ldr	x0, [sp, #3888]
	ldrb	w8, [x9, x22]
	eor	w8, w8, #0x1
	strb	w8, [x9, x22]
	ldp	x10, x11, [x29, #-144]
	ldr	x8, [sp, #3880]
	ldp	x12, x13, [x29, #-128]
	ldrb	w9, [x23, #503]
	ldp	x14, x15, [x29, #-112]
	ldur	x1, [x29, #-64]
	eor	x8, x8, x10
	ldr	x10, [sp, #3896]
	eor	x11, x0, x11
	str	x8, [sp, #3880]
	ldp	x16, x17, [x29, #-96]
	eor	x8, x10, x12
	ldr	x10, [sp, #3912]
	ldr	x0, [sp, #3904]
	str	x8, [sp, #3896]
	eor	w9, w9, #0x80
	ldr	x12, [sp, #3920]
	eor	x8, x10, x14
	ldr	x10, [sp, #3928]
	strb	w9, [x23, #503]
	ldp	x9, x18, [x29, #-80]
	str	x11, [sp, #3888]
	eor	x11, x0, x13
	str	x8, [sp, #3912]
	eor	x8, x10, x16
	str	x11, [sp, #3904]
	eor	x11, x12, x15
	ldr	x12, [sp, #3936]
	ldr	x10, [sp, #3952]
	str	x8, [sp, #3928]
	ldr	x13, [sp, #3944]
	ldp	x14, x8, [x29, #-56]
	str	x11, [sp, #3920]
	ldr	x11, [sp, #3968]
	eor	x12, x12, x17
	eor	x10, x10, x18
	eor	x9, x13, x9
	ldr	x13, [sp, #3960]
	str	x12, [sp, #3936]
	ldr	x12, [sp, #3976]
	eor	x11, x11, x14
	str	x10, [sp, #3952]
	ldp	x14, x10, [x29, #-40]
	str	x9, [sp, #3944]
	ldr	x9, [sp, #3984]
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x13, [sp, #3960]
	ldr	x12, [sp, #3992]
	add	x0, sp, #3880
	eor	x9, x9, x14
	str	x8, [sp, #3976]
	ldp	x13, x8, [x29, #-24]
	str	x11, [sp, #3968]
	ldr	x11, [sp, #4000]
	str	x9, [sp, #3984]
	ldr	x9, [sp, #4008]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	str	x10, [sp, #3992]
	str	x11, [sp, #4000]
	str	x8, [sp, #4008]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #3896]
	ldr	x9, [sp, #3888]
	cmp	x28, #3
	ldr	x10, [sp, #3880]
	stp	x9, x8, [x29, #-136]
	and	x8, x8, #0xffff
	str	x10, [sp, #6920]
	str	x9, [sp, #6928]
	strh	w8, [sp, #6936]
	b.ne	.LBB5_11
	b	.LBB5_8
.LBB5_27:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB5_28:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	mov	x0, x22
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB5_29:
	add	x1, sp, #1, lsl #12
	add	x0, sp, #3880
	mov	w2, #1296
	add	x1, x1, #1152
	bl	memcpy
	add	x26, sp, #1, lsl #12
	mov	w8, #1
	add	x0, sp, #1, lsl #12
	add	x26, x26, #1080
	add	x0, x0, #2480
	mov	w1, wzr
	strb	w8, [x26, #81]
	ldr	w8, [sp, #40]
	mov	w2, #344
	strb	wzr, [x26, #72]
	stur	xzr, [x26, #73]
	stur	w8, [x26, #82]
	stur	xzr, [x26, #86]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x28, sp, #1944
	mov	w2, #18
	add	x0, x0, #2480
	add	x1, x28, #18
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #2480
	add	x1, x1, #1152
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3880
	mov	w2, #1296
	add	x0, x0, #2480
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #2448
	add	x1, x1, #2480
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w6, [x26, #1368]
	ldrb	w5, [x26, #1369]
	add	x24, sp, #1, lsl #12
	ldrb	w4, [x26, #1370]
	ldrb	w3, [x26, #1371]
	mov	x20, xzr
	ldrb	w1, [x26, #1372]
	ldrb	w18, [x26, #1373]
	sub	x21, x29, #144
	ldrb	w17, [x26, #1374]
	ldrb	w16, [x26, #1375]
	add	x22, sp, #1984
	ldrb	w15, [x26, #1376]
	ldrb	w13, [x26, #1377]
	add	x24, x24, #2904
	ldrb	w11, [x26, #1378]
	ldrb	w2, [x26, #1379]
	mov	w25, #2
	ldrb	w0, [x26, #1380]
	ldrb	w12, [x26, #1381]
	add	x27, sp, #3880
	ldrb	w9, [x26, #1382]
	ldrb	w14, [x26, #1383]
	ldrb	w10, [x26, #1384]
	ldrb	w8, [x26, #1385]
	ldr	x19, [sp, #24]
.LBB5_30:
	strb	w11, [x23, #34]
	mov	w11, #1
	lsl	x11, x11, x20
	strb	w6, [x23, #24]
	strb	w5, [x23, #25]
	tst	x11, x19
	strb	w4, [x23, #26]
	strb	w3, [x23, #27]
	csel	x11, x22, x24, eq
	strb	w1, [x23, #28]
	mov	w1, wzr
	strb	w18, [x23, #29]
	strb	w17, [x23, #30]
	strb	w16, [x23, #31]
	strb	w15, [x23, #32]
	strb	w13, [x23, #33]
	strb	w2, [x23, #35]
	mov	w2, #344
	strb	w0, [x23, #36]
	add	x0, sp, #1, lsl #12
	strb	w12, [x23, #37]
	add	x0, x0, #1152
	strb	w9, [x23, #38]
	csel	x9, x24, x22, eq
	strb	w14, [x23, #39]
	strb	w10, [x23, #40]
	strb	w8, [x23, #41]
	ldp	x10, x8, [x9]
	ldrh	w9, [x9, #16]
	strb	wzr, [x27, #1296]
	stur	xzr, [x26, #1]
	stp	x10, x8, [x29, #-144]
	sturh	w9, [x29, #-128]
	ldp	x8, x9, [x11]
	strb	w25, [x26, #9]
	stur	wzr, [x26, #10]
	stur	x8, [x21, #18]
	ldrh	w8, [x11, #16]
	stur	x9, [x21, #26]
	sturh	w8, [x21, #34]
	lsr	x8, x19, x20
	add	x20, x20, #1
	rev	w9, w20
	lsr	x8, x8, #1
	stur	w9, [x26, #14]
	rev	w8, w8
	stur	w8, [x26, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, x28, #18
	mov	w2, #18
	add	x0, x0, #1152
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #1152
	add	x1, x1, #1080
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #1, lsl #12
	add	x0, sp, #3880
	mov	w2, #344
	add	x1, x1, #1152
	bl	memcpy
	add	x0, sp, #3880
	sub	x1, x29, #144
	mov	w2, #36
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3880
	add	x0, x0, #1152
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w6, [x26, #72]
	ldrb	w5, [x26, #73]
	cmp	x20, #32
	ldrb	w4, [x26, #74]
	ldrb	w3, [x26, #75]
	add	x22, x22, #18
	ldrb	w1, [x26, #76]
	ldrb	w18, [x26, #77]
	ldrb	w17, [x26, #78]
	ldrb	w16, [x26, #79]
	ldrb	w15, [x26, #80]
	ldrb	w13, [x26, #81]
	ldrb	w11, [x26, #82]
	ldrb	w2, [x26, #83]
	ldrb	w0, [x26, #84]
	ldrb	w12, [x26, #85]
	ldrb	w9, [x26, #86]
	ldrb	w14, [x26, #87]
	ldrb	w10, [x26, #88]
	ldrb	w8, [x26, #89]
	b.ne	.LBB5_30
	ldrb	w7, [sp, #1944]
	cmp	w6, w7
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w6, [sp, #1945]
	cmp	w5, w6
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w5, [sp, #1946]
	cmp	w4, w5
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w4, [sp, #1947]
	cmp	w3, w4
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w3, [sp, #1948]
	cmp	w1, w3
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w1, [sp, #1949]
	cmp	w18, w1
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w18, [sp, #1950]
	cmp	w17, w18
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w17, [sp, #1951]
	cmp	w16, w17
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w16, [sp, #1952]
	cmp	w15, w16
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w15, [sp, #1953]
	cmp	w13, w15
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w13, [sp, #1954]
	cmp	w11, w13
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w11, [sp, #1955]
	cmp	w2, w11
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w11, [sp, #1956]
	cmp	w0, w11
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w11, [sp, #1957]
	cmp	w12, w11
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w11, [sp, #1958]
	cmp	w9, w11
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w9, [sp, #1959]
	cmp	w14, w9
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w9, [sp, #1960]
	cmp	w10, w9
	b.ne	.LBB5_50
	//APP
	//NO_APP
	ldrb	w9, [sp, #1961]
	cmp	w8, w9
	b.ne	.LBB5_50
	mov	w0, #1
	//APP
	//NO_APP
	b	.LBB5_51
.LBB5_50:
	mov	x0, xzr
.LBB5_51:
	add	sp, sp, #1, lsl #12
	add	sp, sp, #3392
	.cfi_def_cfa wsp, 96
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x26, x25, [sp, #32]
	ldp	x28, x27, [sp, #16]
	ldp	x29, x30, [sp], #96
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
	.cfi_restore w29
	ret
.LBB5_52:
	.cfi_restore_state
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	mov	x0, xzr
	mov	x1, x22
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.Lfunc_end5:
	.size	xmss_verify, .Lfunc_end5-xmss_verify
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt,"ax",@progbits
	.p2align	2
	.type	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt,@function
_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt:
.Lfunc_begin6:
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
.Lfunc_end6:
	.size	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt, .Lfunc_end6-_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
	.cfi_endproc

	.section	.text.unlikely._RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail,@function
_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail:
.Lfunc_begin7:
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
	cmp	x0, #136
	b.ls	.LBB7_2
.Ltmp3:
	.file	3 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panic.rs"
	.loc	3 172 21
	adrp	x0, .Lanon.46a40f786ce4ddedc5d90764d599cb89.205
	add	x0, x0, :lo12:.Lanon.46a40f786ce4ddedc5d90764d599cb89.205
	mov	x1, sp
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Ltmp4:
.LBB7_2:
	.loc	2 49 8
	cmp	x1, #136
	b.hi	.LBB7_5
	.loc	2 58 8
	cmp	x0, x1
	b.ls	.LBB7_5
.Ltmp5:
	.loc	3 172 21
	adrp	x0, .Lanon.46a40f786ce4ddedc5d90764d599cb89.204
	add	x0, x0, :lo12:.Lanon.46a40f786ce4ddedc5d90764d599cb89.204
	mov	x1, sp
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Ltmp6:
.LBB7_5:
	.loc	3 177 9
	adrp	x0, .Lanon.46a40f786ce4ddedc5d90764d599cb89.203
	add	x0, x0, :lo12:.Lanon.46a40f786ce4ddedc5d90764d599cb89.203
	mov	x1, sp
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Ltmp7:
.Lfunc_end7:
	.size	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail, .Lfunc_end7-_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
	.cfi_endproc
	.file	4 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/intrinsics/mod.rs"

	.section	.text._RNvCsndc0WgnAaH_9keccak2568keccak_f,"ax",@progbits
	.p2align	2
	.type	_RNvCsndc0WgnAaH_9keccak2568keccak_f,@function
_RNvCsndc0WgnAaH_9keccak2568keccak_f:
.Lfunc_begin8:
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
.LBB8_1:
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
	adrp	x5, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.5
	add	x5, x5, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.5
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
	b.ne	.LBB8_1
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
.Lfunc_end8:
	.size	_RNvCsndc0WgnAaH_9keccak2568keccak_f, .Lfunc_end8-_RNvCsndc0WgnAaH_9keccak2568keccak_f
	.cfi_endproc

	.section	.text._RNvCsndc0WgnAaH_9keccak2564hash,"ax",@progbits
	.p2align	2
	.type	_RNvCsndc0WgnAaH_9keccak2564hash,@function
_RNvCsndc0WgnAaH_9keccak2564hash:
.Lfunc_begin9:
	.cfi_startproc
	sub	sp, sp, #400
	.cfi_def_cfa_offset 400
	stp	x29, x30, [sp, #336]
	str	x28, [sp, #352]
	stp	x22, x21, [sp, #368]
	stp	x20, x19, [sp, #384]
	add	x29, sp, #336
	.cfi_def_cfa w29, 64
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w28, -48
	.cfi_offset w30, -56
	.cfi_offset w29, -64
	mov	x20, x2
	mov	w8, #136
	sub	x22, x29, #136
	mov	x21, x1
	mov	x19, x0
	sub	x2, x8, x2
	add	x0, x22, x20
	mov	w1, wzr
	stp	xzr, xzr, [sp, #184]
	stp	xzr, xzr, [sp, #168]
	stp	xzr, xzr, [sp, #152]
	stp	xzr, xzr, [sp, #136]
	bl	memset
	sub	x0, x29, #136
	mov	x1, x21
	mov	x2, x20
	bl	memcpy
	ldrb	w8, [x22, x20]
	ldurb	w9, [x29, #-1]
	mov	x0, sp
	eor	w8, w8, #0x1
	strb	w8, [x22, x20]
	eor	w9, w9, #0x80
	ldp	x10, x8, [x29, #-136]
	sturb	w9, [x29, #-1]
	stp	x10, x8, [sp]
	ldp	x9, x10, [x29, #-120]
	stp	x9, x10, [sp, #16]
	ldp	x8, x9, [x29, #-104]
	stp	x8, x9, [sp, #32]
	ldp	x8, x10, [x29, #-88]
	stp	x8, x10, [sp, #48]
	ldp	x8, x9, [x29, #-72]
	stp	x8, x9, [sp, #64]
	ldp	x8, x10, [x29, #-56]
	stp	x8, x10, [sp, #80]
	ldp	x8, x9, [x29, #-40]
	stp	x8, x9, [sp, #96]
	ldp	x8, x10, [x29, #-24]
	ldur	x9, [x29, #-8]
	stp	x8, x10, [sp, #112]
	str	x9, [sp, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldp	x8, x9, [sp]
	stp	x8, x9, [x19]
	ldp	x8, x10, [sp, #16]
	stp	x8, x10, [x19, #16]
	.cfi_def_cfa wsp, 400
	ldp	x20, x19, [sp, #384]
	ldr	x28, [sp, #352]
	ldp	x22, x21, [sp, #368]
	ldp	x29, x30, [sp, #336]
	add	sp, sp, #400
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w28
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end9:
	.size	_RNvCsndc0WgnAaH_9keccak2564hash, .Lfunc_end9-_RNvCsndc0WgnAaH_9keccak2564hash
	.cfi_endproc

	.section	.text._RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update,"ax",@progbits
	.p2align	2
	.type	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update,@function
_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update:
.Lfunc_begin10:
	.cfi_startproc
	stp	x29, x30, [sp, #-64]!
	.cfi_def_cfa_offset 64
	stp	x24, x23, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	mov	x29, sp
	.cfi_def_cfa w29, 64
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -56
	.cfi_offset w29, -64
	.cfi_remember_state
	mov	x20, x0
	ldr	x0, [x0, #336]
	mov	x19, x2
	mov	x21, x1
	add	x23, x20, #200
	mov	w24, #136
	b	.LBB10_2
.LBB10_1:
	sub	x19, x19, x22
	add	x21, x21, x22
	cbz	x19, .LBB10_6
.LBB10_2:
	sub	x8, x24, x0
	cmp	x19, x8
	csel	x22, x19, x8, lo
	add	x1, x22, x0
	cmp	x1, x0
	b.lo	.LBB10_7
	cmp	x1, #137
	b.hs	.LBB10_7
	add	x0, x23, x0
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [x20, #336]
	add	x0, x8, x22
	cmp	x0, #136
	str	x0, [x20, #336]
	b.ne	.LBB10_1
	ldp	x8, x9, [x20, #200]
	ldr	x1, [x20, #280]
	ldp	x16, x0, [x20]
	ldp	x10, x11, [x20, #216]
	ldp	x12, x13, [x20, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [x20, #16]
	stp	x8, x9, [x20]
	ldp	x14, x15, [x20, #248]
	ldp	x17, x18, [x20, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	mov	x0, x20
	ldp	x9, x11, [x20, #32]
	stp	x8, x10, [x20, #16]
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [x20, #48]
	stp	x8, x10, [x20, #32]
	ldp	x13, x10, [x20, #80]
	eor	x8, x9, x14
	ldp	x12, x9, [x20, #64]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [x20, #48]
	ldp	x14, x8, [x20, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [x20, #64]
	ldp	x11, x12, [x20, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x20, #304]
	stp	x13, x10, [x20, #80]
	eor	x8, x11, x8
	ldp	x11, x10, [x20, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x20, #96]
	ldp	x13, x8, [x20, #320]
	eor	x9, x11, x9
	ldr	x11, [x20, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x20, #112]
	str	x8, [x20, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [x20, #336]
	b	.LBB10_1
.LBB10_6:
	mov	x0, x20
	.cfi_def_cfa wsp, 64
	ldp	x20, x19, [sp, #48]
	ldp	x22, x21, [sp, #32]
	ldp	x24, x23, [sp, #16]
	ldp	x29, x30, [sp], #64
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB10_7:
	.cfi_restore_state
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.Lfunc_end10:
	.size	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update, .Lfunc_end10-_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize,"ax",@progbits
	.p2align	2
	.type	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize,@function
_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize:
.Lfunc_begin11:
	.cfi_startproc
	sub	sp, sp, #384
	.cfi_def_cfa_offset 384
	stp	x29, x30, [sp, #336]
	stp	x28, x21, [sp, #352]
	stp	x20, x19, [sp, #368]
	add	x29, sp, #336
	.cfi_def_cfa w29, 48
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w28, -32
	.cfi_offset w30, -40
	.cfi_offset w29, -48
	.cfi_remember_state
	mov	x19, x0
	mov	x0, sp
	mov	w2, #200
	mov	x21, x1
	bl	memcpy
	ldr	x20, [x21, #336]
	cmp	x20, #137
	b.hs	.LBB11_3
	cmp	x20, #136
	b.eq	.LBB11_4
	sub	x0, x29, #136
	add	x1, x21, #200
	mov	x2, x20
	stp	xzr, xzr, [x29, #-16]
	sub	x21, x29, #136
	stp	xzr, xzr, [x29, #-32]
	stp	xzr, xzr, [x29, #-48]
	stp	xzr, xzr, [x29, #-64]
	stp	xzr, xzr, [x29, #-80]
	stp	xzr, xzr, [x29, #-96]
	stp	xzr, xzr, [x29, #-112]
	stp	xzr, xzr, [x29, #-128]
	stur	xzr, [x29, #-136]
	bl	memcpy
	ldrb	w8, [x21, x20]
	eor	w8, w8, #0x1
	strb	w8, [x21, x20]
	ldp	x8, x0, [sp]
	ldurb	w9, [x29, #-1]
	ldp	x10, x11, [x29, #-136]
	ldur	x1, [x29, #-56]
	ldp	x12, x13, [x29, #-120]
	eor	w9, w9, #0x80
	ldp	x14, x15, [x29, #-104]
	sturb	w9, [x29, #-1]
	eor	x8, x8, x10
	eor	x11, x0, x11
	ldp	x10, x0, [sp, #16]
	stp	x8, x11, [sp]
	ldp	x16, x17, [x29, #-88]
	ldp	x9, x18, [x29, #-72]
	eor	x8, x10, x12
	ldp	x10, x12, [sp, #32]
	eor	x11, x0, x13
	mov	x0, sp
	stp	x8, x11, [sp, #16]
	eor	x8, x10, x14
	eor	x11, x12, x15
	ldp	x10, x12, [sp, #48]
	stp	x8, x11, [sp, #32]
	eor	x8, x10, x16
	ldp	x13, x10, [sp, #64]
	eor	x12, x12, x17
	stp	x8, x12, [sp, #48]
	ldp	x14, x8, [x29, #-48]
	eor	x9, x13, x9
	ldp	x13, x11, [sp, #80]
	eor	x10, x10, x18
	stp	x9, x10, [sp, #64]
	ldp	x12, x9, [sp, #96]
	eor	x11, x11, x14
	ldp	x14, x10, [x29, #-32]
	eor	x13, x13, x1
	eor	x8, x12, x8
	stp	x13, x11, [sp, #80]
	eor	x9, x9, x14
	ldp	x12, x11, [sp, #112]
	stp	x8, x9, [sp, #96]
	ldp	x13, x8, [x29, #-16]
	ldr	x9, [sp, #128]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	stp	x10, x11, [sp, #112]
	str	x8, [sp, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldp	x8, x9, [sp]
	stp	x8, x9, [x19]
	ldp	x8, x10, [sp, #16]
	stp	x8, x10, [x19, #16]
	.cfi_def_cfa wsp, 384
	ldp	x20, x19, [sp, #368]
	ldp	x28, x21, [sp, #352]
	ldp	x29, x30, [sp, #336]
	add	sp, sp, #384
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w28
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB11_3:
	.cfi_restore_state
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	mov	x0, xzr
	mov	x1, x20
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB11_4:
	adrp	x0, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.11
	add	x0, x0, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.11
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.12
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.12
	mov	w1, #99
	bl	_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt
.Lfunc_end11:
	.size	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize, .Lfunc_end11-_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	.cfi_endproc

	.section	.text._RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf,"ax",@progbits
	.p2align	2
	.type	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf,@function
_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf:
.Lfunc_begin12:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	mov	x29, sp
	.cfi_def_cfa w29, 96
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
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	.cfi_remember_state
	sub	sp, sp, #3088
	ldr	xzr, [sp]
	ldp	x8, x9, [x1]
	add	x26, sp, #2600
	ldrh	w10, [x1, #16]
	mov	x20, x1
	ldrb	w11, [x2]
	stp	x0, x5, [sp, #376]
	add	x0, sp, #2256
	str	x8, [sp, #2600]
	ldr	x8, [x2, #8]
	add	x1, sp, #2600
	str	x9, [sp, #2608]
	ldr	w9, [x2, #16]
	add	x19, sp, #2256
	rev	x8, x8
	str	x2, [sp, #424]
	mov	w2, #62
	str	x8, [sp, #8]
	rev	w9, w9
	stur	x8, [x26, #19]
	mov	w8, #7
	strb	w8, [sp, #2627]
	str	w9, [sp, #4]
	str	w9, [sp, #2628]
	ldp	x8, x9, [x3]
	strh	w10, [sp, #2616]
	str	w11, [sp, #20]
	str	x8, [sp, #2640]
	ldrh	w8, [x3, #16]
	str	x9, [sp, #2648]
	rev	w9, w4
	strb	w11, [sp, #2618]
	str	xzr, [sp, #2632]
	strh	w8, [sp, #2656]
	stur	w9, [x26, #58]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	mov	x8, xzr
.LBB12_1:
	ldrb	w9, [x19], #1
	add	x11, x26, x8
	add	x8, x8, #4
	lsr	w10, w9, #6
	ubfx	w12, w9, #4, #2
	ubfx	w13, w9, #2, #2
	cmp	x8, #72
	and	w9, w9, #0x3
	strb	w10, [x11]
	strb	w12, [x11, #1]
	strb	w13, [x11, #2]
	strb	w9, [x11, #3]
	b.ne	.LBB12_1
	ldrb	w8, [sp, #2600]
	ldrb	w9, [sp, #2601]
	ldrb	w10, [sp, #2602]
	ldrb	w11, [sp, #2603]
	ldrb	w12, [sp, #2604]
	ldrb	w13, [sp, #2605]
	stp	x9, x8, [sp, #408]
	add	x8, x8, x9
	ldrb	w14, [sp, #2609]
	add	x9, x10, x11
	stp	x11, x10, [sp, #392]
	add	x10, x12, x13
	ldrb	w11, [sp, #2606]
	add	x8, x8, x9
	stp	x13, x12, [sp, #360]
	ldrb	w12, [sp, #2607]
	ldrb	w13, [sp, #2608]
	ldrb	w15, [sp, #2612]
	add	x9, x10, x11
	ldrb	w10, [sp, #2610]
	ldrb	w17, [sp, #2617]
	add	x8, x8, x9
	add	x9, x12, x13
	stp	x12, x11, [sp, #344]
	ldrb	w11, [sp, #2611]
	add	x9, x9, x14
	stp	x14, x13, [sp, #328]
	ldrb	w14, [sp, #2616]
	add	x9, x9, x10
	ldrb	w16, [sp, #2613]
	ldrb	w18, [sp, #2618]
	add	x8, x8, x9
	ldrb	w12, [sp, #2614]
	stp	x11, x10, [sp, #312]
	add	x10, x11, x15
	add	x11, x14, x17
	ldrb	w0, [sp, #2619]
	ldrb	w13, [sp, #2615]
	add	x10, x10, x16
	stp	x16, x15, [sp, #296]
	ldrb	w15, [sp, #2620]
	add	x11, x11, x18
	ldrb	w16, [sp, #2622]
	ldrb	w2, [sp, #2623]
	add	x9, x10, x12
	ldrb	w1, [sp, #2621]
	stp	x17, x14, [sp, #264]
	add	x10, x11, x0
	ldrb	w17, [sp, #2624]
	add	x9, x9, x13
	add	x10, x10, x15
	add	x11, x16, x2
	ldrb	w3, [sp, #2625]
	ldrb	w14, [sp, #2629]
	add	x8, x8, x9
	add	x9, x10, x1
	add	x10, x11, x17
	ldrb	w11, [sp, #2630]
	stp	x0, x18, [sp, #248]
	ldrb	w18, [sp, #2626]
	stp	x13, x12, [sp, #280]
	ldrb	w12, [sp, #2631]
	add	x8, x8, x9
	stp	x1, x15, [sp, #232]
	add	x9, x10, x3
	ldrb	w15, [sp, #2627]
	ldrb	w13, [sp, #2632]
	add	x10, x14, x11
	stp	x2, x16, [sp, #216]
	stp	x11, x18, [sp, #176]
	add	x9, x9, x18
	ldrb	w16, [sp, #2628]
	add	x10, x10, x12
	ldrb	w11, [sp, #2633]
	add	x9, x9, x15
	stp	x13, x12, [sp, #160]
	add	x10, x10, x13
	ldrb	w13, [sp, #2634]
	ldrb	w12, [sp, #2638]
	add	x9, x9, x16
	str	x11, [sp, #136]
	add	x10, x10, x11
	ldrb	w11, [sp, #2637]
	add	x9, x8, x9
	stp	x13, x12, [sp, #112]
	add	x8, x10, x13
	ldrb	w13, [sp, #2639]
	str	x14, [sp, #208]
	ldrb	w14, [sp, #2640]
	add	x10, x11, x12
	stp	x16, x15, [sp, #144]
	ldrb	w15, [sp, #2635]
	add	x10, x10, x13
	str	x11, [sp, #128]
	ldrb	w11, [sp, #2636]
	ldrb	w12, [sp, #2641]
	stp	x14, x13, [sp, #96]
	add	x8, x8, x15
	add	x10, x10, x14
	ldrb	w13, [sp, #2642]
	stp	x12, x15, [sp, #80]
	ldrb	w14, [sp, #2643]
	stp	x14, x11, [sp, #40]
	add	x11, x8, x11
	add	x8, x10, x12
	ldrb	w10, [sp, #2646]
	ldrb	w12, [sp, #2647]
	str	x13, [sp, #72]
	add	x8, x8, x13
	ldrb	w24, [sp, #2644]
	ldrb	w13, [sp, #2648]
	add	x8, x8, x14
	ldrb	w25, [sp, #2645]
	ldrb	w14, [sp, #2649]
	stp	x12, x10, [sp, #56]
	add	x10, x10, x12
	add	x12, x8, x24
	add	x10, x10, x13
	ldrb	w8, [sp, #2650]
	add	x9, x9, x11
	add	x11, x12, x25
	add	x10, x10, x14
	ldrb	w27, [sp, #2656]
	ldrb	w30, [sp, #2657]
	add	x6, x9, x11
	add	x9, x10, x8
	ldrb	w11, [sp, #2651]
	ldrb	w10, [sp, #2658]
	stp	x14, x13, [sp, #24]
	ldrb	w12, [sp, #2652]
	ldrb	w13, [sp, #2659]
	add	x14, x27, x30
	stp	x3, x17, [sp, #192]
	add	x9, x9, x11
	ldrb	w15, [sp, #2653]
	add	x14, x14, x10
	ldrb	w17, [sp, #2660]
	add	x9, x9, x12
	add	x14, x14, x13
	ldrb	w3, [sp, #2654]
	ldrb	w18, [sp, #2661]
	add	x9, x9, x15
	add	x14, x14, x17
	ldrb	w5, [sp, #2655]
	ldrb	w0, [sp, #2662]
	add	x9, x9, x3
	add	x14, x14, x18
	ldrb	w2, [sp, #2663]
	ldrb	w4, [sp, #2664]
	add	x7, x9, x5
	add	x9, x14, x0
	ldrb	w16, [sp, #2667]
	add	x9, x9, x2
	ldrb	w14, [sp, #2668]
	ldrb	w22, [sp, #2665]
	add	x23, x9, x4
	ldrb	w9, [sp, #2669]
	ldrb	w1, [sp, #2666]
	ldrb	w28, [sp, #2670]
	add	x19, x16, x14
	add	x21, x23, x22
	add	x19, x19, x9
	ldrb	w23, [sp, #2671]
	add	x6, x6, x7
	add	x7, x21, x1
	add	x19, x19, x28
	add	x6, x6, x7
	add	x7, x19, x23
	add	x6, x6, x7
	cmp	x6, #142
	b.ne	.LBB12_23
	strb	w11, [sp, #483]
	mov	x6, xzr
	ldp	x7, x11, [sp, #416]
	strb	w8, [sp, #482]
	mov	w19, #136
	strb	w7, [sp, #432]
	ldr	x7, [sp, #408]
	ldr	x8, [x11, #8]
	strb	w10, [sp, #490]
	ldr	w10, [x11, #16]
	strb	w7, [sp, #433]
	ldr	x7, [sp, #400]
	ldrb	w11, [x11]
	rev	x8, x8
	strb	w12, [sp, #484]
	mov	w12, #18
	strb	w7, [sp, #434]
	ldr	x7, [sp, #392]
	str	x8, [sp, #408]
	rev	w8, w10
	add	x10, sp, #2256
	strb	w7, [sp, #435]
	ldr	x7, [sp, #368]
	str	w8, [sp, #400]
	add	x8, sp, #2600
	strb	w7, [sp, #436]
	ldr	x7, [sp, #360]
	add	x21, x8, #200
	strb	w22, [sp, #497]
	add	x22, x10, #200
	add	x10, sp, #432
	strb	w7, [sp, #437]
	ldr	x7, [sp, #352]
	strb	w24, [sp, #476]
	strb	w7, [sp, #438]
	ldr	x7, [sp, #344]
	strb	w25, [sp, #477]
	strb	w7, [sp, #439]
	ldr	x7, [sp, #336]
	strb	w15, [sp, #485]
	strb	w7, [sp, #440]
	ldr	x7, [sp, #328]
	strb	w3, [sp, #486]
	strb	w7, [sp, #441]
	ldr	x7, [sp, #320]
	strb	w5, [sp, #487]
	strb	w7, [sp, #442]
	ldr	x7, [sp, #312]
	strb	w27, [sp, #488]
	strb	w7, [sp, #443]
	ldr	x7, [sp, #304]
	strb	w30, [sp, #489]
	strb	w7, [sp, #444]
	ldr	x7, [sp, #296]
	strb	w13, [sp, #491]
	strb	w7, [sp, #445]
	ldr	x7, [sp, #288]
	strb	w17, [sp, #492]
	strb	w7, [sp, #446]
	ldr	x7, [sp, #280]
	strb	w18, [sp, #493]
	strb	w7, [sp, #447]
	ldr	x7, [sp, #272]
	strb	w0, [sp, #494]
	strb	w7, [sp, #448]
	ldr	x7, [sp, #264]
	strb	w2, [sp, #495]
	strb	w7, [sp, #449]
	ldr	x7, [sp, #256]
	strb	w4, [sp, #496]
	strb	w7, [sp, #450]
	ldr	x7, [sp, #248]
	strb	w1, [sp, #498]
	strb	w7, [sp, #451]
	ldr	x7, [sp, #240]
	str	w11, [sp, #416]
	strb	w7, [sp, #452]
	ldr	x7, [sp, #232]
	strb	w16, [sp, #499]
	strb	w7, [sp, #453]
	ldr	x7, [sp, #224]
	strb	w14, [sp, #500]
	strb	w7, [sp, #454]
	ldr	x7, [sp, #216]
	strb	w9, [sp, #501]
	strb	w7, [sp, #455]
	ldr	x7, [sp, #200]
	strb	w28, [sp, #502]
	strb	w7, [sp, #456]
	ldr	x7, [sp, #192]
	strb	w23, [sp, #503]
	strb	w7, [sp, #457]
	ldr	x7, [sp, #184]
	strb	w7, [sp, #458]
	ldr	x7, [sp, #152]
	strb	w7, [sp, #459]
	ldr	x7, [sp, #144]
	strb	w7, [sp, #460]
	ldr	x7, [sp, #208]
	strb	w7, [sp, #461]
	ldr	x7, [sp, #176]
	strb	w7, [sp, #462]
	ldr	x7, [sp, #168]
	strb	w7, [sp, #463]
	ldr	x7, [sp, #160]
	strb	w7, [sp, #464]
	ldr	x7, [sp, #136]
	strb	w7, [sp, #465]
	ldr	x7, [sp, #112]
	strb	w7, [sp, #466]
	ldr	x7, [sp, #88]
	strb	w7, [sp, #467]
	ldr	x7, [sp, #48]
	strb	w7, [sp, #468]
	ldr	x7, [sp, #128]
	strb	w7, [sp, #469]
	ldr	x7, [sp, #120]
	strb	w7, [sp, #470]
	ldr	x7, [sp, #104]
	strb	w7, [sp, #471]
	ldr	x7, [sp, #96]
	strb	w7, [sp, #472]
	ldr	x7, [sp, #80]
	strb	w7, [sp, #473]
	ldr	x7, [sp, #72]
	strb	w7, [sp, #474]
	ldr	x7, [sp, #40]
	strb	w7, [sp, #475]
	ldr	x7, [sp, #64]
	strb	w7, [sp, #478]
	ldr	x7, [sp, #56]
	strb	w7, [sp, #479]
	ldr	x7, [sp, #32]
	strb	w7, [sp, #480]
	ldr	x7, [sp, #24]
	strb	w7, [sp, #481]
	b	.LBB12_5
.LBB12_4:
	ldr	x6, [sp, #392]
	mov	w12, #18
	add	x8, sp, #504
	ldr	x9, [sp, #2176]
	ldr	x10, [sp, #2184]
	ldrh	w11, [sp, #2192]
	madd	x8, x6, x12, x8
	add	x6, x6, #1
	str	x10, [sp, #2608]
	cmp	x6, #72
	str	x9, [sp, #2600]
	strh	w11, [sp, #2616]
	stp	x9, x10, [x8]
	add	x10, sp, #432
	strh	w11, [x8, #16]
	b.eq	.LBB12_27
.LBB12_5:
	ldr	x8, [sp, #384]
	ldrb	w28, [x10, x6]
	str	x6, [sp, #392]
	madd	x8, x6, x12, x8
	cmp	x28, #2
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	strh	w8, [sp, #2192]
	str	x9, [sp, #2176]
	str	x10, [sp, #2184]
	b.hi	.LBB12_4
	ldr	x8, [sp, #392]
	rev	w8, w8
	str	w8, [sp, #424]
.LBB12_7:
	ldr	x8, [sp, #2176]
	ldr	x9, [sp, #2184]
	add	x0, sp, #2600
	ldrh	w10, [sp, #2192]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [sp, #2200]
	ldr	w8, [sp, #416]
	str	x9, [sp, #2208]
	add	x9, sp, #2232
	strb	w8, [sp, #2232]
	ldr	x8, [sp, #408]
	strh	w10, [sp, #2216]
	ldr	w10, [sp, #424]
	stur	x8, [x9, #1]
	ldr	w8, [sp, #400]
	str	x28, [sp, #2224]
	stur	w8, [x9, #10]
	rev	w8, w28
	strb	wzr, [sp, #2241]
	stur	w10, [x9, #14]
	stur	w8, [x9, #18]
	bl	memset
	ldr	x10, [sp, #2936]
	ldp	x8, x9, [x20]
	ldrh	w11, [x20, #16]
	add	x0, x10, #18
	cmp	x0, #136
	stp	x8, x9, [x21]
	strh	w11, [x21, #16]
	str	x0, [sp, #2936]
	b.ne	.LBB12_9
	ldr	x9, [sp, #2800]
	ldr	x14, [sp, #2600]
	ldr	x10, [sp, #2808]
	ldr	x15, [sp, #2608]
	ldr	x8, [sp, #2816]
	ldr	x16, [sp, #2824]
	eor	x9, x14, x9
	ldr	x14, [sp, #2624]
	ldr	x12, [sp, #2832]
	eor	x10, x15, x10
	str	x9, [sp, #2600]
	ldr	x9, [sp, #2616]
	str	x10, [sp, #2608]
	ldr	x10, [sp, #2632]
	ldr	x13, [sp, #2840]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #2848]
	str	x8, [sp, #2616]
	ldr	x8, [sp, #2640]
	ldr	x15, [sp, #2856]
	str	x9, [sp, #2624]
	eor	x9, x10, x12
	ldr	x10, [sp, #2648]
	eor	x8, x8, x13
	ldr	x18, [sp, #2864]
	ldr	x12, [sp, #2656]
	ldr	x13, [sp, #2664]
	ldr	x14, [sp, #2872]
	ldr	x0, [sp, #2672]
	str	x8, [sp, #2640]
	eor	x8, x10, x11
	ldr	x16, [sp, #2880]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2600
	str	x9, [sp, #2632]
	eor	x9, x12, x15
	ldr	x13, [sp, #2888]
	str	x8, [sp, #2648]
	ldr	x8, [sp, #2688]
	ldr	x12, [sp, #2680]
	ldr	x14, [sp, #2896]
	str	x9, [sp, #2656]
	ldr	x9, [sp, #2696]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #2664]
	eor	x9, x9, x14
	ldr	x10, [sp, #2904]
	str	x11, [sp, #2672]
	ldr	x11, [sp, #2704]
	ldr	x13, [sp, #2912]
	str	x8, [sp, #2688]
	ldr	x8, [sp, #2712]
	ldr	x17, [sp, #2728]
	str	x12, [sp, #2680]
	eor	x10, x11, x10
	ldr	x11, [sp, #2920]
	str	x9, [sp, #2696]
	eor	x8, x8, x13
	ldr	x9, [sp, #2720]
	ldr	x12, [sp, #2928]
	str	x8, [sp, #2712]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #2704]
	str	x9, [sp, #2720]
	str	x8, [sp, #2728]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [sp, #2936]
.LBB12_9:
	add	x28, x28, #1
	add	x23, sp, #2232
	mov	w25, #22
	b	.LBB12_11
.LBB12_10:
	sub	x25, x25, x24
	add	x23, x23, x24
	cbz	x25, .LBB12_15
.LBB12_11:
	sub	x8, x19, x0
	cmp	x25, x8
	csel	x24, x25, x8, lo
	add	x1, x24, x0
	cmp	x1, x0
	b.lo	.LBB12_25
	cmp	x1, #137
	b.hs	.LBB12_25
	add	x0, x21, x0
	mov	x1, x23
	mov	x2, x24
	bl	memcpy
	ldr	x8, [sp, #2936]
	add	x0, x8, x24
	cmp	x0, #136
	str	x0, [sp, #2936]
	b.ne	.LBB12_10
	ldr	x9, [sp, #2800]
	ldr	x14, [sp, #2600]
	ldr	x10, [sp, #2808]
	ldr	x15, [sp, #2608]
	ldr	x8, [sp, #2816]
	ldr	x16, [sp, #2824]
	eor	x9, x14, x9
	ldr	x14, [sp, #2624]
	ldr	x12, [sp, #2832]
	eor	x10, x15, x10
	str	x9, [sp, #2600]
	ldr	x9, [sp, #2616]
	str	x10, [sp, #2608]
	ldr	x10, [sp, #2632]
	ldr	x13, [sp, #2840]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #2848]
	str	x8, [sp, #2616]
	ldr	x8, [sp, #2640]
	ldr	x15, [sp, #2856]
	str	x9, [sp, #2624]
	eor	x9, x10, x12
	ldr	x10, [sp, #2648]
	eor	x8, x8, x13
	ldr	x18, [sp, #2864]
	ldr	x12, [sp, #2656]
	ldr	x13, [sp, #2664]
	ldr	x14, [sp, #2872]
	ldr	x0, [sp, #2672]
	str	x8, [sp, #2640]
	eor	x8, x10, x11
	ldr	x16, [sp, #2880]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2600
	str	x9, [sp, #2632]
	eor	x9, x12, x15
	ldr	x13, [sp, #2888]
	str	x8, [sp, #2648]
	ldr	x8, [sp, #2688]
	ldr	x12, [sp, #2680]
	ldr	x14, [sp, #2896]
	str	x9, [sp, #2656]
	ldr	x9, [sp, #2696]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #2664]
	eor	x9, x9, x14
	ldr	x10, [sp, #2904]
	str	x11, [sp, #2672]
	ldr	x11, [sp, #2704]
	ldr	x13, [sp, #2912]
	str	x8, [sp, #2688]
	ldr	x8, [sp, #2712]
	ldr	x17, [sp, #2728]
	str	x12, [sp, #2680]
	eor	x10, x11, x10
	ldr	x11, [sp, #2920]
	str	x9, [sp, #2696]
	eor	x8, x8, x13
	ldr	x9, [sp, #2720]
	ldr	x12, [sp, #2928]
	str	x8, [sp, #2712]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #2704]
	str	x9, [sp, #2720]
	str	x8, [sp, #2728]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x0, xzr
	str	xzr, [sp, #2936]
	b	.LBB12_10
.LBB12_15:
	add	x0, sp, #2256
	add	x1, sp, #2600
	mov	w2, #344
	bl	memcpy
	ldr	x25, [sp, #2592]
	add	x23, sp, #2200
	mov	w27, #18
	b	.LBB12_17
.LBB12_16:
	sub	x27, x27, x24
	add	x23, x23, x24
	cbz	x27, .LBB12_21
.LBB12_17:
	sub	x8, x19, x25
	cmp	x27, x8
	csel	x24, x27, x8, lo
	add	x1, x24, x25
	cmp	x1, x25
	b.lo	.LBB12_26
	cmp	x1, #137
	b.hs	.LBB12_26
	add	x0, x22, x25
	mov	x1, x23
	mov	x2, x24
	bl	memcpy
	ldr	x8, [sp, #2592]
	add	x25, x8, x24
	cmp	x25, #136
	str	x25, [sp, #2592]
	b.ne	.LBB12_16
	ldr	x9, [sp, #2456]
	ldr	x14, [sp, #2256]
	ldr	x10, [sp, #2464]
	ldr	x15, [sp, #2264]
	ldr	x8, [sp, #2472]
	ldr	x16, [sp, #2480]
	eor	x9, x14, x9
	ldr	x14, [sp, #2280]
	ldr	x12, [sp, #2488]
	eor	x10, x15, x10
	str	x9, [sp, #2256]
	ldr	x9, [sp, #2272]
	str	x10, [sp, #2264]
	ldr	x10, [sp, #2288]
	ldr	x13, [sp, #2496]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #2504]
	str	x8, [sp, #2272]
	ldr	x8, [sp, #2296]
	ldr	x15, [sp, #2512]
	str	x9, [sp, #2280]
	eor	x9, x10, x12
	ldr	x10, [sp, #2304]
	eor	x8, x8, x13
	ldr	x18, [sp, #2520]
	ldr	x12, [sp, #2312]
	ldr	x13, [sp, #2320]
	ldr	x14, [sp, #2528]
	ldr	x0, [sp, #2328]
	str	x8, [sp, #2296]
	eor	x8, x10, x11
	ldr	x16, [sp, #2536]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2256
	str	x9, [sp, #2288]
	eor	x9, x12, x15
	ldr	x13, [sp, #2544]
	str	x8, [sp, #2304]
	ldr	x8, [sp, #2344]
	ldr	x12, [sp, #2336]
	ldr	x14, [sp, #2552]
	str	x9, [sp, #2312]
	ldr	x9, [sp, #2352]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #2320]
	eor	x9, x9, x14
	ldr	x10, [sp, #2560]
	str	x11, [sp, #2328]
	ldr	x11, [sp, #2360]
	ldr	x13, [sp, #2568]
	str	x8, [sp, #2344]
	ldr	x8, [sp, #2368]
	ldr	x17, [sp, #2384]
	str	x12, [sp, #2336]
	eor	x10, x11, x10
	ldr	x11, [sp, #2576]
	str	x9, [sp, #2352]
	eor	x8, x8, x13
	ldr	x9, [sp, #2376]
	ldr	x12, [sp, #2584]
	str	x8, [sp, #2368]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #2360]
	str	x9, [sp, #2376]
	str	x8, [sp, #2384]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #2592]
	b	.LBB12_16
.LBB12_21:
	add	x0, sp, #2600
	add	x1, sp, #2256
	mov	w2, #200
	bl	memcpy
	cmp	x25, #137
	b.hs	.LBB12_28
	sub	x0, x29, #144
	mov	x1, x22
	mov	x2, x25
	stp	xzr, xzr, [x29, #-24]
	stp	xzr, xzr, [x29, #-40]
	stp	xzr, xzr, [x29, #-56]
	stp	xzr, xzr, [x29, #-72]
	stp	xzr, xzr, [x29, #-88]
	stp	xzr, xzr, [x29, #-104]
	stp	xzr, xzr, [x29, #-120]
	stp	xzr, xzr, [x29, #-136]
	stur	xzr, [x29, #-144]
	bl	memcpy
	sub	x9, x29, #144
	ldr	x0, [sp, #2608]
	ldrb	w8, [x9, x25]
	eor	w8, w8, #0x1
	strb	w8, [x9, x25]
	ldp	x10, x11, [x29, #-144]
	ldr	x8, [sp, #2600]
	ldp	x12, x13, [x29, #-128]
	ldurb	w9, [x29, #-9]
	ldp	x14, x15, [x29, #-112]
	ldur	x1, [x29, #-64]
	eor	x8, x8, x10
	ldr	x10, [sp, #2616]
	eor	x11, x0, x11
	str	x8, [sp, #2600]
	ldp	x16, x17, [x29, #-96]
	eor	x8, x10, x12
	ldr	x10, [sp, #2632]
	ldr	x0, [sp, #2624]
	str	x8, [sp, #2616]
	eor	w9, w9, #0x80
	ldr	x12, [sp, #2640]
	eor	x8, x10, x14
	ldr	x10, [sp, #2648]
	sturb	w9, [x29, #-9]
	ldp	x9, x18, [x29, #-80]
	str	x11, [sp, #2608]
	eor	x11, x0, x13
	str	x8, [sp, #2632]
	eor	x8, x10, x16
	str	x11, [sp, #2624]
	eor	x11, x12, x15
	ldr	x12, [sp, #2656]
	ldr	x10, [sp, #2672]
	str	x8, [sp, #2648]
	ldr	x13, [sp, #2664]
	ldp	x14, x8, [x29, #-56]
	str	x11, [sp, #2640]
	ldr	x11, [sp, #2688]
	eor	x12, x12, x17
	eor	x10, x10, x18
	eor	x9, x13, x9
	ldr	x13, [sp, #2680]
	str	x12, [sp, #2656]
	ldr	x12, [sp, #2696]
	eor	x11, x11, x14
	str	x10, [sp, #2672]
	ldp	x14, x10, [x29, #-40]
	str	x9, [sp, #2664]
	ldr	x9, [sp, #2704]
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x13, [sp, #2680]
	ldr	x12, [sp, #2712]
	add	x0, sp, #2600
	eor	x9, x9, x14
	str	x8, [sp, #2696]
	ldp	x13, x8, [x29, #-24]
	str	x11, [sp, #2688]
	ldr	x11, [sp, #2720]
	str	x9, [sp, #2704]
	ldr	x9, [sp, #2728]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	str	x10, [sp, #2712]
	str	x11, [sp, #2720]
	str	x8, [sp, #2728]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #2616]
	ldr	x9, [sp, #2608]
	cmp	x28, #3
	ldr	x10, [sp, #2600]
	stp	x9, x8, [x29, #-136]
	and	x8, x8, #0xffff
	str	x10, [sp, #2176]
	str	x9, [sp, #2184]
	strh	w8, [sp, #2192]
	b.ne	.LBB12_7
	b	.LBB12_4
.LBB12_23:
	ldr	x8, [sp, #376]
	strb	wzr, [x8]
.LBB12_24:
	add	sp, sp, #3088
	.cfi_def_cfa wsp, 96
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x26, x25, [sp, #32]
	ldp	x28, x27, [sp, #16]
	ldp	x29, x30, [sp], #96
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
	.cfi_restore w29
	ret
.LBB12_25:
	.cfi_restore_state
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB12_26:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	mov	x0, x25
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB12_27:
	ldr	w8, [sp, #20]
	mov	w19, #1
	add	x0, sp, #1832
	mov	w1, wzr
	mov	w2, #344
	strb	w19, [sp, #2609]
	strb	w8, [sp, #2600]
	ldr	x8, [sp, #8]
	stur	xzr, [x26, #14]
	stur	x8, [x26, #1]
	ldr	w8, [sp, #4]
	stur	w8, [x26, #10]
	bl	memset
	add	x0, sp, #1832
	mov	x1, x20
	mov	w2, #18
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1832
	add	x1, sp, #2600
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1832
	add	x1, sp, #504
	mov	w2, #1296
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1800
	add	x1, sp, #1832
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x9, [sp, #464]
	ldr	x14, [sp, #376]
	ldp	x10, x11, [sp, #480]
	ldr	x12, [sp, #496]
	ldrh	w13, [sp, #1816]
	strb	w19, [x14]
	str	x9, [sp, #2640]
	str	x10, [sp, #2648]
	ldp	x9, x10, [sp, #432]
	str	x11, [sp, #2656]
	str	x8, [sp, #2632]
	str	x10, [sp, #2608]
	ldp	x11, x10, [sp, #448]
	stur	x8, [x14, #33]
	ldr	x8, [sp, #2640]
	str	x9, [sp, #2600]
	str	x10, [sp, #2624]
	ldr	x10, [sp, #1800]
	stur	x9, [x14, #1]
	ldr	x9, [sp, #2648]
	stur	x8, [x14, #41]
	ldr	x8, [sp, #2656]
	str	x11, [sp, #2616]
	ldr	x11, [sp, #1808]
	str	x10, [sp, #2672]
	stur	x10, [x14, #73]
	ldr	x10, [sp, #2624]
	stur	x9, [x14, #49]
	ldr	x9, [sp, #2608]
	stur	x8, [x14, #57]
	ldr	x8, [sp, #2616]
	str	x12, [sp, #2664]
	str	x11, [sp, #2680]
	strh	w13, [sp, #2688]
	stur	x12, [x14, #65]
	stur	x11, [x14, #81]
	sturh	w13, [x14, #89]
	stur	x9, [x14, #9]
	stur	x8, [x14, #17]
	stur	x10, [x14, #25]
	b	.LBB12_24
.LBB12_28:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	mov	x0, xzr
	mov	x1, x25
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.Lfunc_end12:
	.size	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf, .Lfunc_end12-_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	.cfi_endproc

	.section	.text._RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold,"ax",@progbits
	.p2align	2
	.type	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold,@function
_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold:
.Lfunc_begin13:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	mov	x29, sp
	.cfi_def_cfa w29, 96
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
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	sub	sp, sp, #832
	ldp	x8, x9, [x3]
	mov	x20, x5
	ldrh	w10, [x3, #16]
	ldr	w24, [x2, #16]
	mov	x21, x4
	ldrb	w26, [x2]
	mov	x22, x1
	mov	x23, xzr
	stp	x0, x8, [sp]
	ldr	x8, [x2, #8]
	add	x25, sp, #72
	add	x19, sp, #32
	mov	w28, #2
	str	x9, [sp, #16]
	rev	x27, x8
	strh	w10, [sp, #24]
.LBB13_1:
	mov	w10, #1
	ldp	x8, x9, [sp, #8]
	lsl	x10, x10, x23
	ldrh	w11, [sp, #24]
	add	x0, sp, #480
	mov	w1, wzr
	mov	w2, #344
	strb	w26, [sp, #112]
	tst	x10, x24
	stp	x8, x9, [sp, #32]
	strh	w11, [sp, #48]
	csel	x8, x19, x21, eq
	csel	x11, x21, x19, eq
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	stur	x27, [sp, #113]
	strh	w8, [sp, #88]
	stp	x9, x10, [sp, #72]
	ldp	x9, x8, [x11]
	strb	w28, [sp, #121]
	stur	wzr, [sp, #122]
	stur	x8, [x25, #26]
	lsr	x8, x24, x23
	add	x23, x23, #1
	stur	x9, [x25, #18]
	ldrh	w9, [x11, #16]
	lsr	x8, x8, #1
	sturh	w9, [x25, #34]
	rev	w9, w23
	rev	w8, w8
	stur	w9, [sp, #126]
	stur	w8, [sp, #130]
	bl	memset
	add	x0, sp, #480
	mov	x1, x22
	mov	w2, #18
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #480
	add	x1, sp, #112
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #136
	add	x1, sp, #480
	mov	w2, #344
	bl	memcpy
	add	x0, sp, #136
	add	x1, sp, #72
	mov	w2, #36
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #480
	add	x1, sp, #136
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x9, [sp, #480]
	cmp	x20, x23
	ldrh	w10, [sp, #496]
	add	x21, x21, #18
	stp	x8, x9, [sp, #8]
	strh	w10, [sp, #24]
	b.ne	.LBB13_1
	ldp	x8, x9, [sp, #8]
	ldrh	w10, [sp, #24]
	ldr	x11, [sp]
	stp	x8, x9, [x11]
	strh	w10, [x11, #16]
	add	sp, sp, #832
	.cfi_def_cfa wsp, 96
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x26, x25, [sp, #32]
	ldp	x28, x27, [sp, #16]
	ldp	x29, x30, [sp], #96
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
	.cfi_restore w29
	ret
.Lfunc_end13:
	.size	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold, .Lfunc_end13-_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	.cfi_endproc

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

	.type	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.5,@object
	.section	.rodata..Lanon.2190dccf4214dd3e3ff43c087598e7f1.5,"a",@progbits
	.p2align	3, 0x0
.Lanon.2190dccf4214dd3e3ff43c087598e7f1.5:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.5, 192

	.type	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.8,@object
	.section	.rodata.str1.1,"aMS",@progbits,1
.Lanon.2190dccf4214dd3e3ff43c087598e7f1.8:
	.asciz	"crates/keccak256/src/lib.rs"
	.size	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.8, 28

	.type	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.11,@object
	.section	.rodata..Lanon.2190dccf4214dd3e3ff43c087598e7f1.11,"a",@progbits
.Lanon.2190dccf4214dd3e3ff43c087598e7f1.11:
	.ascii	"a final block holds fewer than RATE message bytes"
	.size	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.11, 49

	.type	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.12,@object
	.section	.data.rel.ro..Lanon.2190dccf4214dd3e3ff43c087598e7f1.12,"aw",@progbits
	.p2align	3, 0x0
.Lanon.2190dccf4214dd3e3ff43c087598e7f1.12:
	.xword	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.8
	.asciz	"\033\000\000\000\000\000\000\000\207\000\000\000\005\000\000"
	.size	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.12, 24

	.type	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15,@object
	.section	.data.rel.ro..Lanon.2190dccf4214dd3e3ff43c087598e7f1.15,"aw",@progbits
	.p2align	3, 0x0
.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15:
	.xword	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.8
	.asciz	"\033\000\000\000\000\000\000\000\256\000\000\000\025\000\000"
	.size	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15, 24

	.type	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16,@object
	.section	.data.rel.ro..Lanon.2190dccf4214dd3e3ff43c087598e7f1.16,"aw",@progbits
	.p2align	3, 0x0
.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16:
	.xword	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.8
	.asciz	"\033\000\000\000\000\000\000\000\273\000\000\0002\000\000"
	.size	.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16, 24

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
	.xword	.Lfunc_begin6
	.word	.Lfunc_end6-.Lfunc_begin6
	.byte	1
	.byte	109
	.word	.Linfo_string14
	.word	.Linfo_string15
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
	.byte	0
	.byte	6
	.xword	.Lfunc_begin7
	.word	.Lfunc_end7-.Lfunc_begin7
	.byte	1
	.byte	109
	.word	.Linfo_string16
	.word	.Linfo_string7
	.byte	2
	.byte	39
	.byte	3


	.byte	7
	.word	125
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
	.word	137
	.xword	.Ltmp5
	.word	.Ltmp6-.Ltmp5
	.byte	3
	.byte	177
	.byte	9
	.byte	4
	.byte	10
	.word	111
	.xword	.Ltmp5
	.word	.Ltmp6-.Ltmp5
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
	.xword	.Lfunc_begin6
	.xword	.Lsec_end0-.Lfunc_begin6
	.xword	.Lfunc_begin7
	.xword	.Lsec_end1-.Lfunc_begin7
	.xword	0
	.xword	0
	.section	.debug_ranges,"",@progbits
.Ldebug_ranges0:
	.xword	.Lfunc_begin6
	.xword	.Lfunc_end6
	.xword	.Lfunc_begin7
	.xword	.Lfunc_end7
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
	.asciz	"_RNvNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fails0_8do_panic7runtime"
.Linfo_string13:
	.asciz	"_RNvNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fails0_8do_panic"
.Linfo_string14:
	.asciz	"_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt"
.Linfo_string15:
	.asciz	"panic_fmt"
.Linfo_string16:
	.asciz	"_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail"
	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
	.section	.debug_line,"",@progbits
.Lline_table_start0:
