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
	sub	sp, sp, #1104
	ldr	xzr, [sp]
	ldp	x8, x9, [x0]
	ldrh	w10, [x0, #16]
	add	x21, sp, #5, lsl #12
	add	x26, sp, #2, lsl #12
	add	x24, sp, #2, lsl #12
	add	x22, sp, #5, lsl #12
	mov	x20, x2
	stp	x1, x8, [sp, #48]
	ldur	x8, [x0, #18]
	add	x21, x21, #2064
	str	x9, [sp, #64]
	ldur	x9, [x0, #26]
	add	x26, x26, #2328
	stur	x8, [sp, #74]
	ldrh	w8, [x0, #34]
	add	x24, x24, #1832
	stur	x9, [sp, #82]
	add	x23, sp, #92
	add	x22, x22, #3360
	strh	w8, [sp, #90]
	ldp	x9, x8, [x2]
	strh	w10, [sp, #72]
	mov	w10, #5562
	add	x25, x2, #108
	add	x27, x2, x10
	mov	x28, #-5544
	mov	w19, #5544
	str	x9, [sp, #10024]
	ldrh	w9, [x2, #16]
	str	x8, [sp, #10032]
	strh	w9, [x24, #16]
.LBB4_3:
	ldp	x8, x9, [x25, #-72]
	add	x1, sp, #5, lsl #12
	ldurh	w10, [x25, #-56]
	add	x0, sp, #92
	add	x1, x1, #3360
	mov	w2, #180
	str	x8, [sp, #23840]
	ldur	x8, [x25, #-54]
	str	x9, [sp, #23848]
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
	add	x0, x0, #3360
	add	x1, sp, #92
	mov	w2, #198
	stur	x8, [x23, #180]
	stur	x9, [x23, #188]
	sturh	w10, [x23, #196]
	bl	memcpy
	add	x8, x26, x28
	add	x1, sp, #5, lsl #12
	mov	w2, #198
	add	x0, x8, x19
	add	x1, x1, #3360
	bl	memcpy
	adds	x28, x28, #198
	add	x25, x25, #198
	b.ne	.LBB4_3
	add	x22, sp, #2, lsl #12
	mov	w1, wzr
	mov	w2, #324
	add	x22, x22, #1856
	add	x0, x22, #144
	bl	memset
	ldr	w9, [x27]
	mov	x8, xzr
	add	x10, sp, #92
	str	w9, [sp, #40]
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
	add	x1, sp, #92
	mov	w2, #1296
	add	x0, x0, #3360
	add	x25, sp, #92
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
	add	x0, x0, #768
	add	x1, x1, #3360
	mov	w2, #1296
	str	x8, [sp, #10056]
	ldrh	w8, [x20, #6896]
	str	x9, [sp, #10048]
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
	str	x8, [sp, #10120]
	ldr	x8, [x20, #6960]
	str	x9, [sp, #10128]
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
	add	x0, x0, #3568
	add	x1, x1, #768
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2272
	add	x1, x1, #3568
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2064
	add	x1, x1, #2272
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #976
	add	x1, x1, #2064
	bl	memcpy
	ldr	w9, [x27, #1444]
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
	add	x1, sp, #92
	add	x8, x8, #1856
	add	x0, x0, #3360
	mov	w2, #1296
	add	x28, x8, #252
	add	x19, x8, #270
	add	x25, sp, #92
	bl	memcpy
	mov	w8, #8306
	mov	w10, #8324
	add	x12, sp, #2, lsl #12
	add	x8, x20, x8
	add	x10, x20, x10
	add	x12, x12, #1856
	ldp	x9, x11, [x8]
	ldrh	w8, [x8, #16]
	add	x0, sp, #5, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	sturh	w8, [x22, #160]
	mov	w8, #8342
	add	x0, x0, #768
	stp	x9, x11, [x22, #144]
	ldp	x9, x11, [x10]
	ldrh	w10, [x10, #16]
	add	x8, x20, x8
	add	x1, x1, #3360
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
	str	x9, [sp, #10272]
	str	x8, [sp, #10264]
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
	add	x0, x0, #3568
	add	x1, x1, #768
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2272
	add	x1, x1, #3568
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2064
	add	x1, x1, #2272
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #3776
	add	x1, x1, #2064
	bl	memcpy
	ldr	w9, [x27, #2888]
	mov	x8, xzr
	str	w9, [sp, #24]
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
	add	x1, sp, #92
	add	x8, x8, #1856
	add	x0, x0, #3360
	mov	w2, #1296
	add	x19, x8, #414
	add	x26, x8, #396
	add	x28, x8, #378
	add	x22, x8, #342
	add	x21, x8, #324
	add	x25, x8, #306
	add	x8, x8, #450
	str	x8, [sp, #16]
	bl	memcpy
	mov	w8, #9750
	add	x27, sp, #2, lsl #12
	mov	w11, #9768
	add	x8, x20, x8
	add	x27, x27, #1856
	add	x11, x20, x11
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	ldrh	w11, [x11, #16]
	add	x0, sp, #5, lsl #12
	add	x1, sp, #5, lsl #12
	strh	w8, [x27, #304]
	mov	w8, #9786
	add	x0, x0, #768
	str	x9, [sp, #10336]
	ldr	x9, [x20, #9768]
	add	x8, x20, x8
	str	x10, [sp, #10344]
	ldr	x10, [x20, #9776]
	add	x1, x1, #3360
	strh	w11, [x27, #322]
	mov	w11, #9804
	mov	w2, #1296
	stp	x9, x10, [x25]
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	add	x11, x20, x11
	stp	x9, x10, [x21]
	mov	w10, #9822
	mov	w21, #9912
	strh	w8, [x27, #340]
	ldp	x9, x8, [x11]
	add	x10, x20, x10
	ldrh	w11, [x11, #16]
	stp	x9, x8, [x22]
	ldp	x8, x9, [x10]
	strh	w11, [x27, #358]
	mov	w11, #9840
	str	x8, [sp, #10408]
	ldrh	w8, [x10, #16]
	add	x10, x20, x11
	str	x9, [sp, #10416]
	ldr	x9, [x20, #9840]
	mov	w11, #9858
	strh	w8, [x27, #376]
	ldr	x8, [x20, #9848]
	ldrh	w10, [x10, #16]
	add	x11, x20, x11
	stp	x9, x8, [x28]
	mov	w9, #9876
	strh	w10, [x27, #394]
	ldp	x10, x8, [x11]
	ldrh	w11, [x11, #16]
	add	x9, x20, x9
	stp	x10, x8, [x26]
	mov	w10, #9894
	strh	w11, [x27, #412]
	ldp	x11, x8, [x9]
	ldrh	w9, [x9, #16]
	add	x10, x20, x10
	stp	x11, x8, [x19]
	ldr	x11, [sp, #16]
	strh	w9, [x27, #430]
	ldp	x8, x9, [x10]
	str	x8, [sp, #10480]
	ldrh	w8, [x10, #16]
	add	x10, x20, x21
	str	x9, [sp, #10488]
	ldr	x9, [x20, #9920]
	ldrh	w10, [x10, #16]
	strh	w8, [x27, #448]
	ldr	x8, [x20, #9912]
	strh	w10, [x27, #466]
	stp	x8, x9, [x11]
	ldr	w8, [sp, #40]
	ldr	w9, [sp, #32]
	rev	w22, w8
	ldr	w8, [sp, #24]
	rev	w26, w9
	rev	w19, w8
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x0, #3568
	add	x1, x1, #768
	bl	memcpy
	add	x0, sp, #4, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2272
	add	x1, x1, #3568
	bl	memcpy
	add	x0, sp, #5, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #1296
	add	x0, x0, #2064
	add	x1, x1, #2272
	add	x20, sp, #5, lsl #12
	add	x20, x20, #2064
	bl	memcpy
	ldrh	w8, [x24, #16]
	add	x25, sp, #92
	ldr	x9, [sp, #10024]
	ldr	x10, [sp, #10032]
	add	x1, sp, #2, lsl #12
	add	x21, x25, x21
	add	x0, sp, #92
	add	x1, x1, #2328
	mov	w2, #5544
	strh	w8, [x21, #16]
	mov	w24, #5544
	str	x9, [x23, #9912]
	str	x10, [x23, #9920]
	bl	memcpy
	add	x1, sp, #4, lsl #12
	add	x0, x25, x24
	mov	w2, #1296
	add	x1, x1, #976
	bl	memcpy
	mov	w8, #6844
	add	x1, sp, #3, lsl #12
	mov	w2, #1296
	add	x0, x25, x8
	add	x1, x1, #3776
	str	w22, [sp, #6932]
	bl	memcpy
	mov	w8, #8144
	add	x1, sp, #5, lsl #12
	mov	w2, #1296
	add	x0, x25, x8
	add	x1, x1, #2064
	str	w26, [sp, #8232]
	add	x22, sp, #92
	bl	memcpy
	mov	w8, #9444
	add	x1, sp, #2, lsl #12
	mov	w2, #468
	add	x0, x22, x8
	add	x1, x1, #1856
	str	w19, [sp, #9532]
	bl	memcpy
	ldr	x8, [x23, #9912]
	ldr	x9, [x23, #9920]
	add	x11, sp, #2, lsl #12
	ldrh	w10, [x21, #16]
	add	x11, x11, #2328
	add	x0, sp, #5, lsl #12
	str	x8, [sp, #10520]
	add	x1, sp, #2, lsl #12
	add	x0, x0, #3360
	str	x9, [sp, #10528]
	ldp	x8, x9, [sp, #56]
	strh	w10, [x27, #488]
	add	x10, sp, #56
	ldr	x27, [sp, #48]
	add	x1, x1, #2328
	mov	w2, #132
	stur	x9, [x11, #26]
	ldur	x9, [x10, #18]
	stur	x8, [x11, #18]
	ldrh	w8, [sp, #72]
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
	ldr	w8, [x27, #32]
	stur	x9, [x11, #78]
	str	w8, [sp, #10648]
	ldp	x9, x8, [x27]
	str	x8, [sp, #10624]
	ldp	x10, x8, [x27, #16]
	str	x9, [sp, #10616]
	str	x10, [sp, #10632]
	str	x8, [sp, #10640]
	bl	memcpy
	add	x0, sp, #2, lsl #12
	mov	w1, wzr
	mov	w2, #344
	add	x0, x0, #2328
	bl	memset
	add	x0, sp, #2, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #132
	add	x0, x0, #2328
	add	x1, x1, #3360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	add	x0, x0, #2064
	add	x1, x1, #2328
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	add	x0, sp, #2, lsl #12
	adrp	x1, .Lanon.cb197ab33080babb539ef87787977ec7.6
	add	x1, x1, :lo12:.Lanon.cb197ab33080babb539ef87787977ec7.6
	add	x0, x0, #2328
	mov	w2, #1
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	add	x0, x0, #768
	add	x1, x1, #2328
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	add	x9, sp, #3, lsl #12
	add	x11, sp, #5, lsl #12
	add	x21, sp, #5, lsl #12
	add	x9, x9, #3776
	add	x11, x11, #768
	add	x21, x21, #2064
	ldr	w9, [x9, #5184]
	ldur	w10, [x11, #3]
	mov	x8, xzr
	str	w9, [x11, #1328]
	add	x9, sp, #2, lsl #12
	stur	w10, [x21, #35]
	add	x9, x9, #2328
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
	ldrb	w8, [x21, #36]
	ldrb	w9, [x21, #35]
	add	x1, sp, #2, lsl #12
	ldrb	w10, [x21, #37]
	ldrb	w22, [x21, #38]
	add	x1, x1, #2328
	lsl	x8, x8, #8
	mov	w2, #224
	add	x19, sp, #2, lsl #12
	add	x19, x19, #2328
	orr	x8, x8, x9, lsl #16
	mov	x9, x22
	orr	x8, x8, x10
	lsl	x20, x8, #8
	bfi	x9, x8, #8, #18
	add	x8, sp, #5, lsl #12
	add	x8, x8, #3360
	add	x24, x8, #8
	and	x8, x20, #0x3ffff00
	str	x9, [sp, #23840]
	mov	x0, x24
	str	x8, [sp, #8]
	bl	memcpy
	ubfx	x8, x20, #8, #18
	lsl	w26, w22, #24
	mov	x28, xzr
	str	x20, [sp]
	add	x20, x19, #200
	mov	w9, #198
	stp	x8, x22, [sp, #16]
	add	x10, sp, #92
	mov	w11, #3
	rev	x8, x8
	mov	w25, #136
	str	x24, [sp, #32]
	str	x8, [sp, #48]
.LBB4_13:
	ldr	x19, [x24, x28, lsl #3]
	stur	x8, [x21, #1]
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2328
	mov	w1, wzr
	mov	w2, #344
	orr	w8, w19, w28, lsl #10
	strb	wzr, [x21]
	madd	x22, x28, x9, x10
	strb	w11, [x21, #9]
	rev	w8, w8
	stur	w26, [x21, #10]
	stur	wzr, [x21, #14]
	stur	w8, [x21, #18]
	bl	memset
	add	x0, sp, #2, lsl #12
	add	x1, sp, #56
	mov	w2, #18
	add	x0, x0, #2328
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #22
	add	x0, x0, #2328
	add	x1, x1, #2064
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, x22, #180
	mov	w2, #18
	add	x0, x0, #2328
	str	x22, [sp, #40]
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #4, lsl #12
	add	x1, sp, #2, lsl #12
	add	x0, x0, #976
	add	x1, x1, #2328
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	add	x13, sp, #3, lsl #12
	mov	x24, xzr
	add	x13, x13, #3776
.LBB4_14:
	mov	w8, #18
	ldr	x9, [sp, #40]
	mov	w11, #1
	madd	x8, x24, x8, x9
	ldrh	w12, [x13, #1312]
	lsl	x11, x11, x24
	ldr	x9, [sp, #17360]
	ldr	x10, [sp, #17368]
	add	x0, sp, #2, lsl #12
	strh	w12, [x13, #3904]
	add	x12, sp, #4, lsl #12
	tst	x11, x19
	add	x12, x12, #3568
	str	x9, [sp, #19952]
	add	x0, x0, #2328
	str	x10, [sp, #19960]
	mov	w1, wzr
	mov	w2, #344
	csel	x9, x12, x8, eq
	csel	x8, x8, x12, eq
	strb	wzr, [x13]
	ldp	x10, x11, [x9]
	ldrh	w9, [x9, #16]
	mov	x27, x28
	stur	w26, [x13, #10]
	strh	w9, [x13, #2608]
	str	x10, [sp, #18656]
	ldp	x10, x9, [x8]
	str	x11, [sp, #18664]
	ldrh	w8, [x8, #16]
	add	x11, sp, #4, lsl #12
	add	x11, x11, #2272
	stur	x9, [x11, #26]
	lsr	x9, x19, x24
	sturh	w8, [x11, #34]
	mov	w8, #9
	sub	w8, w8, w24
	stur	x10, [x11, #18]
	lsr	x9, x9, #1
	lsl	w8, w28, w8
	ldr	x10, [sp, #48]
	mov	w11, #3
	strb	w11, [x13, #9]
	mov	w28, w26
	stur	x10, [x13, #1]
	add	w10, w24, #1
	orr	w8, w8, w9
	rev	w9, w10
	rev	w8, w8
	stur	w9, [x13, #14]
	stur	w8, [x13, #18]
	bl	memset
	ldr	x10, [sp, #10856]
	ldp	x8, x9, [sp, #56]
	ldrh	w11, [sp, #72]
	add	x23, x10, #18
	cmp	x23, #136
	stp	x8, x9, [x20]
	strh	w11, [x20, #16]
	str	x23, [sp, #10856]
	b.ne	.LBB4_16
	ldr	x9, [sp, #10720]
	ldr	x14, [sp, #10520]
	ldr	x10, [sp, #10728]
	ldr	x15, [sp, #10528]
	ldr	x8, [sp, #10736]
	ldr	x16, [sp, #10744]
	eor	x9, x14, x9
	ldr	x14, [sp, #10544]
	ldr	x12, [sp, #10752]
	eor	x10, x15, x10
	str	x9, [sp, #10520]
	ldr	x9, [sp, #10536]
	str	x10, [sp, #10528]
	ldr	x10, [sp, #10552]
	ldr	x13, [sp, #10760]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #10768]
	str	x8, [sp, #10536]
	ldr	x8, [sp, #10560]
	ldr	x15, [sp, #10776]
	str	x9, [sp, #10544]
	eor	x9, x10, x12
	ldr	x10, [sp, #10568]
	eor	x8, x8, x13
	ldr	x18, [sp, #10784]
	ldr	x12, [sp, #10576]
	ldr	x13, [sp, #10584]
	ldr	x14, [sp, #10792]
	ldr	x0, [sp, #10592]
	str	x8, [sp, #10560]
	eor	x8, x10, x11
	ldr	x16, [sp, #10800]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2328
	str	x9, [sp, #10552]
	eor	x9, x12, x15
	ldr	x13, [sp, #10808]
	str	x8, [sp, #10568]
	ldr	x8, [sp, #10608]
	ldr	x12, [sp, #10600]
	ldr	x14, [sp, #10816]
	str	x9, [sp, #10576]
	eor	x8, x8, x13
	ldr	x9, [sp, #10616]
	str	x10, [sp, #10584]
	eor	x12, x12, x16
	ldr	x10, [sp, #10824]
	str	x11, [sp, #10592]
	eor	x9, x9, x14
	ldr	x11, [sp, #10624]
	ldr	x13, [sp, #10832]
	str	x8, [sp, #10608]
	ldr	x8, [sp, #10632]
	ldr	x17, [sp, #10648]
	eor	x10, x11, x10
	str	x12, [sp, #10600]
	ldr	x11, [sp, #10840]
	eor	x8, x8, x13
	str	x9, [sp, #10616]
	ldr	x9, [sp, #10640]
	ldr	x12, [sp, #10848]
	str	x8, [sp, #10632]
	eor	x9, x9, x11
	str	x10, [sp, #10624]
	eor	x8, x17, x12
	str	x9, [sp, #10640]
	str	x8, [sp, #10648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #10856]
.LBB4_16:
	add	x21, sp, #3, lsl #12
	mov	w26, #22
	add	x21, x21, #3776
	b	.LBB4_18
.LBB4_17:
	sub	x26, x26, x22
	add	x21, x21, x22
	cbz	x26, .LBB4_22
.LBB4_18:
	sub	x8, x25, x23
	cmp	x26, x8
	csel	x22, x26, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_53
	cmp	x1, #137
	b.hs	.LBB4_53
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #10856]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #10856]
	b.ne	.LBB4_17
	ldr	x9, [sp, #10720]
	ldr	x14, [sp, #10520]
	ldr	x10, [sp, #10728]
	ldr	x15, [sp, #10528]
	ldr	x8, [sp, #10736]
	ldr	x16, [sp, #10744]
	eor	x9, x14, x9
	ldr	x14, [sp, #10544]
	ldr	x12, [sp, #10752]
	eor	x10, x15, x10
	str	x9, [sp, #10520]
	ldr	x9, [sp, #10536]
	str	x10, [sp, #10528]
	ldr	x10, [sp, #10552]
	ldr	x13, [sp, #10760]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #10768]
	str	x8, [sp, #10536]
	ldr	x8, [sp, #10560]
	ldr	x15, [sp, #10776]
	str	x9, [sp, #10544]
	eor	x9, x10, x12
	ldr	x10, [sp, #10568]
	eor	x8, x8, x13
	ldr	x18, [sp, #10784]
	ldr	x12, [sp, #10576]
	ldr	x13, [sp, #10584]
	ldr	x14, [sp, #10792]
	ldr	x0, [sp, #10592]
	str	x8, [sp, #10560]
	eor	x8, x10, x11
	ldr	x16, [sp, #10800]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2328
	str	x9, [sp, #10552]
	eor	x9, x12, x15
	ldr	x13, [sp, #10808]
	str	x8, [sp, #10568]
	ldr	x8, [sp, #10608]
	ldr	x12, [sp, #10600]
	ldr	x14, [sp, #10816]
	str	x9, [sp, #10576]
	eor	x8, x8, x13
	ldr	x9, [sp, #10616]
	str	x10, [sp, #10584]
	eor	x12, x12, x16
	ldr	x10, [sp, #10824]
	str	x11, [sp, #10592]
	eor	x9, x9, x14
	ldr	x11, [sp, #10624]
	ldr	x13, [sp, #10832]
	str	x8, [sp, #10608]
	ldr	x8, [sp, #10632]
	ldr	x17, [sp, #10648]
	eor	x10, x11, x10
	str	x12, [sp, #10600]
	ldr	x11, [sp, #10840]
	eor	x8, x8, x13
	str	x9, [sp, #10616]
	ldr	x9, [sp, #10640]
	ldr	x12, [sp, #10848]
	str	x8, [sp, #10632]
	eor	x9, x9, x11
	str	x10, [sp, #10624]
	eor	x8, x17, x12
	str	x9, [sp, #10640]
	str	x8, [sp, #10648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #10856]
	b	.LBB4_17
.LBB4_22:
	add	x21, sp, #4, lsl #12
	mov	w26, #36
	add	x21, x21, #2272
	b	.LBB4_24
.LBB4_23:
	sub	x26, x26, x22
	add	x21, x21, x22
	cbz	x26, .LBB4_28
.LBB4_24:
	sub	x8, x25, x23
	cmp	x26, x8
	csel	x22, x26, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_53
	cmp	x1, #137
	b.hs	.LBB4_53
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #10856]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #10856]
	b.ne	.LBB4_23
	ldr	x9, [sp, #10720]
	ldr	x14, [sp, #10520]
	ldr	x10, [sp, #10728]
	ldr	x15, [sp, #10528]
	ldr	x8, [sp, #10736]
	ldr	x16, [sp, #10744]
	eor	x9, x14, x9
	ldr	x14, [sp, #10544]
	ldr	x12, [sp, #10752]
	eor	x10, x15, x10
	str	x9, [sp, #10520]
	ldr	x9, [sp, #10536]
	str	x10, [sp, #10528]
	ldr	x10, [sp, #10552]
	ldr	x13, [sp, #10760]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #10768]
	str	x8, [sp, #10536]
	ldr	x8, [sp, #10560]
	ldr	x15, [sp, #10776]
	str	x9, [sp, #10544]
	eor	x9, x10, x12
	ldr	x10, [sp, #10568]
	eor	x8, x8, x13
	ldr	x18, [sp, #10784]
	ldr	x12, [sp, #10576]
	ldr	x13, [sp, #10584]
	ldr	x14, [sp, #10792]
	ldr	x0, [sp, #10592]
	str	x8, [sp, #10560]
	eor	x8, x10, x11
	ldr	x16, [sp, #10800]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2, lsl #12
	add	x0, x0, #2328
	str	x9, [sp, #10552]
	eor	x9, x12, x15
	ldr	x13, [sp, #10808]
	str	x8, [sp, #10568]
	ldr	x8, [sp, #10608]
	ldr	x12, [sp, #10600]
	ldr	x14, [sp, #10816]
	str	x9, [sp, #10576]
	eor	x8, x8, x13
	ldr	x9, [sp, #10616]
	str	x10, [sp, #10584]
	eor	x12, x12, x16
	ldr	x10, [sp, #10824]
	str	x11, [sp, #10592]
	eor	x9, x9, x14
	ldr	x11, [sp, #10624]
	ldr	x13, [sp, #10832]
	str	x8, [sp, #10608]
	ldr	x8, [sp, #10632]
	ldr	x17, [sp, #10648]
	eor	x10, x11, x10
	str	x12, [sp, #10600]
	ldr	x11, [sp, #10840]
	eor	x8, x8, x13
	str	x9, [sp, #10616]
	ldr	x9, [sp, #10640]
	ldr	x12, [sp, #10848]
	str	x8, [sp, #10632]
	eor	x9, x9, x11
	str	x10, [sp, #10624]
	eor	x8, x17, x12
	str	x9, [sp, #10640]
	str	x8, [sp, #10648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #10856]
	b	.LBB4_23
.LBB4_28:
	add	x0, sp, #5, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #200
	add	x0, x0, #2064
	add	x1, x1, #2328
	bl	memcpy
	cmp	x23, #137
	b.hs	.LBB4_54
	add	x0, sp, #5, lsl #12
	mov	x1, x20
	mov	x2, x23
	add	x0, x0, #768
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
	str	xzr, [sp, #21248]
	bl	memcpy
	add	x9, sp, #5, lsl #12
	add	x18, sp, #5, lsl #12
	ldr	x0, [sp, #22552]
	add	x9, x9, #768
	add	x18, x18, #768
	ldrb	w8, [x9, x23]
	eor	w8, w8, #0x1
	strb	w8, [x9, x23]
	add	x23, sp, #5, lsl #12
	ldr	x8, [sp, #22544]
	ldr	x10, [sp, #21248]
	ldr	x11, [sp, #21256]
	ldr	x12, [sp, #21264]
	ldrb	w9, [x18, #135]
	ldr	x13, [sp, #21272]
	eor	x8, x8, x10
	ldr	x10, [sp, #22560]
	eor	x11, x0, x11
	ldr	x0, [sp, #22568]
	ldr	x14, [sp, #21280]
	ldr	x15, [sp, #21288]
	str	x8, [sp, #22544]
	eor	x8, x10, x12
	ldr	x10, [sp, #22576]
	ldr	x12, [sp, #22584]
	eor	w9, w9, #0x80
	str	x11, [sp, #22552]
	eor	x11, x0, x13
	ldr	x16, [sp, #21296]
	ldr	x17, [sp, #21304]
	strb	w9, [x18, #135]
	ldr	x9, [sp, #21312]
	ldr	x13, [sp, #22608]
	str	x8, [sp, #22560]
	eor	x8, x10, x14
	ldr	x10, [sp, #22592]
	str	x11, [sp, #22568]
	eor	x11, x12, x15
	ldr	x12, [sp, #22600]
	ldr	x14, [sp, #21336]
	str	x11, [sp, #22584]
	ldr	x11, [sp, #22632]
	str	x8, [sp, #22576]
	eor	x8, x10, x16
	eor	x12, x12, x17
	eor	x9, x13, x9
	ldr	x18, [sp, #21320]
	ldr	x1, [sp, #21328]
	ldr	x10, [sp, #22616]
	ldr	x13, [sp, #22624]
	str	x8, [sp, #22592]
	ldr	x8, [sp, #21344]
	str	x12, [sp, #22600]
	ldr	x12, [sp, #22640]
	eor	x11, x11, x14
	ldr	x14, [sp, #21352]
	str	x9, [sp, #22608]
	ldr	x9, [sp, #22648]
	eor	x10, x10, x18
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x10, [sp, #22616]
	ldr	x10, [sp, #21360]
	eor	x9, x9, x14
	str	x13, [sp, #22624]
	ldr	x12, [sp, #22656]
	ldr	x13, [sp, #21368]
	str	x11, [sp, #22632]
	ldr	x11, [sp, #22664]
	str	x8, [sp, #22640]
	ldr	x8, [sp, #21376]
	add	x0, sp, #5, lsl #12
	str	x9, [sp, #22648]
	ldr	x9, [sp, #22672]
	eor	x10, x12, x10
	eor	x11, x11, x13
	add	x0, x0, #2064
	add	x23, x23, #768
	eor	x8, x9, x8
	str	x10, [sp, #22656]
	str	x11, [sp, #22664]
	str	x8, [sp, #22672]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #22560]
	ldr	x9, [sp, #22552]
	add	x24, x24, #1
	ldr	x10, [sp, #22544]
	add	x13, sp, #3, lsl #12
	cmp	x24, #10
	add	x13, x13, #3776
	mov	w26, w28
	mov	x28, x27
	str	x8, [sp, #21264]
	str	x9, [sp, #21256]
	str	x10, [sp, #21248]
	str	x10, [sp, #17360]
	str	x9, [sp, #17368]
	strh	w8, [x13, #1312]
	b.ne	.LBB4_14
	mov	w8, #18
	add	x9, sp, #6, lsl #12
	ldr	x10, [sp, #17368]
	add	x9, x9, #560
	madd	x8, x28, x8, x9
	ldrh	w11, [x13, #1312]
	ldr	x9, [sp, #17360]
	add	x22, sp, #2, lsl #12
	add	x28, x28, #1
	add	x22, x22, #2328
	add	x21, sp, #5, lsl #12
	ldr	x24, [sp, #32]
	str	x9, [sp, #10520]
	cmp	x28, #28
	add	x21, x21, #2064
	str	x10, [sp, #10528]
	stp	x9, x10, [x8]
	mov	w9, #198
	add	x10, sp, #92
	strh	w11, [x8, #16]
	ldr	x8, [sp, #48]
	strh	w11, [x22, #16]
	mov	w11, #3
	b.ne	.LBB4_13
	add	x0, sp, #2, lsl #12
	stur	x8, [x21, #1]
	mov	w8, #4
	add	x0, x0, #2328
	mov	w1, wzr
	mov	w2, #344
	add	x19, sp, #2, lsl #12
	strb	wzr, [x21]
	strb	w8, [x21, #9]
	add	x19, x19, #2328
	stur	w26, [x21, #10]
	stur	xzr, [x21, #14]
	bl	memset
	add	x0, sp, #2, lsl #12
	add	x1, sp, #56
	mov	w2, #18
	add	x0, x0, #2328
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #5, lsl #12
	mov	w2, #22
	add	x0, x0, #2328
	add	x1, x1, #2064
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #6, lsl #12
	mov	w2, #504
	add	x0, x0, #2328
	add	x1, x1, #560
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #2, lsl #12
	sub	x0, x29, #40
	add	x1, x1, #2328
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x9, x8, [sp, #16]
	add	x0, sp, #2, lsl #12
	ldr	w4, [sp, #6932]
	add	x2, sp, #5, lsl #12
	add	x24, sp, #92
	add	x0, x0, #2328
	add	x1, sp, #56
	add	x2, x2, #2064
	str	w8, [x21, #16]
	mov	w8, #5544
	sub	x3, x29, #40
	add	x5, x24, x8
	str	xzr, [sp, #22544]
	str	x9, [sp, #22552]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_55
	ldur	x8, [x19, #73]
	ldur	x9, [x19, #81]
	add	x0, sp, #2, lsl #12
	ldurh	w10, [x19, #89]
	add	x2, sp, #5, lsl #12
	add	x3, sp, #5, lsl #12
	str	x8, [sp, #21248]
	mov	w8, #9444
	add	x0, x0, #2328
	add	x1, sp, #56
	add	x2, x2, #2064
	add	x3, x3, #768
	add	x4, x24, x8
	mov	w5, #8
	str	x9, [sp, #21256]
	strh	w10, [x23, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #10520]
	ldr	x9, [sp, #10528]
	add	x0, sp, #2, lsl #12
	ldr	x11, [sp, #8]
	ldrh	w10, [x22, #16]
	add	x2, sp, #5, lsl #12
	stp	x8, x9, [x29, #-40]
	ldr	w4, [sp, #8232]
	mov	w9, #1
	lsr	x8, x11, #16
	strh	w10, [x21, #3112]
	ubfx	w10, w11, #8, #8
	add	x0, x0, #2328
	add	x1, sp, #56
	add	x2, x2, #2064
	str	x8, [sp, #22552]
	mov	w8, #6844
	sub	x3, x29, #40
	add	x5, x24, x8
	str	x9, [sp, #22544]
	str	w10, [x21, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_55
	ldur	x8, [x19, #73]
	ldur	x9, [x19, #81]
	add	x20, sp, #92
	ldurh	w10, [x19, #89]
	add	x0, sp, #2, lsl #12
	add	x2, sp, #5, lsl #12
	str	x8, [sp, #21248]
	mov	w8, #9588
	add	x3, sp, #5, lsl #12
	add	x0, x0, #2328
	add	x1, sp, #56
	add	x2, x2, #2064
	add	x3, x3, #768
	add	x4, x20, x8
	mov	w5, #8
	str	x9, [sp, #21256]
	strh	w10, [x23, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #10520]
	ldr	x9, [sp, #10528]
	add	x0, sp, #2, lsl #12
	ldrh	w10, [x22, #16]
	ldr	w4, [sp, #9532]
	add	x2, sp, #5, lsl #12
	stp	x8, x9, [x29, #-40]
	ldr	x9, [sp]
	mov	w8, #2
	str	x8, [sp, #22544]
	mov	w8, #8144
	add	x0, x0, #2328
	ubfx	w9, w9, #16, #10
	add	x1, sp, #56
	add	x2, x2, #2064
	sub	x3, x29, #40
	add	x5, x24, x8
	strh	w10, [x21, #3112]
	str	xzr, [sp, #22552]
	str	w9, [x21, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_55
	ldur	x8, [x19, #73]
	ldur	x9, [x19, #81]
	add	x0, sp, #2, lsl #12
	ldurh	w10, [x19, #89]
	add	x2, sp, #5, lsl #12
	add	x3, sp, #5, lsl #12
	str	x8, [sp, #21248]
	mov	w8, #9732
	add	x0, x0, #2328
	add	x1, sp, #56
	add	x2, x2, #2064
	add	x3, x3, #768
	add	x4, x20, x8
	mov	w5, #10
	str	x9, [sp, #21256]
	strh	w10, [x23, #16]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #10520]
	ldr	x9, [sp, #10528]
	ldrb	w10, [sp, #74]
	ldrh	w11, [x22, #16]
	stp	x8, x9, [x29, #-40]
	ldrb	w8, [x21, #3096]
	strh	w11, [x21, #3112]
	cmp	w8, w10
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x21, #3097]
	ldrb	w9, [sp, #75]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x21, #3098]
	ldrb	w9, [sp, #76]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x21, #3099]
	ldrb	w9, [sp, #77]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x21, #3100]
	ldrb	w9, [sp, #78]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x21, #3101]
	ldrb	w9, [sp, #79]
	add	x10, sp, #5, lsl #12
	add	x10, x10, #2064
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3102]
	ldrb	w9, [sp, #80]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3103]
	ldrb	w9, [sp, #81]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3104]
	ldrb	w9, [sp, #82]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3105]
	ldrb	w9, [sp, #83]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3106]
	ldrb	w9, [sp, #84]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3107]
	ldrb	w9, [sp, #85]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3108]
	ldrb	w9, [sp, #86]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3109]
	ldrb	w9, [sp, #87]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3110]
	ldrb	w9, [sp, #88]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3111]
	ldrb	w9, [sp, #89]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3112]
	ldrb	w9, [sp, #90]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	ldrb	w8, [x10, #3113]
	ldrb	w9, [sp, #91]
	cmp	w8, w9
	b.ne	.LBB4_55
	//APP
	//NO_APP
	mov	w0, #1
	b	.LBB4_56
.LBB4_53:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	mov	x0, x23
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_54:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.16
	mov	x0, xzr
	mov	x1, x23
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_55:
	mov	x0, xzr
.LBB4_56:
	add	sp, sp, #6, lsl #12
	add	sp, sp, #1104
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
	sub	sp, sp, #2912
	add	x25, sp, #56
	ldr	xzr, [sp]
	mov	x19, x0
	add	x0, x25, #4
	mov	w1, wzr
	mov	w2, #1890
	mov	w23, #1890
	bl	memset
	ldr	x9, [x19, #1064]
	ldr	x8, [x19, #1072]
	add	x24, x19, #1112
	ldr	x10, [x19, #1056]
	ldr	x20, [x19, #1024]
	mov	w26, #8
	stp	x8, x9, [sp, #40]
	ldr	x9, [x19, #1088]
	ldr	x21, [x19, #1032]
	ldr	x28, [x19, #1040]
	ldr	x27, [x19, #1048]
	ldr	x11, [x19, #1080]
	ldr	x8, [x19, #1104]
	stp	x10, x9, [sp, #8]
	ldr	x9, [x19, #1096]
	mov	w19, #4
	stp	x9, x11, [sp, #24]
	str	w8, [sp, #56]
.LBB5_1:
	ldr	x8, [x24], #8
	subs	x22, x23, #8
	csel	x2, x23, x26, lo
	add	x0, x25, x19
	add	x1, sp, #1992
	str	x8, [sp, #1992]
	bl	memcpy
	cmn	x22, #6
	add	x19, x19, #8
	mov	x23, x22
	b.ne	.LBB5_1
	lsr	x8, x28, #48
	lsr	x9, x28, #16
	add	x10, sp, #1715
	str	x20, [sp, #1952]
	ldr	w20, [sp, #56]
	strh	w8, [sp, #1974]
	add	x8, sp, #56
	stur	w9, [x10, #255]
	add	x11, x8, #22
	add	x10, sp, #1, lsl #12
	ldr	x8, [sp, #8]
	str	x21, [sp, #1960]
	add	x21, sp, #1952
	mov	w9, #22
	add	x10, x10, #1160
	strh	w28, [sp, #1968]
	str	x27, [sp, #1976]
	str	w8, [sp, #1984]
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
	add	x19, sp, #3888
	ldrh	w11, [x11, #16]
	add	x1, sp, #1, lsl #12
	mov	w2, #1296
	add	x1, x1, #1160
	str	w20, [sp, #3864]
	str	x9, [sp, #3888]
	ldur	x9, [x8, #36]
	str	x10, [sp, #3896]
	ldur	x10, [x8, #44]
	stur	x9, [x19, #18]
	ldrh	w9, [x8, #52]
	stur	x10, [x19, #26]
	ldrh	w10, [x8, #70]
	strh	w9, [sp, #3922]
	ldur	x9, [x8, #62]
	strh	w10, [sp, #3940]
	ldur	x10, [x8, #54]
	stur	x9, [x19, #44]
	ldrh	w9, [x8, #88]
	stur	x10, [x19, #36]
	strh	w9, [sp, #3958]
	ldp	x9, x10, [x8, #72]
	strh	w11, [sp, #3904]
	ldur	x11, [x8, #108]
	stur	x10, [x19, #62]
	ldrh	w10, [x8, #106]
	stur	x9, [x19, #54]
	ldur	x9, [x8, #98]
	strh	w10, [sp, #3976]
	ldur	x10, [x8, #90]
	str	x9, [sp, #3968]
	ldur	x9, [x8, #116]
	str	x10, [sp, #3960]
	ldrh	w10, [x8, #124]
	stur	x11, [x19, #90]
	ldur	x11, [x8, #126]
	strh	w10, [sp, #3994]
	ldur	x10, [x8, #134]
	stur	x9, [x19, #98]
	ldrh	w9, [x8, #142]
	stur	x10, [x19, #116]
	stur	x11, [x19, #108]
	ldp	x11, x10, [x8, #144]
	strh	w9, [sp, #4012]
	ldrh	w9, [x8, #160]
	stur	x10, [x19, #134]
	ldur	x10, [x8, #170]
	stur	x11, [x19, #126]
	ldur	x11, [x8, #162]
	strh	w9, [sp, #4030]
	ldrh	w9, [x8, #178]
	str	x10, [sp, #4040]
	ldur	x10, [x8, #188]
	str	x11, [sp, #4032]
	ldur	x11, [x8, #180]
	strh	w9, [sp, #4048]
	ldrh	w9, [x8, #196]
	stur	x10, [x19, #170]
	ldur	x10, [x8, #206]
	stur	x11, [x19, #162]
	ldur	x11, [x8, #198]
	strh	w9, [sp, #4066]
	ldrh	w9, [x8, #214]
	stur	x10, [x19, #188]
	stur	x11, [x19, #180]
	ldp	x11, x10, [x8, #216]
	strh	w9, [sp, #4084]
	ldrh	w9, [x8, #232]
	strh	w9, [sp, #4102]
	ldrh	w9, [x8, #250]
	stur	x10, [x19, #206]
	ldur	x10, [x8, #234]
	stur	x11, [x19, #198]
	ldur	x11, [x8, #242]
	strh	w9, [sp, #4120]
	ldr	x12, [x8, #252]!
	ldrh	w9, [x8, #16]
	str	x10, [sp, #4104]
	ldr	x10, [x8, #8]
	stur	x12, [x19, #234]
	ldrh	w12, [x8, #34]
	ldur	x13, [x8, #18]
	strh	w9, [sp, #4138]
	add	x9, sp, #3888
	ldrh	w14, [x8, #250]
	stur	x10, [x19, #242]
	ldur	x10, [x8, #26]
	str	x11, [sp, #4112]
	add	x11, x9, #252
	str	x10, [x11, #8]
	ldur	x10, [x8, #44]
	add	x11, x9, #270
	strh	w12, [sp, #4156]
	ldur	x12, [x8, #36]
	stur	x13, [x19, #252]
	ldrh	w13, [x8, #52]
	stp	x12, x10, [x11]
	ldrh	w10, [x8, #70]
	ldur	x11, [x8, #62]
	ldur	x12, [x8, #54]
	strh	w13, [sp, #4174]
	add	x13, x9, #306
	strh	w10, [sp, #4192]
	str	x11, [sp, #4184]
	ldp	x11, x10, [x8, #72]
	str	x12, [sp, #4176]
	ldrh	w12, [x8, #88]
	strh	w14, [sp, #4372]
	ldrh	w14, [x8, #304]
	stp	x11, x10, [x13]
	ldur	x10, [x8, #98]
	add	x11, x9, #324
	strh	w12, [sp, #4210]
	ldur	x12, [x8, #90]
	ldrh	w13, [x8, #106]
	strh	w14, [sp, #4426]
	ldrh	w14, [x8, #322]
	stp	x12, x10, [x11]
	ldur	x10, [x8, #116]
	ldur	x12, [x8, #108]
	add	x11, x9, #342
	strh	w13, [sp, #4228]
	ldrh	w13, [x8, #124]
	stp	x12, x10, [x11]
	ldrh	w10, [x8, #142]
	ldur	x11, [x8, #134]
	ldur	x12, [x8, #126]
	strh	w13, [sp, #4246]
	add	x13, x9, #378
	strh	w10, [sp, #4264]
	str	x11, [sp, #4256]
	ldp	x11, x10, [x8, #144]
	str	x12, [sp, #4248]
	ldrh	w12, [x8, #160]
	strh	w14, [sp, #4444]
	stp	x11, x10, [x13]
	ldur	x10, [x8, #170]
	add	x11, x9, #396
	strh	w12, [sp, #4282]
	ldur	x12, [x8, #162]
	ldrh	w13, [x8, #178]
	stp	x12, x10, [x11]
	ldur	x10, [x8, #188]
	ldur	x12, [x8, #180]
	add	x11, x9, #414
	strh	w13, [sp, #4300]
	ldrh	w13, [x8, #196]
	stp	x12, x10, [x11]
	ldrh	w10, [x8, #214]
	ldur	x11, [x8, #206]
	ldur	x12, [x8, #198]
	strh	w13, [sp, #4318]
	add	x13, x9, #450
	strh	w10, [sp, #4336]
	str	x11, [sp, #4328]
	ldp	x11, x10, [x8, #216]
	str	x12, [sp, #4320]
	ldrh	w12, [x8, #232]
	stp	x11, x10, [x13]
	ldur	x10, [x8, #242]
	add	x11, x9, #468
	strh	w12, [sp, #4354]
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
	strh	w13, [sp, #4390]
	strh	w11, [sp, #4408]
	add	x13, x9, #522
	str	x12, [sp, #4400]
	ldp	x12, x11, [x8, #288]
	str	x10, [sp, #4392]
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
	add	x9, sp, #1992
	ldur	x11, [x25, #4]
	strh	w8, [sp, #4462]
	ldur	x8, [x25, #12]
	add	x10, x9, #1876
	add	x0, x9, #576
	add	x22, x9, #576
	strh	w12, [sp, #3884]
	stp	x11, x8, [x10]
	bl	memcpy
	add	x0, sp, #1992
	add	x1, sp, #3888
	mov	w2, #576
	bl	memcpy
	ldur	x8, [x25, #4]
	ldur	x9, [x25, #12]
	add	x28, sp, #1, lsl #12
	ldurh	w10, [x25, #20]
	add	x28, x28, #1088
	add	x0, sp, #1, lsl #12
	str	x8, [sp, #3888]
	ldur	x8, [x21, #18]
	add	x1, sp, #1, lsl #12
	str	x9, [sp, #3896]
	ldur	x9, [x21, #26]
	add	x0, x0, #2568
	stur	x8, [x19, #18]
	ldurh	w8, [x21, #34]
	add	x1, x1, #1160
	stur	x9, [x19, #26]
	ldrh	w9, [sp, #1968]
	mov	w2, #122
	strh	w8, [sp, #3922]
	ldr	x8, [sp, #1960]
	strh	w9, [sp, #3940]
	ldr	x9, [sp, #1952]
	stur	x8, [x19, #44]
	mov	w8, #12628
	strh	w10, [sp, #3904]
	adrp	x10, .Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	add	x10, x10, :lo12:.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	movk	w8, #14132, lsl #16
	stur	x9, [x19, #36]
	stur	w8, [x19, #78]
	ldp	x8, x9, [x10, #8]
	ldr	x10, [x10]
	stur	x8, [x19, #62]
	ldr	x8, [sp, #3912]
	stur	x10, [x19, #54]
	ldr	x10, [sp, #3888]
	str	x8, [sp, #5280]
	ldr	x8, [sp, #3896]
	stur	x9, [x19, #70]
	ldr	x9, [sp, #3904]
	str	x8, [sp, #5264]
	ldr	x8, [sp, #3944]
	str	x9, [sp, #5272]
	ldr	x9, [sp, #3936]
	str	x8, [sp, #5312]
	ldr	x8, [sp, #3928]
	str	x9, [sp, #5304]
	ldrh	w9, [sp, #3968]
	str	x8, [sp, #5296]
	ldr	x8, [sp, #3960]
	strh	w9, [sp, #5336]
	str	x8, [sp, #5328]
	ldp	x8, x9, [sp, #40]
	str	x10, [sp, #5256]
	ldr	x10, [sp, #3920]
	stur	x9, [x28, #154]
	stur	x8, [x28, #162]
	ldp	x9, x8, [sp, #24]
	str	x10, [sp, #5288]
	ldr	x10, [sp, #3952]
	stur	x8, [x28, #170]
	ldr	x8, [sp, #16]
	str	x10, [sp, #5320]
	stur	x8, [x28, #178]
	rev	w8, w20
	stur	w9, [x28, #186]
	str	w8, [sp, #48]
	stur	w8, [x28, #190]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	ldr	x8, [sp, #6664]
	ldr	x9, [sp, #6672]
	add	x23, sp, #1, lsl #12
	ldrh	w10, [sp, #6680]
	add	x23, x23, #2544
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
	b.ne	.LBB5_49
	add	x8, sp, #1, lsl #12
	add	x9, sp, #1, lsl #12
	mov	w10, #72
	add	x8, x8, #1088
	add	x9, x9, #2568
	str	x20, [sp, #40]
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
	add	x8, sp, #3888
	add	x10, sp, #1, lsl #12
	mov	x27, xzr
	add	x10, x10, #1088
	mov	w12, #18
	add	x19, x8, #200
	mov	w24, #136
	str	x22, [sp, #8]
	b	.LBB5_9
.LBB5_8:
	add	x8, sp, #1, lsl #12
	mov	w12, #18
	ldr	x9, [sp, #6584]
	add	x8, x8, #1160
	ldr	x10, [sp, #6592]
	ldrh	w11, [sp, #6600]
	madd	x8, x27, x12, x8
	add	x27, x27, #1
	ldr	x22, [sp, #8]
	str	x10, [sp, #3896]
	cmp	x27, #72
	str	x9, [sp, #3888]
	strh	w11, [sp, #3904]
	stp	x9, x10, [x8]
	add	x10, sp, #1, lsl #12
	add	x10, x10, #1088
	strh	w11, [x8, #16]
	b.eq	.LBB5_28
.LBB5_9:
	madd	x8, x27, x12, x22
	ldrb	w25, [x10, x27]
	cmp	x25, #2
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	strh	w8, [sp, #6600]
	str	x9, [sp, #6584]
	str	x10, [sp, #6592]
	b.hi	.LBB5_8
	rev	w26, w27
.LBB5_11:
	ldr	x8, [sp, #6584]
	ldr	x9, [sp, #6592]
	add	x0, sp, #3888
	ldrh	w10, [sp, #6600]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [sp, #6608]
	ldr	w8, [sp, #48]
	str	x9, [sp, #6616]
	stur	w8, [x23, #10]
	rev	w8, w25
	strh	w10, [sp, #6624]
	str	x25, [sp, #6632]
	strb	wzr, [x28, #1456]
	stur	xzr, [x23, #1]
	strb	wzr, [x23, #9]
	stur	w26, [x23, #14]
	stur	w8, [x23, #18]
	bl	memset
	ldr	x10, [sp, #4224]
	ldur	x8, [x21, #18]
	ldur	x9, [x21, #26]
	ldurh	w11, [x21, #34]
	add	x22, x10, #18
	stp	x8, x9, [x19]
	cmp	x22, #136
	strh	w11, [x19, #16]
	str	x22, [sp, #4224]
	b.ne	.LBB5_13
	ldr	x9, [sp, #4088]
	ldr	x14, [sp, #3888]
	ldr	x10, [sp, #4096]
	ldr	x15, [sp, #3896]
	ldr	x8, [sp, #4104]
	ldr	x16, [sp, #4112]
	eor	x9, x14, x9
	ldr	x14, [sp, #3912]
	ldr	x12, [sp, #4120]
	eor	x10, x15, x10
	str	x9, [sp, #3888]
	ldr	x9, [sp, #3904]
	str	x10, [sp, #3896]
	ldr	x10, [sp, #3920]
	ldr	x13, [sp, #4128]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #4136]
	str	x8, [sp, #3904]
	ldr	x8, [sp, #3928]
	ldr	x15, [sp, #4144]
	str	x9, [sp, #3912]
	eor	x9, x10, x12
	ldr	x10, [sp, #3936]
	eor	x8, x8, x13
	ldr	x18, [sp, #4152]
	ldr	x12, [sp, #3944]
	ldr	x13, [sp, #3952]
	ldr	x14, [sp, #4160]
	ldr	x0, [sp, #3960]
	str	x8, [sp, #3928]
	eor	x8, x10, x11
	ldr	x16, [sp, #4168]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #3888
	str	x9, [sp, #3920]
	eor	x9, x12, x15
	ldr	x13, [sp, #4176]
	str	x8, [sp, #3936]
	ldr	x8, [sp, #3976]
	ldr	x12, [sp, #3968]
	ldr	x14, [sp, #4184]
	str	x9, [sp, #3944]
	ldr	x9, [sp, #3984]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #3952]
	eor	x9, x9, x14
	ldr	x10, [sp, #4192]
	str	x11, [sp, #3960]
	ldr	x11, [sp, #3992]
	ldr	x13, [sp, #4200]
	str	x8, [sp, #3976]
	ldr	x8, [sp, #4000]
	ldr	x17, [sp, #4016]
	str	x12, [sp, #3968]
	eor	x10, x11, x10
	ldr	x11, [sp, #4208]
	str	x9, [sp, #3984]
	eor	x8, x8, x13
	ldr	x9, [sp, #4008]
	ldr	x12, [sp, #4216]
	str	x8, [sp, #4000]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #3992]
	str	x9, [sp, #4008]
	str	x8, [sp, #4016]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #4224]
.LBB5_13:
	add	x20, sp, #1, lsl #12
	add	x25, x25, #1
	mov	w28, #22
	add	x20, x20, #2544
	b	.LBB5_15
.LBB5_14:
	sub	x28, x28, x21
	add	x20, x20, x21
	cbz	x28, .LBB5_19
.LBB5_15:
	sub	x8, x24, x22
	cmp	x28, x8
	csel	x21, x28, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB5_27
	cmp	x1, #137
	b.hs	.LBB5_27
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #4224]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #4224]
	b.ne	.LBB5_14
	ldr	x9, [sp, #4088]
	ldr	x14, [sp, #3888]
	ldr	x10, [sp, #4096]
	ldr	x15, [sp, #3896]
	ldr	x8, [sp, #4104]
	ldr	x16, [sp, #4112]
	eor	x9, x14, x9
	ldr	x14, [sp, #3912]
	ldr	x12, [sp, #4120]
	eor	x10, x15, x10
	str	x9, [sp, #3888]
	ldr	x9, [sp, #3904]
	str	x10, [sp, #3896]
	ldr	x10, [sp, #3920]
	ldr	x13, [sp, #4128]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #4136]
	str	x8, [sp, #3904]
	ldr	x8, [sp, #3928]
	ldr	x15, [sp, #4144]
	str	x9, [sp, #3912]
	eor	x9, x10, x12
	ldr	x10, [sp, #3936]
	eor	x8, x8, x13
	ldr	x18, [sp, #4152]
	ldr	x12, [sp, #3944]
	ldr	x13, [sp, #3952]
	ldr	x14, [sp, #4160]
	ldr	x0, [sp, #3960]
	str	x8, [sp, #3928]
	eor	x8, x10, x11
	ldr	x16, [sp, #4168]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #3888
	str	x9, [sp, #3920]
	eor	x9, x12, x15
	ldr	x13, [sp, #4176]
	str	x8, [sp, #3936]
	ldr	x8, [sp, #3976]
	ldr	x12, [sp, #3968]
	ldr	x14, [sp, #4184]
	str	x9, [sp, #3944]
	ldr	x9, [sp, #3984]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #3952]
	eor	x9, x9, x14
	ldr	x10, [sp, #4192]
	str	x11, [sp, #3960]
	ldr	x11, [sp, #3992]
	ldr	x13, [sp, #4200]
	str	x8, [sp, #3976]
	ldr	x8, [sp, #4000]
	ldr	x17, [sp, #4016]
	str	x12, [sp, #3968]
	eor	x10, x11, x10
	ldr	x11, [sp, #4208]
	str	x9, [sp, #3984]
	eor	x8, x8, x13
	ldr	x9, [sp, #4008]
	ldr	x12, [sp, #4216]
	str	x8, [sp, #4000]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #3992]
	str	x9, [sp, #4008]
	str	x8, [sp, #4016]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #4224]
	b	.LBB5_14
.LBB5_19:
	add	x20, sp, #1, lsl #12
	mov	w28, #18
	add	x20, x20, #2512
	b	.LBB5_21
.LBB5_20:
	sub	x28, x28, x21
	add	x20, x20, x21
	cbz	x28, .LBB5_25
.LBB5_21:
	sub	x8, x24, x22
	cmp	x28, x8
	csel	x21, x28, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB5_27
	cmp	x1, #137
	b.hs	.LBB5_27
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #4224]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #4224]
	b.ne	.LBB5_20
	ldr	x9, [sp, #4088]
	ldr	x14, [sp, #3888]
	ldr	x10, [sp, #4096]
	ldr	x15, [sp, #3896]
	ldr	x8, [sp, #4104]
	ldr	x16, [sp, #4112]
	eor	x9, x14, x9
	ldr	x14, [sp, #3912]
	ldr	x12, [sp, #4120]
	eor	x10, x15, x10
	str	x9, [sp, #3888]
	ldr	x9, [sp, #3904]
	str	x10, [sp, #3896]
	ldr	x10, [sp, #3920]
	ldr	x13, [sp, #4128]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #4136]
	str	x8, [sp, #3904]
	ldr	x8, [sp, #3928]
	ldr	x15, [sp, #4144]
	str	x9, [sp, #3912]
	eor	x9, x10, x12
	ldr	x10, [sp, #3936]
	eor	x8, x8, x13
	ldr	x18, [sp, #4152]
	ldr	x12, [sp, #3944]
	ldr	x13, [sp, #3952]
	ldr	x14, [sp, #4160]
	ldr	x0, [sp, #3960]
	str	x8, [sp, #3928]
	eor	x8, x10, x11
	ldr	x16, [sp, #4168]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #3888
	str	x9, [sp, #3920]
	eor	x9, x12, x15
	ldr	x13, [sp, #4176]
	str	x8, [sp, #3936]
	ldr	x8, [sp, #3976]
	ldr	x12, [sp, #3968]
	ldr	x14, [sp, #4184]
	str	x9, [sp, #3944]
	ldr	x9, [sp, #3984]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #3952]
	eor	x9, x9, x14
	ldr	x10, [sp, #4192]
	str	x11, [sp, #3960]
	ldr	x11, [sp, #3992]
	ldr	x13, [sp, #4200]
	str	x8, [sp, #3976]
	ldr	x8, [sp, #4000]
	ldr	x17, [sp, #4016]
	str	x12, [sp, #3968]
	eor	x10, x11, x10
	ldr	x11, [sp, #4208]
	str	x9, [sp, #3984]
	eor	x8, x8, x13
	ldr	x9, [sp, #4008]
	ldr	x12, [sp, #4216]
	str	x8, [sp, #4000]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #3992]
	str	x9, [sp, #4008]
	str	x8, [sp, #4016]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #4224]
	b	.LBB5_20
.LBB5_25:
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3888
	mov	w2, #200
	add	x0, x0, #2568
	bl	memcpy
	cmp	x22, #137
	b.hs	.LBB5_51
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
	ldr	x0, [sp, #6672]
	ldrb	w8, [x9, x22]
	eor	w8, w8, #0x1
	strb	w8, [x9, x22]
	ldp	x10, x11, [x29, #-144]
	ldr	x8, [sp, #6664]
	ldp	x12, x13, [x29, #-128]
	ldrb	w9, [x23, #359]
	ldp	x14, x15, [x29, #-112]
	ldur	x1, [x29, #-64]
	eor	x8, x8, x10
	ldr	x10, [sp, #6680]
	eor	x11, x0, x11
	str	x8, [sp, #6664]
	ldp	x16, x17, [x29, #-96]
	eor	x8, x10, x12
	ldr	x10, [sp, #6696]
	ldr	x0, [sp, #6688]
	str	x8, [sp, #6680]
	eor	w9, w9, #0x80
	ldr	x12, [sp, #6704]
	eor	x8, x10, x14
	ldr	x10, [sp, #6712]
	strb	w9, [x23, #359]
	ldp	x9, x18, [x29, #-80]
	str	x11, [sp, #6672]
	eor	x11, x0, x13
	str	x8, [sp, #6696]
	eor	x8, x10, x16
	str	x11, [sp, #6688]
	eor	x11, x12, x15
	ldr	x12, [sp, #6720]
	ldr	x10, [sp, #6736]
	str	x8, [sp, #6712]
	ldr	x13, [sp, #6728]
	ldp	x14, x8, [x29, #-56]
	str	x11, [sp, #6704]
	ldr	x11, [sp, #6752]
	eor	x12, x12, x17
	eor	x10, x10, x18
	eor	x9, x13, x9
	ldr	x13, [sp, #6744]
	str	x12, [sp, #6720]
	ldr	x12, [sp, #6760]
	eor	x11, x11, x14
	str	x10, [sp, #6736]
	ldp	x14, x10, [x29, #-40]
	str	x9, [sp, #6728]
	ldr	x9, [sp, #6768]
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x13, [sp, #6744]
	ldr	x12, [sp, #6776]
	add	x0, sp, #1, lsl #12
	eor	x9, x9, x14
	str	x8, [sp, #6760]
	add	x0, x0, #2568
	ldp	x13, x8, [x29, #-24]
	str	x11, [sp, #6752]
	ldr	x11, [sp, #6784]
	str	x9, [sp, #6768]
	ldr	x9, [sp, #6792]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	str	x10, [sp, #6776]
	str	x11, [sp, #6784]
	str	x8, [sp, #6792]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #6680]
	ldr	x9, [sp, #6672]
	add	x28, sp, #1, lsl #12
	ldr	x10, [sp, #6664]
	cmp	x25, #3
	add	x28, x28, #1088
	stp	x9, x8, [x29, #-136]
	and	x8, x8, #0xffff
	add	x21, sp, #1952
	str	x10, [sp, #6584]
	str	x9, [sp, #6592]
	strh	w8, [sp, #6600]
	b.ne	.LBB5_11
	b	.LBB5_8
.LBB5_27:
	adrp	x2, .Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	add	x2, x2, :lo12:.Lanon.2190dccf4214dd3e3ff43c087598e7f1.15
	mov	x0, x22
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB5_28:
	add	x1, sp, #1, lsl #12
	add	x0, sp, #3888
	mov	w2, #1296
	add	x1, x1, #1160
	add	x19, sp, #3888
	bl	memcpy
	mov	w8, #1
	add	x0, sp, #1, lsl #12
	mov	w1, wzr
	strb	w8, [x23, #33]
	ldr	w8, [sp, #48]
	add	x0, x0, #1160
	mov	w2, #344
	strb	wzr, [x23, #24]
	stur	xzr, [x23, #25]
	stur	w8, [x23, #34]
	stur	xzr, [x23, #38]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, x21, #18
	mov	w2, #18
	add	x0, x0, #1160
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #1160
	add	x1, x1, #2568
	add	x21, sp, #1, lsl #12
	add	x27, sp, #1952
	add	x21, x21, #2568
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3888
	mov	w2, #1296
	add	x0, x0, #1160
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #2456
	add	x1, x1, #1160
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w6, [x28, #1368]
	ldrb	w5, [x28, #1369]
	mov	x22, xzr
	ldrb	w4, [x28, #1370]
	ldrb	w3, [x28, #1371]
	add	x24, sp, #1992
	ldrb	w2, [x28, #1372]
	ldrb	w1, [x28, #1373]
	mov	w25, #2
	ldrb	w0, [x28, #1374]
	ldrb	w18, [x28, #1375]
	add	x26, sp, #3888
	ldrb	w17, [x28, #1376]
	ldrb	w16, [x28, #1377]
	ldrb	w15, [x28, #1378]
	ldrb	w14, [x28, #1379]
	ldrb	w13, [x28, #1380]
	ldrb	w10, [x28, #1381]
	ldrb	w9, [x28, #1382]
	ldrb	w12, [x28, #1383]
	ldrb	w11, [x28, #1384]
	ldrb	w8, [x28, #1385]
	ldr	x20, [sp, #40]
.LBB5_29:
	strb	w13, [sp, #3900]
	mov	w13, #1
	lsl	x13, x13, x22
	strb	w6, [sp, #3888]
	strb	w5, [sp, #3889]
	tst	x13, x20
	strb	w4, [sp, #3890]
	strb	w3, [sp, #3891]
	strb	w2, [sp, #3892]
	mov	w2, #344
	strb	w1, [sp, #3893]
	mov	w1, wzr
	strb	w0, [sp, #3894]
	add	x0, sp, #1, lsl #12
	strb	w18, [sp, #3895]
	add	x0, x0, #1160
	strb	w17, [sp, #3896]
	strb	w16, [sp, #3897]
	strb	w15, [sp, #3898]
	strb	w14, [sp, #3899]
	strb	w10, [sp, #3901]
	strb	w9, [sp, #3902]
	csel	x9, x19, x24, eq
	strb	w12, [sp, #3903]
	strb	w11, [sp, #3904]
	csel	x11, x24, x19, eq
	strb	w8, [sp, #3905]
	ldp	x10, x8, [x9]
	ldrh	w9, [x9, #16]
	strb	wzr, [x26, #1296]
	stur	xzr, [x28, #1]
	str	x8, [sp, #6672]
	strh	w9, [sp, #6680]
	ldp	x8, x9, [x11]
	str	x10, [sp, #6664]
	strb	w25, [x28, #9]
	stur	x8, [x21, #18]
	ldrh	w8, [x11, #16]
	stur	x9, [x21, #26]
	sturh	w8, [x21, #34]
	lsr	x8, x20, x22
	add	x22, x22, #1
	rev	w9, w22
	stur	wzr, [x28, #10]
	lsr	x8, x8, #1
	stur	w9, [x28, #14]
	rev	w8, w8
	stur	w8, [x28, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, x27, #18
	mov	w2, #18
	add	x0, x0, #1160
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #1160
	add	x1, x1, #1088
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #36
	add	x0, x0, #1160
	add	x1, x1, #2568
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #1, lsl #12
	sub	x0, x29, #144
	add	x1, x1, #1160
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w6, [x23, #224]
	ldrb	w5, [x23, #225]
	cmp	x22, #32
	ldrb	w4, [x23, #226]
	ldrb	w3, [x23, #227]
	add	x24, x24, #18
	ldrb	w2, [x23, #228]
	ldrb	w1, [x23, #229]
	ldrb	w0, [x23, #230]
	ldrb	w18, [x23, #231]
	ldrb	w17, [x23, #232]
	ldrb	w16, [x23, #233]
	ldrb	w15, [x23, #234]
	ldrb	w14, [x23, #235]
	ldrb	w13, [x23, #236]
	ldrb	w10, [x23, #237]
	ldrb	w9, [x23, #238]
	ldrb	w12, [x23, #239]
	ldrb	w11, [x23, #240]
	ldrb	w8, [x23, #241]
	b.ne	.LBB5_29
	ldrb	w7, [sp, #1952]
	cmp	w6, w7
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w6, [sp, #1953]
	cmp	w5, w6
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w5, [sp, #1954]
	cmp	w4, w5
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w4, [sp, #1955]
	cmp	w3, w4
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w3, [sp, #1956]
	cmp	w2, w3
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w2, [sp, #1957]
	cmp	w1, w2
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w1, [sp, #1958]
	cmp	w0, w1
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w0, [sp, #1959]
	cmp	w18, w0
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w18, [sp, #1960]
	cmp	w17, w18
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w17, [sp, #1961]
	cmp	w16, w17
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w16, [sp, #1962]
	cmp	w15, w16
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w15, [sp, #1963]
	cmp	w14, w15
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w14, [sp, #1964]
	cmp	w13, w14
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w13, [sp, #1965]
	cmp	w10, w13
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w10, [sp, #1966]
	cmp	w9, w10
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w9, [sp, #1967]
	cmp	w12, w9
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w9, [sp, #1968]
	cmp	w11, w9
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w9, [sp, #1969]
	cmp	w8, w9
	b.ne	.LBB5_49
	mov	w0, #1
	//APP
	//NO_APP
	b	.LBB5_50
.LBB5_49:
	mov	x0, xzr
.LBB5_50:
	add	sp, sp, #1, lsl #12
	add	sp, sp, #2912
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
.LBB5_51:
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
	sub	sp, sp, #3552
	ldr	xzr, [sp]
	ldp	x8, x9, [x1]
	add	x21, sp, #1800
	ldrh	w10, [x1, #16]
	mov	x20, x1
	ldrb	w11, [x2]
	stp	x0, x5, [sp, #384]
	add	x0, sp, #504
	str	x8, [sp, #1800]
	ldr	x8, [x2, #8]
	add	x1, sp, #1800
	str	x9, [sp, #1808]
	ldr	w9, [x2, #16]
	add	x22, sp, #504
	rev	x8, x8
	str	x2, [sp, #424]
	mov	w2, #62
	str	x8, [sp, #16]
	rev	w9, w9
	stur	x8, [x21, #19]
	mov	w8, #7
	strb	w8, [sp, #1827]
	str	w9, [sp, #12]
	str	w9, [sp, #1828]
	ldp	x8, x9, [x3]
	strh	w10, [sp, #1816]
	str	w11, [sp, #28]
	str	x8, [sp, #1840]
	ldrh	w8, [x3, #16]
	str	x9, [sp, #1848]
	rev	w9, w4
	strb	w11, [sp, #1818]
	str	xzr, [sp, #1832]
	strh	w8, [sp, #1856]
	stur	w9, [x21, #58]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	mov	x8, xzr
.LBB12_1:
	ldrb	w9, [x22], #1
	add	x11, x21, x8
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
	ldrb	w8, [sp, #1800]
	ldrb	w9, [sp, #1801]
	ldrb	w10, [sp, #1802]
	ldrb	w11, [sp, #1803]
	ldrb	w12, [sp, #1804]
	ldrb	w13, [sp, #1805]
	stp	x9, x8, [sp, #408]
	add	x8, x8, x9
	ldrb	w14, [sp, #1809]
	add	x9, x10, x11
	stp	x12, x11, [sp, #368]
	ldrb	w11, [sp, #1806]
	add	x8, x8, x9
	str	x10, [sp, #400]
	add	x10, x12, x13
	str	x13, [sp, #360]
	add	x9, x10, x11
	ldrb	w12, [sp, #1807]
	ldrb	w13, [sp, #1808]
	add	x8, x8, x9
	ldrb	w10, [sp, #1810]
	stp	x12, x11, [sp, #344]
	ldrb	w11, [sp, #1811]
	ldrb	w15, [sp, #1812]
	add	x9, x12, x13
	stp	x14, x13, [sp, #328]
	ldrb	w17, [sp, #1817]
	add	x9, x9, x14
	ldrb	w14, [sp, #1816]
	ldrb	w16, [sp, #1813]
	add	x9, x9, x10
	ldrb	w18, [sp, #1818]
	ldrb	w12, [sp, #1814]
	add	x8, x8, x9
	stp	x11, x10, [sp, #312]
	add	x10, x11, x15
	ldrb	w0, [sp, #1819]
	add	x11, x14, x17
	add	x10, x10, x16
	ldrb	w13, [sp, #1815]
	stp	x16, x15, [sp, #296]
	add	x11, x11, x18
	ldrb	w15, [sp, #1820]
	ldrb	w16, [sp, #1822]
	add	x9, x10, x12
	ldrb	w2, [sp, #1823]
	ldrb	w1, [sp, #1821]
	add	x10, x11, x0
	stp	x17, x14, [sp, #264]
	ldrb	w17, [sp, #1824]
	add	x9, x9, x13
	add	x10, x10, x15
	add	x11, x16, x2
	ldrb	w3, [sp, #1825]
	ldrb	w14, [sp, #1829]
	add	x8, x8, x9
	add	x9, x10, x1
	add	x10, x11, x17
	ldrb	w11, [sp, #1830]
	stp	x0, x18, [sp, #248]
	ldrb	w18, [sp, #1826]
	stp	x13, x12, [sp, #280]
	ldrb	w12, [sp, #1831]
	stp	x1, x15, [sp, #232]
	add	x8, x8, x9
	add	x9, x10, x3
	ldrb	w15, [sp, #1827]
	ldrb	w13, [sp, #1832]
	add	x10, x14, x11
	stp	x2, x16, [sp, #216]
	add	x9, x9, x18
	ldrb	w16, [sp, #1828]
	stp	x11, x18, [sp, #176]
	add	x10, x10, x12
	ldrb	w11, [sp, #1833]
	add	x9, x9, x15
	stp	x13, x12, [sp, #160]
	add	x10, x10, x13
	ldrb	w13, [sp, #1834]
	ldrb	w12, [sp, #1838]
	add	x9, x9, x16
	str	x11, [sp, #136]
	add	x10, x10, x11
	ldrb	w11, [sp, #1837]
	str	x14, [sp, #208]
	add	x8, x8, x9
	add	x9, x10, x13
	stp	x13, x12, [sp, #112]
	ldrb	w13, [sp, #1839]
	ldrb	w14, [sp, #1840]
	stp	x16, x15, [sp, #144]
	ldrb	w15, [sp, #1835]
	add	x10, x11, x12
	str	x11, [sp, #128]
	add	x10, x10, x13
	ldrb	w11, [sp, #1841]
	stp	x14, x13, [sp, #96]
	ldrb	w13, [sp, #1836]
	add	x9, x9, x15
	add	x10, x10, x14
	ldrb	w12, [sp, #1842]
	stp	x11, x15, [sp, #80]
	str	x13, [sp, #48]
	add	x9, x9, x13
	add	x10, x10, x11
	ldrb	w13, [sp, #1843]
	str	x12, [sp, #72]
	add	x10, x10, x12
	ldrb	w11, [sp, #1846]
	ldrb	w12, [sp, #1847]
	ldrb	w24, [sp, #1844]
	str	x13, [sp, #40]
	add	x10, x10, x13
	ldrb	w13, [sp, #1848]
	ldrb	w25, [sp, #1845]
	ldrb	w23, [sp, #1849]
	stp	x12, x11, [sp, #56]
	add	x11, x11, x12
	add	x10, x10, x24
	ldrb	w27, [sp, #1850]
	add	x11, x11, x13
	add	x8, x8, x9
	add	x9, x10, x25
	add	x10, x11, x23
	add	x19, x8, x9
	ldrb	w8, [sp, #1856]
	ldrb	w30, [sp, #1857]
	add	x9, x10, x27
	ldrb	w11, [sp, #1851]
	ldrb	w10, [sp, #1858]
	str	x13, [sp, #32]
	ldrb	w12, [sp, #1852]
	ldrb	w13, [sp, #1859]
	add	x15, x8, x30
	add	x9, x9, x11
	ldrb	w14, [sp, #1853]
	add	x15, x15, x10
	ldrb	w16, [sp, #1860]
	stp	x3, x17, [sp, #192]
	add	x9, x9, x12
	add	x15, x15, x13
	ldrb	w3, [sp, #1854]
	ldrb	w18, [sp, #1861]
	add	x9, x9, x14
	add	x15, x15, x16
	ldrb	w4, [sp, #1855]
	ldrb	w0, [sp, #1862]
	add	x9, x9, x3
	add	x15, x15, x18
	ldrb	w1, [sp, #1863]
	add	x7, x9, x4
	add	x9, x15, x0
	ldrb	w26, [sp, #1864]
	ldrb	w2, [sp, #1867]
	ldrb	w17, [sp, #1868]
	add	x9, x9, x1
	ldrb	w5, [sp, #1865]
	ldrb	w15, [sp, #1869]
	add	x28, x9, x26
	ldrb	w6, [sp, #1866]
	ldrb	w9, [sp, #1870]
	add	x22, x2, x17
	add	x21, x28, x5
	add	x22, x22, x15
	ldrb	w28, [sp, #1871]
	add	x7, x19, x7
	add	x19, x21, x6
	add	x21, x22, x9
	add	x7, x7, x19
	add	x19, x21, x28
	add	x7, x7, x19
	cmp	x7, #142
	b.ne	.LBB12_23
	ldp	x21, x19, [sp, #408]
	mov	x7, xzr
	strb	w8, [sp, #488]
	strb	w10, [sp, #490]
	strb	w21, [sp, #433]
	ldr	x21, [sp, #400]
	strb	w19, [sp, #432]
	ldr	x19, [sp, #424]
	strb	w21, [sp, #434]
	ldr	x21, [sp, #376]
	ldr	x22, [x19, #8]
	ldr	w8, [x19, #16]
	ldrb	w10, [x19]
	strb	w21, [sp, #435]
	ldr	x21, [sp, #368]
	str	w10, [sp, #416]
	rev	x10, x22
	rev	w8, w8
	strb	w21, [sp, #436]
	ldr	x21, [sp, #360]
	str	x10, [sp, #408]
	add	x10, sp, #504
	strb	w21, [sp, #437]
	ldr	x21, [sp, #352]
	add	x22, x10, #200
	str	w8, [sp, #400]
	ldr	x8, [sp, #392]
	add	x10, sp, #432
	strb	w21, [sp, #438]
	ldr	x21, [sp, #344]
	strb	w27, [sp, #482]
	mov	w27, #136
	strb	w21, [sp, #439]
	ldr	x21, [sp, #336]
	strb	w12, [sp, #484]
	mov	w12, #18
	strb	w21, [sp, #440]
	ldr	x21, [sp, #328]
	strb	w26, [sp, #496]
	add	x26, sp, #3184
	strb	w21, [sp, #441]
	ldr	x21, [sp, #320]
	strb	w24, [sp, #476]
	strb	w21, [sp, #442]
	ldr	x21, [sp, #312]
	strb	w25, [sp, #477]
	strb	w21, [sp, #443]
	ldr	x21, [sp, #304]
	strb	w23, [sp, #481]
	strb	w21, [sp, #444]
	ldr	x21, [sp, #296]
	strb	w11, [sp, #483]
	strb	w21, [sp, #445]
	ldr	x21, [sp, #288]
	strb	w14, [sp, #485]
	strb	w21, [sp, #446]
	ldr	x21, [sp, #280]
	strb	w3, [sp, #486]
	strb	w21, [sp, #447]
	ldr	x21, [sp, #272]
	strb	w4, [sp, #487]
	strb	w21, [sp, #448]
	ldr	x21, [sp, #264]
	strb	w30, [sp, #489]
	strb	w21, [sp, #449]
	ldr	x21, [sp, #256]
	strb	w13, [sp, #491]
	strb	w21, [sp, #450]
	ldr	x21, [sp, #248]
	strb	w16, [sp, #492]
	strb	w21, [sp, #451]
	ldr	x21, [sp, #240]
	strb	w18, [sp, #493]
	strb	w21, [sp, #452]
	ldr	x21, [sp, #232]
	strb	w0, [sp, #494]
	strb	w21, [sp, #453]
	ldr	x21, [sp, #224]
	strb	w1, [sp, #495]
	strb	w21, [sp, #454]
	ldr	x21, [sp, #216]
	strb	w5, [sp, #497]
	strb	w21, [sp, #455]
	ldr	x21, [sp, #200]
	strb	w6, [sp, #498]
	strb	w21, [sp, #456]
	ldr	x21, [sp, #192]
	strb	w2, [sp, #499]
	strb	w21, [sp, #457]
	ldr	x21, [sp, #184]
	strb	w17, [sp, #500]
	strb	w21, [sp, #458]
	ldr	x21, [sp, #152]
	strb	w15, [sp, #501]
	strb	w21, [sp, #459]
	ldr	x21, [sp, #144]
	strb	w9, [sp, #502]
	strb	w21, [sp, #460]
	ldr	x21, [sp, #208]
	strb	w28, [sp, #503]
	strb	w21, [sp, #461]
	ldr	x21, [sp, #176]
	strb	w21, [sp, #462]
	ldr	x21, [sp, #168]
	strb	w21, [sp, #463]
	ldr	x21, [sp, #160]
	strb	w21, [sp, #464]
	ldr	x21, [sp, #136]
	strb	w21, [sp, #465]
	ldr	x21, [sp, #112]
	strb	w21, [sp, #466]
	ldr	x21, [sp, #88]
	strb	w21, [sp, #467]
	ldr	x21, [sp, #48]
	strb	w21, [sp, #468]
	ldr	x21, [sp, #128]
	strb	w21, [sp, #469]
	ldr	x21, [sp, #120]
	strb	w21, [sp, #470]
	ldr	x21, [sp, #104]
	strb	w21, [sp, #471]
	ldr	x21, [sp, #96]
	strb	w21, [sp, #472]
	ldr	x21, [sp, #80]
	strb	w21, [sp, #473]
	ldr	x21, [sp, #72]
	strb	w21, [sp, #474]
	ldr	x21, [sp, #40]
	strb	w21, [sp, #475]
	ldr	x21, [sp, #64]
	strb	w21, [sp, #478]
	ldr	x21, [sp, #56]
	strb	w21, [sp, #479]
	ldr	x21, [sp, #32]
	strb	w21, [sp, #480]
	b	.LBB12_5
.LBB12_4:
	mov	w12, #18
	add	x8, sp, #1800
	ldr	x9, [sp, #3128]
	madd	x8, x19, x12, x8
	ldr	x10, [sp, #3136]
	ldrh	w11, [sp, #3144]
	add	x7, x19, #1
	stp	x9, x10, [sp, #504]
	cmp	x7, #72
	strh	w11, [sp, #520]
	stp	x9, x10, [x8]
	add	x10, sp, #432
	strh	w11, [x8, #16]
	ldr	x8, [sp, #392]
	b.eq	.LBB12_26
.LBB12_5:
	madd	x8, x7, x12, x8
	ldrb	w28, [x10, x7]
	mov	x19, x7
	cmp	x28, #2
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	strh	w8, [sp, #3144]
	str	x9, [sp, #3128]
	str	x10, [sp, #3136]
	b.hi	.LBB12_4
	rev	w8, w19
	str	w8, [sp, #424]
.LBB12_7:
	ldr	x8, [sp, #3128]
	ldr	x9, [sp, #3136]
	add	x0, sp, #504
	ldrh	w10, [sp, #3144]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [sp, #3152]
	ldr	w8, [sp, #416]
	str	x9, [sp, #3160]
	ldr	w9, [sp, #424]
	strb	w8, [sp, #3184]
	ldr	x8, [sp, #408]
	strh	w10, [sp, #3168]
	stur	x8, [x26, #1]
	ldr	w8, [sp, #400]
	str	x28, [sp, #3176]
	stur	w8, [x26, #10]
	rev	w8, w28
	strb	wzr, [sp, #3193]
	stur	w9, [x26, #14]
	stur	w8, [x26, #18]
	bl	memset
	ldr	x10, [sp, #840]
	ldp	x8, x9, [x20]
	ldrh	w11, [x20, #16]
	add	x25, x10, #18
	cmp	x25, #136
	stp	x8, x9, [x22]
	strh	w11, [x22, #16]
	str	x25, [sp, #840]
	b.ne	.LBB12_9
	ldp	x14, x15, [sp, #504]
	ldr	x9, [sp, #704]
	ldr	x10, [sp, #712]
	ldr	x8, [sp, #720]
	ldr	x16, [sp, #728]
	ldr	x12, [sp, #736]
	ldr	x13, [sp, #744]
	ldr	x11, [sp, #752]
	eor	x9, x14, x9
	eor	x10, x15, x10
	ldr	x14, [sp, #528]
	stp	x9, x10, [sp, #504]
	ldr	x9, [sp, #520]
	ldr	x10, [sp, #536]
	ldr	x15, [sp, #760]
	ldr	x18, [sp, #768]
	ldr	x0, [sp, #576]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x14, [sp, #776]
	str	x8, [sp, #520]
	ldr	x8, [sp, #544]
	ldr	x16, [sp, #784]
	str	x9, [sp, #528]
	eor	x9, x10, x12
	ldr	x10, [sp, #552]
	eor	x8, x8, x13
	ldr	x12, [sp, #560]
	ldr	x13, [sp, #568]
	str	x8, [sp, #544]
	eor	x8, x10, x11
	eor	x11, x0, x14
	eor	x10, x13, x18
	add	x0, sp, #504
	str	x9, [sp, #536]
	eor	x9, x12, x15
	ldr	x13, [sp, #792]
	str	x8, [sp, #552]
	ldr	x8, [sp, #592]
	ldr	x12, [sp, #584]
	ldr	x14, [sp, #800]
	str	x9, [sp, #560]
	ldr	x9, [sp, #600]
	ldr	x17, [sp, #632]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #568]
	eor	x9, x9, x14
	ldr	x10, [sp, #808]
	str	x11, [sp, #576]
	ldr	x11, [sp, #608]
	ldr	x13, [sp, #816]
	str	x8, [sp, #592]
	ldr	x8, [sp, #616]
	str	x12, [sp, #584]
	ldr	x12, [sp, #832]
	eor	x10, x11, x10
	ldr	x11, [sp, #824]
	str	x9, [sp, #600]
	eor	x8, x8, x13
	ldr	x9, [sp, #624]
	str	x10, [sp, #608]
	str	x8, [sp, #616]
	eor	x8, x17, x12
	eor	x9, x9, x11
	str	x8, [sp, #632]
	str	x9, [sp, #624]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #840]
.LBB12_9:
	add	x28, x28, #1
	add	x23, sp, #3184
	mov	w21, #22
	b	.LBB12_11
.LBB12_10:
	sub	x21, x21, x24
	add	x23, x23, x24
	cbz	x21, .LBB12_15
.LBB12_11:
	sub	x8, x27, x25
	cmp	x21, x8
	csel	x24, x21, x8, lo
	add	x1, x24, x25
	cmp	x1, x25
	b.lo	.LBB12_25
	cmp	x1, #137
	b.hs	.LBB12_25
	add	x0, x22, x25
	mov	x1, x23
	mov	x2, x24
	bl	memcpy
	ldr	x8, [sp, #840]
	add	x25, x8, x24
	cmp	x25, #136
	str	x25, [sp, #840]
	b.ne	.LBB12_10
	ldp	x14, x15, [sp, #504]
	ldr	x9, [sp, #704]
	ldr	x10, [sp, #712]
	ldr	x8, [sp, #720]
	ldr	x16, [sp, #728]
	ldr	x12, [sp, #736]
	ldr	x13, [sp, #744]
	ldr	x11, [sp, #752]
	eor	x9, x14, x9
	eor	x10, x15, x10
	ldr	x14, [sp, #528]
	stp	x9, x10, [sp, #504]
	ldr	x9, [sp, #520]
	ldr	x10, [sp, #536]
	ldr	x15, [sp, #760]
	ldr	x18, [sp, #768]
	ldr	x0, [sp, #576]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x14, [sp, #776]
	str	x8, [sp, #520]
	ldr	x8, [sp, #544]
	ldr	x16, [sp, #784]
	str	x9, [sp, #528]
	eor	x9, x10, x12
	ldr	x10, [sp, #552]
	eor	x8, x8, x13
	ldr	x12, [sp, #560]
	ldr	x13, [sp, #568]
	str	x8, [sp, #544]
	eor	x8, x10, x11
	eor	x11, x0, x14
	eor	x10, x13, x18
	add	x0, sp, #504
	str	x9, [sp, #536]
	eor	x9, x12, x15
	ldr	x13, [sp, #792]
	str	x8, [sp, #552]
	ldr	x8, [sp, #592]
	ldr	x12, [sp, #584]
	ldr	x14, [sp, #800]
	str	x9, [sp, #560]
	ldr	x9, [sp, #600]
	ldr	x17, [sp, #632]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #568]
	eor	x9, x9, x14
	ldr	x10, [sp, #808]
	str	x11, [sp, #576]
	ldr	x11, [sp, #608]
	ldr	x13, [sp, #816]
	str	x8, [sp, #592]
	ldr	x8, [sp, #616]
	str	x12, [sp, #584]
	ldr	x12, [sp, #832]
	eor	x10, x11, x10
	ldr	x11, [sp, #824]
	str	x9, [sp, #600]
	eor	x8, x8, x13
	ldr	x9, [sp, #624]
	str	x10, [sp, #608]
	str	x8, [sp, #616]
	eor	x8, x17, x12
	eor	x9, x9, x11
	str	x8, [sp, #632]
	str	x9, [sp, #624]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #840]
	b	.LBB12_10
.LBB12_15:
	add	x23, sp, #3152
	mov	w21, #18
	b	.LBB12_17
.LBB12_16:
	sub	x21, x21, x24
	add	x23, x23, x24
	cbz	x21, .LBB12_21
.LBB12_17:
	sub	x8, x27, x25
	cmp	x21, x8
	csel	x24, x21, x8, lo
	add	x1, x24, x25
	cmp	x1, x25
	b.lo	.LBB12_25
	cmp	x1, #137
	b.hs	.LBB12_25
	add	x0, x22, x25
	mov	x1, x23
	mov	x2, x24
	bl	memcpy
	ldr	x8, [sp, #840]
	add	x25, x8, x24
	cmp	x25, #136
	str	x25, [sp, #840]
	b.ne	.LBB12_16
	ldp	x14, x15, [sp, #504]
	ldr	x9, [sp, #704]
	ldr	x10, [sp, #712]
	ldr	x8, [sp, #720]
	ldr	x16, [sp, #728]
	ldr	x12, [sp, #736]
	ldr	x13, [sp, #744]
	ldr	x11, [sp, #752]
	eor	x9, x14, x9
	eor	x10, x15, x10
	ldr	x14, [sp, #528]
	stp	x9, x10, [sp, #504]
	ldr	x9, [sp, #520]
	ldr	x10, [sp, #536]
	ldr	x15, [sp, #760]
	ldr	x18, [sp, #768]
	ldr	x0, [sp, #576]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x14, [sp, #776]
	str	x8, [sp, #520]
	ldr	x8, [sp, #544]
	ldr	x16, [sp, #784]
	str	x9, [sp, #528]
	eor	x9, x10, x12
	ldr	x10, [sp, #552]
	eor	x8, x8, x13
	ldr	x12, [sp, #560]
	ldr	x13, [sp, #568]
	str	x8, [sp, #544]
	eor	x8, x10, x11
	eor	x11, x0, x14
	eor	x10, x13, x18
	add	x0, sp, #504
	str	x9, [sp, #536]
	eor	x9, x12, x15
	ldr	x13, [sp, #792]
	str	x8, [sp, #552]
	ldr	x8, [sp, #592]
	ldr	x12, [sp, #584]
	ldr	x14, [sp, #800]
	str	x9, [sp, #560]
	ldr	x9, [sp, #600]
	ldr	x17, [sp, #632]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #568]
	eor	x9, x9, x14
	ldr	x10, [sp, #808]
	str	x11, [sp, #576]
	ldr	x11, [sp, #608]
	ldr	x13, [sp, #816]
	str	x8, [sp, #592]
	ldr	x8, [sp, #616]
	str	x12, [sp, #584]
	ldr	x12, [sp, #832]
	eor	x10, x11, x10
	ldr	x11, [sp, #824]
	str	x9, [sp, #600]
	eor	x8, x8, x13
	ldr	x9, [sp, #624]
	str	x10, [sp, #608]
	str	x8, [sp, #616]
	eor	x8, x17, x12
	eor	x9, x9, x11
	str	x8, [sp, #632]
	str	x9, [sp, #624]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #840]
	b	.LBB12_16
.LBB12_21:
	add	x0, sp, #3208
	add	x1, sp, #504
	mov	w2, #200
	bl	memcpy
	cmp	x25, #137
	b.hs	.LBB12_27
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
	ldr	x0, [sp, #3216]
	ldrb	w8, [x9, x25]
	eor	w8, w8, #0x1
	strb	w8, [x9, x25]
	ldp	x10, x11, [x29, #-144]
	ldr	x8, [sp, #3208]
	ldp	x12, x13, [x29, #-128]
	ldurb	w9, [x29, #-9]
	ldp	x14, x15, [x29, #-112]
	ldur	x1, [x29, #-64]
	eor	x8, x8, x10
	ldr	x10, [sp, #3224]
	eor	x11, x0, x11
	str	x8, [sp, #3208]
	ldp	x16, x17, [x29, #-96]
	eor	x8, x10, x12
	ldr	x10, [sp, #3240]
	ldr	x0, [sp, #3232]
	str	x8, [sp, #3224]
	eor	w9, w9, #0x80
	ldr	x12, [sp, #3248]
	eor	x8, x10, x14
	ldr	x10, [sp, #3256]
	sturb	w9, [x29, #-9]
	ldp	x9, x18, [x29, #-80]
	str	x11, [sp, #3216]
	eor	x11, x0, x13
	str	x8, [sp, #3240]
	eor	x8, x10, x16
	str	x11, [sp, #3232]
	eor	x11, x12, x15
	ldr	x12, [sp, #3264]
	ldr	x10, [sp, #3280]
	str	x8, [sp, #3256]
	ldr	x13, [sp, #3272]
	ldp	x14, x8, [x29, #-56]
	str	x11, [sp, #3248]
	ldr	x11, [sp, #3296]
	eor	x12, x12, x17
	eor	x10, x10, x18
	eor	x9, x13, x9
	ldr	x13, [sp, #3288]
	str	x12, [sp, #3264]
	ldr	x12, [sp, #3304]
	eor	x11, x11, x14
	str	x10, [sp, #3280]
	ldp	x14, x10, [x29, #-40]
	str	x9, [sp, #3272]
	ldr	x9, [sp, #3312]
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x13, [sp, #3288]
	ldr	x12, [sp, #3320]
	add	x0, sp, #3208
	eor	x9, x9, x14
	str	x8, [sp, #3304]
	ldp	x13, x8, [x29, #-24]
	str	x11, [sp, #3296]
	ldr	x11, [sp, #3328]
	str	x9, [sp, #3312]
	ldr	x9, [sp, #3336]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	str	x10, [sp, #3320]
	str	x11, [sp, #3328]
	str	x8, [sp, #3336]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #3224]
	ldr	x9, [sp, #3216]
	cmp	x28, #3
	ldr	x10, [sp, #3208]
	stp	x9, x8, [x29, #-136]
	and	x8, x8, #0xffff
	str	x10, [sp, #3128]
	str	x9, [sp, #3136]
	strh	w8, [sp, #3144]
	b.ne	.LBB12_7
	b	.LBB12_4
.LBB12_23:
	ldr	x8, [sp, #384]
	strb	wzr, [x8]
.LBB12_24:
	add	sp, sp, #3552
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
	mov	x0, x25
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB12_26:
	add	x0, sp, #504
	add	x1, sp, #1800
	mov	w2, #1296
	bl	memcpy
	ldr	w8, [sp, #28]
	mov	w21, #1
	add	x0, sp, #1800
	mov	w1, wzr
	mov	w2, #344
	strb	w21, [sp, #3217]
	strb	w8, [sp, #3208]
	ldr	x8, [sp, #16]
	stur	xzr, [x26, #38]
	stur	x8, [x26, #25]
	ldr	w8, [sp, #12]
	stur	w8, [x26, #34]
	bl	memset
	add	x0, sp, #1800
	mov	x1, x20
	mov	w2, #18
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1800
	add	x1, sp, #3208
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1800
	add	x1, sp, #504
	mov	w2, #1296
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #3096
	add	x1, sp, #1800
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x9, [sp, #464]
	ldr	x12, [sp, #496]
	ldp	x10, x11, [sp, #480]
	ldr	x13, [sp, #384]
	str	x12, [sp, #1864]
	ldrh	w12, [sp, #3112]
	str	x9, [sp, #1840]
	str	x10, [sp, #1848]
	ldp	x9, x10, [sp, #432]
	str	x8, [sp, #1832]
	stur	x8, [x13, #33]
	ldr	x8, [sp, #1864]
	str	x11, [sp, #1856]
	str	x10, [sp, #1808]
	ldp	x11, x10, [sp, #448]
	stur	x8, [x13, #65]
	ldr	x8, [sp, #1840]
	str	x9, [sp, #1800]
	str	x10, [sp, #1824]
	ldr	x10, [sp, #3096]
	stur	x9, [x13, #1]
	ldr	x9, [sp, #1848]
	stur	x8, [x13, #41]
	ldr	x8, [sp, #1856]
	str	x11, [sp, #1816]
	ldr	x11, [sp, #3104]
	str	x10, [sp, #1872]
	stur	x10, [x13, #73]
	ldr	x10, [sp, #1824]
	stur	x9, [x13, #49]
	ldr	x9, [sp, #1808]
	stur	x8, [x13, #57]
	ldr	x8, [sp, #1816]
	str	x11, [sp, #1880]
	strh	w12, [sp, #1888]
	stur	x11, [x13, #81]
	sturh	w12, [x13, #89]
	stur	x9, [x13, #9]
	stur	x8, [x13, #17]
	stur	x10, [x13, #25]
	strb	w21, [x13]
	b	.LBB12_24
.LBB12_27:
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
	sub	sp, sp, #528
	ldp	x8, x9, [x3]
	mov	x20, x5
	ldrh	w10, [x3, #16]
	ldr	w24, [x2, #16]
	mov	x21, x4
	ldrb	w26, [x2]
	mov	x22, x1
	mov	x23, xzr
	stp	x0, x8, [sp, #8]
	ldr	x8, [x2, #8]
	add	x25, sp, #80
	add	x19, sp, #40
	mov	w28, #2
	str	x9, [sp, #24]
	rev	x27, x8
	strh	w10, [sp, #32]
.LBB13_1:
	mov	w10, #1
	ldp	x8, x9, [sp, #16]
	lsl	x10, x10, x23
	ldrh	w11, [sp, #32]
	add	x0, sp, #176
	mov	w1, wzr
	mov	w2, #344
	strb	w26, [sp, #120]
	tst	x10, x24
	stp	x8, x9, [sp, #40]
	strh	w11, [sp, #56]
	csel	x8, x19, x21, eq
	csel	x11, x21, x19, eq
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	stur	x27, [sp, #121]
	strh	w8, [sp, #96]
	stp	x9, x10, [sp, #80]
	ldp	x9, x8, [x11]
	strb	w28, [sp, #129]
	stur	wzr, [sp, #130]
	stur	x8, [x25, #26]
	lsr	x8, x24, x23
	add	x23, x23, #1
	stur	x9, [x25, #18]
	ldrh	w9, [x11, #16]
	lsr	x8, x8, #1
	sturh	w9, [x25, #34]
	rev	w9, w23
	rev	w8, w8
	stur	w9, [sp, #134]
	stur	w8, [sp, #138]
	bl	memset
	add	x0, sp, #176
	mov	x1, x22
	mov	w2, #18
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #176
	add	x1, sp, #120
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #176
	add	x1, sp, #80
	mov	w2, #36
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #144
	add	x1, sp, #176
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x9, [sp, #144]
	cmp	x20, x23
	ldrh	w10, [sp, #160]
	add	x21, x21, #18
	stp	x8, x9, [sp, #16]
	strh	w10, [sp, #32]
	b.ne	.LBB13_1
	ldp	x8, x9, [sp, #16]
	ldrh	w10, [sp, #32]
	ldr	x11, [sp, #8]
	stp	x8, x9, [x11]
	strh	w10, [x11, #16]
	add	sp, sp, #528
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
