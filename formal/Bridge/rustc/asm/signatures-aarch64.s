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
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp]
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp]
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp]
	sub	sp, sp, #2208
	ldr	xzr, [sp]
	ldp	x8, x9, [x0]
	ldrh	w10, [x0, #16]
	add	x23, sp, #3, lsl #12
	add	x24, sp, #2, lsl #12
	add	x25, sp, #1, lsl #12
	mov	x20, x2
	add	x23, x23, #1232
	stp	x8, x9, [sp, #248]
	ldur	x8, [x0, #18]
	ldur	x9, [x0, #26]
	strh	w10, [sp, #264]
	add	x10, sp, #11
	add	x24, x24, #1440
	stur	x8, [x10, #255]
	ldrh	w8, [x0, #34]
	add	x10, sp, #19
	stur	x9, [x10, #255]
	add	x25, x25, #2368
	add	x19, sp, #288
	strh	w8, [sp, #282]
	ldp	x9, x8, [x2]
	add	x21, x2, #108
	mov	x22, #-3168
	str	x1, [sp, #192]
	str	x9, [sp, #5936]
	ldrh	w9, [x2, #16]
	str	x8, [sp, #5944]
	strh	w9, [sp, #5952]
.LBB4_1:
	ldp	x8, x9, [x21, #-72]
	add	x1, sp, #3, lsl #12
	ldurh	w10, [x21, #-56]
	add	x0, sp, #288
	add	x1, x1, #1232
	mov	w2, #180
	str	x8, [sp, #13520]
	ldur	x8, [x21, #-54]
	str	x9, [sp, #13528]
	ldur	x9, [x21, #-46]
	stur	x8, [x23, #18]
	ldurh	w8, [x21, #-38]
	stur	x9, [x23, #26]
	ldur	x9, [x21, #-36]
	sturh	w8, [x23, #34]
	ldur	x8, [x21, #-28]
	stur	x9, [x23, #36]
	ldurh	w9, [x21, #-20]
	stur	x8, [x23, #44]
	ldurh	w8, [x21, #-2]
	sturh	w9, [x23, #52]
	ldur	x9, [x21, #-10]
	sturh	w8, [x23, #70]
	ldur	x8, [x21, #-18]
	stur	x9, [x23, #62]
	ldrh	w9, [x21, #16]
	stur	x8, [x23, #54]
	sturh	w9, [x23, #88]
	ldp	x9, x8, [x21]
	strh	w10, [x24, #3904]
	ldur	x10, [x21, #18]
	stp	x9, x8, [x23, #72]
	ldrh	w9, [x21, #34]
	ldur	x8, [x21, #26]
	stur	x10, [x23, #90]
	ldur	x10, [x21, #36]
	sturh	w9, [x23, #106]
	ldur	x9, [x21, #44]
	stur	x8, [x23, #98]
	ldrh	w8, [x21, #52]
	stur	x9, [x23, #116]
	ldur	x9, [x21, #62]
	stur	x10, [x23, #108]
	ldur	x10, [x21, #54]
	sturh	w8, [x23, #124]
	ldrh	w8, [x21, #70]
	stur	x9, [x23, #134]
	stur	x10, [x23, #126]
	ldp	x10, x9, [x21, #72]
	sturh	w8, [x23, #142]
	ldrh	w8, [x21, #88]
	sturh	w8, [x23, #160]
	ldrh	w8, [x21, #106]
	stp	x10, x9, [x23, #144]
	ldur	x9, [x21, #98]
	ldur	x10, [x21, #90]
	sturh	w8, [x23, #178]
	stur	x9, [x23, #170]
	stur	x10, [x23, #162]
	bl	memcpy
	ldur	x8, [x21, #-90]
	ldur	x9, [x21, #-82]
	add	x0, sp, #3, lsl #12
	ldurh	w10, [x21, #-74]
	add	x0, x0, #1232
	add	x1, sp, #288
	mov	w2, #198
	stur	x8, [x19, #180]
	stur	x9, [x19, #188]
	sturh	w10, [x19, #196]
	bl	memcpy
	add	x8, x25, x22
	add	x1, sp, #3, lsl #12
	mov	w2, #198
	add	x0, x8, #3168
	add	x1, x1, #1232
	bl	memcpy
	adds	x22, x22, #198
	add	x21, x21, #198
	b.ne	.LBB4_1
	add	x8, sp, #1, lsl #12
	mov	w1, wzr
	mov	w2, #414
	add	x8, x8, #1864
	add	x11, x8, #252
	add	x9, x8, #270
	add	x10, x8, #486
	stp	x11, x9, [sp, #104]
	add	x11, x8, #306
	add	x9, x8, #324
	stp	x11, x9, [sp, #120]
	add	x11, x8, #342
	add	x9, x8, #378
	stp	x11, x9, [sp, #136]
	add	x11, x8, #396
	add	x9, x8, #414
	stp	x11, x9, [sp, #152]
	add	x9, x8, #450
	add	x0, x8, #90
	str	x9, [sp, #168]
	add	x9, x8, #468
	stp	x9, x10, [sp, #176]
	bl	memset
	add	x8, x20, #3190
	ldrh	w9, [x20, #3206]
	add	x11, x20, #3334
	ldp	x10, x8, [x8]
	add	x12, x20, #3460
	strh	w9, [x24, #3904]
	ldr	x9, [x20, #3208]
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	add	x0, x0, #584
	mov	w2, #648
	str	x10, [sp, #13520]
	ldr	x10, [x20, #3216]
	add	x1, x1, #1232
	str	x8, [sp, #13528]
	add	x8, x20, #3226
	add	x21, sp, #3, lsl #12
	stur	x9, [x23, #18]
	ldrh	w9, [x20, #3224]
	add	x21, x21, #584
	stur	x10, [x23, #26]
	ldp	x10, x8, [x8]
	strh	w9, [x23, #34]
	add	x9, x20, #3244
	stur	x8, [x23, #44]
	ldp	x8, x9, [x9]
	stur	x10, [x23, #36]
	ldrh	w10, [x20, #3242]
	stur	x8, [x23, #54]
	ldrh	w8, [x20, #3260]
	strh	w10, [x23, #52]
	add	x10, x20, #3262
	stur	x9, [x23, #62]
	strh	w8, [x23, #70]
	ldp	x9, x8, [x10]
	ldrh	w10, [x20, #3278]
	str	x9, [sp, #13592]
	ldr	x9, [x20, #3288]
	str	x8, [sp, #13600]
	ldr	x8, [x20, #3280]
	stur	x9, [x23, #98]
	ldrh	w9, [x20, #3314]
	stur	x8, [x23, #90]
	ldrh	w8, [x20, #3296]
	strh	w10, [x23, #88]
	add	x10, x20, #3298
	strh	w8, [x23, #106]
	strh	w9, [x23, #124]
	ldp	x9, x8, [x10]
	add	x10, x20, #3316
	stur	x8, [x23, #116]
	ldrh	w8, [x20, #3332]
	stur	x9, [x23, #108]
	strh	w8, [x23, #142]
	ldp	x8, x9, [x10]
	ldrh	w10, [x20, #3350]
	stur	x9, [x23, #134]
	stur	x8, [x23, #126]
	ldp	x9, x8, [x11]
	strh	w10, [x23, #160]
	ldr	x10, [x20, #3352]
	ldr	x11, [x20, #3424]
	str	x8, [sp, #13672]
	ldrh	w8, [x20, #3368]
	str	x9, [sp, #13664]
	ldr	x9, [x20, #3360]
	strh	w8, [x23, #178]
	add	x8, x20, #3370
	stur	x9, [x23, #170]
	ldrh	w9, [x20, #3386]
	stur	x10, [x23, #162]
	ldp	x8, x10, [x8]
	strh	w9, [x23, #196]
	add	x9, x20, #3388
	stur	x11, [x23, #234]
	ldrh	w11, [x20, #3458]
	stur	x10, [x23, #188]
	ldrh	w10, [x20, #3404]
	stur	x8, [x23, #180]
	ldp	x9, x8, [x9]
	strh	w10, [x23, #214]
	add	x10, x20, #3406
	strh	w11, [x23, #268]
	stur	x9, [x23, #198]
	ldp	x10, x9, [x10]
	stur	x8, [x23, #206]
	ldrh	w8, [x20, #3422]
	strh	w8, [x23, #232]
	ldrh	w8, [x20, #3440]
	str	x9, [sp, #13744]
	ldr	x9, [x20, #3432]
	str	x10, [sp, #13736]
	add	x10, x20, #3442
	strh	w8, [x23, #250]
	add	x8, sp, #3, lsl #12
	stur	x9, [x23, #242]
	ldp	x10, x9, [x10]
	add	x8, x8, #1232
	add	x13, x8, #252
	add	x19, x8, #270
	add	x22, x8, #306
	str	x9, [x13, #8]
	add	x9, x8, #252
	add	x13, x8, #324
	str	x9, [sp, #240]
	ldp	x11, x9, [x12]
	stur	x10, [x23, #252]
	ldrh	w10, [x20, #3476]
	add	x26, x8, #342
	add	x27, x8, #414
	add	x28, x8, #486
	ldrh	w12, [x20, #3512]
	stp	x11, x9, [x19]
	add	x9, x20, #3478
	ldrh	w11, [x20, #3494]
	strh	w10, [x23, #286]
	ldp	x9, x10, [x9]
	strh	w11, [x23, #304]
	add	x11, x20, #3514
	add	x24, x8, #630
	strh	w12, [x23, #322]
	ldrh	w12, [x20, #3530]
	str	x10, [sp, #13816]
	ldr	x10, [x20, #3504]
	str	x9, [sp, #13808]
	ldr	x9, [x20, #3496]
	strh	w12, [x23, #340]
	ldrh	w12, [x20, #3584]
	stp	x9, x10, [x22]
	ldp	x10, x9, [x11]
	add	x11, x20, #3532
	strh	w12, [x23, #394]
	ldrh	w12, [x20, #3602]
	stp	x10, x9, [x13]
	add	x9, x8, #324
	add	x13, x8, #378
	str	x9, [sp, #40]
	ldp	x10, x9, [x11]
	ldrh	w11, [x20, #3548]
	strh	w12, [x23, #412]
	ldrh	w12, [x20, #3656]
	stp	x10, x9, [x26]
	add	x9, x20, #3550
	ldrh	w10, [x20, #3566]
	strh	w11, [x23, #358]
	ldp	x9, x11, [x9]
	strh	w10, [x23, #376]
	ldr	x10, [x20, #3576]
	strh	w12, [x23, #466]
	ldrh	w12, [x20, #3674]
	str	x9, [sp, #13880]
	ldr	x9, [x20, #3568]
	str	x11, [sp, #13888]
	add	x11, x20, #3586
	stp	x9, x10, [x13]
	add	x9, x8, #378
	add	x13, x8, #396
	str	x9, [sp, #232]
	ldp	x10, x9, [x11]
	add	x11, x20, #3604
	strh	w12, [x23, #484]
	ldrh	w12, [x20, #3728]
	stp	x10, x9, [x13]
	add	x9, x8, #396
	add	x13, x8, #450
	str	x9, [sp, #32]
	ldp	x10, x9, [x11]
	ldrh	w11, [x20, #3620]
	strh	w12, [x23, #538]
	ldrh	w12, [x20, #3746]
	stp	x10, x9, [x27]
	add	x9, x20, #3622
	ldrh	w10, [x20, #3638]
	strh	w11, [x23, #430]
	ldp	x9, x11, [x9]
	strh	w10, [x23, #448]
	ldr	x10, [x20, #3648]
	strh	w12, [x23, #556]
	ldrh	w12, [x20, #3800]
	str	x9, [sp, #13952]
	ldr	x9, [x20, #3640]
	str	x11, [sp, #13960]
	add	x11, x20, #3658
	stp	x9, x10, [x13]
	add	x9, x8, #450
	add	x13, x8, #468
	str	x9, [sp, #224]
	ldp	x10, x9, [x11]
	add	x11, x20, #3676
	strh	w12, [x23, #610]
	ldrh	w12, [x20, #3818]
	stp	x10, x9, [x13]
	add	x9, x8, #468
	add	x13, x8, #522
	str	x9, [sp, #24]
	ldp	x10, x9, [x11]
	ldrh	w11, [x20, #3692]
	strh	w12, [x23, #628]
	stp	x10, x9, [x28]
	add	x9, x20, #3694
	ldrh	w10, [x20, #3710]
	strh	w11, [x23, #502]
	ldp	x9, x11, [x9]
	strh	w10, [x23, #520]
	ldr	x10, [x20, #3720]
	str	x9, [sp, #14024]
	ldr	x9, [x20, #3712]
	str	x11, [sp, #14032]
	add	x11, x20, #3730
	stp	x9, x10, [x13]
	add	x9, x8, #522
	add	x13, x8, #540
	str	x9, [sp, #216]
	ldp	x10, x9, [x11]
	add	x11, x20, #3748
	stp	x10, x9, [x13]
	add	x9, x8, #540
	add	x13, x8, #558
	str	x9, [sp, #200]
	ldp	x10, x9, [x11]
	ldrh	w11, [x20, #3764]
	stp	x10, x9, [x13]
	add	x9, x20, #3766
	add	x10, x8, #558
	strh	w11, [x23, #574]
	ldp	x9, x11, [x9]
	str	x10, [sp, #8]
	ldrh	w10, [x20, #3782]
	add	x13, x8, #594
	strh	w10, [x23, #592]
	ldr	x10, [x20, #3792]
	str	x9, [sp, #14096]
	ldr	x9, [x20, #3784]
	str	x11, [sp, #14104]
	add	x11, x20, #3802
	stp	x9, x10, [x13]
	add	x9, x8, #594
	add	x13, x8, #612
	str	x9, [sp, #208]
	ldp	x10, x9, [x11]
	add	x11, x20, #3820
	stp	x10, x9, [x13]
	add	x9, x8, #612
	ldrh	w8, [x20, #3836]
	str	x9, [sp, #16]
	ldp	x10, x9, [x11]
	strh	w8, [x23, #646]
	stp	x10, x9, [x24]
	add	x9, x20, #3186
	ldr	w9, [x9]
	str	w9, [sp, #100]
	bl	memcpy
	add	x8, x20, #3838
	ldrh	w9, [x20, #3854]
	add	x25, sp, #1, lsl #12
	ldp	x10, x8, [x8]
	add	x25, x25, #1864
	strh	w9, [sp, #5976]
	ldr	x9, [x20, #3856]
	add	x0, sp, #2, lsl #12
	add	x1, sp, #3, lsl #12
	add	x0, x0, #3384
	mov	w2, #648
	str	x10, [sp, #5960]
	ldr	x10, [x20, #3864]
	add	x1, x1, #584
	str	x8, [sp, #5968]
	add	x8, x20, #3874
	stur	x9, [x25, #18]
	ldrh	w9, [x20, #3872]
	stur	x10, [x25, #26]
	ldp	x10, x8, [x8]
	strh	w9, [sp, #5994]
	add	x9, x20, #3892
	stur	x8, [x25, #44]
	ldp	x8, x9, [x9]
	stur	x10, [x25, #36]
	ldrh	w10, [x20, #3890]
	stur	x8, [x25, #54]
	ldrh	w8, [x20, #3908]
	strh	w10, [sp, #6012]
	add	x10, x20, #3910
	stur	x9, [x25, #62]
	strh	w8, [sp, #6030]
	ldp	x9, x8, [x10]
	ldrh	w10, [x20, #3926]
	str	x9, [sp, #6032]
	str	x8, [sp, #6040]
	strh	w10, [sp, #6048]
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #2736
	add	x1, x1, #3384
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #2088
	add	x1, x1, #2736
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #4032
	add	x1, x1, #2088
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #1440
	add	x1, x1, #4032
	bl	memcpy
	add	x8, x20, #3932
	ldrh	w9, [x20, #3948]
	add	x11, x20, #3950
	ldp	x10, x8, [x8]
	ldr	x12, [sp, #240]
	strh	w9, [x23, #16]
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	str	x22, [sp, #88]
	add	x0, x0, #584
	add	x1, x1, #1232
	str	x10, [sp, #13520]
	ldp	x9, x10, [x11]
	str	x8, [sp, #13528]
	ldrh	w8, [x20, #3966]
	ldrh	w11, [x20, #4038]
	stp	x27, x26, [sp, #64]
	mov	w2, #648
	stur	x9, [x23, #18]
	ldr	x9, [x20, #3968]
	strh	w8, [x23, #34]
	ldr	x8, [x20, #3976]
	stur	x9, [x23, #36]
	ldrh	w9, [x20, #3984]
	stur	x8, [x23, #44]
	ldrh	w8, [x20, #4002]
	stur	x10, [x23, #26]
	add	x10, x20, #3986
	strh	w9, [x23, #52]
	strh	w8, [x23, #70]
	ldp	x8, x9, [x10]
	add	x10, x20, #4004
	strh	w11, [x23, #106]
	mov	w11, #4166
	stur	x9, [x23, #62]
	ldrh	w9, [x20, #4020]
	stur	x8, [x23, #54]
	strh	w9, [x23, #88]
	ldp	x9, x8, [x10]
	add	x10, x20, #4022
	stp	x19, x28, [sp, #48]
	str	x8, [sp, #13600]
	str	x9, [sp, #13592]
	ldp	x8, x9, [x10]
	add	x10, x20, #4058
	str	x24, [sp, #80]
	stur	x8, [x23, #90]
	ldr	x8, [x20, #4040]
	stur	x9, [x23, #98]
	ldr	x9, [x20, #4048]
	stur	x8, [x23, #108]
	ldrh	w8, [x20, #4056]
	stur	x9, [x23, #116]
	strh	w8, [x23, #124]
	ldp	x9, x8, [x10]
	add	x10, x20, #4076
	stur	x9, [x23, #126]
	ldrh	w9, [x20, #4074]
	stur	x8, [x23, #134]
	strh	w9, [x23, #142]
	ldp	x8, x9, [x10]
	add	x10, x20, #4094
	str	x8, [sp, #13664]
	ldrh	w8, [x20, #4092]
	str	x9, [sp, #13672]
	ldrh	w9, [x20, #4110]
	strh	w8, [x23, #160]
	strh	w9, [x23, #178]
	ldp	x9, x8, [x10]
	mov	w10, #4130
	add	x10, x20, x10
	stur	x8, [x23, #170]
	ldrh	w8, [x20, #4128]
	stur	x9, [x23, #162]
	ldr	x9, [x20, #4120]
	strh	w8, [x23, #196]
	ldr	x8, [x20, #4112]
	stur	x9, [x23, #188]
	stur	x8, [x23, #180]
	ldp	x9, x8, [x10]
	mov	w10, #4148
	add	x10, x20, x10
	stur	x9, [x23, #198]
	ldrh	w9, [x20, #4146]
	stur	x8, [x23, #206]
	ldrh	w8, [x20, #4164]
	strh	w9, [x23, #214]
	ldp	x10, x9, [x10]
	strh	w8, [x23, #232]
	add	x8, x20, x11
	ldrh	w11, [x20, #4182]
	str	x9, [sp, #13744]
	ldp	x8, x9, [x8]
	str	x10, [sp, #13736]
	mov	w10, #4202
	add	x10, x20, x10
	strh	w11, [x23, #250]
	ldr	x11, [x20, #4184]
	stur	x9, [x23, #242]
	ldr	x9, [x20, #4192]
	stur	x8, [x23, #234]
	ldrh	w8, [x20, #4200]
	str	x9, [x12, #8]
	ldr	x12, [sp, #200]
	strh	w8, [x23, #268]
	ldp	x9, x8, [x10]
	stur	x11, [x23, #252]
	mov	w10, #4220
	ldrh	w11, [x20, #4218]
	stp	x9, x8, [x19]
	add	x8, x20, x10
	ldrh	w9, [x20, #4236]
	mov	w10, #4238
	strh	w11, [x23, #286]
	ldr	x19, [sp, #16]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #304]
	ldp	x10, x9, [x10]
	str	x8, [sp, #13808]
	ldrh	w8, [x20, #4254]
	stp	x10, x9, [x22]
	ldr	x9, [x20, #4264]
	mov	w10, #4274
	strh	w8, [x23, #322]
	ldr	x8, [x20, #4256]
	ldr	x22, [sp, #40]
	add	x10, x20, x10
	str	x11, [sp, #13816]
	ldrh	w11, [x20, #4272]
	stp	x8, x9, [x22]
	ldp	x9, x8, [x10]
	strh	w11, [x23, #340]
	mov	w10, #4292
	ldrh	w11, [x20, #4290]
	stp	x9, x8, [x26]
	add	x8, x20, x10
	ldrh	w9, [x20, #4308]
	mov	w10, #4310
	strh	w11, [x23, #358]
	ldr	x26, [sp, #32]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #376]
	ldp	x10, x9, [x10]
	str	x11, [sp, #13888]
	ldr	x11, [sp, #232]
	str	x8, [sp, #13880]
	ldrh	w8, [x20, #4326]
	stp	x10, x9, [x11]
	ldr	x9, [x20, #4336]
	mov	w10, #4346
	strh	w8, [x23, #394]
	ldr	x8, [x20, #4328]
	add	x10, x20, x10
	ldrh	w11, [x20, #4344]
	stp	x8, x9, [x26]
	ldp	x9, x8, [x10]
	strh	w11, [x23, #412]
	mov	w10, #4364
	ldrh	w11, [x20, #4362]
	stp	x9, x8, [x27]
	add	x8, x20, x10
	ldrh	w9, [x20, #4380]
	mov	w10, #4382
	strh	w11, [x23, #430]
	ldr	x27, [sp, #24]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #448]
	ldp	x10, x9, [x10]
	str	x11, [sp, #13960]
	ldr	x11, [sp, #224]
	str	x8, [sp, #13952]
	ldrh	w8, [x20, #4398]
	stp	x10, x9, [x11]
	ldr	x9, [x20, #4408]
	mov	w10, #4418
	strh	w8, [x23, #466]
	ldr	x8, [x20, #4400]
	add	x10, x20, x10
	ldrh	w11, [x20, #4416]
	stp	x8, x9, [x27]
	ldp	x9, x8, [x10]
	strh	w11, [x23, #484]
	mov	w10, #4436
	ldrh	w11, [x20, #4434]
	stp	x9, x8, [x28]
	add	x8, x20, x10
	ldrh	w9, [x20, #4452]
	mov	w10, #4454
	strh	w11, [x23, #502]
	ldr	x28, [sp, #8]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #520]
	ldp	x10, x9, [x10]
	str	x11, [sp, #14032]
	ldr	x11, [sp, #216]
	str	x8, [sp, #14024]
	ldrh	w8, [x20, #4470]
	stp	x10, x9, [x11]
	ldr	x9, [x20, #4480]
	mov	w10, #4490
	strh	w8, [x23, #538]
	ldr	x8, [x20, #4472]
	add	x10, x20, x10
	ldrh	w11, [x20, #4488]
	stp	x8, x9, [x12]
	ldp	x9, x8, [x10]
	strh	w11, [x23, #556]
	mov	w10, #4508
	ldrh	w11, [x20, #4506]
	stp	x9, x8, [x28]
	add	x8, x20, x10
	ldrh	w9, [x20, #4524]
	mov	w10, #4526
	strh	w11, [x23, #574]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #592]
	ldp	x10, x9, [x10]
	str	x11, [sp, #14104]
	ldr	x11, [sp, #208]
	str	x8, [sp, #14096]
	ldrh	w8, [x20, #4542]
	stp	x10, x9, [x11]
	ldr	x9, [x20, #4552]
	mov	w10, #4562
	strh	w8, [x23, #610]
	ldr	x8, [x20, #4544]
	add	x10, x20, x10
	ldrh	w11, [x20, #4560]
	stp	x8, x9, [x19]
	ldp	x9, x8, [x10]
	ldrh	w10, [x20, #4578]
	strh	w11, [x23, #628]
	stp	x9, x8, [x24]
	ldr	w8, [x20, #3928]
	strh	w10, [x23, #646]
	str	w8, [sp, #96]
	bl	memcpy
	mov	w8, #4580
	ldrh	w9, [x20, #4596]
	mov	w10, #4598
	add	x8, x20, x8
	add	x10, x20, x10
	add	x0, sp, #2, lsl #12
	ldp	x11, x8, [x8]
	strh	w9, [sp, #6066]
	ldp	x9, x10, [x10]
	add	x1, sp, #3, lsl #12
	add	x0, x0, #3384
	add	x1, x1, #584
	mov	w2, #648
	stur	x8, [x25, #98]
	ldrh	w8, [x20, #4614]
	stur	x9, [x25, #108]
	ldr	x9, [x20, #4616]
	stur	x10, [x25, #116]
	mov	w10, #4634
	strh	w8, [sp, #6084]
	ldr	x8, [x20, #4624]
	add	x10, x20, x10
	stur	x9, [x25, #126]
	ldrh	w9, [x20, #4632]
	stur	x8, [x25, #134]
	strh	w9, [sp, #6102]
	ldp	x8, x9, [x10]
	stur	x11, [x25, #90]
	mov	w11, #4652
	add	x10, x20, x11
	ldrh	w11, [x20, #4650]
	str	x8, [sp, #6104]
	str	x9, [sp, #6112]
	ldp	x8, x9, [x10]
	strh	w11, [sp, #6120]
	stur	x8, [x25, #162]
	ldrh	w8, [x20, #4668]
	stur	x9, [x25, #170]
	strh	w8, [sp, #6138]
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #2736
	add	x1, x1, #3384
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #2088
	add	x1, x1, #2736
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #4032
	add	x1, x1, #2088
	bl	memcpy
	mov	w8, #4324
	add	x9, sp, #288
	add	x1, sp, #2, lsl #12
	add	x0, x9, x8
	add	x1, x1, #4032
	mov	w2, #648
	bl	memcpy
	mov	w8, #4674
	ldrh	w9, [x20, #4690]
	mov	w10, #4692
	add	x8, x20, x8
	add	x10, x20, x10
	ldr	x24, [sp, #48]
	ldp	x11, x8, [x8]
	strh	w9, [x23, #16]
	ldp	x9, x10, [x10]
	ldr	x12, [sp, #72]
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #648
	str	x11, [sp, #13520]
	mov	w11, #4710
	add	x0, x0, #584
	str	x8, [sp, #13528]
	ldrh	w8, [x20, #4708]
	add	x1, x1, #1232
	stur	x9, [x23, #18]
	add	x9, x20, x11
	mov	w11, #4764
	stur	x10, [x23, #26]
	strh	w8, [x23, #34]
	ldp	x10, x8, [x9]
	ldrh	w9, [x20, #4726]
	stur	x8, [x23, #44]
	ldrh	w8, [x20, #4744]
	strh	w9, [x23, #52]
	ldr	x9, [x20, #4736]
	stur	x10, [x23, #36]
	mov	w10, #4746
	strh	w8, [x23, #70]
	ldr	x8, [x20, #4728]
	add	x10, x20, x10
	stur	x9, [x23, #62]
	ldrh	w9, [x20, #4762]
	stur	x8, [x23, #54]
	strh	w9, [x23, #88]
	ldp	x9, x8, [x10]
	add	x10, x20, x11
	mov	w11, #4782
	add	x11, x20, x11
	str	x8, [sp, #13600]
	ldrh	w8, [x20, #4780]
	str	x9, [sp, #13592]
	strh	w8, [x23, #106]
	ldp	x9, x8, [x10]
	mov	w10, #4818
	add	x10, x20, x10
	stur	x9, [x23, #90]
	stur	x8, [x23, #98]
	ldp	x9, x8, [x11]
	mov	w11, #4854
	stur	x9, [x23, #108]
	ldrh	w9, [x20, #4798]
	stur	x8, [x23, #116]
	ldr	x8, [x20, #4800]
	strh	w9, [x23, #124]
	ldr	x9, [x20, #4808]
	stur	x8, [x23, #126]
	ldrh	w8, [x20, #4816]
	stur	x9, [x23, #134]
	strh	w8, [x23, #142]
	ldp	x9, x8, [x10]
	mov	w10, #4836
	add	x10, x20, x10
	str	x9, [sp, #13664]
	ldrh	w9, [x20, #4834]
	str	x8, [sp, #13672]
	ldrh	w8, [x20, #4852]
	strh	w9, [x23, #160]
	strh	w8, [x23, #178]
	ldp	x8, x9, [x10]
	add	x10, x20, x11
	mov	w11, #4908
	stur	x9, [x23, #170]
	ldrh	w9, [x20, #4870]
	stur	x8, [x23, #162]
	strh	w9, [x23, #196]
	ldp	x9, x8, [x10]
	mov	w10, #4890
	add	x10, x20, x10
	stur	x8, [x23, #188]
	ldr	x8, [x20, #4872]
	stur	x9, [x23, #180]
	ldr	x9, [x20, #4880]
	stur	x8, [x23, #198]
	ldrh	w8, [x20, #4888]
	stur	x9, [x23, #206]
	ldrh	w9, [x20, #4906]
	strh	w8, [x23, #214]
	ldp	x10, x8, [x10]
	strh	w9, [x23, #232]
	add	x9, x20, x11
	mov	w11, #4926
	str	x8, [sp, #13744]
	ldrh	w8, [x20, #4924]
	str	x10, [sp, #13736]
	ldp	x9, x10, [x9]
	strh	w8, [x23, #250]
	add	x8, x20, x11
	ldr	x11, [sp, #240]
	stur	x10, [x23, #242]
	ldp	x8, x10, [x8]
	stur	x9, [x23, #234]
	ldrh	w9, [x20, #4942]
	strh	w9, [x23, #268]
	ldr	x9, [x20, #4952]
	stur	x8, [x23, #252]
	ldr	x8, [x20, #4944]
	str	x10, [x11, #8]
	mov	w10, #4962
	ldrh	w11, [x20, #4960]
	stp	x8, x9, [x24]
	add	x9, x20, x10
	ldrh	w8, [x20, #4978]
	mov	w10, #4980
	strh	w11, [x23, #286]
	ldr	x24, [sp, #88]
	ldp	x9, x11, [x9]
	add	x10, x20, x10
	strh	w8, [x23, #304]
	ldp	x10, x8, [x10]
	str	x11, [sp, #13816]
	mov	w11, #4998
	str	x9, [sp, #13808]
	add	x9, x20, x11
	ldrh	w11, [x20, #4996]
	stp	x10, x8, [x24]
	ldp	x9, x8, [x9]
	ldrh	w10, [x20, #5014]
	strh	w11, [x23, #322]
	ldrh	w11, [x20, #5032]
	stp	x9, x8, [x22]
	ldr	x8, [x20, #5024]
	ldr	x9, [x20, #5016]
	strh	w10, [x23, #340]
	mov	w10, #5034
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldrh	w9, [x20, #5050]
	mov	w10, #5052
	strh	w11, [x23, #358]
	ldr	x12, [sp, #232]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #376]
	ldp	x10, x9, [x10]
	str	x11, [sp, #13888]
	mov	w11, #5070
	str	x8, [sp, #13880]
	add	x8, x20, x11
	ldrh	w11, [x20, #5068]
	stp	x10, x9, [x12]
	ldp	x8, x9, [x8]
	ldrh	w10, [x20, #5086]
	ldr	x12, [sp, #64]
	strh	w11, [x23, #394]
	ldrh	w11, [x20, #5104]
	stp	x8, x9, [x26]
	ldr	x8, [x20, #5096]
	ldr	x9, [x20, #5088]
	strh	w10, [x23, #412]
	mov	w10, #5106
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldrh	w9, [x20, #5122]
	mov	w10, #5124
	strh	w11, [x23, #430]
	ldr	x12, [sp, #224]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #448]
	ldp	x10, x9, [x10]
	str	x11, [sp, #13960]
	mov	w11, #5142
	str	x8, [sp, #13952]
	add	x8, x20, x11
	ldrh	w11, [x20, #5140]
	stp	x10, x9, [x12]
	ldp	x8, x9, [x8]
	ldrh	w10, [x20, #5158]
	ldr	x12, [sp, #56]
	strh	w11, [x23, #466]
	ldrh	w11, [x20, #5176]
	stp	x8, x9, [x27]
	ldr	x8, [x20, #5168]
	ldr	x9, [x20, #5160]
	strh	w10, [x23, #484]
	mov	w10, #5178
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldrh	w9, [x20, #5194]
	mov	w10, #5196
	strh	w11, [x23, #502]
	ldp	x12, x13, [sp, #208]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #520]
	ldp	x10, x9, [x10]
	str	x11, [sp, #14032]
	mov	w11, #5214
	str	x8, [sp, #14024]
	add	x8, x20, x11
	ldrh	w11, [x20, #5212]
	stp	x10, x9, [x13]
	ldp	x8, x9, [x8]
	strh	w11, [x23, #538]
	ldr	x11, [sp, #200]
	ldrh	w10, [x20, #5230]
	stp	x8, x9, [x11]
	ldr	x8, [x20, #5240]
	ldr	x9, [x20, #5232]
	strh	w10, [x23, #556]
	mov	w10, #5250
	ldrh	w11, [x20, #5248]
	stp	x9, x8, [x28]
	add	x8, x20, x10
	ldrh	w9, [x20, #5266]
	mov	w10, #5268
	strh	w11, [x23, #574]
	ldp	x8, x11, [x8]
	add	x10, x20, x10
	strh	w9, [x23, #592]
	ldp	x10, x9, [x10]
	str	x11, [sp, #14104]
	mov	w11, #5286
	str	x8, [sp, #14096]
	add	x8, x20, x11
	ldrh	w11, [x20, #5284]
	stp	x10, x9, [x12]
	ldp	x8, x9, [x8]
	strh	w11, [x23, #610]
	ldrh	w10, [x20, #5302]
	ldr	x11, [sp, #80]
	stp	x8, x9, [x19]
	ldr	x8, [x20, #5312]
	ldr	x9, [x20, #5304]
	strh	w10, [x23, #628]
	ldrh	w10, [x20, #5320]
	stp	x9, x8, [x11]
	add	x8, x20, #3186
	ldr	w22, [x8, #1484]
	strh	w10, [x23, #646]
	bl	memcpy
	mov	w8, #5394
	mov	w9, #5322
	ldr	x12, [sp, #104]
	add	x8, x20, x8
	add	x9, x20, x9
	mov	w26, #5628
	ldp	x8, x10, [x8]
	add	x0, sp, #2, lsl #12
	ldp	x11, x9, [x9]
	add	x1, sp, #3, lsl #12
	add	x0, x0, #3384
	add	x1, x1, #584
	mov	w2, #648
	str	x10, [x12, #8]
	mov	w10, #5340
	rev	w19, w22
	add	x10, x20, x10
	stur	x9, [x25, #188]
	ldp	x9, x10, [x10]
	stur	x11, [x25, #180]
	ldrh	w11, [x20, #5338]
	stur	x8, [x25, #252]
	strh	w11, [sp, #6156]
	mov	w11, #5358
	stur	x9, [x25, #198]
	ldrh	w9, [x20, #5356]
	add	x11, x20, x11
	stur	x10, [x25, #206]
	strh	w9, [sp, #6174]
	ldp	x10, x9, [x11]
	ldrh	w11, [x20, #5374]
	str	x9, [sp, #6184]
	ldr	x9, [x20, #5376]
	str	x10, [sp, #6176]
	ldr	x10, [x20, #5384]
	stur	x9, [x25, #234]
	ldrh	w9, [x20, #5392]
	stur	x10, [x25, #242]
	mov	w10, #5412
	strh	w9, [sp, #6210]
	ldrh	w9, [x20, #5410]
	add	x10, x20, x10
	strh	w11, [sp, #6192]
	ldp	x11, x12, [sp, #112]
	strh	w9, [sp, #6228]
	ldp	x8, x9, [x10]
	mov	w10, #5430
	add	x10, x20, x10
	stp	x8, x9, [x11]
	ldrh	w8, [x20, #5428]
	ldrh	w9, [x20, #5446]
	ldrh	w11, [x20, #5464]
	strh	w8, [sp, #6246]
	strh	w9, [sp, #6264]
	ldp	x9, x8, [x10]
	mov	w10, #5466
	strh	w11, [sp, #6282]
	ldrh	w11, [x20, #5482]
	add	x10, x20, x10
	str	x8, [sp, #6256]
	ldr	x8, [x20, #5456]
	str	x9, [sp, #6248]
	ldr	x9, [x20, #5448]
	strh	w11, [sp, #6300]
	ldrh	w11, [x20, #5500]
	stp	x9, x8, [x12]
	ldp	x8, x10, [x10]
	ldp	x14, x12, [sp, #128]
	mov	w9, #5484
	add	x9, x20, x9
	strh	w11, [sp, #6318]
	ldrh	w11, [x20, #5536]
	stp	x8, x10, [x14]
	ldp	x9, x8, [x9]
	mov	w10, #5502
	strh	w11, [sp, #6354]
	ldrh	w11, [x20, #5554]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldrh	w9, [x20, #5518]
	ldp	x8, x10, [x8]
	strh	w11, [sp, #6372]
	ldp	x15, x12, [sp, #144]
	strh	w9, [sp, #6336]
	ldr	x9, [x20, #5528]
	ldrh	w11, [x20, #5572]
	str	x10, [sp, #6328]
	mov	w10, #5538
	str	x8, [sp, #6320]
	ldr	x8, [x20, #5520]
	add	x10, x20, x10
	strh	w11, [sp, #6390]
	ldrh	w11, [x20, #5608]
	stp	x8, x9, [x15]
	ldp	x9, x8, [x10]
	mov	w10, #5556
	strh	w11, [sp, #6426]
	ldrh	w11, [x20, #5626]
	add	x10, x20, x10
	stp	x9, x8, [x12]
	ldp	x9, x8, [x10]
	ldp	x13, x12, [sp, #160]
	mov	w10, #5574
	strh	w11, [sp, #6444]
	stp	x9, x8, [x13]
	add	x8, x20, x10
	ldrh	w9, [x20, #5590]
	ldp	x8, x10, [x8]
	strh	w9, [sp, #6408]
	ldr	x9, [x20, #5600]
	str	x10, [sp, #6400]
	mov	w10, #5610
	str	x8, [sp, #6392]
	ldr	x8, [x20, #5592]
	add	x10, x20, x10
	stp	x8, x9, [x12]
	ldp	x9, x8, [x10]
	ldp	x12, x11, [sp, #176]
	add	x10, x20, x26
	stp	x9, x8, [x12]
	ldp	x9, x8, [x10]
	ldrh	w10, [x20, #5644]
	stp	x9, x8, [x11]
	ldp	w9, w8, [sp, #96]
	strh	w10, [sp, #6462]
	rev	w20, w9
	rev	w25, w8
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #2736
	add	x1, x1, #3384
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #2088
	add	x1, x1, #2736
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #2, lsl #12
	mov	w2, #648
	add	x0, x0, #4032
	add	x1, x1, #2088
	bl	memcpy
	ldr	x8, [sp, #5936]
	add	x24, sp, #288
	ldr	x9, [sp, #5944]
	ldrh	w10, [sp, #5952]
	add	x1, sp, #1, lsl #12
	add	x22, x24, x26
	add	x0, sp, #288
	add	x1, x1, #2368
	mov	w2, #3168
	stp	x8, x9, [x22]
	strh	w10, [sp, #5932]
	bl	memcpy
	add	x1, sp, #2, lsl #12
	add	x0, x24, #3672
	mov	w2, #648
	add	x1, x1, #1440
	bl	memcpy
	mov	w8, #4976
	add	x1, sp, #2, lsl #12
	str	w25, [sp, #4608]
	add	x25, sp, #1, lsl #12
	add	x0, x24, x8
	add	x1, x1, #4032
	mov	w2, #648
	add	x25, x25, #2368
	str	w20, [sp, #5260]
	add	x20, sp, #288
	bl	memcpy
	add	x1, sp, #1, lsl #12
	add	x0, x20, #3168
	mov	w2, #504
	add	x1, x1, #1864
	str	w19, [sp, #5912]
	bl	memcpy
	ldp	x8, x9, [x22]
	add	x0, sp, #3, lsl #12
	ldrh	w10, [sp, #5932]
	ldr	x11, [sp, #192]
	add	x1, sp, #1, lsl #12
	add	x0, x0, #1232
	add	x1, x1, #2368
	mov	w2, #132
	str	x8, [sp, #6464]
	str	x9, [sp, #6472]
	ldp	x8, x9, [sp, #248]
	strh	w10, [sp, #6480]
	add	x10, sp, #248
	stur	x9, [x25, #26]
	ldur	x9, [x10, #18]
	stur	x8, [x25, #18]
	ldrh	w8, [sp, #264]
	stur	x9, [x25, #36]
	ldurh	w9, [x10, #34]
	strh	w8, [sp, #6498]
	ldur	x8, [x10, #26]
	adrp	x10, .Lanon.cb197ab33080babb539ef87787977ec7.5
	add	x10, x10, :lo12:.Lanon.cb197ab33080babb539ef87787977ec7.5
	strh	w9, [sp, #6516]
	ldr	x9, [x10, #32]
	stur	x8, [x25, #44]
	mov	w8, #12340
	strh	w8, [sp, #6558]
	stur	x9, [x25, #86]
	ldp	x8, x9, [x10]
	stur	x8, [x25, #54]
	stur	x9, [x25, #62]
	ldp	x8, x9, [x10, #16]
	stur	x8, [x25, #70]
	ldr	w8, [x11, #32]
	stur	x9, [x25, #78]
	str	w8, [sp, #6592]
	ldp	x9, x8, [x11]
	str	x8, [sp, #6568]
	ldp	x10, x8, [x11, #16]
	str	x9, [sp, #6560]
	str	x10, [sp, #6576]
	str	x8, [sp, #6584]
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #132
	add	x0, x0, #584
	add	x1, x1, #1232
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	add	x9, sp, #1, lsl #12
	mov	x8, xzr
	mov	w10, #6
	add	x9, x9, #2368
.LBB4_3:
	lsr	x13, x8, #3
	add	x14, x8, #2
	and	x18, x8, #0x6
	lsr	x16, x14, #3
	eor	x11, x18, #0x7
	eor	w18, w18, #0x6
	ldrb	w13, [x21, x13]
	and	w14, w14, #0x6
	add	x0, x8, #3
	ldrb	w16, [x21, x16]
	add	x15, x8, #4
	eor	w14, w14, #0x7
	lsr	w18, w13, w18
	lsr	x1, x0, #3
	lsr	x17, x15, #3
	lsr	w13, w13, w11
	lsr	w14, w16, w14
	bic	w16, w10, w0
	ldrb	w0, [x21, x1]
	and	w18, w18, #0x1
	ldrb	w17, [x21, x17]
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
	ldrb	w17, [x21, x17]
	ldrb	w15, [x21, x0]
	add	x0, x8, #7
	eor	w12, w12, #0x7
	lsr	x1, x0, #3
	orr	w13, w14, w13, lsl #2
	lsr	w14, w17, w16
	lsr	w12, w15, w12
	add	x18, x8, #8
	ldrb	w17, [x21, x1]
	lsr	x15, x18, #3
	add	x16, x8, #9
	bfxil	w13, w14, #0, #1
	ubfiz	w12, w12, #2, #1
	bic	w14, w10, w0
	lsr	x18, x16, #3
	lsr	w14, w17, w14
	mvn	w16, w16
	orr	w12, w12, w13, lsl #3
	ldrb	w13, [x21, x15]
	add	x8, x8, #10
	ubfiz	w14, w14, #1, #1
	ldrb	w15, [x21, x18]
	cmp	x8, #160
	and	x12, x12, #0x3fc
	lsr	x11, x13, x11
	and	x13, x16, #0x6
	orr	x12, x12, x14
	lsr	x13, x15, x13
	bfxil	x12, x11, #0, #1
	and	x11, x13, #0x1
	orr	x11, x11, x12, lsl #1
	str	x11, [x9], #8
	b.ne	.LBB4_3
	add	x11, sp, #2, lsl #12
	ldr	x10, [sp, #6568]
	ldr	x13, [sp, #6584]
	add	x11, x11, #1440
	ldr	x12, [sp, #6576]
	ldr	x14, [sp, #6552]
	ldrh	w8, [x11, #3260]
	ldrb	w9, [x11, #3262]
	mov	x20, xzr
	ldrb	w11, [x11, #3263]
	str	x10, [sp, #12336]
	mov	w28, #136
	lsl	x8, x8, #40
	ldr	x10, [sp, #6536]
	str	x13, [sp, #12352]
	and	x16, x11, #0x1f
	ldr	x13, [sp, #6512]
	str	x12, [sp, #12344]
	orr	x8, x8, x9, lsl #56
	ldr	x9, [sp, #6528]
	ldr	x12, [sp, #6544]
	str	x10, [sp, #12304]
	ldr	x10, [sp, #6464]
	and	x17, x8, #0xffff7fffffffffff
	str	x9, [sp, #12296]
	ldr	x9, [sp, #6560]
	rev	x15, x17
	ldr	x8, [sp, #6520]
	str	x13, [sp, #12280]
	bfi	x11, x15, #5, #59
	str	x9, [sp, #12328]
	ldr	x9, [sp, #6504]
	str	x8, [sp, #12288]
	add	x8, sp, #1, lsl #12
	str	x11, [sp, #12224]
	ldr	x11, [sp, #6496]
	add	x8, x8, #2368
	str	x9, [sp, #12272]
	ldr	x9, [sp, #6480]
	add	x19, x8, #200
	str	x11, [sp, #12264]
	add	x11, sp, #2, lsl #12
	mov	w8, #198
	add	x11, x11, #4032
	str	x12, [sp, #12312]
	ldr	x12, [sp, #6472]
	add	x13, x11, #8
	lsl	x11, x15, #5
	str	x14, [sp, #12320]
	ldr	x14, [sp, #6488]
	str	x10, [sp, #12232]
	lsl	w10, w16, #24
	str	x11, [sp, #192]
	add	x11, sp, #288
	str	x9, [sp, #12248]
	mov	w9, #3
	stp	x16, x15, [sp, #200]
	str	x12, [sp, #12240]
	str	x14, [sp, #12256]
	str	x17, [sp, #240]
	str	x13, [sp, #216]
	str	w10, [sp, #232]
.LBB4_5:
	ldr	x26, [x13, x20, lsl #3]
	madd	x22, x20, x8, x11
	add	x0, sp, #1, lsl #12
	add	x21, sp, #2, lsl #12
	add	x0, x0, #2368
	mov	w1, wzr
	orr	w8, w26, w20, lsl #10
	mov	w2, #344
	add	x21, x21, #1440
	strb	wzr, [x23]
	rev	w8, w8
	stur	x17, [x23, #1]
	strb	w9, [x23, #9]
	stur	w10, [x23, #10]
	stur	wzr, [x23, #14]
	stur	w8, [x23, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, sp, #248
	mov	w2, #18
	add	x0, x0, #2368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #22
	add	x0, x0, #2368
	add	x1, x1, #1232
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, x22, #180
	mov	w2, #18
	add	x0, x0, #2368
	str	x22, [sp, #224]
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #2088
	add	x1, x1, #2368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	mov	x27, xzr
.LBB4_6:
	mov	w8, #18
	ldr	x9, [sp, #224]
	mov	w11, #1
	madd	x8, x27, x8, x9
	ldrh	w12, [x21, #664]
	lsl	x11, x11, x27
	ldr	x9, [sp, #10280]
	ldr	x10, [sp, #10288]
	add	x0, sp, #1, lsl #12
	strh	w12, [x21, #1960]
	add	x12, sp, #2, lsl #12
	tst	x11, x26
	add	x12, x12, #3384
	str	x9, [sp, #11576]
	add	x0, x0, #2368
	str	x10, [sp, #11584]
	mov	w1, wzr
	mov	w2, #344
	csel	x9, x12, x8, eq
	csel	x8, x8, x12, eq
	strb	wzr, [x25, #3168]
	ldp	x10, x11, [x9]
	ldrh	w9, [x9, #16]
	mov	x24, x20
	strh	w9, [x21, #1312]
	str	x10, [sp, #10928]
	ldp	x10, x9, [x8]
	str	x11, [sp, #10936]
	ldrh	w8, [x8, #16]
	add	x11, sp, #2, lsl #12
	add	x11, x11, #2736
	stur	x9, [x11, #26]
	lsr	x9, x26, x27
	sturh	w8, [x11, #34]
	mov	w8, #9
	stur	x10, [x11, #18]
	sub	w8, w8, w27
	ldr	x10, [sp, #240]
	lsr	x9, x9, #1
	lsl	w8, w20, w8
	mov	w11, #3
	stur	x10, [x21, #1]
	add	w10, w27, #1
	orr	w8, w8, w9
	rev	w9, w10
	ldr	w10, [sp, #232]
	rev	w8, w8
	strb	w11, [x21, #9]
	stur	w10, [x21, #10]
	stur	w9, [x21, #14]
	stur	w8, [x21, #18]
	bl	memset
	ldr	x10, [sp, #6800]
	ldp	x8, x9, [sp, #248]
	ldrh	w11, [sp, #264]
	add	x22, x10, #18
	cmp	x22, #136
	stp	x8, x9, [x19]
	strh	w11, [x19, #16]
	str	x22, [sp, #6800]
	b.ne	.LBB4_8
	ldr	x9, [sp, #6664]
	ldr	x14, [sp, #6464]
	ldr	x10, [sp, #6672]
	ldr	x15, [sp, #6472]
	ldr	x8, [sp, #6680]
	ldr	x16, [sp, #6688]
	eor	x9, x14, x9
	ldr	x14, [sp, #6488]
	ldr	x12, [sp, #6696]
	eor	x10, x15, x10
	str	x9, [sp, #6464]
	ldr	x9, [sp, #6480]
	str	x10, [sp, #6472]
	ldr	x10, [sp, #6496]
	ldr	x13, [sp, #6704]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #6712]
	str	x8, [sp, #6480]
	ldr	x8, [sp, #6504]
	ldr	x15, [sp, #6720]
	str	x9, [sp, #6488]
	eor	x9, x10, x12
	ldr	x10, [sp, #6512]
	eor	x8, x8, x13
	ldr	x18, [sp, #6728]
	ldr	x12, [sp, #6520]
	ldr	x13, [sp, #6528]
	ldr	x14, [sp, #6736]
	ldr	x0, [sp, #6536]
	str	x8, [sp, #6504]
	eor	x8, x10, x11
	ldr	x16, [sp, #6744]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #2368
	str	x9, [sp, #6496]
	eor	x9, x12, x15
	ldr	x13, [sp, #6752]
	str	x8, [sp, #6512]
	ldr	x8, [sp, #6552]
	ldr	x12, [sp, #6544]
	ldr	x14, [sp, #6760]
	str	x9, [sp, #6520]
	eor	x8, x8, x13
	ldr	x9, [sp, #6560]
	str	x10, [sp, #6528]
	eor	x12, x12, x16
	ldr	x10, [sp, #6768]
	str	x11, [sp, #6536]
	eor	x9, x9, x14
	ldr	x11, [sp, #6568]
	ldr	x13, [sp, #6776]
	str	x8, [sp, #6552]
	ldr	x8, [sp, #6576]
	ldr	x17, [sp, #6592]
	eor	x10, x11, x10
	str	x12, [sp, #6544]
	ldr	x11, [sp, #6784]
	eor	x8, x8, x13
	str	x9, [sp, #6560]
	ldr	x9, [sp, #6584]
	ldr	x12, [sp, #6792]
	str	x8, [sp, #6576]
	eor	x9, x9, x11
	str	x10, [sp, #6568]
	eor	x8, x17, x12
	str	x9, [sp, #6584]
	str	x8, [sp, #6592]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #6800]
.LBB4_8:
	add	x20, sp, #2, lsl #12
	mov	w25, #22
	add	x20, x20, #1440
	b	.LBB4_10
.LBB4_9:
	sub	x25, x25, x21
	add	x20, x20, x21
	cbz	x25, .LBB4_14
.LBB4_10:
	sub	x8, x28, x22
	cmp	x25, x8
	csel	x21, x25, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB4_45
	cmp	x1, #137
	b.hs	.LBB4_45
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #6800]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #6800]
	b.ne	.LBB4_9
	ldr	x9, [sp, #6664]
	ldr	x14, [sp, #6464]
	ldr	x10, [sp, #6672]
	ldr	x15, [sp, #6472]
	ldr	x8, [sp, #6680]
	ldr	x16, [sp, #6688]
	eor	x9, x14, x9
	ldr	x14, [sp, #6488]
	ldr	x12, [sp, #6696]
	eor	x10, x15, x10
	str	x9, [sp, #6464]
	ldr	x9, [sp, #6480]
	str	x10, [sp, #6472]
	ldr	x10, [sp, #6496]
	ldr	x13, [sp, #6704]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #6712]
	str	x8, [sp, #6480]
	ldr	x8, [sp, #6504]
	ldr	x15, [sp, #6720]
	str	x9, [sp, #6488]
	eor	x9, x10, x12
	ldr	x10, [sp, #6512]
	eor	x8, x8, x13
	ldr	x18, [sp, #6728]
	ldr	x12, [sp, #6520]
	ldr	x13, [sp, #6528]
	ldr	x14, [sp, #6736]
	ldr	x0, [sp, #6536]
	str	x8, [sp, #6504]
	eor	x8, x10, x11
	ldr	x16, [sp, #6744]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #2368
	str	x9, [sp, #6496]
	eor	x9, x12, x15
	ldr	x13, [sp, #6752]
	str	x8, [sp, #6512]
	ldr	x8, [sp, #6552]
	ldr	x12, [sp, #6544]
	ldr	x14, [sp, #6760]
	str	x9, [sp, #6520]
	eor	x8, x8, x13
	ldr	x9, [sp, #6560]
	str	x10, [sp, #6528]
	eor	x12, x12, x16
	ldr	x10, [sp, #6768]
	str	x11, [sp, #6536]
	eor	x9, x9, x14
	ldr	x11, [sp, #6568]
	ldr	x13, [sp, #6776]
	str	x8, [sp, #6552]
	ldr	x8, [sp, #6576]
	ldr	x17, [sp, #6592]
	eor	x10, x11, x10
	str	x12, [sp, #6544]
	ldr	x11, [sp, #6784]
	eor	x8, x8, x13
	str	x9, [sp, #6560]
	ldr	x9, [sp, #6584]
	ldr	x12, [sp, #6792]
	str	x8, [sp, #6576]
	eor	x9, x9, x11
	str	x10, [sp, #6568]
	eor	x8, x17, x12
	str	x9, [sp, #6584]
	str	x8, [sp, #6592]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #6800]
	b	.LBB4_9
.LBB4_14:
	add	x20, sp, #2, lsl #12
	mov	w25, #36
	add	x20, x20, #2736
	b	.LBB4_16
.LBB4_15:
	sub	x25, x25, x21
	add	x20, x20, x21
	cbz	x25, .LBB4_20
.LBB4_16:
	sub	x8, x28, x22
	cmp	x25, x8
	csel	x21, x25, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB4_45
	cmp	x1, #137
	b.hs	.LBB4_45
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #6800]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #6800]
	b.ne	.LBB4_15
	ldr	x9, [sp, #6664]
	ldr	x14, [sp, #6464]
	ldr	x10, [sp, #6672]
	ldr	x15, [sp, #6472]
	ldr	x8, [sp, #6680]
	ldr	x16, [sp, #6688]
	eor	x9, x14, x9
	ldr	x14, [sp, #6488]
	ldr	x12, [sp, #6696]
	eor	x10, x15, x10
	str	x9, [sp, #6464]
	ldr	x9, [sp, #6480]
	str	x10, [sp, #6472]
	ldr	x10, [sp, #6496]
	ldr	x13, [sp, #6704]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #6712]
	str	x8, [sp, #6480]
	ldr	x8, [sp, #6504]
	ldr	x15, [sp, #6720]
	str	x9, [sp, #6488]
	eor	x9, x10, x12
	ldr	x10, [sp, #6512]
	eor	x8, x8, x13
	ldr	x18, [sp, #6728]
	ldr	x12, [sp, #6520]
	ldr	x13, [sp, #6528]
	ldr	x14, [sp, #6736]
	ldr	x0, [sp, #6536]
	str	x8, [sp, #6504]
	eor	x8, x10, x11
	ldr	x16, [sp, #6744]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #2368
	str	x9, [sp, #6496]
	eor	x9, x12, x15
	ldr	x13, [sp, #6752]
	str	x8, [sp, #6512]
	ldr	x8, [sp, #6552]
	ldr	x12, [sp, #6544]
	ldr	x14, [sp, #6760]
	str	x9, [sp, #6520]
	eor	x8, x8, x13
	ldr	x9, [sp, #6560]
	str	x10, [sp, #6528]
	eor	x12, x12, x16
	ldr	x10, [sp, #6768]
	str	x11, [sp, #6536]
	eor	x9, x9, x14
	ldr	x11, [sp, #6568]
	ldr	x13, [sp, #6776]
	str	x8, [sp, #6552]
	ldr	x8, [sp, #6576]
	ldr	x17, [sp, #6592]
	eor	x10, x11, x10
	str	x12, [sp, #6544]
	ldr	x11, [sp, #6784]
	eor	x8, x8, x13
	str	x9, [sp, #6560]
	ldr	x9, [sp, #6584]
	ldr	x12, [sp, #6792]
	str	x8, [sp, #6576]
	eor	x9, x9, x11
	str	x10, [sp, #6568]
	eor	x8, x17, x12
	str	x9, [sp, #6584]
	str	x8, [sp, #6592]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #6800]
	b	.LBB4_15
.LBB4_20:
	add	x0, sp, #3, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #200
	add	x0, x0, #1232
	add	x1, x1, #2368
	bl	memcpy
	cmp	x22, #137
	b.hs	.LBB4_46
	add	x0, sp, #3, lsl #12
	mov	x1, x19
	mov	x2, x22
	add	x0, x0, #584
	str	xzr, [sp, #13000]
	str	xzr, [sp, #12992]
	str	xzr, [sp, #12984]
	str	xzr, [sp, #12976]
	str	xzr, [sp, #12968]
	str	xzr, [sp, #12960]
	str	xzr, [sp, #12952]
	str	xzr, [sp, #12944]
	str	xzr, [sp, #12936]
	str	xzr, [sp, #12928]
	str	xzr, [sp, #12920]
	str	xzr, [sp, #12912]
	str	xzr, [sp, #12904]
	str	xzr, [sp, #12896]
	str	xzr, [sp, #12888]
	str	xzr, [sp, #12880]
	str	xzr, [sp, #12872]
	bl	memcpy
	add	x9, sp, #3, lsl #12
	add	x21, sp, #2, lsl #12
	ldr	x0, [sp, #13528]
	add	x9, x9, #584
	add	x21, x21, #1440
	ldrb	w8, [x9, x22]
	eor	w8, w8, #0x1
	strb	w8, [x9, x22]
	ldr	x8, [sp, #13520]
	ldr	x10, [sp, #12872]
	ldr	x11, [sp, #12880]
	ldr	x12, [sp, #12888]
	ldrb	w9, [x21, #3375]
	ldr	x13, [sp, #12896]
	eor	x8, x8, x10
	ldr	x10, [sp, #13536]
	eor	x11, x0, x11
	ldr	x0, [sp, #13544]
	ldr	x14, [sp, #12904]
	ldr	x15, [sp, #12912]
	str	x8, [sp, #13520]
	eor	x8, x10, x12
	ldr	x10, [sp, #13552]
	ldr	x12, [sp, #13560]
	eor	w9, w9, #0x80
	str	x11, [sp, #13528]
	eor	x11, x0, x13
	ldr	x16, [sp, #12920]
	ldr	x17, [sp, #12928]
	strb	w9, [x21, #3375]
	ldr	x9, [sp, #12936]
	ldr	x13, [sp, #13584]
	str	x8, [sp, #13536]
	eor	x8, x10, x14
	ldr	x10, [sp, #13568]
	str	x11, [sp, #13544]
	eor	x11, x12, x15
	ldr	x12, [sp, #13576]
	ldr	x14, [sp, #12960]
	str	x11, [sp, #13560]
	ldr	x11, [sp, #13608]
	str	x8, [sp, #13552]
	eor	x8, x10, x16
	eor	x12, x12, x17
	eor	x9, x13, x9
	ldr	x18, [sp, #12944]
	ldr	x1, [sp, #12952]
	ldr	x10, [sp, #13592]
	ldr	x13, [sp, #13600]
	str	x8, [sp, #13568]
	ldr	x8, [sp, #12968]
	str	x12, [sp, #13576]
	ldr	x12, [sp, #13616]
	eor	x11, x11, x14
	ldr	x14, [sp, #12976]
	str	x9, [sp, #13584]
	ldr	x9, [sp, #13624]
	eor	x10, x10, x18
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x10, [sp, #13592]
	ldr	x10, [sp, #12984]
	eor	x9, x9, x14
	str	x13, [sp, #13600]
	ldr	x12, [sp, #13632]
	ldr	x13, [sp, #12992]
	str	x11, [sp, #13608]
	ldr	x11, [sp, #13640]
	str	x8, [sp, #13616]
	ldr	x8, [sp, #13000]
	add	x0, sp, #3, lsl #12
	str	x9, [sp, #13624]
	ldr	x9, [sp, #13648]
	eor	x10, x12, x10
	eor	x11, x11, x13
	add	x0, x0, #1232
	str	x10, [sp, #13632]
	eor	x8, x9, x8
	str	x11, [sp, #13640]
	str	x8, [sp, #13648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #13536]
	ldr	x9, [sp, #13528]
	add	x27, x27, #1
	ldr	x10, [sp, #13520]
	add	x25, sp, #1, lsl #12
	cmp	x27, #10
	add	x25, x25, #2368
	mov	x20, x24
	str	x8, [sp, #12888]
	str	x9, [sp, #12880]
	str	x10, [sp, #12872]
	str	x10, [sp, #10280]
	str	x9, [sp, #10288]
	strh	w8, [x21, #664]
	b.ne	.LBB4_6
	mov	w8, #18
	add	x9, sp, #3, lsl #12
	ldr	x10, [sp, #10288]
	add	x9, x9, #1880
	madd	x8, x20, x8, x9
	ldrh	w11, [x21, #664]
	ldr	x9, [sp, #10280]
	str	x10, [sp, #6472]
	add	x20, x20, #1
	add	x22, sp, #2, lsl #12
	ldr	x17, [sp, #240]
	ldr	x13, [sp, #216]
	str	x9, [sp, #6464]
	cmp	x20, #16
	add	x22, x22, #1440
	strh	w11, [sp, #6480]
	stp	x9, x10, [x8]
	ldr	w10, [sp, #232]
	mov	w9, #3
	strh	w11, [x8, #16]
	mov	w8, #198
	add	x11, sp, #288
	b.ne	.LBB4_5
	add	x0, sp, #1, lsl #12
	mov	w8, #4
	mov	w1, wzr
	add	x0, x0, #2368
	mov	w2, #344
	add	x19, sp, #1, lsl #12
	strb	wzr, [x23]
	add	x19, x19, #2368
	stur	x17, [x23, #1]
	strb	w8, [x23, #9]
	stur	w10, [x23, #10]
	stur	xzr, [x23, #14]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, sp, #248
	mov	w2, #18
	add	x0, x0, #2368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #22
	add	x0, x0, #2368
	add	x1, x1, #1232
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #288
	add	x0, x0, #2368
	add	x1, x1, #1880
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #1, lsl #12
	sub	x0, x29, #40
	add	x1, x1, #2368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x20, [sp, #200]
	add	x0, sp, #1, lsl #12
	ldr	w4, [sp, #4608]
	add	x2, sp, #3, lsl #12
	add	x21, sp, #288
	add	x0, x0, #2368
	add	x1, sp, #248
	add	x2, x2, #1232
	sub	x3, x29, #40
	add	x5, x21, #3672
	str	xzr, [sp, #13520]
	str	x20, [sp, #13528]
	str	w8, [sp, #13536]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x25]
	cbz	w8, .LBB4_47
	ldur	x8, [x19, #37]
	ldur	x9, [x19, #45]
	add	x0, sp, #1, lsl #12
	ldurh	w10, [x19, #53]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #2368
	add	x1, sp, #248
	add	x2, x2, #1232
	add	x3, x3, #584
	add	x4, x21, #3168
	mov	w5, #5
	str	x8, [sp, #12872]
	str	x9, [sp, #12880]
	strh	w10, [x22, #3256]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #6464]
	ldr	x9, [sp, #6472]
	add	x0, sp, #1, lsl #12
	ldrh	w10, [sp, #6480]
	ldr	w4, [sp, #5260]
	add	x2, sp, #3, lsl #12
	stp	x8, x9, [x29, #-40]
	lsr	x8, x20, #5
	mov	w9, #1
	str	x9, [sp, #13520]
	and	w9, w20, #0x1f
	add	x0, x0, #2368
	str	x8, [sp, #13528]
	mov	w8, #4324
	add	x1, sp, #248
	add	x2, x2, #1232
	sub	x3, x29, #40
	add	x5, x21, x8
	strh	w10, [x23, #952]
	str	w9, [sp, #13536]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x25]
	cbz	w8, .LBB4_47
	ldur	x8, [x19, #37]
	ldur	x9, [x19, #45]
	add	x20, sp, #288
	ldurh	w10, [x19, #53]
	add	x0, sp, #1, lsl #12
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #2368
	add	x1, sp, #248
	add	x2, x2, #1232
	add	x3, x3, #584
	add	x4, x20, #3258
	mov	w5, #5
	str	x8, [sp, #12872]
	str	x9, [sp, #12880]
	strh	w10, [x22, #3256]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #6464]
	ldr	x9, [sp, #6472]
	add	x0, sp, #1, lsl #12
	ldrh	w10, [sp, #6480]
	ldr	w4, [sp, #5912]
	add	x2, sp, #3, lsl #12
	stp	x8, x9, [x29, #-40]
	ldr	x9, [sp, #192]
	mov	w8, #2
	str	x8, [sp, #13520]
	mov	w8, #4976
	add	x0, x0, #2368
	lsr	w9, w9, #10
	add	x1, sp, #248
	add	x2, x2, #1232
	sub	x3, x29, #40
	add	x5, x21, x8
	strh	w10, [x23, #952]
	str	xzr, [sp, #13528]
	str	w9, [sp, #13536]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x25]
	cbz	w8, .LBB4_47
	ldur	x8, [x19, #37]
	ldur	x9, [x19, #45]
	add	x0, sp, #1, lsl #12
	ldurh	w10, [x19, #53]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #2368
	add	x1, sp, #248
	add	x2, x2, #1232
	add	x3, x3, #584
	add	x4, x20, #3348
	mov	w5, #18
	str	x8, [sp, #12872]
	str	x9, [sp, #12880]
	strh	w10, [x22, #3256]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #6464]
	ldr	x9, [sp, #6472]
	ldrb	w10, [sp, #266]
	ldrh	w11, [sp, #6480]
	stp	x8, x9, [x29, #-40]
	ldrb	w8, [x23, #936]
	strh	w11, [x23, #952]
	cmp	w8, w10
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #937]
	ldrb	w9, [sp, #267]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #938]
	ldrb	w9, [sp, #268]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #939]
	ldrb	w9, [sp, #269]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #940]
	ldrb	w9, [sp, #270]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #941]
	ldrb	w9, [sp, #271]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #942]
	ldrb	w9, [sp, #272]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #943]
	ldrb	w9, [sp, #273]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #944]
	ldrb	w9, [sp, #274]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #945]
	ldrb	w9, [sp, #275]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #946]
	ldrb	w9, [sp, #276]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #947]
	ldrb	w9, [sp, #277]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #948]
	ldrb	w9, [sp, #278]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #949]
	ldrb	w9, [sp, #279]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #950]
	ldrb	w9, [sp, #280]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #951]
	ldrb	w9, [sp, #281]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #952]
	ldrb	w9, [sp, #282]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	ldrb	w8, [x23, #953]
	ldrb	w9, [sp, #283]
	cmp	w8, w9
	b.ne	.LBB4_47
	//APP
	//NO_APP
	mov	w0, #1
	b	.LBB4_48
.LBB4_45:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
	mov	x0, x22
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_46:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
	mov	x0, xzr
	mov	x1, x22
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_47:
	mov	x0, xzr
.LBB4_48:
	add	sp, sp, #3, lsl #12
	add	sp, sp, #2208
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
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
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
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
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
	adrp	x5, .Lanon.1e24427c903c6312a2929f47e2815145.6
	add	x5, x5, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.6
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
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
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
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
	mov	x0, xzr
	mov	x1, x20
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB11_4:
	adrp	x0, .Lanon.1e24427c903c6312a2929f47e2815145.12
	add	x0, x0, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.12
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.13
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.13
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
	sub	sp, sp, #1936
	ldr	xzr, [sp]
	ldp	x8, x9, [x1]
	add	x27, sp, #184
	ldrh	w10, [x1, #16]
	add	x26, sp, #832
	ldrb	w11, [x2]
	stp	x0, x5, [sp, #80]
	add	x0, sp, #184
	str	x8, [x27, #648]
	mov	w8, #7
	strh	w10, [sp, #848]
	strb	w8, [sp, #859]
	ldp	x8, x10, [x3]
	str	x9, [x27, #656]
	ldr	x9, [x2, #8]
	stp	x2, x1, [sp, #128]
	add	x1, sp, #832
	stp	xzr, x8, [x26, #32]
	ldr	w8, [x2, #16]
	rev	x9, x9
	str	x9, [sp, #8]
	mov	w2, #62
	rev	w8, w8
	stur	x9, [x26, #19]
	rev	w9, w4
	stp	w8, w11, [sp, #16]
	str	w8, [sp, #860]
	ldrh	w8, [x3, #16]
	strb	w11, [sp, #850]
	str	x10, [x26, #48]
	strh	w8, [sp, #888]
	stur	w9, [x26, #58]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	ldrb	w8, [sp, #184]
	ldrb	w9, [sp, #185]
	ldrb	w10, [sp, #186]
	ldrb	w25, [sp, #189]
	ldrb	w28, [sp, #191]
	ldrb	w30, [sp, #193]
	lsr	w16, w8, #4
	lsr	w11, w9, #4
	and	w13, w8, #0xf
	and	w12, w9, #0xf
	ldrb	w8, [sp, #187]
	lsr	w14, w10, #4
	and	w15, w10, #0xf
	add	w9, w16, w13
	add	w10, w11, w12
	str	w11, [sp, #124]
	lsr	x11, x8, #4
	add	w9, w9, w10
	add	w10, w14, w15
	str	w15, [sp, #76]
	and	x8, x8, #0xf
	add	w9, w9, w10
	ldrb	w15, [sp, #188]
	str	x8, [sp, #24]
	add	x9, x11, w9, uxtb
	and	x1, x25, #0xf
	ldrb	w10, [sp, #190]
	and	x6, x15, #0xf
	str	x11, [sp, #40]
	and	x2, x28, #0xf
	add	x8, x9, x8
	and	x7, x10, #0xf
	ldrb	w11, [sp, #192]
	add	x8, x8, x15, lsr #4
	stp	w13, w12, [sp, #108]
	and	x3, x30, #0xf
	and	x20, x11, #0xf
	ldrb	w12, [sp, #194]
	ldrb	w19, [sp, #195]
	add	x8, x8, x6
	ldrb	w13, [sp, #196]
	str	w14, [sp, #96]
	add	x8, x8, x25, lsr #4
	and	x21, x12, #0xf
	and	x4, x19, #0xf
	and	x23, x13, #0xf
	ldrb	w14, [sp, #198]
	str	w16, [sp, #60]
	add	x8, x8, x1
	ldrb	w22, [sp, #200]
	add	x8, x8, x10, lsr #4
	and	x24, x14, #0xf
	and	x0, x22, #0xf
	add	x8, x8, x7
	add	x8, x8, x28, lsr #4
	add	x8, x8, x2
	add	x8, x8, x11, lsr #4
	add	x8, x8, x20
	add	x8, x8, x30, lsr #4
	add	x8, x8, x3
	add	x8, x8, x12, lsr #4
	add	x8, x8, x21
	add	x8, x8, x19, lsr #4
	add	x8, x8, x4
	add	x9, x8, x13, lsr #4
	ldrb	w8, [sp, #197]
	add	x9, x9, x23
	and	x5, x8, #0xf
	add	x9, x9, x8, lsr #4
	add	x9, x9, x5
	add	x16, x9, x14, lsr #4
	ldrb	w9, [sp, #199]
	add	x16, x16, x24
	and	x18, x9, #0xf
	and	x17, x9, #0xf
	add	x16, x16, x9, lsr #4
	str	x17, [sp, #32]
	add	x16, x16, x18
	and	x18, x22, #0xf
	add	x17, x16, x22, lsr #4
	ldrb	w16, [sp, #201]
	str	x18, [sp, #48]
	add	x17, x17, x0
	and	x0, x16, #0xf
	and	x18, x16, #0xf
	add	x17, x17, x16, lsr #4
	str	x18, [sp, #64]
	add	x17, x17, x0
	cmp	x17, #340
	b.ne	.LBB12_21
	ldr	w17, [sp, #60]
	lsr	x10, x10, #4
	lsr	x8, x8, #4
	lsr	x15, x15, #4
	strb	w21, [sp, #169]
	mov	w21, #136
	strb	w17, [sp, #148]
	ldr	w17, [sp, #108]
	strb	w10, [sp, #160]
	lsr	x10, x11, #4
	lsr	x11, x30, #4
	strb	w17, [sp, #149]
	ldr	w17, [sp, #124]
	strb	w10, [sp, #164]
	lsr	x10, x12, #4
	mov	x12, xzr
	strb	w17, [sp, #150]
	ldr	w17, [sp, #112]
	strb	w11, [sp, #166]
	lsr	x11, x19, #4
	strb	w8, [sp, #174]
	lsr	x8, x9, #4
	lsr	x9, x22, #4
	strb	w17, [sp, #151]
	ldr	w17, [sp, #96]
	strb	w10, [sp, #168]
	lsr	x10, x13, #4
	mov	w13, #18
	strb	w11, [sp, #170]
	ldr	x11, [sp, #128]
	strb	w8, [sp, #178]
	ldr	x8, [sp, #32]
	strb	w17, [sp, #152]
	ldr	w17, [sp, #76]
	strb	w10, [sp, #172]
	lsr	x10, x14, #4
	strb	w8, [sp, #179]
	ldr	x8, [x11, #8]
	strb	w17, [sp, #153]
	ldr	x17, [sp, #40]
	strb	w10, [sp, #176]
	ldr	w10, [x11, #16]
	rev	x8, x8
	strb	w17, [sp, #154]
	ldr	x17, [sp, #24]
	ldrb	w11, [x11]
	str	x8, [sp, #112]
	rev	w8, w10
	add	x10, sp, #148
	str	w8, [sp, #108]
	add	x8, sp, #184
	strb	w17, [sp, #155]
	lsr	x17, x25, #4
	add	x22, x8, #200
	strb	w15, [sp, #156]
	lsr	x15, x28, #4
	ldr	x8, [sp, #64]
	strb	w9, [sp, #180]
	lsr	x9, x16, #4
	add	x28, sp, #1568
	str	w11, [sp, #124]
	ldr	x11, [sp, #48]
	strb	w6, [sp, #157]
	strb	w17, [sp, #158]
	strb	w1, [sp, #159]
	strb	w7, [sp, #161]
	strb	w15, [sp, #162]
	strb	w2, [sp, #163]
	strb	w20, [sp, #165]
	strb	w3, [sp, #167]
	strb	w4, [sp, #171]
	strb	w23, [sp, #173]
	strb	w5, [sp, #175]
	strb	w24, [sp, #177]
	strb	w11, [sp, #181]
	strb	w9, [sp, #182]
	strb	w8, [sp, #183]
	b	.LBB12_3
.LBB12_2:
	ldr	x12, [sp, #96]
	add	x9, sp, #832
	mov	w13, #18
	ldr	x8, [x26, #680]
	ldr	x10, [x26, #688]
	ldrh	w11, [sp, #1528]
	madd	x9, x12, x13, x9
	add	x12, x12, #1
	stp	x8, x10, [sp, #184]
	cmp	x12, #36
	strh	w11, [sp, #200]
	stp	x8, x10, [x9]
	add	x10, sp, #148
	strh	w11, [x9, #16]
	b.eq	.LBB12_24
.LBB12_3:
	ldr	x8, [sp, #88]
	ldrb	w19, [x10, x12]
	str	x12, [sp, #96]
	madd	x8, x12, x13, x8
	cmp	x19, #14
	ldp	x9, x10, [x8]
	ldrh	w8, [x8, #16]
	strh	w8, [sp, #1528]
	str	x9, [x26, #680]
	str	x10, [x26, #688]
	b.hi	.LBB12_2
	ldr	x8, [sp, #96]
	rev	w8, w8
	str	w8, [sp, #128]
.LBB12_5:
	ldr	x8, [x26, #680]
	ldr	x9, [x26, #688]
	add	x0, sp, #184
	ldrh	w10, [sp, #1528]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [x26, #704]
	str	x9, [x26, #712]
	ldp	w8, w9, [sp, #124]
	strh	w10, [sp, #1552]
	str	x19, [x26, #728]
	strb	w8, [sp, #1568]
	ldr	x8, [sp, #112]
	strb	wzr, [sp, #1577]
	stur	x8, [x28, #1]
	ldr	w8, [sp, #108]
	stur	w9, [x28, #14]
	stur	w8, [x28, #10]
	rev	w8, w19
	stur	w8, [x28, #18]
	bl	memset
	ldr	x11, [sp, #136]
	ldr	x10, [x27, #336]
	ldp	x8, x9, [x11]
	ldrh	w11, [x11, #16]
	add	x24, x10, #18
	cmp	x24, #136
	strh	w11, [x22, #16]
	stp	x8, x9, [x22]
	str	x24, [x27, #336]
	b.ne	.LBB12_7
	ldp	x8, x9, [x27, #200]
	ldr	x1, [x27, #280]
	ldp	x16, x0, [sp, #184]
	ldp	x10, x11, [x27, #216]
	ldp	x12, x13, [x27, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [sp, #200]
	stp	x8, x9, [sp, #184]
	ldp	x14, x15, [x27, #248]
	ldp	x17, x18, [x27, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	add	x0, sp, #184
	ldp	x9, x11, [sp, #216]
	stp	x8, x10, [sp, #200]
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [sp, #232]
	stp	x8, x10, [sp, #216]
	ldp	x13, x10, [sp, #264]
	eor	x8, x9, x14
	ldp	x12, x9, [sp, #248]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [sp, #232]
	ldp	x14, x8, [x27, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [sp, #248]
	ldp	x11, x12, [x27, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x27, #304]
	stp	x13, x10, [sp, #264]
	eor	x8, x11, x8
	ldp	x11, x10, [x27, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x27, #96]
	ldp	x13, x8, [x27, #320]
	eor	x9, x11, x9
	ldr	x11, [x27, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x27, #112]
	str	x8, [x27, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x24, xzr
	str	xzr, [x27, #336]
.LBB12_7:
	add	x19, x19, #1
	add	x23, sp, #1568
	mov	w20, #22
	b	.LBB12_9
.LBB12_8:
	sub	x20, x20, x25
	add	x23, x23, x25
	cbz	x20, .LBB12_13
.LBB12_9:
	sub	x8, x21, x24
	cmp	x20, x8
	csel	x25, x20, x8, lo
	add	x1, x25, x24
	cmp	x1, x24
	b.lo	.LBB12_23
	cmp	x1, #137
	b.hs	.LBB12_23
	add	x0, x22, x24
	mov	x1, x23
	mov	x2, x25
	bl	memcpy
	ldr	x8, [x27, #336]
	add	x24, x8, x25
	cmp	x24, #136
	str	x24, [x27, #336]
	b.ne	.LBB12_8
	ldp	x8, x9, [x27, #200]
	ldr	x1, [x27, #280]
	ldp	x16, x0, [sp, #184]
	ldp	x10, x11, [x27, #216]
	ldp	x12, x13, [x27, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [sp, #200]
	stp	x8, x9, [sp, #184]
	ldp	x14, x15, [x27, #248]
	ldp	x17, x18, [x27, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	add	x0, sp, #184
	ldp	x9, x11, [sp, #216]
	stp	x8, x10, [sp, #200]
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [sp, #232]
	stp	x8, x10, [sp, #216]
	ldp	x13, x10, [sp, #264]
	eor	x8, x9, x14
	ldp	x12, x9, [sp, #248]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [sp, #232]
	ldp	x14, x8, [x27, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [sp, #248]
	ldp	x11, x12, [x27, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x27, #304]
	stp	x13, x10, [sp, #264]
	eor	x8, x11, x8
	ldp	x11, x10, [x27, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x27, #96]
	ldp	x13, x8, [x27, #320]
	eor	x9, x11, x9
	ldr	x11, [x27, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x27, #112]
	str	x8, [x27, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x24, xzr
	str	xzr, [x27, #336]
	b	.LBB12_8
.LBB12_13:
	add	x23, sp, #1536
	mov	w20, #18
	b	.LBB12_15
.LBB12_14:
	sub	x20, x20, x25
	add	x23, x23, x25
	cbz	x20, .LBB12_19
.LBB12_15:
	sub	x8, x21, x24
	cmp	x20, x8
	csel	x25, x20, x8, lo
	add	x1, x25, x24
	cmp	x1, x24
	b.lo	.LBB12_23
	cmp	x1, #137
	b.hs	.LBB12_23
	add	x0, x22, x24
	mov	x1, x23
	mov	x2, x25
	bl	memcpy
	ldr	x8, [x27, #336]
	add	x24, x8, x25
	cmp	x24, #136
	str	x24, [x27, #336]
	b.ne	.LBB12_14
	ldp	x8, x9, [x27, #200]
	ldr	x1, [x27, #280]
	ldp	x16, x0, [sp, #184]
	ldp	x10, x11, [x27, #216]
	ldp	x12, x13, [x27, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [sp, #200]
	stp	x8, x9, [sp, #184]
	ldp	x14, x15, [x27, #248]
	ldp	x17, x18, [x27, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	add	x0, sp, #184
	ldp	x9, x11, [sp, #216]
	stp	x8, x10, [sp, #200]
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [sp, #232]
	stp	x8, x10, [sp, #216]
	ldp	x13, x10, [sp, #264]
	eor	x8, x9, x14
	ldp	x12, x9, [sp, #248]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [sp, #232]
	ldp	x14, x8, [x27, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [sp, #248]
	ldp	x11, x12, [x27, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x27, #304]
	stp	x13, x10, [sp, #264]
	eor	x8, x11, x8
	ldp	x11, x10, [x27, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x27, #96]
	ldp	x13, x8, [x27, #320]
	eor	x9, x11, x9
	ldr	x11, [x27, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x27, #112]
	str	x8, [x27, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x24, xzr
	str	xzr, [x27, #336]
	b	.LBB12_14
.LBB12_19:
	add	x0, sp, #1592
	add	x1, sp, #184
	mov	w2, #200
	bl	memcpy
	cmp	x24, #137
	b.hs	.LBB12_25
	sub	x0, x29, #144
	mov	x1, x22
	mov	x2, x24
	stp	xzr, xzr, [x28, #344]
	stp	xzr, xzr, [x28, #328]
	stp	xzr, xzr, [x28, #312]
	stp	xzr, xzr, [x28, #296]
	stp	xzr, xzr, [x28, #280]
	stp	xzr, xzr, [x28, #264]
	stp	xzr, xzr, [x28, #248]
	stp	xzr, xzr, [x28, #232]
	str	xzr, [x28, #224]
	bl	memcpy
	sub	x9, x29, #144
	ldrb	w8, [x9, x24]
	eor	w8, w8, #0x1
	strb	w8, [x9, x24]
	ldp	x8, x0, [x28, #24]
	ldurb	w9, [x29, #-9]
	ldp	x10, x11, [x28, #224]
	ldr	x1, [x28, #304]
	ldp	x12, x13, [x28, #240]
	eor	w9, w9, #0x80
	ldp	x14, x15, [x28, #256]
	sturb	w9, [x29, #-9]
	eor	x8, x8, x10
	eor	x11, x0, x11
	ldp	x10, x0, [x28, #40]
	stp	x8, x11, [x28, #24]
	ldp	x16, x17, [x28, #272]
	ldp	x9, x18, [x28, #288]
	eor	x8, x10, x12
	ldp	x10, x12, [x28, #56]
	eor	x11, x0, x13
	add	x0, sp, #1592
	stp	x8, x11, [x28, #40]
	eor	x8, x10, x14
	eor	x11, x12, x15
	ldp	x10, x12, [x28, #72]
	stp	x8, x11, [x28, #56]
	eor	x8, x10, x16
	ldp	x13, x10, [x28, #88]
	eor	x12, x12, x17
	stp	x8, x12, [x28, #72]
	ldp	x14, x8, [x28, #312]
	eor	x9, x13, x9
	ldp	x13, x11, [x28, #104]
	eor	x10, x10, x18
	stp	x9, x10, [x28, #88]
	ldp	x12, x9, [x28, #120]
	eor	x11, x11, x14
	ldp	x14, x10, [x28, #328]
	eor	x13, x13, x1
	eor	x8, x12, x8
	stp	x13, x11, [x28, #104]
	eor	x9, x9, x14
	ldp	x12, x11, [x28, #136]
	stp	x8, x9, [x28, #120]
	ldp	x13, x8, [x28, #344]
	ldr	x9, [x28, #152]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	stp	x10, x11, [x28, #136]
	str	x8, [x28, #152]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldp	x9, x8, [x28, #32]
	cmp	x19, #15
	ldr	x10, [x28, #24]
	stp	x9, x8, [x28, #232]
	ldurh	w8, [x29, #-128]
	str	x10, [x26, #680]
	str	x9, [x26, #688]
	strh	w8, [sp, #1528]
	b.ne	.LBB12_5
	b	.LBB12_2
.LBB12_21:
	ldr	x8, [sp, #80]
	strb	wzr, [x8]
.LBB12_22:
	add	sp, sp, #1936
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
.LBB12_23:
	.cfi_restore_state
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
	mov	x0, x24
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB12_24:
	add	x0, sp, #184
	add	x1, sp, #832
	mov	w2, #648
	bl	memcpy
	ldr	w8, [sp, #20]
	mov	w19, #1
	add	x0, sp, #832
	mov	w1, wzr
	mov	w2, #344
	strb	w19, [sp, #1601]
	strb	w8, [sp, #1592]
	ldr	x8, [sp, #8]
	stur	xzr, [x28, #38]
	stur	x8, [x28, #25]
	ldr	w8, [sp, #16]
	stur	w8, [x28, #34]
	bl	memset
	ldr	x1, [sp, #136]
	add	x0, sp, #832
	mov	w2, #18
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #832
	add	x1, sp, #1592
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #832
	add	x1, sp, #184
	mov	w2, #648
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1480
	add	x1, sp, #832
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldr	w8, [sp, #180]
	ldur	x9, [sp, #148]
	ldur	x10, [sp, #156]
	ldr	x11, [sp, #80]
	str	w8, [sp, #864]
	ldur	x8, [sp, #164]
	stp	x9, x10, [x26]
	ldur	x9, [sp, #172]
	ldr	x10, [x26, #656]
	strb	w19, [x11]
	stp	x8, x9, [x26, #16]
	ldr	x8, [x26, #648]
	ldrh	w9, [sp, #1496]
	stur	x10, [x26, #44]
	stur	x8, [x26, #36]
	ldp	x10, x8, [x26, #16]
	strh	w9, [sp, #884]
	stur	x8, [x11, #25]
	ldp	x9, x8, [x26]
	stur	x10, [x11, #17]
	stur	x9, [x11, #1]
	ldp	x10, x9, [x26, #32]
	stur	x8, [x11, #9]
	ldur	x8, [x26, #46]
	stur	x8, [x11, #47]
	stur	x9, [x11, #41]
	stur	x10, [x11, #33]
	b	.LBB12_22
.LBB12_25:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
	mov	x0, xzr
	mov	x1, x24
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

	.type	.Lanon.1e24427c903c6312a2929f47e2815145.6,@object
	.section	.rodata..Lanon.1e24427c903c6312a2929f47e2815145.6,"a",@progbits
	.p2align	3, 0x0
.Lanon.1e24427c903c6312a2929f47e2815145.6:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.1e24427c903c6312a2929f47e2815145.6, 192

	.type	.Lanon.1e24427c903c6312a2929f47e2815145.9,@object
	.section	.rodata.str1.1,"aMS",@progbits,1
.Lanon.1e24427c903c6312a2929f47e2815145.9:
	.asciz	"crates/keccak256/src/lib.rs"
	.size	.Lanon.1e24427c903c6312a2929f47e2815145.9, 28

	.type	.Lanon.1e24427c903c6312a2929f47e2815145.12,@object
	.section	.rodata..Lanon.1e24427c903c6312a2929f47e2815145.12,"a",@progbits
.Lanon.1e24427c903c6312a2929f47e2815145.12:
	.ascii	"a final block holds fewer than RATE message bytes"
	.size	.Lanon.1e24427c903c6312a2929f47e2815145.12, 49

	.type	.Lanon.1e24427c903c6312a2929f47e2815145.13,@object
	.section	.data.rel.ro..Lanon.1e24427c903c6312a2929f47e2815145.13,"aw",@progbits
	.p2align	3, 0x0
.Lanon.1e24427c903c6312a2929f47e2815145.13:
	.xword	.Lanon.1e24427c903c6312a2929f47e2815145.9
	.asciz	"\033\000\000\000\000\000\000\000\211\000\000\000\005\000\000"
	.size	.Lanon.1e24427c903c6312a2929f47e2815145.13, 24

	.type	.Lanon.1e24427c903c6312a2929f47e2815145.23,@object
	.section	.data.rel.ro..Lanon.1e24427c903c6312a2929f47e2815145.23,"aw",@progbits
	.p2align	3, 0x0
.Lanon.1e24427c903c6312a2929f47e2815145.23:
	.xword	.Lanon.1e24427c903c6312a2929f47e2815145.9
	.asciz	"\033\000\000\000\000\000\000\000\260\000\000\000\025\000\000"
	.size	.Lanon.1e24427c903c6312a2929f47e2815145.23, 24

	.type	.Lanon.1e24427c903c6312a2929f47e2815145.24,@object
	.section	.data.rel.ro..Lanon.1e24427c903c6312a2929f47e2815145.24,"aw",@progbits
	.p2align	3, 0x0
.Lanon.1e24427c903c6312a2929f47e2815145.24:
	.xword	.Lanon.1e24427c903c6312a2929f47e2815145.9
	.asciz	"\033\000\000\000\000\000\000\000\275\000\000\0002\000\000"
	.size	.Lanon.1e24427c903c6312a2929f47e2815145.24, 24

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
