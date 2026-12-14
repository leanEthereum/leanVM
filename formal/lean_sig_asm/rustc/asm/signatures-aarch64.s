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
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp]
	sub	sp, sp, #864
	ldp	x8, x9, [x0]
	add	x24, sp, #3, lsl #12
	ldr	w10, [x0, #16]
	add	x22, sp, #1, lsl #12
	mov	x20, x2
	add	x24, x24, #3776
	add	x22, x22, #3424
	add	x19, sp, #120
	stp	x1, x8, [sp, #72]
	ldur	x8, [x0, #20]
	add	x21, x2, #120
	str	x9, [sp, #88]
	ldur	x9, [x0, #28]
	mov	w23, #220
	stur	x8, [sp, #100]
	ldr	w8, [x0, #36]
	stur	x9, [sp, #108]
	str	w8, [sp, #116]
	ldp	x9, x8, [x2]
	str	w10, [sp, #96]
	str	x9, [sp, #6896]
	ldr	w9, [x2, #16]
	str	x8, [sp, #6904]
	str	w9, [sp, #6912]
.LBB4_1:
	ldp	x8, x9, [x21, #-80]
	add	x1, sp, #3, lsl #12
	ldur	w10, [x21, #-64]
	add	x0, sp, #120
	add	x1, x1, #3776
	mov	w2, #200
	str	x8, [sp, #16064]
	ldur	x8, [x21, #-60]
	str	x9, [sp, #16072]
	ldur	x9, [x21, #-52]
	stur	x8, [x24, #20]
	ldur	w8, [x21, #-44]
	stur	x9, [x24, #28]
	stur	w8, [x24, #36]
	ldp	x9, x8, [x21, #-40]
	str	w10, [sp, #16080]
	ldur	w10, [x21, #-24]
	stp	x9, x8, [x24, #40]
	ldur	w8, [x21, #-4]
	ldur	x9, [x21, #-12]
	stur	w10, [x24, #56]
	ldur	x10, [x21, #20]
	stur	w8, [x24, #76]
	ldur	x8, [x21, #-20]
	stur	x9, [x24, #68]
	ldr	w9, [x21, #16]
	stur	x8, [x24, #60]
	stur	w9, [x24, #96]
	ldp	x9, x8, [x21]
	stur	x10, [x24, #100]
	stp	x9, x8, [x24, #80]
	ldr	w9, [x21, #36]
	ldur	x8, [x21, #28]
	stur	w9, [x24, #116]
	ldp	x10, x9, [x21, #40]
	stur	x8, [x24, #108]
	ldr	w8, [x21, #56]
	stp	x10, x9, [x24, #120]
	ldur	x9, [x21, #68]
	ldur	x10, [x21, #60]
	stur	w8, [x24, #136]
	ldr	w8, [x21, #76]
	stur	x9, [x24, #148]
	stur	x10, [x24, #140]
	ldp	x10, x9, [x21, #80]
	stur	w8, [x24, #156]
	ldr	w8, [x21, #96]
	stur	w8, [x24, #176]
	ldr	w8, [x21, #116]
	stp	x10, x9, [x24, #160]
	ldur	x9, [x21, #108]
	ldur	x10, [x21, #100]
	stur	w8, [x24, #196]
	stur	x9, [x24, #188]
	stur	x10, [x24, #180]
	bl	memcpy
	ldur	x8, [x21, #-100]
	ldur	x9, [x21, #-92]
	add	x0, sp, #3, lsl #12
	ldur	w10, [x21, #-84]
	add	x0, x0, #3776
	add	x1, sp, #120
	mov	w2, #220
	stp	x8, x9, [x19, #200]
	stur	w10, [x19, #216]
	bl	memcpy
	add	x8, x22, x23
	add	x1, sp, #3, lsl #12
	mov	w2, #220
	sub	x0, x8, #220
	add	x1, x1, #3776
	bl	memcpy
	add	x23, x23, #220
	add	x21, x21, #220
	cmp	x23, #3960
	b.ne	.LBB4_1
	add	x8, sp, #1, lsl #12
	mov	w1, wzr
	mov	w2, #500
	add	x8, x8, #2824
	add	x0, x8, #100
	bl	memset
	add	x8, x20, #3764
	ldr	w9, [x20, #3780]
	ldr	w11, [x20, #3900]
	ldp	x10, x8, [x8]
	add	x22, sp, #120
	str	w9, [sp, #136]
	ldr	x9, [x20, #3784]
	add	x12, x22, #340
	str	w11, [sp, #256]
	ldr	w11, [x20, #3960]
	add	x0, sp, #3, lsl #12
	stp	x10, x8, [sp, #120]
	ldr	x10, [x20, #3792]
	add	x8, x20, #3804
	stur	x9, [sp, #140]
	ldr	w9, [x20, #3800]
	add	x0, x0, #3776
	stur	x10, [sp, #148]
	ldp	x10, x8, [x8]
	str	w9, [sp, #156]
	add	x1, sp, #120
	mov	w2, #800
	ldr	w9, [x20, #3820]
	str	w11, [sp, #316]
	ldr	w11, [x20, #4000]
	stp	x10, x8, [sp, #160]
	add	x10, x20, #3844
	ldr	w8, [x20, #3840]
	str	w9, [sp, #176]
	ldr	x9, [x20, #3832]
	str	w8, [sp, #196]
	ldr	x8, [x20, #3824]
	stur	x9, [sp, #188]
	stur	x8, [sp, #180]
	ldp	x8, x9, [x10]
	ldr	x10, [x20, #3864]
	str	w11, [sp, #356]
	add	x11, x22, #260
	stp	x8, x9, [sp, #200]
	ldr	x8, [x20, #3872]
	ldr	w9, [x20, #3860]
	stur	x10, [x19, #100]
	add	x10, x20, #3884
	stur	x8, [x19, #108]
	ldr	w8, [x20, #3880]
	str	w9, [sp, #216]
	str	w8, [sp, #236]
	ldp	x9, x8, [x10]
	ldr	w10, [x20, #3920]
	stp	x9, x8, [sp, #240]
	ldr	x9, [x20, #3904]
	ldr	x8, [x20, #3912]
	str	w10, [sp, #276]
	add	x10, x20, #3924
	stur	x9, [x19, #140]
	ldp	x10, x9, [x10]
	stur	x8, [x19, #148]
	ldr	w8, [x20, #3940]
	stp	x10, x9, [sp, #280]
	ldr	x9, [x20, #3944]
	add	x10, x20, #3964
	str	w8, [sp, #296]
	ldr	x8, [x20, #3952]
	stur	x9, [x19, #180]
	ldp	x10, x9, [x10]
	stur	x8, [x19, #188]
	ldr	w8, [x20, #3980]
	stp	x10, x9, [sp, #320]
	ldr	x9, [x20, #3984]
	add	x10, x20, #4004
	str	w8, [sp, #336]
	ldr	x8, [x20, #3992]
	stur	x9, [x19, #220]
	ldp	x10, x9, [x10]
	stur	x8, [x19, #228]
	ldr	w8, [x20, #4020]
	str	w8, [sp, #376]
	ldr	x8, [x20, #4032]
	stp	x10, x9, [sp, #360]
	ldr	x9, [x20, #4024]
	ldr	w10, [x20, #4040]
	stp	x9, x8, [x11]
	add	x8, x20, #4044
	ldr	w9, [x20, #4060]
	str	w10, [sp, #396]
	ldp	x8, x10, [x8]
	str	w9, [sp, #416]
	ldr	x9, [x20, #4072]
	add	x11, x22, #300
	stp	x8, x10, [sp, #400]
	ldr	x8, [x20, #4064]
	ldr	w10, [x20, #4080]
	stp	x8, x9, [x11]
	add	x9, x20, #4084
	ldr	w8, [x20, #4100]
	str	w10, [sp, #436]
	ldp	x9, x10, [x9]
	str	w8, [sp, #456]
	ldr	x8, [x20, #4112]
	ldr	w11, [x20, #4120]
	stp	x9, x10, [sp, #440]
	ldr	x9, [x20, #4104]
	mov	w10, #4124
	str	w11, [sp, #476]
	ldr	w11, [x20, #4160]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4140]
	ldp	x8, x10, [x8]
	add	x12, x22, #380
	str	w9, [sp, #496]
	ldr	x9, [x20, #4152]
	str	w11, [sp, #516]
	ldr	w11, [x20, #4200]
	stp	x8, x10, [sp, #480]
	ldr	x8, [x20, #4144]
	mov	w10, #4164
	str	w11, [sp, #556]
	ldr	w11, [x20, #4240]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4180]
	ldp	x9, x10, [x9]
	add	x12, x22, #420
	str	w8, [sp, #536]
	ldr	x8, [x20, #4192]
	str	w11, [sp, #596]
	ldr	w11, [x20, #4280]
	str	x9, [sp, #520]
	ldr	x9, [x20, #4184]
	str	x10, [sp, #528]
	mov	w10, #4204
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4220]
	ldp	x8, x10, [x8]
	add	x12, x22, #460
	str	w9, [sp, #576]
	ldr	x9, [x20, #4232]
	str	w11, [sp, #636]
	ldr	w11, [x20, #4320]
	str	x8, [sp, #560]
	ldr	x8, [x20, #4224]
	str	x10, [sp, #568]
	mov	w10, #4244
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4260]
	ldp	x9, x10, [x9]
	add	x12, x22, #500
	str	w8, [sp, #616]
	ldr	x8, [x20, #4272]
	str	w11, [sp, #676]
	ldr	w11, [x20, #4360]
	str	x9, [sp, #600]
	ldr	x9, [x20, #4264]
	str	x10, [sp, #608]
	mov	w10, #4284
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4300]
	ldp	x8, x10, [x8]
	add	x12, x22, #540
	str	w9, [sp, #656]
	ldr	x9, [x20, #4312]
	str	w11, [sp, #716]
	ldr	w11, [x20, #4400]
	str	x8, [sp, #640]
	ldr	x8, [x20, #4304]
	str	x10, [sp, #648]
	mov	w10, #4324
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4340]
	ldp	x9, x10, [x9]
	add	x12, x22, #580
	str	w8, [sp, #696]
	ldr	x8, [x20, #4352]
	str	w11, [sp, #756]
	ldr	w11, [x20, #4440]
	str	x9, [sp, #680]
	ldr	x9, [x20, #4344]
	str	x10, [sp, #688]
	mov	w10, #4364
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4380]
	ldp	x8, x10, [x8]
	add	x12, x22, #620
	str	w9, [sp, #736]
	ldr	x9, [x20, #4392]
	str	w11, [sp, #796]
	ldr	w11, [x20, #4480]
	str	x8, [sp, #720]
	ldr	x8, [x20, #4384]
	str	x10, [sp, #728]
	mov	w10, #4404
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4420]
	ldp	x9, x10, [x9]
	add	x12, x22, #660
	str	w8, [sp, #776]
	ldr	x8, [x20, #4432]
	str	w11, [sp, #836]
	ldr	w11, [x20, #4520]
	str	x9, [sp, #760]
	ldr	x9, [x20, #4424]
	str	x10, [sp, #768]
	mov	w10, #4444
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4460]
	ldp	x8, x10, [x8]
	add	x12, x22, #700
	str	w9, [sp, #816]
	ldr	x9, [x20, #4472]
	str	w11, [sp, #876]
	add	x11, x22, #780
	str	x8, [sp, #800]
	ldr	x8, [x20, #4464]
	str	x10, [sp, #808]
	mov	w10, #4484
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4500]
	ldp	x9, x10, [x9]
	add	x12, x22, #740
	str	w8, [sp, #856]
	ldr	x8, [x20, #4512]
	str	x9, [sp, #840]
	ldr	x9, [x20, #4504]
	str	x10, [sp, #848]
	mov	w10, #4524
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4540]
	ldp	x8, x10, [x8]
	str	w9, [sp, #896]
	ldr	x9, [x20, #4552]
	str	x8, [sp, #880]
	ldr	x8, [x20, #4544]
	str	x10, [sp, #888]
	ldr	w10, [x20, #4560]
	stp	x8, x9, [x11]
	ldr	w9, [x20, #3760]
	str	w10, [sp, #916]
	str	w9, [sp, #64]
	bl	memcpy
	mov	w8, #4564
	ldr	x9, [x20, #4584]
	add	x21, sp, #1, lsl #12
	add	x8, x20, x8
	add	x21, x21, #2824
	mov	w11, #4604
	stur	x9, [x21, #20]
	ldp	x9, x8, [x8]
	ldr	x10, [x20, #4592]
	add	x11, x20, x11
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	add	x0, x0, #2176
	mov	w2, #800
	str	x9, [sp, #6920]
	ldr	w9, [x20, #4600]
	add	x1, x1, #3776
	str	x8, [sp, #6928]
	add	x23, sp, #3, lsl #12
	str	w9, [sp, #6956]
	ldp	x8, x9, [x11]
	stur	x10, [x21, #28]
	ldr	w10, [x20, #4580]
	add	x23, x23, #2176
	str	w10, [sp, #6936]
	ldr	w10, [x20, #4620]
	str	x8, [sp, #6960]
	ldr	w8, [x20, #4640]
	str	x9, [sp, #6968]
	ldr	x9, [x20, #4632]
	str	w10, [sp, #6976]
	mov	w10, #4644
	str	w8, [sp, #6996]
	ldr	x8, [x20, #4624]
	add	x10, x20, x10
	stur	x9, [x21, #68]
	ldr	w9, [x20, #4660]
	stur	x8, [x21, #60]
	str	w9, [sp, #7016]
	ldp	x9, x8, [x10]
	str	x8, [sp, #7008]
	str	x9, [sp, #7000]
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #1376
	add	x1, x1, #2176
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #576
	add	x1, x1, #1376
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #2976
	add	x1, x1, #576
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #3872
	add	x1, x1, #2976
	bl	memcpy
	mov	w8, #4668
	ldr	w9, [x20, #4684]
	mov	w11, #4708
	add	x8, x20, x8
	ldr	x10, [x20, #4688]
	add	x11, x20, x11
	str	w9, [sp, #136]
	ldp	x9, x8, [x8]
	stur	x10, [sp, #140]
	ldr	x10, [x20, #4696]
	add	x12, x22, #260
	add	x0, sp, #3, lsl #12
	add	x1, sp, #120
	mov	w2, #800
	stp	x9, x8, [sp, #120]
	ldr	w9, [x20, #4704]
	add	x0, x0, #3776
	stur	x10, [sp, #148]
	ldr	w10, [x20, #4724]
	add	x25, x22, #620
	str	w9, [sp, #156]
	ldp	x8, x9, [x11]
	str	w10, [sp, #176]
	ldr	x10, [x20, #4736]
	ldr	w11, [x20, #4804]
	add	x28, x22, #660
	add	x27, x22, #700
	add	x26, x22, #740
	stp	x8, x9, [sp, #160]
	ldr	w8, [x20, #4744]
	mov	w9, #4748
	add	x9, x20, x9
	stur	x10, [sp, #188]
	str	w8, [sp, #196]
	ldr	x8, [x20, #4728]
	str	w11, [sp, #256]
	ldr	x11, [x20, #4848]
	stur	x8, [sp, #180]
	ldp	x10, x8, [x9]
	ldr	x9, [x20, #4768]
	stur	x11, [x19, #180]
	ldr	w11, [x20, #4904]
	stp	x10, x8, [sp, #200]
	ldr	x8, [x20, #4776]
	ldr	w10, [x20, #4764]
	stur	x9, [x19, #100]
	mov	w9, #4788
	stur	x8, [x19, #108]
	ldr	w8, [x20, #4784]
	add	x9, x20, x9
	str	w10, [sp, #216]
	ldr	w10, [x20, #4824]
	str	w8, [sp, #236]
	ldp	x9, x8, [x9]
	str	w10, [sp, #276]
	ldr	x10, [x20, #4808]
	str	w11, [sp, #356]
	ldr	w11, [x20, #4944]
	stp	x9, x8, [sp, #240]
	mov	w8, #4828
	ldr	x9, [x20, #4816]
	add	x8, x20, x8
	stur	x10, [x19, #140]
	ldr	w10, [x20, #4844]
	stur	x9, [x19, #148]
	ldp	x9, x8, [x8]
	str	w10, [sp, #296]
	mov	w10, #4868
	str	w11, [sp, #396]
	ldr	w11, [x20, #4984]
	stp	x9, x8, [sp, #280]
	ldr	w8, [x20, #4864]
	ldr	x9, [x20, #4856]
	str	w11, [sp, #436]
	ldr	w11, [x20, #5024]
	str	w8, [sp, #316]
	add	x8, x20, x10
	ldp	x8, x10, [x8]
	stur	x9, [x19, #188]
	ldr	w9, [x20, #4884]
	str	w11, [sp, #476]
	ldr	w11, [x20, #5064]
	str	w9, [sp, #336]
	mov	w9, #4908
	stp	x8, x10, [sp, #320]
	ldr	x10, [x20, #4888]
	ldr	x8, [x20, #4896]
	add	x9, x20, x9
	str	w11, [sp, #516]
	ldr	w11, [x20, #5104]
	stur	x10, [x19, #220]
	ldp	x9, x10, [x9]
	stur	x8, [x19, #228]
	ldr	w8, [x20, #4924]
	str	w11, [sp, #556]
	ldr	w11, [x20, #5144]
	str	w8, [sp, #376]
	ldr	x8, [x20, #4936]
	stp	x9, x10, [sp, #360]
	ldr	x9, [x20, #4928]
	mov	w10, #4948
	str	w11, [sp, #596]
	ldr	w11, [x20, #5184]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4964]
	ldp	x8, x10, [x8]
	add	x12, x22, #300
	str	w9, [sp, #416]
	ldr	x9, [x20, #4976]
	str	w11, [sp, #636]
	ldr	w11, [x20, #5224]
	stp	x8, x10, [sp, #400]
	ldr	x8, [x20, #4968]
	mov	w10, #4988
	str	w11, [sp, #676]
	ldr	w11, [x20, #5264]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5004]
	ldp	x9, x10, [x9]
	add	x12, x22, #340
	str	w8, [sp, #456]
	ldr	x8, [x20, #5016]
	str	w11, [sp, #716]
	ldr	w11, [x20, #5304]
	stp	x9, x10, [sp, #440]
	ldr	x9, [x20, #5008]
	mov	w10, #5028
	str	w11, [sp, #756]
	ldr	w11, [x20, #5344]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5044]
	ldp	x8, x10, [x8]
	add	x12, x22, #380
	str	w9, [sp, #496]
	ldr	x9, [x20, #5056]
	str	w11, [sp, #796]
	ldr	w11, [x20, #5384]
	stp	x8, x10, [sp, #480]
	ldr	x8, [x20, #5048]
	mov	w10, #5068
	str	w11, [sp, #836]
	ldr	w11, [x20, #5424]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5084]
	ldp	x9, x10, [x9]
	add	x12, x22, #420
	str	w8, [sp, #536]
	ldr	x8, [x20, #5096]
	str	w11, [sp, #876]
	add	x11, x22, #780
	str	x9, [sp, #520]
	ldr	x9, [x20, #5088]
	str	x10, [sp, #528]
	mov	w10, #5108
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5124]
	ldp	x8, x10, [x8]
	add	x12, x22, #460
	str	w9, [sp, #576]
	ldr	x9, [x20, #5136]
	str	x8, [sp, #560]
	ldr	x8, [x20, #5128]
	str	x10, [sp, #568]
	mov	w10, #5148
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5164]
	ldp	x9, x10, [x9]
	add	x12, x22, #500
	str	w8, [sp, #616]
	ldr	x8, [x20, #5176]
	str	x9, [sp, #600]
	ldr	x9, [x20, #5168]
	str	x10, [sp, #608]
	mov	w10, #5188
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5204]
	ldp	x8, x10, [x8]
	add	x12, x22, #540
	str	w9, [sp, #656]
	ldr	x9, [x20, #5216]
	str	x8, [sp, #640]
	ldr	x8, [x20, #5208]
	str	x10, [sp, #648]
	mov	w10, #5228
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5244]
	ldp	x9, x10, [x9]
	add	x12, x22, #580
	str	w8, [sp, #696]
	ldr	x8, [x20, #5256]
	str	x9, [sp, #680]
	ldr	x9, [x20, #5248]
	str	x10, [sp, #688]
	mov	w10, #5268
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5284]
	ldp	x8, x10, [x8]
	add	x12, x22, #620
	str	w9, [sp, #736]
	ldr	x9, [x20, #5296]
	str	x8, [sp, #720]
	ldr	x8, [x20, #5288]
	str	x10, [sp, #728]
	mov	w10, #5308
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5324]
	ldp	x9, x10, [x9]
	add	x12, x22, #660
	str	w8, [sp, #776]
	ldr	x8, [x20, #5336]
	str	x9, [sp, #760]
	ldr	x9, [x20, #5328]
	str	x10, [sp, #768]
	mov	w10, #5348
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5364]
	ldp	x8, x10, [x8]
	add	x12, x22, #700
	str	w9, [sp, #816]
	ldr	x9, [x20, #5376]
	str	x8, [sp, #800]
	ldr	x8, [x20, #5368]
	str	x10, [sp, #808]
	mov	w10, #5388
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5404]
	ldp	x9, x10, [x9]
	add	x12, x22, #740
	str	w8, [sp, #856]
	ldr	x8, [x20, #5416]
	str	x9, [sp, #840]
	ldr	x9, [x20, #5408]
	str	x10, [sp, #848]
	mov	w10, #5428
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5444]
	ldp	x8, x10, [x8]
	str	w9, [sp, #896]
	ldr	x9, [x20, #5456]
	str	x8, [sp, #880]
	ldr	x8, [x20, #5448]
	str	x10, [sp, #888]
	ldr	w10, [x20, #5464]
	stp	x8, x9, [x11]
	ldr	w9, [x20, #4664]
	add	x8, x22, #780
	str	x8, [sp, #40]
	str	w9, [sp, #56]
	str	w10, [sp, #916]
	bl	memcpy
	mov	w8, #5468
	ldr	w9, [x20, #5484]
	mov	w11, #5508
	add	x8, x20, x8
	add	x11, x20, x11
	add	x0, sp, #3, lsl #12
	ldp	x10, x8, [x8]
	str	w9, [sp, #7036]
	ldr	x9, [x20, #5488]
	add	x1, sp, #3, lsl #12
	add	x0, x0, #2176
	add	x1, x1, #3776
	mov	w2, #800
	stur	x8, [x21, #108]
	str	x9, [sp, #7040]
	ldp	x8, x9, [x11]
	stur	x10, [x21, #100]
	ldr	x10, [x20, #5496]
	ldr	w11, [x20, #5544]
	stur	x8, [x21, #140]
	ldr	w8, [x20, #5524]
	str	x10, [sp, #7048]
	ldr	w10, [x20, #5504]
	str	w8, [sp, #7076]
	ldr	x8, [x20, #5528]
	stur	x9, [x21, #148]
	ldr	x9, [x20, #5536]
	str	w10, [sp, #7056]
	mov	w10, #5548
	str	x8, [sp, #7080]
	ldr	w8, [x20, #5564]
	str	x9, [sp, #7088]
	add	x9, x20, x10
	str	w8, [sp, #7116]
	ldp	x8, x10, [x9]
	str	w11, [sp, #7096]
	stur	x10, [x21, #188]
	stur	x8, [x21, #180]
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #1376
	add	x1, x1, #2176
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #576
	add	x1, x1, #1376
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #2976
	add	x1, x1, #576
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #3072
	add	x1, x1, #2976
	bl	memcpy
	mov	w8, #5572
	ldr	w9, [x20, #5588]
	mov	w11, #5612
	add	x8, x20, x8
	ldr	x10, [x20, #5592]
	add	x11, x20, x11
	str	w9, [sp, #136]
	ldp	x9, x8, [x8]
	stur	x10, [sp, #140]
	ldr	x10, [x20, #5600]
	add	x12, x22, #260
	add	x0, sp, #3, lsl #12
	add	x1, sp, #120
	mov	w2, #800
	stp	x9, x8, [sp, #120]
	ldr	w9, [x20, #5608]
	add	x0, x0, #3776
	stur	x10, [sp, #148]
	ldr	w10, [x20, #5628]
	str	w9, [sp, #156]
	ldp	x8, x9, [x11]
	str	w10, [sp, #176]
	ldr	x10, [x20, #5640]
	ldr	w11, [x20, #5708]
	stp	x8, x9, [sp, #160]
	ldr	w8, [x20, #5648]
	mov	w9, #5652
	add	x9, x20, x9
	stur	x10, [sp, #188]
	str	w8, [sp, #196]
	ldr	x8, [x20, #5632]
	str	w11, [sp, #256]
	ldr	x11, [x20, #5752]
	stur	x8, [sp, #180]
	ldp	x10, x8, [x9]
	ldr	x9, [x20, #5672]
	stur	x11, [x19, #180]
	ldr	w11, [x20, #5808]
	stp	x10, x8, [sp, #200]
	ldr	x8, [x20, #5680]
	ldr	w10, [x20, #5668]
	stur	x9, [x19, #100]
	mov	w9, #5692
	stur	x8, [x19, #108]
	ldr	w8, [x20, #5688]
	add	x9, x20, x9
	str	w10, [sp, #216]
	ldr	w10, [x20, #5728]
	str	w8, [sp, #236]
	ldp	x9, x8, [x9]
	str	w10, [sp, #276]
	ldr	x10, [x20, #5712]
	str	w11, [sp, #356]
	ldr	w11, [x20, #5848]
	stp	x9, x8, [sp, #240]
	mov	w8, #5732
	ldr	x9, [x20, #5720]
	add	x8, x20, x8
	stur	x10, [x19, #140]
	ldr	w10, [x20, #5748]
	stur	x9, [x19, #148]
	ldp	x9, x8, [x8]
	str	w10, [sp, #296]
	mov	w10, #5772
	str	w11, [sp, #396]
	ldr	w11, [x20, #5888]
	stp	x9, x8, [sp, #280]
	ldr	w8, [x20, #5768]
	ldr	x9, [x20, #5760]
	str	w11, [sp, #436]
	ldr	w11, [x20, #5928]
	str	w8, [sp, #316]
	add	x8, x20, x10
	ldp	x8, x10, [x8]
	stur	x9, [x19, #188]
	ldr	w9, [x20, #5788]
	str	w11, [sp, #476]
	ldr	w11, [x20, #5968]
	str	w9, [sp, #336]
	mov	w9, #5812
	stp	x8, x10, [sp, #320]
	ldr	x10, [x20, #5792]
	ldr	x8, [x20, #5800]
	add	x9, x20, x9
	str	w11, [sp, #516]
	ldr	w11, [x20, #6008]
	stur	x10, [x19, #220]
	ldp	x9, x10, [x9]
	stur	x8, [x19, #228]
	ldr	w8, [x20, #5828]
	str	w11, [sp, #556]
	ldr	w11, [x20, #6048]
	str	w8, [sp, #376]
	ldr	x8, [x20, #5840]
	stp	x9, x10, [sp, #360]
	ldr	x9, [x20, #5832]
	mov	w10, #5852
	str	w11, [sp, #596]
	ldr	w11, [x20, #6088]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5868]
	ldp	x8, x10, [x8]
	add	x12, x22, #300
	str	w9, [sp, #416]
	ldr	x9, [x20, #5880]
	str	w11, [sp, #636]
	ldr	w11, [x20, #6128]
	stp	x8, x10, [sp, #400]
	ldr	x8, [x20, #5872]
	mov	w10, #5892
	str	w11, [sp, #676]
	ldr	w11, [x20, #6168]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5908]
	ldp	x9, x10, [x9]
	add	x12, x22, #340
	str	w8, [sp, #456]
	ldr	x8, [x20, #5920]
	str	w11, [sp, #716]
	ldr	w11, [x20, #6208]
	stp	x9, x10, [sp, #440]
	ldr	x9, [x20, #5912]
	mov	w10, #5932
	str	w11, [sp, #756]
	ldr	w11, [x20, #6248]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5948]
	ldp	x8, x10, [x8]
	add	x12, x22, #380
	str	w9, [sp, #496]
	ldr	x9, [x20, #5960]
	str	w11, [sp, #796]
	ldr	w11, [x20, #6288]
	stp	x8, x10, [sp, #480]
	ldr	x8, [x20, #5952]
	mov	w10, #5972
	str	w11, [sp, #836]
	ldr	w11, [x20, #6328]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5988]
	ldp	x9, x10, [x9]
	add	x12, x22, #420
	str	w8, [sp, #536]
	ldr	x8, [x20, #6000]
	str	w11, [sp, #876]
	str	x9, [sp, #520]
	ldr	x9, [x20, #5992]
	str	x10, [sp, #528]
	mov	w10, #6012
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #6028]
	ldp	x8, x10, [x8]
	add	x12, x22, #460
	str	w9, [sp, #576]
	ldr	x9, [x20, #6040]
	str	x8, [sp, #560]
	ldr	x8, [x20, #6032]
	str	x10, [sp, #568]
	mov	w10, #6052
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #6068]
	ldp	x9, x10, [x9]
	add	x12, x22, #500
	str	w8, [sp, #616]
	ldr	x8, [x20, #6080]
	str	x9, [sp, #600]
	ldr	x9, [x20, #6072]
	str	x10, [sp, #608]
	mov	w10, #6092
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #6108]
	ldp	x8, x10, [x8]
	add	x12, x22, #540
	str	w9, [sp, #656]
	ldr	x9, [x20, #6120]
	str	x8, [sp, #640]
	ldr	x8, [x20, #6112]
	str	x10, [sp, #648]
	mov	w10, #6132
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #6148]
	ldp	x9, x10, [x9]
	add	x12, x22, #580
	str	w8, [sp, #696]
	ldr	x8, [x20, #6160]
	str	x9, [sp, #680]
	ldr	x9, [x20, #6152]
	str	x10, [sp, #688]
	mov	w10, #6172
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #6188]
	ldp	x8, x10, [x8]
	add	x12, sp, #1, lsl #12
	str	w9, [sp, #736]
	ldr	x9, [x20, #6200]
	add	x12, x12, #2824
	add	x11, x12, #500
	add	x19, x12, #340
	add	x21, x12, #260
	str	x8, [sp, #720]
	ldr	x8, [x20, #6192]
	str	x10, [sp, #728]
	mov	w10, #6212
	stp	x8, x9, [x25]
	add	x9, x20, x10
	add	x10, x22, #620
	str	x10, [sp, #48]
	ldp	x9, x10, [x9]
	ldr	w8, [x20, #6228]
	str	x11, [sp, #16]
	ldr	x11, [sp, #40]
	add	x25, x12, #420
	add	x22, x12, #380
	str	w8, [sp, #776]
	ldr	x8, [x20, #6240]
	str	x9, [sp, #760]
	ldr	x9, [x20, #6232]
	str	x10, [sp, #768]
	mov	w10, #6252
	stp	x9, x8, [x28]
	add	x8, x20, x10
	ldr	w9, [x20, #6268]
	ldp	x8, x10, [x8]
	add	x28, x12, #460
	str	w9, [sp, #816]
	ldr	x9, [x20, #6280]
	str	x8, [sp, #800]
	ldr	x8, [x20, #6272]
	str	x10, [sp, #808]
	mov	w10, #6292
	stp	x8, x9, [x27]
	add	x9, x20, x10
	ldr	w8, [x20, #6308]
	ldp	x9, x10, [x9]
	add	x27, sp, #1, lsl #12
	str	w8, [sp, #856]
	ldr	x8, [x20, #6320]
	add	x27, x27, #2824
	str	x10, [sp, #848]
	mov	w10, #6332
	str	x9, [sp, #840]
	ldr	x9, [x20, #6312]
	add	x10, x20, x10
	stp	x9, x8, [x26]
	add	x8, x12, #540
	add	x26, x12, #300
	ldp	x9, x10, [x10]
	str	x8, [sp, #24]
	ldr	w8, [x20, #6348]
	str	w8, [sp, #896]
	ldr	x8, [x20, #6360]
	str	x9, [sp, #880]
	ldr	x9, [x20, #6352]
	str	x10, [sp, #888]
	ldr	w10, [x20, #6368]
	stp	x9, x8, [x11]
	ldr	w8, [x20, #5568]
	str	w10, [sp, #916]
	str	w8, [sp, #36]
	add	x8, x12, #580
	str	x8, [sp, #40]
	bl	memcpy
	mov	w8, #6372
	ldr	x9, [x20, #6392]
	mov	w11, #6412
	add	x8, x20, x8
	ldr	x10, [x20, #6400]
	add	x11, x20, x11
	stur	x9, [x27, #220]
	ldp	x9, x8, [x8]
	stur	x10, [x27, #228]
	ldr	w10, [x20, #6388]
	add	x0, sp, #3, lsl #12
	ldp	x13, x12, [sp, #16]
	add	x1, sp, #3, lsl #12
	str	x9, [sp, #7120]
	ldr	w9, [x20, #6408]
	add	x0, x0, #2176
	str	x8, [sp, #7128]
	add	x1, x1, #3776
	mov	w2, #800
	str	w9, [sp, #7156]
	ldp	x8, x9, [x11]
	str	w10, [sp, #7136]
	ldr	w10, [x20, #6428]
	ldr	w11, [x20, #6528]
	str	x8, [sp, #7160]
	ldr	x8, [x20, #6440]
	str	x9, [sp, #7168]
	ldr	x9, [x20, #6432]
	str	w10, [sp, #7176]
	mov	w10, #6452
	stp	x9, x8, [x21]
	ldr	w8, [x20, #6448]
	ldr	w9, [x20, #6468]
	add	x10, x20, x10
	str	w11, [sp, #7276]
	ldr	w11, [x20, #6568]
	str	w8, [sp, #7196]
	str	w9, [sp, #7216]
	ldp	x9, x8, [x10]
	ldr	x10, [x20, #6472]
	str	w11, [sp, #7316]
	ldr	w11, [x20, #6608]
	str	x8, [sp, #7208]
	ldr	x8, [x20, #6480]
	str	x9, [sp, #7200]
	mov	w9, #6492
	stp	x10, x8, [x26]
	ldr	w10, [x20, #6488]
	add	x9, x20, x9
	ldr	w8, [x20, #6508]
	str	w11, [sp, #7356]
	ldr	w11, [x20, #6648]
	str	w10, [sp, #7236]
	ldp	x9, x10, [x9]
	str	w8, [sp, #7256]
	ldr	x8, [x20, #6520]
	str	w11, [sp, #7396]
	ldr	w11, [x20, #6688]
	str	x9, [sp, #7240]
	ldr	x9, [x20, #6512]
	str	x10, [sp, #7248]
	mov	w10, #6532
	stp	x9, x8, [x19]
	add	x8, x20, x10
	ldr	w9, [x20, #6548]
	ldp	x8, x10, [x8]
	str	w11, [sp, #7436]
	str	w9, [sp, #7296]
	ldr	x9, [x20, #6560]
	ldr	w11, [x20, #6728]
	str	x8, [sp, #7280]
	ldr	x8, [x20, #6552]
	str	x10, [sp, #7288]
	mov	w10, #6572
	stp	x8, x9, [x22]
	add	x9, x20, x10
	ldr	w8, [x20, #6588]
	ldp	x9, x10, [x9]
	str	w11, [sp, #7476]
	str	w8, [sp, #7336]
	ldr	x8, [x20, #6600]
	ldr	x11, [sp, #40]
	add	x22, sp, #1, lsl #12
	str	x9, [sp, #7320]
	ldr	x9, [x20, #6592]
	add	x22, x22, #3424
	str	x10, [sp, #7328]
	mov	w10, #6612
	stp	x9, x8, [x25]
	add	x8, x20, x10
	ldr	w9, [x20, #6628]
	ldp	x8, x10, [x8]
	str	w9, [sp, #7376]
	ldr	x9, [x20, #6640]
	str	x8, [sp, #7360]
	ldr	x8, [x20, #6632]
	str	x10, [sp, #7368]
	mov	w10, #6652
	stp	x8, x9, [x28]
	add	x9, x20, x10
	ldr	w8, [x20, #6668]
	ldp	x9, x10, [x9]
	str	w8, [sp, #7416]
	ldr	x8, [x20, #6680]
	str	x9, [sp, #7400]
	ldr	x9, [x20, #6672]
	str	x10, [sp, #7408]
	mov	w10, #6692
	stp	x9, x8, [x13]
	add	x8, x20, x10
	ldr	w9, [x20, #6708]
	ldp	x8, x10, [x8]
	str	w9, [sp, #7456]
	ldr	x9, [x20, #6720]
	str	x8, [sp, #7440]
	ldr	x8, [x20, #6712]
	str	x10, [sp, #7448]
	mov	w10, #6732
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #6748]
	ldp	x9, x10, [x9]
	str	w8, [sp, #7496]
	ldr	x8, [x20, #6760]
	str	x9, [sp, #7480]
	ldr	x9, [x20, #6752]
	str	x10, [sp, #7488]
	ldr	w10, [x20, #6768]
	stp	x9, x8, [x11]
	ldr	w8, [sp, #56]
	str	w10, [sp, #7516]
	rev	w20, w8
	ldr	w8, [sp, #64]
	rev	w21, w8
	ldr	w8, [sp, #36]
	rev	w19, w8
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #1376
	add	x1, x1, #2176
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #576
	add	x1, x1, #1376
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #2976
	add	x1, x1, #576
	bl	memcpy
	ldr	x8, [sp, #6896]
	ldr	x9, [sp, #6904]
	add	x25, sp, #120
	ldr	w10, [sp, #6912]
	add	x1, sp, #1, lsl #12
	add	x0, x25, #620
	add	x1, x1, #3424
	mov	w2, #3740
	str	x8, [sp, #720]
	str	x9, [sp, #728]
	str	w10, [sp, #736]
	bl	memcpy
	mov	w8, #4360
	add	x1, sp, #2, lsl #12
	mov	w2, #800
	add	x0, x25, x8
	add	x1, x1, #3872
	bl	memcpy
	mov	w8, #5164
	add	x1, sp, #2, lsl #12
	mov	w2, #800
	add	x0, x25, x8
	add	x1, x1, #3072
	str	w21, [sp, #5280]
	add	x21, sp, #120
	bl	memcpy
	mov	w8, #5968
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x21, x8
	add	x1, x1, #2976
	str	w20, [sp, #6084]
	bl	memcpy
	add	x1, sp, #1, lsl #12
	add	x0, sp, #120
	mov	w2, #600
	add	x1, x1, #2824
	str	w19, [sp, #6888]
	bl	memcpy
	ldp	x10, x11, [sp, #80]
	add	x12, sp, #80
	ldr	x8, [sp, #720]
	ldr	x9, [sp, #728]
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	add	x0, x0, #2176
	mov	w2, #120
	stur	x10, [x22, #20]
	ldr	w10, [sp, #96]
	add	x1, x1, #3776
	str	x8, [sp, #7520]
	adrp	x8, .Lanon.cb197ab33080babb539ef87787977ec7.5
	add	x8, x8, :lo12:.Lanon.cb197ab33080babb539ef87787977ec7.5
	str	x9, [sp, #7528]
	ldr	w9, [sp, #736]
	str	w10, [sp, #7556]
	ldp	x8, x10, [x8]
	str	w9, [sp, #7536]
	ldur	x9, [x12, #28]
	stur	x11, [x22, #28]
	ldur	x11, [x12, #20]
	str	x9, [sp, #7568]
	ldur	w9, [x12, #36]
	ldr	x12, [sp, #72]
	stur	x8, [x22, #60]
	mov	w8, #11568
	movk	w8, #12662, lsl #16
	str	x11, [sp, #7560]
	stur	x10, [x22, #68]
	str	w9, [sp, #7576]
	ldp	x11, x9, [x12, #8]
	str	w8, [sp, #7596]
	ldp	x8, x10, [x12, #24]
	ldr	x12, [x12]
	str	x9, [sp, #7616]
	str	x8, [sp, #7624]
	str	x9, [sp, #16160]
	ldr	x9, [sp, #7544]
	str	x8, [sp, #16168]
	ldr	x8, [sp, #7528]
	str	x9, [sp, #16088]
	ldr	x9, [sp, #7520]
	str	x8, [sp, #16072]
	ldr	x8, [sp, #7576]
	str	x10, [sp, #7632]
	str	x10, [sp, #16176]
	ldr	x10, [sp, #7536]
	str	x9, [sp, #16064]
	ldr	x9, [sp, #7552]
	str	x8, [sp, #16120]
	ldr	x8, [sp, #7560]
	str	x10, [sp, #16080]
	ldr	x10, [sp, #7568]
	str	x8, [sp, #16104]
	ldr	x8, [sp, #7592]
	str	x9, [sp, #16096]
	ldr	x9, [sp, #7584]
	str	x11, [sp, #7608]
	str	x12, [sp, #7600]
	str	x10, [sp, #16112]
	str	x11, [sp, #16152]
	str	x12, [sp, #16144]
	str	x8, [sp, #16136]
	str	x9, [sp, #16128]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	add	x9, sp, #1, lsl #12
	mov	x8, xzr
	mov	w10, #6
	add	x9, x9, #3424
.LBB4_3:
	lsr	x13, x8, #3
	add	x14, x8, #2
	and	x18, x8, #0x6
	lsr	x16, x14, #3
	eor	x11, x18, #0x7
	eor	w18, w18, #0x6
	ldrb	w13, [x23, x13]
	and	w14, w14, #0x6
	add	x0, x8, #3
	ldrb	w16, [x23, x16]
	add	x15, x8, #4
	eor	w14, w14, #0x7
	lsr	w18, w13, w18
	lsr	x1, x0, #3
	lsr	x17, x15, #3
	lsr	w13, w13, w11
	lsr	w14, w16, w14
	bic	w16, w10, w0
	ldrb	w0, [x23, x1]
	and	w18, w18, #0x1
	ldrb	w17, [x23, x17]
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
	ldrb	w17, [x23, x17]
	ldrb	w15, [x23, x0]
	add	x0, x8, #7
	eor	w12, w12, #0x7
	lsr	x1, x0, #3
	orr	w13, w14, w13, lsl #2
	lsr	w14, w17, w16
	lsr	w12, w15, w12
	add	x18, x8, #8
	ldrb	w17, [x23, x1]
	lsr	x15, x18, #3
	add	x16, x8, #9
	bfxil	w13, w14, #0, #1
	ubfiz	w12, w12, #2, #1
	bic	w14, w10, w0
	lsr	x18, x16, #3
	lsr	w14, w17, w14
	mvn	w16, w16
	orr	w12, w12, w13, lsl #3
	ldrb	w13, [x23, x15]
	add	x8, x8, #10
	ubfiz	w14, w14, #1, #1
	ldrb	w15, [x23, x18]
	cmp	x8, #170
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
	add	x21, sp, #3, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #136
	add	x21, x21, #2176
	add	x1, x1, #3424
	add	x19, sp, #1, lsl #12
	ldur	w8, [x21, #22]
	ldrb	w9, [x21, #26]
	mov	w28, #136
	add	x19, x19, #3424
	and	w8, w8, #0xffffff01
	and	w23, w9, #0x1f
	rev	w8, w8
	str	w8, [sp, #12]
	orr	w20, w23, w8, lsl #5
	add	x8, sp, #3, lsl #12
	add	x8, x8, #2976
	add	x25, x8, #8
	str	x20, [sp, #15264]
	mov	x0, x25
	bl	memcpy
	lsr	x8, x20, #5
	str	w23, [sp, #36]
	lsl	w23, w23, #24
	mov	x26, xzr
	stp	x20, x8, [sp, #16]
	add	x20, x19, #200
	mov	w9, #220
	mov	w10, #3
	rev	x11, x8
	str	x25, [sp, #40]
	str	x11, [sp, #72]
.LBB4_5:
	ldr	x12, [x25, x26, lsl #3]
	ldr	x8, [sp, #48]
	madd	x19, x26, x9, x8
	add	x0, sp, #1, lsl #12
	mov	w1, wzr
	mov	w2, #344
	orr	w8, w12, w26, lsl #10
	add	x0, x0, #3424
	strb	wzr, [x21, #1600]
	stur	x11, [x24, #1]
	rev	w8, w8
	str	x12, [sp, #64]
	strb	w10, [x24, #9]
	stur	w23, [x24, #10]
	stur	wzr, [x24, #14]
	stur	w8, [x24, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, sp, #80
	mov	w2, #20
	add	x0, x0, #3424
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #22
	add	x0, x0, #3424
	add	x1, x1, #3776
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, x19, #200
	mov	w2, #20
	add	x0, x0, #3424
	str	x19, [sp, #56]
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #3872
	add	x1, x1, #3424
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	mov	x27, xzr
.LBB4_6:
	mov	w8, #20
	ldp	x9, x13, [sp, #56]
	madd	x8, x27, x8, x9
	mov	w11, #1
	ldr	w12, [sp, #12080]
	lsl	x11, x11, x27
	ldr	x9, [sp, #12064]
	ldr	x10, [sp, #12072]
	str	w12, [sp, #12880]
	add	x12, sp, #3, lsl #12
	add	x0, sp, #1, lsl #12
	tst	x11, x13
	add	x12, x12, #576
	str	x9, [sp, #12864]
	str	x10, [sp, #12872]
	add	x0, x0, #3424
	mov	w1, wzr
	csel	x9, x12, x8, eq
	csel	x8, x8, x12, eq
	mov	w12, #3
	ldp	x10, x11, [x9]
	ldr	w9, [x9, #16]
	mov	w2, #344
	strb	wzr, [x22, #3744]
	mov	x19, x26
	str	w9, [sp, #13680]
	str	x10, [sp, #13664]
	ldp	x10, x9, [x8]
	str	x11, [sp, #13672]
	ldr	w8, [x8, #16]
	add	x11, sp, #3, lsl #12
	add	x11, x11, #1376
	stur	x9, [x11, #28]
	lsr	x9, x13, x27
	stur	w8, [x11, #36]
	mov	w8, #9
	sub	w8, w8, w27
	stur	x10, [x11, #20]
	lsr	x9, x9, #1
	lsl	w8, w26, w8
	add	x11, sp, #2, lsl #12
	ldr	x10, [sp, #72]
	add	x11, x11, #3072
	mov	w26, w23
	stur	x10, [x11, #1]
	add	w10, w27, #1
	orr	w8, w8, w9
	rev	w9, w10
	rev	w8, w8
	strb	w12, [x11, #9]
	stur	w23, [x11, #10]
	stur	w9, [x11, #14]
	stur	w8, [x11, #18]
	bl	memset
	ldr	x10, [sp, #7856]
	ldp	x8, x9, [sp, #80]
	ldr	w11, [sp, #96]
	add	x23, x10, #20
	cmp	x23, #136
	stp	x8, x9, [x20]
	str	w11, [x20, #16]
	str	x23, [sp, #7856]
	b.ne	.LBB4_8
	ldr	x9, [sp, #7720]
	ldr	x14, [sp, #7520]
	ldr	x10, [sp, #7728]
	ldr	x15, [sp, #7528]
	ldr	x8, [sp, #7736]
	ldr	x16, [sp, #7744]
	eor	x9, x14, x9
	ldr	x14, [sp, #7544]
	ldr	x12, [sp, #7752]
	eor	x10, x15, x10
	str	x9, [sp, #7520]
	ldr	x9, [sp, #7536]
	str	x10, [sp, #7528]
	ldr	x10, [sp, #7552]
	ldr	x13, [sp, #7760]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7768]
	str	x8, [sp, #7536]
	ldr	x8, [sp, #7560]
	ldr	x15, [sp, #7776]
	str	x9, [sp, #7544]
	eor	x9, x10, x12
	ldr	x10, [sp, #7568]
	eor	x8, x8, x13
	ldr	x18, [sp, #7784]
	ldr	x12, [sp, #7576]
	ldr	x13, [sp, #7584]
	ldr	x14, [sp, #7792]
	ldr	x0, [sp, #7592]
	str	x8, [sp, #7560]
	eor	x8, x10, x11
	ldr	x16, [sp, #7800]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #3424
	str	x9, [sp, #7552]
	eor	x9, x12, x15
	ldr	x13, [sp, #7808]
	str	x8, [sp, #7568]
	ldr	x8, [sp, #7608]
	ldr	x12, [sp, #7600]
	ldr	x14, [sp, #7816]
	str	x9, [sp, #7576]
	eor	x8, x8, x13
	ldr	x9, [sp, #7616]
	str	x10, [sp, #7584]
	eor	x12, x12, x16
	ldr	x10, [sp, #7824]
	str	x11, [sp, #7592]
	eor	x9, x9, x14
	ldr	x11, [sp, #7624]
	ldr	x13, [sp, #7832]
	str	x8, [sp, #7608]
	ldr	x8, [sp, #7632]
	ldr	x17, [sp, #7648]
	eor	x10, x11, x10
	str	x12, [sp, #7600]
	ldr	x11, [sp, #7840]
	eor	x8, x8, x13
	str	x9, [sp, #7616]
	ldr	x9, [sp, #7640]
	ldr	x12, [sp, #7848]
	str	x8, [sp, #7632]
	eor	x9, x9, x11
	str	x10, [sp, #7624]
	eor	x8, x17, x12
	str	x9, [sp, #7640]
	str	x8, [sp, #7648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #7856]
.LBB4_8:
	add	x21, sp, #2, lsl #12
	mov	w25, #22
	add	x21, x21, #3072
	b	.LBB4_10
.LBB4_9:
	sub	x25, x25, x22
	add	x21, x21, x22
	cbz	x25, .LBB4_14
.LBB4_10:
	sub	x8, x28, x23
	cmp	x25, x8
	csel	x22, x25, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_47
	cmp	x1, #137
	b.hs	.LBB4_47
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #7856]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #7856]
	b.ne	.LBB4_9
	ldr	x9, [sp, #7720]
	ldr	x14, [sp, #7520]
	ldr	x10, [sp, #7728]
	ldr	x15, [sp, #7528]
	ldr	x8, [sp, #7736]
	ldr	x16, [sp, #7744]
	eor	x9, x14, x9
	ldr	x14, [sp, #7544]
	ldr	x12, [sp, #7752]
	eor	x10, x15, x10
	str	x9, [sp, #7520]
	ldr	x9, [sp, #7536]
	str	x10, [sp, #7528]
	ldr	x10, [sp, #7552]
	ldr	x13, [sp, #7760]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7768]
	str	x8, [sp, #7536]
	ldr	x8, [sp, #7560]
	ldr	x15, [sp, #7776]
	str	x9, [sp, #7544]
	eor	x9, x10, x12
	ldr	x10, [sp, #7568]
	eor	x8, x8, x13
	ldr	x18, [sp, #7784]
	ldr	x12, [sp, #7576]
	ldr	x13, [sp, #7584]
	ldr	x14, [sp, #7792]
	ldr	x0, [sp, #7592]
	str	x8, [sp, #7560]
	eor	x8, x10, x11
	ldr	x16, [sp, #7800]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #3424
	str	x9, [sp, #7552]
	eor	x9, x12, x15
	ldr	x13, [sp, #7808]
	str	x8, [sp, #7568]
	ldr	x8, [sp, #7608]
	ldr	x12, [sp, #7600]
	ldr	x14, [sp, #7816]
	str	x9, [sp, #7576]
	eor	x8, x8, x13
	ldr	x9, [sp, #7616]
	str	x10, [sp, #7584]
	eor	x12, x12, x16
	ldr	x10, [sp, #7824]
	str	x11, [sp, #7592]
	eor	x9, x9, x14
	ldr	x11, [sp, #7624]
	ldr	x13, [sp, #7832]
	str	x8, [sp, #7608]
	ldr	x8, [sp, #7632]
	ldr	x17, [sp, #7648]
	eor	x10, x11, x10
	str	x12, [sp, #7600]
	ldr	x11, [sp, #7840]
	eor	x8, x8, x13
	str	x9, [sp, #7616]
	ldr	x9, [sp, #7640]
	ldr	x12, [sp, #7848]
	str	x8, [sp, #7632]
	eor	x9, x9, x11
	str	x10, [sp, #7624]
	eor	x8, x17, x12
	str	x9, [sp, #7640]
	str	x8, [sp, #7648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #7856]
	b	.LBB4_9
.LBB4_14:
	add	x21, sp, #3, lsl #12
	mov	w25, #40
	add	x21, x21, #1376
	b	.LBB4_16
.LBB4_15:
	sub	x25, x25, x22
	add	x21, x21, x22
	cbz	x25, .LBB4_20
.LBB4_16:
	sub	x8, x28, x23
	cmp	x25, x8
	csel	x22, x25, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_47
	cmp	x1, #137
	b.hs	.LBB4_47
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #7856]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #7856]
	b.ne	.LBB4_15
	ldr	x9, [sp, #7720]
	ldr	x14, [sp, #7520]
	ldr	x10, [sp, #7728]
	ldr	x15, [sp, #7528]
	ldr	x8, [sp, #7736]
	ldr	x16, [sp, #7744]
	eor	x9, x14, x9
	ldr	x14, [sp, #7544]
	ldr	x12, [sp, #7752]
	eor	x10, x15, x10
	str	x9, [sp, #7520]
	ldr	x9, [sp, #7536]
	str	x10, [sp, #7528]
	ldr	x10, [sp, #7552]
	ldr	x13, [sp, #7760]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7768]
	str	x8, [sp, #7536]
	ldr	x8, [sp, #7560]
	ldr	x15, [sp, #7776]
	str	x9, [sp, #7544]
	eor	x9, x10, x12
	ldr	x10, [sp, #7568]
	eor	x8, x8, x13
	ldr	x18, [sp, #7784]
	ldr	x12, [sp, #7576]
	ldr	x13, [sp, #7584]
	ldr	x14, [sp, #7792]
	ldr	x0, [sp, #7592]
	str	x8, [sp, #7560]
	eor	x8, x10, x11
	ldr	x16, [sp, #7800]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #3424
	str	x9, [sp, #7552]
	eor	x9, x12, x15
	ldr	x13, [sp, #7808]
	str	x8, [sp, #7568]
	ldr	x8, [sp, #7608]
	ldr	x12, [sp, #7600]
	ldr	x14, [sp, #7816]
	str	x9, [sp, #7576]
	eor	x8, x8, x13
	ldr	x9, [sp, #7616]
	str	x10, [sp, #7584]
	eor	x12, x12, x16
	ldr	x10, [sp, #7824]
	str	x11, [sp, #7592]
	eor	x9, x9, x14
	ldr	x11, [sp, #7624]
	ldr	x13, [sp, #7832]
	str	x8, [sp, #7608]
	ldr	x8, [sp, #7632]
	ldr	x17, [sp, #7648]
	eor	x10, x11, x10
	str	x12, [sp, #7600]
	ldr	x11, [sp, #7840]
	eor	x8, x8, x13
	str	x9, [sp, #7616]
	ldr	x9, [sp, #7640]
	ldr	x12, [sp, #7848]
	str	x8, [sp, #7632]
	eor	x9, x9, x11
	str	x10, [sp, #7624]
	eor	x8, x17, x12
	str	x9, [sp, #7640]
	str	x8, [sp, #7648]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #7856]
	b	.LBB4_15
.LBB4_20:
	add	x0, sp, #3, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #200
	add	x0, x0, #3776
	add	x1, x1, #3424
	bl	memcpy
	cmp	x23, #137
	b.hs	.LBB4_48
	add	x0, sp, #3, lsl #12
	mov	x1, x20
	mov	x2, x23
	add	x0, x0, #2176
	str	xzr, [sp, #14592]
	str	xzr, [sp, #14584]
	str	xzr, [sp, #14576]
	str	xzr, [sp, #14568]
	str	xzr, [sp, #14560]
	str	xzr, [sp, #14552]
	str	xzr, [sp, #14544]
	str	xzr, [sp, #14536]
	str	xzr, [sp, #14528]
	str	xzr, [sp, #14520]
	str	xzr, [sp, #14512]
	str	xzr, [sp, #14504]
	str	xzr, [sp, #14496]
	str	xzr, [sp, #14488]
	str	xzr, [sp, #14480]
	str	xzr, [sp, #14472]
	str	xzr, [sp, #14464]
	bl	memcpy
	add	x9, sp, #3, lsl #12
	add	x21, sp, #3, lsl #12
	ldr	x0, [sp, #16072]
	add	x9, x9, #2176
	add	x21, x21, #2176
	ldrb	w8, [x9, x23]
	eor	w8, w8, #0x1
	strb	w8, [x9, x23]
	ldr	x8, [sp, #16064]
	ldr	x10, [sp, #14464]
	ldr	x11, [sp, #14472]
	ldr	x12, [sp, #14480]
	ldrb	w9, [x21, #135]
	ldr	x13, [sp, #14488]
	eor	x8, x8, x10
	ldr	x10, [sp, #16080]
	eor	x11, x0, x11
	ldr	x0, [sp, #16088]
	ldr	x14, [sp, #14496]
	ldr	x15, [sp, #14504]
	str	x8, [sp, #16064]
	eor	x8, x10, x12
	ldr	x10, [sp, #16096]
	ldr	x12, [sp, #16104]
	eor	w9, w9, #0x80
	str	x11, [sp, #16072]
	eor	x11, x0, x13
	ldr	x16, [sp, #14512]
	ldr	x17, [sp, #14520]
	strb	w9, [x21, #135]
	ldr	x9, [sp, #14528]
	ldr	x13, [sp, #16128]
	str	x8, [sp, #16080]
	eor	x8, x10, x14
	ldr	x10, [sp, #16112]
	str	x11, [sp, #16088]
	eor	x11, x12, x15
	ldr	x12, [sp, #16120]
	ldr	x14, [sp, #14552]
	str	x11, [sp, #16104]
	ldr	x11, [sp, #16152]
	str	x8, [sp, #16096]
	eor	x8, x10, x16
	eor	x12, x12, x17
	eor	x9, x13, x9
	ldr	x18, [sp, #14536]
	ldr	x1, [sp, #14544]
	ldr	x10, [sp, #16136]
	ldr	x13, [sp, #16144]
	str	x8, [sp, #16112]
	ldr	x8, [sp, #14560]
	str	x12, [sp, #16120]
	ldr	x12, [sp, #16160]
	eor	x11, x11, x14
	ldr	x14, [sp, #14568]
	str	x9, [sp, #16128]
	ldr	x9, [sp, #16168]
	eor	x10, x10, x18
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x10, [sp, #16136]
	ldr	x10, [sp, #14576]
	eor	x9, x9, x14
	str	x13, [sp, #16144]
	ldr	x12, [sp, #16176]
	ldr	x13, [sp, #14584]
	str	x11, [sp, #16152]
	ldr	x11, [sp, #16184]
	str	x8, [sp, #16160]
	ldr	x8, [sp, #14592]
	add	x0, sp, #3, lsl #12
	str	x9, [sp, #16168]
	ldr	x9, [sp, #16192]
	eor	x10, x12, x10
	eor	x11, x11, x13
	add	x0, x0, #3776
	str	x10, [sp, #16176]
	eor	x8, x9, x8
	str	x11, [sp, #16184]
	str	x8, [sp, #16192]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #16080]
	ldr	x9, [sp, #16072]
	add	x27, x27, #1
	ldr	x10, [sp, #16064]
	add	x22, sp, #1, lsl #12
	cmp	x27, #10
	add	x22, x22, #3424
	mov	w23, w26
	mov	x26, x19
	str	x8, [sp, #14480]
	str	x9, [sp, #14472]
	str	x10, [sp, #14464]
	str	x10, [sp, #12064]
	str	x9, [sp, #12072]
	str	w8, [sp, #12080]
	b.ne	.LBB4_6
	mov	w8, #20
	add	x9, sp, #4, lsl #12
	ldr	w11, [sp, #12080]
	add	x9, x9, #484
	madd	x8, x26, x8, x9
	ldr	x10, [sp, #12072]
	ldr	x9, [sp, #12064]
	str	w11, [sp, #7536]
	add	x26, x26, #1
	ldr	x25, [sp, #40]
	str	x10, [sp, #7528]
	cmp	x26, #17
	str	x9, [sp, #7520]
	str	w11, [x8, #16]
	ldr	x11, [sp, #72]
	stp	x9, x10, [x8]
	mov	w9, #220
	mov	w10, #3
	b.ne	.LBB4_5
	add	x0, sp, #1, lsl #12
	mov	w8, #4
	mov	w1, wzr
	add	x0, x0, #3424
	mov	w2, #344
	add	x19, sp, #1, lsl #12
	strb	wzr, [x24]
	add	x19, x19, #3424
	stur	x11, [x24, #1]
	strb	w8, [x24, #9]
	stur	w23, [x24, #10]
	stur	xzr, [x24, #14]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, sp, #80
	mov	w2, #20
	add	x0, x0, #3424
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #22
	add	x0, x0, #3424
	add	x1, x1, #3776
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #4, lsl #12
	mov	w2, #340
	add	x0, x0, #3424
	add	x1, x1, #484
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #1, lsl #12
	sub	x0, x29, #40
	add	x1, x1, #3424
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldr	x8, [sp, #24]
	ldr	w4, [sp, #5280]
	add	x0, sp, #1, lsl #12
	add	x2, sp, #3, lsl #12
	add	x21, sp, #120
	add	x0, x0, #3424
	str	x8, [sp, #16072]
	ldr	w8, [sp, #36]
	add	x1, sp, #80
	add	x2, x2, #3776
	sub	x3, x29, #40
	str	xzr, [sp, #16064]
	str	w8, [sp, #16080]
	mov	w8, #4360
	add	x5, x21, x8
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_49
	ldur	x8, [x19, #41]
	ldur	x9, [x19, #49]
	add	x0, sp, #1, lsl #12
	ldur	w10, [x19, #57]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #3424
	add	x1, sp, #80
	add	x2, x2, #3776
	add	x3, x3, #2176
	add	x4, sp, #120
	mov	w5, #5
	str	x8, [sp, #14464]
	add	x20, sp, #120
	str	x9, [sp, #14472]
	str	w10, [sp, #14480]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #7520]
	ldr	x9, [sp, #7528]
	add	x0, sp, #1, lsl #12
	ldr	x11, [sp, #16]
	ldr	w10, [sp, #7536]
	add	x2, sp, #3, lsl #12
	stp	x8, x9, [x29, #-40]
	ldr	w4, [sp, #6084]
	mov	w9, #1
	lsr	x8, x11, #10
	str	w10, [x24, #1160]
	ubfx	w10, w11, #5, #5
	add	x0, x0, #3424
	add	x1, sp, #80
	add	x2, x2, #3776
	str	x8, [sp, #16072]
	mov	w8, #5164
	sub	x3, x29, #40
	add	x5, x21, x8
	str	x9, [sp, #16064]
	str	w10, [sp, #16080]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_49
	ldur	x8, [x19, #41]
	ldur	x9, [x19, #49]
	add	x0, sp, #1, lsl #12
	ldur	w10, [x19, #57]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #3424
	add	x1, sp, #80
	add	x2, x2, #3776
	add	x3, x3, #2176
	add	x4, x20, #100
	mov	w5, #5
	str	x8, [sp, #14464]
	str	x9, [sp, #14472]
	str	w10, [sp, #14480]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #7520]
	ldr	x9, [sp, #7528]
	add	x0, sp, #1, lsl #12
	ldr	w10, [sp, #7536]
	ldr	w4, [sp, #6888]
	add	x2, sp, #3, lsl #12
	stp	x8, x9, [x29, #-40]
	ldr	w9, [sp, #12]
	mov	w8, #2
	str	x8, [sp, #16064]
	mov	w8, #5968
	add	x0, x0, #3424
	lsr	w9, w9, #5
	add	x1, sp, #80
	add	x2, x2, #3776
	sub	x3, x29, #40
	add	x5, x21, x8
	str	w10, [x24, #1160]
	str	xzr, [sp, #16072]
	str	w9, [sp, #16080]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_49
	ldur	x8, [x19, #41]
	ldur	x9, [x19, #49]
	add	x0, sp, #1, lsl #12
	ldur	w10, [x19, #57]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	str	x8, [sp, #14464]
	add	x8, sp, #120
	add	x0, x0, #3424
	add	x1, sp, #80
	add	x2, x2, #3776
	add	x3, x3, #2176
	add	x4, x8, #200
	mov	w5, #20
	str	x9, [sp, #14472]
	str	w10, [sp, #14480]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #7520]
	ldr	x9, [sp, #7528]
	ldrb	w10, [sp, #100]
	ldr	w11, [sp, #7536]
	stp	x8, x9, [x29, #-40]
	ldrb	w8, [x24, #1144]
	str	w11, [x24, #1160]
	cmp	w8, w10
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1145]
	ldrb	w9, [sp, #101]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1146]
	ldrb	w9, [sp, #102]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1147]
	ldrb	w9, [sp, #103]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1148]
	ldrb	w9, [sp, #104]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1149]
	ldrb	w9, [sp, #105]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1150]
	ldrb	w9, [sp, #106]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1151]
	ldrb	w9, [sp, #107]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1152]
	ldrb	w9, [sp, #108]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1153]
	ldrb	w9, [sp, #109]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1154]
	ldrb	w9, [sp, #110]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1155]
	ldrb	w9, [sp, #111]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1156]
	ldrb	w9, [sp, #112]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1157]
	ldrb	w9, [sp, #113]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1158]
	ldrb	w9, [sp, #114]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1159]
	ldrb	w9, [sp, #115]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1160]
	ldrb	w9, [sp, #116]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1161]
	ldrb	w9, [sp, #117]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1162]
	ldrb	w9, [sp, #118]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x24, #1163]
	ldrb	w9, [sp, #119]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	mov	w0, #1
	b	.LBB4_50
.LBB4_47:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
	mov	x0, x23
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_48:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
	mov	x0, xzr
	mov	x1, x23
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB4_49:
	mov	x0, xzr
.LBB4_50:
	add	sp, sp, #4, lsl #12
	add	sp, sp, #864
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
	sub	sp, sp, #1, lsl #12
	ldr	xzr, [sp], #-192
	mov	x19, x0
	add	x23, sp, #1, lsl #12
	add	x25, sp, #1, lsl #12
	mov	w1, wzr
	add	x0, sp, #84
	mov	w2, #2260
	add	x23, x23, #3920
	add	x25, x25, #552
	add	x28, sp, #2344
	mov	w20, #2260
	add	x26, sp, #84
	bl	memset
	ldr	x9, [x19, #1024]
	ldr	x8, [x19, #1032]
	mov	x21, xzr
	ldr	x10, [x19, #1088]
	ldr	x22, [x19, #1040]
	mov	w27, #8
	stp	x8, x9, [sp]
	ldr	x9, [x19, #1048]
	ldr	x8, [x19, #1056]
	stp	x9, x8, [sp, #16]
	ldr	x9, [x19, #1064]
	ldr	x8, [x19, #1072]
	stp	x8, x9, [sp, #64]
	ldr	x8, [x19, #1096]
	ldr	x9, [x19, #1080]
	stp	x8, x10, [sp, #32]
	ldr	w8, [x19, #1104]
	add	x19, x19, #1112
	stp	x8, x9, [sp, #48]
.LBB5_1:
	ldr	x8, [x19, x21]
	subs	x24, x20, #8
	add	x0, x26, x21
	csel	x2, x20, x27, lo
	add	x1, sp, #2384
	str	x8, [x28, #40]
	bl	memcpy
	cmn	x24, #4
	add	x21, x21, #8
	mov	x20, x24
	b.ne	.LBB5_1
	ldp	x9, x10, [sp]
	mov	x8, xzr
	add	x20, sp, #2344
	str	w22, [sp, #2360]
	stp	x10, x9, [x28]
	lsr	x9, x22, #32
	add	x10, sp, #1, lsl #12
	add	x10, x10, #2232
	str	w9, [sp, #2364]
	ldp	x9, x11, [sp, #16]
	stp	x9, x11, [x28, #24]
	add	x9, sp, #84
.LBB5_3:
	add	x11, x9, x8
	add	x13, x10, x8
	add	x8, x8, #20
	ldur	x12, [x11, #20]
	ldur	x14, [x11, #28]
	ldr	w11, [x11, #36]
	cmp	x8, #1600
	stp	x12, x14, [x13]
	str	w11, [x13, #16]
	b.ne	.LBB5_3
	add	x8, x9, x8
	ldr	x19, [sp, #48]
	add	x1, sp, #1, lsl #12
	ldur	x9, [x8, #20]
	ldur	x10, [x8, #28]
	ldr	w12, [x8, #176]
	add	x1, x1, #2232
	mov	w2, #1600
	str	w19, [sp, #4624]
	str	x9, [x28, #2304]
	ldp	x9, x11, [x8, #40]
	str	x10, [x28, #2312]
	ldur	w10, [x8, #36]
	str	w12, [sp, #4804]
	ldr	w12, [x8, #216]
	stur	x9, [x25, #20]
	ldr	w9, [x8, #56]
	stur	x11, [x25, #28]
	ldur	x11, [x8, #68]
	str	w9, [sp, #4684]
	ldur	x9, [x8, #60]
	str	w10, [sp, #4664]
	ldr	w10, [x8, #76]
	stp	x9, x11, [x25, #40]
	ldr	w9, [x8, #96]
	str	w10, [sp, #4704]
	ldur	x10, [x8, #108]
	str	w9, [sp, #4724]
	ldp	x9, x11, [x8, #80]
	str	w12, [sp, #4844]
	ldr	w12, [x8, #256]
	stur	x9, [x25, #60]
	ldur	x9, [x8, #100]
	stur	x11, [x25, #68]
	stp	x9, x10, [x25, #80]
	ldp	x11, x9, [x8, #120]
	ldr	w10, [x8, #116]
	str	w12, [sp, #4884]
	stur	x9, [x25, #108]
	ldr	w9, [x8, #136]
	str	w10, [sp, #4744]
	ldur	x10, [x8, #140]
	str	w9, [sp, #4764]
	ldur	x9, [x8, #148]
	stur	x11, [x25, #100]
	ldr	w11, [x8, #156]
	stp	x10, x9, [x25, #120]
	ldp	x10, x9, [x8, #160]
	str	w11, [sp, #4784]
	ldur	x11, [x8, #180]
	stur	x9, [x25, #148]
	ldr	w9, [x8, #196]
	stur	x10, [x25, #140]
	ldur	x10, [x8, #188]
	str	w9, [sp, #4824]
	stp	x11, x10, [x25, #160]
	ldp	x10, x9, [x8, #200]
	ldur	x11, [x8, #220]
	stur	x9, [x25, #188]
	ldr	w9, [x8, #236]
	stur	x10, [x25, #180]
	ldur	x10, [x8, #228]
	str	w9, [sp, #4864]
	stp	x11, x10, [x25, #200]
	ldp	x10, x9, [x8, #240]
	add	x11, x8, #260
	stur	x10, [x25, #220]
	ldp	x11, x10, [x11]
	stur	x9, [x25, #228]
	ldr	w9, [x8, #276]
	str	w9, [sp, #4904]
	add	x9, sp, #1, lsl #12
	stp	x11, x10, [x25, #240]
	ldp	x12, x10, [x8, #280]
	add	x9, x9, #552
	ldr	w11, [x8, #296]
	add	x13, x9, #260
	stp	x12, x10, [x13]
	add	x10, x8, #300
	ldr	w12, [x8, #316]
	str	w11, [sp, #4924]
	ldp	x10, x11, [x10]
	str	w12, [sp, #4944]
	add	x13, x9, #300
	stp	x10, x11, [x25, #280]
	ldp	x12, x11, [x8, #320]
	ldr	w10, [x8, #336]
	stp	x12, x11, [x13]
	add	x11, x8, #340
	ldr	w12, [x8, #356]
	str	w10, [sp, #4964]
	ldp	x11, x10, [x11]
	str	w12, [sp, #4984]
	add	x13, x9, #340
	stp	x11, x10, [x25, #320]
	ldp	x12, x10, [x8, #360]
	ldr	w11, [x8, #376]
	stp	x12, x10, [x13]
	add	x10, x8, #380
	ldr	w12, [x8, #396]
	str	w11, [sp, #5004]
	ldp	x10, x11, [x10]
	str	w12, [sp, #5024]
	add	x13, x9, #380
	stp	x10, x11, [x25, #360]
	ldp	x12, x11, [x8, #400]
	ldr	w10, [x8, #416]
	stp	x12, x11, [x13]
	add	x11, x8, #420
	ldr	w12, [x8, #436]
	str	w10, [sp, #5044]
	ldp	x11, x10, [x11]
	str	w12, [sp, #5064]
	add	x13, x9, #420
	stp	x11, x10, [x25, #400]
	ldp	x12, x10, [x8, #440]
	ldr	w11, [x8, #456]
	stp	x12, x10, [x13]
	add	x10, x8, #460
	ldr	w12, [x8, #476]
	str	w11, [sp, #5084]
	ldp	x10, x11, [x10]
	str	w12, [sp, #5104]
	add	x13, x9, #460
	stp	x10, x11, [x25, #440]
	ldp	x12, x11, [x8, #480]
	ldr	w10, [x8, #496]
	stp	x12, x11, [x13]
	add	x11, x8, #500
	ldr	w12, [x8, #516]
	str	w10, [sp, #5124]
	ldp	x11, x10, [x11]
	str	w12, [sp, #5144]
	add	x12, x9, #500
	ldr	w13, [x8, #536]
	stp	x11, x10, [x25, #480]
	ldr	x10, [x8, #528]
	ldr	x11, [x8, #520]
	str	w13, [sp, #5164]
	ldr	w13, [x8, #576]
	stp	x11, x10, [x12]
	add	x10, x8, #540
	ldr	w11, [x8, #556]
	ldp	x10, x12, [x10]
	str	w13, [sp, #5204]
	str	w11, [sp, #5184]
	ldr	x11, [x8, #568]
	ldr	w13, [x8, #616]
	str	x10, [x25, #520]
	ldr	x10, [x8, #560]
	str	x12, [x25, #528]
	add	x12, x9, #540
	stp	x10, x11, [x12]
	add	x11, x8, #580
	ldr	w10, [x8, #596]
	ldp	x11, x12, [x11]
	str	w13, [sp, #5244]
	str	w10, [sp, #5224]
	ldr	x10, [x8, #608]
	str	x11, [x25, #560]
	ldr	x11, [x8, #600]
	str	x12, [x25, #568]
	add	x12, x9, #580
	add	x9, x9, #620
	stp	x11, x10, [x12]
	add	x10, x8, #620
	ldr	w11, [x8, #636]
	ldp	x10, x12, [x10]
	str	w11, [sp, #5264]
	ldr	x11, [x8, #648]
	str	x10, [x25, #600]
	ldr	x10, [x8, #640]
	ldr	w8, [x8, #656]
	str	x12, [x25, #608]
	ldr	w12, [sp, #100]
	stp	x10, x11, [x9]
	add	x9, sp, #2384
	ldur	x10, [sp, #84]
	str	w8, [sp, #5284]
	ldur	x8, [sp, #92]
	add	x11, x9, #2244
	add	x0, x9, #640
	add	x21, x9, #640
	str	w12, [sp, #4644]
	stp	x10, x8, [x11]
	bl	memcpy
	add	x1, sp, #1, lsl #12
	add	x0, sp, #2384
	mov	w2, #640
	add	x1, x1, #552
	bl	memcpy
	ldur	x8, [sp, #84]
	ldur	x9, [sp, #92]
	adrp	x11, .Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	add	x11, x11, :lo12:.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	ldur	x10, [x20, #20]
	add	x24, sp, #1, lsl #12
	stp	x8, x9, [x25]
	ldur	x8, [x20, #28]
	ldr	w9, [sp, #100]
	stur	x10, [x25, #20]
	ldr	w10, [sp, #2360]
	add	x24, x24, #2152
	stur	x8, [x25, #28]
	ldur	w8, [x20, #36]
	add	x0, sp, #1, lsl #12
	str	w10, [sp, #4704]
	add	x1, sp, #1, lsl #12
	add	x0, x0, #3944
	str	w8, [sp, #4684]
	ldp	x10, x8, [x28]
	str	w9, [sp, #4664]
	mov	w9, #12628
	add	x1, x1, #2232
	movk	w9, #12342, lsl #16
	mov	w2, #124
	stp	x10, x8, [x25, #40]
	ldp	x10, x8, [x11]
	str	w9, [sp, #4724]
	stur	x8, [x25, #68]
	ldp	x9, x8, [x25, #16]
	stur	x10, [x25, #60]
	stp	x9, x8, [x24, #96]
	ldp	x10, x8, [x25]
	stp	x10, x8, [x24, #80]
	ldp	x9, x8, [x25, #48]
	stp	x9, x8, [x24, #128]
	ldp	x10, x8, [x25, #32]
	stp	x10, x8, [x24, #112]
	ldp	x9, x8, [x25, #64]
	stp	x9, x8, [x24, #144]
	ldp	x8, x9, [sp, #64]
	stp	x9, x8, [x24, #160]
	ldr	x9, [sp, #56]
	ldr	x8, [sp, #40]
	stp	x9, x8, [x24, #176]
	ldr	x9, [sp, #32]
	rev	w8, w19
	str	w8, [sp, #72]
	str	x9, [x24, #192]
	str	w8, [sp, #6448]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	ldp	x8, x9, [x23, #24]
	ldr	w10, [sp, #8056]
	lsl	x10, x10, #32
	lsr	x12, x8, #2
	and	x14, x9, #0xaaaaaaaaaaaaaaaa
	lsr	x13, x9, #2
	sub	x14, x14, x14, lsr #1
	and	x11, x8, #0x1111111111111111
	and	x9, x9, #0x1111111111111111
	and	x12, x12, #0x1111111111111111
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
	lsr	x16, x8, #2
	and	x8, x8, #0x3333333333333333
	lsr	x15, x13, #2
	and	x14, x14, #0x5555555555555555
	add	x9, x9, x9, lsr #4
	sub	x10, x10, x14
	and	x16, x16, #0x3333333333333333
	add	x12, x12, x12, lsr #4
	and	x14, x15, #0x3333333333333333
	lsr	x15, x10, #2
	add	x8, x8, x16
	and	x13, x13, #0x3333333333333333
	mov	x16, #72340172838076673
	add	x11, x11, x11, lsr #4
	add	x8, x8, x8, lsr #4
	and	x9, x9, #0xf0f0f0f0f0f0f0f
	add	x13, x13, x14
	and	x12, x12, #0xf0f0f0f0f0f0f0f
	and	x10, x10, #0x3333333333333333
	and	x14, x15, #0x3333333333333333
	mul	x9, x9, x16
	add	x10, x10, x14
	and	x11, x11, #0xf0f0f0f0f0f0f0f
	and	x8, x8, #0xf0f0f0f0f0f0f0f
	add	x13, x13, x13, lsr #4
	add	x10, x10, x10, lsr #4
	mul	x12, x12, x16
	and	x13, x13, #0xf0f0f0f0f0f0f0f
	and	x10, x10, #0xf0f0f0f0f0f0f0f
	mul	x11, x11, x16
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
	cmp	w8, #160
	b.ne	.LBB5_51
	add	x8, sp, #1, lsl #12
	add	x9, sp, #1, lsl #12
	mov	w10, #80
	add	x8, x8, #2152
	add	x9, x9, #3944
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
	add	x8, sp, #1, lsl #12
	add	x10, sp, #1, lsl #12
	mov	x12, xzr
	add	x8, x8, #552
	add	x10, x10, #2152
	mov	w13, #20
	add	x19, x8, #200
	mov	w27, #136
	str	x21, [sp, #24]
	b	.LBB5_9
.LBB5_8:
	ldr	x12, [sp, #56]
	add	x9, sp, #1, lsl #12
	mov	w13, #20
	add	x9, x9, #2232
	ldr	x8, [x24, #1712]
	ldr	x10, [x24, #1720]
	madd	x9, x12, x13, x9
	ldr	w11, [sp, #7976]
	add	x12, x12, #1
	stp	x8, x10, [x25]
	ldr	x21, [sp, #24]
	cmp	x12, #80
	str	w11, [sp, #4664]
	stp	x8, x10, [x9]
	add	x10, sp, #1, lsl #12
	add	x10, x10, #2152
	str	w11, [x9, #16]
	b.eq	.LBB5_28
.LBB5_9:
	madd	x8, x12, x13, x21
	ldrb	w28, [x10, x12]
	str	x12, [sp, #56]
	cmp	x28, #2
	ldp	x9, x10, [x8]
	ldr	w8, [x8, #16]
	str	w8, [sp, #7976]
	str	x9, [x24, #1712]
	str	x10, [x24, #1720]
	b.hi	.LBB5_8
	ldr	x8, [sp, #56]
	rev	w8, w8
	str	w8, [sp, #64]
.LBB5_11:
	ldr	x8, [x24, #1712]
	ldr	x9, [x24, #1720]
	add	x0, sp, #1, lsl #12
	ldr	w10, [sp, #7976]
	add	x0, x0, #552
	mov	w1, wzr
	str	x8, [x24, #1736]
	ldr	w8, [sp, #72]
	mov	w2, #344
	str	x9, [x24, #1744]
	ldr	w9, [sp, #64]
	stur	w8, [x23, #10]
	rev	w8, w28
	str	w10, [sp, #8000]
	str	x28, [x24, #1760]
	strb	wzr, [x24, #1768]
	stur	xzr, [x23, #1]
	strb	wzr, [x23, #9]
	stur	w9, [x23, #14]
	stur	w8, [x23, #18]
	bl	memset
	ldr	x10, [x25, #336]
	ldur	x8, [x20, #20]
	ldur	x9, [x20, #28]
	ldur	w11, [x20, #36]
	add	x21, x10, #20
	stp	x8, x9, [x19]
	cmp	x21, #136
	str	w11, [x19, #16]
	str	x21, [x25, #336]
	b.ne	.LBB5_13
	ldp	x8, x9, [x25, #200]
	ldr	x1, [x25, #280]
	ldp	x16, x0, [x25]
	ldp	x10, x11, [x25, #216]
	ldp	x12, x13, [x25, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [x25, #16]
	stp	x8, x9, [x25]
	ldp	x14, x15, [x25, #248]
	ldp	x17, x18, [x25, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	add	x0, sp, #1, lsl #12
	ldp	x9, x11, [x25, #32]
	stp	x8, x10, [x25, #16]
	add	x0, x0, #552
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [x25, #48]
	stp	x8, x10, [x25, #32]
	ldp	x13, x10, [x25, #80]
	eor	x8, x9, x14
	ldp	x12, x9, [x25, #64]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [x25, #48]
	ldp	x14, x8, [x25, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [x25, #64]
	ldp	x11, x12, [x25, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x25, #304]
	stp	x13, x10, [x25, #80]
	eor	x8, x11, x8
	ldp	x11, x10, [x25, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x25, #96]
	ldp	x13, x8, [x25, #320]
	eor	x9, x11, x9
	ldr	x11, [x25, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x25, #112]
	str	x8, [x25, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x21, xzr
	str	xzr, [x25, #336]
.LBB5_13:
	add	x20, sp, #1, lsl #12
	add	x28, x28, #1
	mov	w26, #22
	add	x20, x20, #3920
	b	.LBB5_15
.LBB5_14:
	sub	x26, x26, x22
	add	x20, x20, x22
	cbz	x26, .LBB5_19
.LBB5_15:
	sub	x8, x27, x21
	cmp	x26, x8
	csel	x22, x26, x8, lo
	add	x1, x22, x21
	cmp	x1, x21
	b.lo	.LBB5_27
	cmp	x1, #137
	b.hs	.LBB5_27
	add	x0, x19, x21
	mov	x1, x20
	mov	x2, x22
	bl	memcpy
	ldr	x8, [x25, #336]
	add	x21, x8, x22
	cmp	x21, #136
	str	x21, [x25, #336]
	b.ne	.LBB5_14
	ldp	x8, x9, [x25, #200]
	ldr	x1, [x25, #280]
	ldp	x16, x0, [x25]
	ldp	x10, x11, [x25, #216]
	ldp	x12, x13, [x25, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [x25, #16]
	stp	x8, x9, [x25]
	ldp	x14, x15, [x25, #248]
	ldp	x17, x18, [x25, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	add	x0, sp, #1, lsl #12
	ldp	x9, x11, [x25, #32]
	stp	x8, x10, [x25, #16]
	add	x0, x0, #552
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [x25, #48]
	stp	x8, x10, [x25, #32]
	ldp	x13, x10, [x25, #80]
	eor	x8, x9, x14
	ldp	x12, x9, [x25, #64]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [x25, #48]
	ldp	x14, x8, [x25, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [x25, #64]
	ldp	x11, x12, [x25, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x25, #304]
	stp	x13, x10, [x25, #80]
	eor	x8, x11, x8
	ldp	x11, x10, [x25, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x25, #96]
	ldp	x13, x8, [x25, #320]
	eor	x9, x11, x9
	ldr	x11, [x25, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x25, #112]
	str	x8, [x25, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x21, xzr
	str	xzr, [x25, #336]
	b	.LBB5_14
.LBB5_19:
	add	x20, sp, #1, lsl #12
	mov	w26, #20
	add	x20, x20, #3888
	b	.LBB5_21
.LBB5_20:
	sub	x26, x26, x22
	add	x20, x20, x22
	cbz	x26, .LBB5_25
.LBB5_21:
	sub	x8, x27, x21
	cmp	x26, x8
	csel	x22, x26, x8, lo
	add	x1, x22, x21
	cmp	x1, x21
	b.lo	.LBB5_27
	cmp	x1, #137
	b.hs	.LBB5_27
	add	x0, x19, x21
	mov	x1, x20
	mov	x2, x22
	bl	memcpy
	ldr	x8, [x25, #336]
	add	x21, x8, x22
	cmp	x21, #136
	str	x21, [x25, #336]
	b.ne	.LBB5_20
	ldp	x8, x9, [x25, #200]
	ldr	x1, [x25, #280]
	ldp	x16, x0, [x25]
	ldp	x10, x11, [x25, #216]
	ldp	x12, x13, [x25, #232]
	eor	x8, x16, x8
	eor	x9, x0, x9
	ldp	x16, x0, [x25, #16]
	stp	x8, x9, [x25]
	ldp	x14, x15, [x25, #248]
	ldp	x17, x18, [x25, #264]
	eor	x8, x16, x10
	eor	x10, x0, x11
	add	x0, sp, #1, lsl #12
	ldp	x9, x11, [x25, #32]
	stp	x8, x10, [x25, #16]
	add	x0, x0, #552
	eor	x8, x9, x12
	eor	x10, x11, x13
	ldp	x9, x11, [x25, #48]
	stp	x8, x10, [x25, #32]
	ldp	x13, x10, [x25, #80]
	eor	x8, x9, x14
	ldp	x12, x9, [x25, #64]
	eor	x11, x11, x15
	eor	x13, x13, x1
	stp	x8, x11, [x25, #48]
	ldp	x14, x8, [x25, #288]
	eor	x12, x12, x17
	eor	x9, x9, x18
	stp	x12, x9, [x25, #64]
	ldp	x11, x12, [x25, #96]
	eor	x10, x10, x14
	ldp	x14, x9, [x25, #304]
	stp	x13, x10, [x25, #80]
	eor	x8, x11, x8
	ldp	x11, x10, [x25, #112]
	eor	x12, x12, x14
	stp	x8, x12, [x25, #96]
	ldp	x13, x8, [x25, #320]
	eor	x9, x11, x9
	ldr	x11, [x25, #128]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x25, #112]
	str	x8, [x25, #128]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x21, xzr
	str	xzr, [x25, #336]
	b	.LBB5_20
.LBB5_25:
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #200
	add	x0, x0, #3944
	add	x1, x1, #552
	bl	memcpy
	cmp	x21, #137
	b.hs	.LBB5_53
	sub	x0, x29, #144
	mov	x1, x19
	mov	x2, x21
	stp	xzr, xzr, [x23, #344]
	stp	xzr, xzr, [x23, #328]
	stp	xzr, xzr, [x23, #312]
	stp	xzr, xzr, [x23, #296]
	stp	xzr, xzr, [x23, #280]
	stp	xzr, xzr, [x23, #264]
	stp	xzr, xzr, [x23, #248]
	stp	xzr, xzr, [x23, #232]
	str	xzr, [x23, #224]
	bl	memcpy
	sub	x9, x29, #144
	ldrb	w8, [x9, x21]
	eor	w8, w8, #0x1
	strb	w8, [x9, x21]
	ldp	x8, x0, [x23, #24]
	ldrb	w9, [x23, #359]
	ldp	x10, x11, [x23, #224]
	ldr	x1, [x23, #304]
	ldp	x12, x13, [x23, #240]
	eor	w9, w9, #0x80
	ldp	x14, x15, [x23, #256]
	strb	w9, [x23, #359]
	eor	x8, x8, x10
	eor	x11, x0, x11
	ldp	x10, x0, [x23, #40]
	stp	x8, x11, [x23, #24]
	ldp	x16, x17, [x23, #272]
	ldp	x9, x18, [x23, #288]
	eor	x8, x10, x12
	ldp	x10, x12, [x23, #56]
	eor	x11, x0, x13
	add	x0, sp, #1, lsl #12
	stp	x8, x11, [x23, #40]
	add	x0, x0, #3944
	eor	x8, x10, x14
	eor	x11, x12, x15
	ldp	x10, x12, [x23, #72]
	stp	x8, x11, [x23, #56]
	eor	x8, x10, x16
	ldp	x13, x10, [x23, #88]
	eor	x12, x12, x17
	stp	x8, x12, [x23, #72]
	ldp	x14, x8, [x23, #312]
	eor	x9, x13, x9
	ldp	x13, x11, [x23, #104]
	eor	x10, x10, x18
	stp	x9, x10, [x23, #88]
	ldp	x12, x9, [x23, #120]
	eor	x11, x11, x14
	ldp	x14, x10, [x23, #328]
	eor	x13, x13, x1
	eor	x8, x12, x8
	stp	x13, x11, [x23, #104]
	eor	x9, x9, x14
	ldp	x12, x11, [x23, #136]
	stp	x8, x9, [x23, #120]
	ldp	x13, x8, [x23, #344]
	ldr	x9, [x23, #152]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	stp	x10, x11, [x23, #136]
	str	x8, [x23, #152]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldp	x9, x8, [x23, #32]
	cmp	x28, #3
	ldr	x10, [x23, #24]
	add	x20, sp, #2344
	stp	x9, x8, [x23, #232]
	str	x10, [x24, #1712]
	str	x9, [x24, #1720]
	str	w8, [sp, #7976]
	b.ne	.LBB5_11
	b	.LBB5_8
.LBB5_27:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
	mov	x0, x21
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB5_28:
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #1600
	add	x0, x0, #552
	add	x1, x1, #2232
	add	x19, sp, #1, lsl #12
	add	x19, x19, #552
	bl	memcpy
	mov	w8, #1
	add	x0, sp, #1, lsl #12
	mov	w1, wzr
	strb	w8, [x23, #33]
	ldr	w8, [sp, #72]
	add	x0, x0, #2232
	mov	w2, #344
	strb	wzr, [x23, #24]
	stur	xzr, [x23, #25]
	stur	w8, [x23, #34]
	stur	xzr, [x23, #38]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, x20, #20
	mov	w2, #20
	add	x0, x0, #2232
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #2232
	add	x1, x1, #3944
	add	x21, sp, #1, lsl #12
	add	x21, x21, #3944
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #1600
	add	x0, x0, #2232
	add	x1, x1, #552
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #3832
	add	x1, x1, #2232
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w28, [x24, #1680]
	ldrb	w7, [x24, #1681]
	mov	x22, xzr
	ldrb	w6, [x24, #1682]
	ldrb	w5, [x24, #1683]
	add	x26, sp, #2384
	ldrb	w4, [x24, #1684]
	ldrb	w3, [x24, #1685]
	add	x27, sp, #2344
	ldrb	w2, [x24, #1686]
	ldrb	w1, [x24, #1687]
	ldrb	w0, [x24, #1688]
	ldrb	w18, [x24, #1689]
	ldrb	w17, [x24, #1690]
	ldrb	w16, [x24, #1691]
	ldrb	w15, [x24, #1692]
	ldrb	w14, [x24, #1693]
	ldrb	w13, [x24, #1694]
	ldrb	w10, [x24, #1695]
	ldrb	w9, [x24, #1696]
	ldrb	w12, [x24, #1697]
	ldrb	w11, [x24, #1698]
	ldrb	w8, [x24, #1699]
	ldr	x20, [sp, #48]
.LBB5_29:
	strb	w13, [x23, #38]
	mov	w13, #1
	lsl	x13, x13, x22
	strb	w28, [x23, #24]
	strb	w7, [x23, #25]
	tst	x13, x20
	strb	w6, [x23, #26]
	strb	w5, [x23, #27]
	strb	w4, [x23, #28]
	strb	w3, [x23, #29]
	strb	w2, [x23, #30]
	mov	w2, #344
	strb	w1, [x23, #31]
	mov	w1, wzr
	strb	w0, [x23, #32]
	add	x0, sp, #1, lsl #12
	strb	w18, [x23, #33]
	add	x0, x0, #2232
	strb	w17, [x23, #34]
	strb	w16, [x23, #35]
	strb	w15, [x23, #36]
	strb	w14, [x23, #37]
	strb	w10, [x23, #39]
	strb	w9, [x23, #40]
	csel	x9, x21, x26, eq
	strb	w12, [x23, #41]
	strb	w11, [x23, #42]
	csel	x11, x26, x21, eq
	strb	w8, [x23, #43]
	ldp	x10, x8, [x9]
	ldr	w9, [x9, #16]
	strb	wzr, [x25, #1600]
	stur	xzr, [x24, #1]
	stp	x10, x8, [x25]
	str	w9, [sp, #4664]
	ldp	x8, x9, [x11]
	stur	wzr, [x24, #10]
	stur	x8, [x19, #20]
	ldr	w8, [x11, #16]
	stur	x9, [x19, #28]
	mov	w9, #2
	stur	w8, [x19, #36]
	lsr	x8, x20, x22
	add	x22, x22, #1
	strb	w9, [x24, #9]
	rev	w9, w22
	lsr	x8, x8, #1
	stur	w9, [x24, #14]
	rev	w8, w8
	stur	w8, [x24, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, x27, #20
	mov	w2, #20
	add	x0, x0, #2232
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #2232
	add	x1, x1, #2152
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #40
	add	x0, x0, #2232
	add	x1, x1, #552
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #1, lsl #12
	sub	x0, x29, #144
	add	x1, x1, #2232
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w28, [x23, #224]
	ldrb	w7, [x23, #225]
	cmp	x22, #32
	ldrb	w6, [x23, #226]
	ldrb	w5, [x23, #227]
	add	x26, x26, #20
	ldrb	w4, [x23, #228]
	ldrb	w3, [x23, #229]
	ldrb	w2, [x23, #230]
	ldrb	w1, [x23, #231]
	ldrb	w0, [x23, #232]
	ldrb	w18, [x23, #233]
	ldrb	w17, [x23, #234]
	ldrb	w16, [x23, #235]
	ldrb	w15, [x23, #236]
	ldrb	w14, [x23, #237]
	ldrb	w13, [x23, #238]
	ldrb	w10, [x23, #239]
	ldrb	w9, [x23, #240]
	ldrb	w12, [x23, #241]
	ldrb	w11, [x23, #242]
	ldrb	w8, [x23, #243]
	b.ne	.LBB5_29
	ldrb	w19, [sp, #2344]
	cmp	w28, w19
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w19, [sp, #2345]
	cmp	w7, w19
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w7, [sp, #2346]
	cmp	w6, w7
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w6, [sp, #2347]
	cmp	w5, w6
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w5, [sp, #2348]
	cmp	w4, w5
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w4, [sp, #2349]
	cmp	w3, w4
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w3, [sp, #2350]
	cmp	w2, w3
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w2, [sp, #2351]
	cmp	w1, w2
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w1, [sp, #2352]
	cmp	w0, w1
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w0, [sp, #2353]
	cmp	w18, w0
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w18, [sp, #2354]
	cmp	w17, w18
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w17, [sp, #2355]
	cmp	w16, w17
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w16, [sp, #2356]
	cmp	w15, w16
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w15, [sp, #2357]
	cmp	w14, w15
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w14, [sp, #2358]
	cmp	w13, w14
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w13, [sp, #2359]
	cmp	w10, w13
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w10, [sp, #2360]
	cmp	w9, w10
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w9, [sp, #2361]
	cmp	w12, w9
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w9, [sp, #2362]
	cmp	w11, w9
	b.ne	.LBB5_51
	//APP
	//NO_APP
	ldrb	w9, [sp, #2363]
	cmp	w8, w9
	b.ne	.LBB5_51
	mov	w0, #1
	//APP
	//NO_APP
	b	.LBB5_52
.LBB5_51:
	mov	x0, xzr
.LBB5_52:
	add	sp, sp, #2, lsl #12
	add	sp, sp, #192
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
.LBB5_53:
	.cfi_restore_state
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
	mov	x0, xzr
	mov	x1, x21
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
	sub	sp, sp, #2240
	ldr	xzr, [sp]
	ldp	x8, x9, [x1]
	ldr	w10, [x1, #16]
	mov	x20, x1
	add	x1, sp, #984
	ldrb	w12, [x2]
	ldr	x11, [x2, #8]
	stp	x0, x5, [sp, #96]
	str	x9, [sp, #992]
	mov	w9, #7
	add	x0, sp, #184
	str	w10, [sp, #1000]
	rev	x11, x11
	strb	w9, [sp, #1013]
	ldp	x10, x9, [x3]
	str	x8, [sp, #984]
	add	x8, sp, #984
	str	x2, [sp, #136]
	stur	x10, [x8, #42]
	ldr	w10, [x2, #16]
	mov	w2, #66
	stur	x9, [x8, #50]
	rev	w9, w4
	rev	w10, w10
	strb	w12, [sp, #1004]
	stp	w10, w12, [sp, #8]
	stur	w10, [x8, #30]
	ldr	w10, [x3, #16]
	str	x11, [sp]
	stur	x11, [x8, #21]
	stur	xzr, [x8, #34]
	stur	w10, [x8, #58]
	stur	w9, [x8, #62]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	ldrb	w8, [sp, #184]
	ldrb	w9, [sp, #185]
	ldrb	w10, [sp, #186]
	ldrb	w0, [sp, #188]
	ldrb	w7, [sp, #189]
	ldrb	w21, [sp, #190]
	lsr	w16, w8, #4
	lsr	w11, w9, #4
	and	w13, w8, #0xf
	and	w12, w9, #0xf
	ldrb	w8, [sp, #187]
	lsr	w14, w10, #4
	and	w15, w10, #0xf
	add	w9, w16, w13
	add	w10, w11, w12
	str	w11, [sp, #132]
	lsr	x11, x8, #4
	add	w9, w9, w10
	add	w10, w14, w15
	and	x8, x8, #0xf
	and	x23, x0, #0xf
	add	w9, w9, w10
	str	x8, [sp, #40]
	and	x10, x7, #0xf
	add	x9, x11, w9, uxtb
	ldrb	w19, [sp, #191]
	and	x24, x21, #0xf
	stp	w13, w12, [sp, #116]
	ldrb	w13, [sp, #192]
	ldrb	w22, [sp, #196]
	add	x8, x9, x8
	str	x11, [sp, #56]
	and	x11, x7, #0xf
	add	x8, x8, x0, lsr #4
	and	x9, x19, #0xf
	and	x25, x13, #0xf
	stp	x9, x11, [sp, #24]
	and	x27, x22, #0xf
	ldrb	w17, [sp, #200]
	add	x8, x8, x23
	stp	w15, w14, [sp, #88]
	ldrb	w14, [sp, #194]
	add	x8, x8, x7, lsr #4
	ldrb	w15, [sp, #198]
	str	w16, [sp, #76]
	and	x26, x14, #0xf
	and	x30, x17, #0xf
	ldrb	w18, [sp, #202]
	add	x8, x8, x10
	and	x10, x19, #0xf
	and	x28, x15, #0xf
	add	x8, x8, x21, lsr #4
	and	x3, x18, #0xf
	add	x8, x8, x24
	add	x8, x8, x19, lsr #4
	add	x8, x8, x10
	add	x9, x8, x13, lsr #4
	ldrb	w8, [sp, #193]
	add	x9, x9, x25
	and	x11, x8, #0xf
	and	x10, x8, #0xf
	add	x9, x9, x8, lsr #4
	str	x10, [sp, #16]
	add	x9, x9, x11
	add	x10, x9, x14, lsr #4
	ldrb	w9, [sp, #195]
	add	x10, x10, x26
	and	x4, x9, #0xf
	add	x10, x10, x9, lsr #4
	add	x10, x10, x4
	add	x11, x10, x22, lsr #4
	ldrb	w10, [sp, #197]
	add	x11, x11, x27
	and	x5, x10, #0xf
	add	x11, x11, x10, lsr #4
	add	x11, x11, x5
	add	x12, x11, x15, lsr #4
	ldrb	w11, [sp, #199]
	add	x12, x12, x28
	and	x6, x11, #0xf
	add	x12, x12, x11, lsr #4
	add	x12, x12, x6
	add	x16, x12, x17, lsr #4
	ldrb	w12, [sp, #201]
	add	x16, x16, x30
	and	x2, x12, #0xf
	and	x1, x12, #0xf
	add	x16, x16, x12, lsr #4
	str	x1, [sp, #48]
	add	x16, x16, x2
	and	x2, x18, #0xf
	add	x1, x16, x18, lsr #4
	ldrb	w16, [sp, #203]
	str	x2, [sp, #64]
	add	x1, x1, x3
	and	x3, x16, #0xf
	and	x2, x16, #0xf
	add	x1, x1, x16, lsr #4
	str	x2, [sp, #80]
	add	x1, x1, x3
	cmp	x1, #375
	b.ne	.LBB12_21
	lsr	x8, x8, #4
	ldr	w1, [sp, #76]
	lsr	x0, x0, #4
	lsr	x13, x13, #4
	strb	w26, [sp, #165]
	add	x26, sp, #1872
	strb	w8, [sp, #162]
	ldr	x8, [sp, #16]
	strb	w1, [sp, #144]
	ldr	w1, [sp, #116]
	strb	w8, [sp, #163]
	lsr	x8, x9, #4
	lsr	x9, x22, #4
	strb	w1, [sp, #145]
	ldr	w1, [sp, #132]
	strb	w8, [sp, #166]
	lsr	x8, x10, #4
	strb	w1, [sp, #146]
	ldr	w1, [sp, #120]
	strb	w8, [sp, #170]
	lsr	x8, x11, #4
	ldr	x11, [sp, #136]
	strb	w1, [sp, #147]
	strb	w8, [sp, #174]
	lsr	x8, x12, #4
	ldr	w10, [x11, #16]
	ldp	w1, w2, [sp, #88]
	strb	w8, [sp, #178]
	ldr	x8, [sp, #48]
	mov	x12, xzr
	strb	w9, [sp, #168]
	lsr	x9, x15, #4
	strb	w8, [sp, #179]
	ldr	x8, [x11, #8]
	ldrb	w11, [x11]
	strb	w1, [sp, #149]
	ldr	x1, [sp, #56]
	rev	x8, x8
	strb	w0, [sp, #152]
	lsr	x0, x7, #4
	strb	w9, [sp, #172]
	lsr	x9, x17, #4
	str	x8, [sp, #120]
	rev	w8, w10
	add	x10, sp, #144
	strb	w2, [sp, #148]
	strb	w1, [sp, #150]
	ldp	x1, x2, [sp, #32]
	str	w8, [sp, #116]
	add	x8, sp, #184
	strb	w0, [sp, #154]
	lsr	x0, x21, #4
	add	x22, x8, #200
	strb	w9, [sp, #176]
	lsr	x9, x18, #4
	ldr	x8, [sp, #80]
	strb	w13, [sp, #160]
	lsr	x13, x14, #4
	strb	w1, [sp, #155]
	lsr	x1, x19, #4
	strb	w0, [sp, #156]
	ldr	x0, [sp, #24]
	strb	w9, [sp, #180]
	lsr	x9, x16, #4
	str	w11, [sp, #132]
	ldr	x11, [sp, #64]
	strb	w8, [sp, #183]
	ldr	x8, [sp, #104]
	strb	w13, [sp, #164]
	mov	w13, #20
	strb	w27, [sp, #169]
	mov	w27, #136
	strb	w2, [sp, #151]
	strb	w23, [sp, #153]
	strb	w24, [sp, #157]
	strb	w1, [sp, #158]
	strb	w0, [sp, #159]
	strb	w25, [sp, #161]
	strb	w4, [sp, #167]
	strb	w5, [sp, #171]
	strb	w28, [sp, #173]
	strb	w6, [sp, #175]
	strb	w30, [sp, #177]
	strb	w11, [sp, #181]
	strb	w9, [sp, #182]
	b	.LBB12_3
.LBB12_2:
	add	x8, sp, #984
	mov	w13, #20
	ldr	x9, [sp, #1816]
	madd	x8, x19, x13, x8
	ldr	x10, [sp, #1824]
	ldr	w11, [sp, #1832]
	add	x12, x19, #1
	stp	x9, x10, [sp, #184]
	cmp	x12, #40
	str	w11, [sp, #200]
	stp	x9, x10, [x8]
	add	x10, sp, #144
	str	w11, [x8, #16]
	ldr	x8, [sp, #104]
	b.eq	.LBB12_24
.LBB12_3:
	madd	x8, x12, x13, x8
	ldrb	w28, [x10, x12]
	mov	x19, x12
	cmp	x28, #14
	ldp	x9, x10, [x8]
	ldr	w8, [x8, #16]
	str	w8, [sp, #1832]
	str	x9, [sp, #1816]
	str	x10, [sp, #1824]
	b.hi	.LBB12_2
	rev	w8, w19
	str	w8, [sp, #136]
.LBB12_5:
	ldr	x8, [sp, #1816]
	ldr	x9, [sp, #1824]
	add	x0, sp, #184
	ldr	w10, [sp, #1832]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [sp, #1840]
	str	x9, [sp, #1848]
	ldp	w8, w9, [sp, #132]
	str	w10, [sp, #1856]
	str	x28, [sp, #1864]
	strb	w8, [sp, #1872]
	ldr	x8, [sp, #120]
	strb	wzr, [sp, #1881]
	stur	x8, [x26, #1]
	ldr	w8, [sp, #116]
	stur	w9, [x26, #14]
	stur	w8, [x26, #10]
	rev	w8, w28
	stur	w8, [x26, #18]
	bl	memset
	ldr	x10, [sp, #520]
	ldp	x8, x9, [x20]
	ldr	w11, [x20, #16]
	add	x25, x10, #20
	cmp	x25, #136
	stp	x8, x9, [x22]
	str	w11, [x22, #16]
	str	x25, [sp, #520]
	b.ne	.LBB12_7
	ldp	x9, x10, [sp, #384]
	ldr	x17, [sp, #312]
	ldp	x14, x15, [sp, #184]
	ldp	x8, x16, [sp, #400]
	ldp	x12, x13, [sp, #416]
	eor	x9, x14, x9
	eor	x10, x15, x10
	stp	x9, x10, [sp, #184]
	ldp	x9, x14, [sp, #200]
	ldp	x11, x15, [sp, #432]
	eor	x8, x9, x8
	eor	x9, x14, x16
	stp	x8, x9, [sp, #200]
	ldp	x10, x8, [sp, #216]
	ldp	x18, x14, [sp, #448]
	eor	x9, x10, x12
	eor	x8, x8, x13
	ldp	x10, x12, [sp, #232]
	stp	x9, x8, [sp, #216]
	ldp	x13, x0, [sp, #248]
	eor	x8, x10, x11
	eor	x9, x12, x15
	eor	x10, x13, x18
	eor	x11, x0, x14
	stp	x8, x9, [sp, #232]
	ldp	x16, x13, [sp, #464]
	stp	x10, x11, [sp, #248]
	ldp	x12, x8, [sp, #264]
	add	x0, sp, #184
	ldp	x9, x11, [sp, #280]
	ldp	x14, x10, [sp, #480]
	eor	x12, x12, x16
	eor	x8, x8, x13
	stp	x12, x8, [sp, #264]
	ldr	x12, [sp, #512]
	eor	x9, x9, x14
	eor	x10, x11, x10
	ldp	x13, x11, [sp, #496]
	stp	x9, x10, [sp, #280]
	ldp	x8, x9, [sp, #296]
	eor	x8, x8, x13
	eor	x9, x9, x11
	stp	x8, x9, [sp, #296]
	eor	x8, x17, x12
	str	x8, [sp, #312]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #520]
.LBB12_7:
	add	x28, x28, #1
	add	x23, sp, #1872
	mov	w21, #22
	b	.LBB12_9
.LBB12_8:
	sub	x21, x21, x24
	add	x23, x23, x24
	cbz	x21, .LBB12_13
.LBB12_9:
	sub	x8, x27, x25
	cmp	x21, x8
	csel	x24, x21, x8, lo
	add	x1, x24, x25
	cmp	x1, x25
	b.lo	.LBB12_23
	cmp	x1, #137
	b.hs	.LBB12_23
	add	x0, x22, x25
	mov	x1, x23
	mov	x2, x24
	bl	memcpy
	ldr	x8, [sp, #520]
	add	x25, x8, x24
	cmp	x25, #136
	str	x25, [sp, #520]
	b.ne	.LBB12_8
	ldp	x9, x10, [sp, #384]
	ldr	x17, [sp, #312]
	ldp	x14, x15, [sp, #184]
	ldp	x8, x16, [sp, #400]
	ldp	x12, x13, [sp, #416]
	eor	x9, x14, x9
	eor	x10, x15, x10
	stp	x9, x10, [sp, #184]
	ldp	x9, x14, [sp, #200]
	ldp	x11, x15, [sp, #432]
	eor	x8, x9, x8
	eor	x9, x14, x16
	stp	x8, x9, [sp, #200]
	ldp	x10, x8, [sp, #216]
	ldp	x18, x14, [sp, #448]
	eor	x9, x10, x12
	eor	x8, x8, x13
	ldp	x10, x12, [sp, #232]
	stp	x9, x8, [sp, #216]
	ldp	x13, x0, [sp, #248]
	eor	x8, x10, x11
	eor	x9, x12, x15
	eor	x10, x13, x18
	eor	x11, x0, x14
	stp	x8, x9, [sp, #232]
	ldp	x16, x13, [sp, #464]
	stp	x10, x11, [sp, #248]
	ldp	x12, x8, [sp, #264]
	add	x0, sp, #184
	ldp	x9, x11, [sp, #280]
	ldp	x14, x10, [sp, #480]
	eor	x12, x12, x16
	eor	x8, x8, x13
	stp	x12, x8, [sp, #264]
	ldr	x12, [sp, #512]
	eor	x9, x9, x14
	eor	x10, x11, x10
	ldp	x13, x11, [sp, #496]
	stp	x9, x10, [sp, #280]
	ldp	x8, x9, [sp, #296]
	eor	x8, x8, x13
	eor	x9, x9, x11
	stp	x8, x9, [sp, #296]
	eor	x8, x17, x12
	str	x8, [sp, #312]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #520]
	b	.LBB12_8
.LBB12_13:
	add	x23, sp, #1840
	mov	w21, #20
	b	.LBB12_15
.LBB12_14:
	sub	x21, x21, x24
	add	x23, x23, x24
	cbz	x21, .LBB12_19
.LBB12_15:
	sub	x8, x27, x25
	cmp	x21, x8
	csel	x24, x21, x8, lo
	add	x1, x24, x25
	cmp	x1, x25
	b.lo	.LBB12_23
	cmp	x1, #137
	b.hs	.LBB12_23
	add	x0, x22, x25
	mov	x1, x23
	mov	x2, x24
	bl	memcpy
	ldr	x8, [sp, #520]
	add	x25, x8, x24
	cmp	x25, #136
	str	x25, [sp, #520]
	b.ne	.LBB12_14
	ldp	x9, x10, [sp, #384]
	ldr	x17, [sp, #312]
	ldp	x14, x15, [sp, #184]
	ldp	x8, x16, [sp, #400]
	ldp	x12, x13, [sp, #416]
	eor	x9, x14, x9
	eor	x10, x15, x10
	stp	x9, x10, [sp, #184]
	ldp	x9, x14, [sp, #200]
	ldp	x11, x15, [sp, #432]
	eor	x8, x9, x8
	eor	x9, x14, x16
	stp	x8, x9, [sp, #200]
	ldp	x10, x8, [sp, #216]
	ldp	x18, x14, [sp, #448]
	eor	x9, x10, x12
	eor	x8, x8, x13
	ldp	x10, x12, [sp, #232]
	stp	x9, x8, [sp, #216]
	ldp	x13, x0, [sp, #248]
	eor	x8, x10, x11
	eor	x9, x12, x15
	eor	x10, x13, x18
	eor	x11, x0, x14
	stp	x8, x9, [sp, #232]
	ldp	x16, x13, [sp, #464]
	stp	x10, x11, [sp, #248]
	ldp	x12, x8, [sp, #264]
	add	x0, sp, #184
	ldp	x9, x11, [sp, #280]
	ldp	x14, x10, [sp, #480]
	eor	x12, x12, x16
	eor	x8, x8, x13
	stp	x12, x8, [sp, #264]
	ldr	x12, [sp, #512]
	eor	x9, x9, x14
	eor	x10, x11, x10
	ldp	x13, x11, [sp, #496]
	stp	x9, x10, [sp, #280]
	ldp	x8, x9, [sp, #296]
	eor	x8, x8, x13
	eor	x9, x9, x11
	stp	x8, x9, [sp, #296]
	eor	x8, x17, x12
	str	x8, [sp, #312]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x25, xzr
	str	xzr, [sp, #520]
	b	.LBB12_14
.LBB12_19:
	add	x0, sp, #1896
	add	x1, sp, #184
	mov	w2, #200
	bl	memcpy
	cmp	x25, #137
	b.hs	.LBB12_25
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
	ldr	x0, [sp, #1904]
	ldrb	w8, [x9, x25]
	eor	w8, w8, #0x1
	strb	w8, [x9, x25]
	ldp	x10, x11, [x29, #-144]
	ldr	x8, [sp, #1896]
	ldp	x12, x13, [x29, #-128]
	ldurb	w9, [x29, #-9]
	ldp	x14, x15, [x29, #-112]
	ldur	x1, [x29, #-64]
	eor	x8, x8, x10
	ldr	x10, [sp, #1912]
	eor	x11, x0, x11
	str	x8, [sp, #1896]
	ldp	x16, x17, [x29, #-96]
	eor	x8, x10, x12
	ldr	x10, [sp, #1928]
	ldr	x0, [sp, #1920]
	str	x8, [sp, #1912]
	eor	w9, w9, #0x80
	ldr	x12, [sp, #1936]
	eor	x8, x10, x14
	ldr	x10, [sp, #1944]
	sturb	w9, [x29, #-9]
	ldp	x9, x18, [x29, #-80]
	str	x11, [sp, #1904]
	eor	x11, x0, x13
	str	x8, [sp, #1928]
	eor	x8, x10, x16
	str	x11, [sp, #1920]
	eor	x11, x12, x15
	ldr	x12, [sp, #1952]
	ldr	x10, [sp, #1968]
	str	x8, [sp, #1944]
	ldr	x13, [sp, #1960]
	ldp	x14, x8, [x29, #-56]
	str	x11, [sp, #1936]
	ldr	x11, [sp, #1984]
	eor	x12, x12, x17
	eor	x10, x10, x18
	eor	x9, x13, x9
	ldr	x13, [sp, #1976]
	str	x12, [sp, #1952]
	ldr	x12, [sp, #1992]
	eor	x11, x11, x14
	str	x10, [sp, #1968]
	ldp	x14, x10, [x29, #-40]
	str	x9, [sp, #1960]
	ldr	x9, [sp, #2000]
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x13, [sp, #1976]
	ldr	x12, [sp, #2008]
	add	x0, sp, #1896
	eor	x9, x9, x14
	str	x8, [sp, #1992]
	ldp	x13, x8, [x29, #-24]
	str	x11, [sp, #1984]
	ldr	x11, [sp, #2016]
	str	x9, [sp, #2000]
	ldr	x9, [sp, #2024]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	str	x10, [sp, #2008]
	str	x11, [sp, #2016]
	str	x8, [sp, #2024]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #1912]
	ldr	x9, [sp, #1904]
	cmp	x28, #15
	ldr	x10, [sp, #1896]
	stp	x9, x8, [x29, #-136]
	str	x10, [sp, #1816]
	str	x9, [sp, #1824]
	str	w8, [sp, #1832]
	b.ne	.LBB12_5
	b	.LBB12_2
.LBB12_21:
	ldr	x8, [sp, #96]
	strb	wzr, [x8]
.LBB12_22:
	add	sp, sp, #2240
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
	mov	x0, x25
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB12_24:
	add	x0, sp, #184
	add	x1, sp, #984
	mov	w2, #800
	bl	memcpy
	ldr	w8, [sp, #12]
	mov	w19, #1
	add	x0, sp, #984
	mov	w1, wzr
	mov	w2, #344
	strb	w19, [sp, #1905]
	strb	w8, [sp, #1896]
	ldr	x8, [sp]
	stur	xzr, [x26, #38]
	stur	x8, [x26, #25]
	ldr	w8, [sp, #8]
	stur	w8, [x26, #34]
	bl	memset
	add	x0, sp, #984
	mov	x1, x20
	mov	w2, #20
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #984
	add	x1, sp, #1896
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #984
	add	x1, sp, #184
	mov	w2, #800
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1784
	add	x1, sp, #984
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x9, [sp, #144]
	ldr	x11, [sp, #96]
	strb	w19, [x11]
	str	x8, [sp, #984]
	ldp	x8, x10, [sp, #160]
	str	x9, [sp, #992]
	ldr	x9, [sp, #176]
	str	x8, [sp, #1000]
	ldr	x8, [sp, #1792]
	str	x9, [sp, #1016]
	str	x8, [sp, #1032]
	ldr	w8, [sp, #1800]
	str	x10, [sp, #1008]
	ldr	x10, [sp, #1784]
	str	w8, [sp, #1040]
	mov	x8, x9
	ldr	x9, [sp, #1032]
	stur	x8, [x11, #33]
	ldr	w8, [sp, #1040]
	stur	x9, [x11, #49]
	ldr	x9, [sp, #984]
	stur	w8, [x11, #57]
	ldr	x8, [sp, #992]
	stur	x9, [x11, #1]
	ldr	x9, [sp, #1000]
	stur	x8, [x11, #9]
	ldr	x8, [sp, #1008]
	str	x10, [sp, #1024]
	stur	x10, [x11, #41]
	stur	x9, [x11, #17]
	stur	x8, [x11, #25]
	b	.LBB12_22
.LBB12_25:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.24
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.24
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
	ldr	w10, [x3, #16]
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
	str	w10, [sp, #32]
.LBB13_1:
	mov	w10, #1
	ldp	x8, x9, [sp, #16]
	lsl	x10, x10, x23
	ldr	w11, [sp, #32]
	add	x0, sp, #176
	mov	w1, wzr
	mov	w2, #344
	strb	w26, [sp, #120]
	tst	x10, x24
	stp	x8, x9, [sp, #40]
	str	w11, [sp, #56]
	csel	x8, x19, x21, eq
	csel	x11, x21, x19, eq
	ldp	x9, x10, [x8]
	ldr	w8, [x8, #16]
	stur	x27, [sp, #121]
	str	w8, [sp, #96]
	stp	x9, x10, [sp, #80]
	ldp	x9, x8, [x11]
	strb	w28, [sp, #129]
	stur	wzr, [sp, #130]
	stur	x8, [x25, #28]
	lsr	x8, x24, x23
	add	x23, x23, #1
	stur	x9, [x25, #20]
	ldr	w9, [x11, #16]
	lsr	x8, x8, #1
	stur	w9, [x25, #36]
	rev	w9, w23
	rev	w8, w8
	stur	w9, [sp, #134]
	stur	w8, [sp, #138]
	bl	memset
	add	x0, sp, #176
	mov	x1, x22
	mov	w2, #20
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #176
	add	x1, sp, #120
	mov	w2, #22
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #176
	add	x1, sp, #80
	mov	w2, #40
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #144
	add	x1, sp, #176
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldp	x8, x9, [sp, #144]
	cmp	x20, x23
	ldr	w10, [sp, #160]
	add	x21, x21, #20
	stp	x8, x9, [sp, #16]
	str	w10, [sp, #32]
	b.ne	.LBB13_1
	ldp	x8, x9, [sp, #16]
	ldr	w10, [sp, #32]
	ldr	x11, [sp, #8]
	stp	x8, x9, [x11]
	str	w10, [x11, #16]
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
