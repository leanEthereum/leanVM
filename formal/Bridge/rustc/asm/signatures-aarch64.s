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
	sub	sp, sp, #480
	ldp	x8, x9, [x0]
	add	x24, sp, #1, lsl #12
	ldr	w10, [x0, #16]
	add	x19, sp, #3, lsl #12
	mov	x20, x2
	add	x24, x24, #3416
	add	x21, sp, #112
	add	x19, x19, #3768
	stp	x1, x8, [sp, #64]
	ldur	x8, [x0, #20]
	add	x22, x2, #120
	str	x9, [sp, #80]
	ldur	x9, [x0, #28]
	mov	w23, #220
	stur	x8, [sp, #92]
	ldr	w8, [x0, #36]
	stur	x9, [sp, #100]
	str	w8, [sp, #108]
	ldp	x9, x8, [x2]
	str	w10, [sp, #88]
	str	x9, [sp, #6888]
	ldr	w9, [x2, #16]
	str	x8, [sp, #6896]
	str	w9, [sp, #6904]
.LBB4_1:
	ldp	x8, x9, [x22, #-80]
	add	x1, sp, #3, lsl #12
	ldur	w10, [x22, #-64]
	add	x0, sp, #112
	add	x1, x1, #3768
	mov	w2, #200
	str	x8, [sp, #16056]
	ldur	x8, [x22, #-60]
	str	x9, [sp, #16064]
	ldur	x9, [x22, #-52]
	stur	x8, [x19, #20]
	ldur	w8, [x22, #-44]
	stur	x9, [x19, #28]
	stur	w8, [x19, #36]
	ldp	x9, x8, [x22, #-40]
	str	w10, [sp, #16072]
	ldur	w10, [x22, #-24]
	stp	x9, x8, [x19, #40]
	ldur	w8, [x22, #-4]
	ldur	x9, [x22, #-12]
	stur	w10, [x19, #56]
	ldur	x10, [x22, #20]
	stur	w8, [x19, #76]
	ldur	x8, [x22, #-20]
	stur	x9, [x19, #68]
	ldr	w9, [x22, #16]
	stur	x8, [x19, #60]
	stur	w9, [x19, #96]
	ldp	x9, x8, [x22]
	stur	x10, [x19, #100]
	stp	x9, x8, [x19, #80]
	ldr	w9, [x22, #36]
	ldur	x8, [x22, #28]
	stur	w9, [x19, #116]
	ldp	x10, x9, [x22, #40]
	stur	x8, [x19, #108]
	ldr	w8, [x22, #56]
	stp	x10, x9, [x19, #120]
	ldur	x9, [x22, #68]
	ldur	x10, [x22, #60]
	stur	w8, [x19, #136]
	ldr	w8, [x22, #76]
	stur	x9, [x19, #148]
	stur	x10, [x19, #140]
	ldp	x10, x9, [x22, #80]
	stur	w8, [x19, #156]
	ldr	w8, [x22, #96]
	stur	w8, [x19, #176]
	ldr	w8, [x22, #116]
	stp	x10, x9, [x19, #160]
	ldur	x9, [x22, #108]
	ldur	x10, [x22, #100]
	stur	w8, [x19, #196]
	stur	x9, [x19, #188]
	stur	x10, [x19, #180]
	bl	memcpy
	ldur	x8, [x22, #-100]
	ldur	x9, [x22, #-92]
	add	x0, sp, #3, lsl #12
	ldur	w10, [x22, #-84]
	add	x0, x0, #3768
	add	x1, sp, #112
	mov	w2, #220
	stp	x8, x9, [x21, #200]
	stur	w10, [x21, #216]
	bl	memcpy
	add	x8, x24, x23
	add	x1, sp, #3, lsl #12
	mov	w2, #220
	sub	x0, x8, #220
	add	x1, x1, #3768
	bl	memcpy
	add	x23, x23, #220
	add	x22, x22, #220
	cmp	x23, #3960
	b.ne	.LBB4_1
	add	x8, sp, #1, lsl #12
	mov	w1, wzr
	mov	w2, #500
	add	x8, x8, #2816
	add	x0, x8, #100
	bl	memset
	add	x8, x20, #3764
	ldr	w9, [x20, #3780]
	ldr	w11, [x20, #3900]
	ldp	x10, x8, [x8]
	add	x26, sp, #112
	str	w9, [sp, #128]
	ldr	x9, [x20, #3784]
	add	x12, x26, #340
	str	w11, [sp, #248]
	ldr	w11, [x20, #3960]
	add	x28, x26, #380
	stp	x10, x8, [sp, #112]
	ldr	x10, [x20, #3792]
	add	x8, x20, #3804
	stur	x9, [sp, #132]
	ldr	w9, [x20, #3800]
	add	x25, x26, #620
	stur	x10, [sp, #140]
	ldp	x10, x8, [x8]
	str	w9, [sp, #148]
	add	x24, x26, #660
	add	x19, x26, #700
	ldr	w9, [x20, #3820]
	str	w11, [sp, #308]
	add	x0, sp, #3, lsl #12
	stp	x10, x8, [sp, #152]
	ldr	w8, [x20, #3840]
	add	x10, x20, #3844
	str	w9, [sp, #168]
	ldr	x9, [x20, #3832]
	add	x0, x0, #3768
	str	w8, [sp, #188]
	ldr	x8, [x20, #3824]
	add	x1, sp, #112
	stur	x9, [sp, #180]
	ldr	w11, [x20, #4000]
	mov	w2, #800
	stur	x8, [sp, #172]
	ldp	x8, x9, [x10]
	ldr	x10, [x20, #3864]
	str	w11, [sp, #348]
	add	x11, x26, #260
	stp	x8, x9, [sp, #192]
	ldr	x8, [x20, #3872]
	ldr	w9, [x20, #3860]
	stur	x10, [x21, #100]
	add	x10, x20, #3884
	stur	x8, [x21, #108]
	ldr	w8, [x20, #3880]
	str	w9, [sp, #208]
	str	w8, [sp, #228]
	ldp	x9, x8, [x10]
	ldr	w10, [x20, #3920]
	stp	x9, x8, [sp, #232]
	ldr	x9, [x20, #3904]
	ldr	x8, [x20, #3912]
	str	w10, [sp, #268]
	add	x10, x20, #3924
	stur	x9, [x21, #140]
	ldp	x10, x9, [x10]
	stur	x8, [x21, #148]
	ldr	w8, [x20, #3940]
	stp	x10, x9, [sp, #272]
	ldr	x9, [x20, #3944]
	add	x10, x20, #3964
	str	w8, [sp, #288]
	ldr	x8, [x20, #3952]
	stur	x9, [x21, #180]
	ldp	x10, x9, [x10]
	stur	x8, [x21, #188]
	ldr	w8, [x20, #3980]
	stp	x10, x9, [sp, #312]
	ldr	x9, [x20, #3984]
	add	x10, x20, #4004
	str	w8, [sp, #328]
	ldr	x8, [x20, #3992]
	stur	x9, [x21, #220]
	ldp	x10, x9, [x10]
	stur	x8, [x21, #228]
	ldr	w8, [x20, #4020]
	str	w8, [sp, #368]
	ldr	x8, [x20, #4032]
	stp	x10, x9, [sp, #352]
	ldr	x9, [x20, #4024]
	ldr	w10, [x20, #4040]
	stp	x9, x8, [x11]
	add	x8, x20, #4044
	ldr	w9, [x20, #4060]
	str	w10, [sp, #388]
	ldp	x8, x10, [x8]
	str	w9, [sp, #408]
	ldr	x9, [x20, #4072]
	add	x11, x26, #300
	stp	x8, x10, [sp, #392]
	ldr	x8, [x20, #4064]
	ldr	w10, [x20, #4080]
	stp	x8, x9, [x11]
	add	x9, x20, #4084
	ldr	w8, [x20, #4100]
	str	w10, [sp, #428]
	ldp	x9, x10, [x9]
	str	w8, [sp, #448]
	ldr	x8, [x20, #4112]
	ldr	w11, [x20, #4120]
	stp	x9, x10, [sp, #432]
	ldr	x9, [x20, #4104]
	mov	w10, #4124
	str	w11, [sp, #468]
	ldr	w11, [x20, #4160]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4140]
	ldp	x8, x10, [x8]
	add	x12, x26, #420
	str	w9, [sp, #488]
	ldr	x9, [x20, #4152]
	str	w11, [sp, #508]
	ldr	w11, [x20, #4200]
	stp	x8, x10, [sp, #472]
	ldr	x8, [x20, #4144]
	mov	w10, #4164
	str	w11, [sp, #548]
	ldr	w11, [x20, #4240]
	stp	x8, x9, [x28]
	add	x9, x20, x10
	ldr	w8, [x20, #4180]
	ldp	x9, x10, [x9]
	str	w11, [sp, #588]
	str	w8, [sp, #528]
	ldr	x8, [x20, #4192]
	ldr	w11, [x20, #4280]
	str	x9, [sp, #512]
	ldr	x9, [x20, #4184]
	str	x10, [sp, #520]
	mov	w10, #4204
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4220]
	ldp	x8, x10, [x8]
	add	x12, x26, #460
	str	w9, [sp, #568]
	ldr	x9, [x20, #4232]
	str	w11, [sp, #628]
	ldr	w11, [x20, #4320]
	str	x8, [sp, #552]
	ldr	x8, [x20, #4224]
	str	x10, [sp, #560]
	mov	w10, #4244
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4260]
	ldp	x9, x10, [x9]
	add	x12, x26, #500
	str	w8, [sp, #608]
	ldr	x8, [x20, #4272]
	str	w11, [sp, #668]
	ldr	w11, [x20, #4360]
	str	x9, [sp, #592]
	ldr	x9, [x20, #4264]
	str	x10, [sp, #600]
	mov	w10, #4284
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4300]
	ldp	x8, x10, [x8]
	add	x12, x26, #540
	str	w9, [sp, #648]
	ldr	x9, [x20, #4312]
	str	w11, [sp, #708]
	ldr	w11, [x20, #4400]
	str	x8, [sp, #632]
	ldr	x8, [x20, #4304]
	str	x10, [sp, #640]
	mov	w10, #4324
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #4340]
	ldp	x9, x10, [x9]
	add	x12, x26, #580
	str	w8, [sp, #688]
	ldr	x8, [x20, #4352]
	str	w11, [sp, #748]
	ldr	w11, [x20, #4440]
	str	x9, [sp, #672]
	ldr	x9, [x20, #4344]
	str	x10, [sp, #680]
	mov	w10, #4364
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4380]
	ldp	x8, x10, [x8]
	add	x12, x26, #740
	str	w9, [sp, #728]
	ldr	x9, [x20, #4392]
	str	w11, [sp, #788]
	ldr	w11, [x20, #4480]
	str	x8, [sp, #712]
	ldr	x8, [x20, #4384]
	str	x10, [sp, #720]
	mov	w10, #4404
	stp	x8, x9, [x25]
	add	x9, x20, x10
	ldr	w8, [x20, #4420]
	ldp	x9, x10, [x9]
	str	w11, [sp, #828]
	str	w8, [sp, #768]
	ldr	x8, [x20, #4432]
	ldr	w11, [x20, #4520]
	str	x9, [sp, #752]
	ldr	x9, [x20, #4424]
	str	x10, [sp, #760]
	mov	w10, #4444
	stp	x9, x8, [x24]
	add	x8, x20, x10
	ldr	w9, [x20, #4460]
	ldp	x8, x10, [x8]
	str	w11, [sp, #868]
	str	w9, [sp, #808]
	ldr	x9, [x20, #4472]
	add	x11, x26, #780
	str	x8, [sp, #792]
	ldr	x8, [x20, #4464]
	str	x10, [sp, #800]
	mov	w10, #4484
	stp	x8, x9, [x19]
	add	x9, x20, x10
	ldr	w8, [x20, #4500]
	ldp	x9, x10, [x9]
	str	w8, [sp, #848]
	ldr	x8, [x20, #4512]
	str	x9, [sp, #832]
	ldr	x9, [x20, #4504]
	str	x10, [sp, #840]
	mov	w10, #4524
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4540]
	ldp	x8, x10, [x8]
	str	w9, [sp, #888]
	ldr	x9, [x20, #4552]
	str	x8, [sp, #872]
	ldr	x8, [x20, #4544]
	str	x10, [sp, #880]
	ldr	w10, [x20, #4560]
	stp	x8, x9, [x11]
	ldr	w9, [x20, #3760]
	str	w10, [sp, #908]
	str	w9, [sp, #56]
	bl	memcpy
	mov	w8, #4564
	ldr	x9, [x20, #4584]
	add	x12, sp, #1, lsl #12
	add	x8, x20, x8
	add	x12, x12, #2816
	mov	w11, #4604
	stur	x9, [x12, #20]
	ldp	x9, x8, [x8]
	ldr	x10, [x20, #4592]
	add	x11, x20, x11
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	add	x0, x0, #2168
	mov	w2, #800
	str	x9, [sp, #6912]
	ldr	w9, [x20, #4600]
	add	x1, x1, #3768
	str	x8, [sp, #6920]
	str	w9, [sp, #6948]
	ldp	x8, x9, [x11]
	stur	x10, [x12, #28]
	ldr	w10, [x20, #4580]
	str	w10, [sp, #6928]
	ldr	w10, [x20, #4620]
	str	x8, [sp, #6952]
	ldr	w8, [x20, #4640]
	str	x9, [sp, #6960]
	ldr	x9, [x20, #4632]
	str	w10, [sp, #6968]
	mov	w10, #4644
	str	w8, [sp, #6988]
	ldr	x8, [x20, #4624]
	add	x10, x20, x10
	stur	x9, [x12, #68]
	ldr	w9, [x20, #4660]
	stur	x8, [x12, #60]
	str	w9, [sp, #7008]
	ldp	x9, x8, [x10]
	str	x8, [sp, #7000]
	str	x9, [sp, #6992]
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #1368
	add	x1, x1, #2168
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #568
	add	x1, x1, #1368
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #2968
	add	x1, x1, #568
	add	x23, sp, #3, lsl #12
	add	x23, x23, #2968
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #3864
	add	x1, x1, #2968
	bl	memcpy
	mov	w8, #4668
	ldr	w9, [x20, #4684]
	mov	w11, #4708
	add	x8, x20, x8
	ldr	x10, [x20, #4688]
	add	x11, x20, x11
	str	w9, [sp, #128]
	ldp	x9, x8, [x8]
	stur	x10, [sp, #132]
	ldr	x10, [x20, #4696]
	add	x12, x26, #260
	add	x0, sp, #3, lsl #12
	add	x1, sp, #112
	mov	w2, #800
	stp	x9, x8, [sp, #112]
	ldr	w9, [x20, #4704]
	add	x0, x0, #3768
	stur	x10, [sp, #140]
	ldr	w10, [x20, #4724]
	add	x27, x26, #740
	str	w9, [sp, #148]
	ldp	x8, x9, [x11]
	str	w10, [sp, #168]
	ldr	x10, [x20, #4736]
	ldr	w11, [x20, #4804]
	add	x22, x26, #780
	stp	x8, x9, [sp, #152]
	ldr	w8, [x20, #4744]
	mov	w9, #4748
	add	x9, x20, x9
	stur	x10, [sp, #180]
	str	w8, [sp, #188]
	ldr	x8, [x20, #4728]
	str	w11, [sp, #248]
	ldr	x11, [x20, #4848]
	stur	x8, [sp, #172]
	ldp	x10, x8, [x9]
	ldr	x9, [x20, #4768]
	stur	x11, [x21, #180]
	ldr	w11, [x20, #4904]
	stp	x10, x8, [sp, #192]
	ldr	x8, [x20, #4776]
	ldr	w10, [x20, #4764]
	stur	x9, [x21, #100]
	mov	w9, #4788
	stur	x8, [x21, #108]
	ldr	w8, [x20, #4784]
	add	x9, x20, x9
	str	w10, [sp, #208]
	ldr	w10, [x20, #4824]
	str	w8, [sp, #228]
	ldp	x9, x8, [x9]
	str	w10, [sp, #268]
	ldr	x10, [x20, #4808]
	str	w11, [sp, #348]
	ldr	w11, [x20, #4944]
	stp	x9, x8, [sp, #232]
	mov	w8, #4828
	ldr	x9, [x20, #4816]
	add	x8, x20, x8
	stur	x10, [x21, #140]
	ldr	w10, [x20, #4844]
	stur	x9, [x21, #148]
	ldp	x9, x8, [x8]
	str	w10, [sp, #288]
	mov	w10, #4868
	str	w11, [sp, #388]
	ldr	w11, [x20, #4984]
	stp	x9, x8, [sp, #272]
	ldr	w8, [x20, #4864]
	ldr	x9, [x20, #4856]
	str	w11, [sp, #428]
	ldr	w11, [x20, #5024]
	str	w8, [sp, #308]
	add	x8, x20, x10
	ldp	x8, x10, [x8]
	stur	x9, [x21, #188]
	ldr	w9, [x20, #4884]
	str	w11, [sp, #468]
	ldr	w11, [x20, #5064]
	str	w9, [sp, #328]
	mov	w9, #4908
	stp	x8, x10, [sp, #312]
	ldr	x10, [x20, #4888]
	ldr	x8, [x20, #4896]
	add	x9, x20, x9
	str	w11, [sp, #508]
	ldr	w11, [x20, #5104]
	stur	x10, [x21, #220]
	ldp	x9, x10, [x9]
	stur	x8, [x21, #228]
	ldr	w8, [x20, #4924]
	str	w11, [sp, #548]
	ldr	w11, [x20, #5144]
	str	w8, [sp, #368]
	ldr	x8, [x20, #4936]
	stp	x9, x10, [sp, #352]
	ldr	x9, [x20, #4928]
	mov	w10, #4948
	str	w11, [sp, #588]
	ldr	w11, [x20, #5184]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #4964]
	ldp	x8, x10, [x8]
	add	x12, x26, #300
	str	w9, [sp, #408]
	ldr	x9, [x20, #4976]
	str	w11, [sp, #628]
	ldr	w11, [x20, #5224]
	stp	x8, x10, [sp, #392]
	ldr	x8, [x20, #4968]
	mov	w10, #4988
	str	w11, [sp, #668]
	ldr	w11, [x20, #5264]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5004]
	ldp	x9, x10, [x9]
	add	x12, x26, #340
	str	w8, [sp, #448]
	ldr	x8, [x20, #5016]
	str	w11, [sp, #708]
	ldr	w11, [x20, #5304]
	stp	x9, x10, [sp, #432]
	ldr	x9, [x20, #5008]
	mov	w10, #5028
	str	w11, [sp, #748]
	ldr	w11, [x20, #5344]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5044]
	ldp	x8, x10, [x8]
	add	x12, x26, #420
	str	w9, [sp, #488]
	ldr	x9, [x20, #5056]
	str	w11, [sp, #788]
	ldr	w11, [x20, #5384]
	stp	x8, x10, [sp, #472]
	ldr	x8, [x20, #5048]
	mov	w10, #5068
	str	w11, [sp, #828]
	ldr	w11, [x20, #5424]
	stp	x8, x9, [x28]
	add	x9, x20, x10
	ldr	w8, [x20, #5084]
	ldp	x9, x10, [x9]
	str	w11, [sp, #868]
	str	w8, [sp, #528]
	ldr	x8, [x20, #5096]
	add	x11, x26, #780
	str	x9, [sp, #512]
	ldr	x9, [x20, #5088]
	str	x10, [sp, #520]
	mov	w10, #5108
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5124]
	ldp	x8, x10, [x8]
	add	x12, x26, #460
	str	w9, [sp, #568]
	ldr	x9, [x20, #5136]
	str	x8, [sp, #552]
	ldr	x8, [x20, #5128]
	str	x10, [sp, #560]
	mov	w10, #5148
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5164]
	ldp	x9, x10, [x9]
	add	x12, x26, #500
	str	w8, [sp, #608]
	ldr	x8, [x20, #5176]
	str	x9, [sp, #592]
	ldr	x9, [x20, #5168]
	str	x10, [sp, #600]
	mov	w10, #5188
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5204]
	ldp	x8, x10, [x8]
	add	x12, x26, #540
	str	w9, [sp, #648]
	ldr	x9, [x20, #5216]
	str	x8, [sp, #632]
	ldr	x8, [x20, #5208]
	str	x10, [sp, #640]
	mov	w10, #5228
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5244]
	ldp	x9, x10, [x9]
	add	x12, x26, #580
	str	w8, [sp, #688]
	ldr	x8, [x20, #5256]
	str	x9, [sp, #672]
	ldr	x9, [x20, #5248]
	str	x10, [sp, #680]
	mov	w10, #5268
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5284]
	ldp	x8, x10, [x8]
	add	x12, x26, #740
	str	w9, [sp, #728]
	ldr	x9, [x20, #5296]
	str	x8, [sp, #712]
	ldr	x8, [x20, #5288]
	str	x10, [sp, #720]
	mov	w10, #5308
	stp	x8, x9, [x25]
	add	x9, x20, x10
	ldr	w8, [x20, #5324]
	ldp	x9, x10, [x9]
	str	w8, [sp, #768]
	ldr	x8, [x20, #5336]
	str	x9, [sp, #752]
	ldr	x9, [x20, #5328]
	str	x10, [sp, #760]
	mov	w10, #5348
	stp	x9, x8, [x24]
	add	x8, x20, x10
	ldr	w9, [x20, #5364]
	ldp	x8, x10, [x8]
	str	w9, [sp, #808]
	ldr	x9, [x20, #5376]
	str	x8, [sp, #792]
	ldr	x8, [x20, #5368]
	str	x10, [sp, #800]
	mov	w10, #5388
	stp	x8, x9, [x19]
	add	x9, x20, x10
	ldr	w8, [x20, #5404]
	ldp	x9, x10, [x9]
	str	w8, [sp, #848]
	ldr	x8, [x20, #5416]
	str	x9, [sp, #832]
	ldr	x9, [x20, #5408]
	str	x10, [sp, #840]
	mov	w10, #5428
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5444]
	ldp	x8, x10, [x8]
	str	w9, [sp, #888]
	ldr	x9, [x20, #5456]
	str	x8, [sp, #872]
	ldr	x8, [x20, #5448]
	str	x10, [sp, #880]
	ldr	w10, [x20, #5464]
	stp	x8, x9, [x11]
	ldr	w9, [x20, #4664]
	str	w10, [sp, #908]
	str	w9, [sp, #40]
	bl	memcpy
	mov	w8, #5468
	ldr	w9, [x20, #5484]
	mov	w11, #5508
	add	x8, x20, x8
	add	x12, sp, #1, lsl #12
	add	x11, x20, x11
	ldp	x10, x8, [x8]
	str	w9, [sp, #7028]
	ldr	x9, [x20, #5488]
	add	x12, x12, #2816
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	add	x0, x0, #2168
	mov	w2, #800
	stur	x8, [x12, #108]
	add	x1, x1, #3768
	str	x9, [sp, #7032]
	ldp	x8, x9, [x11]
	stur	x10, [x12, #100]
	ldr	x10, [x20, #5496]
	ldr	w11, [x20, #5544]
	stur	x8, [x12, #140]
	ldr	w8, [x20, #5524]
	str	x10, [sp, #7040]
	ldr	w10, [x20, #5504]
	str	w8, [sp, #7068]
	ldr	x8, [x20, #5528]
	stur	x9, [x12, #148]
	ldr	x9, [x20, #5536]
	str	w10, [sp, #7048]
	mov	w10, #5548
	str	x8, [sp, #7072]
	ldr	w8, [x20, #5564]
	str	x9, [sp, #7080]
	add	x9, x20, x10
	str	w8, [sp, #7108]
	ldp	x8, x10, [x9]
	add	x9, sp, #1, lsl #12
	str	w11, [sp, #7088]
	add	x9, x9, #2816
	stur	x10, [x9, #188]
	stur	x8, [x9, #180]
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #1368
	add	x1, x1, #2168
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #568
	add	x1, x1, #1368
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #2968
	add	x1, x1, #568
	bl	memcpy
	add	x0, sp, #2, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #3064
	add	x1, x1, #2968
	bl	memcpy
	mov	w8, #5572
	ldr	w9, [x20, #5588]
	mov	w11, #5612
	add	x8, x20, x8
	ldr	x10, [x20, #5592]
	add	x11, x20, x11
	str	w9, [sp, #128]
	ldp	x9, x8, [x8]
	stur	x10, [sp, #132]
	ldr	x10, [x20, #5600]
	add	x12, x26, #260
	add	x0, sp, #3, lsl #12
	add	x1, sp, #112
	mov	w2, #800
	stp	x9, x8, [sp, #112]
	ldr	w9, [x20, #5608]
	add	x0, x0, #3768
	stur	x10, [sp, #140]
	ldr	w10, [x20, #5628]
	str	w9, [sp, #148]
	ldp	x8, x9, [x11]
	str	w10, [sp, #168]
	ldr	x10, [x20, #5640]
	ldr	w11, [x20, #5708]
	stp	x8, x9, [sp, #152]
	ldr	w8, [x20, #5648]
	mov	w9, #5652
	add	x9, x20, x9
	stur	x10, [sp, #180]
	str	w8, [sp, #188]
	ldr	x8, [x20, #5632]
	str	w11, [sp, #248]
	ldr	x11, [x20, #5752]
	stur	x8, [sp, #172]
	ldp	x10, x8, [x9]
	ldr	x9, [x20, #5672]
	stur	x11, [x21, #180]
	ldr	w11, [x20, #5808]
	stp	x10, x8, [sp, #192]
	ldr	x8, [x20, #5680]
	ldr	w10, [x20, #5668]
	stur	x9, [x21, #100]
	mov	w9, #5692
	stur	x8, [x21, #108]
	ldr	w8, [x20, #5688]
	add	x9, x20, x9
	str	w10, [sp, #208]
	ldr	w10, [x20, #5728]
	str	w8, [sp, #228]
	ldp	x9, x8, [x9]
	str	w10, [sp, #268]
	ldr	x10, [x20, #5712]
	str	w11, [sp, #348]
	ldr	w11, [x20, #5848]
	stp	x9, x8, [sp, #232]
	mov	w8, #5732
	ldr	x9, [x20, #5720]
	add	x8, x20, x8
	stur	x10, [x21, #140]
	ldr	w10, [x20, #5748]
	stur	x9, [x21, #148]
	ldp	x9, x8, [x8]
	str	w10, [sp, #288]
	mov	w10, #5772
	str	w11, [sp, #388]
	ldr	w11, [x20, #5888]
	stp	x9, x8, [sp, #272]
	ldr	w8, [x20, #5768]
	ldr	x9, [x20, #5760]
	str	w11, [sp, #428]
	ldr	w11, [x20, #5928]
	str	w8, [sp, #308]
	add	x8, x20, x10
	ldp	x8, x10, [x8]
	stur	x9, [x21, #188]
	ldr	w9, [x20, #5788]
	str	w11, [sp, #468]
	ldr	w11, [x20, #5968]
	str	w9, [sp, #328]
	mov	w9, #5812
	stp	x8, x10, [sp, #312]
	ldr	x10, [x20, #5792]
	ldr	x8, [x20, #5800]
	add	x9, x20, x9
	str	w11, [sp, #508]
	ldr	w11, [x20, #6008]
	stur	x10, [x21, #220]
	ldp	x9, x10, [x9]
	stur	x8, [x21, #228]
	ldr	w8, [x20, #5828]
	str	w11, [sp, #548]
	ldr	w11, [x20, #6048]
	str	w8, [sp, #368]
	ldr	x8, [x20, #5840]
	stp	x9, x10, [sp, #352]
	ldr	x9, [x20, #5832]
	mov	w10, #5852
	str	w11, [sp, #588]
	ldr	w11, [x20, #6088]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5868]
	ldp	x8, x10, [x8]
	add	x12, x26, #300
	str	w9, [sp, #408]
	ldr	x9, [x20, #5880]
	str	w11, [sp, #628]
	ldr	w11, [x20, #6128]
	stp	x8, x10, [sp, #392]
	ldr	x8, [x20, #5872]
	mov	w10, #5892
	str	w11, [sp, #668]
	ldr	w11, [x20, #6168]
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #5908]
	ldp	x9, x10, [x9]
	add	x12, x26, #340
	str	w8, [sp, #448]
	ldr	x8, [x20, #5920]
	str	w11, [sp, #708]
	ldr	w11, [x20, #6208]
	stp	x9, x10, [sp, #432]
	ldr	x9, [x20, #5912]
	mov	w10, #5932
	str	w11, [sp, #748]
	ldr	w11, [x20, #6248]
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #5948]
	ldp	x8, x10, [x8]
	add	x12, x26, #420
	str	w9, [sp, #488]
	ldr	x9, [x20, #5960]
	str	w11, [sp, #788]
	ldr	w11, [x20, #6288]
	stp	x8, x10, [sp, #472]
	ldr	x8, [x20, #5952]
	mov	w10, #5972
	str	w11, [sp, #828]
	ldr	w11, [x20, #6328]
	stp	x8, x9, [x28]
	add	x9, x20, x10
	ldr	w8, [x20, #5988]
	ldp	x9, x10, [x9]
	str	w11, [sp, #868]
	str	w8, [sp, #528]
	ldr	x8, [x20, #6000]
	str	x9, [sp, #512]
	ldr	x9, [x20, #5992]
	str	x10, [sp, #520]
	mov	w10, #6012
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #6028]
	ldp	x8, x10, [x8]
	add	x12, x26, #460
	str	w9, [sp, #568]
	ldr	x9, [x20, #6040]
	str	x8, [sp, #552]
	ldr	x8, [x20, #6032]
	str	x10, [sp, #560]
	mov	w10, #6052
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #6068]
	ldp	x9, x10, [x9]
	add	x12, x26, #500
	str	w8, [sp, #608]
	ldr	x8, [x20, #6080]
	str	x9, [sp, #592]
	ldr	x9, [x20, #6072]
	str	x10, [sp, #600]
	mov	w10, #6092
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #6108]
	ldp	x8, x10, [x8]
	add	x12, x26, #540
	str	w9, [sp, #648]
	ldr	x9, [x20, #6120]
	str	x8, [sp, #632]
	ldr	x8, [x20, #6112]
	str	x10, [sp, #640]
	mov	w10, #6132
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #6148]
	ldp	x9, x10, [x9]
	add	x12, x26, #580
	str	w8, [sp, #688]
	ldr	x8, [x20, #6160]
	str	x9, [sp, #672]
	ldr	x9, [x20, #6152]
	str	x10, [sp, #680]
	mov	w10, #6172
	stp	x9, x8, [x12]
	add	x8, x20, x10
	ldr	w9, [x20, #6188]
	ldp	x8, x10, [x8]
	add	x12, sp, #1, lsl #12
	str	w9, [sp, #728]
	ldr	x9, [x20, #6200]
	add	x12, x12, #2816
	add	x28, x12, #380
	add	x21, x12, #260
	str	x8, [sp, #712]
	ldr	x8, [x20, #6192]
	str	x10, [sp, #720]
	mov	w10, #6212
	stp	x8, x9, [x25]
	add	x9, x20, x10
	add	x10, x26, #620
	str	x10, [sp, #48]
	ldp	x9, x10, [x9]
	ldr	w8, [x20, #6228]
	add	x26, x12, #460
	add	x25, x12, #340
	str	w8, [sp, #768]
	ldr	x8, [x20, #6240]
	str	x9, [sp, #752]
	ldr	x9, [x20, #6232]
	str	x10, [sp, #760]
	mov	w10, #6252
	stp	x9, x8, [x24]
	add	x8, x20, x10
	ldr	w9, [x20, #6268]
	ldp	x8, x10, [x8]
	add	x24, x12, #500
	str	w9, [sp, #808]
	ldr	x9, [x20, #6280]
	str	x8, [sp, #792]
	ldr	x8, [x20, #6272]
	str	x10, [sp, #800]
	mov	w10, #6292
	stp	x8, x9, [x19]
	add	x9, x20, x10
	ldr	w8, [x20, #6308]
	ldp	x9, x10, [x9]
	add	x19, x12, #300
	str	w8, [sp, #848]
	ldr	x8, [x20, #6320]
	str	x10, [sp, #840]
	mov	w10, #6332
	str	x9, [sp, #832]
	ldr	x9, [x20, #6312]
	add	x10, x20, x10
	stp	x9, x8, [x27]
	add	x8, x12, #540
	add	x27, x12, #420
	ldp	x9, x10, [x10]
	str	x8, [sp, #24]
	ldr	w8, [x20, #6348]
	str	w8, [sp, #888]
	ldr	x8, [x20, #6360]
	str	x9, [sp, #872]
	ldr	x9, [x20, #6352]
	str	x10, [sp, #880]
	ldr	w10, [x20, #6368]
	stp	x9, x8, [x22]
	ldr	w8, [x20, #5568]
	add	x22, x12, #580
	str	w10, [sp, #908]
	str	w8, [sp, #36]
	bl	memcpy
	mov	w8, #6372
	ldr	x9, [x20, #6392]
	add	x11, sp, #1, lsl #12
	ldr	x10, [x20, #6400]
	add	x8, x20, x8
	add	x11, x11, #2816
	stur	x9, [x11, #220]
	ldp	x9, x8, [x8]
	stur	x10, [x11, #228]
	ldr	w10, [x20, #6388]
	mov	w11, #6412
	add	x11, x20, x11
	ldr	x12, [sp, #24]
	add	x0, sp, #3, lsl #12
	str	x8, [sp, #7120]
	add	x1, sp, #3, lsl #12
	add	x0, x0, #2168
	str	w10, [sp, #7128]
	ldp	x8, x10, [x11]
	str	x9, [sp, #7112]
	ldr	w9, [x20, #6408]
	ldr	w11, [x20, #6528]
	add	x1, x1, #3768
	mov	w2, #800
	str	w9, [sp, #7148]
	ldr	x9, [x20, #6440]
	str	x8, [sp, #7152]
	ldr	x8, [x20, #6432]
	str	x10, [sp, #7160]
	ldr	w10, [x20, #6448]
	stp	x8, x9, [x21]
	ldr	w8, [x20, #6428]
	mov	w9, #6452
	add	x9, x20, x9
	str	w10, [sp, #7188]
	str	w8, [sp, #7168]
	ldr	w8, [x20, #6468]
	str	w11, [sp, #7268]
	ldr	w11, [x20, #6568]
	str	w8, [sp, #7208]
	ldp	x8, x10, [x9]
	ldr	x9, [x20, #6472]
	str	w11, [sp, #7308]
	ldr	w11, [x20, #6608]
	str	x8, [sp, #7192]
	ldr	x8, [x20, #6480]
	str	x10, [sp, #7200]
	mov	w10, #6492
	stp	x9, x8, [x19]
	ldr	w9, [x20, #6488]
	add	x10, x20, x10
	ldr	w8, [x20, #6508]
	str	w11, [sp, #7348]
	ldr	w11, [x20, #6648]
	str	w9, [sp, #7228]
	ldp	x10, x9, [x10]
	str	w8, [sp, #7248]
	ldr	x8, [x20, #6520]
	str	w11, [sp, #7388]
	ldr	w11, [x20, #6688]
	str	x9, [sp, #7240]
	ldr	x9, [x20, #6512]
	str	x10, [sp, #7232]
	mov	w10, #6532
	stp	x9, x8, [x25]
	add	x8, x20, x10
	ldr	w9, [x20, #6548]
	ldp	x8, x10, [x8]
	str	w11, [sp, #7428]
	str	w9, [sp, #7288]
	ldr	x9, [x20, #6560]
	ldr	w11, [x20, #6728]
	str	x8, [sp, #7272]
	ldr	x8, [x20, #6552]
	str	x10, [sp, #7280]
	mov	w10, #6572
	stp	x8, x9, [x28]
	add	x9, x20, x10
	ldr	w8, [x20, #6588]
	ldp	x9, x10, [x9]
	str	w11, [sp, #7468]
	str	w8, [sp, #7328]
	ldr	x8, [x20, #6600]
	str	x9, [sp, #7312]
	ldr	x9, [x20, #6592]
	str	x10, [sp, #7320]
	mov	w10, #6612
	stp	x9, x8, [x27]
	add	x8, x20, x10
	ldr	w9, [x20, #6628]
	ldp	x8, x10, [x8]
	str	w9, [sp, #7368]
	ldr	x9, [x20, #6640]
	str	x8, [sp, #7352]
	ldr	x8, [x20, #6632]
	str	x10, [sp, #7360]
	mov	w10, #6652
	stp	x8, x9, [x26]
	add	x9, x20, x10
	ldr	w8, [x20, #6668]
	ldp	x9, x10, [x9]
	str	w8, [sp, #7408]
	ldr	x8, [x20, #6680]
	str	x9, [sp, #7392]
	ldr	x9, [x20, #6672]
	str	x10, [sp, #7400]
	mov	w10, #6692
	stp	x9, x8, [x24]
	add	x8, x20, x10
	ldr	w9, [x20, #6708]
	ldp	x8, x10, [x8]
	str	w9, [sp, #7448]
	ldr	x9, [x20, #6720]
	str	x8, [sp, #7432]
	ldr	x8, [x20, #6712]
	str	x10, [sp, #7440]
	mov	w10, #6732
	stp	x8, x9, [x12]
	add	x9, x20, x10
	ldr	w8, [x20, #6748]
	ldp	x9, x10, [x9]
	str	w8, [sp, #7488]
	ldr	x8, [x20, #6760]
	str	x9, [sp, #7472]
	ldr	x9, [x20, #6752]
	str	x10, [sp, #7480]
	ldr	w10, [x20, #6768]
	stp	x9, x8, [x22]
	ldr	w8, [sp, #40]
	str	w10, [sp, #7508]
	rev	w20, w8
	ldr	w8, [sp, #56]
	rev	w21, w8
	ldr	w8, [sp, #36]
	rev	w19, w8
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #1368
	add	x1, x1, #2168
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #568
	add	x1, x1, #1368
	bl	memcpy
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x0, #2968
	add	x1, x1, #568
	bl	memcpy
	ldr	x8, [sp, #6888]
	ldr	x9, [sp, #6896]
	add	x22, sp, #112
	ldr	w10, [sp, #6904]
	add	x1, sp, #1, lsl #12
	add	x0, x22, #620
	add	x1, x1, #3416
	mov	w2, #3740
	str	x8, [sp, #712]
	str	x9, [sp, #720]
	str	w10, [sp, #728]
	bl	memcpy
	mov	w8, #4360
	add	x1, sp, #2, lsl #12
	mov	w2, #800
	add	x0, x22, x8
	add	x1, x1, #3864
	bl	memcpy
	mov	w8, #5164
	add	x1, sp, #2, lsl #12
	mov	w2, #800
	add	x0, x22, x8
	add	x1, x1, #3064
	str	w21, [sp, #5272]
	add	x21, sp, #112
	bl	memcpy
	mov	w8, #5968
	add	x1, sp, #3, lsl #12
	mov	w2, #800
	add	x0, x21, x8
	add	x1, x1, #2968
	str	w20, [sp, #6076]
	bl	memcpy
	add	x1, sp, #1, lsl #12
	add	x0, sp, #112
	mov	w2, #600
	add	x1, x1, #2816
	str	w19, [sp, #6880]
	bl	memcpy
	ldp	x10, x11, [sp, #72]
	add	x12, sp, #1, lsl #12
	ldr	x8, [sp, #712]
	ldr	x9, [sp, #720]
	add	x12, x12, #3416
	add	x13, sp, #1, lsl #12
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	stur	x10, [x12, #20]
	ldr	w10, [sp, #88]
	add	x13, x13, #3416
	str	x8, [sp, #7512]
	adrp	x8, .Lanon.0ad5092fb199ada2c4bc86c34716a8c8.5
	add	x8, x8, :lo12:.Lanon.0ad5092fb199ada2c4bc86c34716a8c8.5
	str	x9, [sp, #7520]
	ldr	w9, [sp, #728]
	add	x0, x0, #2968
	stur	x11, [x12, #28]
	add	x12, sp, #72
	add	x1, x1, #3768
	str	w10, [sp, #7548]
	ldp	x8, x10, [x8]
	str	w9, [sp, #7528]
	ldur	x9, [x12, #28]
	ldur	x11, [x12, #20]
	mov	w2, #120
	str	x9, [sp, #7560]
	ldur	w9, [x12, #36]
	ldr	x12, [sp, #64]
	stur	x8, [x13, #60]
	mov	w8, #11568
	movk	w8, #12662, lsl #16
	str	x11, [sp, #7552]
	stur	x10, [x13, #68]
	str	w9, [sp, #7568]
	ldp	x11, x9, [x12, #8]
	str	w8, [sp, #7588]
	ldp	x8, x10, [x12, #24]
	ldr	x12, [x12]
	str	x9, [sp, #7608]
	str	x8, [sp, #7616]
	str	x9, [sp, #16152]
	ldr	x9, [sp, #7536]
	str	x8, [sp, #16160]
	ldr	x8, [sp, #7520]
	str	x9, [sp, #16080]
	ldr	x9, [sp, #7512]
	str	x8, [sp, #16064]
	ldr	x8, [sp, #7568]
	str	x10, [sp, #7624]
	str	x10, [sp, #16168]
	ldr	x10, [sp, #7528]
	str	x9, [sp, #16056]
	ldr	x9, [sp, #7544]
	str	x8, [sp, #16112]
	ldr	x8, [sp, #7552]
	str	x10, [sp, #16072]
	ldr	x10, [sp, #7560]
	str	x8, [sp, #16096]
	ldr	x8, [sp, #7584]
	str	x9, [sp, #16088]
	ldr	x9, [sp, #7576]
	str	x11, [sp, #7600]
	str	x12, [sp, #7592]
	str	x10, [sp, #16104]
	str	x11, [sp, #16144]
	str	x12, [sp, #16136]
	str	x8, [sp, #16128]
	str	x9, [sp, #16120]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	add	x9, sp, #1, lsl #12
	mov	x8, xzr
	mov	w10, #6
	add	x9, x9, #3416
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
	add	x21, x21, #2968
	add	x1, x1, #3416
	add	x20, sp, #1, lsl #12
	ldur	w8, [x21, #22]
	ldrb	w9, [x21, #26]
	mov	w24, #136
	add	x20, x20, #3416
	and	w8, w8, #0xffffff01
	and	w23, w9, #0x1f
	rev	w8, w8
	str	w8, [sp, #12]
	orr	w22, w23, w8, lsl #5
	add	x8, sp, #3, lsl #12
	add	x8, x8, #2168
	add	x25, x8, #8
	str	x22, [sp, #14456]
	mov	x0, x25
	bl	memcpy
	lsr	x8, x22, #5
	stp	x22, x8, [sp, #16]
	lsl	w22, w23, #24
	mov	x19, xzr
	str	w23, [sp, #36]
	add	x20, x20, #200
	mov	w9, #220
	mov	w26, #3
	rev	x23, x8
	str	x25, [sp, #40]
.LBB4_5:
	ldr	x10, [x25, x19, lsl #3]
	ldr	x8, [sp, #48]
	madd	x25, x19, x9, x8
	add	x0, sp, #1, lsl #12
	mov	w1, wzr
	mov	w2, #344
	orr	w8, w10, w19, lsl #10
	add	x0, x0, #3416
	strb	wzr, [x21]
	stur	x23, [x21, #1]
	rev	w8, w8
	str	x10, [sp, #64]
	strb	w26, [x21, #9]
	stur	w22, [x21, #10]
	stur	wzr, [x21, #14]
	stur	w8, [x21, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, sp, #72
	mov	w2, #20
	add	x0, x0, #3416
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #22
	add	x0, x0, #3416
	add	x1, x1, #2968
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, x25, #200
	mov	w2, #20
	add	x0, x0, #3416
	str	x25, [sp, #56]
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #2, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #3064
	add	x1, x1, #3416
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	mov	x25, xzr
.LBB4_6:
	mov	w8, #20
	ldp	x9, x13, [sp, #56]
	madd	x8, x25, x8, x9
	mov	w11, #1
	ldr	w12, [sp, #11272]
	lsl	x11, x11, x25
	ldr	x9, [sp, #11256]
	ldr	x10, [sp, #11264]
	str	w12, [sp, #12072]
	add	x12, sp, #2, lsl #12
	add	x0, sp, #1, lsl #12
	tst	x11, x13
	add	x12, x12, #3864
	str	x9, [sp, #12056]
	str	x10, [sp, #12064]
	add	x0, x0, #3416
	mov	w1, wzr
	csel	x9, x12, x8, eq
	csel	x8, x8, x12, eq
	mov	w2, #344
	ldp	x10, x11, [x9]
	ldr	w9, [x9, #16]
	mov	x27, x19
	str	w9, [sp, #12872]
	str	x10, [sp, #12856]
	ldp	x10, x9, [x8]
	str	x11, [sp, #12864]
	ldr	w8, [x8, #16]
	add	x11, sp, #3, lsl #12
	add	x11, x11, #568
	stur	x9, [x11, #28]
	lsr	x9, x13, x25
	stur	w8, [x11, #36]
	mov	w8, #9
	sub	w8, w8, w25
	lsr	x9, x9, #1
	stur	x10, [x11, #20]
	lsl	w8, w19, w8
	add	x11, sp, #1, lsl #12
	add	w10, w25, #1
	add	x11, x11, #2816
	mov	x19, x23
	orr	w8, w8, w9
	rev	w9, w10
	strb	wzr, [x11]
	rev	w8, w8
	stur	x23, [x11, #1]
	strb	w26, [x11, #9]
	mov	w26, w22
	stur	w22, [x11, #10]
	stur	w9, [x11, #14]
	stur	w8, [x11, #18]
	bl	memset
	ldr	x10, [sp, #7848]
	ldp	x8, x9, [sp, #72]
	ldr	w11, [sp, #88]
	add	x23, x10, #20
	cmp	x23, #136
	stp	x8, x9, [x20]
	str	w11, [x20, #16]
	str	x23, [sp, #7848]
	b.ne	.LBB4_8
	ldr	x9, [sp, #7712]
	ldr	x14, [sp, #7512]
	ldr	x10, [sp, #7720]
	ldr	x15, [sp, #7520]
	ldr	x8, [sp, #7728]
	ldr	x16, [sp, #7736]
	eor	x9, x14, x9
	ldr	x14, [sp, #7536]
	ldr	x12, [sp, #7744]
	eor	x10, x15, x10
	str	x9, [sp, #7512]
	ldr	x9, [sp, #7528]
	str	x10, [sp, #7520]
	ldr	x10, [sp, #7544]
	ldr	x13, [sp, #7752]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7760]
	str	x8, [sp, #7528]
	ldr	x8, [sp, #7552]
	ldr	x15, [sp, #7768]
	str	x9, [sp, #7536]
	eor	x9, x10, x12
	ldr	x10, [sp, #7560]
	eor	x8, x8, x13
	ldr	x18, [sp, #7776]
	ldr	x12, [sp, #7568]
	ldr	x13, [sp, #7576]
	ldr	x14, [sp, #7784]
	ldr	x0, [sp, #7584]
	str	x8, [sp, #7552]
	eor	x8, x10, x11
	ldr	x16, [sp, #7792]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #3416
	str	x9, [sp, #7544]
	eor	x9, x12, x15
	ldr	x13, [sp, #7800]
	str	x8, [sp, #7560]
	ldr	x8, [sp, #7600]
	ldr	x12, [sp, #7592]
	ldr	x14, [sp, #7808]
	str	x9, [sp, #7568]
	eor	x8, x8, x13
	ldr	x9, [sp, #7608]
	str	x10, [sp, #7576]
	eor	x12, x12, x16
	ldr	x10, [sp, #7816]
	str	x11, [sp, #7584]
	eor	x9, x9, x14
	ldr	x11, [sp, #7616]
	ldr	x13, [sp, #7824]
	str	x8, [sp, #7600]
	ldr	x8, [sp, #7624]
	ldr	x17, [sp, #7640]
	eor	x10, x11, x10
	str	x12, [sp, #7592]
	ldr	x11, [sp, #7832]
	eor	x8, x8, x13
	str	x9, [sp, #7608]
	ldr	x9, [sp, #7632]
	ldr	x12, [sp, #7840]
	str	x8, [sp, #7624]
	eor	x9, x9, x11
	str	x10, [sp, #7616]
	eor	x8, x17, x12
	str	x9, [sp, #7632]
	str	x8, [sp, #7640]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #7848]
.LBB4_8:
	add	x21, sp, #1, lsl #12
	mov	w28, #22
	add	x21, x21, #2816
	b	.LBB4_10
.LBB4_9:
	sub	x28, x28, x22
	add	x21, x21, x22
	cbz	x28, .LBB4_14
.LBB4_10:
	sub	x8, x24, x23
	cmp	x28, x8
	csel	x22, x28, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_47
	cmp	x1, #137
	b.hs	.LBB4_47
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #7848]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #7848]
	b.ne	.LBB4_9
	ldr	x9, [sp, #7712]
	ldr	x14, [sp, #7512]
	ldr	x10, [sp, #7720]
	ldr	x15, [sp, #7520]
	ldr	x8, [sp, #7728]
	ldr	x16, [sp, #7736]
	eor	x9, x14, x9
	ldr	x14, [sp, #7536]
	ldr	x12, [sp, #7744]
	eor	x10, x15, x10
	str	x9, [sp, #7512]
	ldr	x9, [sp, #7528]
	str	x10, [sp, #7520]
	ldr	x10, [sp, #7544]
	ldr	x13, [sp, #7752]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7760]
	str	x8, [sp, #7528]
	ldr	x8, [sp, #7552]
	ldr	x15, [sp, #7768]
	str	x9, [sp, #7536]
	eor	x9, x10, x12
	ldr	x10, [sp, #7560]
	eor	x8, x8, x13
	ldr	x18, [sp, #7776]
	ldr	x12, [sp, #7568]
	ldr	x13, [sp, #7576]
	ldr	x14, [sp, #7784]
	ldr	x0, [sp, #7584]
	str	x8, [sp, #7552]
	eor	x8, x10, x11
	ldr	x16, [sp, #7792]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #3416
	str	x9, [sp, #7544]
	eor	x9, x12, x15
	ldr	x13, [sp, #7800]
	str	x8, [sp, #7560]
	ldr	x8, [sp, #7600]
	ldr	x12, [sp, #7592]
	ldr	x14, [sp, #7808]
	str	x9, [sp, #7568]
	eor	x8, x8, x13
	ldr	x9, [sp, #7608]
	str	x10, [sp, #7576]
	eor	x12, x12, x16
	ldr	x10, [sp, #7816]
	str	x11, [sp, #7584]
	eor	x9, x9, x14
	ldr	x11, [sp, #7616]
	ldr	x13, [sp, #7824]
	str	x8, [sp, #7600]
	ldr	x8, [sp, #7624]
	ldr	x17, [sp, #7640]
	eor	x10, x11, x10
	str	x12, [sp, #7592]
	ldr	x11, [sp, #7832]
	eor	x8, x8, x13
	str	x9, [sp, #7608]
	ldr	x9, [sp, #7632]
	ldr	x12, [sp, #7840]
	str	x8, [sp, #7624]
	eor	x9, x9, x11
	str	x10, [sp, #7616]
	eor	x8, x17, x12
	str	x9, [sp, #7632]
	str	x8, [sp, #7640]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #7848]
	b	.LBB4_9
.LBB4_14:
	add	x21, sp, #3, lsl #12
	mov	w28, #40
	add	x21, x21, #568
	b	.LBB4_16
.LBB4_15:
	sub	x28, x28, x22
	add	x21, x21, x22
	cbz	x28, .LBB4_20
.LBB4_16:
	sub	x8, x24, x23
	cmp	x28, x8
	csel	x22, x28, x8, lo
	add	x1, x22, x23
	cmp	x1, x23
	b.lo	.LBB4_47
	cmp	x1, #137
	b.hs	.LBB4_47
	add	x0, x20, x23
	mov	x1, x21
	mov	x2, x22
	bl	memcpy
	ldr	x8, [sp, #7848]
	add	x23, x8, x22
	cmp	x23, #136
	str	x23, [sp, #7848]
	b.ne	.LBB4_15
	ldr	x9, [sp, #7712]
	ldr	x14, [sp, #7512]
	ldr	x10, [sp, #7720]
	ldr	x15, [sp, #7520]
	ldr	x8, [sp, #7728]
	ldr	x16, [sp, #7736]
	eor	x9, x14, x9
	ldr	x14, [sp, #7536]
	ldr	x12, [sp, #7744]
	eor	x10, x15, x10
	str	x9, [sp, #7512]
	ldr	x9, [sp, #7528]
	str	x10, [sp, #7520]
	ldr	x10, [sp, #7544]
	ldr	x13, [sp, #7752]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #7760]
	str	x8, [sp, #7528]
	ldr	x8, [sp, #7552]
	ldr	x15, [sp, #7768]
	str	x9, [sp, #7536]
	eor	x9, x10, x12
	ldr	x10, [sp, #7560]
	eor	x8, x8, x13
	ldr	x18, [sp, #7776]
	ldr	x12, [sp, #7568]
	ldr	x13, [sp, #7576]
	ldr	x14, [sp, #7784]
	ldr	x0, [sp, #7584]
	str	x8, [sp, #7552]
	eor	x8, x10, x11
	ldr	x16, [sp, #7792]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #1, lsl #12
	add	x0, x0, #3416
	str	x9, [sp, #7544]
	eor	x9, x12, x15
	ldr	x13, [sp, #7800]
	str	x8, [sp, #7560]
	ldr	x8, [sp, #7600]
	ldr	x12, [sp, #7592]
	ldr	x14, [sp, #7808]
	str	x9, [sp, #7568]
	eor	x8, x8, x13
	ldr	x9, [sp, #7608]
	str	x10, [sp, #7576]
	eor	x12, x12, x16
	ldr	x10, [sp, #7816]
	str	x11, [sp, #7584]
	eor	x9, x9, x14
	ldr	x11, [sp, #7616]
	ldr	x13, [sp, #7824]
	str	x8, [sp, #7600]
	ldr	x8, [sp, #7624]
	ldr	x17, [sp, #7640]
	eor	x10, x11, x10
	str	x12, [sp, #7592]
	ldr	x11, [sp, #7832]
	eor	x8, x8, x13
	str	x9, [sp, #7608]
	ldr	x9, [sp, #7632]
	ldr	x12, [sp, #7840]
	str	x8, [sp, #7624]
	eor	x9, x9, x11
	str	x10, [sp, #7616]
	eor	x8, x17, x12
	str	x9, [sp, #7632]
	str	x8, [sp, #7640]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x23, xzr
	str	xzr, [sp, #7848]
	b	.LBB4_15
.LBB4_20:
	add	x0, sp, #3, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #200
	add	x0, x0, #2968
	add	x1, x1, #3416
	bl	memcpy
	cmp	x23, #137
	b.hs	.LBB4_48
	add	x0, sp, #3, lsl #12
	mov	x1, x20
	mov	x2, x23
	add	x0, x0, #1368
	str	xzr, [sp, #13784]
	str	xzr, [sp, #13776]
	str	xzr, [sp, #13768]
	str	xzr, [sp, #13760]
	str	xzr, [sp, #13752]
	str	xzr, [sp, #13744]
	str	xzr, [sp, #13736]
	str	xzr, [sp, #13728]
	str	xzr, [sp, #13720]
	str	xzr, [sp, #13712]
	str	xzr, [sp, #13704]
	str	xzr, [sp, #13696]
	str	xzr, [sp, #13688]
	str	xzr, [sp, #13680]
	str	xzr, [sp, #13672]
	str	xzr, [sp, #13664]
	str	xzr, [sp, #13656]
	bl	memcpy
	add	x9, sp, #3, lsl #12
	add	x18, sp, #3, lsl #12
	ldr	x0, [sp, #15264]
	add	x9, x9, #1368
	add	x18, x18, #1368
	ldrb	w8, [x9, x23]
	eor	w8, w8, #0x1
	strb	w8, [x9, x23]
	ldr	x8, [sp, #15256]
	ldr	x10, [sp, #13656]
	ldr	x11, [sp, #13664]
	ldr	x12, [sp, #13672]
	ldrb	w9, [x18, #135]
	ldr	x13, [sp, #13680]
	eor	x8, x8, x10
	ldr	x10, [sp, #15272]
	eor	x11, x0, x11
	ldr	x0, [sp, #15280]
	ldr	x14, [sp, #13688]
	ldr	x15, [sp, #13696]
	str	x8, [sp, #15256]
	eor	x8, x10, x12
	ldr	x10, [sp, #15288]
	ldr	x12, [sp, #15296]
	eor	w9, w9, #0x80
	str	x11, [sp, #15264]
	eor	x11, x0, x13
	ldr	x16, [sp, #13704]
	ldr	x17, [sp, #13712]
	strb	w9, [x18, #135]
	ldr	x9, [sp, #13720]
	ldr	x13, [sp, #15320]
	str	x8, [sp, #15272]
	eor	x8, x10, x14
	ldr	x10, [sp, #15304]
	str	x11, [sp, #15280]
	eor	x11, x12, x15
	ldr	x12, [sp, #15312]
	ldr	x14, [sp, #13744]
	str	x11, [sp, #15296]
	ldr	x11, [sp, #15344]
	str	x8, [sp, #15288]
	eor	x8, x10, x16
	eor	x12, x12, x17
	eor	x9, x13, x9
	ldr	x18, [sp, #13728]
	ldr	x1, [sp, #13736]
	ldr	x10, [sp, #15328]
	ldr	x13, [sp, #15336]
	str	x8, [sp, #15304]
	ldr	x8, [sp, #13752]
	str	x12, [sp, #15312]
	ldr	x12, [sp, #15352]
	eor	x11, x11, x14
	ldr	x14, [sp, #13760]
	str	x9, [sp, #15320]
	ldr	x9, [sp, #15360]
	eor	x10, x10, x18
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x10, [sp, #15328]
	ldr	x10, [sp, #13768]
	eor	x9, x9, x14
	str	x13, [sp, #15336]
	ldr	x12, [sp, #15368]
	ldr	x13, [sp, #13776]
	str	x11, [sp, #15344]
	ldr	x11, [sp, #15376]
	str	x8, [sp, #15352]
	ldr	x8, [sp, #13784]
	add	x0, sp, #3, lsl #12
	str	x9, [sp, #15360]
	ldr	x9, [sp, #15384]
	eor	x10, x12, x10
	eor	x11, x11, x13
	add	x0, x0, #2968
	str	x10, [sp, #15368]
	eor	x8, x9, x8
	str	x11, [sp, #15376]
	str	x8, [sp, #15384]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #15272]
	ldr	x9, [sp, #15264]
	add	x25, x25, #1
	ldr	x10, [sp, #15256]
	cmp	x25, #10
	mov	w22, w26
	mov	x23, x19
	mov	x19, x27
	mov	w26, #3
	str	x8, [sp, #13672]
	str	x9, [sp, #13664]
	str	x10, [sp, #13656]
	str	x10, [sp, #11256]
	str	x9, [sp, #11264]
	str	w8, [sp, #11272]
	b.ne	.LBB4_6
	mov	w8, #20
	add	x9, sp, #3, lsl #12
	ldr	x10, [sp, #11264]
	add	x9, x9, #3768
	madd	x8, x19, x8, x9
	ldr	w11, [sp, #11272]
	ldr	x9, [sp, #11256]
	add	x19, x19, #1
	add	x21, sp, #3, lsl #12
	ldr	x25, [sp, #40]
	cmp	x19, #17
	add	x21, x21, #2968
	str	x9, [sp, #7512]
	str	x10, [sp, #7520]
	stp	x9, x10, [x8]
	mov	w9, #220
	str	w11, [sp, #7528]
	str	w11, [x8, #16]
	b.ne	.LBB4_5
	add	x0, sp, #3, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #340
	add	x0, x0, #2968
	add	x1, x1, #3768
	bl	memcpy
	add	x9, sp, #3, lsl #12
	add	x0, sp, #1, lsl #12
	mov	w8, #4
	add	x9, x9, #1368
	add	x0, x0, #3416
	mov	w1, wzr
	mov	w2, #344
	add	x19, sp, #1, lsl #12
	strb	wzr, [x9]
	stur	x23, [x9, #1]
	add	x19, x19, #3416
	strb	w8, [x9, #9]
	stur	w22, [x9, #10]
	stur	xzr, [x9, #14]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, sp, #72
	mov	w2, #20
	add	x0, x0, #3416
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #22
	add	x0, x0, #3416
	add	x1, x1, #1368
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #3, lsl #12
	mov	w2, #340
	add	x0, x0, #3416
	add	x1, x1, #2968
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #3, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #3768
	add	x1, x1, #3416
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldr	x8, [sp, #24]
	ldr	w4, [sp, #5272]
	add	x0, sp, #1, lsl #12
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x23, sp, #112
	str	x8, [sp, #15264]
	ldr	w8, [sp, #36]
	add	x0, x0, #3416
	add	x1, sp, #72
	add	x2, x2, #2968
	add	x3, x3, #3768
	str	w8, [sp, #15272]
	mov	w8, #4360
	add	x5, x23, x8
	str	xzr, [sp, #15256]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	add	x22, sp, #1, lsl #12
	add	x22, x22, #3416
	ldrb	w8, [x22]
	cbz	w8, .LBB4_49
	ldur	x8, [x19, #41]
	ldur	x9, [x19, #49]
	add	x0, sp, #1, lsl #12
	ldur	w10, [x19, #57]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #3416
	add	x1, sp, #72
	add	x2, x2, #2968
	add	x3, x3, #1368
	add	x4, sp, #112
	mov	w5, #5
	str	x8, [sp, #13656]
	add	x20, sp, #112
	str	x9, [sp, #13664]
	str	w10, [sp, #13672]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #7512]
	ldr	x11, [sp, #16]
	add	x0, sp, #1, lsl #12
	ldr	w10, [sp, #7528]
	ldr	x9, [sp, #7520]
	add	x2, sp, #3, lsl #12
	str	x8, [sp, #16056]
	lsr	x8, x11, #10
	ldr	w4, [sp, #6076]
	str	w10, [sp, #16072]
	ubfx	w10, w11, #5, #5
	add	x3, sp, #3, lsl #12
	str	x8, [sp, #15264]
	mov	w8, #5164
	add	x0, x0, #3416
	str	x9, [sp, #16064]
	mov	w9, #1
	add	x1, sp, #72
	add	x2, x2, #2968
	add	x3, x3, #3768
	add	x5, x23, x8
	str	x9, [sp, #15256]
	str	w10, [sp, #15272]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_49
	ldur	x8, [x19, #41]
	ldur	x9, [x19, #49]
	add	x0, sp, #1, lsl #12
	ldur	w10, [x19, #57]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	add	x0, x0, #3416
	add	x1, sp, #72
	add	x2, x2, #2968
	add	x3, x3, #1368
	add	x4, x20, #100
	mov	w5, #5
	str	x8, [sp, #13656]
	str	x9, [sp, #13664]
	str	w10, [sp, #13672]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x9, [sp, #7520]
	ldr	x8, [sp, #7512]
	add	x0, sp, #1, lsl #12
	ldr	w10, [sp, #7528]
	ldr	w4, [sp, #6880]
	add	x2, sp, #3, lsl #12
	str	x9, [sp, #16064]
	ldr	w9, [sp, #12]
	add	x3, sp, #3, lsl #12
	str	x8, [sp, #16056]
	mov	w8, #2
	add	x0, x0, #3416
	lsr	w9, w9, #5
	str	x8, [sp, #15256]
	mov	w8, #5968
	add	x1, sp, #72
	add	x2, x2, #2968
	add	x3, x3, #3768
	add	x5, x23, x8
	str	w10, [sp, #16072]
	str	xzr, [sp, #15264]
	str	w9, [sp, #15272]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs4wots9wots_leaf
	ldrb	w8, [x22]
	cbz	w8, .LBB4_49
	ldur	x8, [x19, #41]
	ldur	x9, [x19, #49]
	add	x0, sp, #1, lsl #12
	ldur	w10, [x19, #57]
	add	x2, sp, #3, lsl #12
	add	x3, sp, #3, lsl #12
	str	x8, [sp, #13656]
	add	x8, sp, #112
	add	x0, x0, #3416
	add	x1, sp, #72
	add	x2, x2, #2968
	add	x3, x3, #1368
	add	x4, x8, #200
	mov	w5, #20
	str	x9, [sp, #13664]
	str	w10, [sp, #13672]
	bl	_RNvNtCs7AsXKTrMLuF_12lean_sphincs6scheme9tree_fold
	ldr	x8, [sp, #7512]
	ldrb	w10, [sp, #92]
	ldr	x9, [sp, #7520]
	ldr	w11, [sp, #7528]
	str	x8, [sp, #16056]
	ldrb	w8, [x21, #800]
	str	x9, [sp, #16064]
	str	w11, [sp, #16072]
	cmp	w8, w10
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x21, #801]
	ldrb	w9, [sp, #93]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x21, #802]
	ldrb	w9, [sp, #94]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x21, #803]
	ldrb	w9, [sp, #95]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x21, #804]
	ldrb	w9, [sp, #96]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x21, #805]
	ldrb	w9, [sp, #97]
	add	x10, sp, #3, lsl #12
	add	x10, x10, #2968
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #806]
	ldrb	w9, [sp, #98]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #807]
	ldrb	w9, [sp, #99]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #808]
	ldrb	w9, [sp, #100]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #809]
	ldrb	w9, [sp, #101]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #810]
	ldrb	w9, [sp, #102]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #811]
	ldrb	w9, [sp, #103]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #812]
	ldrb	w9, [sp, #104]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #813]
	ldrb	w9, [sp, #105]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #814]
	ldrb	w9, [sp, #106]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #815]
	ldrb	w9, [sp, #107]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #816]
	ldrb	w9, [sp, #108]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #817]
	ldrb	w9, [sp, #109]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #818]
	ldrb	w9, [sp, #110]
	cmp	w8, w9
	b.ne	.LBB4_49
	//APP
	//NO_APP
	ldrb	w8, [x10, #819]
	ldrb	w9, [sp, #111]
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
	add	sp, sp, #480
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
	sub	sp, sp, #2416
	ldr	xzr, [sp]
	ldp	x8, x9, [x0]
	mov	x22, x0
	ldr	w10, [x0, #16]
	add	x11, sp, #245
	add	x23, sp, #1, lsl #12
	mov	x21, x2
	mov	x19, x1
	stp	x8, x9, [sp, #472]
	ldr	x8, [x22, #20]!
	str	w10, [sp, #488]
	ldur	x10, [x0, #28]
	add	x9, sp, #237
	stur	x8, [x9, #255]
	mov	x9, x2
	ldr	w8, [x0, #36]
	stur	x10, [x11, #255]
	ldr	w25, [x9], #24
	add	x11, sp, #1, lsl #12
	mov	x20, x0
	add	x23, x23, #2048
	add	x27, sp, #2856
	add	x15, sp, #2776
	mov	w10, #24
	add	x11, x11, #360
	str	w8, [sp, #508]
.LBB5_1:
	mov	x8, x9
	ldr	x9, [x9]
	add	x12, x11, x10
	ldr	x13, [x8, #8]
	add	x10, x10, #20
	ldr	w14, [x8, #16]
	cmp	x10, #1624
	stp	x9, x13, [x12, #-24]
	add	x9, x8, #20
	stur	w14, [x12, #-8]
	b.ne	.LBB5_1
	ldp	x10, x11, [x9]
	add	x1, sp, #1, lsl #12
	ldr	w9, [x9, #16]
	add	x1, x1, #360
	mov	w2, #1600
	add	x24, sp, #1, lsl #12
	str	w25, [sp, #2752]
	str	w9, [sp, #2872]
	ldur	x9, [x8, #60]
	add	x24, x24, #360
	str	x11, [sp, #2864]
	ldur	x11, [x8, #68]
	str	x9, [sp, #2896]
	ldr	w9, [x8, #96]
	str	x10, [sp, #2856]
	ldp	x10, x12, [x8, #40]
	str	x11, [sp, #2904]
	str	w9, [sp, #2932]
	ldp	x9, x11, [x8, #80]
	stur	x10, [x15, #100]
	ldr	w10, [x8, #56]
	stur	x12, [x15, #108]
	ldr	w12, [x8, #176]
	stur	x9, [x15, #140]
	ldur	x9, [x8, #100]
	str	w10, [sp, #2892]
	ldr	w10, [x8, #76]
	stur	x11, [x15, #148]
	str	x9, [sp, #2936]
	ldp	x11, x9, [x8, #120]
	str	w10, [sp, #2912]
	ldur	x10, [x8, #108]
	str	w12, [sp, #3012]
	ldr	w12, [x8, #216]
	str	x10, [sp, #2944]
	ldr	w10, [x8, #116]
	stur	x9, [x15, #188]
	ldr	w9, [x8, #136]
	str	w10, [sp, #2952]
	ldur	x10, [x8, #140]
	str	w9, [sp, #2972]
	ldur	x9, [x8, #148]
	str	x10, [sp, #2976]
	str	x9, [sp, #2984]
	ldp	x10, x9, [x8, #160]
	stur	x11, [x15, #180]
	ldr	w11, [x8, #156]
	str	w12, [sp, #3052]
	ldr	w12, [x8, #256]
	stur	x9, [x15, #228]
	ldr	w9, [x8, #196]
	stur	x10, [x15, #220]
	ldur	x10, [x8, #188]
	str	w9, [sp, #3032]
	str	x10, [sp, #3024]
	ldp	x10, x9, [x8, #200]
	str	w11, [sp, #2992]
	ldur	x11, [x8, #180]
	str	w12, [sp, #3092]
	stur	x9, [x27, #188]
	ldr	w9, [x8, #236]
	stur	x10, [x27, #180]
	ldur	x10, [x8, #228]
	str	x11, [sp, #3016]
	ldur	x11, [x8, #220]
	str	w9, [sp, #3072]
	str	x10, [sp, #3064]
	ldp	x10, x9, [x8, #240]
	str	x11, [sp, #3056]
	add	x11, x8, #260
	stur	x10, [x27, #220]
	ldp	x11, x10, [x11]
	stur	x9, [x27, #228]
	ldr	w9, [x8, #276]
	str	x10, [sp, #3104]
	ldp	x12, x10, [x8, #280]
	str	w9, [sp, #3112]
	add	x9, sp, #2856
	add	x13, x9, #260
	str	x11, [sp, #3096]
	ldr	w11, [x8, #296]
	stp	x12, x10, [x13]
	add	x10, x8, #300
	ldr	w12, [x8, #316]
	str	w11, [sp, #3132]
	ldp	x10, x11, [x10]
	str	w12, [sp, #3152]
	add	x13, x9, #300
	str	x11, [sp, #3144]
	ldp	x12, x11, [x8, #320]
	str	x10, [sp, #3136]
	ldr	w10, [x8, #336]
	stp	x12, x11, [x13]
	add	x11, x8, #340
	ldr	w12, [x8, #356]
	str	w10, [sp, #3172]
	ldp	x11, x10, [x11]
	str	w12, [sp, #3192]
	add	x13, x9, #340
	str	x10, [sp, #3184]
	ldp	x12, x10, [x8, #360]
	str	x11, [sp, #3176]
	ldr	w11, [x8, #376]
	stp	x12, x10, [x13]
	add	x10, x8, #380
	ldr	w12, [x8, #396]
	str	w11, [sp, #3212]
	ldp	x10, x11, [x10]
	str	w12, [sp, #3232]
	add	x13, x9, #380
	str	x11, [sp, #3224]
	ldp	x12, x11, [x8, #400]
	str	x10, [sp, #3216]
	ldr	w10, [x8, #416]
	stp	x12, x11, [x13]
	add	x11, x8, #420
	ldr	w12, [x8, #436]
	str	w10, [sp, #3252]
	ldp	x11, x10, [x11]
	str	w12, [sp, #3272]
	add	x13, x9, #420
	str	x10, [sp, #3264]
	ldp	x12, x10, [x8, #440]
	str	x11, [sp, #3256]
	ldr	w11, [x8, #456]
	stp	x12, x10, [x13]
	add	x10, x8, #460
	ldr	w12, [x8, #476]
	str	w11, [sp, #3292]
	ldp	x10, x11, [x10]
	str	w12, [sp, #3312]
	add	x13, x9, #460
	str	x11, [sp, #3304]
	ldp	x12, x11, [x8, #480]
	str	x10, [sp, #3296]
	ldr	w10, [x8, #496]
	stp	x12, x11, [x13]
	add	x11, x8, #500
	ldr	w12, [x8, #516]
	str	w10, [sp, #3332]
	ldp	x11, x10, [x11]
	str	w12, [sp, #3352]
	add	x12, x9, #500
	ldr	w13, [x8, #536]
	str	x10, [sp, #3344]
	ldr	x10, [x8, #528]
	str	x11, [sp, #3336]
	ldr	x11, [x8, #520]
	str	w13, [sp, #3372]
	ldr	w13, [x8, #576]
	stp	x11, x10, [x12]
	add	x10, x8, #540
	ldr	w11, [x8, #556]
	ldp	x10, x12, [x10]
	str	w13, [sp, #3412]
	str	w11, [sp, #3392]
	ldr	x11, [x8, #568]
	ldr	w13, [x8, #616]
	str	x10, [sp, #3376]
	ldr	x10, [x8, #560]
	str	x12, [sp, #3384]
	add	x12, x9, #540
	stp	x10, x11, [x12]
	add	x11, x8, #580
	ldr	w10, [x8, #596]
	ldp	x11, x12, [x11]
	str	w13, [sp, #3452]
	str	w10, [sp, #3432]
	ldr	x10, [x8, #608]
	str	x11, [sp, #3416]
	ldr	x11, [x8, #600]
	str	x12, [sp, #3424]
	add	x12, x9, #580
	add	x9, x9, #620
	stp	x11, x10, [x12]
	add	x10, x8, #620
	ldr	w11, [x8, #636]
	ldp	x10, x12, [x10]
	str	w11, [sp, #3472]
	ldr	x11, [x8, #648]
	str	x10, [sp, #3456]
	ldr	x10, [x8, #640]
	ldr	w8, [x8, #656]
	str	x12, [sp, #3464]
	ldr	w12, [x21, #20]
	stp	x10, x11, [x9]
	add	x9, sp, #512
	ldur	x11, [x21, #4]
	str	w8, [sp, #3492]
	ldur	x8, [x21, #12]
	add	x10, x9, #2244
	add	x0, x9, #640
	str	w12, [sp, #2772]
	stp	x11, x8, [x10]
	add	x8, x9, #640
	str	x8, [sp, #448]
	bl	memcpy
	add	x0, sp, #512
	add	x1, sp, #2856
	mov	w2, #640
	bl	memcpy
	ldp	x10, x11, [x22]
	add	x0, sp, #1, lsl #12
	ldur	x8, [x21, #4]
	ldur	x9, [x21, #12]
	add	x1, sp, #1, lsl #12
	ldr	x12, [x19]
	add	x0, x0, #2072
	add	x1, x1, #360
	stur	x10, [x27, #20]
	ldr	w10, [x22, #16]
	mov	w2, #124
	str	x8, [sp, #2856]
	adrp	x8, .Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	add	x8, x8, :lo12:.Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0
	str	x9, [sp, #2864]
	ldr	w9, [x21, #20]
	str	w10, [sp, #2892]
	ldp	x8, x10, [x8]
	stur	x11, [x27, #28]
	str	w9, [sp, #2872]
	ldp	x11, x9, [x20]
	stur	x8, [x27, #60]
	mov	w8, #12628
	movk	w8, #12342, lsl #16
	stur	x10, [x27, #68]
	str	x9, [sp, #2904]
	ldr	w9, [x20, #16]
	str	w8, [sp, #2932]
	ldp	x8, x10, [x19, #24]
	str	x11, [sp, #2896]
	str	w9, [sp, #2912]
	ldp	x11, x9, [x19, #8]
	str	x8, [sp, #2960]
	add	x19, sp, #1, lsl #12
	str	x8, [sp, #4560]
	ldr	x8, [sp, #2864]
	add	x19, x19, #2072
	str	x9, [sp, #2952]
	str	x9, [sp, #4552]
	ldr	x9, [sp, #2880]
	str	x8, [sp, #4464]
	ldr	x8, [sp, #2912]
	str	x9, [sp, #4480]
	ldr	x9, [sp, #2856]
	str	x8, [sp, #4512]
	ldr	x8, [sp, #2896]
	str	x10, [sp, #2968]
	str	x10, [sp, #4568]
	ldr	x10, [sp, #2872]
	str	x9, [sp, #4456]
	ldr	x9, [sp, #2888]
	str	x8, [sp, #4496]
	ldr	x8, [sp, #2928]
	str	x10, [sp, #4472]
	ldr	x10, [sp, #2904]
	str	x9, [sp, #4488]
	ldr	x9, [sp, #2920]
	str	x8, [sp, #4528]
	rev	w8, w25
	str	x11, [sp, #2944]
	str	x12, [sp, #2936]
	str	x10, [sp, #4504]
	str	x11, [sp, #4544]
	str	x12, [sp, #4536]
	str	x25, [sp, #8]
	str	x9, [sp, #4520]
	str	w8, [sp, #468]
	str	w8, [sp, #4576]
	bl	_RNvCsndc0WgnAaH_9keccak2564hash
	mov	x8, xzr
.LBB5_3:
	ldrb	w9, [x19], #1
	add	x11, x24, x8
	add	x8, x8, #4
	lsr	w10, w9, #6
	ubfx	w12, w9, #4, #2
	ubfx	w13, w9, #2, #2
	cmp	x8, #80
	and	w9, w9, #0x3
	strb	w10, [x11]
	strb	w12, [x11, #1]
	strb	w13, [x11, #2]
	strb	w9, [x11, #3]
	b.ne	.LBB5_3
	ldrb	w8, [x27, #1600]
	ldrb	w9, [x27, #1601]
	ldrb	w10, [x27, #1602]
	ldrb	w11, [x27, #1603]
	ldrb	w12, [x27, #1604]
	ldrb	w13, [x27, #1605]
	str	x8, [sp, #456]
	add	x8, x8, x9
	ldrb	w14, [x27, #1607]
	stp	x10, x9, [sp, #432]
	add	x9, x10, x11
	add	x10, x12, x13
	stp	x12, x11, [sp, #416]
	add	x8, x8, x9
	ldrb	w11, [x27, #1606]
	ldrb	w12, [x27, #1608]
	ldrb	w15, [x27, #1612]
	ldrb	w17, [x27, #1617]
	add	x9, x10, x11
	stp	x11, x13, [sp, #400]
	ldrb	w13, [x27, #1609]
	add	x8, x8, x9
	add	x9, x14, x12
	ldrb	w10, [x27, #1610]
	ldrb	w11, [x27, #1611]
	add	x9, x9, x13
	ldrb	w16, [x27, #1613]
	stp	x10, x13, [sp, #368]
	add	x9, x9, x10
	ldrb	w13, [x27, #1616]
	ldrb	w18, [x27, #1618]
	add	x10, x11, x15
	add	x8, x8, x9
	stp	x12, x14, [sp, #384]
	ldrb	w12, [x27, #1614]
	add	x10, x10, x16
	ldrb	w0, [x27, #1619]
	stp	x15, x11, [sp, #352]
	add	x11, x13, x17
	ldrb	w14, [x27, #1615]
	ldrb	w15, [x27, #1620]
	add	x11, x11, x18
	ldrb	w1, [x27, #1621]
	stp	x12, x16, [sp, #336]
	add	x10, x10, x12
	ldrb	w16, [x27, #1622]
	ldrb	w2, [x27, #1623]
	add	x11, x11, x0
	stp	x17, x13, [sp, #312]
	ldrb	w17, [x27, #1624]
	add	x9, x10, x14
	ldrb	w13, [x27, #1629]
	add	x10, x11, x15
	ldrb	w11, [x27, #1630]
	ldrb	w3, [x27, #1625]
	stp	x0, x18, [sp, #296]
	add	x8, x8, x9
	ldrb	w18, [x27, #1626]
	add	x9, x10, x1
	add	x10, x16, x2
	ldrb	w12, [x27, #1631]
	str	x14, [sp, #328]
	add	x8, x8, x9
	stp	x1, x15, [sp, #280]
	add	x9, x10, x17
	ldrb	w15, [x27, #1627]
	ldrb	w14, [x27, #1632]
	add	x10, x13, x11
	add	x9, x9, x3
	stp	x11, x18, [sp, #224]
	add	x10, x10, x12
	ldrb	w11, [x27, #1633]
	add	x9, x9, x18
	str	x13, [sp, #256]
	add	x10, x10, x14
	stp	x15, x14, [sp, #200]
	ldrb	w14, [x27, #1628]
	ldrb	w13, [x27, #1634]
	str	x12, [sp, #216]
	ldrb	w12, [x27, #1638]
	add	x9, x9, x15
	str	x11, [sp, #192]
	add	x10, x10, x11
	ldrb	w11, [x27, #1637]
	str	x14, [sp, #144]
	add	x9, x9, x14
	add	x10, x10, x13
	stp	x13, x12, [sp, #168]
	ldrb	w13, [x27, #1639]
	ldrb	w14, [x27, #1640]
	ldrb	w15, [x27, #1635]
	str	x11, [sp, #184]
	add	x11, x11, x12
	stp	x14, x13, [sp, #152]
	add	x11, x11, x13
	ldrb	w13, [x27, #1636]
	ldrb	w12, [x27, #1641]
	add	x8, x8, x9
	add	x9, x10, x15
	add	x10, x11, x14
	str	x13, [sp, #104]
	add	x9, x9, x13
	ldrb	w13, [x27, #1642]
	ldrb	w14, [x27, #1643]
	stp	x12, x15, [sp, #128]
	add	x10, x10, x12
	ldrb	w11, [x27, #1646]
	ldrb	w12, [x27, #1647]
	add	x8, x8, x9
	stp	x14, x13, [sp, #88]
	add	x9, x10, x13
	ldrb	w13, [x27, #1648]
	add	x9, x9, x14
	ldrb	w14, [x27, #1649]
	add	x10, x11, x12
	stp	x12, x11, [sp, #112]
	ldrb	w12, [x27, #1650]
	add	x10, x10, x13
	stp	x14, x13, [sp, #72]
	ldrb	w13, [x27, #1651]
	add	x10, x10, x14
	ldrb	w14, [x27, #1652]
	ldrb	w15, [x27, #1644]
	add	x10, x10, x12
	stp	x13, x12, [sp, #56]
	ldrb	w11, [x27, #1645]
	add	x12, x10, x13
	ldrb	w13, [x27, #1653]
	stp	x3, x17, [sp, #240]
	add	x12, x12, x14
	ldrb	w10, [x27, #1656]
	ldrb	w17, [x27, #1657]
	stp	x2, x16, [sp, #264]
	add	x9, x9, x15
	add	x16, x12, x13
	stp	x15, x14, [sp, #40]
	ldrb	w14, [x27, #1654]
	ldrb	w12, [x27, #1658]
	add	x9, x9, x11
	stp	x13, x17, [sp, #16]
	add	x17, x10, x17
	ldrb	w15, [x27, #1655]
	ldrb	w13, [x27, #1659]
	add	x4, x8, x9
	add	x8, x16, x14
	add	x9, x17, x12
	ldrb	w16, [x27, #1667]
	ldrb	w17, [x27, #1668]
	ldrb	w1, [x27, #1660]
	ldrb	w18, [x27, #1669]
	add	x26, x8, x15
	add	x8, x9, x13
	ldrb	w2, [x27, #1661]
	ldrb	w0, [x27, #1670]
	add	x9, x16, x17
	add	x8, x8, x1
	ldrb	w3, [x27, #1662]
	add	x9, x9, x18
	ldrb	w5, [x27, #1671]
	add	x8, x8, x2
	add	x9, x9, x0
	ldrb	w24, [x27, #1663]
	ldrb	w6, [x27, #1672]
	add	x8, x8, x3
	add	x9, x9, x5
	ldrb	w28, [x27, #1664]
	ldrb	w7, [x27, #1673]
	add	x8, x8, x24
	add	x9, x9, x6
	ldrb	w20, [x27, #1674]
	ldrb	w22, [x27, #1675]
	add	x21, x8, x28
	add	x8, x9, x7
	ldrb	w9, [x27, #1665]
	add	x8, x8, x20
	ldrb	w25, [x27, #1676]
	ldrb	w30, [x27, #1666]
	add	x19, x8, x22
	ldrb	w8, [x27, #1677]
	str	x10, [sp, #32]
	add	x10, x21, x9
	add	x19, x19, x25
	ldrb	w21, [x27, #1678]
	add	x4, x4, x26
	add	x10, x10, x30
	add	x19, x19, x8
	add	x10, x4, x10
	add	x19, x19, x21
	ldrb	w4, [x27, #1679]
	add	x10, x10, x19
	add	x10, x10, x4
	cmp	x10, #160
	b.ne	.LBB5_49
	ldr	x10, [sp, #456]
	ldr	x19, [sp, #440]
	mov	x26, xzr
	strb	w12, [sp, #2834]
	mov	w12, #20
	strb	w10, [sp, #2776]
	add	x10, sp, #2856
	strb	w19, [sp, #2777]
	add	x19, x10, #200
	ldr	x10, [sp, #432]
	strb	w24, [sp, #2839]
	mov	w24, #136
	strb	w10, [sp, #2778]
	ldr	x10, [sp, #424]
	strb	w11, [sp, #2821]
	strb	w10, [sp, #2779]
	ldr	x10, [sp, #416]
	strb	w14, [sp, #2830]
	strb	w10, [sp, #2780]
	ldr	x10, [sp, #408]
	strb	w15, [sp, #2831]
	strb	w10, [sp, #2781]
	ldr	x10, [sp, #400]
	strb	w13, [sp, #2835]
	strb	w10, [sp, #2782]
	ldr	x10, [sp, #392]
	strb	w1, [sp, #2836]
	strb	w10, [sp, #2783]
	ldr	x10, [sp, #384]
	strb	w2, [sp, #2837]
	strb	w10, [sp, #2784]
	ldr	x10, [sp, #376]
	strb	w3, [sp, #2838]
	strb	w10, [sp, #2785]
	ldr	x10, [sp, #368]
	strb	w28, [sp, #2840]
	strb	w10, [sp, #2786]
	ldr	x10, [sp, #360]
	strb	w9, [sp, #2841]
	strb	w10, [sp, #2787]
	ldr	x10, [sp, #352]
	strb	w30, [sp, #2842]
	strb	w10, [sp, #2788]
	ldr	x10, [sp, #344]
	strb	w16, [sp, #2843]
	strb	w10, [sp, #2789]
	ldr	x10, [sp, #336]
	strb	w17, [sp, #2844]
	strb	w10, [sp, #2790]
	ldr	x10, [sp, #328]
	strb	w18, [sp, #2845]
	strb	w10, [sp, #2791]
	ldr	x10, [sp, #320]
	strb	w0, [sp, #2846]
	strb	w10, [sp, #2792]
	ldr	x10, [sp, #312]
	strb	w5, [sp, #2847]
	strb	w10, [sp, #2793]
	ldr	x10, [sp, #304]
	strb	w6, [sp, #2848]
	strb	w10, [sp, #2794]
	ldr	x10, [sp, #296]
	strb	w7, [sp, #2849]
	strb	w10, [sp, #2795]
	ldr	x10, [sp, #288]
	strb	w20, [sp, #2850]
	strb	w10, [sp, #2796]
	ldr	x10, [sp, #280]
	strb	w22, [sp, #2851]
	strb	w10, [sp, #2797]
	ldr	x10, [sp, #272]
	strb	w25, [sp, #2852]
	strb	w10, [sp, #2798]
	ldr	x10, [sp, #264]
	strb	w8, [sp, #2853]
	strb	w10, [sp, #2799]
	ldr	x10, [sp, #248]
	strb	w21, [sp, #2854]
	strb	w10, [sp, #2800]
	ldr	x10, [sp, #240]
	strb	w4, [sp, #2855]
	strb	w10, [sp, #2801]
	ldr	x10, [sp, #232]
	strb	w10, [sp, #2802]
	ldr	x10, [sp, #200]
	strb	w10, [sp, #2803]
	ldr	x10, [sp, #144]
	strb	w10, [sp, #2804]
	ldr	x10, [sp, #256]
	strb	w10, [sp, #2805]
	ldr	x10, [sp, #224]
	strb	w10, [sp, #2806]
	ldr	x10, [sp, #216]
	strb	w10, [sp, #2807]
	ldr	x10, [sp, #208]
	strb	w10, [sp, #2808]
	ldr	x10, [sp, #192]
	strb	w10, [sp, #2809]
	ldr	x10, [sp, #168]
	strb	w10, [sp, #2810]
	ldr	x10, [sp, #136]
	strb	w10, [sp, #2811]
	ldr	x10, [sp, #104]
	strb	w10, [sp, #2812]
	ldr	x10, [sp, #184]
	strb	w10, [sp, #2813]
	ldr	x10, [sp, #176]
	strb	w10, [sp, #2814]
	ldr	x10, [sp, #160]
	strb	w10, [sp, #2815]
	ldr	x10, [sp, #152]
	strb	w10, [sp, #2816]
	ldr	x10, [sp, #128]
	strb	w10, [sp, #2817]
	ldr	x10, [sp, #96]
	strb	w10, [sp, #2818]
	ldr	x10, [sp, #88]
	strb	w10, [sp, #2819]
	ldr	x10, [sp, #40]
	strb	w10, [sp, #2820]
	ldr	x10, [sp, #120]
	strb	w10, [sp, #2822]
	ldr	x10, [sp, #112]
	strb	w10, [sp, #2823]
	ldr	x10, [sp, #80]
	strb	w10, [sp, #2824]
	ldr	x10, [sp, #72]
	strb	w10, [sp, #2825]
	ldr	x10, [sp, #64]
	strb	w10, [sp, #2826]
	ldr	x10, [sp, #56]
	strb	w10, [sp, #2827]
	ldr	x10, [sp, #48]
	strb	w10, [sp, #2828]
	ldr	x10, [sp, #16]
	strb	w10, [sp, #2829]
	ldr	x10, [sp, #32]
	strb	w10, [sp, #2832]
	ldr	x10, [sp, #24]
	strb	w10, [sp, #2833]
	add	x10, sp, #2776
	b	.LBB5_7
.LBB5_6:
	add	x8, sp, #1, lsl #12
	mov	w12, #20
	ldr	x9, [sp, #6088]
	add	x8, x8, #360
	ldr	x10, [sp, #6096]
	ldr	w11, [sp, #6104]
	madd	x8, x26, x12, x8
	add	x26, x26, #1
	str	x9, [sp, #2856]
	str	x10, [sp, #2864]
	cmp	x26, #80
	str	w11, [sp, #2872]
	stp	x9, x10, [x8]
	add	x10, sp, #2776
	str	w11, [x8, #16]
	b.eq	.LBB5_26
.LBB5_7:
	ldr	x8, [sp, #448]
	ldrb	w28, [x10, x26]
	madd	x8, x26, x12, x8
	cmp	x28, #2
	ldp	x9, x10, [x8]
	ldr	w8, [x8, #16]
	str	w8, [sp, #6104]
	str	x9, [sp, #6088]
	str	x10, [sp, #6096]
	b.hi	.LBB5_6
	rev	w8, w26
	str	w8, [sp, #456]
.LBB5_9:
	ldr	x8, [sp, #6088]
	ldr	x9, [sp, #6096]
	add	x0, sp, #2856
	ldr	w10, [sp, #6104]
	mov	w1, wzr
	mov	w2, #344
	str	x8, [sp, #6112]
	ldr	w8, [sp, #468]
	str	x9, [sp, #6120]
	ldr	w9, [sp, #456]
	stur	w8, [x23, #10]
	rev	w8, w28
	str	w10, [sp, #6128]
	str	x28, [sp, #6136]
	strb	wzr, [x27, #3288]
	stur	xzr, [x23, #1]
	strb	wzr, [x23, #9]
	stur	w9, [x23, #14]
	stur	w8, [x23, #18]
	bl	memset
	ldr	x10, [sp, #3192]
	add	x11, sp, #472
	ldur	x8, [x11, #20]
	ldur	x9, [x11, #28]
	ldur	w11, [x11, #36]
	add	x22, x10, #20
	cmp	x22, #136
	stp	x8, x9, [x19]
	str	w11, [x19, #16]
	str	x22, [sp, #3192]
	b.ne	.LBB5_11
	ldr	x9, [sp, #3056]
	ldr	x14, [sp, #2856]
	ldr	x10, [sp, #3064]
	ldr	x15, [sp, #2864]
	ldr	x8, [sp, #3072]
	ldr	x16, [sp, #3080]
	eor	x9, x14, x9
	ldr	x14, [sp, #2880]
	ldr	x12, [sp, #3088]
	eor	x10, x15, x10
	str	x9, [sp, #2856]
	ldr	x9, [sp, #2872]
	str	x10, [sp, #2864]
	ldr	x10, [sp, #2888]
	ldr	x13, [sp, #3096]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #3104]
	str	x8, [sp, #2872]
	ldr	x8, [sp, #2896]
	ldr	x15, [sp, #3112]
	str	x9, [sp, #2880]
	eor	x9, x10, x12
	ldr	x10, [sp, #2904]
	eor	x8, x8, x13
	ldr	x18, [sp, #3120]
	ldr	x12, [sp, #2912]
	ldr	x13, [sp, #2920]
	ldr	x14, [sp, #3128]
	ldr	x0, [sp, #2928]
	str	x8, [sp, #2896]
	eor	x8, x10, x11
	ldr	x16, [sp, #3136]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2856
	str	x9, [sp, #2888]
	eor	x9, x12, x15
	ldr	x13, [sp, #3144]
	str	x8, [sp, #2904]
	ldr	x8, [sp, #2944]
	ldr	x12, [sp, #2936]
	ldr	x14, [sp, #3152]
	str	x9, [sp, #2912]
	ldr	x9, [sp, #2952]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #2920]
	eor	x9, x9, x14
	ldr	x10, [sp, #3160]
	str	x11, [sp, #2928]
	ldr	x11, [sp, #2960]
	ldr	x13, [sp, #3168]
	str	x8, [sp, #2944]
	ldr	x8, [sp, #2968]
	ldr	x17, [sp, #2984]
	str	x12, [sp, #2936]
	eor	x10, x11, x10
	ldr	x11, [sp, #3176]
	str	x9, [sp, #2952]
	eor	x8, x8, x13
	ldr	x9, [sp, #2976]
	ldr	x12, [sp, #3184]
	str	x8, [sp, #2968]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #2960]
	str	x9, [sp, #2976]
	str	x8, [sp, #2984]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #3192]
.LBB5_11:
	add	x20, sp, #1, lsl #12
	add	x28, x28, #1
	mov	w25, #22
	add	x20, x20, #2048
	b	.LBB5_13
.LBB5_12:
	sub	x25, x25, x21
	add	x20, x20, x21
	cbz	x25, .LBB5_17
.LBB5_13:
	sub	x8, x24, x22
	cmp	x25, x8
	csel	x21, x25, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB5_25
	cmp	x1, #137
	b.hs	.LBB5_25
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #3192]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #3192]
	b.ne	.LBB5_12
	ldr	x9, [sp, #3056]
	ldr	x14, [sp, #2856]
	ldr	x10, [sp, #3064]
	ldr	x15, [sp, #2864]
	ldr	x8, [sp, #3072]
	ldr	x16, [sp, #3080]
	eor	x9, x14, x9
	ldr	x14, [sp, #2880]
	ldr	x12, [sp, #3088]
	eor	x10, x15, x10
	str	x9, [sp, #2856]
	ldr	x9, [sp, #2872]
	str	x10, [sp, #2864]
	ldr	x10, [sp, #2888]
	ldr	x13, [sp, #3096]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #3104]
	str	x8, [sp, #2872]
	ldr	x8, [sp, #2896]
	ldr	x15, [sp, #3112]
	str	x9, [sp, #2880]
	eor	x9, x10, x12
	ldr	x10, [sp, #2904]
	eor	x8, x8, x13
	ldr	x18, [sp, #3120]
	ldr	x12, [sp, #2912]
	ldr	x13, [sp, #2920]
	ldr	x14, [sp, #3128]
	ldr	x0, [sp, #2928]
	str	x8, [sp, #2896]
	eor	x8, x10, x11
	ldr	x16, [sp, #3136]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2856
	str	x9, [sp, #2888]
	eor	x9, x12, x15
	ldr	x13, [sp, #3144]
	str	x8, [sp, #2904]
	ldr	x8, [sp, #2944]
	ldr	x12, [sp, #2936]
	ldr	x14, [sp, #3152]
	str	x9, [sp, #2912]
	ldr	x9, [sp, #2952]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #2920]
	eor	x9, x9, x14
	ldr	x10, [sp, #3160]
	str	x11, [sp, #2928]
	ldr	x11, [sp, #2960]
	ldr	x13, [sp, #3168]
	str	x8, [sp, #2944]
	ldr	x8, [sp, #2968]
	ldr	x17, [sp, #2984]
	str	x12, [sp, #2936]
	eor	x10, x11, x10
	ldr	x11, [sp, #3176]
	str	x9, [sp, #2952]
	eor	x8, x8, x13
	ldr	x9, [sp, #2976]
	ldr	x12, [sp, #3184]
	str	x8, [sp, #2968]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #2960]
	str	x9, [sp, #2976]
	str	x8, [sp, #2984]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #3192]
	b	.LBB5_12
.LBB5_17:
	add	x20, sp, #1, lsl #12
	mov	w25, #20
	add	x20, x20, #2016
	b	.LBB5_19
.LBB5_18:
	sub	x25, x25, x21
	add	x20, x20, x21
	cbz	x25, .LBB5_23
.LBB5_19:
	sub	x8, x24, x22
	cmp	x25, x8
	csel	x21, x25, x8, lo
	add	x1, x21, x22
	cmp	x1, x22
	b.lo	.LBB5_25
	cmp	x1, #137
	b.hs	.LBB5_25
	add	x0, x19, x22
	mov	x1, x20
	mov	x2, x21
	bl	memcpy
	ldr	x8, [sp, #3192]
	add	x22, x8, x21
	cmp	x22, #136
	str	x22, [sp, #3192]
	b.ne	.LBB5_18
	ldr	x9, [sp, #3056]
	ldr	x14, [sp, #2856]
	ldr	x10, [sp, #3064]
	ldr	x15, [sp, #2864]
	ldr	x8, [sp, #3072]
	ldr	x16, [sp, #3080]
	eor	x9, x14, x9
	ldr	x14, [sp, #2880]
	ldr	x12, [sp, #3088]
	eor	x10, x15, x10
	str	x9, [sp, #2856]
	ldr	x9, [sp, #2872]
	str	x10, [sp, #2864]
	ldr	x10, [sp, #2888]
	ldr	x13, [sp, #3096]
	eor	x8, x9, x8
	eor	x9, x14, x16
	ldr	x11, [sp, #3104]
	str	x8, [sp, #2872]
	ldr	x8, [sp, #2896]
	ldr	x15, [sp, #3112]
	str	x9, [sp, #2880]
	eor	x9, x10, x12
	ldr	x10, [sp, #2904]
	eor	x8, x8, x13
	ldr	x18, [sp, #3120]
	ldr	x12, [sp, #2912]
	ldr	x13, [sp, #2920]
	ldr	x14, [sp, #3128]
	ldr	x0, [sp, #2928]
	str	x8, [sp, #2896]
	eor	x8, x10, x11
	ldr	x16, [sp, #3136]
	eor	x10, x13, x18
	eor	x11, x0, x14
	add	x0, sp, #2856
	str	x9, [sp, #2888]
	eor	x9, x12, x15
	ldr	x13, [sp, #3144]
	str	x8, [sp, #2904]
	ldr	x8, [sp, #2944]
	ldr	x12, [sp, #2936]
	ldr	x14, [sp, #3152]
	str	x9, [sp, #2912]
	ldr	x9, [sp, #2952]
	eor	x8, x8, x13
	eor	x12, x12, x16
	str	x10, [sp, #2920]
	eor	x9, x9, x14
	ldr	x10, [sp, #3160]
	str	x11, [sp, #2928]
	ldr	x11, [sp, #2960]
	ldr	x13, [sp, #3168]
	str	x8, [sp, #2944]
	ldr	x8, [sp, #2968]
	ldr	x17, [sp, #2984]
	str	x12, [sp, #2936]
	eor	x10, x11, x10
	ldr	x11, [sp, #3176]
	str	x9, [sp, #2952]
	eor	x8, x8, x13
	ldr	x9, [sp, #2976]
	ldr	x12, [sp, #3184]
	str	x8, [sp, #2968]
	eor	x9, x9, x11
	eor	x8, x17, x12
	str	x10, [sp, #2960]
	str	x9, [sp, #2976]
	str	x8, [sp, #2984]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	mov	x22, xzr
	str	xzr, [sp, #3192]
	b	.LBB5_18
.LBB5_23:
	add	x0, sp, #1, lsl #12
	add	x1, sp, #2856
	mov	w2, #200
	add	x0, x0, #2072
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
	ldr	x0, [sp, #6176]
	ldrb	w8, [x9, x22]
	eor	w8, w8, #0x1
	strb	w8, [x9, x22]
	ldp	x10, x11, [x29, #-144]
	ldr	x8, [sp, #6168]
	ldp	x12, x13, [x29, #-128]
	ldrb	w9, [x23, #359]
	ldp	x14, x15, [x29, #-112]
	ldur	x1, [x29, #-64]
	eor	x8, x8, x10
	ldr	x10, [sp, #6184]
	eor	x11, x0, x11
	str	x8, [sp, #6168]
	ldp	x16, x17, [x29, #-96]
	eor	x8, x10, x12
	ldr	x10, [sp, #6200]
	ldr	x0, [sp, #6192]
	str	x8, [sp, #6184]
	eor	w9, w9, #0x80
	ldr	x12, [sp, #6208]
	eor	x8, x10, x14
	ldr	x10, [sp, #6216]
	strb	w9, [x23, #359]
	ldp	x9, x18, [x29, #-80]
	str	x11, [sp, #6176]
	eor	x11, x0, x13
	str	x8, [sp, #6200]
	eor	x8, x10, x16
	str	x11, [sp, #6192]
	eor	x11, x12, x15
	ldr	x12, [sp, #6224]
	ldr	x10, [sp, #6240]
	str	x8, [sp, #6216]
	ldr	x13, [sp, #6232]
	ldp	x14, x8, [x29, #-56]
	str	x11, [sp, #6208]
	ldr	x11, [sp, #6256]
	eor	x12, x12, x17
	eor	x10, x10, x18
	eor	x9, x13, x9
	ldr	x13, [sp, #6248]
	str	x12, [sp, #6224]
	ldr	x12, [sp, #6264]
	eor	x11, x11, x14
	str	x10, [sp, #6240]
	ldp	x14, x10, [x29, #-40]
	str	x9, [sp, #6232]
	ldr	x9, [sp, #6272]
	eor	x13, x13, x1
	eor	x8, x12, x8
	str	x13, [sp, #6248]
	ldr	x12, [sp, #6280]
	add	x0, sp, #1, lsl #12
	eor	x9, x9, x14
	str	x8, [sp, #6264]
	add	x0, x0, #2072
	ldp	x13, x8, [x29, #-24]
	str	x11, [sp, #6256]
	ldr	x11, [sp, #6288]
	str	x9, [sp, #6272]
	ldr	x9, [sp, #6296]
	eor	x10, x12, x10
	eor	x11, x11, x13
	eor	x8, x9, x8
	str	x10, [sp, #6280]
	str	x11, [sp, #6288]
	str	x8, [sp, #6296]
	bl	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	ldr	x8, [sp, #6184]
	ldr	x9, [sp, #6176]
	cmp	x28, #3
	ldr	x10, [sp, #6168]
	stp	x9, x8, [x29, #-136]
	str	x10, [sp, #6088]
	str	x9, [sp, #6096]
	str	w8, [sp, #6104]
	b.ne	.LBB5_9
	b	.LBB5_6
.LBB5_25:
	adrp	x2, .Lanon.1e24427c903c6312a2929f47e2815145.23
	add	x2, x2, :lo12:.Lanon.1e24427c903c6312a2929f47e2815145.23
	mov	x0, x22
	bl	_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail
.LBB5_26:
	add	x1, sp, #1, lsl #12
	add	x0, sp, #2856
	mov	w2, #1600
	add	x1, x1, #360
	add	x19, sp, #2856
	bl	memcpy
	mov	w8, #1
	add	x0, sp, #1, lsl #12
	mov	w1, wzr
	strb	w8, [x23, #33]
	ldr	w8, [sp, #468]
	add	x0, x0, #360
	mov	w2, #344
	strb	wzr, [x23, #24]
	stur	xzr, [x23, #25]
	stur	w8, [x23, #34]
	stur	xzr, [x23, #38]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x28, sp, #472
	mov	w2, #20
	add	x0, x0, #360
	add	x1, x28, #20
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	w2, #22
	add	x0, x0, #360
	add	x1, x1, #2072
	add	x21, sp, #1, lsl #12
	add	x21, x21, #2072
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #2856
	mov	w2, #1600
	add	x0, x0, #360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	add	x0, x0, #1960
	add	x1, x1, #360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w26, [x27, #3200]
	ldrb	w7, [x27, #3201]
	mov	x22, xzr
	ldrb	w6, [x27, #3202]
	ldrb	w5, [x27, #3203]
	add	x24, sp, #512
	ldrb	w4, [x27, #3204]
	ldrb	w3, [x27, #3205]
	mov	w25, #2
	ldrb	w2, [x27, #3206]
	ldrb	w1, [x27, #3207]
	ldrb	w0, [x27, #3208]
	ldrb	w18, [x27, #3209]
	ldrb	w17, [x27, #3210]
	ldrb	w16, [x27, #3211]
	ldrb	w15, [x27, #3212]
	ldrb	w14, [x27, #3213]
	ldrb	w13, [x27, #3214]
	ldrb	w10, [x27, #3215]
	ldrb	w9, [x27, #3216]
	ldrb	w12, [x27, #3217]
	ldrb	w11, [x27, #3218]
	ldrb	w8, [x27, #3219]
	add	x27, sp, #2776
	ldr	x20, [sp, #8]
.LBB5_27:
	strb	w13, [x23, #38]
	mov	w13, #1
	lsl	x13, x13, x22
	strb	w26, [x23, #24]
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
	add	x0, x0, #360
	strb	w17, [x23, #34]
	strb	w16, [x23, #35]
	strb	w15, [x23, #36]
	strb	w14, [x23, #37]
	strb	w10, [x23, #39]
	strb	w9, [x23, #40]
	csel	x9, x21, x24, eq
	strb	w12, [x23, #41]
	strb	w11, [x23, #42]
	csel	x11, x24, x21, eq
	strb	w8, [x23, #43]
	ldp	x10, x8, [x9]
	ldr	w9, [x9, #16]
	strb	wzr, [sp, #2776]
	stur	xzr, [x27, #1]
	str	x8, [sp, #2864]
	str	w9, [sp, #2872]
	ldp	x8, x9, [x11]
	str	x10, [sp, #2856]
	strb	w25, [sp, #2785]
	stur	x8, [x19, #20]
	ldr	w8, [x11, #16]
	stur	x9, [x19, #28]
	stur	w8, [x19, #36]
	lsr	x8, x20, x22
	add	x22, x22, #1
	rev	w9, w22
	stur	wzr, [x27, #10]
	lsr	x8, x8, #1
	stur	w9, [x27, #14]
	rev	w8, w8
	stur	w8, [x27, #18]
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x1, x28, #20
	mov	w2, #20
	add	x0, x0, #360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #2776
	mov	w2, #22
	add	x0, x0, #360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x0, sp, #1, lsl #12
	add	x1, sp, #2856
	mov	w2, #40
	add	x0, x0, #360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	add	x1, sp, #1, lsl #12
	sub	x0, x29, #144
	add	x1, x1, #360
	bl	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	ldrb	w26, [x23, #224]
	ldrb	w7, [x23, #225]
	cmp	x22, #32
	ldrb	w6, [x23, #226]
	ldrb	w5, [x23, #227]
	add	x24, x24, #20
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
	b.ne	.LBB5_27
	ldrb	w19, [sp, #472]
	cmp	w26, w19
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w19, [sp, #473]
	cmp	w7, w19
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w7, [sp, #474]
	cmp	w6, w7
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w6, [sp, #475]
	cmp	w5, w6
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w5, [sp, #476]
	cmp	w4, w5
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w4, [sp, #477]
	cmp	w3, w4
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w3, [sp, #478]
	cmp	w2, w3
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w2, [sp, #479]
	cmp	w1, w2
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w1, [sp, #480]
	cmp	w0, w1
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w0, [sp, #481]
	cmp	w18, w0
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w18, [sp, #482]
	cmp	w17, w18
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w17, [sp, #483]
	cmp	w16, w17
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w16, [sp, #484]
	cmp	w15, w16
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w15, [sp, #485]
	cmp	w14, w15
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w14, [sp, #486]
	cmp	w13, w14
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w13, [sp, #487]
	cmp	w10, w13
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w10, [sp, #488]
	cmp	w9, w10
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w9, [sp, #489]
	cmp	w12, w9
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w9, [sp, #490]
	cmp	w11, w9
	b.ne	.LBB5_49
	//APP
	//NO_APP
	ldrb	w9, [sp, #491]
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
	add	sp, sp, #2416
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

	.type	.Lanon.0ad5092fb199ada2c4bc86c34716a8c8.5,@object
	.section	.rodata..Lanon.0ad5092fb199ada2c4bc86c34716a8c8.5,"a",@progbits
.Lanon.0ad5092fb199ada2c4bc86c34716a8c8.5:
	.ascii	"\000\022leanSPHINCS:160-v1"
	.size	.Lanon.0ad5092fb199ada2c4bc86c34716a8c8.5, 20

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
