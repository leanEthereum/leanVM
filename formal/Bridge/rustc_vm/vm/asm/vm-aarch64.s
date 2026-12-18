	.file	"native_vm.a73d193de09a3cff-cgu.0"
	.section	.text._RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_,"ax",@progbits
	.p2align	2
	.type	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_,@function
_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_:
.Lfunc_begin0:
	.cfi_startproc
	sub	sp, sp, #224
	.cfi_def_cfa_offset 224
	stp	x30, x25, [sp, #160]
	stp	x24, x23, [sp, #176]
	stp	x22, x21, [sp, #192]
	stp	x20, x19, [sp, #208]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	mov	x20, x2
	mov	x22, x1
	mov	x19, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #120
	mov	x24, x5
	mov	x23, x4
	mov	x21, x3
	bl	memset
	cbz	x24, .LBB0_4
	add	x8, x24, x24, lsl #1
	lsl	x24, x8, #3
.LBB0_2:
	add	x3, sp, #128
	add	x4, sp, #8
	mov	x0, x22
	mov	x1, x21
	mov	x2, x20
	str	xzr, [sp, #128]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	tbz	w0, #0, .LBB0_5
	add	x0, sp, #128
	mov	x1, x22
	add	x25, x23, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	ldp	x8, x9, [sp, #128]
	add	x1, sp, #8
	ldr	x10, [sp, #144]
	add	x3, sp, #128
	mov	x0, x20
	mov	x2, x21
	stp	x8, x9, [x23]
	str	x10, [x23, #16]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	subs	x24, x24, #24
	mov	x23, x25
	b.ne	.LBB0_2
.LBB0_4:
	ldp	x8, x9, [x20]
	ldr	x10, [x20, #16]
	str	x10, [x19, #24]
	stp	x8, x9, [x19, #8]
	mov	w8, #1
	b	.LBB0_6
.LBB0_5:
	mov	x8, xzr
.LBB0_6:
	str	x8, [x19]
	ldp	x20, x19, [sp, #208]
	ldp	x22, x21, [sp, #192]
	ldp	x24, x23, [sp, #176]
	ldp	x30, x25, [sp, #160]
	add	sp, sp, #224
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	ret
.Lfunc_end0:
	.size	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_, .Lfunc_end0-_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	.cfi_endproc

	.section	.text._RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_,"ax",@progbits
	.p2align	2
	.type	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_,@function
_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_:
.Lfunc_begin1:
	.cfi_startproc
	sub	sp, sp, #256
	.cfi_def_cfa_offset 256
	str	x30, [sp, #160]
	stp	x28, x27, [sp, #176]
	stp	x26, x25, [sp, #192]
	stp	x24, x23, [sp, #208]
	stp	x22, x21, [sp, #224]
	stp	x20, x19, [sp, #240]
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
	mov	x20, x2
	mov	x23, x1
	mov	x19, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #120
	mov	x25, x6
	mov	x24, x5
	mov	x21, x4
	mov	x22, x3
	bl	memset
	cbz	x25, .LBB1_7
	add	x8, x25, x25, lsl #1
	mov	x26, xzr
	add	x27, sp, #128
	lsl	x25, x8, #3
.LBB1_2:
	cmp	x26, x21
	b.hs	.LBB1_4
	ldp	x8, x9, [x22]
	ldr	x10, [x22, #16]
	stur	x10, [x27, #24]
	stp	x8, x9, [x27, #8]
	mov	w8, #1
	b	.LBB1_5
.LBB1_4:
	mov	x8, xzr
.LBB1_5:
	add	x3, sp, #128
	add	x4, sp, #8
	mov	x0, x23
	mov	w1, #3
	mov	x2, x20
	str	x8, [sp, #128]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	tbz	w0, #0, .LBB1_8
	add	x0, sp, #128
	mov	x1, x23
	add	x28, x24, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	ldp	x8, x9, [sp, #128]
	add	x1, sp, #8
	ldr	x10, [sp, #144]
	add	x3, sp, #128
	mov	x0, x20
	mov	w2, #3
	stp	x8, x9, [x24]
	str	x10, [x24, #16]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	subs	x25, x25, #24
	add	x22, x22, #24
	add	x26, x26, #1
	mov	x24, x28
	b.ne	.LBB1_2
.LBB1_7:
	ldp	x8, x9, [x20]
	ldr	x10, [x20, #16]
	str	x10, [x19, #24]
	stp	x8, x9, [x19, #8]
	mov	w8, #1
	b	.LBB1_9
.LBB1_8:
	mov	x8, xzr
.LBB1_9:
	str	x8, [x19]
	ldp	x20, x19, [sp, #240]
	ldp	x22, x21, [sp, #224]
	ldr	x30, [sp, #160]
	ldp	x24, x23, [sp, #208]
	ldp	x26, x25, [sp, #192]
	ldp	x28, x27, [sp, #176]
	add	sp, sp, #256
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
	.size	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_, .Lfunc_end1-_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_
	.cfi_endproc

	.section	.text._RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_,"ax",@progbits
	.p2align	2
	.type	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_,@function
_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_:
.Lfunc_begin2:
	.cfi_startproc
	sub	sp, sp, #256
	.cfi_def_cfa_offset 256
	stp	x29, x30, [sp, #160]
	stp	x28, x27, [sp, #176]
	stp	x26, x25, [sp, #192]
	stp	x24, x23, [sp, #208]
	stp	x22, x21, [sp, #224]
	stp	x20, x19, [sp, #240]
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
	mov	x20, x2
	mov	x24, x1
	mov	x19, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #120
	mov	x26, x7
	mov	x25, x6
	mov	x21, x5
	mov	x22, x4
	mov	x23, x3
	bl	memset
	cbz	x26, .LBB2_7
	add	x8, x26, x26, lsl #1
	mov	x27, xzr
	add	x28, sp, #128
	lsl	x26, x8, #3
.LBB2_2:
	cmp	x27, x21
	b.hs	.LBB2_4
	ldp	x8, x9, [x22]
	ldr	x10, [x22, #16]
	stur	x10, [x28, #24]
	stp	x8, x9, [x28, #8]
	mov	w8, #1
	b	.LBB2_5
.LBB2_4:
	mov	x8, xzr
.LBB2_5:
	add	x3, sp, #128
	add	x4, sp, #8
	mov	x0, x24
	mov	x1, x23
	mov	x2, x20
	str	x8, [sp, #128]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	tbz	w0, #0, .LBB2_8
	add	x0, sp, #128
	mov	x1, x24
	add	x29, x25, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	ldp	x8, x9, [sp, #128]
	add	x1, sp, #8
	ldr	x10, [sp, #144]
	add	x3, sp, #128
	mov	x0, x20
	mov	x2, x23
	stp	x8, x9, [x25]
	str	x10, [x25, #16]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	subs	x26, x26, #24
	add	x22, x22, #24
	add	x27, x27, #1
	mov	x25, x29
	b.ne	.LBB2_2
.LBB2_7:
	ldp	x8, x9, [x20]
	ldr	x10, [x20, #16]
	str	x10, [x19, #24]
	stp	x8, x9, [x19, #8]
	mov	w8, #1
	b	.LBB2_9
.LBB2_8:
	mov	x8, xzr
.LBB2_9:
	str	x8, [x19]
	ldp	x20, x19, [sp, #240]
	ldp	x22, x21, [sp, #224]
	ldp	x24, x23, [sp, #208]
	ldp	x26, x25, [sp, #192]
	ldp	x28, x27, [sp, #176]
	ldp	x29, x30, [sp, #160]
	add	sp, sp, #256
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
.Lfunc_end2:
	.size	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_, .Lfunc_end2-_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_:
.Lfunc_begin3:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #2144
	.cfi_def_cfa_offset 2240
	ldr	xzr, [sp]
	mov	x25, x2
	mov	x22, x1
	str	x0, [sp, #16]
	add	x0, sp, #40
	mov	w1, wzr
	mov	w2, #512
	mov	x24, x6
	stp	x4, x5, [sp, #24]
	mov	x21, x3
	bl	memset
	str	xzr, [sp, #560]
	str	xzr, [sp, #552]
	str	xzr, [sp, #568]
	str	xzr, [sp, #576]
	str	xzr, [sp, #584]
	str	xzr, [sp, #592]
	str	xzr, [sp, #600]
	str	xzr, [sp, #608]
	str	xzr, [sp, #616]
	str	xzr, [sp, #624]
	str	xzr, [sp, #632]
	str	xzr, [sp, #640]
	str	xzr, [sp, #648]
	str	xzr, [sp, #656]
	str	xzr, [sp, #664]
	str	xzr, [sp, #672]
	str	xzr, [sp, #680]
	str	xzr, [sp, #688]
	str	xzr, [sp, #704]
	str	xzr, [sp, #696]
	str	xzr, [sp, #736]
	str	xzr, [sp, #728]
	str	xzr, [sp, #712]
	str	xzr, [sp, #720]
	str	xzr, [sp, #752]
	str	xzr, [sp, #744]
	str	xzr, [sp, #784]
	str	xzr, [sp, #776]
	str	xzr, [sp, #760]
	str	xzr, [sp, #768]
	str	xzr, [sp, #800]
	str	xzr, [sp, #792]
	str	xzr, [sp, #808]
	str	xzr, [sp, #816]
	str	xzr, [sp, #824]
	str	xzr, [sp, #832]
	str	xzr, [sp, #848]
	str	xzr, [sp, #840]
	str	xzr, [sp, #880]
	str	xzr, [sp, #872]
	str	xzr, [sp, #856]
	str	xzr, [sp, #864]
	str	xzr, [sp, #896]
	str	xzr, [sp, #888]
	str	xzr, [sp, #928]
	str	xzr, [sp, #920]
	str	xzr, [sp, #904]
	str	xzr, [sp, #912]
	str	xzr, [sp, #944]
	str	xzr, [sp, #936]
	str	xzr, [sp, #976]
	str	xzr, [sp, #968]
	str	xzr, [sp, #952]
	str	xzr, [sp, #960]
	str	xzr, [sp, #992]
	str	xzr, [sp, #984]
	str	xzr, [sp, #1024]
	str	xzr, [sp, #1016]
	str	xzr, [sp, #1000]
	str	xzr, [sp, #1008]
	str	xzr, [sp, #1040]
	str	xzr, [sp, #1032]
	str	xzr, [sp, #1072]
	str	xzr, [sp, #1064]
	str	xzr, [sp, #1048]
	str	xzr, [sp, #1056]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1088]
	str	xzr, [sp, #1080]
	str	xzr, [sp, #1120]
	str	xzr, [sp, #1112]
	str	xzr, [sp, #1104]
	str	xzr, [sp, #1144]
	str	xzr, [sp, #1136]
	str	xzr, [sp, #1128]
	str	xzr, [sp, #1168]
	str	xzr, [sp, #1160]
	str	xzr, [sp, #1152]
	str	xzr, [sp, #1192]
	str	xzr, [sp, #1184]
	str	xzr, [sp, #1176]
	str	xzr, [sp, #1216]
	str	xzr, [sp, #1208]
	str	xzr, [sp, #1200]
	str	xzr, [sp, #1240]
	str	xzr, [sp, #1232]
	str	xzr, [sp, #1224]
	str	xzr, [sp, #1264]
	str	xzr, [sp, #1256]
	str	xzr, [sp, #1248]
	str	xzr, [sp, #1288]
	str	xzr, [sp, #1280]
	str	xzr, [sp, #1272]
	str	xzr, [sp, #1312]
	str	xzr, [sp, #1304]
	str	xzr, [sp, #1296]
	str	xzr, [sp, #1336]
	str	xzr, [sp, #1328]
	str	xzr, [sp, #1320]
	str	xzr, [sp, #1360]
	str	xzr, [sp, #1352]
	str	xzr, [sp, #1344]
	str	xzr, [sp, #1384]
	str	xzr, [sp, #1376]
	str	xzr, [sp, #1368]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1400]
	str	xzr, [sp, #1392]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1448]
	str	xzr, [sp, #1440]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1504]
	str	xzr, [sp, #1496]
	str	xzr, [sp, #1488]
	str	xzr, [sp, #1528]
	str	xzr, [sp, #1520]
	str	xzr, [sp, #1512]
	str	xzr, [sp, #1552]
	str	xzr, [sp, #1544]
	str	xzr, [sp, #1536]
	str	xzr, [sp, #1576]
	str	xzr, [sp, #1568]
	str	xzr, [sp, #1560]
	str	xzr, [sp, #1600]
	str	xzr, [sp, #1592]
	str	xzr, [sp, #1584]
	str	xzr, [sp, #1624]
	str	xzr, [sp, #1616]
	str	xzr, [sp, #1608]
	str	xzr, [sp, #1648]
	str	xzr, [sp, #1640]
	str	xzr, [sp, #1632]
	str	xzr, [sp, #1672]
	str	xzr, [sp, #1664]
	str	xzr, [sp, #1656]
	str	xzr, [sp, #1696]
	str	xzr, [sp, #1688]
	str	xzr, [sp, #1680]
	str	xzr, [sp, #1720]
	str	xzr, [sp, #1712]
	str	xzr, [sp, #1704]
	str	xzr, [sp, #1744]
	str	xzr, [sp, #1736]
	str	xzr, [sp, #1728]
	str	xzr, [sp, #1768]
	str	xzr, [sp, #1760]
	str	xzr, [sp, #1752]
	str	xzr, [sp, #1792]
	str	xzr, [sp, #1784]
	str	xzr, [sp, #1776]
	str	xzr, [sp, #1816]
	str	xzr, [sp, #1808]
	str	xzr, [sp, #1800]
	str	xzr, [sp, #1840]
	str	xzr, [sp, #1832]
	str	xzr, [sp, #1824]
	str	xzr, [sp, #1864]
	str	xzr, [sp, #1856]
	str	xzr, [sp, #1848]
	str	xzr, [sp, #1888]
	str	xzr, [sp, #1880]
	str	xzr, [sp, #1872]
	str	xzr, [sp, #1912]
	str	xzr, [sp, #1904]
	str	xzr, [sp, #1896]
	str	xzr, [sp, #1936]
	str	xzr, [sp, #1928]
	str	xzr, [sp, #1920]
	str	xzr, [sp, #1960]
	str	xzr, [sp, #1952]
	str	xzr, [sp, #1944]
	str	xzr, [sp, #1984]
	str	xzr, [sp, #1976]
	str	xzr, [sp, #1968]
	str	xzr, [sp, #2008]
	str	xzr, [sp, #2000]
	str	xzr, [sp, #1992]
	str	xzr, [sp, #2032]
	str	xzr, [sp, #2024]
	str	xzr, [sp, #2016]
	str	xzr, [sp, #2056]
	str	xzr, [sp, #2048]
	str	xzr, [sp, #2040]
	str	xzr, [sp, #2080]
	str	xzr, [sp, #2072]
	str	xzr, [sp, #2064]
	cbz	x25, .LBB3_4
	lsl	x27, x25, #3
	ldp	x28, x25, [x24]
	ldr	x24, [x24, #16]
	add	x29, sp, #2088
.LBB3_2:
	ldr	x26, [x22], #8
	add	x2, sp, #40
	mov	x0, x21
	mov	x1, x26
	bl	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf
	cmp	x0, #1
	b.ne	.LBB3_5
	ldr	x0, [sp, #16]
	mov	x2, x1
	add	x1, sp, #40
	add	x3, sp, #552
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of
	ldp	x3, x4, [sp, #24]
	mov	x2, x0
	add	x0, x29, #8
	add	x1, sp, #552
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row
	ldp	x19, x20, [x28]
	add	x0, sp, #2120
	ldr	x23, [x28, #16]
	add	x2, x29, #8
	mov	x1, x25
	str	x26, [sp, #2088]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #2120]
	ldr	x9, [sp, #2128]
	add	x0, sp, #2120
	ldr	x10, [sp, #2136]
	mov	x1, x25
	mov	x2, x24
	eor	x8, x8, x19
	eor	x9, x9, x20
	stp	x8, x9, [x28]
	eor	x8, x10, x23
	str	x8, [x28, #16]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #2120]
	ldr	x9, [sp, #2128]
	subs	x27, x27, #8
	ldr	x10, [sp, #2136]
	stp	x8, x9, [x25]
	str	x10, [x25, #16]
	b.ne	.LBB3_2
.LBB3_4:
	mov	w0, #1
	b	.LBB3_6
.LBB3_5:
	mov	w0, wzr
.LBB3_6:
	add	sp, sp, #2144
	.cfi_def_cfa_offset 96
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
.Lfunc_end3:
	.size	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_, .Lfunc_end3-_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_:
.Lfunc_begin4:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #2400
	.cfi_def_cfa_offset 2496
	ldr	xzr, [sp]
	mov	x24, x2
	mov	x22, x1
	str	x0, [sp, #8]
	add	x0, sp, #40
	mov	w1, wzr
	mov	w2, #512
	mov	x25, x6
	stp	x4, x5, [sp, #16]
	str	x3, [sp, #32]
	bl	memset
	ldp	x27, x26, [x25]
	add	x9, sp, #2112
	ldr	x25, [x25, #16]
	lsl	x8, x24, #3
	add	x29, x9, #8
	mov	w19, #8
	str	xzr, [sp, #560]
	str	xzr, [sp, #552]
	str	xzr, [sp, #568]
	str	xzr, [sp, #576]
	str	xzr, [sp, #584]
	str	xzr, [sp, #592]
	str	xzr, [sp, #600]
	str	xzr, [sp, #608]
	str	xzr, [sp, #616]
	str	xzr, [sp, #624]
	str	xzr, [sp, #632]
	str	xzr, [sp, #640]
	str	xzr, [sp, #648]
	str	xzr, [sp, #656]
	str	xzr, [sp, #664]
	str	xzr, [sp, #672]
	str	xzr, [sp, #680]
	str	xzr, [sp, #688]
	str	xzr, [sp, #704]
	str	xzr, [sp, #696]
	str	xzr, [sp, #736]
	str	xzr, [sp, #728]
	str	xzr, [sp, #712]
	str	xzr, [sp, #720]
	str	xzr, [sp, #752]
	str	xzr, [sp, #744]
	str	xzr, [sp, #784]
	str	xzr, [sp, #776]
	str	xzr, [sp, #760]
	str	xzr, [sp, #768]
	str	xzr, [sp, #800]
	str	xzr, [sp, #792]
	str	xzr, [sp, #808]
	str	xzr, [sp, #816]
	str	xzr, [sp, #824]
	str	xzr, [sp, #832]
	str	xzr, [sp, #848]
	str	xzr, [sp, #840]
	str	xzr, [sp, #880]
	str	xzr, [sp, #872]
	str	xzr, [sp, #856]
	str	xzr, [sp, #864]
	str	xzr, [sp, #896]
	str	xzr, [sp, #888]
	str	xzr, [sp, #928]
	str	xzr, [sp, #920]
	str	xzr, [sp, #904]
	str	xzr, [sp, #912]
	str	xzr, [sp, #944]
	str	xzr, [sp, #936]
	str	xzr, [sp, #976]
	str	xzr, [sp, #968]
	str	xzr, [sp, #952]
	str	xzr, [sp, #960]
	str	xzr, [sp, #992]
	str	xzr, [sp, #984]
	str	xzr, [sp, #1024]
	str	xzr, [sp, #1016]
	str	xzr, [sp, #1000]
	str	xzr, [sp, #1008]
	str	xzr, [sp, #1040]
	str	xzr, [sp, #1032]
	str	xzr, [sp, #1072]
	str	xzr, [sp, #1064]
	str	xzr, [sp, #1048]
	str	xzr, [sp, #1056]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1088]
	str	xzr, [sp, #1080]
	str	xzr, [sp, #1120]
	str	xzr, [sp, #1112]
	str	xzr, [sp, #1104]
	str	xzr, [sp, #1144]
	str	xzr, [sp, #1136]
	str	xzr, [sp, #1128]
	str	xzr, [sp, #1168]
	str	xzr, [sp, #1160]
	str	xzr, [sp, #1152]
	str	xzr, [sp, #1192]
	str	xzr, [sp, #1184]
	str	xzr, [sp, #1176]
	str	xzr, [sp, #1216]
	str	xzr, [sp, #1208]
	str	xzr, [sp, #1200]
	str	xzr, [sp, #1240]
	str	xzr, [sp, #1232]
	str	xzr, [sp, #1224]
	str	xzr, [sp, #1264]
	str	xzr, [sp, #1256]
	str	xzr, [sp, #1248]
	str	xzr, [sp, #1288]
	str	xzr, [sp, #1280]
	str	xzr, [sp, #1272]
	str	xzr, [sp, #1312]
	str	xzr, [sp, #1304]
	str	xzr, [sp, #1296]
	str	xzr, [sp, #1336]
	str	xzr, [sp, #1328]
	str	xzr, [sp, #1320]
	str	xzr, [sp, #1360]
	str	xzr, [sp, #1352]
	str	xzr, [sp, #1344]
	str	xzr, [sp, #1384]
	str	xzr, [sp, #1376]
	str	xzr, [sp, #1368]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1400]
	str	xzr, [sp, #1392]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1448]
	str	xzr, [sp, #1440]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1504]
	str	xzr, [sp, #1496]
	str	xzr, [sp, #1488]
	str	xzr, [sp, #1528]
	str	xzr, [sp, #1520]
	str	xzr, [sp, #1512]
	str	xzr, [sp, #1552]
	str	xzr, [sp, #1544]
	str	xzr, [sp, #1536]
	str	xzr, [sp, #1576]
	str	xzr, [sp, #1568]
	str	xzr, [sp, #1560]
	str	xzr, [sp, #1600]
	str	xzr, [sp, #1592]
	str	xzr, [sp, #1584]
	str	xzr, [sp, #1624]
	str	xzr, [sp, #1616]
	str	xzr, [sp, #1608]
	str	xzr, [sp, #1648]
	str	xzr, [sp, #1640]
	str	xzr, [sp, #1632]
	str	xzr, [sp, #1672]
	str	xzr, [sp, #1664]
	str	xzr, [sp, #1656]
	str	xzr, [sp, #1696]
	str	xzr, [sp, #1688]
	str	xzr, [sp, #1680]
	str	xzr, [sp, #1720]
	str	xzr, [sp, #1712]
	str	xzr, [sp, #1704]
	str	xzr, [sp, #1744]
	str	xzr, [sp, #1736]
	str	xzr, [sp, #1728]
	str	xzr, [sp, #1768]
	str	xzr, [sp, #1760]
	str	xzr, [sp, #1752]
	str	xzr, [sp, #1792]
	str	xzr, [sp, #1784]
	str	xzr, [sp, #1776]
	str	xzr, [sp, #1816]
	str	xzr, [sp, #1808]
	str	xzr, [sp, #1800]
	str	xzr, [sp, #1840]
	str	xzr, [sp, #1832]
	str	xzr, [sp, #1824]
	str	xzr, [sp, #1864]
	str	xzr, [sp, #1856]
	str	xzr, [sp, #1848]
	str	xzr, [sp, #1888]
	str	xzr, [sp, #1880]
	str	xzr, [sp, #1872]
	str	xzr, [sp, #1912]
	str	xzr, [sp, #1904]
	str	xzr, [sp, #1896]
	str	xzr, [sp, #1936]
	str	xzr, [sp, #1928]
	str	xzr, [sp, #1920]
	str	xzr, [sp, #1960]
	str	xzr, [sp, #1952]
	str	xzr, [sp, #1944]
	str	xzr, [sp, #1984]
	str	xzr, [sp, #1976]
	str	xzr, [sp, #1968]
	str	xzr, [sp, #2008]
	str	xzr, [sp, #2000]
	str	xzr, [sp, #1992]
	str	xzr, [sp, #2032]
	str	xzr, [sp, #2024]
	str	xzr, [sp, #2016]
	str	xzr, [sp, #2056]
	str	xzr, [sp, #2048]
	str	xzr, [sp, #2040]
	str	xzr, [sp, #2080]
	str	xzr, [sp, #2072]
	str	xzr, [sp, #2064]
.LBB4_1:
	mov	x20, x8
	cbz	x8, .LBB4_7
	ldr	x24, [x22], #8
	ldr	x0, [sp, #32]
	add	x2, sp, #40
	mov	x1, x24
	bl	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf
	cmp	x0, #1
	b.ne	.LBB4_7
	ldr	x0, [sp, #8]
	mov	x2, x1
	add	x1, sp, #40
	add	x3, sp, #552
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of
	ldp	x3, x4, [sp, #16]
	mov	x2, x0
	add	x0, sp, #2088
	add	x1, sp, #552
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row
	ldr	x8, [x27]
	add	x9, x27, #8
	ldr	x28, [sp, #2088]
	ldr	x21, [sp, #2096]
	ldr	x23, [sp, #2104]
	add	x0, sp, #2112
	cmp	x8, #32
	mov	x3, x24
	csel	x1, x9, x19, lo
	csel	x2, x8, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table
	ldr	x8, [sp, #2112]
	add	x0, sp, #2368
	mov	x1, x26
	mov	x2, x25
	cmp	x8, #32
	csel	x3, x29, x19, lo
	csel	x4, x8, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval
	ldr	x8, [sp, #2368]
	cbz	x8, .LBB4_7
	ldr	x8, [sp, #2376]
	cmp	x28, x8
	b.ne	.LBB4_7
	ldr	x8, [sp, #2384]
	cmp	x21, x8
	b.ne	.LBB4_7
	ldr	x8, [sp, #2392]
	cmp	x23, x8
	sub	x8, x20, #8
	b.eq	.LBB4_1
.LBB4_7:
	cmp	x20, #0
	cset	w0, eq
	add	sp, sp, #2400
	.cfi_def_cfa_offset 96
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
	.size	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_, .Lfunc_end4-_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_:
.Lfunc_begin5:
	.cfi_startproc
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	stp	x30, x23, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w30, -48
	cmp	x4, x1
	mov	x19, x0
	mov	w8, #1
	csel	x22, x4, x1, lo
	stp	xzr, xzr, [sp, #16]
	str	x8, [sp, #8]
	cbz	x22, .LBB5_3
	mov	x20, x3
	mov	x21, x2
	mov	x23, xzr
.LBB5_2:
	ldp	x8, x9, [sp, #8]
	lsr	x10, x21, x23
	ldr	x11, [sp, #24]
	add	x0, sp, #8
	add	x1, sp, #32
	add	x2, sp, #72
	stp	x23, x20, [sp, #56]
	add	x23, x23, #1
	stp	x8, x9, [sp, #32]
	ldp	x12, x9, [x20]
	and	x8, x10, #0x1
	ldr	x10, [x20, #16]
	str	x11, [sp, #48]
	eor	x8, x12, x8
	str	x10, [sp, #88]
	eor	x8, x8, #0x1
	stp	x8, x9, [sp, #72]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	cmp	x22, x23
	add	x20, x20, #24
	b.ne	.LBB5_2
.LBB5_3:
	ldp	x8, x9, [sp, #8]
	ldr	x10, [sp, #24]
	ldp	x22, x21, [sp, #112]
	str	x10, [x19, #16]
	ldp	x30, x23, [sp, #96]
	stp	x8, x9, [x19]
	ldp	x20, x19, [sp, #128]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w30
	ret
.Lfunc_end5:
	.size	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_, .Lfunc_end5-_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_:
.Lfunc_begin6:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #1632
	.cfi_def_cfa_offset 1728
	.cfi_remember_state
	ldr	xzr, [sp]
	mov	x19, x0
	stp	xzr, xzr, [sp, #24]
	stp	xzr, xzr, [sp, #40]
	stp	xzr, xzr, [sp, #56]
	stp	xzr, xzr, [sp, #72]
	stp	xzr, xzr, [sp, #88]
	stp	xzr, xzr, [sp, #104]
	stp	xzr, xzr, [sp, #120]
	stp	xzr, xzr, [sp, #136]
	stp	xzr, xzr, [sp, #152]
	stp	xzr, xzr, [sp, #168]
	stp	xzr, xzr, [sp, #184]
	stp	xzr, xzr, [sp, #200]
	stp	xzr, xzr, [sp, #216]
	stp	xzr, xzr, [sp, #232]
	stp	xzr, xzr, [sp, #248]
	stp	xzr, xzr, [sp, #264]
	stp	xzr, xzr, [sp, #280]
	stp	xzr, xzr, [sp, #296]
	stp	xzr, xzr, [sp, #312]
	stp	xzr, xzr, [sp, #344]
	stp	xzr, xzr, [sp, #328]
	stp	xzr, xzr, [sp, #360]
	stp	xzr, xzr, [sp, #392]
	stp	xzr, xzr, [sp, #376]
	stp	xzr, xzr, [sp, #408]
	stp	xzr, xzr, [sp, #424]
	stp	xzr, xzr, [sp, #440]
	stp	xzr, xzr, [sp, #456]
	stp	xzr, xzr, [sp, #488]
	stp	xzr, xzr, [sp, #472]
	stp	xzr, xzr, [sp, #504]
	str	xzr, [sp, #544]
	str	xzr, [sp, #536]
	str	xzr, [sp, #520]
	str	xzr, [sp, #528]
	str	xzr, [sp, #568]
	str	xzr, [sp, #560]
	str	xzr, [sp, #552]
	str	xzr, [sp, #592]
	str	xzr, [sp, #584]
	str	xzr, [sp, #576]
	str	xzr, [sp, #616]
	str	xzr, [sp, #608]
	str	xzr, [sp, #600]
	str	xzr, [sp, #640]
	str	xzr, [sp, #632]
	str	xzr, [sp, #624]
	str	xzr, [sp, #664]
	str	xzr, [sp, #656]
	str	xzr, [sp, #648]
	str	xzr, [sp, #688]
	str	xzr, [sp, #680]
	str	xzr, [sp, #672]
	str	xzr, [sp, #712]
	str	xzr, [sp, #704]
	str	xzr, [sp, #696]
	str	xzr, [sp, #736]
	str	xzr, [sp, #728]
	str	xzr, [sp, #720]
	str	xzr, [sp, #760]
	str	xzr, [sp, #752]
	str	xzr, [sp, #744]
	str	xzr, [sp, #784]
	str	xzr, [sp, #776]
	str	xzr, [sp, #768]
	str	xzr, [sp, #808]
	str	xzr, [sp, #800]
	str	xzr, [sp, #792]
	str	xzr, [sp, #832]
	str	xzr, [sp, #824]
	str	xzr, [sp, #816]
	str	xzr, [sp, #856]
	str	xzr, [sp, #848]
	str	xzr, [sp, #840]
	str	xzr, [sp, #880]
	str	xzr, [sp, #872]
	str	xzr, [sp, #864]
	str	xzr, [sp, #904]
	str	xzr, [sp, #896]
	str	xzr, [sp, #888]
	str	xzr, [sp, #928]
	str	xzr, [sp, #920]
	str	xzr, [sp, #912]
	str	xzr, [sp, #952]
	str	xzr, [sp, #944]
	str	xzr, [sp, #936]
	str	xzr, [sp, #976]
	str	xzr, [sp, #968]
	str	xzr, [sp, #960]
	str	xzr, [sp, #1000]
	str	xzr, [sp, #992]
	str	xzr, [sp, #984]
	str	xzr, [sp, #1024]
	str	xzr, [sp, #1016]
	str	xzr, [sp, #1008]
	str	xzr, [sp, #1048]
	str	xzr, [sp, #1040]
	str	xzr, [sp, #1032]
	str	xzr, [sp, #1072]
	str	xzr, [sp, #1064]
	str	xzr, [sp, #1056]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1088]
	str	xzr, [sp, #1080]
	str	xzr, [sp, #1120]
	str	xzr, [sp, #1112]
	str	xzr, [sp, #1104]
	str	xzr, [sp, #1144]
	str	xzr, [sp, #1136]
	str	xzr, [sp, #1128]
	str	xzr, [sp, #1168]
	str	xzr, [sp, #1160]
	str	xzr, [sp, #1152]
	str	xzr, [sp, #1192]
	str	xzr, [sp, #1184]
	str	xzr, [sp, #1176]
	str	xzr, [sp, #1216]
	str	xzr, [sp, #1208]
	str	xzr, [sp, #1200]
	str	xzr, [sp, #1240]
	str	xzr, [sp, #1232]
	str	xzr, [sp, #1224]
	str	xzr, [sp, #1264]
	str	xzr, [sp, #1256]
	str	xzr, [sp, #1248]
	str	xzr, [sp, #1288]
	str	xzr, [sp, #1280]
	str	xzr, [sp, #1272]
	str	xzr, [sp, #1312]
	str	xzr, [sp, #1304]
	str	xzr, [sp, #1296]
	str	xzr, [sp, #1336]
	str	xzr, [sp, #1328]
	str	xzr, [sp, #1320]
	str	xzr, [sp, #1360]
	str	xzr, [sp, #1352]
	str	xzr, [sp, #1344]
	str	xzr, [sp, #1384]
	str	xzr, [sp, #1376]
	str	xzr, [sp, #1368]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1400]
	str	xzr, [sp, #1392]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1448]
	str	xzr, [sp, #1440]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1504]
	str	xzr, [sp, #1496]
	str	xzr, [sp, #1488]
	str	xzr, [sp, #1528]
	str	xzr, [sp, #1520]
	str	xzr, [sp, #1512]
	str	xzr, [sp, #1552]
	str	xzr, [sp, #1544]
	str	xzr, [sp, #1536]
	strb	wzr, [sp, #1580]
	strb	wzr, [sp, #1576]
	strb	wzr, [sp, #1572]
	strb	wzr, [sp, #1568]
	strb	wzr, [sp, #1564]
	cbz	x1, .LBB6_22
	mov	x22, x5
	mov	x23, x3
	mov	x21, x2
	cbz	x5, .LBB6_20
	add	x8, sp, #24
	mov	x20, x4
	mov	x24, x1
	mov	x25, xzr
	add	x26, x8, #24
	add	x27, x8, #48
	add	x9, x8, #72
	add	x8, x8, #96
	add	x29, sp, #24
	mov	w28, #1
	stp	x8, x9, [sp, #8]
	b	.LBB6_5
.LBB6_3:
	add	x9, sp, #1580
	add	x8, sp, #24
.LBB6_4:
	strb	w28, [x9]
	ldp	x10, x9, [x19]
	add	x25, x25, #1
	ldr	x11, [x19, #16]
	add	x21, x21, #24
	cmp	x24, x25
	stp	x10, x9, [x8]
	str	x11, [x8, #16]
	b.eq	.LBB6_22
.LBB6_5:
	cmp	x25, x23
	b.hs	.LBB6_7
	ldp	x8, x9, [x21]
	ldr	x10, [x21, #16]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	ldrb	w8, [sp, #1580]
	tbz	w8, #0, .LBB6_3
	b	.LBB6_8
.LBB6_7:
	stp	xzr, xzr, [x19, #8]
	str	xzr, [x19]
	ldrb	w8, [sp, #1580]
	tbz	w8, #0, .LBB6_3
.LBB6_8:
	ldp	x8, x9, [x20]
	add	x0, sp, #1584
	ldr	x10, [x20, #16]
	add	x1, sp, #24
	add	x2, sp, #1608
	strb	wzr, [sp, #1580]
	eor	x8, x8, #0x1
	str	x9, [sp, #1616]
	str	x8, [sp, #1608]
	str	x10, [sp, #1624]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #1608
	mov	x1, x19
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1584]
	cmp	x22, #1
	ldr	x10, [sp, #1592]
	ldr	x11, [sp, #1616]
	ldr	x12, [sp, #1600]
	ldr	x13, [sp, #1624]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x19]
	eor	x8, x13, x12
	str	x8, [x19, #16]
	b.eq	.LBB6_23
	ldrb	w8, [sp, #1576]
	cbz	w8, .LBB6_17
	ldp	x8, x9, [x20, #24]
	add	x0, sp, #1584
	ldr	x10, [x20, #40]
	add	x1, x29, #24
	add	x2, sp, #1608
	strb	wzr, [sp, #1576]
	eor	x8, x8, #0x1
	str	x9, [sp, #1616]
	str	x8, [sp, #1608]
	str	x10, [sp, #1624]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #1608
	add	x2, x20, #24
	mov	x1, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1584]
	cmp	x22, #2
	ldr	x10, [sp, #1592]
	ldr	x11, [sp, #1616]
	ldr	x12, [sp, #1600]
	ldr	x13, [sp, #1624]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x19]
	eor	x8, x13, x12
	str	x8, [x19, #16]
	b.eq	.LBB6_23
	ldrb	w8, [sp, #1572]
	cbz	w8, .LBB6_18
	ldp	x8, x9, [x20, #48]
	add	x0, sp, #1584
	ldr	x10, [x20, #64]
	add	x1, x29, #48
	add	x2, sp, #1608
	strb	wzr, [sp, #1572]
	eor	x8, x8, #0x1
	str	x9, [sp, #1616]
	str	x8, [sp, #1608]
	str	x10, [sp, #1624]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #1608
	add	x2, x20, #48
	mov	x1, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1584]
	cmp	x22, #3
	ldr	x10, [sp, #1592]
	ldr	x11, [sp, #1616]
	ldr	x12, [sp, #1600]
	ldr	x13, [sp, #1624]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x19]
	eor	x8, x13, x12
	str	x8, [x19, #16]
	b.eq	.LBB6_23
	ldrb	w8, [sp, #1568]
	cbz	w8, .LBB6_19
	ldp	x8, x9, [x20, #72]
	add	x0, sp, #1584
	ldr	x10, [x20, #88]
	add	x1, x29, #72
	add	x2, sp, #1608
	strb	wzr, [sp, #1568]
	eor	x8, x8, #0x1
	str	x9, [sp, #1616]
	str	x8, [sp, #1608]
	str	x10, [sp, #1624]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #1608
	add	x2, x20, #72
	mov	x1, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1584]
	cmp	x22, #4
	ldr	x10, [sp, #1592]
	ldr	x11, [sp, #1616]
	ldr	x12, [sp, #1600]
	ldr	x13, [sp, #1624]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x19]
	eor	x8, x13, x12
	str	x8, [x19, #16]
	b.eq	.LBB6_23
	ldrb	w8, [sp, #1564]
	cbnz	w8, .LBB6_24
	ldr	x8, [sp, #8]
	add	x9, sp, #1564
	b	.LBB6_4
.LBB6_17:
	add	x9, sp, #1576
	mov	x8, x26
	b	.LBB6_4
.LBB6_18:
	add	x9, sp, #1572
	mov	x8, x27
	b	.LBB6_4
.LBB6_19:
	ldr	x8, [sp, #16]
	add	x9, sp, #1568
	b	.LBB6_4
.LBB6_20:
	cbz	x23, .LBB6_22
	ldp	x8, x9, [x21]
	ldr	x10, [x21, #16]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	b	.LBB6_23
.LBB6_22:
	stp	xzr, xzr, [x19, #8]
	str	xzr, [x19]
.LBB6_23:
	add	sp, sp, #1632
	.cfi_def_cfa_offset 96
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
.LBB6_24:
	.cfi_restore_state
	ldp	x8, x9, [x20, #96]!
	ldr	x10, [x20, #16]
	add	x0, sp, #1584
	add	x2, sp, #1608
	strb	wzr, [sp, #1564]
	eor	x8, x8, #0x1
	str	x9, [sp, #1616]
	str	x8, [sp, #1608]
	add	x8, sp, #24
	add	x1, x8, #96
	str	x10, [sp, #1624]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #1608
	mov	x1, x19
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1584]
	ldr	x10, [sp, #1592]
	ldr	x11, [sp, #1616]
	ldr	x12, [sp, #1600]
	ldr	x13, [sp, #1624]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x19]
	eor	x8, x13, x12
	str	x8, [x19, #16]
	b	.LBB6_23
.Lfunc_end6:
	.size	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_, .Lfunc_end6-_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_:
.Lfunc_begin7:
	.cfi_startproc
	sub	sp, sp, #224
	.cfi_def_cfa_offset 224
	stp	x30, x19, [sp, #208]
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	ldp	x8, x9, [x1]
	mov	x19, x0
	add	x0, sp, #8
	stp	xzr, xzr, [sp, #192]
	stp	xzr, xzr, [sp, #176]
	stp	x8, x9, [sp, #8]
	ldp	x10, x8, [x1, #16]
	stp	xzr, xzr, [sp, #160]
	stp	xzr, xzr, [sp, #144]
	stp	x10, x8, [sp, #24]
	ldp	x9, x8, [x1, #32]
	stp	xzr, xzr, [sp, #88]
	stp	xzr, xzr, [sp, #104]
	stp	x9, x8, [sp, #40]
	ldp	x8, x9, [x1, #48]
	stp	xzr, xzr, [sp, #120]
	stp	x8, x9, [sp, #56]
	mov	w8, #1
	stp	x8, xzr, [sp, #72]
	mov	x8, #-9223372036854775808
	str	x8, [sp, #136]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	ldp	x8, x9, [sp, #8]
	stp	x8, x9, [x19]
	ldp	x8, x10, [sp, #24]
	stp	x8, x10, [x19, #16]
	ldp	x30, x19, [sp, #208]
	add	sp, sp, #224
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end7:
	.size	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_, .Lfunc_end7-_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_:
.Lfunc_begin8:
	.cfi_startproc
	sub	sp, sp, #352
	.cfi_def_cfa_offset 352
	stp	x29, x30, [sp, #256]
	stp	x28, x27, [sp, #272]
	stp	x26, x25, [sp, #288]
	stp	x24, x23, [sp, #304]
	stp	x22, x21, [sp, #320]
	stp	x20, x19, [sp, #336]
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
	mov	x29, x2
	mov	x21, x1
	mov	x20, x0
	add	x0, sp, #56
	mov	w1, wzr
	mov	w2, #200
	mov	x22, x4
	mov	x23, x3
	bl	memset
	mov	w8, #57826
	and	x9, x29, #0xffff
	ldr	x27, [x23, #8]
	movk	w8, #481, lsl #16
	cmp	x29, #135
	umull	x8, w9, w8
	lsr	x9, x8, #32
	ldp	x8, x24, [x23, #32]
	add	x25, x9, x9, lsl #4
	b.hi	.LBB8_2
	lsl	x26, x8, #3
	ldr	x23, [x23]
	umulh	x8, x22, x26
	mul	x28, x22, x26
	cmp	xzr, x8
	cset	w8, ne
	sub	x10, x27, x28
	sub	x9, x10, x26
	cmp	x27, x28
	csinc	w8, w8, wzr, hs
	tbnz	w8, #0, .LBB8_148
	b	.LBB8_8
.LBB8_2:
	lsl	x26, x8, #3
	ldr	x23, [x23]
	and	w19, w29, #0xffff
	umulh	x9, x22, x26
	mul	x28, x22, x26
	cmp	xzr, x9
	cset	w11, ne
	subs	x10, x27, x28
	str	w11, [sp, #36]
	cset	w9, hs
	str	x10, [sp, #40]
	subs	x10, x10, x26
	bic	w9, w9, w11
	str	x10, [sp, #48]
	tbz	w9, #0, .LBB8_4
	b.hs	.LBB8_78
.LBB8_4:
	add	x0, sp, #56
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	sub	w8, w19, #136
	cmp	w8, #136
	b.lo	.LBB8_7
	add	x0, sp, #56
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	sub	w8, w19, #272
	cmp	w8, #136
	b.lo	.LBB8_7
	add	x0, sp, #56
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
.LBB8_7:
	ldp	x10, x9, [sp, #40]
	ldr	w8, [sp, #36]
	cmp	x27, x28
	csinc	w8, w8, wzr, hs
	tbnz	w8, #0, .LBB8_148
.LBB8_8:
	cmp	x10, x26
	b.lo	.LBB8_148
	cmp	x25, x24
	add	x8, x23, x9
	ccmp	x25, x21, #2, hs
	b.hs	.LBB8_12
	sub	x9, x25, x24
	lsl	x9, x9, #3
	cmp	x26, x9
	b.ls	.LBB8_12
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_13
.LBB8_12:
	mov	x9, xzr
.LBB8_13:
	ldr	x11, [sp, #56]
	add	x12, x25, #1
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #56]
	b.hs	.LBB8_16
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_16
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_17
.LBB8_16:
	mov	x9, xzr
.LBB8_17:
	ldr	x11, [sp, #64]
	add	x12, x25, #2
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #64]
	b.hs	.LBB8_20
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_20
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_21
.LBB8_20:
	mov	x9, xzr
.LBB8_21:
	ldr	x11, [sp, #72]
	add	x12, x25, #3
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #72]
	b.hs	.LBB8_24
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_24
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_25
.LBB8_24:
	mov	x9, xzr
.LBB8_25:
	ldr	x11, [sp, #80]
	add	x12, x25, #4
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #80]
	b.hs	.LBB8_28
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_28
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_29
.LBB8_28:
	mov	x9, xzr
.LBB8_29:
	ldr	x11, [sp, #88]
	add	x12, x25, #5
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #88]
	b.hs	.LBB8_32
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_32
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_33
.LBB8_32:
	mov	x9, xzr
.LBB8_33:
	ldr	x11, [sp, #96]
	add	x12, x25, #6
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #96]
	b.hs	.LBB8_36
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_36
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_37
.LBB8_36:
	mov	x9, xzr
.LBB8_37:
	ldr	x11, [sp, #104]
	add	x12, x25, #7
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #104]
	b.hs	.LBB8_40
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_40
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_41
.LBB8_40:
	mov	x9, xzr
.LBB8_41:
	ldr	x11, [sp, #112]
	add	x12, x25, #8
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #112]
	b.hs	.LBB8_44
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_44
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_45
.LBB8_44:
	mov	x9, xzr
.LBB8_45:
	ldr	x11, [sp, #120]
	add	x12, x25, #9
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #120]
	b.hs	.LBB8_48
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_48
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_49
.LBB8_48:
	mov	x9, xzr
.LBB8_49:
	ldr	x11, [sp, #128]
	add	x12, x25, #10
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #128]
	b.hs	.LBB8_52
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_52
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_53
.LBB8_52:
	mov	x9, xzr
.LBB8_53:
	ldr	x11, [sp, #136]
	add	x12, x25, #11
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #136]
	b.hs	.LBB8_56
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_56
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_57
.LBB8_56:
	mov	x9, xzr
.LBB8_57:
	ldr	x11, [sp, #144]
	add	x12, x25, #12
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #144]
	b.hs	.LBB8_60
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_60
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_61
.LBB8_60:
	mov	x9, xzr
.LBB8_61:
	ldr	x11, [sp, #152]
	add	x12, x25, #13
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #152]
	b.hs	.LBB8_64
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_64
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_65
.LBB8_64:
	mov	x9, xzr
.LBB8_65:
	ldr	x11, [sp, #160]
	add	x12, x25, #14
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #160]
	b.hs	.LBB8_68
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_68
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_69
.LBB8_68:
	mov	x9, xzr
.LBB8_69:
	ldr	x11, [sp, #168]
	add	x12, x25, #15
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #168]
	b.hs	.LBB8_72
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_72
	add	x9, x8, x9
	ldrb	w10, [x9, #1]
	ldrb	w11, [x9]
	ldrb	w12, [x9, #3]
	ldrb	w13, [x9, #2]
	ldrb	w14, [x9, #5]
	ldrb	w15, [x9, #4]!
	ldrb	w16, [x9, #2]
	lsl	x13, x13, #16
	ldrb	w9, [x9, #3]
	orr	x10, x11, x10, lsl #8
	lsl	w16, w16, #16
	orr	x11, x13, x12, lsl #24
	orr	w12, w15, w14, lsl #8
	orr	w9, w16, w9, lsl #24
	orr	x10, x11, x10
	orr	w9, w9, w12
	orr	x9, x10, x9, lsl #32
	b	.LBB8_73
.LBB8_72:
	mov	x9, xzr
.LBB8_73:
	ldr	x11, [sp, #176]
	add	x12, x25, #16
	subs	x10, x12, x24
	eor	x9, x11, x9
	ccmp	x12, x21, #2, hs
	str	x9, [sp, #176]
	b.hs	.LBB8_76
	lsl	x9, x10, #3
	cmp	x26, x9
	b.ls	.LBB8_76
	add	x8, x8, x9
	ldrb	w9, [x8, #1]
	ldrb	w10, [x8]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x10, x9, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_77
.LBB8_76:
	mov	x8, xzr
.LBB8_77:
	ldr	x9, [sp, #184]
	eor	x8, x9, x8
	str	x8, [sp, #184]
	b	.LBB8_148
.LBB8_78:
	mvn	x9, x22
	mov	x10, x23
	lsl	x22, x25, #3
	mul	x8, x9, x8
	lsl	x9, x24, #3
	stp	x29, x20, [sp, #16]
	mov	x23, xzr
	mov	w20, #16
	str	x10, [sp, #8]
	neg	x29, x9
	add	x8, x27, x8, lsl #3
	sub	x8, x8, x9
	add	x8, x8, x10
	add	x19, x8, #64
	b	.LBB8_81
.LBB8_79:
	mov	x8, xzr
.LBB8_80:
	ldr	x9, [sp, #184]
	add	x0, sp, #56
	eor	x8, x9, x8
	str	x8, [sp, #184]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	add	x23, x23, #136
	add	x20, x20, #17
	cmp	x22, x23
	b.eq	.LBB8_147
.LBB8_81:
	sub	x8, x20, #16
	cmp	x8, x24
	ccmp	x8, x21, #2, hs
	b.hs	.LBB8_84
	add	x8, x29, x23
	cmp	x26, x8
	b.ls	.LBB8_84
	add	x8, x19, x23
	ldrb	w9, [x8, #-64]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_85
.LBB8_84:
	mov	x8, xzr
.LBB8_85:
	ldr	x9, [sp, #56]
	sub	x10, x20, #15
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #56]
	b.hs	.LBB8_88
	add	x8, x29, x23
	add	x8, x8, #8
	cmp	x26, x8
	b.ls	.LBB8_88
	add	x8, x19, x23
	ldrb	w9, [x8, #-56]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_89
.LBB8_88:
	mov	x8, xzr
.LBB8_89:
	ldr	x9, [sp, #64]
	sub	x10, x20, #14
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #64]
	b.hs	.LBB8_92
	add	x8, x29, x23
	add	x8, x8, #16
	cmp	x26, x8
	b.ls	.LBB8_92
	add	x8, x19, x23
	ldrb	w9, [x8, #-48]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_93
.LBB8_92:
	mov	x8, xzr
.LBB8_93:
	ldr	x9, [sp, #72]
	sub	x10, x20, #13
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #72]
	b.hs	.LBB8_96
	add	x8, x29, x23
	add	x8, x8, #24
	cmp	x26, x8
	b.ls	.LBB8_96
	add	x8, x19, x23
	ldrb	w9, [x8, #-40]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_97
.LBB8_96:
	mov	x8, xzr
.LBB8_97:
	ldr	x9, [sp, #80]
	sub	x10, x20, #12
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #80]
	b.hs	.LBB8_100
	add	x8, x29, x23
	add	x8, x8, #32
	cmp	x26, x8
	b.ls	.LBB8_100
	add	x8, x19, x23
	ldrb	w9, [x8, #-32]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_101
.LBB8_100:
	mov	x8, xzr
.LBB8_101:
	ldr	x9, [sp, #88]
	sub	x10, x20, #11
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #88]
	b.hs	.LBB8_104
	add	x8, x29, x23
	add	x8, x8, #40
	cmp	x26, x8
	b.ls	.LBB8_104
	add	x8, x19, x23
	ldrb	w9, [x8, #-24]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_105
.LBB8_104:
	mov	x8, xzr
.LBB8_105:
	ldr	x9, [sp, #96]
	sub	x10, x20, #10
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #96]
	b.hs	.LBB8_108
	add	x8, x29, x23
	add	x8, x8, #48
	cmp	x26, x8
	b.ls	.LBB8_108
	add	x8, x19, x23
	ldrb	w9, [x8, #-16]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_109
.LBB8_108:
	mov	x8, xzr
.LBB8_109:
	ldr	x9, [sp, #104]
	sub	x10, x20, #9
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #104]
	b.hs	.LBB8_112
	add	x8, x29, x23
	add	x8, x8, #56
	cmp	x26, x8
	b.ls	.LBB8_112
	add	x8, x19, x23
	ldrb	w9, [x8, #-8]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_113
.LBB8_112:
	mov	x8, xzr
.LBB8_113:
	ldr	x9, [sp, #112]
	sub	x10, x20, #8
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #112]
	b.hs	.LBB8_116
	add	x8, x29, x23
	add	x8, x8, #64
	cmp	x26, x8
	b.ls	.LBB8_116
	add	x8, x19, x23
	ldrb	w9, [x8, #1]
	ldrb	w10, [x8]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x10, x9, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_117
.LBB8_116:
	mov	x8, xzr
.LBB8_117:
	ldr	x9, [sp, #120]
	sub	x10, x20, #7
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #120]
	b.hs	.LBB8_120
	add	x8, x29, x23
	add	x8, x8, #72
	cmp	x26, x8
	b.ls	.LBB8_120
	add	x8, x19, x23
	ldrb	w9, [x8, #8]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_121
.LBB8_120:
	mov	x8, xzr
.LBB8_121:
	ldr	x9, [sp, #128]
	sub	x10, x20, #6
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #128]
	b.hs	.LBB8_124
	add	x8, x29, x23
	add	x8, x8, #80
	cmp	x26, x8
	b.ls	.LBB8_124
	add	x8, x19, x23
	ldrb	w9, [x8, #16]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_125
.LBB8_124:
	mov	x8, xzr
.LBB8_125:
	ldr	x9, [sp, #136]
	sub	x10, x20, #5
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #136]
	b.hs	.LBB8_128
	add	x8, x29, x23
	add	x8, x8, #88
	cmp	x26, x8
	b.ls	.LBB8_128
	add	x8, x19, x23
	ldrb	w9, [x8, #24]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_129
.LBB8_128:
	mov	x8, xzr
.LBB8_129:
	ldr	x9, [sp, #144]
	sub	x10, x20, #4
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #144]
	b.hs	.LBB8_132
	add	x8, x29, x23
	add	x8, x8, #96
	cmp	x26, x8
	b.ls	.LBB8_132
	add	x8, x19, x23
	ldrb	w9, [x8, #32]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_133
.LBB8_132:
	mov	x8, xzr
.LBB8_133:
	ldr	x9, [sp, #152]
	sub	x10, x20, #3
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #152]
	b.hs	.LBB8_136
	add	x8, x29, x23
	add	x8, x8, #104
	cmp	x26, x8
	b.ls	.LBB8_136
	add	x8, x19, x23
	ldrb	w9, [x8, #40]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_137
.LBB8_136:
	mov	x8, xzr
.LBB8_137:
	ldr	x9, [sp, #160]
	sub	x10, x20, #2
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #160]
	b.hs	.LBB8_140
	add	x8, x29, x23
	add	x8, x8, #112
	cmp	x26, x8
	b.ls	.LBB8_140
	add	x8, x19, x23
	ldrb	w9, [x8, #48]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_141
.LBB8_140:
	mov	x8, xzr
.LBB8_141:
	ldr	x9, [sp, #168]
	sub	x10, x20, #1
	cmp	x10, x24
	eor	x8, x9, x8
	ccmp	x10, x21, #2, hs
	str	x8, [sp, #168]
	b.hs	.LBB8_144
	add	x8, x29, x23
	add	x8, x8, #120
	cmp	x26, x8
	b.ls	.LBB8_144
	add	x8, x19, x23
	ldrb	w9, [x8, #56]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	ldr	x9, [sp, #176]
	cmp	x20, x24
	ccmp	x20, x21, #2, hs
	eor	x8, x9, x8
	str	x8, [sp, #176]
	b.hs	.LBB8_79
	b	.LBB8_145
.LBB8_144:
	ldr	x9, [sp, #176]
	cmp	x20, x24
	ccmp	x20, x21, #2, hs
	eor	x8, x9, xzr
	str	x8, [sp, #176]
	b.hs	.LBB8_79
.LBB8_145:
	add	x8, x29, x23
	add	x8, x8, #128
	cmp	x26, x8
	b.ls	.LBB8_79
	add	x8, x19, x23
	ldrb	w9, [x8, #64]!
	ldrb	w10, [x8, #1]
	ldrb	w11, [x8, #3]
	ldrb	w12, [x8, #2]
	ldrb	w13, [x8, #5]
	ldrb	w14, [x8, #4]!
	ldrb	w15, [x8, #2]
	lsl	x12, x12, #16
	ldrb	w8, [x8, #3]
	orr	x9, x9, x10, lsl #8
	lsl	w15, w15, #16
	orr	x10, x12, x11, lsl #24
	orr	w11, w14, w13, lsl #8
	orr	w8, w15, w8, lsl #24
	orr	x9, x10, x9
	orr	w8, w8, w11
	orr	x8, x9, x8, lsl #32
	b	.LBB8_80
.LBB8_147:
	ldp	x29, x20, [sp, #16]
	ldr	x23, [sp, #8]
	ldp	x10, x9, [sp, #40]
	ldr	w8, [sp, #36]
	cmp	x27, x28
	csinc	w8, w8, wzr, hs
	tbz	w8, #0, .LBB8_8
.LBB8_148:
	mov	x8, #-1085102592571150096
	mov	w9, #136
	mov	w10, #1
	movk	x8, #61681
	add	x11, sp, #56
	add	x0, sp, #56
	umulh	x8, x29, x8
	lsr	x8, x8, #7
	msub	x8, x8, x9, x29
	ubfiz	x9, x8, #3, #3
	and	x8, x8, #0xf8
	lsl	x9, x10, x9
	ldr	x10, [x11, x8]
	eor	x9, x10, x9
	str	x9, [x11, x8]
	ldr	x8, [sp, #184]
	eor	x8, x8, #0x8000000000000000
	str	x8, [sp, #184]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	ldp	x8, x9, [sp, #56]
	ldp	x22, x21, [sp, #320]
	ldp	x24, x23, [sp, #304]
	stp	x8, x9, [x20]
	ldp	x8, x10, [sp, #72]
	ldp	x26, x25, [sp, #288]
	ldp	x28, x27, [sp, #272]
	stp	x8, x10, [x20, #16]
	ldp	x20, x19, [sp, #336]
	ldp	x29, x30, [sp, #256]
	add	sp, sp, #352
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
.Lfunc_end8:
	.size	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_, .Lfunc_end8-_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_
	.cfi_endproc

	.section	.text._RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_,"ax",@progbits
	.p2align	2
	.type	_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_,@function
_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_:
.Lfunc_begin9:
	.cfi_startproc
	cbz	x1, .LBB9_16
	mov	x8, xzr
	b	.LBB9_3
.LBB9_2:
	add	x8, x8, #1
	cmp	x8, x1
	b.eq	.LBB9_16
.LBB9_3:
	cbz	x8, .LBB9_2
	ldr	x9, [x0, x8, lsl #3]
	mov	x10, x8
.LBB9_5:
	add	x11, x0, x10, lsl #3
	ldur	x12, [x11, #-8]
	cmp	x12, x3
	b.hs	.LBB9_8
	ldr	x14, [x2, x12, lsl #3]
	cmp	x9, x3
	b.lo	.LBB9_9
.LBB9_7:
	mov	x13, xzr
	b	.LBB9_10
.LBB9_8:
	mov	x14, xzr
	cmp	x9, x3
	b.hs	.LBB9_7
.LBB9_9:
	ldr	x13, [x2, x9, lsl #3]
	cmp	x14, x13
	b.lo	.LBB9_14
.LBB9_10:
	cmp	x12, x3
	b.hs	.LBB9_12
	ldr	x14, [x2, x12, lsl #3]
	cmp	x9, x12
	b.lo	.LBB9_13
	b	.LBB9_2
.LBB9_12:
	mov	x14, xzr
	cmp	x9, x12
	b.hs	.LBB9_2
.LBB9_13:
	cmp	x13, x14
	b.ne	.LBB9_2
.LBB9_14:
	str	x12, [x0, x10, lsl #3]
	subs	x12, x10, #1
	stur	x9, [x11, #-8]
	b.eq	.LBB9_2
	sub	x10, x10, #1
	cmp	x10, x1
	mov	x10, x12
	b.lo	.LBB9_5
	b	.LBB9_2
.LBB9_16:
	ret
.Lfunc_end9:
	.size	_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_, .Lfunc_end9-_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce:
.Lfunc_begin10:
	.cfi_startproc
	stp	x30, x19, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	mov	w2, #4
	mov	x19, x0
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	mov	x0, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	ldp	x11, x0, [x19, #16]
	mov	w10, #1
	ldp	x8, x9, [x19]
	eor	x8, x0, x8
	eor	x9, x9, x0
	stp	x10, x8, [x19, #336]
	stp	x9, x11, [x19, #352]
	ldp	x30, x19, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end10:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce, .Lfunc_end10-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input:
.Lfunc_begin11:
	.cfi_startproc
	ldr	x8, [x0, #328]
	cbz	x8, .LBB11_5
	ldp	x9, x10, [x0, #200]
	cmp	x8, #1
	stp	x9, x10, [x0]
	ldp	x9, x11, [x0, #216]
	stp	x9, x11, [x0, #16]
	b.eq	.LBB11_6
	ldp	x9, x10, [x0, #232]
	cmp	x8, #2
	stp	x9, x10, [x0, #32]
	ldp	x9, x11, [x0, #248]
	stp	x9, x11, [x0, #48]
	b.ls	.LBB11_7
	ldp	x9, x10, [x0, #264]
	cmp	x8, #3
	stp	x9, x10, [x0, #64]
	ldp	x9, x11, [x0, #280]
	stp	x9, x11, [x0, #80]
	b.ne	.LBB11_8
	stp	xzr, xzr, [x0, #96]
	stp	xzr, xzr, [x0, #112]
	ret
.LBB11_5:
	stp	xzr, xzr, [x0]
	stp	xzr, xzr, [x0, #16]
.LBB11_6:
	stp	xzr, xzr, [x0, #32]
	stp	xzr, xzr, [x0, #48]
.LBB11_7:
	stp	xzr, xzr, [x0, #64]
	stp	xzr, xzr, [x0, #80]
	stp	xzr, xzr, [x0, #96]
	stp	xzr, xzr, [x0, #112]
	ret
.LBB11_8:
	ldp	x11, x10, [x0, #296]
	ldp	x9, x8, [x0, #312]
	stp	x11, x10, [x0, #96]
	stp	x9, x8, [x0, #112]
	ret
.Lfunc_end11:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input, .Lfunc_end11-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb:
.Lfunc_begin12:
	.cfi_startproc
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	ldr	x8, [x0, #328]
	mov	x20, x2
	mov	x19, x0
	mov	x21, x1
	cmp	x8, #4
	b.lo	.LBB12_2
	mov	x0, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	ldr	x8, [x19, #328]
	cmp	x8, #3
	b.hi	.LBB12_3
.LBB12_2:
	ldp	x10, x11, [x21]
	add	x9, x19, x8, lsl #5
	ldr	x12, [x21, #16]
	add	x8, x8, #1
	str	x8, [x19, #328]
	stp	x10, x11, [x9, #200]
	stp	x12, x20, [x9, #216]
.LBB12_3:
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end12:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb, .Lfunc_end12-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex:
.Lfunc_begin13:
	.cfi_startproc
	stp	x30, x19, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	mov	x19, x0
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12duplex_input
	mov	x0, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	str	xzr, [x19, #328]
	ldp	x30, x19, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end13:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex, .Lfunc_end13-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze,@function
_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze:
.Lfunc_begin14:
	.cfi_startproc
	str	x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -32
	.cfi_remember_state
	ldr	x8, [x1, #336]
	mov	x19, x0
	str	xzr, [x1, #336]
	cmp	x8, #1
	b.ne	.LBB14_2
	ldp	x8, x9, [x1, #344]
	ldr	x10, [x1, #360]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	ldp	x20, x19, [sp, #16]
	ldr	x30, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.LBB14_2:
	.cfi_restore_state
	mov	x0, x1
	mov	x20, x1
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6duplex
	ldp	x11, x8, [x20, #16]
	ldp	x9, x10, [x20]
	str	x11, [x19, #16]
	eor	x9, x8, x9
	eor	x8, x10, x8
	stp	x9, x8, [x19]
	ldp	x20, x19, [sp, #16]
	ldr	x30, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.Lfunc_end14:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze, .Lfunc_end14-_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_:
.Lfunc_begin15:
	.cfi_startproc
	cbz	x2, .LBB15_4
	ldr	x10, [x0]
	mov	w8, #24
	mov	x9, #8
	mov	w11, #30
	madd	x8, x10, x8, x9
	add	x9, x2, x2, lsl #1
	cmp	x10, #30
	csel	x11, x10, x11, hi
	add	x10, x10, #1
	lsl	x9, x9, #3
	neg	x11, x11
.LBB15_2:
	add	x12, x11, x10
	cmp	x12, #1
	b.eq	.LBB15_5
	ldp	x12, x14, [x1]
	add	x13, x0, x8
	ldr	x15, [x1, #16]
	add	x1, x1, #24
	subs	x9, x9, #24
	add	x8, x8, #24
	stp	x12, x14, [x13]
	str	x15, [x13, #16]
	str	x10, [x0]
	add	x10, x10, #1
	b.ne	.LBB15_2
.LBB15_4:
	mov	w0, #1
	ret
.LBB15_5:
	mov	w0, wzr
	ret
.Lfunc_end15:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_, .Lfunc_end15-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_:
.Lfunc_begin16:
	.cfi_startproc
	cbz	x2, .LBB16_4
	ldr	x10, [x0]
	mov	w8, #24
	mov	x9, #8
	mov	w11, #36
	madd	x8, x10, x8, x9
	add	x9, x2, x2, lsl #1
	cmp	x10, #36
	csel	x11, x10, x11, hi
	add	x10, x10, #1
	lsl	x9, x9, #3
	neg	x11, x11
.LBB16_2:
	add	x12, x11, x10
	cmp	x12, #1
	b.eq	.LBB16_5
	ldp	x12, x14, [x1]
	add	x13, x0, x8
	ldr	x15, [x1, #16]
	add	x1, x1, #24
	subs	x9, x9, #24
	add	x8, x8, #24
	stp	x12, x14, [x13]
	str	x15, [x13, #16]
	str	x10, [x0]
	add	x10, x10, #1
	b.ne	.LBB16_2
.LBB16_4:
	mov	w0, #1
	ret
.LBB16_5:
	mov	w0, wzr
	ret
.Lfunc_end16:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_, .Lfunc_end16-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_:
.Lfunc_begin17:
	.cfi_startproc
	cbz	x2, .LBB17_4
	ldr	x10, [x0]
	mov	w8, #24
	mov	x9, #8
	mov	w11, #63
	madd	x8, x10, x8, x9
	add	x9, x2, x2, lsl #1
	cmp	x10, #63
	csel	x11, x10, x11, hi
	add	x10, x10, #1
	lsl	x9, x9, #3
	neg	x11, x11
.LBB17_2:
	add	x12, x11, x10
	cmp	x12, #1
	b.eq	.LBB17_5
	ldp	x12, x14, [x1]
	add	x13, x0, x8
	ldr	x15, [x1, #16]
	add	x1, x1, #24
	subs	x9, x9, #24
	add	x8, x8, #24
	stp	x12, x14, [x13]
	str	x15, [x13, #16]
	str	x10, [x0]
	add	x10, x10, #1
	b.ne	.LBB17_2
.LBB17_4:
	mov	w0, #1
	ret
.LBB17_5:
	mov	w0, wzr
	ret
.Lfunc_end17:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_, .Lfunc_end17-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_,@function
_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_:
.Lfunc_begin18:
	.cfi_startproc
	cbz	x2, .LBB18_4
	ldr	x10, [x0]
	mov	w8, #24
	mov	x9, #8
	mov	w11, #67
	madd	x8, x10, x8, x9
	add	x9, x2, x2, lsl #1
	cmp	x10, #67
	csel	x11, x10, x11, hi
	add	x10, x10, #1
	lsl	x9, x9, #3
	neg	x11, x11
.LBB18_2:
	add	x12, x11, x10
	cmp	x12, #1
	b.eq	.LBB18_5
	ldp	x12, x14, [x1]
	add	x13, x0, x8
	ldr	x15, [x1, #16]
	add	x1, x1, #24
	subs	x9, x9, #24
	add	x8, x8, #24
	stp	x12, x14, [x13]
	str	x15, [x13, #16]
	str	x10, [x0]
	add	x10, x10, #1
	b.ne	.LBB18_2
.LBB18_4:
	mov	w0, #1
	ret
.LBB18_5:
	mov	w0, wzr
	ret
.Lfunc_end18:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_, .Lfunc_end18-_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval,@function
_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval:
.Lfunc_begin19:
	.cfi_startproc
	sub	sp, sp, #320
	.cfi_def_cfa_offset 320
	stp	x29, x30, [sp, #224]
	stp	x28, x27, [sp, #240]
	stp	x26, x25, [sp, #256]
	stp	x24, x23, [sp, #272]
	stp	x22, x21, [sp, #288]
	stp	x20, x19, [sp, #304]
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
	ldr	x23, [x1, #16]
	ldp	x19, x20, [x1]
	mov	x22, x1
	mov	x25, x0
	mov	w1, #5
	mov	x0, x23
	str	x3, [sp, #16]
	mov	x21, x2
	bl	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement
	mov	x2, x0
	mov	x6, x1
	cbz	x20, .LBB19_2
	ldp	x8, x9, [x19]
	add	x24, x19, #24
	ldr	x10, [x19, #16]
	stp	x8, x9, [sp, #152]
	str	x10, [sp, #168]
	b	.LBB19_3
.LBB19_2:
	mov	x24, x19
	stp	xzr, xzr, [sp, #160]
	str	xzr, [sp, #152]
.LBB19_3:
	ldp	x9, x8, [x22, #24]
	mov	w11, #8
	ldr	x7, [sp, #16]
	add	x0, sp, #72
	mov	x1, x2
	mov	x2, x6
	mov	x6, x21
	ldr	x10, [x8], #8
	add	x5, x9, #24
	cmp	x10, #37
	csel	x3, x8, x11, lo
	csel	x4, x10, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight
	ldr	x8, [sp, #72]
	cbz	x8, .LBB19_14
	mov	w8, #24
	ldr	x10, [sp, #96]
	add	x0, sp, #48
	madd	x28, x20, x8, x19
	ldp	x8, x9, [sp, #80]
	add	x1, sp, #152
	add	x2, sp, #24
	str	x25, [sp, #8]
	str	x10, [sp, #40]
	stp	x8, x9, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [x22, #40]
	mov	w10, #904
	ldr	x25, [sp, #48]
	ldr	x9, [x8], #8
	mul	x10, x9, x10
	cmp	x9, #161
	mov	w9, #8
	csel	x8, x8, x9, lo
	csel	x29, x10, xzr, lo
	cbz	x29, .LBB19_15
	ldp	x26, x27, [sp, #56]
	add	x19, sp, #72
	add	x20, x8, #16
	b	.LBB19_7
.LBB19_6:
	subs	x29, x29, #904
	add	x20, x20, #904
	b.eq	.LBB19_16
.LBB19_7:
	ldur	x8, [x20, #-16]
	cmp	x8, #210
	b.hs	.LBB19_6
	mov	w10, #24
	add	x9, x23, #128
	madd	x8, x8, x10, x9
	ldr	x9, [x8]
	cbz	x9, .LBB19_6
	cmp	x24, x28
	b.eq	.LBB19_11
	ldp	x10, x9, [x24, #8]
	ldr	x11, [x24], #24
	stp	x10, x9, [sp, #208]
	str	x11, [sp, #200]
	b	.LBB19_12
.LBB19_11:
	mov	x24, x28
	stp	xzr, xzr, [sp, #208]
	str	xzr, [sp, #200]
.LBB19_12:
	ldur	x9, [x20, #-8]
	ldp	x1, x2, [x8, #8]
	ldr	x5, [x23, #16]
	mov	w8, #8
	add	x0, sp, #72
	cmp	x9, #37
	ldr	x7, [sp, #16]
	mov	x6, x21
	csel	x3, x20, x8, lo
	csel	x4, x9, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight
	ldr	x8, [sp, #72]
	cbz	x8, .LBB19_21
	ldp	x8, x9, [x19, #8]
	add	x0, sp, #128
	ldur	x10, [x19, #24]
	add	x1, sp, #200
	add	x2, sp, #104
	stp	x8, x9, [sp, #104]
	str	x10, [sp, #120]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #128]
	ldr	x10, [sp, #144]
	eor	x27, x10, x27
	eor	x25, x8, x25
	eor	x26, x9, x26
	str	x27, [sp, #64]
	stp	x25, x26, [sp, #48]
	b	.LBB19_6
.LBB19_14:
	str	xzr, [x25]
	b	.LBB19_20
.LBB19_15:
	ldp	x26, x27, [sp, #56]
.LBB19_16:
	cmp	x24, x28
	b.eq	.LBB19_18
	ldp	x9, x8, [x24, #8]
	ldr	x10, [x24]
	str	x10, [sp, #176]
	stp	x9, x8, [sp, #184]
	b	.LBB19_19
.LBB19_18:
	stp	xzr, xzr, [sp, #184]
	str	xzr, [sp, #176]
.LBB19_19:
	ldr	x8, [x22, #48]
	mov	w10, #8
	ldr	x4, [sp, #16]
	add	x0, sp, #72
	mov	x3, x21
	ldr	x9, [x8], #8
	cmp	x9, #31
	csel	x1, x8, x10, lo
	csel	x2, x9, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	add	x0, sp, #128
	add	x1, sp, #176
	add	x2, sp, #72
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #136]
	ldr	x10, [sp, #128]
	ldr	x11, [sp, #8]
	eor	x8, x8, x26
	eor	x9, x9, x27
	stp	x8, x9, [x11, #16]
	eor	x8, x10, x25
	mov	w9, #1
	stp	x9, x8, [x11]
.LBB19_20:
	ldp	x20, x19, [sp, #304]
	ldp	x22, x21, [sp, #288]
	ldp	x24, x23, [sp, #272]
	ldp	x26, x25, [sp, #256]
	ldp	x28, x27, [sp, #240]
	ldp	x29, x30, [sp, #224]
	add	sp, sp, #320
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
.LBB19_21:
	.cfi_restore_state
	ldr	x8, [sp, #8]
	str	xzr, [x8]
	b	.LBB19_20
.Lfunc_end19:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval, .Lfunc_end19-_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul,@function
_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul:
.Lfunc_begin20:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	stp	x29, x30, [sp, #32]
	stp	x28, x27, [sp, #48]
	stp	x26, x25, [sp, #64]
	stp	x24, x23, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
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
	ldr	x25, [x1]
	ldr	x26, [x2]
	mov	x24, x1
	mov	x19, x0
	mov	x23, x2
	mov	x0, x25
	mov	x1, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	ldr	x27, [x24, #8]
	ldr	x28, [x23, #8]
	mov	x22, x1
	str	x0, [sp, #24]
	mov	x0, x27
	mov	x1, x28
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	ldr	x24, [x24, #16]
	ldr	x23, [x23, #16]
	mov	x29, x1
	str	x0, [sp, #16]
	mov	x0, x24
	mov	x1, x23
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	str	x0, [sp, #8]
	mov	x21, x1
	eor	x0, x27, x25
	eor	x1, x28, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	str	x0, [sp]
	mov	x20, x1
	eor	x0, x24, x25
	eor	x1, x23, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	mov	x25, x0
	mov	x26, x1
	eor	x0, x24, x27
	eor	x1, x23, x28
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	eor	x8, x22, x21
	eor	x9, x22, x20
	eor	x10, x22, x29
	eor	x8, x8, x29
	eor	x9, x9, x1
	eor	x10, x10, x26
	eor	x8, x8, x1
	lsr	x12, x9, #60
	lsr	x13, x10, #60
	lsr	x11, x8, #60
	ldp	x14, x16, [sp, #16]
	eor	x12, x12, x9, lsr #61
	eor	x13, x13, x10, lsr #61
	eor	x11, x11, x8, lsr #61
	ldp	x22, x21, [sp, #96]
	eor	x9, x12, x9
	eor	x10, x13, x10
	eor	x14, x16, x14
	eor	x8, x11, x8
	ldp	x12, x11, [sp]
	eor	x13, x25, x10, lsl #1
	eor	x15, x14, x0
	eor	x16, x16, x0
	ldp	x24, x23, [sp, #80]
	eor	x11, x11, x8, lsl #3
	eor	x12, x12, x9, lsl #1
	eor	x13, x13, x10, lsl #3
	ldp	x26, x25, [sp, #64]
	eor	x11, x11, x8, lsl #1
	eor	x12, x12, x9, lsl #3
	eor	x13, x13, x10, lsl #4
	eor	x10, x14, x10
	ldp	x28, x27, [sp, #48]
	eor	x11, x11, x8, lsl #4
	eor	x12, x12, x9, lsl #4
	eor	x8, x15, x8
	eor	x9, x16, x9
	ldp	x29, x30, [sp, #32]
	eor	x8, x11, x8
	eor	x9, x12, x9
	stp	x8, x9, [x19]
	eor	x8, x13, x10
	str	x8, [x19, #16]
	ldp	x20, x19, [sp, #112]
	add	sp, sp, #128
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
.Lfunc_end20:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul, .Lfunc_end20-_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square,@function
_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square:
.Lfunc_begin21:
	.cfi_startproc
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	ldr	x8, [x1]
	mov	x20, x0
	mov	x19, x1
	mov	x0, x8
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	ldr	x8, [x19, #8]
	mov	x21, x0
	mov	x0, x8
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	ldr	x8, [x19, #16]
	mov	x19, x0
	mov	x0, x8
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	eor	x8, x0, x19
	stp	x21, x0, [x20]
	str	x8, [x20, #16]
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end21:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square, .Lfunc_end21-_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter,@function
_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter:
.Lfunc_begin22:
	.cfi_startproc
	sub	sp, sp, #64
	.cfi_def_cfa_offset 64
	stp	x30, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	mov	x20, x2
	mov	x19, x0
	cbz	x1, .LBB22_3
	mov	x21, x1
.LBB22_2:
	add	x0, sp, #8
	mov	x1, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	ldp	x8, x9, [sp, #8]
	subs	x21, x21, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x20]
	str	x10, [x20, #16]
	b.ne	.LBB22_2
.LBB22_3:
	ldp	x8, x9, [x20]
	ldr	x10, [x20, #16]
	ldp	x30, x21, [sp, #32]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	ldp	x20, x19, [sp, #48]
	add	sp, sp, #64
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end22:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter, .Lfunc_end22-_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value,@function
_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value:
.Lfunc_begin23:
	.cfi_startproc
	ldr	x8, [x3]
	cmp	x8, x2
	b.hs	.LBB23_14
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	stp	x29, x30, [sp, #48]
	stp	x28, x27, [sp, #64]
	stp	x26, x25, [sp, #80]
	stp	x24, x23, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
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
	ldr	x6, [x1, x8, lsl #3]
	add	x27, x8, #1
	str	x27, [x3]
	cbz	x6, .LBB23_16
	mov	x23, xzr
	mov	x25, xzr
	mov	x26, xzr
	mov	x28, xzr
	mov	w22, #4
	mov	w29, #24
.LBB23_3:
	cmp	x27, x2
	b.hs	.LBB23_15
	add	x8, x27, #1
	ldr	x19, [x1, x27, lsl #3]
	cmp	x8, x2
	str	x8, [x3]
	b.hs	.LBB23_15
	ldr	x9, [x1, x8, lsl #3]
	add	x27, x27, #2
	str	x27, [x3]
	cbz	x9, .LBB23_12
	mov	x20, xzr
	mov	x21, xzr
	mov	x8, xzr
.LBB23_7:
	cmp	x27, x2
	b.eq	.LBB23_15
	cmp	x9, #4
	ldr	x10, [x1, x27, lsl #3]
	add	x27, x27, #1
	csel	x11, x9, x22, lo
	str	x27, [x3]
	mov	x12, x11
.LBB23_9:
	and	x13, x10, #0xffff
	cmp	x13, x5
	b.hs	.LBB23_15
	umaddl	x13, w13, w29, x4
	lsr	x10, x10, #16
	subs	x12, x12, #1
	ldp	x14, x15, [x13]
	ldr	x13, [x13, #16]
	eor	x20, x13, x20
	eor	x8, x14, x8
	eor	x21, x15, x21
	b.ne	.LBB23_9
	subs	x9, x9, x11
	b.ne	.LBB23_7
	b	.LBB23_13
.LBB23_12:
	mov	x8, xzr
	mov	x21, xzr
	mov	x20, xzr
.LBB23_13:
	stp	x1, x0, [sp, #32]
	mov	x0, x19
	mov	x1, x8
	add	x23, x23, #1
	stp	x4, x5, [sp, #16]
	mov	x24, x2
	str	x3, [sp, #8]
	mov	x22, x6
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp]
	mov	x0, x19
	mov	x1, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x21, x0
	mov	x0, x19
	mov	x1, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	ldp	x5, x1, [sp, #24]
	mov	x6, x22
	ldp	x3, x4, [sp, #8]
	mov	x8, x0
	ldr	x9, [sp]
	ldr	x0, [sp, #40]
	mov	w22, #4
	mov	x2, x24
	cmp	x23, x6
	eor	x26, x21, x26
	eor	x28, x9, x28
	eor	x25, x8, x25
	b.ne	.LBB23_3
	b	.LBB23_17
.LBB23_14:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w22
	.cfi_same_value w23
	.cfi_same_value w24
	.cfi_same_value w25
	.cfi_same_value w26
	.cfi_same_value w27
	.cfi_same_value w28
	.cfi_same_value w30
	.cfi_same_value w29
	str	xzr, [x0]
	ret
.LBB23_15:
	.cfi_restore_state
	mov	x8, xzr
	b	.LBB23_18
.LBB23_16:
	mov	x28, xzr
	mov	x26, xzr
	mov	x25, xzr
.LBB23_17:
	mov	w8, #1
	stp	x28, x26, [x0, #8]
	str	x25, [x0, #24]
.LBB23_18:
	ldp	x20, x19, [sp, #128]
	ldp	x22, x21, [sp, #112]
	ldp	x24, x23, [sp, #96]
	ldp	x26, x25, [sp, #80]
	ldp	x28, x27, [sp, #64]
	ldp	x29, x30, [sp, #48]
	add	sp, sp, #144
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
	str	x8, [x0]
	ret
.Lfunc_end23:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value, .Lfunc_end23-_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value
	.cfi_endproc

	.section	.text._RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate,@function
_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate:
.Lfunc_begin24:
	.cfi_startproc
	sub	sp, sp, #224
	.cfi_def_cfa_offset 224
	stp	x29, x30, [sp, #128]
	stp	x28, x27, [sp, #144]
	stp	x26, x25, [sp, #160]
	stp	x24, x23, [sp, #176]
	stp	x22, x21, [sp, #192]
	stp	x20, x19, [sp, #208]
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
	cmp	x4, #64
	b.hs	.LBB24_8
	mov	w8, #1
	ldr	x9, [x1, #32]
	mov	x21, x1
	lsl	x8, x8, x4
	cmp	x9, x8
	b.ne	.LBB24_8
	cmp	x4, #13
	mov	w8, #13
	mov	x20, x2
	csel	x24, x4, x8, lo
	str	x0, [sp, #8]
	mov	x23, x3
	mov	x0, x3
	mov	x1, x24
	mov	x2, x5
	mov	x3, x6
	mov	x19, x5
	mov	x25, x4
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled
	tbz	w0, #0, .LBB24_9
	mov	w8, #24
	mov	x22, x1
	mov	x26, xzr
	madd	x23, x24, x8, x23
	mov	x28, xzr
	mov	x27, xzr
	sub	x24, x25, x24
	mov	w8, #5
	add	x29, sp, #72
	mov	w25, #1
	str	x8, [sp, #16]
.LBB24_4:
	add	x0, sp, #24
	sub	x2, x25, #1
	mov	x1, x24
	mov	x3, x23
	mov	x4, x24
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	add	x0, sp, #72
	add	x3, sp, #16
	mov	x1, x21
	mov	x2, x20
	mov	x4, x19
	mov	x5, x22
	bl	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program11block_value
	ldr	w8, [sp, #72]
	tbz	w8, #0, .LBB24_9
	ldp	x8, x9, [x29, #8]
	add	x0, sp, #48
	ldur	x10, [x29, #24]
	add	x1, sp, #24
	add	x2, sp, #104
	stp	x8, x9, [sp, #104]
	str	x10, [sp, #120]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #48]
	lsr	x11, x25, x24
	ldr	x10, [sp, #64]
	add	x25, x25, #1
	eor	x27, x8, x27
	eor	x28, x9, x28
	eor	x26, x10, x26
	cbz	x11, .LBB24_4
	ldr	x8, [sp, #16]
	cmp	x8, x20
	b.ne	.LBB24_9
	ldr	x8, [sp, #8]
	mov	w9, #1
	stp	x28, x26, [x8, #16]
	stp	x9, x27, [x8]
	b	.LBB24_10
.LBB24_8:
	str	xzr, [x0]
	b	.LBB24_10
.LBB24_9:
	ldr	x8, [sp, #8]
	str	xzr, [x8]
.LBB24_10:
	ldp	x20, x19, [sp, #208]
	ldp	x22, x21, [sp, #192]
	ldp	x24, x23, [sp, #176]
	ldp	x26, x25, [sp, #160]
	ldp	x28, x27, [sp, #144]
	ldp	x29, x30, [sp, #128]
	add	sp, sp, #224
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
.Lfunc_end24:
	.size	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate, .Lfunc_end24-_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest:
.Lfunc_begin25:
	.cfi_startproc
	ldr	x8, [x1, #376]
	subs	x8, x8, #32
	b.hs	.LBB25_2
	str	xzr, [x0]
	ret
.LBB25_2:
	str	x23, [sp, #-48]!
	.cfi_def_cfa_offset 48
	stp	x22, x21, [sp, #16]
	stp	x20, x19, [sp, #32]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -48
	ldr	x9, [x1, #368]
	str	x8, [x1, #376]
	add	x10, x9, x8
	ldrb	w12, [x10, #1]
	ldrb	w13, [x10]
	ldrb	w15, [x10, #2]
	ldrb	w9, [x10, #3]
	ldrb	w11, [x10, #5]
	ldrb	w14, [x10, #9]
	mov	x16, x10
	ldrb	w17, [x10, #13]
	mov	x2, x10
	ldrb	w3, [x10, #17]
	ldrb	w18, [x10, #21]
	mov	x5, x10
	ldrb	w4, [x10, #25]
	ldrb	w6, [x10, #29]
	orr	x12, x13, x12, lsl #8
	lsl	x13, x15, #16
	ldrb	w15, [x10, #4]!
	ldrb	w7, [x10, #2]
	ldrb	w19, [x16, #8]!
	ldrb	w10, [x10, #3]
	ldrb	w20, [x16, #3]
	ldrb	w21, [x16, #2]
	lsl	w7, w7, #16
	ldrb	w22, [x16, #4]!
	ldrb	w23, [x16, #2]
	orr	x9, x13, x9, lsl #24
	orr	w11, w15, w11, lsl #8
	orr	w10, w7, w10, lsl #24
	lsl	x13, x21, #16
	ldrb	w15, [x16, #3]
	lsl	w16, w23, #16
	orr	x9, x9, x12
	orr	w10, w10, w11
	orr	x11, x19, x14, lsl #8
	orr	x12, x13, x20, lsl #24
	orr	w13, w22, w17, lsl #8
	orr	w14, w16, w15, lsl #24
	orr	x9, x9, x10, lsl #32
	ldrb	w15, [x2, #16]!
	ldrb	w16, [x2, #2]
	orr	x10, x12, x11
	orr	w11, w14, w13
	ldrb	w13, [x2, #3]
	orr	x12, x15, x3, lsl #8
	lsl	x14, x16, #16
	orr	x8, x10, x11, lsl #32
	ldrb	w15, [x2, #4]!
	ldrb	w16, [x2, #2]
	ldrb	w17, [x2, #3]
	ldrb	w2, [x5, #24]!
	lsl	w16, w16, #16
	ldrb	w3, [x5, #3]
	ldrb	w7, [x5, #2]
	ldrb	w19, [x5, #4]!
	ldrb	w20, [x5, #2]
	orr	x13, x14, x13, lsl #24
	orr	w14, w15, w18, lsl #8
	orr	w15, w16, w17, lsl #24
	lsl	x16, x7, #16
	ldrb	w17, [x5, #3]
	lsl	w18, w20, #16
	orr	x12, x13, x12
	orr	w13, w15, w14
	orr	x14, x2, x4, lsl #8
	orr	x15, x16, x3, lsl #24
	orr	w16, w19, w6, lsl #8
	orr	w17, w18, w17, lsl #24
	orr	x10, x12, x13, lsl #32
	stp	x9, x8, [x0, #8]
	mov	w8, #1
	orr	x11, x15, x14
	orr	w12, w17, w16
	orr	x9, x11, x12, lsl #32
	ldp	x20, x19, [sp, #32]
	ldp	x22, x21, [sp, #16]
	stp	x10, x9, [x0, #24]
	ldr	x23, [sp], #48
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	str	x8, [x0]
	ret
.Lfunc_end25:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest, .Lfunc_end25-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level:
.Lfunc_begin26:
	.cfi_startproc
	sub	sp, sp, #208
	.cfi_def_cfa_offset 208
	stp	x29, x30, [sp, #112]
	stp	x28, x27, [sp, #128]
	stp	x26, x25, [sp, #144]
	stp	x24, x23, [sp, #160]
	stp	x22, x21, [sp, #176]
	stp	x20, x19, [sp, #192]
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
	cbz	x2, .LBB26_11
	mov	x21, x2
	mov	x22, x1
	mov	x23, x0
	mov	x20, xzr
	mov	x19, xzr
	add	x24, sp, #40
	add	x25, x3, #8
	mov	w26, #40
	b	.LBB26_4
.LBB26_2:
	add	x1, x28, #8
	add	x2, sp, #8
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair
	cmp	x19, #226
	b.eq	.LBB26_10
.LBB26_3:
	ldp	x9, x10, [sp, #80]
	lsr	x8, x29, #1
	cmp	x20, x21
	add	x19, x19, #1
	stp	x8, x9, [x25, #-8]
	ldp	x8, x9, [sp, #96]
	stp	x10, x8, [x25, #8]
	str	x9, [x25, #24]
	add	x25, x25, #40
	b.hs	.LBB26_12
.LBB26_4:
	madd	x28, x20, x26, x22
	add	x27, x20, #1
	cmp	x27, x21
	b.hs	.LBB26_7
	madd	x8, x27, x26, x22
	ldr	x29, [x28]
	ldr	x9, [x8]
	eor	x9, x29, x9
	cmp	x9, #1
	b.ne	.LBB26_7
	ldp	x9, x10, [x8, #8]
	add	x20, x20, #2
	stp	x9, x10, [sp, #8]
	ldp	x9, x8, [x8, #24]
	stp	x9, x8, [sp, #24]
	add	x0, sp, #80
	tbz	w29, #0, .LBB26_2
	b	.LBB26_9
.LBB26_7:
	add	x0, sp, #40
	mov	x1, x23
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11back_digest
	ldr	w8, [sp, #40]
	tbz	w8, #0, .LBB26_10
	ldp	x8, x9, [x24, #8]
	mov	x20, x27
	ldr	x29, [x28]
	stp	x8, x9, [sp, #8]
	ldp	x8, x10, [x24, #24]
	stp	x8, x10, [sp, #24]
	add	x0, sp, #80
	tbz	w29, #0, .LBB26_2
.LBB26_9:
	add	x1, sp, #8
	add	x2, x28, #8
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair
	cmp	x19, #226
	b.ne	.LBB26_3
.LBB26_10:
	mov	x0, xzr
	b	.LBB26_13
.LBB26_11:
	mov	x19, xzr
.LBB26_12:
	mov	w0, #1
.LBB26_13:
	mov	x1, x19
	ldp	x20, x19, [sp, #192]
	ldp	x22, x21, [sp, #176]
	ldp	x24, x23, [sp, #160]
	ldp	x26, x25, [sp, #144]
	ldp	x28, x27, [sp, #128]
	ldp	x29, x30, [sp, #112]
	add	sp, sp, #208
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
.Lfunc_end26:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level, .Lfunc_end26-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar:
.Lfunc_begin27:
	.cfi_startproc
	ldr	x8, [x1, #336]
	cbnz	x8, .LBB27_3
	ldr	x8, [x1, #376]
	subs	x8, x8, #24
	b.lo	.LBB27_3
	ldr	x9, [x1, #368]
	ldrb	w16, [x9, #2]
	mov	x2, x9
	ldrb	w13, [x9, #1]
	ldrb	w14, [x9]
	ldrb	w15, [x9, #3]
	add	x12, x9, #24
	ldrb	w3, [x2, #4]!
	ldrb	w4, [x2, #2]
	lsl	x16, x16, #16
	ldrb	w17, [x9, #5]
	stp	x12, x8, [x1, #368]
	ldrb	w12, [x2, #3]
	lsl	w2, w4, #16
	orr	x13, x14, x13, lsl #8
	orr	x14, x16, x15, lsl #24
	mov	x10, x9
	ldrb	w18, [x9, #9]
	orr	w15, w3, w17, lsl #8
	orr	w12, w2, w12, lsl #24
	mov	x5, x9
	ldrb	w16, [x10, #8]!
	orr	x8, x14, x13
	ldrb	w14, [x10, #2]
	orr	w12, w12, w15
	ldrb	w15, [x10, #3]
	orr	x13, x16, x18, lsl #8
	ldrb	w16, [x10, #4]!
	lsl	x14, x14, #16
	ldrb	w17, [x5, #16]!
	ldrb	w18, [x10, #2]
	ldrb	w1, [x5, #3]
	ldrb	w2, [x5, #2]
	ldrb	w3, [x5, #4]!
	ldrb	w4, [x5, #2]
	ldrb	w11, [x9, #13]
	orr	x14, x14, x15, lsl #24
	ldrb	w10, [x10, #3]
	lsl	w15, w18, #16
	ldrb	w6, [x9, #17]
	ldrb	w9, [x9, #21]
	lsl	x18, x2, #16
	ldrb	w2, [x5, #3]
	lsl	w4, w4, #16
	orr	w11, w16, w11, lsl #8
	orr	w10, w15, w10, lsl #24
	orr	x15, x17, x6, lsl #8
	orr	x16, x18, x1, lsl #24
	orr	w9, w3, w9, lsl #8
	orr	w17, w4, w2, lsl #24
	orr	x8, x8, x12, lsl #32
	orr	x12, x14, x13
	orr	w10, w10, w11
	orr	x10, x12, x10, lsl #32
	orr	x11, x16, x15
	orr	w9, w17, w9
	orr	x9, x11, x9, lsl #32
	stp	x8, x10, [x0, #8]
	mov	w8, #1
	str	x9, [x0, #24]
	str	x8, [x0]
	ret
.LBB27_3:
	str	xzr, [x0]
	ret
.Lfunc_end27:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar, .Lfunc_end27-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest:
.Lfunc_begin28:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	stp	x30, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	ldr	x8, [x1, #336]
	cbnz	x8, .LBB28_3
	ldr	x8, [x1, #376]
	cmp	x8, #31
	b.ls	.LBB28_3
	ldr	x9, [x1, #368]
	sub	x8, x8, #32
	str	xzr, [sp, #24]
	ldrb	w14, [x9, #1]
	ldrb	w16, [x9]
	ldrb	w17, [x9, #2]
	mov	x2, x9
	mov	x5, x9
	ldrb	w11, [x9, #3]
	orr	x14, x16, x14, lsl #8
	ldrb	w16, [x5, #4]!
	lsl	x17, x17, #16
	ldrb	w6, [x2, #8]!
	ldrb	w7, [x5, #2]
	ldrb	w20, [x2, #2]
	ldrb	w19, [x2, #3]
	ldrb	w21, [x2, #4]!
	ldrb	w22, [x2, #2]
	ldrb	w12, [x9, #5]
	ldrb	w3, [x9, #9]
	orr	x11, x17, x11, lsl #24
	ldrb	w17, [x5, #3]
	lsl	w5, w7, #16
	lsl	x7, x20, #16
	ldrb	w4, [x9, #13]
	ldrb	w2, [x2, #3]
	lsl	w20, w22, #16
	orr	w12, w16, w12, lsl #8
	orr	w16, w5, w17, lsl #24
	orr	x17, x6, x3, lsl #8
	orr	x3, x7, x19, lsl #24
	mov	x10, x9
	orr	w4, w21, w4, lsl #8
	orr	w2, w20, w2, lsl #24
	ldrb	w15, [x9, #17]
	orr	x11, x11, x14
	orr	x14, x3, x17
	ldrb	w17, [x10, #16]!
	orr	w12, w16, w12
	orr	w16, w2, w4
	mov	x5, x9
	ldrb	w2, [x10, #2]
	orr	x22, x11, x12, lsl #32
	orr	x23, x14, x16, lsl #32
	orr	x11, x17, x15, lsl #8
	ldrb	w12, [x10, #3]
	ldrb	w13, [x9, #21]
	ldrb	w15, [x10, #4]!
	ldrb	w16, [x10, #2]
	ldrb	w17, [x5, #24]!
	lsl	x14, x2, #16
	ldrb	w10, [x10, #3]
	lsl	w16, w16, #16
	ldrb	w2, [x5, #3]
	ldrb	w3, [x5, #2]
	ldrb	w4, [x5, #4]!
	ldrb	w7, [x5, #2]
	ldrb	w18, [x9, #25]
	ldrb	w6, [x9, #29]
	orr	x12, x14, x12, lsl #24
	orr	w13, w15, w13, lsl #8
	lsl	x14, x3, #16
	orr	w10, w16, w10, lsl #24
	ldrb	w15, [x5, #3]
	lsl	w16, w7, #16
	orr	x17, x17, x18, lsl #8
	orr	x14, x14, x2, lsl #24
	orr	w18, w4, w6, lsl #8
	orr	w15, w16, w15, lsl #24
	add	x9, x9, #32
	mov	x19, x1
	stp	x9, x8, [x1, #368]
	orr	x9, x12, x11
	orr	w10, w10, w13
	orr	x8, x14, x17
	orr	w11, w15, w18
	add	x1, sp, #8
	mov	x21, x0
	mov	x0, x19
	mov	w2, #1
	stp	x22, x23, [sp, #8]
	orr	x24, x9, x10, lsl #32
	orr	x25, x8, x11, lsl #32
	mov	w20, #1
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	add	x1, sp, #8
	mov	x0, x19
	mov	w2, #1
	stp	x24, x25, [sp, #8]
	str	xzr, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	mov	x0, x21
	stp	x22, x23, [x21, #8]
	stp	x24, x25, [x21, #24]
	b	.LBB28_4
.LBB28_3:
	mov	x20, xzr
.LBB28_4:
	str	x20, [x0]
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x30, x25, [sp, #32]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	ret
.Lfunc_end28:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest, .Lfunc_end28-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar:
.Lfunc_begin29:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	str	x30, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -32
	.cfi_remember_state
	mov	x19, x0
	add	x0, sp, #8
	mov	x20, x1
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar
	ldr	x8, [sp, #8]
	cbz	x8, .LBB29_2
	ldp	x8, x9, [sp, #16]
	add	x1, sp, #40
	ldr	x10, [sp, #32]
	mov	x0, x20
	mov	w2, #1
	mov	w20, #1
	stp	x8, x9, [sp, #40]
	str	x10, [sp, #56]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW6absorb
	ldp	x8, x9, [sp, #40]
	ldp	x10, x30, [sp, #56]
	str	x10, [x19, #24]
	stp	x8, x9, [x19, #8]
	str	x20, [x19]
	ldp	x20, x19, [sp, #80]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.LBB29_2:
	.cfi_restore_state
	str	xzr, [x19]
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #64]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.Lfunc_end29:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar, .Lfunc_end29-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars:
.Lfunc_begin30:
	.cfi_startproc
	cbz	x2, .LBB30_5
	sub	sp, sp, #112
	.cfi_def_cfa_offset 112
	str	x30, [sp, #64]
	stp	x22, x21, [sp, #80]
	stp	x20, x19, [sp, #96]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	.cfi_remember_state
	add	x8, x2, x2, lsl #1
	mov	x20, x1
	mov	x19, x0
	add	x22, sp, #8
	lsl	x21, x8, #3
.LBB30_2:
	add	x0, sp, #8
	mov	x1, x19
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp, #8]
	cbz	x8, .LBB30_6
	ldp	x8, x9, [x22, #8]
	subs	x21, x21, #24
	ldur	x10, [x22, #24]
	stp	x8, x9, [x20]
	str	x10, [x20, #16]
	add	x20, x20, #24
	stp	x8, x9, [sp, #40]
	str	x10, [sp, #56]
	b.ne	.LBB30_2
	mov	w0, #1
	ldp	x20, x19, [sp, #96]
	ldr	x30, [sp, #64]
	ldp	x22, x21, [sp, #80]
	add	sp, sp, #112
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.LBB30_5:
	mov	w0, #1
	ret
.LBB30_6:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x20, x19, [sp, #96]
	ldr	x30, [sp, #64]
	ldp	x22, x21, [sp, #80]
	add	sp, sp, #112
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.Lfunc_end30:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars, .Lfunc_end30-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings:
.Lfunc_begin31:
	.cfi_startproc
	ldr	x8, [x1, #720]
	cmp	x8, #6
	b.hi	.LBB31_8
	cmp	x2, x8
	b.hs	.LBB31_8
	sub	sp, sp, #208
	.cfi_def_cfa_offset 208
	stp	x29, x30, [sp, #112]
	stp	x28, x27, [sp, #128]
	stp	x26, x25, [sp, #144]
	stp	x24, x23, [sp, #160]
	stp	x22, x21, [sp, #176]
	stp	x20, x19, [sp, #192]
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
	mov	w8, #56
	madd	x8, x2, x8, x1
	ldp	x21, x23, [x8, #424]
	subs	x24, x21, x23
	b.lo	.LBB31_21
	cmp	x21, #65
	b.hs	.LBB31_21
	ldp	x25, x10, [x8, #384]
	mov	x19, x5
	ldp	x11, x9, [x8, #400]
	mov	x29, x1
	ldr	x27, [x8, #416]
	mov	x28, x0
	stp	x11, x10, [sp, #16]
	str	x9, [sp, #8]
	cbz	x4, .LBB31_9
	lsl	x26, x4, #3
	mov	x22, x3
	mov	x20, xzr
.LBB31_6:
	ldr	x2, [x22], #8
	mov	x0, x19
	mov	x1, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d
	subs	x26, x26, #8
	mov	x20, x0
	b.ne	.LBB31_6
	lsl	x8, x23, #3
	mov	x0, x28
	umulh	x9, x8, x20
	cmp	xzr, x9
	b.eq	.LBB31_10
	b	.LBB31_21
.LBB31_8:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w22
	.cfi_same_value w23
	.cfi_same_value w24
	.cfi_same_value w25
	.cfi_same_value w26
	.cfi_same_value w27
	.cfi_same_value w28
	.cfi_same_value w30
	.cfi_same_value w29
	str	xzr, [x0]
	ret
.LBB31_9:
	.cfi_restore_state
	.cfi_remember_state
	mov	x20, xzr
	lsl	x8, x23, #3
	mov	x0, x28
	umulh	x9, x8, xzr
	cmp	xzr, x9
	b.ne	.LBB31_21
.LBB31_10:
	mul	x8, x8, x20
	ldr	x11, [x29, #376]
	mov	x9, x29
	cmp	x11, x8
	b.lo	.LBB31_21
	ldr	x10, [x9, #368]
	sub	x11, x11, x8
	cmp	x20, #226
	str	x11, [x9, #376]
	b.hi	.LBB31_21
	add	x9, x10, x11
	stp	x23, x24, [sp, #64]
	add	x23, x19, #1808
	str	x25, [sp]
	stp	x9, x8, [sp, #32]
	stp	x19, x20, [sp, #48]
	cbz	x20, .LBB31_15
	lsl	x22, x21, #3
	mov	x4, xzr
	add	x24, x19, #1816
.LBB31_14:
	add	x8, x23, x4, lsl #3
	add	x0, sp, #80
	add	x3, sp, #32
	mov	x1, x21
	mov	x2, x22
	add	x25, x4, #1
	sub	x8, x8, #1808
	ldr	x26, [x8]
	bl	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvMs0_NtB4_10transcriptNtBY_6TState14query_openings0EB4_
	ldp	x8, x9, [sp, #80]
	cmp	x20, x25
	mov	x4, x25
	stp	x26, x8, [x24, #-8]
	ldp	x8, x10, [sp, #96]
	stp	x9, x8, [x24, #8]
	str	x10, [x24, #24]
	add	x24, x24, #40
	b.ne	.LBB31_14
.LBB31_15:
	cbz	x27, .LBB31_23
	mov	w8, #10848
	ldr	x24, [sp]
	mov	x21, xzr
	add	x22, x19, x8
	mov	x0, x28
	mov	x8, x29
.LBB31_17:
	cmp	x20, #227
	b.hs	.LBB31_21
	tst	x21, #0x1
	mov	x0, x8
	mov	x2, x20
	csel	x1, x23, x22, eq
	csel	x3, x22, x23, eq
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11climb_level
	mov	x8, x0
	mov	x0, x28
	cmp	x8, #1
	b.ne	.LBB31_21
	add	x21, x21, #1
	mov	x20, x1
	mov	x8, x29
	cmp	x27, x21
	b.ne	.LBB31_17
	cmp	x20, #226
	b.ls	.LBB31_24
.LBB31_21:
	str	xzr, [x0]
.LBB31_22:
	ldp	x20, x19, [sp, #192]
	ldp	x22, x21, [sp, #176]
	ldp	x24, x23, [sp, #160]
	ldp	x26, x25, [sp, #144]
	ldp	x28, x27, [sp, #128]
	ldp	x29, x30, [sp, #112]
	add	sp, sp, #208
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
.LBB31_23:
	.cfi_restore_state
	ldr	x24, [sp]
	mov	x0, x28
.LBB31_24:
	cbz	x20, .LBB31_31
	and	x8, x27, #0x1
	mov	w9, #9040
	add	x10, x20, x20, lsl #2
	umaddl	x9, w8, w9, x19
	lsl	x8, x10, #3
	add	x9, x9, #1840
.LBB31_26:
	ldur	x10, [x9, #-24]
	cmp	x10, x24
	b.ne	.LBB31_21
	ldur	x10, [x9, #-16]
	ldr	x11, [sp, #24]
	cmp	x10, x11
	b.ne	.LBB31_21
	ldur	x10, [x9, #-8]
	ldr	x11, [sp, #16]
	cmp	x10, x11
	b.ne	.LBB31_21
	ldr	x10, [x9], #40
	ldr	x11, [sp, #8]
	cmp	x10, x11
	b.ne	.LBB31_21
	subs	x8, x8, #40
	b.ne	.LBB31_26
.LBB31_31:
	add	x1, sp, #32
	mov	w2, #48
	bl	memcpy
	b	.LBB31_22
.Lfunc_end31:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings, .Lfunc_end31-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment:
.Lfunc_begin32:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	str	x30, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	.cfi_remember_state
	mov	x20, x0
	mov	x22, x1
	add	x0, sp, #8
	mov	x1, x20
	mov	x19, x3
	mov	x21, x2
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_digest
	ldr	x8, [sp, #8]
	cbz	x8, .LBB32_3
	ldp	x9, x10, [sp, #16]
	ldr	x8, [x20, #720]
	cmp	x8, #6
	stp	x9, x10, [sp, #48]
	ldp	x11, x9, [sp, #32]
	stp	x11, x9, [sp, #64]
	b.hs	.LBB32_3
	mov	w9, #56
	mov	w0, #1
	madd	x8, x8, x9, x20
	ldp	x9, x10, [sp, #48]
	stp	x9, x10, [x8, #384]
	ldp	x11, x9, [sp, #64]
	stp	x22, x21, [x8, #416]
	str	x19, [x8, #432]
	stp	x11, x9, [x8, #400]
	ldr	x9, [x20, #720]
	add	x8, x9, #1
	str	x8, [x20, #720]
	ldp	x20, x19, [sp, #112]
	ldr	x30, [sp, #80]
	ldp	x22, x21, [sp, #96]
	add	sp, sp, #128
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.LBB32_3:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x20, x19, [sp, #112]
	ldr	x30, [sp, #80]
	ldp	x22, x21, [sp, #96]
	add	sp, sp, #128
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.Lfunc_end32:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment, .Lfunc_end32-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges:
.Lfunc_begin33:
	.cfi_startproc
	cbz	x2, .LBB33_4
	sub	sp, sp, #80
	.cfi_def_cfa_offset 80
	str	x30, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	add	x8, x2, x2, lsl #1
	mov	x20, x1
	mov	x19, x0
	lsl	x21, x8, #3
.LBB33_2:
	add	x0, sp, #8
	mov	x1, x19
	mov	x22, x20
	add	x20, x20, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	ldp	x8, x9, [sp, #8]
	subs	x21, x21, #24
	ldr	x10, [sp, #24]
	stp	x8, x9, [x22]
	str	x10, [x22, #16]
	b.ne	.LBB33_2
	ldp	x20, x19, [sp, #64]
	ldr	x30, [sp, #32]
	ldp	x22, x21, [sp, #48]
	add	sp, sp, #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
.LBB33_4:
	ret
.Lfunc_end33:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges, .Lfunc_end33-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly:
.Lfunc_begin34:
	.cfi_startproc
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	str	x30, [sp, #80]
	stp	x24, x23, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -64
	.cfi_remember_state
	ldr	w8, [x3]
	mov	x19, x4
	mov	x20, x2
	mov	x23, x1
	mov	x21, x0
	tbz	w8, #0, .LBB34_3
	sub	x23, x23, #1
	add	x1, x19, #24
	mov	x0, x21
	mov	x2, x23
	mov	x22, x3
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	tbz	w0, #0, .LBB34_6
	ldp	x21, x24, [x20]
	mov	x0, sp
	ldr	x20, [x20, #16]
	add	x1, x19, #24
	mov	x2, x23
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	add	x0, sp, #56
	add	x1, x22, #8
	mov	x2, sp
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #56]
	mov	w0, #1
	ldp	x10, x30, [sp, #72]
	eor	x8, x8, x21
	eor	x9, x9, x24
	stp	x8, x9, [x19]
	eor	x8, x10, x20
	str	x8, [x19, #16]
	ldp	x20, x19, [sp, #128]
	ldp	x22, x21, [sp, #112]
	ldp	x24, x23, [sp, #96]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.LBB34_3:
	.cfi_restore_state
	.cfi_remember_state
	mov	x0, sp
	mov	x1, x21
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp]
	cbz	x8, .LBB34_6
	ldp	x8, x9, [sp, #8]
	sub	x22, x23, #2
	ldr	x10, [sp, #24]
	add	x1, x19, #48
	mov	x0, x21
	mov	x2, x22
	stp	x8, x9, [sp, #32]
	str	x10, [sp, #48]
	stp	x8, x9, [x19]
	str	x10, [x19, #16]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	tbz	w0, #0, .LBB34_6
	ldp	x21, x23, [x20]
	mov	x0, sp
	ldr	x20, [x20, #16]
	add	x1, x19, #48
	mov	x2, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	ldp	x8, x9, [sp]
	mov	w0, #1
	ldr	x10, [sp, #16]
	eor	x8, x8, x21
	eor	x9, x9, x23
	stp	x8, x9, [x19, #24]
	eor	x8, x10, x20
	str	x8, [x19, #40]
	ldp	x20, x19, [sp, #128]
	ldr	x30, [sp, #80]
	ldp	x22, x21, [sp, #112]
	ldp	x24, x23, [sp, #96]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.LBB34_6:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x20, x19, [sp, #128]
	ldr	x30, [sp, #80]
	ldp	x22, x21, [sp, #112]
	ldp	x24, x23, [sp, #96]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.Lfunc_end34:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly, .Lfunc_end34-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState19sumcheck_round_poly
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind:
.Lfunc_begin35:
	.cfi_startproc
	sub	sp, sp, #80
	.cfi_def_cfa_offset 80
	stp	x30, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	.cfi_remember_state
	mov	x19, x0
	add	x0, sp, #8
	mov	x1, x19
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11next_scalar
	ldr	w8, [sp, #8]
	tbz	w8, #0, .LBB35_2
	ldp	x8, x9, [sp, #16]
	add	x1, sp, #40
	ldr	x10, [sp, #32]
	mov	x0, x19
	stp	x8, x9, [sp, #40]
	str	x10, [sp, #56]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW12absorb_nonce
	tst	x0, #0x1ffff
	cset	w0, eq
	ldp	x30, x19, [sp, #64]
	add	sp, sp, #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.LBB35_2:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x30, x19, [sp, #64]
	add	sp, sp, #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end35:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind, .Lfunc_end35-_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled:
.Lfunc_begin36:
	.cfi_startproc
	cbz	x2, .LBB36_5
	sub	sp, sp, #80
	.cfi_def_cfa_offset 80
	str	x30, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	lsl	x8, x2, #5
	mov	x19, x3
	mov	x20, x1
	mov	x21, x0
	sub	x8, x8, #32
.LBB36_2:
	add	x0, sp, #8
	add	x2, x20, #8
	mov	x1, x19
	mov	x22, x8
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x2, sp, #8
	mov	x0, x21
	mov	x1, x20
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term
	cbz	w0, .LBB36_4
	add	x20, x20, #32
	sub	x8, x22, #32
	cbnz	x22, .LBB36_2
.LBB36_4:
	ldp	x20, x19, [sp, #64]
	ldr	x30, [sp, #32]
	ldp	x22, x21, [sp, #48]
	add	sp, sp, #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.LBB36_5:
	mov	w0, #1
	ret
.Lfunc_end36:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled, .Lfunc_end36-_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled
	.cfi_endproc

	.section	.text._RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term,"ax",@progbits
	.p2align	2
	.type	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term,@function
_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term:
.Lfunc_begin37:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	str	x30, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -64
	.cfi_remember_state
	ldr	x19, [x0]
	cmp	x19, #247
	b.hi	.LBB37_10
	add	x8, x0, #8
	ldrh	w21, [x1]
	add	x20, x8, x19, lsl #5
	cbz	x19, .LBB37_11
	add	x10, x1, #2
	cmp	w21, #3
	mov	w9, #2
	csel	x10, x10, x9, lo
	csel	w11, w21, wzr, lo
	mov	x12, x8
	b	.LBB37_4
.LBB37_3:
	cmp	x12, x20
	mov	x8, x12
	b.eq	.LBB37_9
.LBB37_4:
	ldrh	w13, [x12], #32
	cmp	w13, w21
	b.ne	.LBB37_3
	add	x13, x8, #2
	cmp	w21, #3
	mov	x14, x11
	csel	x13, x13, x9, lo
	mov	x15, x10
.LBB37_6:
	cbz	x14, .LBB37_8
	ldrh	w16, [x13], #2
	sub	x14, x14, #1
	ldrh	w17, [x15], #2
	cmp	w16, w17
	b.eq	.LBB37_6
	b	.LBB37_3
.LBB37_8:
	ldp	x9, x12, [x2]
	mov	w0, #1
	ldp	x10, x11, [x8, #8]
	ldr	x13, [x8, #24]
	ldr	x14, [x2, #16]
	eor	x9, x9, x10
	eor	x10, x12, x11
	stp	x9, x10, [x8, #8]
	eor	x9, x14, x13
	str	x9, [x8, #24]
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #32]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.LBB37_9:
	.cfi_restore_state
	.cfi_remember_state
	cmp	x19, #247
	b.ne	.LBB37_11
.LBB37_10:
	mov	w0, wzr
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #32]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.LBB37_11:
	.cfi_restore_state
	add	x8, sp, #6
	ldrh	w22, [x1, #2]
	ldrh	w23, [x1, #4]
	mov	x24, x0
	add	x0, x8, #2
	mov	x1, x2
	mov	w2, #24
	bl	memcpy
	add	x0, x20, #6
	add	x1, sp, #6
	mov	w2, #26
	strh	w21, [x20]
	strh	w23, [x20, #4]
	strh	w22, [x20, #2]
	bl	memcpy
	add	x8, x19, #1
	mov	w0, #1
	str	x8, [x24]
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #32]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.Lfunc_end37:
	.size	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term, .Lfunc_end37-_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf8add_term
	.cfi_endproc

	.section	.text._RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul,"ax",@progbits
	.p2align	2
	.type	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul,@function
_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul:
.Lfunc_begin38:
	.cfi_startproc
	ldp	x11, x9, [x2, #8]
	mov	x8, xzr
	ldr	x10, [x2]
	mov	x16, xzr
	mov	x15, xzr
	mov	x14, xzr
	mov	w12, #24
	mov	w13, #16896
.LBB38_1:
	lsr	x17, x10, x8
	lsr	x18, x11, x8
	lsr	x2, x9, x8
	add	x8, x8, #6
	and	x17, x17, #0x3f
	and	x18, x18, #0x3f
	and	x2, x2, #0x3f
	umaddl	x17, w17, w12, x1
	cmp	x8, #66
	umaddl	x18, w18, w12, x1
	umaddl	x2, w2, w12, x1
	add	x1, x1, #1536
	ldp	x4, x3, [x17, #8]
	ldr	x17, [x17]
	eor	x14, x17, x14
	ldr	x17, [x18, #16896]
	add	x2, x2, x13
	eor	x16, x3, x16
	ldr	x3, [x18, #16912]
	ldr	x18, [x18, #16904]
	eor	x15, x4, x15
	eor	x14, x14, x17
	ldr	x17, [x2, #16904]
	eor	x16, x16, x3
	ldr	x3, [x2, #16896]
	ldr	x2, [x2, #16912]
	eor	x15, x15, x18
	eor	x14, x14, x3
	eor	x15, x15, x17
	eor	x16, x16, x2
	b.ne	.LBB38_1
	stp	x15, x16, [x0, #8]
	str	x14, [x0]
	ret
.Lfunc_end38:
	.size	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul, .Lfunc_end38-_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	.cfi_endproc

	.section	.text._RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill,"ax",@progbits
	.p2align	2
	.type	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill,@function
_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill:
.Lfunc_begin39:
	.cfi_startproc
	sub	sp, sp, #208
	.cfi_def_cfa_offset 208
	stp	x29, x30, [sp, #112]
	stp	x28, x27, [sp, #128]
	stp	x26, x25, [sp, #144]
	stp	x24, x23, [sp, #160]
	stp	x22, x21, [sp, #176]
	stp	x20, x19, [sp, #192]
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
	mov	w9, #3
	mov	w10, #16896
	mov	w11, #11
	stp	xzr, x9, [sp, #48]
	mov	w9, #33792
	add	x10, x0, x10
	add	x12, x0, x9
	ldr	x9, [x1]
	stp	x10, x11, [sp, #80]
	mov	x8, xzr
	mov	w13, #27
	mov	w14, #24
	str	x9, [sp, #32]
	ldp	x9, x10, [x1, #8]
	stp	x0, x11, [sp, #64]
	stp	x12, x11, [sp, #96]
	str	x10, [sp, #24]
	add	x10, sp, #48
	add	x10, x10, #16
	str	x10, [sp]
	b	.LBB39_2
.LBB39_1:
	ldp	x8, x10, [sp, #8]
	ldp	x11, x9, [sp, #24]
	add	x8, x8, #1
	cmp	x8, #3
	eor	x9, x9, x11
	stp	x10, x11, [sp, #24]
	b.eq	.LBB39_7
.LBB39_2:
	ldr	x10, [sp]
	stp	x8, x9, [sp, #8]
	add	x11, x10, x8, lsl #4
	ldr	x10, [x11, #8]
	cbz	x10, .LBB39_1
	mov	w8, #1536
	ldr	x15, [x11]
	ldr	x3, [sp, #32]
	madd	x8, x10, x8, x15
	ldp	x2, x1, [sp, #16]
	add	x17, x15, #16
	str	x8, [sp, #40]
.LBB39_4:
	lsl	x9, x3, #1
	and	x10, x13, x3, asr #63
	and	x0, x13, x1, asr #63
	lsl	x11, x2, #1
	and	x12, x13, x2, asr #63
	stp	x2, x1, [x15, #32]
	eor	x4, x10, x9
	lsl	x10, x1, #1
	and	x9, x13, x9, asr #63
	eor	x5, x12, x11
	and	x11, x13, x11, asr #63
	eor	x20, x3, x4
	eor	x6, x0, x10
	lsl	x0, x4, #1
	and	x10, x13, x10, asr #63
	lsl	x8, x5, #1
	eor	x7, x1, x6
	eor	x19, x2, x5
	eor	x21, x9, x0
	lsl	x9, x6, #1
	stp	x4, x5, [x15, #48]
	lsl	x24, x21, #1
	eor	x25, x11, x8
	and	x8, x13, x8, asr #63
	eor	x29, x10, x9
	and	x10, x13, x0, asr #63
	and	x30, x13, x9, asr #63
	lsl	x22, x29, #1
	eor	x27, x2, x25
	eor	x12, x1, x29
	eor	x0, x10, x24
	eor	x23, x3, x21
	eor	x26, x4, x21
	eor	x30, x30, x22
	eor	x10, x3, x0
	stp	xzr, x3, [x15, #16]
	stp	x30, x10, [x15, #208]
	lsl	x10, x25, #1
	eor	x1, x1, x30
	eor	x28, x5, x25
	eor	x3, x7, x29
	eor	x16, x19, x25
	eor	x8, x8, x10
	stp	x6, x20, [x15, #64]
	eor	x11, x6, x29
	eor	x2, x2, x8
	stp	x19, x7, [x15, #80]
	eor	x9, x20, x21
	stp	x2, x1, [x15, #224]
	eor	x1, x4, x0
	eor	x2, x5, x8
	stp	x1, x2, [x15, #240]
	eor	x1, x6, x30
	eor	x2, x20, x0
	stp	x1, x2, [x15, #256]
	eor	x1, x7, x30
	eor	x4, x19, x8
	eor	x2, x29, x30
	eor	x5, x25, x8
	stp	x4, x1, [x15, #272]
	eor	x4, x21, x0
	eor	x1, x23, x0
	stp	x16, x3, [x15, #176]
	stp	x0, x8, [x15, #192]
	eor	x6, x27, x8
	eor	x7, x3, x30
	stp	x4, x5, [x15, #288]
	eor	x4, x28, x8
	eor	x16, x16, x8
	stp	x2, x1, [x15, #304]
	lsl	x3, x8, #1
	and	x8, x13, x10, asr #63
	lsl	x2, x30, #1
	and	x10, x13, x22, asr #63
	stp	xzr, xzr, [x15]
	eor	x5, x26, x0
	stp	x11, x9, [x15, #160]
	eor	x11, x11, x30
	eor	x9, x9, x0
	lsl	x1, x0, #1
	and	x0, x13, x24, asr #63
	stp	x5, x4, [x15, #336]
	eor	x5, x8, x3
	eor	x4, x10, x2
	ldp	x10, x8, [x15, #8]
	stp	x27, x12, [x15, #128]
	eor	x12, x12, x30
	stp	x11, x9, [x15, #352]
	ldr	x11, [x15]
	stp	x6, x12, [x15, #320]
	eor	x6, x0, x1
	ldr	x12, [x15, #40]
	stp	x16, x7, [x15, #368]
	ldp	x9, x16, [x15, #24]
	eor	x11, x11, x6
	eor	x10, x10, x5
	eor	x8, x8, x4
	stp	x11, x10, [x15, #384]
	eor	x11, x12, x4
	mov	x18, xzr
	ldp	x12, x10, [x15, #48]
	eor	x9, x9, x6
	stp	x8, x9, [x15, #400]
	eor	x8, x16, x5
	ldp	x16, x0, [x15, #64]
	stp	x8, x11, [x15, #416]
	eor	x9, x12, x6
	ldp	x12, x8, [x15, #80]
	eor	x10, x10, x5
	stp	x21, x25, [x15, #96]
	stp	x29, x23, [x15, #112]
	eor	x11, x16, x4
	ldr	x16, [x15, #96]
	stp	x9, x10, [x15, #432]
	eor	x10, x0, x6
	eor	x9, x12, x5
	stp	x11, x10, [x15, #448]
	ldp	x11, x12, [x15, #104]
	eor	x8, x8, x4
	stp	x26, x28, [x15, #144]
	stp	x9, x8, [x15, #464]
	eor	x9, x16, x6
	ldr	x16, [x15, #136]
	eor	x8, x11, x5
	ldp	x10, x11, [x15, #120]
	stp	x9, x8, [x15, #480]
	eor	x9, x16, x4
	eor	x12, x12, x4
	ldp	x16, x8, [x15, #144]
	str	x9, [x15, #520]
	eor	x10, x10, x6
	eor	x11, x11, x5
	stp	x12, x10, [x15, #496]
	ldp	x12, x0, [x15, #160]
	eor	x10, x16, x6
	str	x11, [x15, #512]
	eor	x8, x8, x5
	ldp	x16, x11, [x15, #176]
	str	x10, [x15, #528]
	eor	x9, x12, x4
	str	x8, [x15, #536]
	eor	x8, x0, x6
	str	x9, [x15, #544]
	ldp	x9, x12, [x15, #200]
	eor	x10, x11, x4
	eor	x11, x16, x5
	ldr	x16, [x15, #192]
	str	x11, [x15, #560]
	eor	x11, x16, x6
	ldr	x16, [x15, #232]
	str	x8, [x15, #552]
	str	x10, [x15, #568]
	eor	x9, x9, x5
	eor	x12, x12, x4
	ldp	x8, x10, [x15, #216]
	str	x11, [x15, #576]
	eor	x11, x16, x4
	str	x9, [x15, #584]
	ldp	x16, x9, [x15, #240]
	str	x12, [x15, #592]
	eor	x8, x8, x6
	eor	x10, x10, x5
	str	x11, [x15, #616]
	ldp	x12, x0, [x15, #256]
	str	x8, [x15, #600]
	eor	x8, x16, x6
	str	x10, [x15, #608]
	eor	x9, x9, x5
	ldp	x16, x10, [x15, #272]
	str	x8, [x15, #624]
	eor	x11, x12, x4
	str	x9, [x15, #632]
	eor	x9, x0, x6
	str	x11, [x15, #640]
	ldp	x11, x12, [x15, #296]
	eor	x8, x10, x4
	eor	x10, x16, x5
	ldr	x16, [x15, #288]
	str	x10, [x15, #656]
	eor	x10, x16, x6
	ldr	x16, [x15, #328]
	str	x9, [x15, #648]
	str	x8, [x15, #664]
	eor	x8, x11, x5
	eor	x12, x12, x4
	ldp	x9, x11, [x15, #312]
	str	x10, [x15, #672]
	eor	x10, x16, x4
	str	x8, [x15, #680]
	ldp	x16, x8, [x15, #336]
	str	x12, [x15, #688]
	eor	x9, x9, x6
	eor	x11, x11, x5
	str	x10, [x15, #712]
	ldp	x12, x0, [x15, #352]
	str	x9, [x15, #696]
	eor	x9, x16, x6
	str	x11, [x15, #704]
	eor	x8, x8, x5
	ldp	x16, x11, [x15, #368]
	str	x8, [x15, #728]
	eor	x8, x0, x6
	str	x9, [x15, #720]
	lsl	x9, x6, #1
	lsl	x10, x5, #1
	and	x0, x13, x3, asr #63
	str	x8, [x15, #744]
	eor	x7, x11, x4
	eor	x11, x16, x5
	and	x16, x13, x1, asr #63
	lsl	x1, x4, #1
	and	x8, x13, x2, asr #63
	eor	x12, x12, x4
	str	x12, [x15, #736]
	eor	x12, x0, x10
	mov	x2, x17
	str	x11, [x15, #752]
	eor	x11, x16, x9
	eor	x0, x8, x1
	str	x7, [x15, #760]
.LBB39_5:
	orr	x8, x18, #0x20
	ldp	x16, x3, [x2, #-16]
	madd	x8, x8, x14, x15
	ldr	x4, [x2], #24
	add	x18, x18, #1
	eor	x16, x16, x11
	eor	x3, x3, x12
	cmp	x18, #32
	stp	x16, x3, [x8]
	eor	x16, x4, x0
	str	x16, [x8, #16]
	b.ne	.LBB39_5
	and	x8, x13, x9, asr #63
	and	x9, x13, x10, asr #63
	and	x10, x13, x1, asr #63
	add	x15, x15, #1536
	add	x17, x17, #1536
	eor	x3, x8, x11, lsl #1
	ldr	x8, [sp, #40]
	eor	x2, x9, x12, lsl #1
	eor	x1, x10, x0, lsl #1
	cmp	x15, x8
	b.ne	.LBB39_4
	b	.LBB39_1
.LBB39_7:
	ldp	x20, x19, [sp, #192]
	ldp	x22, x21, [sp, #176]
	ldp	x24, x23, [sp, #160]
	ldp	x26, x25, [sp, #144]
	ldp	x28, x27, [sp, #128]
	ldp	x29, x30, [sp, #112]
	add	sp, sp, #208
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
.Lfunc_end39:
	.size	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill, .Lfunc_end39-_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	.cfi_endproc

	.section	.text._RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement,"ax",@progbits
	.p2align	2
	.type	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement,@function
_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement:
.Lfunc_begin40:
	.cfi_startproc
	mov	w8, #24
	madd	x8, x1, x8, x0
	ldr	x9, [x8, #128]!
	cbz	x9, .LBB40_2
	ldp	x0, x1, [x8, #8]
	ret
.LBB40_2:
	mov	x1, xzr
	mov	x0, xzr
	ret
.Lfunc_end40:
	.size	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement, .Lfunc_end40-_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement
	.cfi_endproc

	.section	.text._RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf,"ax",@progbits
	.p2align	2
	.type	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf,@function
_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf:
.Lfunc_begin41:
	.cfi_startproc
	ldr	x8, [x0, #24]
	cbz	x8, .LBB41_9
	ldr	x9, [x0, #16]
	lsl	x10, x8, #3
	mov	x8, xzr
.LBB41_2:
	ldr	x11, [x9, x8, lsl #3]
	cmp	x11, x1
	b.eq	.LBB41_4
	subs	x10, x10, #8
	add	x8, x8, #1
	b.ne	.LBB41_2
	b	.LBB41_9
.LBB41_4:
	ldp	x10, x9, [x0, #32]
	add	x1, x10, x9
	cmp	x1, #64
	b.hi	.LBB41_9
	cbz	x1, .LBB41_27
	lsl	x10, x10, #3
	ldr	x12, [x0, #8]
	umulh	x11, x8, x10
	mul	x8, x8, x10
	cmp	xzr, x11
	lsl	x11, x1, #3
	cset	w13, ne
	subs	x8, x12, x8
	csinc	w13, w13, wzr, hs
	subs	x12, x8, x10
	add	x8, x2, x11
	cbz	w13, .LBB41_11
	sub	x9, x11, #8
	cmp	x9, #24
	b.hs	.LBB41_14
	mov	x9, x2
	b	.LBB41_17
.LBB41_9:
	mov	x0, xzr
.LBB41_10:
	ret
.LBB41_11:
	b.hs	.LBB41_19
	sub	x9, x11, #8
	cmp	x9, #24
	b.hs	.LBB41_24
	mov	x9, x2
	b	.LBB41_28
.LBB41_14:
	lsr	x9, x9, #3
	add	x12, x2, #16
	add	x10, x9, #1
	and	x11, x10, #0x3ffffffffffffffc
	and	x13, x10, #0x3ffffffffffffffc
	add	x9, x2, x11, lsl #3
.LBB41_15:
	subs	x13, x13, #4
	stp	xzr, xzr, [x12, #-16]
	stp	xzr, xzr, [x12], #32
	b.ne	.LBB41_15
	cmp	x10, x11
	b.eq	.LBB41_27
.LBB41_17:
	mov	w0, #1
.LBB41_18:
	str	xzr, [x9], #8
	cmp	x9, x8
	b.ne	.LBB41_18
	b	.LBB41_10
.LBB41_19:
	ldr	x13, [x0]
	neg	x11, x9, lsl #3
	mov	x8, xzr
	mov	w0, #1
	add	x12, x13, x12
	b	.LBB41_21
.LBB41_20:
	add	x11, x11, #8
	str	xzr, [x2, x8, lsl #3]
	add	x8, x8, #1
	cmp	x10, x11
	b.eq	.LBB41_10
.LBB41_21:
	cmp	x8, x9
	b.lo	.LBB41_20
	cmp	x10, x11
	b.ls	.LBB41_20
	add	x13, x12, x11
	ldrb	w14, [x13, #1]
	ldrb	w15, [x13]
	ldrb	w16, [x13, #3]
	ldrb	w17, [x13, #2]
	ldrb	w18, [x13, #5]
	ldrb	w3, [x13, #4]!
	ldrb	w4, [x13, #2]
	lsl	x17, x17, #16
	ldrb	w13, [x13, #3]
	orr	x14, x15, x14, lsl #8
	lsl	w4, w4, #16
	orr	x15, x17, x16, lsl #24
	orr	w16, w3, w18, lsl #8
	orr	w13, w4, w13, lsl #24
	orr	x14, x15, x14
	orr	w13, w13, w16
	orr	x13, x14, x13, lsl #32
	add	x11, x11, #8
	str	x13, [x2, x8, lsl #3]
	add	x8, x8, #1
	cmp	x10, x11
	b.ne	.LBB41_21
	b	.LBB41_10
.LBB41_24:
	lsr	x9, x9, #3
	add	x12, x2, #16
	add	x10, x9, #1
	and	x11, x10, #0x3ffffffffffffffc
	and	x13, x10, #0x3ffffffffffffffc
	add	x9, x2, x11, lsl #3
.LBB41_25:
	subs	x13, x13, #4
	stp	xzr, xzr, [x12, #-16]
	stp	xzr, xzr, [x12], #32
	b.ne	.LBB41_25
	cmp	x10, x11
	b.ne	.LBB41_28
.LBB41_27:
	mov	w0, #1
	ret
.LBB41_28:
	mov	w0, #1
.LBB41_29:
	str	xzr, [x9], #8
	cmp	x9, x8
	b.ne	.LBB41_29
	b	.LBB41_10
.Lfunc_end41:
	.size	_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf, .Lfunc_end41-_RNvMs_NtCsemcRClSg8DH_9native_vm10transcriptNtB4_4Rows4leaf
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim:
.Lfunc_begin42:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #1248
	.cfi_def_cfa_offset 1344
	ldr	xzr, [sp]
	mov	w8, #38400
	mov	x9, x7
	stp	x6, x5, [sp, #8]
	stp	x0, x4, [sp, #48]
	stp	x3, x1, [sp, #24]
	str	x2, [sp, #40]
	str	x7, [sp, #72]
.LBB42_1:
	subs	x8, x8, #24
	stp	xzr, xzr, [x9, #8]
	str	xzr, [x9], #24
	b.ne	.LBB42_1
	b	.LBB42_3
.LBB42_2:
	ldr	x8, [sp, #80]
	cmp	x8, #36
	b.eq	.LBB42_12
.LBB42_3:
	mov	x14, x8
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.2
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2
	add	x13, x8, x14, lsl #6
	ldp	x10, x9, [x13]
	ldr	x8, [x13, #16]
	add	x9, x9, x10, lsl #6
	add	x10, x9, x8
	cmp	x10, x9
	b.lo	.LBB42_17
	cmp	x10, #1601
	b.hs	.LBB42_17
	ldr	x10, [sp, #56]
	mov	w12, #24
	ldr	x11, [sp, #72]
	madd	x10, x14, x12, x10
	ldr	x26, [x13, #24]
	str	x13, [sp, #64]
	madd	x23, x9, x12, x11
	madd	x25, x8, x12, x23
	ldp	x11, x22, [x10]
	ldr	x20, [x10, #16]
	add	x8, x14, #1
	stp	x8, x14, [sp, #80]
	str	x20, [sp, #96]
.LBB42_6:
	mov	w8, #1
	ldp	x19, x24, [x23]
	lsl	x20, x8, x26
	ldr	x27, [x23, #16]
	mov	x1, x11
	add	x26, x26, #1
	mov	x28, x11
	mov	x0, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x21, x0
	mov	x0, x20
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	ldr	x1, [sp, #96]
	mov	x29, x22
	mov	x22, x0
	mov	x0, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	eor	x8, x21, x19
	eor	x9, x22, x24
	mov	x11, x28
	stp	x8, x9, [x23]
	eor	x8, x0, x27
	mov	x22, x29
	str	x8, [x23, #16]
	add	x23, x23, #24
	cmp	x23, x25
	b.ne	.LBB42_6
	ldr	x8, [sp, #88]
	mov	w27, #1
	sub	x8, x8, #35
	cmn	x8, #6
	b.lo	.LBB42_2
	ldr	x12, [sp, #64]
	ldr	x9, [x12, #32]
	ldr	x8, [x12, #48]
	lsl	x9, x9, #6
	add	x10, x9, x8
	cmp	x10, x9
	b.lo	.LBB42_17
	cmp	x10, #1600
	b.hi	.LBB42_17
	mov	w11, #24
	ldr	x10, [sp, #72]
	ldr	x25, [x12, #56]
	madd	x23, x9, x11, x10
	madd	x8, x8, x11, x23
	str	x8, [sp, #88]
.LBB42_11:
	lsl	x20, x27, x25
	ldp	x26, x19, [x23]
	ldr	x24, [x23, #16]
	mov	x1, x28
	add	x25, x25, #1
	mov	x0, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x21, x0
	mov	x0, x20
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	ldr	x1, [sp, #96]
	mov	x22, x0
	mov	x0, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	eor	x8, x21, x26
	eor	x9, x22, x19
	mov	x22, x29
	stp	x8, x9, [x23]
	eor	x8, x0, x24
	str	x8, [x23, #16]
	ldr	x8, [sp, #88]
	add	x23, x23, #24
	cmp	x23, x8
	b.ne	.LBB42_11
	b	.LBB42_2
.LBB42_12:
	add	x19, sp, #104
	mov	w1, wzr
	mov	w2, #384
	add	x0, x19, #8
	str	xzr, [sp, #104]
	bl	memset
	ldr	x8, [sp, #40]
	subs	x24, x8, #4
	b.lo	.LBB42_17
	ldr	x0, [sp, #32]
	add	x2, x19, #8
	mov	w1, #4
	mov	w3, #16
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	tbz	w0, #0, .LBB42_17
	str	x1, [sp, #104]
	add	x0, sp, #496
	mov	w1, wzr
	mov	w2, #728
	bl	memset
	ldr	x8, [sp, #32]
	add	x0, sp, #496
	mov	x2, x24
	add	x1, x8, #96
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	tbz	w0, #0, .LBB42_17
	ldr	x1, [sp, #24]
	add	x0, sp, #496
	mov	w2, #1
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	cbz	w0, .LBB42_17
	ldp	x8, x2, [sp, #8]
	add	x0, sp, #1224
	ldr	x1, [sp, #24]
	ldp	x19, x20, [x8]
	ldr	x21, [x8, #16]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x22, [sp, #48]
	ldr	x8, [sp, #1224]
	add	x1, sp, #104
	ldr	x9, [sp, #1232]
	ldr	x10, [sp, #1240]
	mov	w2, #392
	add	x0, x22, #32
	eor	x19, x8, x19
	eor	x20, x9, x20
	eor	x21, x10, x21
	bl	memcpy
	add	x0, x22, #424
	add	x1, sp, #496
	mov	w2, #728
	bl	memcpy
	mov	w8, #1
	stp	x20, x21, [x22, #16]
	stp	x8, x19, [x22]
	b	.LBB42_18
.LBB42_17:
	ldr	x8, [sp, #48]
	str	xzr, [x8]
.LBB42_18:
	add	sp, sp, #1248
	.cfi_def_cfa_offset 96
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
.Lfunc_end42:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim, .Lfunc_end42-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open:
.Lfunc_begin43:
	.cfi_startproc
	sub	sp, sp, #448
	.cfi_def_cfa_offset 448
	stp	x29, x30, [sp, #352]
	stp	x28, x27, [sp, #368]
	stp	x26, x25, [sp, #384]
	stp	x24, x23, [sp, #400]
	stp	x22, x21, [sp, #416]
	stp	x20, x19, [sp, #432]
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
	mov	x24, x0
	str	x1, [sp, #128]
	ldr	x23, [sp, #448]
	add	x0, sp, #328
	mov	x1, x24
	mov	x29, x7
	mov	x26, x6
	mov	x25, x5
	mov	x21, x4
	str	x3, [sp, #144]
	mov	x22, x2
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	ldp	x19, x20, [x21]
	add	x0, sp, #176
	ldp	x27, x28, [x25]
	add	x1, sp, #328
	str	x21, [sp, #136]
	ldr	x21, [x21, #16]
	mov	x2, x26
	ldr	x25, [x25, #16]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #176]
	add	x0, sp, #176
	ldr	x10, [sp, #192]
	add	x1, sp, #328
	add	x2, sp, #304
	eor	x8, x8, x27
	eor	x9, x9, x28
	stp	x8, x9, [sp, #304]
	eor	x8, x10, x25
	str	x8, [sp, #320]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #176]
	mov	x25, x23
	ldr	x10, [sp, #192]
	add	x0, sp, #176
	add	x2, sp, #152
	add	x5, x22, #6
	mov	x1, x24
	mov	w3, #3
	eor	x8, x8, x19
	eor	x9, x9, x20
	stp	x8, x9, [sp, #152]
	add	x9, x22, #6
	eor	x8, x10, x21
	str	x9, [x25], #8
	mov	x4, x25
	str	x8, [sp, #168]
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	ldr	x8, [sp, #176]
	cbz	x8, .LBB43_18
	ldp	x21, x19, [sp, #184]
	add	x1, x23, #872
	ldr	x20, [sp, #200]
	mov	x0, x24
	mov	w2, #64
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	tbz	w0, #0, .LBB43_18
	subs	x11, x22, #4
	b.lo	.LBB43_18
	ldr	x9, [sp, #136]
	mov	w10, #8
	str	x29, [sp, #112]
	ldr	x8, [x9, #416]
	add	x9, x9, #424
	cmp	x8, #31
	csel	x8, x8, xzr, lo
	csel	x10, x9, x10, lo
	subs	x29, x8, x11
	b.lo	.LBB43_18
	ldr	x12, [sp, #144]
	str	x21, [sp, #48]
	ldr	x8, [x12, #416]
	cmp	x8, #31
	csel	x9, x8, xzr, lo
	subs	x28, x9, x11
	b.lo	.LBB43_18
	mov	w9, #24
	stp	x20, x19, [sp, #8]
	ldr	x20, [sp, #112]
	madd	x0, x22, x9, x25
	stp	x10, x11, [sp, #32]
	add	x9, x12, #424
	add	x10, x20, #39, lsl #12
	str	x22, [sp, #24]
	cmp	x8, #31
	add	x22, x10, #1536
	mov	w8, #8
	mov	w1, #6
	mov	x2, x22
	mov	w3, #64
	csel	x19, x9, x8, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	cmp	x0, #1
	b.ne	.LBB43_18
	ldp	x9, x21, [sp, #32]
	mov	w8, #24
	mov	x1, x29
	mov	x3, x22
	mov	w4, #50
	madd	x0, x21, x8, x9
	mov	w9, #31744
	mov	w8, #38400
	movk	w9, #2, lsl #16
	add	x2, x20, x8
	add	x5, x20, x9
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights
	cbz	w0, .LBB43_19
	mov	w8, #24
	mov	x1, x28
	mov	x2, x20
	madd	x0, x21, x8, x19
	add	x8, x20, #40, lsl #12
	mov	w4, #25
	add	x5, x8, #512
	add	x8, x20, #39, lsl #12
	add	x3, x8, #2136
	str	x5, [sp, #96]
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights
	cbz	w0, .LBB43_19
	add	x8, x20, #40, lsl #12
	mov	x9, xzr
	str	x25, [sp, #56]
	add	x8, x8, #3200
	str	x22, [sp, #88]
	stp	x23, x8, [sp, #64]
	b	.LBB43_10
.LBB43_9:
	ldr	x9, [sp, #104]
	ldr	x25, [sp, #56]
	ldr	x22, [sp, #88]
	cmp	x9, #27
	b.eq	.LBB43_20
.LBB43_10:
	mov	x24, x9
	mov	w9, #24
	ldr	x8, [sp, #72]
	madd	x2, x24, x9, x8
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.3
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3
	add	x0, sp, #304
	add	x1, sp, #328
	add	x19, x8, x24, lsl #6
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x20, [x19, #8]
	add	x9, x20, x8
	cmp	x9, x8
	b.lo	.LBB43_18
	cmp	x9, #64
	b.hi	.LBB43_18
	ldr	x9, [x19]
	mov	w23, #24
	ldr	x10, [sp, #96]
	madd	x21, x8, x23, x10
	str	x19, [sp, #80]
	ldr	x19, [x19, #24]
	add	x8, x24, #1
	add	x0, sp, #176
	add	x1, sp, #304
	madd	x2, x9, x23, x22
	str	x24, [sp, #120]
	str	x8, [sp, #104]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	madd	x8, x20, x23, x21
	ldp	x28, x29, [sp, #176]
	ldr	x26, [sp, #192]
	str	x8, [sp, #144]
.LBB43_13:
	mov	w8, #1
	ldp	x23, x22, [x21]
	lsl	x24, x8, x19
	ldr	x20, [x21, #16]
	mov	x1, x28
	add	x19, x19, #1
	mov	x0, x24
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x25, x0
	mov	x0, x24
	mov	x1, x29
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x27, x0
	mov	x0, x24
	mov	x1, x26
	mov	w24, #1
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	eor	x8, x25, x23
	eor	x9, x27, x22
	stp	x8, x9, [x21]
	eor	x8, x0, x20
	str	x8, [x21, #16]
	ldr	x8, [sp, #144]
	add	x21, x21, #24
	cmp	x21, x8
	b.ne	.LBB43_13
	ldp	x19, x9, [sp, #112]
	mov	w8, #32767
	movk	w8, #2018, lsl #16
	ldr	x23, [sp, #64]
	lsr	x8, x8, x9
	tbnz	w8, #0, .LBB43_9
	ldp	x10, x9, [sp, #80]
	mov	w21, #24
	add	x0, sp, #176
	add	x1, sp, #304
	mov	x22, x23
	ldr	x8, [x10, #32]
	ldp	x20, x19, [x10, #48]
	madd	x2, x8, x21, x9
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #96]
	madd	x9, x20, x21, x8
	ldr	x26, [sp, #192]
	mov	x20, x8
	str	x9, [sp, #144]
	ldp	x9, x29, [sp, #176]
	str	x9, [sp, #120]
.LBB43_16:
	lsl	x25, x24, x19
	ldp	x21, x28, [x20]
	ldr	x1, [sp, #120]
	ldr	x23, [x20, #16]
	add	x19, x19, #1
	mov	x0, x25
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x27, x0
	mov	x0, x25
	mov	x1, x29
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x24, x0
	mov	x0, x25
	mov	x1, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	eor	x8, x27, x21
	eor	x9, x24, x28
	mov	w24, #1
	stp	x8, x9, [x20]
	eor	x8, x0, x23
	str	x8, [x20, #16]
	ldr	x8, [sp, #144]
	add	x20, x20, #24
	cmp	x20, x8
	b.ne	.LBB43_16
	ldr	x19, [sp, #112]
	mov	x23, x22
	b	.LBB43_9
.LBB43_18:
	mov	w0, wzr
.LBB43_19:
	ldp	x20, x19, [sp, #432]
	ldp	x22, x21, [sp, #416]
	ldp	x24, x23, [sp, #400]
	ldp	x26, x25, [sp, #384]
	ldp	x28, x27, [sp, #368]
	ldp	x29, x30, [sp, #352]
	add	sp, sp, #448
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
.LBB43_20:
	.cfi_restore_state
	ldr	x9, [sp, #136]
	mov	w10, #8
	add	x0, sp, #304
	mov	x4, x25
	mov	w5, #4
	ldr	x8, [x9, #24]
	add	x9, x9, #32
	cmp	x8, #17
	csel	x1, x8, xzr, lo
	csel	x2, x9, x10, lo
	mov	x3, x1
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	ldp	x1, x2, [sp, #32]
	add	x0, sp, #176
	add	x3, x23, #104
	mov	x4, x2
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	add	x0, sp, #208
	add	x1, sp, #304
	add	x2, sp, #176
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x2, [sp, #24]
	ldr	x1, [sp, #128]
	add	x0, sp, #232
	mov	x3, x25
	mov	x4, x2
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	mov	w8, #31744
	add	x0, sp, #176
	add	x3, x23, #872
	movk	w8, #2, lsl #16
	mov	w2, #64
	mov	w4, #64
	add	x1, x19, x8
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	add	x0, sp, #256
	add	x1, sp, #208
	add	x2, sp, #176
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #304
	add	x1, sp, #232
	add	x2, sp, #328
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x1, [sp, #96]
	add	x0, sp, #176
	add	x3, x23, #872
	mov	w2, #64
	mov	w4, #64
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	add	x0, sp, #280
	add	x1, sp, #304
	add	x2, sp, #176
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x11, [sp, #280]
	ldr	x12, [sp, #296]
	ldp	x9, x10, [sp, #256]
	eor	x8, x8, x9
	ldr	x9, [sp, #272]
	eor	x10, x11, x10
	ldr	x11, [sp, #48]
	cmp	x8, x11
	eor	x8, x12, x9
	ldp	x9, x11, [sp, #8]
	ccmp	x10, x11, #0, eq
	ccmp	x8, x9, #0, eq
	cset	w0, eq
	b	.LBB43_19
.Lfunc_end43:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open, .Lfunc_end43-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase:
.Lfunc_begin44:
	.cfi_startproc
	ldr	x8, [x2, #20120]
	mov	w9, #20128
	ldr	x11, [x2, #20848]
	mov	w10, #8
	mov	w12, #20856
	add	x9, x2, x9
	cmp	x8, #31
	mov	x6, x3
	add	x12, x2, x12
	csel	x3, x8, xzr, lo
	csel	x2, x9, x10, lo
	cmp	x11, #138
	mov	x7, x4
	csel	x4, x12, x10, lo
	csel	x5, x11, xzr, lo
	b	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak
.Lfunc_end44:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase, .Lfunc_end44-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights:
.Lfunc_begin45:
	.cfi_startproc
	sub	sp, sp, #368
	.cfi_def_cfa_offset 368
	stp	x29, x30, [sp, #272]
	stp	x28, x27, [sp, #288]
	stp	x26, x25, [sp, #304]
	stp	x24, x23, [sp, #320]
	stp	x22, x21, [sp, #336]
	stp	x20, x19, [sp, #352]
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
	str	x3, [sp, #64]
	mov	x20, x2
	add	x2, sp, #80
	mov	w3, #2
	mov	x22, x5
	mov	x23, x4
	stp	xzr, xzr, [sp, #112]
	stp	xzr, xzr, [sp, #96]
	stp	xzr, xzr, [sp, #80]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	cmp	x0, #1
	str	x0, [sp, #8]
	b.ne	.LBB45_8
	mov	w8, #41
	mov	w9, #25
	mov	w10, #24
	mul	w8, w23, w8
	mov	x24, xzr
	stp	xzr, xzr, [x22]
	stp	xzr, xzr, [x22, #24]
	stp	xzr, xzr, [x22, #40]
	ubfx	w8, w8, #10, #6
	stp	xzr, xzr, [x22, #56]
	stp	xzr, xzr, [x22, #72]
	msub	w8, w8, w9, w23
	stp	xzr, xzr, [x22, #88]
	stp	xzr, xzr, [x22, #104]
	stp	xzr, xzr, [x22, #120]
	and	x8, x8, #0xff
	stp	xzr, xzr, [x22, #152]
	sub	x9, x23, x8
	str	x8, [sp, #56]
	ldr	x8, [sp, #64]
	madd	x10, x9, x10, x8
	stp	xzr, xzr, [x22, #136]
	add	x23, sp, #128
	add	x8, x8, #600
	stp	xzr, xzr, [x22, #168]
	stp	xzr, xzr, [x22, #184]
	stp	xzr, xzr, [x22, #200]
	stp	xzr, xzr, [x22, #216]
	stp	x10, x9, [sp, #40]
	mov	x10, x22
	sub	x9, x9, #25
	stp	xzr, xzr, [x22, #232]
	stp	xzr, xzr, [x22, #248]
	stp	xzr, xzr, [x22, #264]
	stp	xzr, xzr, [x22, #296]
	stp	xzr, xzr, [x22, #280]
	stp	xzr, xzr, [x22, #312]
	stp	xzr, xzr, [x22, #344]
	stp	xzr, xzr, [x22, #328]
	stp	xzr, xzr, [x22, #360]
	stp	xzr, xzr, [x22, #392]
	stp	xzr, xzr, [x22, #376]
	stp	xzr, xzr, [x22, #408]
	stp	xzr, xzr, [x22, #440]
	stp	xzr, xzr, [x22, #424]
	stp	xzr, xzr, [x22, #456]
	stp	xzr, xzr, [x22, #488]
	stp	xzr, xzr, [x22, #472]
	str	xzr, [x22, #520]
	stp	xzr, xzr, [x22, #504]
	str	xzr, [x22, #544]
	str	xzr, [x22, #536]
	str	xzr, [x22, #528]
	str	xzr, [x22, #568]
	str	xzr, [x22, #560]
	str	xzr, [x22, #552]
	str	xzr, [x22, #592]
	str	xzr, [x22, #584]
	str	xzr, [x22, #576]
	str	xzr, [x22, #616]
	str	xzr, [x22, #608]
	str	xzr, [x22, #600]
	str	xzr, [x22, #640]
	str	xzr, [x22, #632]
	str	xzr, [x22, #624]
	str	xzr, [x22, #664]
	str	xzr, [x22, #656]
	str	xzr, [x22, #648]
	str	xzr, [x22, #688]
	str	xzr, [x22, #680]
	str	xzr, [x22, #672]
	str	xzr, [x22, #712]
	str	xzr, [x22, #704]
	str	xzr, [x22, #696]
	str	xzr, [x22, #736]
	str	xzr, [x22, #728]
	str	xzr, [x22, #720]
	str	xzr, [x22, #760]
	str	xzr, [x22, #752]
	str	xzr, [x22, #744]
	str	xzr, [x22, #784]
	str	xzr, [x22, #776]
	str	xzr, [x22, #768]
	str	xzr, [x22, #808]
	str	xzr, [x22, #800]
	str	xzr, [x22, #792]
	str	xzr, [x22, #832]
	str	xzr, [x22, #824]
	str	xzr, [x22, #816]
	str	xzr, [x22, #856]
	str	xzr, [x22, #848]
	str	xzr, [x22, #840]
	str	xzr, [x22, #880]
	str	xzr, [x22, #872]
	str	xzr, [x22, #864]
	str	xzr, [x22, #904]
	str	xzr, [x22, #896]
	str	xzr, [x22, #888]
	str	xzr, [x22, #928]
	str	xzr, [x22, #920]
	str	xzr, [x22, #912]
	str	xzr, [x22, #952]
	str	xzr, [x22, #944]
	str	xzr, [x22, #936]
	str	xzr, [x22, #976]
	str	xzr, [x22, #968]
	str	xzr, [x22, #960]
	str	xzr, [x22, #1000]
	str	xzr, [x22, #992]
	str	xzr, [x22, #984]
	str	xzr, [x22, #1024]
	str	xzr, [x22, #1016]
	str	xzr, [x22, #1008]
	str	xzr, [x22, #1048]
	str	xzr, [x22, #1040]
	str	xzr, [x22, #1032]
	str	xzr, [x22, #1072]
	str	xzr, [x22, #1064]
	str	xzr, [x22, #1056]
	str	xzr, [x22, #1096]
	str	xzr, [x22, #1088]
	str	xzr, [x22, #1080]
	str	xzr, [x22, #1120]
	str	xzr, [x22, #1112]
	str	xzr, [x22, #1104]
	str	xzr, [x22, #1144]
	str	xzr, [x22, #1136]
	str	xzr, [x22, #1128]
	str	xzr, [x22, #1168]
	str	xzr, [x22, #1160]
	str	xzr, [x22, #1152]
	str	xzr, [x22, #1192]
	str	xzr, [x22, #1184]
	str	xzr, [x22, #1176]
	str	xzr, [x22, #1216]
	str	xzr, [x22, #1208]
	str	xzr, [x22, #1200]
	str	xzr, [x22, #1240]
	str	xzr, [x22, #1232]
	str	xzr, [x22, #1224]
	str	xzr, [x22, #1264]
	str	xzr, [x22, #1256]
	str	xzr, [x22, #1248]
	str	xzr, [x22, #1288]
	str	xzr, [x22, #1280]
	str	xzr, [x22, #1272]
	str	xzr, [x22, #1312]
	str	xzr, [x22, #1304]
	str	xzr, [x22, #1296]
	str	xzr, [x22, #1336]
	str	xzr, [x22, #1328]
	str	xzr, [x22, #1320]
	str	xzr, [x22, #1360]
	str	xzr, [x22, #1352]
	str	xzr, [x22, #1344]
	str	xzr, [x22, #1384]
	str	xzr, [x22, #1376]
	str	xzr, [x22, #1368]
	str	xzr, [x22, #1408]
	str	xzr, [x22, #1400]
	str	xzr, [x22, #1392]
	str	xzr, [x22, #1432]
	str	xzr, [x22, #1424]
	str	xzr, [x22, #1416]
	str	xzr, [x22, #1456]
	str	xzr, [x22, #1448]
	str	xzr, [x22, #1440]
	str	xzr, [x22, #1480]
	str	xzr, [x22, #1472]
	str	xzr, [x22, #1464]
	str	xzr, [x22, #1504]
	str	xzr, [x22, #1496]
	str	xzr, [x22, #1488]
	str	xzr, [x22, #1528]
	str	xzr, [x22, #1520]
	str	xzr, [x22, #1512]
	mov	w22, #1600
	stp	x8, x9, [sp, #16]
	str	xzr, [x10, #16]!
	str	x10, [sp, #32]
.LBB45_2:
	add	x0, x23, #56
	add	x1, sp, #80
	mov	w2, #48
	bl	memcpy
	ldp	x8, x11, [sp, #56]
	ldp	x10, x9, [sp, #40]
	mov	x25, xzr
	mov	x27, xzr
	mov	x19, xzr
	stp	x11, x9, [sp, #128]
	cmp	x9, #25
	stp	xzr, xzr, [sp, #232]
	stp	x10, x8, [sp, #144]
	mov	w8, #25
	stp	x8, xzr, [sp, #160]
	mov	w8, #2
	str	x8, [sp, #176]
	b.lo	.LBB45_5
	mov	w21, #24
	ldr	x8, [sp, #64]
	add	x0, sp, #248
	madd	x2, x24, x21, x8
	add	x1, x23, #56
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x25, x27, [sp, #248]
	ldr	x8, [sp, #24]
	ldr	x19, [sp, #264]
	cmp	x8, #25
	b.lo	.LBB45_5
	ldr	x8, [sp, #16]
	madd	x2, x24, x21, x8
	add	x0, sp, #248
	add	x1, x23, #80
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #248]
	ldr	x10, [sp, #264]
	eor	x19, x10, x19
	eor	x25, x8, x25
	eor	x27, x9, x27
.LBB45_5:
	ldr	x29, [sp, #32]
	add	x8, x20, #1536
	sub	x21, x22, #64
	add	x22, x24, #1
	mov	w28, #16
	str	x8, [sp, #72]
.LBB45_6:
	add	x8, x20, x28
	ldp	x26, x24, [x29, #-16]
	ldr	x23, [x29]
	sub	x2, x8, #16
	add	x0, sp, #248
	add	x1, sp, #128
	stp	x25, x27, [sp, #128]
	str	x19, [sp, #144]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #248]
	add	x28, x28, #24
	ldr	x10, [sp, #264]
	cmp	x28, #1552
	eor	x8, x8, x26
	eor	x9, x9, x24
	stp	x8, x9, [x29, #-16]
	eor	x8, x10, x23
	str	x8, [x29], #24
	b.ne	.LBB45_6
	ldr	x20, [sp, #72]
	mov	x24, x22
	add	x23, sp, #128
	mov	x22, x21
	cbnz	x21, .LBB45_2
.LBB45_8:
	ldr	x8, [sp, #8]
	ldp	x20, x19, [sp, #352]
	ldp	x22, x21, [sp, #336]
	ldp	x24, x23, [sp, #320]
	and	w0, w8, #0x1
	ldp	x26, x25, [sp, #304]
	ldp	x28, x27, [sp, #288]
	ldp	x29, x30, [sp, #272]
	add	sp, sp, #368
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
.Lfunc_end45:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights, .Lfunc_end45-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12slot_weights
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer:
.Lfunc_begin46:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #3808
	.cfi_def_cfa_offset 3904
	ldr	xzr, [sp]
	mov	x22, x2
	mov	x23, x1
	mov	x21, x0
	add	x0, sp, #104
	mov	w1, wzr
	mov	w2, #1128
	mov	x20, x4
	mov	x19, x3
	add	x25, sp, #104
	bl	memset
	add	x1, sp, #104
	mov	x0, x21
	mov	w2, #47
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	mov	w8, w0
	mov	w0, wzr
	cbz	w8, .LBB46_37
	str	x19, [sp, #88]
	ldr	x9, [x19, #24]!
	sub	x10, x23, #4
	add	x11, x19, #8
	stp	x21, x22, [sp, #56]
	stp	x20, x10, [sp, #72]
	cmp	x9, #17
	mov	w10, #8
	csel	x26, x9, xzr, lo
	csel	x9, x11, x10, lo
	mov	x8, xzr
	mov	x24, xzr
	mov	x29, xzr
	mov	x21, xzr
	mov	x20, xzr
	str	x19, [sp, #48]
	mov	w22, #1
	add	x28, x9, #16
	adrp	x23, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.4
	add	x23, x23, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.4
	mov	w19, #24
	str	x9, [sp, #96]
	b	.LBB46_4
.LBB46_2:
	mov	x10, xzr
	mov	x11, xzr
	mov	x12, xzr
.LBB46_3:
	add	x0, sp, #2824
	add	x1, sp, #1744
	add	x2, x25, x8
	str	x10, [sp, #1744]
	add	x27, x8, #24
	add	x29, x29, #1
	str	x11, [sp, #1752]
	str	x12, [sp, #1760]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #2824]
	ldr	x9, [sp, #2832]
	cmp	x27, #1128
	ldr	x10, [sp, #2840]
	eor	x20, x8, x20
	eor	x21, x9, x21
	mov	x8, x27
	eor	x24, x10, x24
	b.eq	.LBB46_12
.LBB46_4:
	cbz	x26, .LBB46_2
	lsl	x9, x22, x29
	cmp	x26, #1
	b.ne	.LBB46_7
	mov	x10, xzr
	mov	x11, xzr
	mov	x12, xzr
	mov	x15, xzr
	b	.LBB46_10
.LBB46_7:
	ldr	x16, [sp, #96]
	mov	x10, xzr
	mov	x15, xzr
	mov	x11, xzr
	mov	x12, xzr
	mov	x13, xzr
	mov	x14, xzr
	add	x16, x16, #24
	adrp	x17, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.4+8
	add	x17, x17, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.4+8
	and	x18, x26, #0x1e
.LBB46_8:
	ldp	x0, x5, [x17, #-8]
	add	x17, x17, #16
	ldp	x1, x2, [x16, #-24]
	ldp	x4, x3, [x16, #-8]
	tst	x0, x9
	ldp	x0, x6, [x16, #8]
	csel	x1, xzr, x1, eq
	csel	x2, xzr, x2, eq
	add	x16, x16, #48
	csel	x4, xzr, x4, eq
	tst	x5, x9
	eor	x10, x10, x1
	csel	x0, xzr, x0, eq
	csel	x3, xzr, x3, eq
	eor	x11, x11, x2
	eor	x12, x12, x0
	csel	x0, xzr, x6, eq
	eor	x15, x15, x3
	eor	x13, x13, x4
	subs	x18, x18, #2
	eor	x14, x14, x0
	b.ne	.LBB46_8
	eor	x10, x15, x10
	and	x15, x26, #0x1e
	eor	x11, x12, x11
	cmp	x26, x15
	eor	x12, x14, x13
	and	x15, x26, #0x1e
	b.eq	.LBB46_3
.LBB46_10:
	umaddl	x13, w15, w19, x28
	add	x14, x23, x15, lsl #3
	sub	x15, x26, x15
.LBB46_11:
	ldr	x16, [x14], #8
	ldp	x17, x18, [x13, #-16]
	ldr	x0, [x13], #24
	tst	x16, x9
	csel	x16, xzr, x17, eq
	csel	x17, xzr, x18, eq
	csel	x18, xzr, x0, eq
	subs	x15, x15, #1
	eor	x10, x10, x16
	eor	x11, x11, x17
	eor	x12, x12, x18
	b.ne	.LBB46_11
	b	.LBB46_3
.LBB46_12:
	ldr	x22, [sp, #88]
	add	x0, sp, #1232
	mov	w1, wzr
	mov	w2, #96
	add	x19, x22, #424
	bl	memset
	ldr	x8, [x22, #416]
	ldr	x11, [sp, #80]
	mov	w9, #8
	mov	w10, #24
	add	x2, sp, #1232
	mov	w3, #4
	cmp	x8, #31
	csel	x29, x19, x9, lo
	madd	x10, x11, x10, x29
	csel	x27, x8, xzr, lo
	subs	x8, x27, x11
	csel	x1, xzr, x8, lo
	csel	x0, x9, x10, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	cmp	x0, #1
	b.ne	.LBB46_36
	ldp	x22, x16, [sp, #64]
	mov	w15, #38400
	adrp	x19, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.5
	add	x19, x19, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5
	mov	x14, xzr
	mov	x8, xzr
	mov	x9, xzr
	mov	x10, xzr
	add	x17, x16, x15
	mov	w15, #11
	cmp	x22, #0
	sub	x15, x15, x22
	csel	x25, x16, x17, eq
	mov	x12, xzr
	ldr	x15, [x19, x15, lsl #3]
	mov	x11, xzr
	mov	x13, xzr
	str	x17, [sp, #80]
	add	x16, x25, #24
	mov	w17, #1
	mov	w18, #2
.LBB46_14:
	lsl	x0, x17, x14
	ldp	x1, x2, [x16, #-24]
	ldp	x4, x3, [x16, #-8]
	lsl	x5, x18, x14
	tst	x0, x15
	ldp	x0, x6, [x16, #8]
	csel	x1, xzr, x1, eq
	csel	x2, xzr, x2, eq
	add	x14, x14, #2
	csel	x4, xzr, x4, eq
	tst	x5, x15
	eor	x8, x8, x1
	csel	x0, xzr, x0, eq
	csel	x3, xzr, x3, eq
	eor	x10, x10, x2
	eor	x12, x12, x0
	csel	x0, xzr, x6, eq
	eor	x9, x9, x3
	cmp	x14, #64
	eor	x11, x11, x4
	eor	x13, x13, x0
	add	x16, x16, #48
	b.ne	.LBB46_14
	eor	x8, x9, x8
	eor	x9, x12, x10
	add	x0, sp, #2824
	str	x8, [sp, #1744]
	eor	x8, x13, x11
	add	x1, sp, #1232
	add	x2, sp, #1744
	str	x9, [sp, #1752]
	str	x8, [sp, #1760]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	mov	w15, #23
	ldr	x23, [sp, #2832]
	ldr	x28, [sp, #2840]
	sub	x15, x15, x22
	ldr	x22, [sp, #2824]
	mov	x14, xzr
	ldr	x15, [x19, x15, lsl #3]
	mov	x8, xzr
	mov	x9, xzr
	mov	x10, xzr
	mov	x12, xzr
	mov	x11, xzr
	mov	x13, xzr
	add	x16, x25, #24
	mov	w17, #1
	mov	w18, #2
.LBB46_16:
	lsl	x0, x17, x14
	ldp	x1, x2, [x16, #-24]
	ldp	x4, x3, [x16, #-8]
	lsl	x5, x18, x14
	tst	x0, x15
	ldp	x0, x6, [x16, #8]
	csel	x1, xzr, x1, eq
	csel	x2, xzr, x2, eq
	add	x14, x14, #2
	csel	x4, xzr, x4, eq
	tst	x5, x15
	eor	x8, x8, x1
	csel	x0, xzr, x0, eq
	csel	x3, xzr, x3, eq
	eor	x10, x10, x2
	eor	x12, x12, x0
	csel	x0, xzr, x6, eq
	eor	x9, x9, x3
	cmp	x14, #64
	eor	x11, x11, x4
	eor	x13, x13, x0
	add	x16, x16, #48
	b.ne	.LBB46_16
	eor	x8, x9, x8
	eor	x9, x12, x10
	add	x0, sp, #2824
	str	x8, [sp, #1744]
	eor	x8, x13, x11
	add	x2, sp, #1744
	str	x8, [sp, #1760]
	add	x8, sp, #1232
	add	x1, x8, #24
	str	x9, [sp, #1752]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #2840]
	ldr	x9, [sp, #2832]
	add	x0, sp, #2824
	ldr	x10, [sp, #2824]
	ldr	x1, [sp, #96]
	mov	x2, x26
	eor	x8, x8, x28
	eor	x9, x9, x23
	str	x8, [sp, #1344]
	eor	x8, x10, x22
	str	x9, [sp, #1336]
	str	x8, [sp, #1328]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	add	x0, sp, #1744
	add	x1, sp, #1328
	add	x2, sp, #2824
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x10, [sp, #88]
	ldr	x8, [sp, #1744]
	ldr	x9, [x10]
	eor	x8, x8, x20
	cmp	x8, x9
	b.ne	.LBB46_36
	ldr	x8, [sp, #1752]
	ldr	x9, [x10, #8]
	mov	w0, wzr
	eor	x8, x8, x21
	cmp	x8, x9
	b.ne	.LBB46_37
	ldr	x8, [sp, #1760]
	ldr	x9, [x10, #16]
	eor	x8, x8, x24
	cmp	x8, x9
	b.ne	.LBB46_37
	ldr	x20, [sp, #56]
	add	x0, sp, #3688
	mov	x1, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	add	x0, sp, #2824
	add	x1, sp, #3688
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	ldr	x8, [sp, #2824]
	ldr	x9, [sp, #3688]
	adrp	x2, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.6
	add	x2, x2, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.6
	ldr	x10, [sp, #3696]
	ldr	x11, [sp, #2832]
	eor	x8, x9, x8
	ldr	x9, [sp, #3704]
	ldr	x12, [sp, #2840]
	eor	x8, x8, #0x2000000000000000
	eor	x10, x11, x10
	add	x0, sp, #3712
	str	x8, [sp, #2824]
	eor	x8, x12, x9
	add	x1, sp, #2824
	str	x10, [sp, #2832]
	str	x8, [sp, #2840]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #1352
	add	x1, sp, #3712
	add	x19, sp, #1352
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights
	ldr	x8, [sp, #1352]
	add	x9, x19, #8
	mov	w10, #8
	add	x0, sp, #3736
	cmp	x8, #17
	csel	x1, x9, x10, lo
	csel	x2, x8, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	add	x0, sp, #1744
	mov	w1, wzr
	mov	w2, #720
	bl	memset
	add	x0, sp, #2488
	add	x1, sp, #104
	add	x3, sp, #3712
	mov	w2, #47
	add	x19, sp, #2488
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #2824
	add	x2, sp, #2488
	add	x5, sp, #1744
	mov	x1, x20
	mov	x3, x29
	mov	x4, x27
	mov	x6, x27
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_10keccak_gkr12verify_layers1_0EB8_
	ldr	x8, [sp, #2824]
	cbz	x8, .LBB46_36
	ldr	x8, [sp, #2832]
	ldr	x9, [sp, #2840]
	add	x0, sp, #2488
	ldr	x10, [sp, #2848]
	mov	w1, wzr
	mov	w2, #264
	str	x8, [sp, #2464]
	str	x9, [sp, #2472]
	str	x10, [sp, #2480]
	bl	memset
	add	x0, sp, #2824
	add	x2, sp, #2464
	add	x4, sp, #2488
	mov	x1, x20
	mov	w3, #4
	mov	w5, #11
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	ldr	w8, [sp, #2824]
	tbz	w8, #0, .LBB46_36
	ldr	x21, [sp, #2832]
	ldr	x29, [sp, #2840]
	add	x0, sp, #2752
	ldr	x22, [sp, #2848]
	mov	w1, wzr
	mov	w2, #72
	bl	memset
	add	x1, sp, #2752
	mov	x0, x20
	mov	w2, #3
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	tbz	w0, #0, .LBB46_36
	ldr	x28, [sp, #72]
	add	x0, sp, #2824
	mov	w1, wzr
	mov	w2, #768
	add	x8, x28, #39, lsl #12
	add	x26, x8, #1536
	bl	memset
	add	x0, sp, #2488
	mov	w1, #6
	mov	x2, x26
	mov	w3, #64
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	tbz	w0, #0, .LBB46_36
	add	x0, x19, #144
	add	x2, sp, #2824
	mov	w1, #5
	mov	w3, #32
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	tbz	w0, #0, .LBB46_36
	str	x27, [sp, #96]
	mov	x20, xzr
	mov	x23, xzr
	mov	x19, xzr
	add	x27, sp, #2824
	mov	w24, #25
.LBB46_26:
	add	x0, sp, #3784
	mov	x1, x26
	mov	w2, #64
	mov	x3, x25
	mov	w4, #64
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	add	x0, sp, #3664
	add	x2, sp, #3784
	mov	x1, x27
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3664]
	ldr	x9, [sp, #3672]
	subs	x24, x24, #1
	ldr	x10, [sp, #3680]
	add	x27, x27, #24
	add	x25, x25, #1536
	eor	x20, x8, x20
	eor	x23, x9, x23
	eor	x19, x10, x19
	b.ne	.LBB46_26
	str	x20, [sp, #3592]
	ldr	x20, [sp, #2752]
	ldr	x24, [sp, #2776]
	str	x23, [sp, #3600]
	add	x0, sp, #3640
	add	x1, sp, #3736
	ldr	x23, [sp, #2760]
	str	x19, [sp, #3608]
	add	x2, sp, #3784
	ldr	x19, [sp, #2768]
	ldr	x27, [sp, #2784]
	ldr	x25, [sp, #2792]
	str	x20, [sp, #3784]
	str	x23, [sp, #3792]
	str	x19, [sp, #3800]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3736]
	ldr	x10, [sp, #3752]
	add	x0, sp, #3664
	ldr	x9, [sp, #3744]
	add	x1, sp, #3784
	eor	x8, x8, x24
	str	x8, [sp, #3784]
	eor	x8, x10, x25
	eor	x9, x9, x27
	str	x8, [sp, #3800]
	add	x8, sp, #2752
	add	x2, x8, #48
	str	x9, [sp, #3792]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3664]
	ldr	x9, [sp, #3640]
	add	x0, sp, #3616
	ldr	x10, [sp, #3648]
	ldr	x11, [sp, #3672]
	add	x1, sp, #3592
	ldr	x12, [sp, #3656]
	ldr	x13, [sp, #3680]
	eor	x8, x8, x9
	eor	x9, x11, x10
	str	x8, [sp, #3784]
	add	x2, sp, #3784
	eor	x8, x13, x12
	str	x9, [sp, #3792]
	str	x8, [sp, #3800]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3616]
	cmp	x8, x21
	b.ne	.LBB46_36
	ldr	x8, [sp, #3624]
	cmp	x8, x29
	b.ne	.LBB46_36
	ldr	x8, [sp, #3632]
	cmp	x8, x22
	b.ne	.LBB46_36
	ldr	x1, [sp, #56]
	add	x0, sp, #3760
	stp	x27, x25, [sp, #8]
	stp	x24, x23, [sp, #24]
	str	x20, [sp, #40]
	str	x19, [sp, #64]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	add	x8, x28, #18, lsl #12
	mov	x21, xzr
	mov	w29, #1600
	mov	w22, #24
	add	x20, x8, #3072
	str	x20, [sp, #56]
.LBB46_31:
	mov	w8, #13108
	mov	w10, #4
	add	x0, sp, #3784
	movk	w8, #13107, lsl #16
	add	x1, sp, #3760
	mul	x8, x21, x8
	lsr	x8, x8, #32
	add	w8, w8, w8, lsl #2
	subs	w8, w21, w8
	sub	x9, x8, #1
	sub	x11, x21, x8
	csel	x9, x10, x9, eq
	add	x10, sp, #2824
	cmp	w8, #2
	madd	x9, x9, x22, x10
	mov	w8, #72
	madd	x10, x21, x22, x10
	madd	x9, x11, x22, x9
	ldp	x19, x25, [x10]
	ldr	x23, [x10, #16]
	ldp	x24, x27, [x9]
	ldr	x28, [x9, #16]
	mov	x9, #-48
	csel	x8, x8, x9, lo
	add	x2, x10, x8
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3784]
	ldr	x9, [sp, #3792]
	add	x0, sp, #3784
	ldr	x10, [sp, #3800]
	add	x1, sp, #3760
	add	x2, sp, #3664
	eor	x8, x8, x24
	eor	x9, x9, x27
	str	x8, [sp, #3664]
	eor	x8, x10, x28
	str	x9, [sp, #3672]
	str	x8, [sp, #3680]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3784]
	ldr	x9, [sp, #3792]
	mov	x24, xzr
	ldr	x10, [sp, #3800]
	eor	x27, x8, x19
	eor	x28, x9, x25
	mov	x25, x26
	eor	x19, x10, x23
.LBB46_32:
	add	x0, sp, #3664
	add	x1, sp, #3784
	mov	x2, x25
	str	x27, [sp, #3784]
	add	x23, x20, x24
	str	x28, [sp, #3792]
	str	x19, [sp, #3800]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3664]
	ldr	x9, [sp, #3672]
	add	x24, x24, #24
	ldr	x10, [sp, #3680]
	cmp	x24, #1536
	add	x25, x25, #24
	stp	x8, x9, [x23]
	str	x10, [x23, #16]
	b.ne	.LBB46_32
	subs	x29, x29, #64
	add	x20, x20, #1536
	add	x21, x21, #1
	b.ne	.LBB46_31
	ldp	x9, x3, [sp, #72]
	ldr	x0, [sp, #56]
	add	x8, x9, #28, lsl #12
	add	x9, x9, #37, lsl #12
	add	x1, x8, #512
	add	x2, x9, #2048
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose
	add	x8, sp, #2752
	add	x0, sp, #3784
	add	x1, sp, #3760
	add	x2, x8, #48
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #3784]
	ldr	x11, [sp, #24]
	add	x0, sp, #3784
	ldr	x9, [sp, #3792]
	ldr	x10, [sp, #3800]
	add	x1, sp, #3760
	eor	x8, x8, x11
	add	x2, sp, #3664
	str	x8, [sp, #3664]
	ldp	x11, x8, [sp, #8]
	eor	x9, x9, x11
	eor	x8, x10, x8
	str	x9, [sp, #3672]
	str	x8, [sp, #3680]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x11, x0, [sp, #40]
	add	x1, sp, #1352
	ldr	x8, [sp, #3784]
	ldr	x9, [sp, #3792]
	mov	w2, #392
	ldr	x19, [sp, #88]
	ldr	x10, [sp, #3800]
	eor	x8, x8, x11
	ldr	x11, [sp, #32]
	eor	x9, x9, x11
	stp	x8, x9, [x19]
	ldr	x8, [sp, #64]
	eor	x8, x10, x8
	str	x8, [x19, #16]
	bl	memcpy
	ldr	x2, [sp, #96]
	add	x0, x19, #416
	add	x1, sp, #1744
	str	xzr, [x19, #416]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	cbz	w0, .LBB46_36
	mov	w0, #1
	b	.LBB46_37
.LBB46_36:
	mov	w0, wzr
.LBB46_37:
	add	sp, sp, #3808
	.cfi_def_cfa_offset 96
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
.Lfunc_end46:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer, .Lfunc_end46-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak:
.Lfunc_begin47:
	.cfi_startproc
	cmp	x3, x1
	ccmp	x1, #4, #0, eq
	b.lo	.LBB47_19
	stp	x29, x30, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x26, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	sub	sp, sp, #3712
	.cfi_def_cfa_offset 3792
	.cfi_remember_state
	ldr	xzr, [sp]
	mov	x20, x0
	mov	x22, x2
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #168
	mov	x19, x6
	mov	x24, x5
	mov	x23, x4
	mov	x21, x3
	mov	x25, x7
	bl	memset
	add	x1, sp, #8
	mov	x0, x20
	mov	w2, #7
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	mov	w26, #34816
	add	x0, sp, #8
	mov	w1, #7
	movk	w26, #2, lsl #16
	mov	w3, #128
	add	x2, x19, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	mov	x8, x0
	mov	w0, wzr
	tbz	w8, #0, .LBB47_21
	cmp	x24, #79
	b.lo	.LBB47_20
	add	x0, sp, #176
	add	x1, x19, x26
	add	x3, x23, #1032
	mov	w2, #36
	mov	w4, #36
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	cmp	x24, #106
	b.lo	.LBB47_20
	add	x8, x19, #40, lsl #12
	add	x0, sp, #200
	add	x3, x23, #1896
	add	x1, x8, #3200
	mov	w2, #27
	mov	w4, #27
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	add	x1, sp, #224
	mov	x0, x20
	mov	w2, #1
	stp	xzr, xzr, [sp, #232]
	str	xzr, [sp, #224]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x0, sp, #1392
	mov	x1, x20
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp, #1392]
	cbz	x8, .LBB47_20
	ldr	x8, [sp, #1400]
	ldr	x9, [sp, #1408]
	add	x0, sp, #1392
	ldr	x10, [sp, #1416]
	add	x3, sp, #224
	add	x4, x19, x26
	add	x5, sp, #176
	add	x6, sp, #3688
	mov	x1, x22
	mov	x2, x21
	mov	x7, x19
	str	x8, [sp, #3688]
	str	x9, [sp, #3696]
	add	x23, sp, #1392
	str	x10, [sp, #3704]
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11first_claim
	ldr	w8, [sp, #1392]
	tbz	w8, #0, .LBB47_20
	add	x0, sp, #2544
	add	x1, x23, #8
	mov	w2, #1144
	bl	memcpy
	add	x0, sp, #248
	add	x1, sp, #2544
	mov	w2, #1144
	bl	memcpy
	add	x0, sp, #1392
	add	x1, sp, #2544
	mov	w2, #1144
	bl	memcpy
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	x2, xzr
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	tbz	w0, #0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #1
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #2
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #3
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #4
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #5
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #6
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #7
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #8
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #9
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #10
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #1392
	mov	x0, x20
	mov	x1, x21
	mov	w2, #11
	mov	x4, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12verify_layer
	cbz	w0, .LBB47_20
	add	x3, sp, #248
	add	x4, sp, #1392
	add	x5, sp, #3688
	add	x6, sp, #200
	mov	x0, x20
	mov	x1, x22
	mov	x2, x21
	mov	x7, x19
	str	x25, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr11keccak_open
	b	.LBB47_21
.LBB47_19:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w22
	.cfi_same_value w23
	.cfi_same_value w24
	.cfi_same_value w25
	.cfi_same_value w26
	.cfi_same_value w30
	.cfi_same_value w29
	mov	w0, wzr
	ret
.LBB47_20:
	.cfi_restore_state
	mov	w0, wzr
.LBB47_21:
	add	sp, sp, #3712
	.cfi_def_cfa_offset 80
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x26, x25, [sp, #16]
	ldp	x29, x30, [sp], #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end47:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak, .Lfunc_end47-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr13verify_keccak
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights:
.Lfunc_begin48:
	.cfi_startproc
	str	x29, [sp, #-64]!
	.cfi_def_cfa_offset 64
	stp	x30, x23, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w30, -48
	.cfi_offset w29, -64
	sub	sp, sp, #976
	.cfi_def_cfa_offset 1040
	mov	x20, x1
	mov	x19, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #576
	add	x22, sp, #8
	bl	memset
	add	x1, sp, #8
	mov	x0, x20
	mov	w2, #24
	mov	w21, #24
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	add	x9, sp, #584
	mov	w8, #16
	mov	w1, wzr
	add	x20, x9, #8
	mov	w2, #384
	str	x8, [sp, #584]
	mov	x0, x20
	bl	memset
	mov	x11, xzr
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.7
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.7
	add	x9, x22, #24
	mov	w10, #1
	mov	w12, #2
.LBB48_1:
	ldr	x1, [x8, x11, lsl #3]
	mov	x0, xzr
	mov	x13, xzr
	mov	x15, xzr
	mov	x16, xzr
	mov	x18, xzr
	mov	x14, xzr
	mov	x17, xzr
	mov	x2, x9
.LBB48_2:
	lsl	x3, x10, x0
	ldp	x4, x5, [x2, #-24]
	ldp	x7, x6, [x2, #-8]
	lsl	x22, x12, x0
	tst	x3, x1
	ldp	x3, x23, [x2, #8]
	csel	x4, xzr, x4, eq
	csel	x5, xzr, x5, eq
	add	x0, x0, #2
	csel	x7, xzr, x7, eq
	tst	x22, x1
	eor	x13, x13, x4
	csel	x3, xzr, x3, eq
	csel	x6, xzr, x6, eq
	eor	x16, x16, x5
	eor	x18, x18, x3
	csel	x3, xzr, x23, eq
	eor	x15, x15, x6
	cmp	x0, #24
	eor	x14, x14, x7
	eor	x17, x17, x3
	add	x2, x2, #48
	b.ne	.LBB48_2
	madd	x0, x11, x21, x20
	eor	x13, x15, x13
	eor	x15, x18, x16
	add	x11, x11, #1
	cmp	x11, #16
	stp	x13, x15, [x0]
	eor	x13, x17, x14
	str	x13, [x0, #16]
	b.ne	.LBB48_1
	add	x1, sp, #584
	mov	x0, x19
	mov	w2, #392
	bl	memcpy
	add	sp, sp, #976
	.cfi_def_cfa_offset 64
	ldp	x20, x19, [sp, #48]
	ldp	x22, x21, [sp, #32]
	ldp	x30, x23, [sp, #16]
	ldr	x29, [sp], #64
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end48:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights, .Lfunc_end48-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16instance_weights
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose:
.Lfunc_begin49:
	.cfi_startproc
	stp	x30, x27, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x26, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w27, -72
	.cfi_offset w30, -80
	mov	x20, x3
	mov	x19, x2
	mov	x21, x1
	mov	x22, x0
	mov	x23, xzr
	adrp	x24, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.8
	add	x24, x24, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.8
	mov	w25, #1536
	mov	w26, #24
	mov	x27, x1
.LBB49_1:
	mov	x0, x23
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi
	umaddl	x8, w0, w25, x22
	ldr	w9, [x24, x23, lsl #2]
	mov	x10, xzr
.LBB49_2:
	and	x11, x9, #0x3f
	add	x13, x27, x10
	add	x10, x10, #24
	umaddl	x11, w11, w26, x8
	cmp	x10, #1536
	add	x9, x9, #1
	ldp	x12, x14, [x11]
	ldr	x11, [x11, #16]
	str	x11, [x13, #16]
	stp	x12, x14, [x13]
	b.ne	.LBB49_2
	add	x23, x23, #1
	add	x27, x27, #1536
	cmp	x23, #25
	b.ne	.LBB49_1
	add	x8, x19, #16
	mov	w9, #64
	mov	x10, x21
.LBB49_5:
	ldp	x11, x12, [x10]
	subs	x9, x9, #1
	ldr	x13, [x10, #16]
	ldr	x14, [x10, #7680]
	ldr	x16, [x10, #7696]
	ldr	x17, [x10, #15360]
	ldr	x0, [x10, #23040]
	ldr	x15, [x10, #7688]
	eor	x11, x14, x11
	eor	x13, x16, x13
	ldr	x18, [x10, #15368]
	ldr	x1, [x10, #23048]
	eor	x14, x0, x17
	eor	x12, x15, x12
	ldr	x16, [x10, #15376]
	ldr	x17, [x10, #23056]
	eor	x11, x14, x11
	eor	x15, x1, x18
	ldr	x18, [x10, #30720]
	ldr	x14, [x10, #30728]
	eor	x12, x15, x12
	eor	x15, x17, x16
	ldr	x16, [x10, #30736]
	eor	x11, x18, x11
	eor	x13, x15, x13
	eor	x12, x14, x12
	stp	x11, x12, [x8, #-16]
	eor	x11, x16, x13
	add	x10, x10, #24
	str	x11, [x8], #24
	b.ne	.LBB49_5
	mov	w8, #16896
	mov	x9, #-1536
	add	x8, x21, x8
.LBB49_7:
	add	x10, x21, x9
	add	x11, x8, x9
	ldr	x12, [x10, #3072]
	ldr	x13, [x10, #3080]
	ldr	x14, [x10, #10752]
	ldr	x15, [x10, #10760]
	ldr	x16, [x10, #3088]
	ldr	x10, [x10, #10768]
	eor	x12, x14, x12
	ldr	x14, [x11, #1544]
	ldr	x17, [x11, #1536]
	eor	x13, x15, x13
	ldr	x15, [x11, #9224]
	ldr	x18, [x11, #9216]
	eor	x10, x10, x16
	ldr	x16, [x11, #1552]
	ldr	x0, [x11, #9232]
	eor	x14, x15, x14
	eor	x17, x18, x17
	ldr	x15, [x11, #16896]
	eor	x13, x14, x13
	eor	x14, x0, x16
	ldr	x16, [x11, #16904]
	ldr	x11, [x11, #16912]
	eor	x12, x17, x12
	eor	x10, x14, x10
	eor	x12, x15, x12
	add	x15, x19, x9
	eor	x13, x16, x13
	eor	x10, x11, x10
	adds	x9, x9, #24
	str	x12, [x15, #3072]
	str	x13, [x15, #3080]
	str	x10, [x15, #3088]
	b.ne	.LBB49_7
	mov	w9, #18432
	add	x8, x19, #3072
	mov	x10, #-1536
	add	x9, x21, x9
.LBB49_9:
	add	x11, x21, x10
	add	x12, x9, x10
	ldr	x13, [x11, #4608]
	ldr	x14, [x11, #4616]
	ldr	x15, [x11, #12288]
	ldr	x16, [x11, #12296]
	ldr	x17, [x11, #4624]
	ldr	x11, [x11, #12304]
	eor	x13, x15, x13
	ldr	x15, [x12, #1544]
	ldr	x18, [x12, #1536]
	eor	x14, x16, x14
	ldr	x16, [x12, #9224]
	ldr	x0, [x12, #9216]
	eor	x11, x11, x17
	ldr	x17, [x12, #1552]
	ldr	x1, [x12, #9232]
	eor	x15, x16, x15
	eor	x18, x0, x18
	ldr	x16, [x12, #16896]
	eor	x14, x15, x14
	eor	x15, x1, x17
	ldr	x17, [x12, #16904]
	ldr	x12, [x12, #16912]
	eor	x13, x18, x13
	eor	x11, x15, x11
	eor	x13, x16, x13
	add	x16, x8, x10
	eor	x14, x17, x14
	eor	x11, x12, x11
	adds	x10, x10, #24
	str	x13, [x16, #1536]
	str	x14, [x16, #1544]
	str	x11, [x16, #1552]
	b.ne	.LBB49_9
	mov	w8, #4608
	mov	w9, #19968
	mov	x10, #-1536
	add	x8, x19, x8
	add	x9, x21, x9
.LBB49_11:
	add	x11, x21, x10
	add	x12, x9, x10
	ldr	x13, [x11, #6144]
	ldr	x14, [x11, #6152]
	ldr	x15, [x11, #13824]
	ldr	x16, [x11, #13832]
	ldr	x17, [x11, #6160]
	ldr	x11, [x11, #13840]
	eor	x13, x15, x13
	ldr	x15, [x12, #1544]
	ldr	x18, [x12, #1536]
	eor	x14, x16, x14
	ldr	x16, [x12, #9224]
	ldr	x0, [x12, #9216]
	eor	x11, x11, x17
	ldr	x17, [x12, #1552]
	ldr	x1, [x12, #9232]
	eor	x15, x16, x15
	eor	x18, x0, x18
	ldr	x16, [x12, #16896]
	eor	x14, x15, x14
	eor	x15, x1, x17
	ldr	x17, [x12, #16904]
	ldr	x12, [x12, #16912]
	eor	x13, x18, x13
	eor	x11, x15, x11
	eor	x13, x16, x13
	add	x16, x8, x10
	eor	x14, x17, x14
	eor	x11, x12, x11
	adds	x10, x10, #24
	str	x13, [x16, #1536]
	str	x14, [x16, #1544]
	str	x11, [x16, #1552]
	b.ne	.LBB49_11
	mov	w8, #6144
	mov	w9, #21504
	mov	x10, #-1536
	add	x8, x19, x8
	add	x9, x21, x9
.LBB49_13:
	add	x11, x21, x10
	add	x12, x9, x10
	ldr	x13, [x11, #7680]
	ldr	x14, [x11, #7688]
	ldr	x15, [x11, #15360]
	ldr	x16, [x11, #15368]
	ldr	x17, [x11, #7696]
	ldr	x11, [x11, #15376]
	eor	x13, x15, x13
	ldr	x15, [x12, #1544]
	ldr	x18, [x12, #1536]
	eor	x14, x16, x14
	ldr	x16, [x12, #9224]
	ldr	x0, [x12, #9216]
	eor	x11, x11, x17
	ldr	x17, [x12, #1552]
	ldr	x1, [x12, #9232]
	eor	x15, x16, x15
	eor	x18, x0, x18
	ldr	x16, [x12, #16896]
	eor	x14, x15, x14
	eor	x15, x1, x17
	ldr	x17, [x12, #16904]
	ldr	x12, [x12, #16912]
	eor	x13, x18, x13
	eor	x11, x15, x11
	eor	x13, x16, x13
	add	x16, x8, x10
	eor	x14, x17, x14
	eor	x11, x12, x11
	adds	x10, x10, #24
	str	x13, [x16, #1536]
	str	x14, [x16, #1544]
	str	x11, [x16, #1552]
	b.ne	.LBB49_13
	mov	x12, #-3689348814741910324
	mov	x8, xzr
	add	x9, x19, #16
	add	x10, x21, #16
	add	x11, x20, #16
	movk	x12, #52429
	mov	w13, #1536
	mov	x14, #-1536
	mov	w15, #6144
	mov	w16, #24
.LBB49_15:
	umulh	x17, x8, x12
	mov	w2, #1
	lsr	x17, x17, #2
	add	x17, x17, x17, lsl #2
	sub	x18, x8, x17
	add	x17, x18, #1
	madd	x1, x18, x13, x14
	lsl	x0, x17, #6
	cmp	x17, #5
	csel	x17, xzr, x0, eq
	cmp	x18, #0
	mov	x0, x11
	madd	x17, x17, x16, x9
	csel	x18, x15, x1, eq
	mov	x1, x10
	add	x18, x19, x18
.LBB49_16:
	and	x3, x2, #0x3f
	ldp	x5, x4, [x1, #-16]
	umaddl	x3, w3, w16, x18
	ldp	x6, x7, [x17, #-16]
	ldr	x22, [x1], #24
	add	x2, x2, #1
	cmp	x2, #65
	ldp	x21, x20, [x3]
	eor	x5, x6, x5
	ldr	x6, [x17], #24
	ldr	x3, [x3, #16]
	eor	x4, x7, x4
	eor	x6, x6, x22
	eor	x5, x5, x21
	eor	x4, x4, x20
	eor	x3, x6, x3
	stp	x5, x4, [x0, #-16]
	str	x3, [x0], #24
	b.ne	.LBB49_16
	add	x8, x8, #1
	add	x10, x10, #1536
	add	x11, x11, #1536
	cmp	x8, #25
	b.ne	.LBB49_15
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x26, x25, [sp, #16]
	ldp	x30, x27, [sp], #80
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
	.cfi_restore w30
	ret
.Lfunc_end49:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose, .Lfunc_end49-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr16linear_transpose
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi,@function
_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi:
.Lfunc_begin50:
	.cfi_startproc
	mov	w8, #205
	mov	x10, #-3689348814741910324
	mul	w8, w0, w8
	movk	x10, #52429
	ubfx	x8, x8, #10, #6
	sub	x9, x8, x8, lsl #3
	add	x9, x9, x0, lsl #1
	umulh	x10, x9, x10
	lsr	x10, x10, #2
	add	x10, x10, x10, lsl #2
	sub	x9, x9, x10
	add	x9, x9, x9, lsl #2
	add	x0, x9, x8
	ret
.Lfunc_end50:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi, .Lfunc_end50-_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr9keccak_pi
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d,@function
_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d:
.Lfunc_begin51:
	.cfi_startproc
	mov	x8, #49297
	mov	x9, xzr
	movk	x8, #4059, lsl #16
	movk	x8, #48137, lsl #32
	movk	x8, #37117, lsl #48
	cbz	x1, .LBB51_7
	mov	x10, #-1808
.LBB51_2:
	umulh	x11, x9, x8
	lsr	x11, x11, #7
	madd	x11, x11, x10, x0
	ldr	x11, [x11, x9, lsl #3]
	cmp	x11, x2
	b.hs	.LBB51_5
	add	x9, x9, #1
	cmp	x1, x9
	b.ne	.LBB51_2
	mov	x9, x1
	b	.LBB51_10
.LBB51_5:
	b.ne	.LBB51_7
	mov	x0, x1
	ret
.LBB51_7:
	cmp	x1, #225
	mov	w10, #225
	csel	x10, x1, x10, lo
	cmp	x10, x9
	b.ls	.LBB51_10
	add	x12, x0, x10, lsl #3
	mov	x11, xzr
	sub	x14, x10, #1
	mov	x15, #-1808
	mov	x16, x10
	sub	x13, x12, #8
.LBB51_9:
	umulh	x17, x14, x8
	sub	x14, x14, #1
	umulh	x18, x16, x8
	sub	x16, x16, #1
	lsr	x17, x17, #7
	madd	x17, x17, x15, x13
	lsr	x18, x18, #7
	mul	x18, x18, x15
	ldr	x17, [x17, x11, lsl #3]
	sub	x11, x11, #1
	add	x3, x10, x11
	cmp	x3, x9
	str	x17, [x12, x18]
	sub	x12, x12, #8
	b.hi	.LBB51_9
.LBB51_10:
	umulh	x8, x9, x8
	mov	w10, #226
	lsr	x8, x8, #7
	msub	x8, x8, x10, x9
	str	x2, [x0, x8, lsl #3]
	add	x0, x1, #1
	ret
.Lfunc_end51:
	.size	_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d, .Lfunc_end51-_RNvNtCsemcRClSg8DH_9native_vm10transcript5ins_d
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch:
.Lfunc_begin52:
	.cfi_startproc
	sub	sp, sp, #464
	.cfi_def_cfa_offset 464
	str	x29, [sp, #416]
	stp	x30, x21, [sp, #432]
	stp	x20, x19, [sp, #448]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_offset w29, -48
	mov	x19, x2
	mov	x20, x1
	mov	x21, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #192
	bl	memset
	add	x0, sp, #200
	mov	w1, wzr
	mov	w2, #192
	bl	memset
	add	x1, sp, #8
	mov	x0, x21
	mov	w2, #8
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x1, sp, #200
	mov	x0, x21
	mov	w2, #8
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x0, sp, #8
	add	x1, sp, #200
	add	x2, x19, #24
	bl	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients
	add	x0, sp, #392
	add	x2, sp, #8
	add	x3, sp, #200
	mov	x1, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target
	ldp	x8, x9, [sp, #392]
	ldp	x10, x29, [sp, #408]
	ldp	x30, x21, [sp, #432]
	stp	x8, x9, [x19]
	str	x10, [x19, #16]
	ldp	x20, x19, [sp, #448]
	add	sp, sp, #464
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end52:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch, .Lfunc_end52-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target:
.Lfunc_begin53:
	.cfi_startproc
	stp	x29, x30, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x26, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	sub	sp, sp, #1632
	.cfi_def_cfa_offset 1712
	ldr	xzr, [sp]
	mov	x21, x3
	mov	x20, x2
	mov	x22, x1
	mov	x19, x0
	mov	x23, xzr
	add	x24, sp, #48
.LBB53_1:
	add	x8, x22, x23
	add	x0, sp, #1584
	add	x1, sp, #1608
	ldp	x9, x10, [x8]
	ldr	x8, [x8, #16]
	mov	x2, x21
	str	x8, [sp, #1624]
	str	x9, [sp, #1608]
	str	x10, [sp, #1616]
	bl	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi
	ldr	x8, [sp, #1584]
	add	x9, x24, x23
	ldr	x10, [sp, #1592]
	ldr	x11, [sp, #1600]
	add	x23, x23, #24
	cmp	x23, #1536
	stp	x8, x10, [x9]
	str	x11, [x9, #16]
	b.ne	.LBB53_1
	mov	w8, #2
	add	x0, sp, #1608
	add	x2, sp, #24
	mov	w1, #8
	stp	xzr, xzr, [sp, #32]
	str	x8, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #56
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #168
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x21, x22, [sp]
	add	x0, sp, #1608
	ldr	x23, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #48
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #144
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	add	x0, sp, #1608
	ldr	x10, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	eor	x21, x8, x21
	eor	x22, x9, x22
	eor	x23, x10, x23
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #40
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #120
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x24, x25, [sp]
	add	x0, sp, #1608
	ldr	x26, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #32
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #96
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	add	x0, sp, #1608
	ldr	x10, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	eor	x8, x8, x24
	eor	x9, x9, x25
	eor	x10, x10, x26
	eor	x21, x8, x21
	eor	x22, x9, x22
	eor	x23, x10, x23
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #72
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x24, x25, [sp]
	add	x0, sp, #1608
	ldr	x26, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #16
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #48
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	add	x0, sp, #1608
	ldr	x10, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	eor	x24, x8, x24
	eor	x25, x9, x25
	eor	x26, x10, x26
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	w1, #8
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x1, x20, #24
	add	x2, sp, #1584
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	add	x0, sp, #1608
	ldr	x10, [sp, #16]
	add	x2, sp, #24
	mov	w1, #8
	eor	x8, x8, x24
	eor	x9, x9, x25
	eor	x10, x10, x26
	eor	x21, x8, x21
	eor	x22, x9, x22
	eor	x23, x10, x23
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldr	x8, [sp, #1608]
	ldr	x9, [sp, #1616]
	add	x0, sp, #1608
	ldr	x10, [sp, #1624]
	add	x1, sp, #48
	add	x3, sp, #24
	mov	w2, #64
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	add	x0, sp, #1584
	add	x2, sp, #1608
	mov	x1, xzr
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	mov	x0, sp
	add	x2, sp, #1584
	mov	x1, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x9, x8, [sp, #8]
	ldr	x10, [sp]
	eor	x8, x8, x23
	eor	x9, x9, x22
	stp	x9, x8, [x19, #8]
	eor	x8, x10, x21
	str	x8, [x19]
	add	sp, sp, #1632
	.cfi_def_cfa_offset 80
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x26, x25, [sp, #16]
	ldp	x29, x30, [sp], #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end53:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target, .Lfunc_end53-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_target
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients:
.Lfunc_begin54:
	.cfi_startproc
	sub	sp, sp, #288
	.cfi_def_cfa_offset 288
	stp	x29, x30, [sp, #240]
	stp	x22, x21, [sp, #256]
	stp	x20, x19, [sp, #272]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -40
	.cfi_offset w29, -48
	mov	x20, x2
	mov	x19, x0
	mov	x0, sp
	mov	w2, #192
	mov	x21, sp
	bl	memcpy
	add	x20, x20, #96
	mov	w22, #8
.LBB54_1:
	add	x0, sp, #216
	mov	x2, sp
	mov	x1, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #24
	mov	x1, x19
	stp	x8, x9, [x20, #-96]
	stur	x10, [x20, #-80]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #48
	mov	x1, x19
	stp	x8, x9, [x20, #-72]
	stur	x10, [x20, #-56]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #72
	mov	x1, x19
	stp	x8, x9, [x20, #-48]
	stur	x10, [x20, #-32]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #96
	mov	x1, x19
	stp	x8, x9, [x20, #-24]
	stur	x10, [x20, #-8]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #120
	mov	x1, x19
	stp	x8, x9, [x20]
	str	x10, [x20, #16]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #144
	mov	x1, x19
	stp	x8, x9, [x20, #24]
	str	x10, [x20, #40]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #216
	ldr	x10, [sp, #232]
	add	x2, x21, #168
	mov	x1, x19
	stp	x8, x9, [x20, #48]
	str	x10, [x20, #64]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #216]
	add	x0, sp, #192
	ldr	x10, [sp, #232]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x20, #72]
	ldp	x8, x9, [sp]
	str	x10, [x20, #88]
	ldr	x10, [sp, #16]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [sp]
	ldp	x8, x9, [x21, #24]
	str	x10, [sp, #16]
	ldur	x10, [x21, #40]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x21, #24]
	ldp	x8, x9, [x21, #48]
	stur	x10, [x21, #40]
	ldur	x10, [x21, #64]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x21, #48]
	ldp	x8, x9, [x21, #72]
	stur	x10, [x21, #64]
	ldur	x10, [x21, #88]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x21, #72]
	ldp	x8, x9, [x21, #96]
	stur	x10, [x21, #88]
	ldur	x10, [x21, #112]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x21, #96]
	ldp	x8, x9, [x21, #120]
	stur	x10, [x21, #112]
	ldur	x10, [x21, #136]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x21, #120]
	ldp	x8, x9, [x21, #144]
	stur	x10, [x21, #136]
	ldur	x10, [x21, #160]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	add	x0, sp, #192
	ldr	x10, [sp, #208]
	add	x2, sp, #216
	mov	w1, #8
	stp	x8, x9, [x21, #144]
	ldp	x8, x9, [x21, #168]
	stur	x10, [x21, #160]
	ldur	x10, [x21, #184]
	stp	x8, x9, [sp, #216]
	str	x10, [sp, #232]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW7sq_iter
	ldp	x8, x9, [sp, #192]
	subs	x22, x22, #1
	ldr	x10, [sp, #208]
	add	x19, x19, #24
	add	x20, x20, #192
	stp	x8, x9, [x21, #168]
	stur	x10, [x21, #184]
	b.ne	.LBB54_1
	ldp	x20, x19, [sp, #272]
	ldp	x22, x21, [sp, #256]
	ldp	x29, x30, [sp, #240]
	add	sp, sp, #288
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end54:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients, .Lfunc_end54-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch17ring_coefficients
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi,@function
_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi:
.Lfunc_begin55:
	.cfi_startproc
	sub	sp, sp, #112
	.cfi_def_cfa_offset 112
	stp	x30, x27, [sp, #32]
	stp	x26, x25, [sp, #48]
	stp	x24, x23, [sp, #64]
	stp	x22, x21, [sp, #80]
	stp	x20, x19, [sp, #96]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w27, -72
	.cfi_offset w30, -80
	mov	x20, x1
	mov	x21, x2
	mov	x19, x0
	add	x0, sp, #8
	mov	x1, x2
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [x20]
	add	x1, sp, #8
	ldp	x22, x23, [sp, #8]
	mov	x0, x20
	ldr	x10, [x20, #16]
	ldr	x24, [sp, #24]
	stp	x8, x9, [sp, #8]
	str	x10, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #24
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x11, [x20]
	add	x1, sp, #8
	ldp	x9, x10, [sp, #8]
	mov	x0, x20
	ldr	x12, [sp, #24]
	stp	x8, x11, [sp, #8]
	ldr	x8, [x20, #16]
	eor	x22, x9, x22
	eor	x23, x10, x23
	eor	x24, x12, x24
	str	x8, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #48
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [x20]
	add	x1, sp, #8
	ldp	x25, x26, [sp, #8]
	mov	x0, x20
	ldr	x10, [x20, #16]
	ldr	x27, [sp, #24]
	stp	x8, x9, [sp, #8]
	str	x10, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #72
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x10, x12, [x20]
	add	x1, sp, #8
	ldp	x8, x9, [sp, #8]
	mov	x0, x20
	ldr	x11, [sp, #24]
	stp	x10, x12, [sp, #8]
	ldr	x10, [x20, #16]
	eor	x8, x8, x25
	eor	x9, x9, x26
	eor	x11, x11, x27
	eor	x22, x8, x22
	eor	x23, x9, x23
	eor	x24, x11, x24
	str	x10, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #96
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [x20]
	add	x1, sp, #8
	ldp	x25, x26, [sp, #8]
	mov	x0, x20
	ldr	x10, [x20, #16]
	ldr	x27, [sp, #24]
	stp	x8, x9, [sp, #8]
	str	x10, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #120
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x11, [x20]
	add	x1, sp, #8
	ldp	x9, x10, [sp, #8]
	mov	x0, x20
	ldr	x12, [sp, #24]
	stp	x8, x11, [sp, #8]
	ldr	x8, [x20, #16]
	eor	x25, x9, x25
	eor	x26, x10, x26
	eor	x27, x12, x27
	str	x8, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #144
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x10, x12, [x20]
	add	x1, sp, #8
	ldp	x8, x9, [sp, #8]
	mov	x0, x20
	ldr	x11, [sp, #24]
	stp	x10, x12, [sp, #8]
	ldr	x10, [x20, #16]
	eor	x8, x8, x25
	eor	x9, x9, x26
	eor	x11, x11, x27
	eor	x22, x8, x22
	eor	x23, x9, x23
	eor	x24, x11, x24
	str	x10, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #8
	add	x1, x21, #168
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x11, [x20]
	add	x1, sp, #8
	ldp	x9, x10, [sp, #8]
	mov	x0, x20
	ldr	x12, [sp, #24]
	stp	x8, x11, [sp, #8]
	ldr	x8, [x20, #16]
	eor	x21, x9, x22
	eor	x22, x10, x23
	eor	x23, x12, x24
	str	x8, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	stp	x22, x23, [x19, #8]
	ldp	x24, x23, [sp, #64]
	str	x21, [x19]
	ldp	x20, x19, [sp, #96]
	ldp	x22, x21, [sp, #80]
	ldp	x26, x25, [sp, #48]
	ldp	x30, x27, [sp, #32]
	add	sp, sp, #112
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
	.cfi_restore w30
	ret
.Lfunc_end55:
	.size	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi, .Lfunc_end55-_RNvNtCsemcRClSg8DH_9native_vm11ring_switch8ring_psi
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus10block_form,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form:
.Lfunc_begin56:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	stp	x30, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	mov	x8, sp
	mov	x20, x2
	mov	x21, x1
	mov	x22, x0
	add	x0, x8, #2
	mov	x1, x3
	mov	w2, #24
	mov	x19, x4
	bl	memcpy
	add	x0, x19, #14
	mov	x1, sp
	mov	w2, #26
	str	wzr, [x19, #8]
	strh	wzr, [x19, #12]
	bl	memcpy
	mov	w8, #1
	cmp	x22, #158
	str	x8, [x19]
	b.hi	.LBB56_2
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.10
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.10
	add	x9, x8, x22, lsl #4
	ldp	x8, x9, [x9]
	add	x23, x9, x8
	b	.LBB56_3
.LBB56_2:
	mov	x23, xzr
	mov	x8, xzr
.LBB56_3:
	subs	x9, x23, x8
	mov	x24, xzr
	csel	x25, xzr, x9, lo
	b	.LBB56_6
.LBB56_4:
	ldp	x8, x9, [x21]
	ldr	x10, [x21, #16]
	str	x10, [sp, #16]
	stp	x8, x9, [sp]
.LBB56_5:
	mov	x3, sp
	mov	x0, x19
	mov	x1, x2
	mov	x2, x4
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled
	add	x21, x21, #24
	add	x8, x22, #1
	add	x24, x24, #1
	tbz	w0, #0, .LBB56_9
.LBB56_6:
	cmp	x25, x24
	mov	x22, x8
	b.eq	.LBB56_9
	mov	x0, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms
	mov	x2, x0
	cmp	x24, x20
	mov	x4, x1
	b.lo	.LBB56_4
	stp	xzr, xzr, [sp, #8]
	str	xzr, [sp]
	b	.LBB56_5
.LBB56_9:
	cmp	x22, x23
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	cset	w0, hs
	ldp	x24, x23, [sp, #48]
	ldp	x30, x25, [sp, #32]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	ret
.Lfunc_end56:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form, .Lfunc_end56-_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout:
.Lfunc_begin57:
	.cfi_startproc
	stp	x29, x30, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x26, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	sub	sp, sp, #1888
	.cfi_def_cfa_offset 1968
	ldr	xzr, [sp]
	mov	x20, x2
	mov	x25, x1
	mov	x19, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #464
	mov	x24, x5
	mov	x22, x4
	mov	x23, x3
	add	x26, sp, #8
	bl	memset
	add	x21, x22, x20
	cbz	x20, .LBB57_4
	ldr	x8, [x25]
	cmp	x20, #1
	str	x8, [sp, #8]
	b.eq	.LBB57_4
	ldr	x8, [x25, #8]
	cmp	x20, #2
	str	x8, [sp, #16]
	b.eq	.LBB57_4
	ldr	x8, [x25, #16]
	str	x8, [sp, #24]
.LBB57_4:
	lsl	x8, x20, #3
	add	x9, x24, #32
	b	.LBB57_6
.LBB57_5:
	ldr	x10, [x9, x10, lsl #3]
	subs	x22, x22, #1
	str	x10, [x26, x8]
	add	x8, x8, #8
	b.eq	.LBB57_8
.LBB57_6:
	ldr	x10, [x23], #16
	cmp	x10, #5
	b.ls	.LBB57_5
	subs	x22, x22, #1
	str	xzr, [x26, x8]
	add	x8, x8, #8
	b.ne	.LBB57_6
.LBB57_8:
	add	x0, sp, #472
	mov	w1, wzr
	mov	w2, #464
	add	x22, sp, #472
	bl	memset
	add	x0, sp, #8
	add	x2, sp, #472
	mov	x1, x21
	mov	w3, #58
	add	x23, sp, #8
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets
	cmp	x0, #1
	b.ne	.LBB57_16
	str	xzr, [sp, #944]
	add	x11, sp, #936
	mov	x8, xzr
	mov	x9, xzr
	add	x10, x11, #16
	add	x11, x11, #72
	str	x1, [sp, #936]
	str	xzr, [sp, #952]
	str	xzr, [sp, #960]
	str	xzr, [sp, #968]
	str	xzr, [sp, #976]
	str	xzr, [sp, #984]
	str	xzr, [sp, #992]
	str	xzr, [sp, #1000]
	str	xzr, [sp, #1008]
	str	xzr, [sp, #1016]
	str	xzr, [sp, #1024]
	str	xzr, [sp, #1032]
	str	xzr, [sp, #1040]
	str	xzr, [sp, #1048]
	str	xzr, [sp, #1056]
	str	xzr, [sp, #1064]
	str	xzr, [sp, #1072]
	str	xzr, [sp, #1080]
	str	xzr, [sp, #1088]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1104]
	str	xzr, [sp, #1112]
	str	xzr, [sp, #1120]
	str	xzr, [sp, #1128]
	str	xzr, [sp, #1136]
	str	xzr, [sp, #1144]
	str	xzr, [sp, #1152]
	str	xzr, [sp, #1160]
	str	xzr, [sp, #1168]
	str	xzr, [sp, #1176]
	str	xzr, [sp, #1184]
	str	xzr, [sp, #1192]
	str	xzr, [sp, #1200]
	str	xzr, [sp, #1208]
	str	xzr, [sp, #1216]
	str	xzr, [sp, #1224]
	str	xzr, [sp, #1232]
	str	xzr, [sp, #1240]
	str	xzr, [sp, #1248]
	str	xzr, [sp, #1256]
	str	xzr, [sp, #1264]
	str	xzr, [sp, #1272]
	str	xzr, [sp, #1280]
	str	xzr, [sp, #1288]
	str	xzr, [sp, #1296]
	str	xzr, [sp, #1304]
	str	xzr, [sp, #1312]
	str	xzr, [sp, #1320]
	str	xzr, [sp, #1328]
	str	xzr, [sp, #1336]
	str	xzr, [sp, #1344]
	str	xzr, [sp, #1352]
	str	xzr, [sp, #1360]
	str	xzr, [sp, #1368]
	str	xzr, [sp, #1376]
	str	xzr, [sp, #1384]
	str	xzr, [sp, #1392]
	str	xzr, [sp, #1400]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1440]
	str	xzr, [sp, #1448]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1488]
	str	xzr, [sp, #1496]
	str	xzr, [sp, #1504]
	str	xzr, [sp, #1512]
	str	xzr, [sp, #1520]
	str	xzr, [sp, #1528]
	str	xzr, [sp, #1536]
	str	xzr, [sp, #1544]
	str	xzr, [sp, #1552]
	str	xzr, [sp, #1560]
	str	xzr, [sp, #1568]
	str	xzr, [sp, #1576]
	str	xzr, [sp, #1584]
	str	xzr, [sp, #1592]
	str	xzr, [sp, #1600]
	str	xzr, [sp, #1608]
	str	xzr, [sp, #1616]
	str	xzr, [sp, #1624]
	str	xzr, [sp, #1632]
	str	xzr, [sp, #1640]
	str	xzr, [sp, #1648]
	str	xzr, [sp, #1656]
	str	xzr, [sp, #1664]
	str	xzr, [sp, #1672]
	str	xzr, [sp, #1680]
	str	xzr, [sp, #1688]
	str	xzr, [sp, #1696]
	str	xzr, [sp, #1704]
	str	xzr, [sp, #1712]
	str	xzr, [sp, #1720]
	str	xzr, [sp, #1728]
	str	xzr, [sp, #1736]
	str	xzr, [sp, #1744]
	str	xzr, [sp, #1752]
	str	xzr, [sp, #1760]
	str	xzr, [sp, #1768]
	str	xzr, [sp, #1776]
	str	xzr, [sp, #1784]
	str	xzr, [sp, #1792]
	str	xzr, [sp, #1800]
	str	xzr, [sp, #1808]
	str	xzr, [sp, #1816]
	str	xzr, [sp, #1824]
	str	xzr, [sp, #1832]
	str	xzr, [sp, #1840]
	str	xzr, [sp, #1848]
	str	xzr, [sp, #1856]
	str	xzr, [sp, #1864]
	str	xzr, [sp, #1872]
	str	xzr, [sp, #1880]
	b	.LBB57_11
.LBB57_10:
	add	x8, x8, #1
	cmp	x21, x8
	b.eq	.LBB57_17
.LBB57_11:
	ldr	x13, [x23, x8, lsl #3]
	ldr	x12, [x22, x8, lsl #3]
	cmp	x8, x20
	b.hs	.LBB57_14
	cmp	x9, #3
	b.hs	.LBB57_16
	add	x14, x10, x9, lsl #4
	add	x9, x9, #1
	stp	x13, x12, [x14]
	b	.LBB57_10
.LBB57_14:
	ldr	x14, [sp, #1000]
	cmp	x14, #55
	b.hs	.LBB57_16
	add	x15, x11, x14, lsl #4
	stp	x13, x12, [x15]
	add	x13, x14, #1
	str	x13, [sp, #1000]
	b	.LBB57_10
.LBB57_16:
	str	xzr, [x19]
	b	.LBB57_18
.LBB57_17:
	add	x0, x19, #8
	add	x1, sp, #936
	mov	w2, #952
	str	x9, [sp, #944]
	bl	memcpy
	mov	w8, #1
	str	x8, [x19]
.LBB57_18:
	add	sp, sp, #1888
	.cfi_def_cfa_offset 80
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x26, x25, [sp, #16]
	ldp	x29, x30, [sp], #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end57:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout, .Lfunc_end57-_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints:
.Lfunc_begin58:
	.cfi_startproc
	sub	sp, sp, #400
	.cfi_def_cfa_offset 400
	stp	x29, x30, [sp, #320]
	stp	x26, x25, [sp, #336]
	stp	x24, x23, [sp, #352]
	stp	x22, x21, [sp, #368]
	stp	x20, x19, [sp, #384]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	ldp	x9, x10, [x6]
	mov	x22, x4
	mov	x25, x3
	mov	x24, x2
	mov	w8, #1
	ldr	x26, [sp, #400]
	add	x3, sp, #8
	mov	w2, #3
	stp	xzr, x9, [sp, #24]
	ldr	x9, [x6, #16]
	mov	w4, #3
	mov	x23, x7
	mov	x20, x5
	mov	x21, x1
	mov	x19, x0
	stp	x8, xzr, [sp, #8]
	stp	x10, x9, [sp, #40]
	stp	xzr, xzr, [sp, #64]
	str	x8, [sp, #56]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	ldp	x8, x9, [x24, #24]
	add	x0, x19, #24
	ldr	x11, [x24, #16]
	add	x3, sp, #80
	mov	x1, x21
	mov	w2, #6
	mov	w4, #6
	stp	x8, x9, [sp, #176]
	ldp	x10, x8, [x24, #40]
	stp	x10, x8, [sp, #192]
	ldp	x9, x8, [x24, #56]
	stp	x9, x8, [sp, #208]
	ldp	x8, x10, [x25, #8]
	mov	w9, #2
	stp	x9, xzr, [sp, #80]
	ldr	x9, [x25]
	stp	x8, x10, [sp, #112]
	stp	xzr, x9, [sp, #96]
	ldp	x9, x8, [x23]
	stp	x9, x8, [sp, #128]
	ldp	x10, x8, [x24]
	ldr	x9, [x23, #16]
	stp	x8, x11, [sp, #160]
	stp	x9, x10, [sp, #144]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	mov	w8, #4
	add	x0, sp, #224
	add	x3, sp, #248
	stp	x8, xzr, [sp, #248]
	ldp	x8, x9, [x22]
	mov	x1, x21
	mov	w2, #3
	mov	w4, #3
	stp	xzr, x8, [sp, #264]
	ldr	x8, [x22, #16]
	stp	x9, x8, [sp, #280]
	ldp	x10, x8, [x26]
	ldr	x9, [x26, #16]
	stp	x10, x8, [sp, #296]
	str	x9, [sp, #312]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	ldp	x8, x11, [sp, #224]
	ldr	x12, [x20, #16]
	ldp	x9, x10, [x20]
	ldr	x13, [sp, #240]
	ldp	x22, x21, [sp, #368]
	ldp	x24, x23, [sp, #352]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x19, #48]
	eor	x8, x13, x12
	str	x8, [x19, #64]
	ldp	x20, x19, [sp, #384]
	ldp	x26, x25, [sp, #336]
	ldp	x29, x30, [sp, #320]
	add	sp, sp, #400
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end58:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints, .Lfunc_end58-_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus14bytecode_share,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus14bytecode_share,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus14bytecode_share:
.Lfunc_begin59:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #576
	.cfi_def_cfa_offset 672
	mov	x19, x0
	add	x0, sp, #120
	mov	x20, x5
	mov	x21, x4
	mov	x22, x3
	mov	x23, x2
	mov	x24, x1
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp, #120]
	cbz	x8, .LBB59_10
	ldp	x8, x9, [sp, #128]
	add	x0, sp, #24
	ldr	x10, [sp, #144]
	mov	w1, wzr
	mov	w2, #96
	add	x25, sp, #24
	stp	x8, x9, [sp]
	str	x10, [sp, #16]
	bl	memset
	ldp	x8, x9, [sp]
	add	x0, sp, #120
	ldr	x10, [sp, #16]
	add	x2, sp, #528
	add	x4, sp, #24
	mov	x1, x24
	mov	w3, #3
	mov	w5, #4
	str	x8, [sp, #528]
	str	x9, [sp, #536]
	str	x10, [sp, #544]
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	ldr	w8, [sp, #120]
	tbz	w8, #0, .LBB59_10
	ldp	x28, x27, [sp, #128]
	add	x0, sp, #120
	ldr	x26, [sp, #144]
	mov	x1, x24
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	w8, [sp, #120]
	tbz	w8, #0, .LBB59_10
	ldp	x8, x9, [sp, #128]
	add	x0, sp, #120
	ldr	x10, [sp, #144]
	mov	w1, wzr
	mov	w2, #384
	str	x8, [sp, #552]
	str	x9, [sp, #560]
	str	x10, [sp, #568]
	bl	memset
	add	x0, sp, #24
	add	x2, sp, #120
	mov	w1, #4
	mov	w3, #16
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	tbz	w0, #0, .LBB59_10
	add	x0, sp, #528
	add	x1, sp, #120
	mov	w2, #16
	mov	x3, x23
	mov	w4, #16
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	add	x0, sp, #504
	add	x1, sp, #528
	add	x2, sp, #552
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #504]
	cmp	x28, x8
	b.ne	.LBB59_10
	ldr	x8, [sp, #512]
	cmp	x27, x8
	b.ne	.LBB59_10
	ldr	x8, [sp, #520]
	cmp	x26, x8
	b.ne	.LBB59_10
	mov	w8, #24
	madd	x9, x21, x8, x20
	add	x8, x21, #4
	cbz	x21, .LBB59_9
.LBB59_8:
	ldp	x10, x11, [x22]
	subs	x21, x21, #1
	ldr	x12, [x22, #16]
	add	x22, x22, #24
	stp	x10, x11, [x20]
	str	x12, [x20, #16]
	add	x20, x20, #24
	b.ne	.LBB59_8
.LBB59_9:
	ldp	x10, x11, [sp, #24]
	ldr	x12, [sp, #40]
	stp	x10, x11, [x9]
	ldp	x10, x11, [x25, #24]
	stp	x12, x10, [x9, #16]
	ldp	x10, x13, [x25, #40]
	ldp	x14, x12, [x25, #56]
	stp	x11, x10, [x9, #32]
	ldp	x11, x10, [x25, #80]
	stp	x13, x14, [x9, #48]
	ldur	x13, [x25, #72]
	stp	x11, x10, [x9, #80]
	ldr	x11, [sp]
	stp	x12, x13, [x9, #64]
	ldp	x9, x10, [sp, #8]
	ldr	x12, [sp, #560]
	stp	x9, x10, [x19, #16]
	ldr	x10, [sp, #552]
	ldr	x9, [sp, #568]
	stp	x8, x10, [x19, #32]
	mov	w8, #1
	stp	x12, x9, [x19, #48]
	stp	x8, x11, [x19]
	b	.LBB59_11
.LBB59_10:
	str	xzr, [x19]
.LBB59_11:
	add	sp, sp, #576
	.cfi_def_cfa_offset 96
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
.Lfunc_end59:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus14bytecode_share, .Lfunc_end59-_RNvNtCsemcRClSg8DH_9native_vm3bus14bytecode_share
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side:
.Lfunc_begin60:
	.cfi_startproc
	sub	sp, sp, #368
	.cfi_def_cfa_offset 368
	stp	x29, x30, [sp, #272]
	stp	x28, x27, [sp, #288]
	stp	x26, x25, [sp, #304]
	stp	x24, x23, [sp, #320]
	stp	x22, x21, [sp, #336]
	stp	x20, x19, [sp, #352]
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
	ldr	x8, [x7, #8]
	ldr	x9, [sp, #376]
	add	x10, x7, #16
	ldp	x27, x28, [sp, #408]
	mov	x20, x7
	cmp	x8, #4
	ldr	x19, [sp, #400]
	mov	x21, x6
	csel	x26, x8, xzr, lo
	mov	w8, #8
	mov	x25, x3
	csel	x23, x10, x8, lo
	cmp	x9, x26
	stp	x1, x5, [sp, #136]
	csel	x22, x9, x26, lo
	str	x0, [sp, #40]
	stp	x19, x2, [sp, #96]
	str	x4, [sp, #152]
	str	x27, [sp, #112]
	cbz	x22, .LBB60_4
	ldp	x8, x10, [x23]
	mov	w9, #24
	mov	x29, x28
	mov	w12, #8
	str	x25, [sp, #128]
	stp	x21, x20, [sp, #160]
	ldp	x20, x21, [x19]
	madd	x9, x8, x9, x27
	ldr	x27, [sp, #368]
	subs	x11, x28, x8
	lsr	x10, x10, x8
	csel	x1, xzr, x11, lo
	ldr	x19, [x19, #16]
	ldp	x24, x25, [x27]
	ldr	x28, [x27, #16]
	add	x0, sp, #200
	mov	x4, x1
	csel	x3, x12, x9, lo
	cmp	x8, #63
	csel	x2, xzr, x10, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	eor	x8, x20, x24
	eor	x9, x21, x25
	add	x0, sp, #176
	stp	x8, x9, [sp, #224]
	eor	x8, x19, x28
	add	x1, sp, #200
	add	x2, sp, #224
	stp	x21, x20, [sp, #80]
	str	x19, [sp, #120]
	str	x8, [sp, #240]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x21, x19, [sp, #176]
	cmp	x22, #1
	ldr	x20, [sp, #192]
	b.eq	.LBB60_3
	ldp	x8, x10, [x23, #16]
	mov	w9, #24
	ldr	x11, [sp, #112]
	mov	w12, #8
	ldr	x28, [x27, #40]
	ldp	x24, x25, [x27, #24]
	add	x0, sp, #200
	madd	x9, x8, x9, x11
	subs	x11, x29, x8
	lsr	x10, x10, x8
	csel	x1, xzr, x11, lo
	mov	x4, x1
	csel	x3, x12, x9, lo
	cmp	x8, #63
	csel	x2, xzr, x10, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	ldp	x9, x8, [sp, #80]
	add	x0, sp, #176
	add	x1, sp, #200
	add	x2, sp, #224
	eor	x8, x8, x24
	eor	x9, x9, x25
	stp	x8, x9, [sp, #224]
	ldr	x8, [sp, #120]
	eor	x8, x8, x28
	str	x8, [sp, #240]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #176]
	cmp	x22, #2
	ldr	x10, [sp, #192]
	eor	x21, x8, x21
	eor	x19, x9, x19
	eor	x20, x10, x20
	b.ne	.LBB60_6
.LBB60_3:
	stp	x21, x20, [sp, #16]
	str	x19, [sp, #32]
	b	.LBB60_7
.LBB60_4:
	mov	x24, x2
	stp	xzr, xzr, [sp, #16]
	str	xzr, [sp, #32]
	cbnz	x26, .LBB60_8
.LBB60_5:
	mov	x29, xzr
	mov	x22, xzr
	mov	w8, #1
	str	x8, [sp, #168]
	b	.LBB60_12
.LBB60_6:
	ldp	x8, x10, [x23, #32]
	mov	w9, #24
	ldr	x11, [sp, #112]
	mov	w12, #8
	ldr	x25, [x27, #64]
	ldp	x22, x24, [x27, #48]
	add	x0, sp, #200
	madd	x9, x8, x9, x11
	subs	x11, x29, x8
	lsr	x10, x10, x8
	csel	x1, xzr, x11, lo
	mov	x4, x1
	csel	x3, x12, x9, lo
	cmp	x8, #63
	csel	x2, xzr, x10, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	ldp	x9, x8, [sp, #80]
	add	x0, sp, #176
	add	x1, sp, #200
	add	x2, sp, #224
	eor	x8, x8, x22
	eor	x9, x9, x24
	stp	x8, x9, [sp, #224]
	ldr	x8, [sp, #120]
	eor	x8, x8, x25
	str	x8, [sp, #240]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #176]
	ldr	x10, [sp, #192]
	eor	x20, x10, x20
	eor	x21, x8, x21
	eor	x19, x9, x19
	str	x19, [sp, #32]
	stp	x21, x20, [sp, #16]
.LBB60_7:
	ldp	x24, x27, [sp, #104]
	mov	x28, x29
	ldp	x21, x20, [sp, #160]
	ldr	x19, [sp, #96]
	ldr	x4, [sp, #152]
	ldr	x25, [sp, #128]
	cbz	x26, .LBB60_5
.LBB60_8:
	ldp	x8, x10, [x23]
	mov	w9, #24
	mov	w12, #8
	add	x0, sp, #224
	madd	x9, x8, x9, x27
	subs	x11, x28, x8
	lsr	x10, x10, x8
	csel	x1, xzr, x11, lo
	mov	x4, x1
	csel	x3, x12, x9, lo
	cmp	x8, #63
	csel	x2, xzr, x10, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	ldp	x8, x29, [sp, #224]
	cmp	x26, #1
	ldr	x22, [sp, #240]
	eor	x8, x8, #0x1
	str	x8, [sp, #168]
	b.eq	.LBB60_11
	ldp	x8, x10, [x23, #16]
	mov	w9, #24
	mov	w12, #8
	add	x0, sp, #224
	madd	x9, x8, x9, x27
	subs	x11, x28, x8
	lsr	x10, x10, x8
	csel	x1, xzr, x11, lo
	mov	x4, x1
	csel	x3, x12, x9, lo
	cmp	x8, #63
	csel	x2, xzr, x10, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	ldp	x8, x9, [sp, #224]
	cmp	x26, #2
	ldr	x11, [sp, #168]
	ldr	x10, [sp, #240]
	eor	x11, x8, x11
	eor	x29, x9, x29
	eor	x22, x10, x22
	mov	x8, x11
	str	x11, [sp, #168]
	b.eq	.LBB60_11
	mov	x26, x8
	ldp	x8, x10, [x23, #32]
	mov	w9, #24
	mov	w12, #8
	add	x0, sp, #224
	madd	x9, x8, x9, x27
	subs	x11, x28, x8
	lsr	x10, x10, x8
	csel	x1, xzr, x11, lo
	mov	x4, x1
	csel	x3, x12, x9, lo
	cmp	x8, #63
	csel	x2, xzr, x10, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	ldp	x8, x9, [sp, #224]
	ldr	x10, [sp, #240]
	eor	x22, x10, x22
	eor	x26, x8, x26
	eor	x29, x9, x29
	str	x26, [sp, #168]
.LBB60_11:
	ldr	x4, [sp, #152]
.LBB60_12:
	ldr	x8, [x20, #64]
	ldr	x10, [sp, #144]
	str	x22, [sp, #160]
	cmp	x10, x8
	sub	x9, x8, #1
	csel	x12, x10, x8, lo
	cmp	x9, #54
	b.hi	.LBB60_18
	ldp	x8, x9, [sp, #384]
	mov	x22, xzr
	mov	x23, xzr
	mov	x11, xzr
	mov	w26, #24
	mov	w13, #8
	stp	x8, x9, [sp, #80]
	mov	w8, #7912
	ldr	x9, [sp, #136]
	madd	x10, x25, x8, x9
	add	x8, x24, #8
	add	x9, x21, #32
	add	x25, x20, #80
	stp	x8, x10, [sp, #64]
	add	x8, x21, #80
	add	x21, x4, #8
	stp	x8, x9, [sp, #48]
.LBB60_14:
	ldp	x8, x9, [x25, #-8]
	add	x0, sp, #248
	stp	x12, x11, [sp, #144]
	madd	x10, x8, x26, x27
	subs	x11, x28, x8
	lsr	x9, x9, x8
	csel	x1, xzr, x11, lo
	mov	x4, x1
	csel	x3, x13, x10, lo
	cmp	x8, #63
	csel	x2, xzr, x9, hi
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	ldp	x1, x2, [sp, #80]
	mov	x3, x19
	ldp	x20, x26, [sp, #248]
	mov	x4, x24
	ldr	x8, [sp, #264]
	ldr	x0, [x21]
	str	x8, [sp, #136]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus10block_form
	tbz	w0, #0, .LBB60_20
	mov	x19, x26
	mov	x26, x21
	ldur	x21, [x21, #-8]
	cmp	x21, #5
	b.hi	.LBB60_20
	mov	w8, #40
	adrp	x9, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.12
	add	x9, x9, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12
	madd	x8, x21, x8, x9
	ldr	x9, [sp, #72]
	mov	w10, #23736
	stp	x23, x22, [sp, #120]
	mov	x22, x29
	mov	x27, x28
	madd	x0, x21, x10, x9
	ldr	x9, [x24]
	mov	w10, #8
	add	x3, sp, #248
	cmp	x9, #248
	ldp	x29, x28, [x8, #24]
	ldr	x8, [sp, #64]
	csel	x24, x9, xzr, lo
	csel	x23, x8, x10, lo
	mov	x2, x24
	mov	x1, x23
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7FormBuf10add_scaled
	cbz	w0, .LBB60_20
	ldr	x10, [sp, #168]
	mov	w8, #24
	adrp	x9, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.13
	add	x9, x9, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13
	madd	x8, x29, x8, x9
	ldr	x11, [sp, #136]
	add	x9, x28, x29
	eor	x10, x20, x10
	add	x0, sp, #224
	cmp	x9, x29
	str	x10, [sp, #168]
	mov	w10, #205
	ccmp	x9, x10, #2, hs
	ldr	x9, [sp, #56]
	ldr	x10, [sp, #160]
	eor	x29, x19, x22
	csel	x20, x28, xzr, lo
	mov	x28, x27
	ldr	x9, [x9, x21, lsl #3]
	eor	x10, x11, x10
	add	x25, x25, #16
	str	x10, [sp, #160]
	mov	w10, #8
	csel	x22, x8, x10, lo
	ldr	x8, [sp, #48]
	cmp	x9, x27
	csel	x2, x9, x27, lo
	ldr	x27, [sp, #112]
	ldr	x3, [x8, x21, lsl #3]
	mov	x21, x26
	mov	w26, #24
	mov	x1, x27
	add	x21, x21, #16
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight
	add	x0, sp, #176
	add	x1, sp, #248
	add	x2, sp, #224
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #224
	mov	x1, x23
	mov	x2, x24
	mov	x3, x22
	mov	x4, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	ldp	x8, x9, [sp, #224]
	add	x0, sp, #224
	ldr	x10, [sp, #240]
	add	x1, sp, #176
	add	x2, sp, #200
	eor	x8, x8, #0x1
	str	x10, [sp, #216]
	stp	x8, x9, [sp, #200]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	mov	w13, #8
	ldp	x12, x11, [sp, #144]
	ldr	x10, [sp, #240]
	ldp	x23, x22, [sp, #120]
	ldp	x19, x24, [sp, #96]
	subs	x12, x12, #1
	eor	x11, x8, x11
	eor	x23, x9, x23
	eor	x22, x10, x22
	b.ne	.LBB60_14
	b	.LBB60_19
.LBB60_18:
	mov	x11, xzr
	mov	x23, xzr
	mov	x22, xzr
.LBB60_19:
	ldp	x9, x12, [sp, #16]
	ldr	x8, [sp, #424]
	ldp	x14, x13, [sp, #160]
	ldr	x10, [sp, #32]
	eor	x9, x9, x11
	eor	x10, x29, x10
	eor	x9, x13, x9
	ldp	x11, x13, [x8]
	eor	x12, x14, x12
	ldr	x8, [x8, #16]
	eor	x10, x10, x23
	eor	x9, x9, x11
	eor	x11, x12, x22
	ldr	x12, [sp, #40]
	eor	x10, x10, x13
	eor	x8, x11, x8
	stp	x9, x10, [x12, #8]
	str	x8, [x12, #24]
	mov	w8, #1
	b	.LBB60_21
.LBB60_20:
	ldr	x12, [sp, #40]
	mov	x8, xzr
.LBB60_21:
	ldp	x20, x19, [sp, #352]
	str	x8, [x12]
	ldp	x22, x21, [sp, #336]
	ldp	x24, x23, [sp, #320]
	ldp	x26, x25, [sp, #304]
	ldp	x28, x27, [sp, #288]
	ldp	x29, x30, [sp, #272]
	add	sp, sp, #368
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
.Lfunc_end60:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side, .Lfunc_end60-_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance,@function
_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance:
.Lfunc_begin61:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	.cfi_def_cfa_offset 4192
	ldr	xzr, [sp]
	sub	sp, sp, #2928
	.cfi_def_cfa_offset 7120
	ldr	xzr, [sp]
	ldp	x25, x27, [x1]
	mov	x20, x1
	mov	x23, x0
	add	x0, sp, #1, lsl #12
	mov	x24, x3
	mov	x19, x2
	adrp	x3, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.14
	add	x3, x3, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14
	add	x0, x0, #904
	add	x1, sp, #72
	mov	w2, #3
	mov	w4, #55
	mov	x5, x20
	add	x22, sp, #1, lsl #12
	stp	xzr, x25, [sp, #72]
	str	x27, [sp, #88]
	add	x22, x22, #904
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	ldr	x8, [sp, #5000]
	cbz	x8, .LBB61_23
	add	x8, sp, #96
	ldr	x21, [sp, #5008]
	add	x1, x22, #16
	add	x0, x8, #8
	mov	w2, #944
	bl	memcpy
	add	x0, sp, #1, lsl #12
	adrp	x3, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.15
	add	x3, x3, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15
	add	x0, x0, #904
	add	x1, sp, #72
	mov	w2, #3
	mov	w4, #55
	mov	x5, x20
	add	x22, sp, #1, lsl #12
	str	x21, [sp, #96]
	add	x22, x22, #904
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	ldr	w8, [sp, #5000]
	tbz	w8, #0, .LBB61_23
	add	x0, sp, #1048
	add	x1, x22, #8
	mov	w2, #952
	bl	memcpy
	add	x0, sp, #1, lsl #12
	adrp	x3, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.16
	add	x3, x3, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16
	add	x0, x0, #904
	mov	w1, #8
	mov	x2, xzr
	mov	w4, #49
	mov	x5, x20
	add	x22, sp, #1, lsl #12
	add	x22, x22, #904
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus10bus_layout
	ldr	w8, [sp, #5000]
	tbz	w8, #0, .LBB61_23
	add	x0, sp, #2000
	add	x1, x22, #8
	mov	w2, #952
	bl	memcpy
	add	x0, sp, #2952
	mov	w1, wzr
	mov	w2, #384
	bl	memset
	add	x1, sp, #2952
	mov	x0, x23
	mov	w2, #16
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x0, sp, #1, lsl #12
	mov	x1, x23
	add	x0, x0, #2904
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	add	x8, sp, #3336
	add	x1, sp, #1, lsl #12
	mov	w2, #1512
	add	x0, x8, #80
	add	x1, x1, #904
	str	xzr, [sp, #5008]
	str	xzr, [sp, #5000]
	add	x22, x8, #80
	str	xzr, [sp, #5016]
	str	xzr, [sp, #5024]
	str	xzr, [sp, #5032]
	str	xzr, [sp, #5040]
	str	xzr, [sp, #5048]
	str	xzr, [sp, #5056]
	str	xzr, [sp, #5064]
	str	xzr, [sp, #5072]
	str	xzr, [sp, #5080]
	str	xzr, [sp, #5088]
	str	xzr, [sp, #5096]
	str	xzr, [sp, #5104]
	str	xzr, [sp, #5112]
	str	xzr, [sp, #5120]
	str	xzr, [sp, #5128]
	str	xzr, [sp, #5136]
	str	xzr, [sp, #5152]
	str	xzr, [sp, #5144]
	str	xzr, [sp, #5160]
	str	xzr, [sp, #5168]
	str	xzr, [sp, #5176]
	str	xzr, [sp, #5184]
	str	xzr, [sp, #5192]
	str	xzr, [sp, #5200]
	str	xzr, [sp, #5208]
	str	xzr, [sp, #5216]
	str	xzr, [sp, #5224]
	str	xzr, [sp, #5232]
	str	xzr, [sp, #5240]
	str	xzr, [sp, #5248]
	str	xzr, [sp, #5256]
	str	xzr, [sp, #5264]
	str	xzr, [sp, #5272]
	str	xzr, [sp, #5280]
	str	xzr, [sp, #5296]
	str	xzr, [sp, #5288]
	str	xzr, [sp, #5328]
	str	xzr, [sp, #5320]
	str	xzr, [sp, #5304]
	str	xzr, [sp, #5312]
	str	xzr, [sp, #5344]
	str	xzr, [sp, #5336]
	str	xzr, [sp, #5376]
	str	xzr, [sp, #5368]
	str	xzr, [sp, #5352]
	str	xzr, [sp, #5360]
	str	xzr, [sp, #5392]
	str	xzr, [sp, #5384]
	str	xzr, [sp, #5400]
	str	xzr, [sp, #5408]
	str	xzr, [sp, #5416]
	str	xzr, [sp, #5424]
	str	xzr, [sp, #5440]
	str	xzr, [sp, #5432]
	str	xzr, [sp, #5472]
	str	xzr, [sp, #5464]
	str	xzr, [sp, #5448]
	str	xzr, [sp, #5456]
	str	xzr, [sp, #5488]
	str	xzr, [sp, #5480]
	str	xzr, [sp, #5520]
	str	xzr, [sp, #5512]
	str	xzr, [sp, #5496]
	str	xzr, [sp, #5504]
	str	xzr, [sp, #5544]
	str	xzr, [sp, #5536]
	str	xzr, [sp, #5528]
	str	xzr, [sp, #5568]
	str	xzr, [sp, #5560]
	str	xzr, [sp, #5552]
	str	xzr, [sp, #5592]
	str	xzr, [sp, #5584]
	str	xzr, [sp, #5576]
	str	xzr, [sp, #5616]
	str	xzr, [sp, #5608]
	str	xzr, [sp, #5600]
	str	xzr, [sp, #5640]
	str	xzr, [sp, #5632]
	str	xzr, [sp, #5624]
	str	xzr, [sp, #5664]
	str	xzr, [sp, #5656]
	str	xzr, [sp, #5648]
	str	xzr, [sp, #5688]
	str	xzr, [sp, #5680]
	str	xzr, [sp, #5672]
	str	xzr, [sp, #5712]
	str	xzr, [sp, #5704]
	str	xzr, [sp, #5696]
	str	xzr, [sp, #5736]
	str	xzr, [sp, #5728]
	str	xzr, [sp, #5720]
	str	xzr, [sp, #5760]
	str	xzr, [sp, #5752]
	str	xzr, [sp, #5744]
	str	xzr, [sp, #5784]
	str	xzr, [sp, #5776]
	str	xzr, [sp, #5768]
	str	xzr, [sp, #5808]
	str	xzr, [sp, #5800]
	str	xzr, [sp, #5792]
	str	xzr, [sp, #5832]
	str	xzr, [sp, #5824]
	str	xzr, [sp, #5816]
	str	xzr, [sp, #5856]
	str	xzr, [sp, #5848]
	str	xzr, [sp, #5840]
	str	xzr, [sp, #5880]
	str	xzr, [sp, #5872]
	str	xzr, [sp, #5864]
	str	xzr, [sp, #5904]
	str	xzr, [sp, #5896]
	str	xzr, [sp, #5888]
	str	xzr, [sp, #5928]
	str	xzr, [sp, #5920]
	str	xzr, [sp, #5912]
	str	xzr, [sp, #5952]
	str	xzr, [sp, #5944]
	str	xzr, [sp, #5936]
	str	xzr, [sp, #5976]
	str	xzr, [sp, #5968]
	str	xzr, [sp, #5960]
	str	xzr, [sp, #6000]
	str	xzr, [sp, #5992]
	str	xzr, [sp, #5984]
	str	xzr, [sp, #6024]
	str	xzr, [sp, #6016]
	str	xzr, [sp, #6008]
	str	xzr, [sp, #6048]
	str	xzr, [sp, #6040]
	str	xzr, [sp, #6032]
	str	xzr, [sp, #6072]
	str	xzr, [sp, #6064]
	str	xzr, [sp, #6056]
	str	xzr, [sp, #6096]
	str	xzr, [sp, #6088]
	str	xzr, [sp, #6080]
	str	xzr, [sp, #6120]
	str	xzr, [sp, #6112]
	str	xzr, [sp, #6104]
	str	xzr, [sp, #6144]
	str	xzr, [sp, #6136]
	str	xzr, [sp, #6128]
	str	xzr, [sp, #6168]
	str	xzr, [sp, #6160]
	str	xzr, [sp, #6152]
	str	xzr, [sp, #6192]
	str	xzr, [sp, #6184]
	str	xzr, [sp, #6176]
	str	xzr, [sp, #6216]
	str	xzr, [sp, #6208]
	str	xzr, [sp, #6200]
	str	xzr, [sp, #6240]
	str	xzr, [sp, #6232]
	str	xzr, [sp, #6224]
	str	xzr, [sp, #6264]
	str	xzr, [sp, #6256]
	str	xzr, [sp, #6248]
	str	xzr, [sp, #6288]
	str	xzr, [sp, #6280]
	str	xzr, [sp, #6272]
	str	xzr, [sp, #6312]
	str	xzr, [sp, #6304]
	str	xzr, [sp, #6296]
	str	xzr, [sp, #6336]
	str	xzr, [sp, #6328]
	str	xzr, [sp, #6320]
	str	xzr, [sp, #6360]
	str	xzr, [sp, #6352]
	str	xzr, [sp, #6344]
	str	xzr, [sp, #6384]
	str	xzr, [sp, #6376]
	str	xzr, [sp, #6368]
	str	xzr, [sp, #6408]
	str	xzr, [sp, #6400]
	str	xzr, [sp, #6392]
	str	xzr, [sp, #6432]
	str	xzr, [sp, #6424]
	str	xzr, [sp, #6416]
	str	xzr, [sp, #6456]
	str	xzr, [sp, #6448]
	str	xzr, [sp, #6440]
	str	xzr, [sp, #6480]
	str	xzr, [sp, #6472]
	str	xzr, [sp, #6464]
	str	xzr, [sp, #6504]
	str	xzr, [sp, #6496]
	str	xzr, [sp, #6488]
	bl	memcpy
	add	x0, sp, #3336
	mov	w1, wzr
	mov	w2, #80
	bl	memset
	add	x0, sp, #1, lsl #12
	add	x3, sp, #3336
	mov	x1, x23
	add	x0, x0, #904
	mov	x2, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products
	ldr	w8, [sp, #5000]
	tbz	w8, #0, .LBB61_23
	ldr	x8, [sp, #5008]
	cbnz	x8, .LBB61_7
	ldr	x8, [sp, #5016]
	cbnz	x8, .LBB61_7
	ldr	x8, [sp, #5024]
	cbz	x8, .LBB61_23
.LBB61_7:
	ldr	x8, [sp, #3408]
	add	x0, sp, #1, lsl #12
	add	x28, sp, #1, lsl #12
	add	x0, x0, #832
	mov	w1, wzr
	mov	w2, #72
	cmp	x8, #64
	add	x28, x28, #832
	csel	x21, x8, xzr, lo
	mov	w8, #8
	csel	x22, x22, x8, lo
	cmp	x25, x21
	csel	x26, x25, x21, lo
	cmp	x27, x21
	csel	x25, x27, x21, lo
	bl	memset
	add	x1, sp, #1, lsl #12
	mov	x0, x23
	mov	w2, #3
	add	x1, x1, #832
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	cbz	w0, .LBB61_23
	add	x0, sp, #1, lsl #12
	mov	x1, x23
	add	x0, x0, #904
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	w8, [sp, #5000]
	tbz	w8, #0, .LBB61_23
	ldr	x8, [sp, #5008]
	ldr	x9, [sp, #5016]
	add	x0, sp, #1, lsl #12
	ldr	x10, [sp, #5024]
	add	x0, x0, #904
	mov	x1, x23
	str	x8, [sp, #6952]
	str	x9, [sp, #6960]
	str	x10, [sp, #6968]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	w8, [sp, #5000]
	tbz	w8, #0, .LBB61_23
	ldr	x8, [sp, #5008]
	ldr	x9, [sp, #5016]
	add	x4, sp, #1, lsl #12
	ldr	x10, [sp, #5024]
	add	x4, x4, #832
	mov	x0, x24
	mov	x1, xzr
	mov	x2, x22
	mov	x3, x26
	str	x8, [sp, #6976]
	str	x9, [sp, #6984]
	str	x10, [sp, #6992]
	str	xzr, [x24]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	tbz	w0, #0, .LBB61_23
	add	x4, x28, #24
	mov	x0, x24
	mov	w1, #1
	mov	x2, x22
	mov	x3, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB61_23
	add	x4, x28, #48
	mov	x0, x24
	mov	w1, #2
	mov	x2, x22
	mov	x3, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB61_23
	add	x4, sp, #1, lsl #12
	mov	x0, x24
	mov	w1, #3
	add	x4, x4, #2856
	mov	x2, x22
	mov	x3, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB61_23
	add	x4, sp, #1, lsl #12
	mov	x0, x24
	mov	w1, #4
	add	x4, x4, #2880
	mov	x2, x22
	mov	x3, x25
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB61_23
	add	x0, sp, #1, lsl #12
	add	x5, sp, #1, lsl #12
	add	x2, sp, #2952
	add	x0, x0, #2712
	add	x5, x5, #904
	mov	x1, x23
	mov	x3, x22
	mov	x4, x25
	str	xzr, [sp, #5008]
	str	xzr, [sp, #5000]
	str	xzr, [sp, #5016]
	str	xzr, [sp, #5024]
	str	xzr, [sp, #5032]
	str	xzr, [sp, #5040]
	str	xzr, [sp, #5048]
	str	xzr, [sp, #5056]
	str	xzr, [sp, #5064]
	str	xzr, [sp, #5072]
	str	xzr, [sp, #5080]
	str	xzr, [sp, #5088]
	str	xzr, [sp, #5096]
	str	xzr, [sp, #5104]
	str	xzr, [sp, #5112]
	str	xzr, [sp, #5120]
	str	xzr, [sp, #5128]
	str	xzr, [sp, #5136]
	str	xzr, [sp, #5152]
	str	xzr, [sp, #5144]
	str	xzr, [sp, #5184]
	str	xzr, [sp, #5176]
	str	xzr, [sp, #5160]
	str	xzr, [sp, #5168]
	str	xzr, [sp, #5200]
	str	xzr, [sp, #5192]
	str	xzr, [sp, #5232]
	str	xzr, [sp, #5224]
	str	xzr, [sp, #5208]
	str	xzr, [sp, #5216]
	str	xzr, [sp, #5248]
	str	xzr, [sp, #5240]
	str	xzr, [sp, #5256]
	str	xzr, [sp, #5264]
	str	xzr, [sp, #5272]
	str	xzr, [sp, #5280]
	str	xzr, [sp, #5296]
	str	xzr, [sp, #5288]
	str	xzr, [sp, #5328]
	str	xzr, [sp, #5320]
	str	xzr, [sp, #5304]
	str	xzr, [sp, #5312]
	str	xzr, [sp, #5344]
	str	xzr, [sp, #5336]
	str	xzr, [sp, #5376]
	str	xzr, [sp, #5368]
	str	xzr, [sp, #5352]
	str	xzr, [sp, #5360]
	str	xzr, [sp, #5392]
	str	xzr, [sp, #5384]
	str	xzr, [sp, #5424]
	str	xzr, [sp, #5416]
	str	xzr, [sp, #5400]
	str	xzr, [sp, #5408]
	str	xzr, [sp, #5440]
	str	xzr, [sp, #5432]
	str	xzr, [sp, #5472]
	str	xzr, [sp, #5464]
	str	xzr, [sp, #5448]
	str	xzr, [sp, #5456]
	str	xzr, [sp, #5488]
	str	xzr, [sp, #5480]
	str	xzr, [sp, #5520]
	str	xzr, [sp, #5512]
	str	xzr, [sp, #5496]
	str	xzr, [sp, #5504]
	str	xzr, [sp, #5544]
	str	xzr, [sp, #5536]
	str	xzr, [sp, #5528]
	str	xzr, [sp, #5568]
	str	xzr, [sp, #5560]
	str	xzr, [sp, #5552]
	str	xzr, [sp, #5592]
	str	xzr, [sp, #5584]
	str	xzr, [sp, #5576]
	str	xzr, [sp, #5616]
	str	xzr, [sp, #5608]
	str	xzr, [sp, #5600]
	str	xzr, [sp, #5640]
	str	xzr, [sp, #5632]
	str	xzr, [sp, #5624]
	str	xzr, [sp, #5664]
	str	xzr, [sp, #5656]
	str	xzr, [sp, #5648]
	str	xzr, [sp, #5688]
	str	xzr, [sp, #5680]
	str	xzr, [sp, #5672]
	str	xzr, [sp, #5712]
	str	xzr, [sp, #5704]
	str	xzr, [sp, #5696]
	str	xzr, [sp, #5736]
	str	xzr, [sp, #5728]
	str	xzr, [sp, #5720]
	str	xzr, [sp, #5760]
	str	xzr, [sp, #5752]
	str	xzr, [sp, #5744]
	str	xzr, [sp, #5784]
	str	xzr, [sp, #5776]
	str	xzr, [sp, #5768]
	str	xzr, [sp, #5808]
	str	xzr, [sp, #5800]
	str	xzr, [sp, #5792]
	str	xzr, [sp, #5832]
	str	xzr, [sp, #5824]
	str	xzr, [sp, #5816]
	str	xzr, [sp, #5856]
	str	xzr, [sp, #5848]
	str	xzr, [sp, #5840]
	str	xzr, [sp, #5880]
	str	xzr, [sp, #5872]
	str	xzr, [sp, #5864]
	str	xzr, [sp, #5904]
	str	xzr, [sp, #5896]
	str	xzr, [sp, #5888]
	str	xzr, [sp, #5928]
	str	xzr, [sp, #5920]
	str	xzr, [sp, #5912]
	str	xzr, [sp, #5952]
	str	xzr, [sp, #5944]
	str	xzr, [sp, #5936]
	str	xzr, [sp, #5976]
	str	xzr, [sp, #5968]
	str	xzr, [sp, #5960]
	str	xzr, [sp, #6000]
	str	xzr, [sp, #5992]
	str	xzr, [sp, #5984]
	str	xzr, [sp, #6024]
	str	xzr, [sp, #6016]
	str	xzr, [sp, #6008]
	str	xzr, [sp, #6048]
	str	xzr, [sp, #6040]
	str	xzr, [sp, #6032]
	str	xzr, [sp, #6072]
	str	xzr, [sp, #6064]
	str	xzr, [sp, #6056]
	str	xzr, [sp, #6096]
	str	xzr, [sp, #6088]
	str	xzr, [sp, #6080]
	str	xzr, [sp, #6120]
	str	xzr, [sp, #6112]
	str	xzr, [sp, #6104]
	str	xzr, [sp, #6144]
	str	xzr, [sp, #6136]
	str	xzr, [sp, #6128]
	str	xzr, [sp, #6168]
	str	xzr, [sp, #6160]
	str	xzr, [sp, #6152]
	str	xzr, [sp, #6192]
	str	xzr, [sp, #6184]
	str	xzr, [sp, #6176]
	str	xzr, [sp, #6216]
	str	xzr, [sp, #6208]
	str	xzr, [sp, #6200]
	str	xzr, [sp, #6240]
	str	xzr, [sp, #6232]
	str	xzr, [sp, #6224]
	str	xzr, [sp, #6264]
	str	xzr, [sp, #6256]
	str	xzr, [sp, #6248]
	str	xzr, [sp, #6288]
	str	xzr, [sp, #6280]
	str	xzr, [sp, #6272]
	str	xzr, [sp, #6312]
	str	xzr, [sp, #6304]
	str	xzr, [sp, #6296]
	str	xzr, [sp, #6336]
	str	xzr, [sp, #6328]
	str	xzr, [sp, #6320]
	str	xzr, [sp, #6360]
	str	xzr, [sp, #6352]
	str	xzr, [sp, #6344]
	str	xzr, [sp, #6384]
	str	xzr, [sp, #6376]
	str	xzr, [sp, #6368]
	str	xzr, [sp, #6408]
	str	xzr, [sp, #6400]
	str	xzr, [sp, #6392]
	str	xzr, [sp, #6432]
	str	xzr, [sp, #6424]
	str	xzr, [sp, #6416]
	str	xzr, [sp, #6456]
	str	xzr, [sp, #6448]
	str	xzr, [sp, #6440]
	str	xzr, [sp, #6480]
	str	xzr, [sp, #6472]
	str	xzr, [sp, #6464]
	str	xzr, [sp, #6504]
	str	xzr, [sp, #6496]
	str	xzr, [sp, #6488]
	str	xzr, [sp, #6528]
	str	xzr, [sp, #6520]
	str	xzr, [sp, #6512]
	str	xzr, [sp, #6552]
	str	xzr, [sp, #6544]
	str	xzr, [sp, #6536]
	str	xzr, [sp, #6576]
	str	xzr, [sp, #6568]
	str	xzr, [sp, #6560]
	str	xzr, [sp, #6600]
	str	xzr, [sp, #6592]
	str	xzr, [sp, #6584]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus14bytecode_share
	ldr	x8, [sp, #6808]
	cbz	x8, .LBB61_23
	ldr	x8, [sp, #6816]
	ldr	x9, [sp, #6824]
	ldr	x2, [sp, #6840]
	ldr	x10, [sp, #6832]
	str	x8, [sp, #6608]
	ldr	x8, [sp, #6848]
	cmp	x2, #68
	str	x9, [sp, #6616]
	ldr	x9, [sp, #6856]
	str	x8, [sp, #6928]
	ldr	x8, [sp, #6864]
	str	x10, [sp, #6624]
	str	x9, [sp, #6936]
	str	x8, [sp, #6944]
	b.hs	.LBB61_23
	add	x8, x19, #34, lsl #12
	add	x1, sp, #1, lsl #12
	add	x23, x8, #3152
	add	x1, x1, #904
	add	x0, x23, #1592
	str	xzr, [x23, #1592]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj43_E6extendB4_
	cbz	w0, .LBB61_23
	add	x8, x19, #35, lsl #12
	ldr	x9, [sp, #6928]
	ldr	x10, [sp, #6936]
	add	x8, x8, #2264
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	stp	x9, x10, [x8]
	ldr	x9, [sp, #6944]
	mov	w29, #2
	add	x0, x0, #2536
	add	x1, x1, #2712
	mov	x2, x22
	mov	x3, x26
	str	x9, [x8, #16]
	mov	w24, #47472
	str	xzr, [sp, #6824]
	mov	w28, #39560
	str	xzr, [sp, #6816]
	str	x29, [sp, #6808]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	add	x0, sp, #1, lsl #12
	add	x1, sp, #1, lsl #12
	mov	x2, x22
	add	x0, x0, #2560
	add	x1, x1, #2712
	mov	x3, x25
	add	x25, sp, #1, lsl #12
	str	xzr, [sp, #6824]
	str	xzr, [sp, #6816]
	add	x25, x25, #2712
	str	x29, [sp, #6808]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	mov	x8, #-1
	lsl	x8, x8, x27
	mvn	x0, x8
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow
	mov	w8, #55384
	mov	x26, x0
	add	x0, sp, #1, lsl #12
	str	xzr, [x19, x8]
	mov	w8, #63296
	add	x2, sp, #1, lsl #12
	str	xzr, [x19, x8]
	mov	w8, #5672
	add	x3, sp, #1, lsl #12
	movk	w8, #1, lsl #16
	add	x4, sp, #1, lsl #12
	add	x5, sp, #1, lsl #12
	str	xzr, [x19, x8]
	mov	w8, #13584
	add	x6, sp, #1, lsl #12
	movk	w8, #1, lsl #16
	str	xzr, [x19, x28]
	add	x28, x25, #48
	str	xzr, [x19, x8]
	mov	w8, #21496
	add	x0, x0, #2640
	movk	w8, #1, lsl #16
	str	xzr, [x19, x24]
	mov	w24, #14576
	str	xzr, [x19, x8]
	mov	w8, #29408
	add	x1, sp, #2952
	movk	w8, #1, lsl #16
	add	x2, x2, #832
	add	x3, x3, #2536
	str	xzr, [x19, x8]
	mov	w8, #37320
	add	x4, x4, #2560
	movk	w8, #1, lsl #16
	add	x5, x5, #2512
	add	x6, x6, #2712
	str	xzr, [x19, x8]
	mov	w8, #45232
	add	x7, x25, #24
	movk	w8, #1, lsl #16
	add	x29, sp, #1, lsl #12
	str	xzr, [x19]
	str	xzr, [x19, x8]
	mov	w8, #53144
	movk	w24, #2, lsl #16
	movk	w8, #1, lsl #16
	str	xzr, [x19, #7912]
	add	x29, x29, #2640
	str	xzr, [x19, x8]
	mov	w8, #61056
	add	x25, sp, #2952
	movk	w8, #1, lsl #16
	str	xzr, [x19, #15824]
	str	xzr, [x19, x8]
	mov	w8, #3432
	movk	w8, #2, lsl #16
	str	xzr, [x19, #23736]
	str	xzr, [x19, x8]
	mov	w8, #1
	str	xzr, [x19, #31648]
	str	xzr, [sp, #6816]
	str	x8, [sp, #6808]
	str	xzr, [sp, #6824]
	str	x8, [sp, #6832]
	str	xzr, [sp, #6840]
	str	xzr, [sp, #6848]
	str	x8, [sp, #6856]
	str	xzr, [sp, #6864]
	str	xzr, [sp, #6872]
	str	x28, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints
	add	x8, sp, #1, lsl #12
	add	x0, sp, #1, lsl #12
	mov	x3, xzr
	add	x8, x8, #2904
	add	x27, sp, #3336
	mov	w9, #3
	stp	x8, x22, [sp, #32]
	mov	w8, #16
	adrp	x4, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.14
	add	x4, x4, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14
	add	x0, x0, #2608
	add	x2, x19, x24
	add	x7, sp, #96
	mov	x1, x19
	mov	w5, #55
	mov	x6, x20
	add	x24, sp, #1, lsl #12
	stp	x21, x27, [sp, #48]
	stp	x25, x8, [sp, #16]
	add	x24, x24, #2640
	stp	x29, x9, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	ldr	x8, [sp, #6704]
	cbz	x8, .LBB61_23
	ldr	x8, [sp, #6712]
	ldr	x9, [sp, #6720]
	add	x0, sp, #1, lsl #12
	ldr	x10, [sp, #6728]
	add	x2, sp, #1, lsl #12
	add	x3, sp, #1, lsl #12
	str	x8, [sp, #6680]
	ldr	x8, [sp, #6952]
	add	x4, sp, #1, lsl #12
	str	x9, [sp, #6688]
	ldr	x9, [sp, #6960]
	add	x5, sp, #1, lsl #12
	str	x8, [sp, #6832]
	ldr	x8, [sp, #6968]
	add	x6, sp, #1, lsl #12
	str	x10, [sp, #6696]
	ldr	x10, [sp, #6976]
	add	x0, x0, #2640
	str	x8, [sp, #6848]
	ldr	x8, [sp, #6984]
	add	x1, sp, #2952
	str	x9, [sp, #6840]
	ldr	x9, [sp, #6992]
	add	x2, x2, #832
	str	x8, [sp, #6864]
	add	x8, sp, #1, lsl #12
	add	x3, x3, #2536
	add	x8, x8, #2712
	add	x4, x4, #2560
	add	x5, x5, #2512
	add	x6, x6, #2712
	add	x7, x8, #24
	str	x26, [sp, #6808]
	str	xzr, [sp, #6816]
	str	xzr, [sp, #6824]
	str	x10, [sp, #6856]
	str	x9, [sp, #6872]
	str	x28, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus12fingerprints
	add	x8, x27, #24
	add	x9, sp, #1, lsl #12
	add	x0, sp, #1, lsl #12
	stp	x21, x8, [sp, #48]
	mov	w8, #16
	add	x9, x9, #2904
	stp	x9, x22, [sp, #32]
	add	x9, sp, #2952
	adrp	x4, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.15
	add	x4, x4, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15
	str	x8, [sp, #24]
	mov	w8, #3
	stp	x8, x9, [sp, #8]
	mov	w9, #14576
	add	x0, x0, #2608
	movk	w9, #2, lsl #16
	add	x7, sp, #1048
	mov	x1, x19
	add	x2, x19, x9
	mov	w3, #1
	mov	w5, #55
	mov	x6, x20
	str	x24, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	ldr	w8, [sp, #6704]
	tbz	w8, #0, .LBB61_23
	ldr	x8, [sp, #6712]
	ldr	x9, [sp, #6720]
	add	x0, sp, #1, lsl #12
	ldr	x10, [sp, #6728]
	adrp	x4, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.16
	add	x4, x4, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16
	str	x8, [sp, #6880]
	add	x8, sp, #3336
	add	x0, x0, #2712
	add	x8, x8, #48
	str	x9, [sp, #6888]
	mov	w9, #1
	stp	x21, x8, [sp, #48]
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.0
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.0
	stp	x8, x22, [sp, #32]
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.1
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.1
	stp	x8, x9, [sp, #16]
	mov	w8, #14576
	mov	w9, #8
	movk	w8, #2, lsl #16
	add	x7, sp, #2000
	mov	x1, x19
	add	x2, x19, x8
	mov	w3, #2
	mov	w5, #49
	mov	x6, x20
	str	x10, [sp, #6896]
	stp	x9, xzr, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus15accumulate_side
	ldr	w8, [sp, #6808]
	tbz	w8, #0, .LBB61_23
	ldr	x8, [sp, #6816]
	ldr	x9, [sp, #6824]
	mov	x0, x23
	ldr	x10, [sp, #6832]
	mov	x1, x22
	mov	x2, x21
	str	x8, [sp, #6904]
	str	x9, [sp, #6912]
	str	x10, [sp, #6920]
	str	xzr, [x23]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj3f_E6extendB4_
	tbz	w0, #0, .LBB61_23
	add	x8, x19, #35, lsl #12
	ldr	x9, [sp, #6680]
	ldr	x10, [sp, #6688]
	add	x8, x8, #576
	ldr	x11, [sp, #6696]
	mov	w0, #1
	stp	x9, x10, [x8]
	add	x9, x19, #35, lsl #12
	ldr	x10, [sp, #6880]
	str	x11, [x8, #16]
	add	x8, x9, #600
	ldr	x9, [sp, #6888]
	add	x11, x19, #35, lsl #12
	stp	x10, x9, [x8]
	ldr	x10, [sp, #6896]
	ldr	x9, [sp, #6920]
	str	x10, [x8, #16]
	ldr	x10, [sp, #6912]
	add	x8, x11, #624
	stp	x10, x9, [x8, #8]
	ldr	x9, [sp, #6904]
	str	x9, [x8]
	b	.LBB61_24
.LBB61_23:
	mov	w0, wzr
.LBB61_24:
	add	sp, sp, #1, lsl #12
	.cfi_def_cfa_offset 3024
	add	sp, sp, #2928
	.cfi_def_cfa_offset 96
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
.Lfunc_end61:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance, .Lfunc_end61-_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers,@function
_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers:
.Lfunc_begin62:
	.cfi_startproc
	cbz	x1, .LBB62_8
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_remember_state
	mov	x19, x2
	mov	x20, x1
	mov	x21, x0
	b	.LBB62_3
.LBB62_2:
	adds	x20, x8, x20
	b.eq	.LBB62_9
.LBB62_3:
	mov	x0, x21
	tbnz	w20, #0, .LBB62_6
	mov	w1, #2
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step
	tbz	w0, #0, .LBB62_11
	mov	x8, #-2
	b	.LBB62_2
.LBB62_6:
	mov	w1, #1
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step
	cbz	w0, .LBB62_10
	mov	x8, #-1
	b	.LBB62_2
.LBB62_8:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w30
	mov	w0, #1
	ret
.LBB62_9:
	.cfi_restore_state
	.cfi_remember_state
	mov	w0, #1
.LBB62_10:
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.LBB62_11:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end62:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers, .Lfunc_end62-_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products,@function
_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products:
.Lfunc_begin63:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	str	x30, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	.cfi_remember_state
	mov	x19, x0
	add	x0, sp, #24
	mov	x20, x3
	mov	x21, x2
	mov	x22, x1
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp, #24]
	cbz	x8, .LBB63_4
	ldp	x8, x9, [sp, #32]
	add	x0, sp, #24
	ldr	x10, [sp, #48]
	mov	x1, x22
	stp	x8, x9, [sp]
	str	x10, [sp, #16]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	w8, [sp, #24]
	tbz	w8, #0, .LBB63_5
	ldp	x8, x9, [sp, #32]
	mov	x0, x22
	ldp	x11, x12, [sp]
	mov	x1, x21
	ldr	x10, [sp, #48]
	ldr	x13, [sp, #16]
	mov	x2, x20
	stp	x8, x9, [sp, #56]
	str	x10, [sp, #72]
	stp	x11, x12, [x20]
	stp	x13, x11, [x20, #16]
	stp	x12, x13, [x20, #32]
	stp	x8, x9, [x20, #48]
	stp	x10, xzr, [x20, #64]
	bl	_RNvNtCsemcRClSg8DH_9native_vm3gkr10gkr_layers
	mov	x8, xzr
	tbz	w0, #0, .LBB63_4
	ldp	x8, x9, [sp, #56]
	ldr	x10, [sp, #72]
	str	x10, [x19, #24]
	stp	x8, x9, [x19, #8]
	mov	w8, #1
.LBB63_4:
	str	x8, [x19]
	ldp	x20, x19, [sp, #112]
	ldp	x22, x21, [sp, #96]
	ldr	x30, [sp, #80]
	add	sp, sp, #128
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.LBB63_5:
	.cfi_restore_state
	str	xzr, [x19]
	ldp	x20, x19, [sp, #112]
	ldp	x22, x21, [sp, #96]
	ldr	x30, [sp, #80]
	add	sp, sp, #128
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.Lfunc_end63:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products, .Lfunc_end63-_RNvNtCsemcRClSg8DH_9native_vm3gkr25verify_gkr_grand_products
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step,@function
_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step:
.Lfunc_begin64:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #2000
	.cfi_def_cfa_offset 2096
	mov	x21, x0
	ldr	xzr, [sp]
	mov	x19, x1
	add	x0, sp, #1976
	mov	x1, x21
	mov	x20, x2
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	add	x0, sp, #8
	add	x3, sp, #1976
	mov	x1, x20
	mov	w2, #3
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	ldr	x8, [x20, #72]
	mov	w9, #1
	add	x24, x20, #80
	lsl	x23, x9, x19
	mov	w10, #8
	add	x0, sp, #1544
	cmp	x8, #64
	add	x2, sp, #8
	add	x6, sp, #32
	csel	x22, x8, xzr, lo
	csel	x4, x24, x10, lo
	orr	x3, x23, #0x1
	mov	x1, x21
	mov	x5, x22
	mov	x7, x22
	stp	xzr, xzr, [sp, #32]
	add	x25, sp, #1544
	stp	xzr, xzr, [sp, #48]
	stp	xzr, xzr, [sp, #64]
	stp	xzr, xzr, [sp, #80]
	stp	xzr, xzr, [sp, #96]
	stp	xzr, xzr, [sp, #112]
	stp	xzr, xzr, [sp, #128]
	stp	xzr, xzr, [sp, #144]
	stp	xzr, xzr, [sp, #160]
	stp	xzr, xzr, [sp, #176]
	stp	xzr, xzr, [sp, #208]
	stp	xzr, xzr, [sp, #192]
	stp	xzr, xzr, [sp, #224]
	stp	xzr, xzr, [sp, #256]
	stp	xzr, xzr, [sp, #240]
	stp	xzr, xzr, [sp, #272]
	stp	xzr, xzr, [sp, #288]
	stp	xzr, xzr, [sp, #304]
	stp	xzr, xzr, [sp, #320]
	stp	xzr, xzr, [sp, #352]
	stp	xzr, xzr, [sp, #336]
	stp	xzr, xzr, [sp, #368]
	stp	xzr, xzr, [sp, #400]
	stp	xzr, xzr, [sp, #384]
	stp	xzr, xzr, [sp, #416]
	stp	xzr, xzr, [sp, #448]
	stp	xzr, xzr, [sp, #432]
	stp	xzr, xzr, [sp, #464]
	stp	xzr, xzr, [sp, #496]
	stp	xzr, xzr, [sp, #480]
	str	xzr, [sp, #520]
	str	xzr, [sp, #512]
	str	xzr, [sp, #552]
	str	xzr, [sp, #544]
	str	xzr, [sp, #528]
	str	xzr, [sp, #536]
	str	xzr, [sp, #576]
	str	xzr, [sp, #568]
	str	xzr, [sp, #560]
	str	xzr, [sp, #600]
	str	xzr, [sp, #592]
	str	xzr, [sp, #584]
	str	xzr, [sp, #624]
	str	xzr, [sp, #616]
	str	xzr, [sp, #608]
	str	xzr, [sp, #648]
	str	xzr, [sp, #640]
	str	xzr, [sp, #632]
	str	xzr, [sp, #672]
	str	xzr, [sp, #664]
	str	xzr, [sp, #656]
	str	xzr, [sp, #696]
	str	xzr, [sp, #688]
	str	xzr, [sp, #680]
	str	xzr, [sp, #720]
	str	xzr, [sp, #712]
	str	xzr, [sp, #704]
	str	xzr, [sp, #744]
	str	xzr, [sp, #736]
	str	xzr, [sp, #728]
	str	xzr, [sp, #768]
	str	xzr, [sp, #760]
	str	xzr, [sp, #752]
	str	xzr, [sp, #792]
	str	xzr, [sp, #784]
	str	xzr, [sp, #776]
	str	xzr, [sp, #816]
	str	xzr, [sp, #808]
	str	xzr, [sp, #800]
	str	xzr, [sp, #840]
	str	xzr, [sp, #832]
	str	xzr, [sp, #824]
	str	xzr, [sp, #864]
	str	xzr, [sp, #856]
	str	xzr, [sp, #848]
	str	xzr, [sp, #888]
	str	xzr, [sp, #880]
	str	xzr, [sp, #872]
	str	xzr, [sp, #912]
	str	xzr, [sp, #904]
	str	xzr, [sp, #896]
	str	xzr, [sp, #936]
	str	xzr, [sp, #928]
	str	xzr, [sp, #920]
	str	xzr, [sp, #960]
	str	xzr, [sp, #952]
	str	xzr, [sp, #944]
	str	xzr, [sp, #984]
	str	xzr, [sp, #976]
	str	xzr, [sp, #968]
	str	xzr, [sp, #1008]
	str	xzr, [sp, #1000]
	str	xzr, [sp, #992]
	str	xzr, [sp, #1032]
	str	xzr, [sp, #1024]
	str	xzr, [sp, #1016]
	str	xzr, [sp, #1056]
	str	xzr, [sp, #1048]
	str	xzr, [sp, #1040]
	str	xzr, [sp, #1080]
	str	xzr, [sp, #1072]
	str	xzr, [sp, #1064]
	str	xzr, [sp, #1104]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1088]
	str	xzr, [sp, #1128]
	str	xzr, [sp, #1120]
	str	xzr, [sp, #1112]
	str	xzr, [sp, #1152]
	str	xzr, [sp, #1144]
	str	xzr, [sp, #1136]
	str	xzr, [sp, #1176]
	str	xzr, [sp, #1168]
	str	xzr, [sp, #1160]
	str	xzr, [sp, #1200]
	str	xzr, [sp, #1192]
	str	xzr, [sp, #1184]
	str	xzr, [sp, #1224]
	str	xzr, [sp, #1216]
	str	xzr, [sp, #1208]
	str	xzr, [sp, #1248]
	str	xzr, [sp, #1240]
	str	xzr, [sp, #1232]
	str	xzr, [sp, #1272]
	str	xzr, [sp, #1264]
	str	xzr, [sp, #1256]
	str	xzr, [sp, #1296]
	str	xzr, [sp, #1288]
	str	xzr, [sp, #1280]
	str	xzr, [sp, #1320]
	str	xzr, [sp, #1312]
	str	xzr, [sp, #1304]
	str	xzr, [sp, #1344]
	str	xzr, [sp, #1336]
	str	xzr, [sp, #1328]
	str	xzr, [sp, #1368]
	str	xzr, [sp, #1360]
	str	xzr, [sp, #1352]
	str	xzr, [sp, #1392]
	str	xzr, [sp, #1384]
	str	xzr, [sp, #1376]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1400]
	str	xzr, [sp, #1440]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1448]
	str	xzr, [sp, #1488]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1512]
	str	xzr, [sp, #1504]
	str	xzr, [sp, #1496]
	str	xzr, [sp, #1536]
	str	xzr, [sp, #1528]
	str	xzr, [sp, #1520]
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvNtB8_3gkr8gkr_step0EB8_
	ldr	x8, [sp, #1544]
	cbz	x8, .LBB64_14
	ldr	x28, [sp, #1552]
	ldr	x27, [sp, #1560]
	add	x0, sp, #1544
	ldr	x26, [sp, #1568]
	mov	w1, wzr
	mov	w2, #288
	bl	memset
	add	x1, sp, #1544
	mov	x0, x21
	mov	x2, x23
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	tbz	w0, #0, .LBB64_14
	add	x1, x25, #96
	mov	x0, x21
	mov	x2, x23
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	cbz	w0, .LBB64_14
	add	x1, x25, #192
	mov	x0, x21
	mov	x2, x23
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	cbz	w0, .LBB64_14
	add	x0, sp, #1904
	add	x1, sp, #1544
	mov	x2, x23
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	ldr	x8, [sp, #1904]
	ldr	x9, [sp, #1912]
	add	x0, sp, #1904
	ldr	x10, [sp, #1920]
	add	x1, x25, #96
	mov	x2, x23
	str	x8, [sp, #1832]
	str	x9, [sp, #1840]
	str	x10, [sp, #1848]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	ldr	x8, [sp, #1904]
	ldr	x9, [sp, #1912]
	add	x0, sp, #1904
	ldr	x10, [sp, #1920]
	add	x1, x25, #192
	mov	x2, x23
	str	x8, [sp, #1856]
	str	x9, [sp, #1864]
	str	x10, [sp, #1872]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	ldr	x8, [sp, #1904]
	ldr	x9, [sp, #1912]
	add	x0, sp, #1904
	ldr	x10, [sp, #1920]
	add	x1, sp, #1832
	add	x3, sp, #1976
	mov	w2, #3
	str	x8, [sp, #1880]
	str	x9, [sp, #1888]
	str	x10, [sp, #1896]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	ldr	x8, [sp, #1904]
	cmp	x28, x8
	b.ne	.LBB64_14
	ldr	x8, [sp, #1912]
	cmp	x27, x8
	b.ne	.LBB64_14
	ldr	x8, [sp, #1920]
	cmp	x26, x8
	b.ne	.LBB64_14
	add	x1, sp, #1904
	mov	x0, x21
	mov	x2, x19
	str	xzr, [sp, #1944]
	str	xzr, [sp, #1936]
	str	xzr, [sp, #1928]
	str	xzr, [sp, #1920]
	str	xzr, [sp, #1912]
	str	xzr, [sp, #1904]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x0, sp, #1952
	add	x2, sp, #1544
	add	x4, sp, #1904
	mov	x1, x23
	mov	x3, x23
	mov	x5, x19
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	ldr	x8, [sp, #1952]
	ldr	x9, [sp, #1960]
	add	x0, sp, #1952
	ldr	x10, [sp, #1968]
	add	x2, x25, #96
	add	x4, sp, #1904
	mov	x1, x23
	mov	x3, x23
	mov	x5, x19
	stp	x8, x9, [x20]
	str	x10, [x20, #16]
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	ldr	x8, [sp, #1952]
	ldr	x9, [sp, #1960]
	add	x0, sp, #1952
	ldr	x10, [sp, #1968]
	add	x2, x25, #192
	add	x4, sp, #1904
	mov	x1, x23
	mov	x3, x23
	mov	x5, x19
	stp	x8, x9, [x20, #24]
	str	x10, [x20, #40]
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	ldr	x9, [sp, #1952]
	ldr	x10, [sp, #1960]
	add	x8, x22, x19
	ldr	x11, [sp, #1968]
	cmp	x8, #64
	stp	x9, x10, [x20, #48]
	str	x11, [x20, #64]
	b.hs	.LBB64_14
	ldr	x9, [sp, #1904]
	str	x8, [x20, #72]
	cmp	x19, #1
	ldr	x8, [sp, #1912]
	ldr	x10, [sp, #1920]
	stp	x9, x8, [x24]
	str	x10, [x24, #16]
	b.eq	.LBB64_10
	ldr	x8, [sp, #1928]
	ldr	x9, [sp, #1936]
	ldr	x10, [sp, #1944]
	stp	x8, x9, [x20, #104]
	str	x10, [x20, #120]
.LBB64_10:
	cbz	x22, .LBB64_13
	mov	w8, #24
	add	x9, sp, #32
	madd	x8, x19, x8, x24
.LBB64_12:
	ldp	x10, x11, [x9]
	subs	x22, x22, #1
	ldr	x12, [x9, #16]
	add	x9, x9, #24
	stp	x10, x11, [x8]
	str	x12, [x8, #16]
	add	x8, x8, #24
	b.ne	.LBB64_12
.LBB64_13:
	mov	w0, #1
	b	.LBB64_15
.LBB64_14:
	mov	w0, wzr
.LBB64_15:
	add	sp, sp, #2000
	.cfi_def_cfa_offset 96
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
.Lfunc_end64:
	.size	_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step, .Lfunc_end64-_RNvNtCsemcRClSg8DH_9native_vm3gkr8gkr_step
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level:
.Lfunc_begin65:
	.cfi_startproc
	sub	sp, sp, #112
	.cfi_def_cfa_offset 112
	stp	x30, x25, [sp, #48]
	stp	x24, x23, [sp, #64]
	stp	x22, x21, [sp, #80]
	stp	x20, x19, [sp, #96]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	ldr	x21, [x0, #752]
	cmp	x21, #4
	b.hi	.LBB65_2
	mov	w8, #2576
	ldp	x9, x10, [x1]
	madd	x8, x21, x8, x0
	ldr	x11, [x1, #16]
	mov	x25, x0
	ldp	x22, x23, [x0]
	mov	x19, x3
	mov	x20, x1
	str	x9, [x8, #760]
	ldp	x24, x9, [x0, #16]
	str	x10, [x8, #768]
	add	x10, x21, #1
	str	x10, [x0, #752]
	add	x0, sp, #24
	str	x11, [x8, #776]
	str	x9, [x8, #784]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #24]
	add	x0, sp, #24
	ldr	x10, [sp, #40]
	mov	x1, x20
	eor	x22, x8, x22
	eor	x23, x9, x23
	eor	x24, x10, x24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	mov	x0, sp
	add	x1, sp, #24
	mov	x2, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	ldr	x10, [sp, #16]
	eor	x8, x22, x8
	eor	x9, x23, x9
	stp	x8, x9, [x25]
	eor	x8, x24, x10
	str	x8, [x25, #16]
.LBB65_2:
	cmp	x21, #5
	ldp	x20, x19, [sp, #96]
	ldp	x22, x21, [sp, #80]
	cset	w0, lo
	ldp	x24, x23, [sp, #64]
	ldp	x30, x25, [sp, #48]
	add	sp, sp, #112
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	ret
.Lfunc_end65:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level, .Lfunc_end65-_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval:
.Lfunc_begin66:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	str	x30, [sp, #128]
	stp	x24, x23, [sp, #144]
	stp	x22, x21, [sp, #160]
	stp	x20, x19, [sp, #176]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -64
	ldr	x8, [x1, #32]
	mov	x21, x3
	mov	x22, x2
	add	x9, x1, #40
	mov	w24, #8
	mov	x20, x1
	cmp	x8, #31
	mov	x19, x0
	mov	x0, sp
	csel	x23, x8, xzr, lo
	csel	x1, x9, x24, lo
	mov	x3, x22
	mov	x2, x23
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	ldr	x8, [x20, #760]
	add	x9, x20, #768
	add	x0, sp, #24
	mov	x1, x23
	mov	x4, x20
	mov	x5, x22
	cmp	x8, #227
	mov	x6, x21
	csel	x2, x9, x24, lo
	csel	x3, x8, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight
	ldr	x8, [sp, #24]
	cbz	x8, .LBB66_2
	ldp	x8, x9, [sp, #32]
	add	x0, sp, #80
	ldr	x10, [sp, #48]
	mov	x2, sp
	mov	x1, x20
	stp	x8, x9, [sp, #56]
	str	x10, [sp, #72]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	add	x0, sp, #24
	mov	x1, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	add	x0, sp, #104
	add	x1, sp, #24
	add	x2, sp, #56
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x11, [sp, #104]
	ldr	x12, [sp, #96]
	ldp	x9, x10, [sp, #80]
	ldr	x13, [sp, #120]
	eor	x8, x8, x9
	eor	x9, x11, x10
	eor	x10, x13, x12
	stp	x8, x9, [x19, #8]
	mov	w8, #1
	str	x10, [x19, #24]
.LBB66_2:
	str	x8, [x19]
	ldp	x20, x19, [sp, #176]
	ldp	x22, x21, [sp, #160]
	ldr	x30, [sp, #128]
	ldp	x24, x23, [sp, #144]
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.Lfunc_end66:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval, .Lfunc_end66-_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10next_level,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level:
.Lfunc_begin67:
	.cfi_startproc
	sub	sp, sp, #272
	.cfi_def_cfa_offset 272
	stp	x29, x30, [sp, #192]
	stp	x26, x25, [sp, #208]
	stp	x24, x23, [sp, #224]
	stp	x22, x21, [sp, #240]
	stp	x20, x19, [sp, #256]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	mov	w8, #3
	mov	x25, x2
	mov	x23, x3
	lsl	x2, x8, x4
	subs	x8, x7, x4
	mov	x19, x1
	csel	x8, xzr, x8, lo
	mov	x24, x7
	mov	x21, x6
	add	x1, x8, x5
	mov	x3, x2
	mov	x22, x0
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment
	cbz	w0, .LBB67_11
	ldr	x20, [sp, #272]
	ldr	x8, [x20, #752]
	cmp	x8, #4
	b.hi	.LBB67_10
	cmp	x24, #30
	b.hi	.LBB67_10
	mov	w9, #2576
	mov	x0, x22
	mov	x2, x24
	madd	x8, x8, x9, x20
	add	x26, x8, #760
	add	x1, x26, #40
	str	x24, [x26, #32]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x0, sp, #96
	mov	x1, x22
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp, #96]
	cbz	x8, .LBB67_10
	ldp	x8, x9, [sp, #104]
	mov	x0, x22
	ldr	x10, [sp, #120]
	stp	x8, x9, [sp]
	str	x10, [sp, #16]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind
	tbz	w0, #0, .LBB67_10
	add	x1, x24, x25
	add	x3, x26, #760
	mov	x0, x22
	mov	x2, x23
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries
	cbz	w0, .LBB67_11
	add	x0, sp, #24
	mov	x1, x22
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	ldr	x8, [x26, #760]
	add	x9, x26, #768
	mov	w10, #8
	add	x0, sp, #96
	mov	x1, x22
	mov	x2, x19
	cmp	x8, #227
	csel	x23, x8, xzr, lo
	csel	x24, x9, x10, lo
	mov	w8, #15456
	add	x5, x20, x8
	mov	x3, x24
	mov	x4, x23
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings
	ldr	x8, [sp, #96]
	cbz	x8, .LBB67_10
	add	x0, sp, #48
	add	x1, sp, #96
	mov	w2, #48
	bl	memcpy
	ldr	x8, [x20, #24]
	cmp	x8, #31
	csel	x9, x8, xzr, lo
	subs	x5, x9, x21
	b.lo	.LBB67_10
	add	x9, x20, #32
	cmp	x8, #31
	mov	w8, #8
	csel	x8, x9, x8, lo
	mov	w9, #24
	add	x3, sp, #48
	madd	x4, x21, x9, x8
	mov	w8, #1
	add	x9, sp, #168
	str	x8, [sp, #168]
	add	x8, sp, #144
	add	x6, sp, #96
	stp	x8, x9, [sp, #96]
	add	x8, sp, #24
	mov	x0, x19
	mov	x1, x24
	mov	x2, x23
	stp	xzr, xzr, [sp, #152]
	str	xzr, [sp, #144]
	stp	xzr, xzr, [sp, #176]
	str	x8, [sp, #112]
	bl	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_10next_level0EB4_
	cbz	w0, .LBB67_10
	add	x1, sp, #24
	mov	x2, sp
	add	x3, sp, #144
	mov	x0, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10glue_level
	b	.LBB67_11
.LBB67_10:
	mov	w0, wzr
.LBB67_11:
	ldp	x20, x19, [sp, #256]
	ldp	x22, x21, [sp, #240]
	ldp	x24, x23, [sp, #224]
	ldp	x26, x25, [sp, #208]
	ldp	x29, x30, [sp, #192]
	add	sp, sp, #272
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end67:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level, .Lfunc_end67-_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval:
.Lfunc_begin68:
	.cfi_startproc
	sub	sp, sp, #432
	.cfi_def_cfa_offset 432
	stp	x29, x30, [sp, #336]
	stp	x28, x27, [sp, #352]
	stp	x26, x25, [sp, #368]
	stp	x24, x23, [sp, #384]
	stp	x22, x21, [sp, #400]
	stp	x20, x19, [sp, #416]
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
	add	x8, sp, #80
	mov	x21, x2
	mov	x20, x1
	mov	x19, x0
	add	x0, x8, #8
	mov	w1, wzr
	mov	w2, #248
	mov	x23, x4
	mov	x22, x3
	bl	memset
	cmp	x21, #32
	b.hi	.LBB68_7
	mov	w8, #1
	str	x8, [sp, #80]
	cbz	x23, .LBB68_8
	cmp	x21, #2
	b.lo	.LBB68_8
	ldr	x1, [x22]
	mov	w0, #1
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	cmp	x23, #1
	str	x0, [sp, #88]
	b.eq	.LBB68_5
	cmp	x21, #2
	b.ne	.LBB68_15
.LBB68_5:
	mov	w8, #2
.LBB68_6:
	cmp	x8, x21
	csel	x26, x8, x21, lo
	b	.LBB68_10
.LBB68_7:
	mov	x8, xzr
	b	.LBB68_14
.LBB68_8:
	cbz	x21, .LBB68_12
	mov	w26, #1
.LBB68_10:
	mov	x24, xzr
	mov	x27, xzr
	mov	x25, xzr
	add	x28, x20, #16
	add	x29, sp, #80
.LBB68_11:
	ldr	x20, [x29], #8
	ldp	x1, x21, [x28, #-16]
	ldr	x22, [x28], #24
	mov	x0, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x23, x0
	mov	x0, x20
	mov	x1, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x21, x0
	mov	x0, x20
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	eor	x24, x23, x24
	subs	x26, x26, #1
	eor	x27, x21, x27
	eor	x25, x0, x25
	b.ne	.LBB68_11
	b	.LBB68_13
.LBB68_12:
	mov	x24, xzr
	mov	x27, xzr
	mov	x25, xzr
.LBB68_13:
	mov	w8, #1
	stp	x24, x27, [x19, #8]
	str	x25, [x19, #24]
.LBB68_14:
	str	x8, [x19]
	ldp	x20, x19, [sp, #416]
	ldp	x22, x21, [sp, #400]
	ldp	x24, x23, [sp, #384]
	ldp	x26, x25, [sp, #368]
	ldp	x28, x27, [sp, #352]
	ldp	x29, x30, [sp, #336]
	add	sp, sp, #432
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
.LBB68_15:
	.cfi_restore_state
	ldr	x26, [x22, #8]
	mov	x24, x0
	mov	w0, #1
	mov	x1, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x25, x0
	str	x0, [sp, #96]
	mov	x0, x24
	mov	x1, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	cmp	x23, #2
	str	x0, [sp, #104]
	b.eq	.LBB68_21
	cmp	x21, #5
	b.lo	.LBB68_21
	ldr	x27, [x22, #16]
	mov	x26, x0
	mov	w0, #1
	mov	x1, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #72]
	mov	x1, x27
	str	x0, [sp, #112]
	mov	x0, x24
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x28, x0
	str	x0, [sp, #120]
	mov	x0, x25
	mov	x1, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x29, x0
	str	x0, [sp, #128]
	mov	x0, x26
	mov	x1, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	cmp	x23, #3
	str	x0, [sp, #136]
	b.eq	.LBB68_22
	cmp	x21, #9
	b.lo	.LBB68_22
	ldr	x27, [x22, #24]
	str	x0, [sp, #64]
	mov	w0, #1
	mov	x1, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #56]
	mov	x1, x27
	str	x0, [sp, #144]
	mov	x0, x24
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #48]
	mov	x1, x27
	str	x0, [sp, #152]
	mov	x0, x25
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #40]
	mov	x1, x27
	str	x0, [sp, #160]
	mov	x0, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #32]
	mov	x1, x27
	str	x0, [sp, #168]
	ldr	x0, [sp, #72]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #24]
	mov	x1, x27
	str	x0, [sp, #176]
	mov	x0, x28
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #16]
	mov	x1, x27
	str	x0, [sp, #184]
	mov	x0, x29
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #8]
	mov	x1, x27
	str	x0, [sp, #192]
	ldr	x0, [sp, #64]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	cmp	x21, #16
	str	x0, [sp, #200]
	ccmp	x23, #4, #4, hi
	b.eq	.LBB68_23
	ldr	x22, [x22, #32]
	mov	x23, x0
	mov	w0, #1
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #208]
	mov	x0, x24
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #216]
	mov	x0, x25
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #224]
	mov	x0, x26
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #232]
	ldr	x0, [sp, #72]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #240]
	mov	x0, x28
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #248]
	mov	x0, x29
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #256]
	ldr	x0, [sp, #64]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #264]
	ldr	x0, [sp, #56]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #272]
	ldr	x0, [sp, #48]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #280]
	ldr	x0, [sp, #40]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #288]
	ldr	x0, [sp, #32]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #296]
	ldr	x0, [sp, #24]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #304]
	ldr	x0, [sp, #16]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #312]
	ldr	x0, [sp, #8]
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [sp, #320]
	mov	x0, x23
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w8, #32
	str	x0, [sp, #328]
	b	.LBB68_6
.LBB68_21:
	mov	w8, #4
	b	.LBB68_6
.LBB68_22:
	mov	w8, #8
	b	.LBB68_6
.LBB68_23:
	mov	w8, #16
	b	.LBB68_6
.Lfunc_end68:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval, .Lfunc_end68-_RNvNtCsemcRClSg8DH_9native_vm4whir10novel_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits:
.Lfunc_begin69:
	.cfi_startproc
	cbz	x1, .LBB69_3
	cmp	x1, #64
	b.ne	.LBB69_4
	ldr	x8, [x0, #8]
	mov	x9, #-1
	cmp	x2, #63
	lsl	x10, x9, x2
	csinv	x9, x9, x10, hi
	and	x0, x8, x9
	ret
.LBB69_3:
	ldr	x8, [x0]
	mov	x9, #-1
	cmp	x2, #63
	lsl	x10, x9, x2
	csinv	x9, x9, x10, hi
	and	x0, x8, x9
	ret
.LBB69_4:
	sub	x8, x1, #1
	cmp	x8, #63
	b.hs	.LBB69_6
	ldp	x9, x8, [x0]
	mvn	w10, w1
	lsl	x8, x8, #1
	lsr	x9, x9, x1
	lsl	x8, x8, x10
	b	.LBB69_8
.LBB69_6:
	sub	x8, x1, #65
	cmp	x8, #63
	b.hs	.LBB69_9
	ldp	x9, x8, [x0, #8]
	sub	w10, w1, #64
	mvn	w11, w10
	lsl	x8, x8, #1
	lsr	x9, x9, x10
	lsl	x8, x8, x11
.LBB69_8:
	orr	x8, x8, x9
	mov	x9, #-1
	cmp	x2, #63
	lsl	x10, x9, x2
	csinv	x9, x9, x10, hi
	and	x0, x8, x9
	ret
.LBB69_9:
	and	x8, x1, #0xffffffffffffffc0
	cmp	x8, #128
	b.ne	.LBB69_11
	ldr	x8, [x0, #16]
	lsr	x8, x8, x1
	mov	x9, #-1
	cmp	x2, #63
	lsl	x10, x9, x2
	csinv	x9, x9, x10, hi
	and	x0, x8, x9
	ret
.LBB69_11:
	mov	x9, #-1
	cmp	x2, #63
	lsl	x10, x9, x2
	csinv	x9, x9, x10, hi
	and	x0, xzr, x9
	ret
.Lfunc_end69:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits, .Lfunc_end69-_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir11final_level,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level:
.Lfunc_begin70:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #2160
	.cfi_def_cfa_offset 2256
	ldr	xzr, [sp]
	mov	x27, x2
	mov	x23, x1
	mov	x24, x0
	add	x0, sp, #32
	mov	w1, wzr
	mov	w2, #768
	mov	x21, x7
	mov	x22, x6
	mov	x19, x5
	mov	x25, x4
	mov	x26, x3
	bl	memset
	cmp	x19, #63
	b.hi	.LBB70_25
	cmp	x19, #5
	b.hi	.LBB70_25
	mov	w8, #1
	add	x1, sp, #32
	mov	x0, x24
	lsl	x20, x8, x19
	mov	x2, x20
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	cbz	w0, .LBB70_26
	mov	x0, x24
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState5grind
	cbz	w0, .LBB70_26
	ldr	x29, [sp, #2256]
	mov	w8, #13640
	add	x1, x19, x27
	mov	x0, x24
	mov	x2, x26
	add	x3, x29, x8
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries
	cbz	w0, .LBB70_26
	ldr	x8, [x29, #13640]
	mov	w9, #13648
	mov	w10, #8
	add	x9, x29, x9
	add	x0, sp, #1352
	mov	x1, x24
	cmp	x8, #227
	mov	x2, x23
	csel	x26, x8, xzr, lo
	csel	x27, x9, x10, lo
	mov	w8, #15456
	add	x5, x29, x8
	mov	x3, x27
	mov	x4, x26
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState14query_openings
	ldr	x8, [sp, #1352]
	cbz	x8, .LBB70_25
	add	x0, sp, #800
	add	x1, sp, #1352
	mov	w2, #48
	bl	memcpy
	ldr	x8, [x29, #24]
	add	x10, x29, #32
	mov	w9, #8
	cmp	x8, #31
	csel	x8, x8, xzr, lo
	csel	x28, x10, x9, lo
	subs	x8, x8, x25
	b.lo	.LBB70_25
	str	x8, [sp, #24]
	add	x8, x29, #32
	add	x0, sp, #1352
	mov	x1, x19
	str	x8, [sp, #16]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table
	ldr	x8, [sp, #1352]
	cbz	x8, .LBB70_25
	mov	w8, #24
	add	x0, sp, #848
	mov	w2, #504
	madd	x25, x25, x8, x28
	add	x8, sp, #1352
	add	x28, sp, #848
	add	x1, x8, #8
	bl	memcpy
	ldr	x5, [sp, #24]
	add	x8, sp, #32
	add	x3, sp, #800
	add	x6, sp, #1352
	mov	x0, x23
	mov	x1, x27
	mov	x2, x26
	mov	x4, x25
	str	x28, [sp, #1352]
	str	x8, [sp, #1360]
	str	x20, [sp, #1368]
	bl	_RINvNtCsemcRClSg8DH_9native_vm4whir8each_rowNCNvB2_11final_level0EB4_
	tbz	w0, #0, .LBB70_25
	ldr	x8, [x29, #24]
	add	x26, x8, x19
	cmp	x26, #30
	b.hi	.LBB70_25
	ldp	x9, x10, [x29]
	cmp	x26, x8
	ldr	x11, [x29, #16]
	str	x26, [x29, #24]
	str	x9, [sp, #2104]
	str	x10, [sp, #2112]
	str	x11, [sp, #2120]
	b.lo	.LBB70_25
	mov	w9, #24
	add	x10, x29, #32
	add	x0, sp, #1352
	madd	x23, x8, x9, x10
	add	x2, sp, #2104
	mov	x1, x24
	mov	w3, #3
	mov	x5, x19
	add	x24, sp, #1352
	mov	x4, x23
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	ldr	w8, [sp, #1352]
	tbz	w8, #0, .LBB70_25
	add	x24, x24, #8
	ldr	x28, [sp, #1360]
	ldr	x27, [sp, #1368]
	ldr	x25, [sp, #1376]
	mov	x0, x24
	mov	w1, wzr
	mov	w2, #720
	bl	memset
	subs	x2, x26, x22
	b.lo	.LBB70_25
	mov	w8, #24
	add	x9, x29, #32
	add	x0, sp, #1352
	madd	x1, x22, x8, x9
	str	xzr, [sp, #1352]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	cbz	w0, .LBB70_25
	add	x0, sp, #1352
	add	x1, x29, #32
	mov	x2, x22
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	cbz	w0, .LBB70_25
	ldr	x8, [sp, #1352]
	mov	w9, #8
	add	x0, sp, #2104
	mov	x1, x21
	str	x25, [sp, #24]
	cmp	x8, #31
	csel	x3, x8, xzr, lo
	csel	x2, x24, x9, lo
	bl	_RNvMNtCsemcRClSg8DH_9native_vm4whirNtB2_6BasisW4eval
	ldr	x8, [sp, #2104]
	cbz	x8, .LBB70_25
	ldr	x8, [x29, #752]
	mov	w9, #2576
	ldr	x10, [sp, #2120]
	ldr	x22, [sp, #2112]
	mov	w11, #8
	mul	x9, x8, x9
	str	x10, [sp, #2088]
	ldr	x10, [sp, #2128]
	cmp	x8, #6
	add	x8, x29, #760
	str	x22, [sp, #2080]
	csel	x21, x8, x11, lo
	str	x10, [sp, #2096]
	csel	x24, x9, xzr, lo
	cbz	x24, .LBB70_22
	ldr	x29, [sp, #2088]
	ldr	x25, [sp, #2096]
.LBB70_18:
	ldr	x8, [x21, #24]
	subs	x3, x26, x8
	b.lo	.LBB70_25
	mov	w10, #24
	ldr	x9, [sp, #16]
	add	x0, sp, #2104
	madd	x2, x8, x10, x9
	mov	x1, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10glued_eval
	ldr	x8, [sp, #2104]
	cbz	x8, .LBB70_25
	ldr	x8, [sp, #2112]
	ldr	x9, [sp, #2120]
	add	x21, x21, #2576
	ldr	x10, [sp, #2128]
	subs	x24, x24, #2576
	eor	x22, x8, x22
	eor	x29, x9, x29
	eor	x25, x10, x25
	b.ne	.LBB70_18
	str	x29, [sp, #2088]
	str	x25, [sp, #2096]
.LBB70_22:
	add	x0, sp, #2104
	add	x2, sp, #32
	mov	x1, x20
	mov	x3, x20
	mov	x4, x23
	mov	x5, x19
	str	x22, [sp, #2080]
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	add	x0, sp, #2136
	add	x1, sp, #2080
	add	x2, sp, #2104
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #2136]
	mov	w0, wzr
	cmp	x8, x28
	b.ne	.LBB70_26
	ldr	x8, [sp, #2144]
	cmp	x8, x27
	b.ne	.LBB70_26
	ldr	x8, [sp, #2152]
	ldr	x9, [sp, #24]
	cmp	x8, x9
	cset	w0, eq
	b	.LBB70_26
.LBB70_25:
	mov	w0, wzr
.LBB70_26:
	add	sp, sp, #2160
	.cfi_def_cfa_offset 96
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
.Lfunc_end70:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level, .Lfunc_end70-_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds:
.Lfunc_begin71:
	.cfi_startproc
	ldr	x8, [x2, #24]
	add	x9, x8, x1
	cmp	x9, #30
	b.hi	.LBB71_2
	cmp	x9, x8
	str	x9, [x2, #24]
	b.hs	.LBB71_3
.LBB71_2:
	mov	w0, wzr
	ret
.LBB71_3:
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	stp	x30, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	.cfi_remember_state
	mov	w9, #24
	add	x10, x2, #32
	mov	x5, x1
	madd	x4, x8, x9, x10
	ldp	x8, x9, [x2]
	ldr	x10, [x2, #16]
	mov	x1, x0
	mov	x19, x2
	mov	x0, sp
	add	x2, sp, #32
	mov	w3, #3
	stp	x8, x9, [sp, #32]
	str	x10, [sp, #48]
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	ldr	x8, [sp]
	cbz	x8, .LBB71_5
	ldp	x8, x9, [sp, #8]
	mov	w0, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [sp, #56]
	str	x10, [sp, #72]
	stp	x8, x9, [x19]
	str	x10, [x19, #16]
	ldp	x30, x19, [sp, #80]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.LBB71_5:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x30, x19, [sp, #80]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end71:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds, .Lfunc_end71-_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels:
.Lfunc_begin72:
	.cfi_startproc
	sub	sp, sp, #112
	.cfi_def_cfa_offset 112
	str	x30, [sp, #16]
	stp	x28, x27, [sp, #32]
	stp	x26, x25, [sp, #48]
	stp	x24, x23, [sp, #64]
	stp	x22, x21, [sp, #80]
	stp	x20, x19, [sp, #96]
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
	subs	x8, x5, #1
	csel	x24, xzr, x8, lo
	cbz	x5, .LBB72_29
	mov	x28, x4
	mov	x25, x1
	mov	x22, x2
	ldr	x1, [x28], #24
	ldr	x26, [x6, #24]
	mov	x2, x6
	mov	x19, x6
	mov	x27, x5
	mov	x23, x4
	mov	x21, x3
	mov	x20, x0
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	cbz	w0, .LBB72_29
	ldr	x8, [x19, #24]
	cmp	x27, #1
	sub	x7, x25, x8
	b.ne	.LBB72_4
.LBB72_3:
	ldp	x2, x3, [x23, #8]
	mov	x0, x20
	mov	x1, x24
	mov	x4, x26
	mov	x5, x7
	mov	x6, x22
	mov	x7, x21
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11final_level
	b	.LBB72_30
.LBB72_4:
	ldp	x2, x3, [x23, #8]
	mov	x0, x20
	ldp	x4, x5, [x23, #24]
	mov	x1, xzr
	mov	x6, x26
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	cbz	w0, .LBB72_29
	ldr	x1, [x23, #24]
	ldr	x26, [x19, #24]
	mov	x0, x20
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	cbz	w0, .LBB72_29
	ldr	x8, [x19, #24]
	cmp	x24, #1
	sub	x7, x25, x8
	b.ne	.LBB72_8
	mov	x23, x28
	b	.LBB72_3
.LBB72_8:
	ldp	x2, x3, [x23, #32]
	mov	x0, x20
	ldp	x4, x5, [x23, #48]
	mov	w1, #1
	mov	x6, x26
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	cmp	x27, #2
	b.eq	.LBB72_29
	cbz	w0, .LBB72_29
	ldr	x1, [x23, #48]
	ldr	x26, [x19, #24]
	mov	x0, x20
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	cbz	w0, .LBB72_29
	ldr	x8, [x19, #24]
	cmp	x24, #2
	sub	x7, x25, x8
	b.ne	.LBB72_13
	add	x23, x23, #48
	b	.LBB72_3
.LBB72_13:
	ldp	x2, x3, [x23, #56]
	mov	x0, x20
	ldp	x4, x5, [x23, #72]
	mov	w1, #2
	mov	x6, x26
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	cmp	x27, #3
	b.eq	.LBB72_29
	cbz	w0, .LBB72_29
	ldr	x1, [x23, #72]
	ldr	x26, [x19, #24]
	mov	x0, x20
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	cbz	w0, .LBB72_29
	ldr	x8, [x19, #24]
	cmp	x24, #3
	sub	x7, x25, x8
	b.ne	.LBB72_18
	add	x23, x23, #72
	b	.LBB72_3
.LBB72_18:
	ldp	x2, x3, [x23, #80]
	mov	x0, x20
	ldp	x4, x5, [x23, #96]
	mov	w1, #3
	mov	x6, x26
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	cmp	x27, #4
	b.eq	.LBB72_29
	cbz	w0, .LBB72_29
	ldr	x1, [x23, #96]
	ldr	x26, [x19, #24]
	mov	x0, x20
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	cbz	w0, .LBB72_29
	ldr	x8, [x19, #24]
	cmp	x24, #4
	sub	x7, x25, x8
	b.ne	.LBB72_23
	add	x23, x23, #96
	b	.LBB72_3
.LBB72_23:
	ldp	x2, x3, [x23, #104]
	mov	x0, x20
	ldp	x4, x5, [x23, #120]
	mov	w1, #4
	mov	x6, x26
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
	cmp	x27, #5
	b.eq	.LBB72_29
	cbz	w0, .LBB72_29
	add	x27, x23, #120
	ldr	x26, [x19, #24]
	mov	x0, x20
	ldr	x1, [x27]
	mov	x2, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11fold_rounds
	cbz	w0, .LBB72_29
	ldr	x8, [x19, #24]
	cmp	x24, #5
	sub	x7, x25, x8
	b.ne	.LBB72_28
	mov	x23, x27
	b	.LBB72_3
.LBB72_28:
	ldp	x2, x3, [x23, #128]
	mov	x0, x20
	ldp	x4, x5, [x23, #144]
	mov	w1, #5
	mov	x6, x26
	str	x19, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10next_level
.LBB72_29:
	mov	w0, wzr
.LBB72_30:
	ldp	x20, x19, [sp, #96]
	ldr	x30, [sp, #16]
	ldp	x22, x21, [sp, #80]
	ldp	x24, x23, [sp, #64]
	ldp	x26, x25, [sp, #48]
	ldp	x28, x27, [sp, #32]
	add	sp, sp, #112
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
.Lfunc_end72:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels, .Lfunc_end72-_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight:
.Lfunc_begin73:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #1200
	.cfi_def_cfa_offset 1296
	ldr	xzr, [sp]
	mov	x20, x0
	add	x0, sp, #576
	stp	x4, x6, [sp, #56]
	mov	x24, x3
	mov	x23, x2
	str	x5, [sp, #24]
	add	x19, sp, #576
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table
	ldr	x8, [sp, #576]
	cbz	x8, .LBB73_9
	add	x8, sp, #72
	ldr	x22, [sp, #584]
	add	x1, x19, #16
	add	x25, x8, #8
	mov	w2, #496
	str	x20, [sp, #8]
	mov	x0, x25
	bl	memcpy
	mov	w8, #1
	str	x22, [sp, #72]
	str	x8, [sp, #1088]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1104]
	cbz	x24, .LBB73_7
	add	x10, x23, x24, lsl #3
	cmp	x22, #32
	mov	w8, #8
	csel	x8, x25, x8, lo
	add	x9, sp, #576
	mov	x29, xzr
	stp	x8, x10, [sp, #40]
	csel	x8, x22, xzr, lo
	mov	x21, xzr
	mov	x19, xzr
	str	x8, [sp, #32]
	add	x8, x9, #8
	str	x8, [sp, #16]
	b	.LBB73_4
.LBB73_3:
	ldr	x8, [sp, #1112]
	ldr	x9, [sp, #1120]
	add	x0, sp, #1136
	ldr	x10, [sp, #1128]
	ldr	x2, [sp, #56]
	add	x1, sp, #1088
	eor	x21, x8, x21
	eor	x19, x9, x19
	eor	x29, x10, x29
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x8, [sp, #1136]
	ldr	x9, [sp, #1144]
	ldr	x10, [sp, #1152]
	str	x8, [sp, #1088]
	ldr	x8, [sp, #48]
	str	x9, [sp, #1096]
	cmp	x23, x8
	str	x10, [sp, #1104]
	b.eq	.LBB73_8
.LBB73_4:
	ldp	x2, x1, [sp, #32]
	add	x0, sp, #576
	ldr	x3, [x23], #8
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table
	ldr	x8, [sp, #576]
	ldr	x10, [sp, #64]
	ldr	x9, [sp, #1088]
	cmp	x8, x10
	str	x9, [sp, #1112]
	ldr	x9, [sp, #1104]
	csel	x22, x8, x10, lo
	ldr	x10, [sp, #1096]
	cmp	x22, #0
	str	x9, [sp, #1128]
	ccmp	x8, #31, #2, ne
	str	x10, [sp, #1120]
	b.hi	.LBB73_3
	ldp	x25, x24, [sp, #16]
.LBB73_6:
	ldr	x8, [sp, #1112]
	str	x25, [sp, #1168]
	ldr	x9, [sp, #1120]
	ldr	x20, [x25], #8
	ldr	x27, [x24, #16]
	ldp	x1, x26, [x24]
	str	x8, [sp, #1136]
	eor	x0, x20, #0x1
	ldr	x8, [sp, #1128]
	str	x9, [sp, #1144]
	str	x24, [sp, #1160]
	str	x8, [sp, #1152]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x28, x0
	eor	x0, x20, #0x1
	mov	x1, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x26, x0
	eor	x0, x20, #0x1
	mov	x1, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	eor	x8, x28, #0x1
	str	x0, [sp, #1192]
	add	x0, sp, #1112
	add	x1, sp, #1136
	add	x2, sp, #1176
	str	x8, [sp, #1176]
	str	x26, [sp, #1184]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	subs	x22, x22, #1
	add	x24, x24, #24
	b.ne	.LBB73_6
	b	.LBB73_3
.LBB73_7:
	mov	x19, xzr
	mov	x21, xzr
	mov	x29, xzr
.LBB73_8:
	ldr	x20, [sp, #8]
	mov	w8, #1
	stp	x21, x19, [x20, #8]
	str	x29, [x20, #24]
.LBB73_9:
	str	x8, [x20]
	add	sp, sp, #1200
	.cfi_def_cfa_offset 96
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
.Lfunc_end73:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight, .Lfunc_end73-_RNvNtCsemcRClSg8DH_9native_vm4whir14induced_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries:
.Lfunc_begin74:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	stp	x29, x30, [sp, #32]
	stp	x28, x27, [sp, #48]
	stp	x26, x25, [sp, #64]
	stp	x24, x23, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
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
	mov	x19, x3
	mov	x20, x2
	mov	x21, x1
	mov	x23, x0
	mov	x24, xzr
	cmp	x1, #192
	str	xzr, [x3]
	b.hi	.LBB74_2
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.17
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17
	ldrb	w24, [x8, x21]
.LBB74_2:
	cbz	x20, .LBB74_12
	mov	x25, xzr
	mov	x29, xzr
	mov	w26, #226
	mov	x27, x20
	str	x23, [sp]
	b	.LBB74_6
.LBB74_4:
	ldr	x23, [sp]
	sub	x29, x29, #1
	mov	w26, #226
.LBB74_5:
	add	x25, x25, #1
	sub	x27, x27, x22
	cmp	x25, x20
	b.eq	.LBB74_12
.LBB74_6:
	cbz	x27, .LBB74_12
	add	x0, sp, #8
	mov	x1, x23
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	cmp	x27, x24
	csel	x22, x27, x24, lo
	cbz	x24, .LBB74_5
	cmp	x29, #226
	mov	x23, xzr
	mov	x28, x22
	csel	x8, x29, x26, lo
	add	x29, x29, #1
	sub	x26, x8, #226
.LBB74_9:
	cbz	x26, .LBB74_11
	add	x0, sp, #8
	mov	x1, x23
	mov	x2, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir10query_bits
	str	x0, [x19, x29, lsl #3]
	subs	x28, x28, #1
	add	x23, x23, x21
	str	x29, [x19]
	add	x26, x26, #1
	add	x29, x29, #1
	b.ne	.LBB74_9
	b	.LBB74_4
.LBB74_11:
	mov	w0, wzr
	b	.LBB74_13
.LBB74_12:
	mov	w0, #1
.LBB74_13:
	ldp	x20, x19, [sp, #112]
	ldp	x22, x21, [sp, #96]
	ldp	x24, x23, [sp, #80]
	ldp	x26, x25, [sp, #64]
	ldp	x28, x27, [sp, #48]
	ldp	x29, x30, [sp, #32]
	add	sp, sp, #128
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
.Lfunc_end74:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries, .Lfunc_end74-_RNvNtCsemcRClSg8DH_9native_vm4whir14sample_queries
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table:
.Lfunc_begin75:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #768
	.cfi_def_cfa_offset 864
	mov	x20, x1
	str	x0, [sp, #8]
	add	x0, sp, #16
	mov	w1, wzr
	mov	w2, #248
	add	x21, sp, #16
	bl	memset
	lsl	x24, x20, #3
	cbz	x20, .LBB75_8
	sub	x8, x24, #8
	add	x9, sp, #16
	cmp	x8, #24
	b.hs	.LBB75_3
	mov	x8, xzr
	b	.LBB75_6
.LBB75_3:
	lsr	x8, x8, #3
	add	x11, x9, #16
	mov	w12, #1
	mov	w13, #2
	mov	w14, #4
	mov	w15, #8
	add	x10, x8, #1
	mov	w16, #16
	and	x8, x10, #0x3ffffffffffffffc
	and	x17, x10, #0x3ffffffffffffffc
	add	x9, x9, x8, lsl #3
.LBB75_4:
	sub	x18, x12, #1
	subs	x17, x17, #4
	add	x12, x12, #4
	lsl	x0, x13, x18
	lsl	x1, x14, x18
	lsl	x2, x15, x18
	lsl	x18, x16, x18
	stp	x0, x1, [x11, #-16]
	stp	x2, x18, [x11], #32
	b.ne	.LBB75_4
	cmp	x10, x8
	b.eq	.LBB75_8
.LBB75_6:
	add	x10, x21, x24
	mov	w11, #2
.LBB75_7:
	lsl	x12, x11, x8
	add	x8, x8, #1
	str	x12, [x9], #8
	cmp	x9, x10
	b.ne	.LBB75_7
.LBB75_8:
	mov	w0, #1
	str	xzr, [sp, #264]
	mov	w25, #1
	stp	xzr, xzr, [sp, #288]
	stp	xzr, xzr, [sp, #304]
	stp	xzr, xzr, [sp, #320]
	stp	xzr, xzr, [sp, #336]
	stp	xzr, xzr, [sp, #352]
	stp	xzr, xzr, [sp, #368]
	stp	xzr, xzr, [sp, #384]
	stp	xzr, xzr, [sp, #400]
	stp	xzr, xzr, [sp, #416]
	stp	xzr, xzr, [sp, #432]
	stp	xzr, xzr, [sp, #448]
	stp	xzr, xzr, [sp, #464]
	stp	xzr, xzr, [sp, #480]
	stp	xzr, xzr, [sp, #496]
	str	xzr, [sp, #512]
	str	xzr, [sp, #520]
	str	xzr, [sp, #528]
	str	xzr, [sp, #536]
	str	xzr, [sp, #544]
	str	xzr, [sp, #552]
	str	xzr, [sp, #560]
	str	xzr, [sp, #568]
	str	xzr, [sp, #576]
	str	xzr, [sp, #584]
	str	xzr, [sp, #592]
	str	xzr, [sp, #600]
	str	xzr, [sp, #608]
	str	xzr, [sp, #616]
	str	xzr, [sp, #624]
	str	xzr, [sp, #632]
	str	xzr, [sp, #640]
	str	xzr, [sp, #648]
	str	xzr, [sp, #656]
	str	xzr, [sp, #664]
	str	xzr, [sp, #672]
	str	xzr, [sp, #680]
	str	xzr, [sp, #688]
	str	xzr, [sp, #696]
	str	xzr, [sp, #704]
	str	xzr, [sp, #712]
	str	xzr, [sp, #720]
	str	xzr, [sp, #728]
	str	xzr, [sp, #736]
	str	xzr, [sp, #744]
	str	xzr, [sp, #752]
	str	xzr, [sp, #760]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv
	stp	x25, x0, [sp, #272]
	cbz	x20, .LBB75_13
	add	x8, sp, #264
	mov	x26, xzr
	mov	w21, #1
	add	x27, x8, #8
	add	x28, sp, #16
	mov	w25, #1
.LBB75_10:
	cmp	x20, x26
	add	x19, x28, x26, lsl #3
	csel	x8, x20, x26, lo
	sub	x29, x24, x8, lsl #3
.LBB75_11:
	ldr	x22, [x19]
	mov	x0, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	mov	x23, x0
	mov	x0, x21
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	subs	x29, x29, #8
	eor	x8, x0, x23
	str	x8, [x19], #8
	b.ne	.LBB75_11
	ldr	x21, [x28, x26, lsl #3]
	mov	x0, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv
	add	x8, x27, x25, lsl #4
	add	x26, x26, #1
	add	x25, x25, #1
	cmp	x26, x20
	stp	x21, x0, [x8]
	b.ne	.LBB75_10
.LBB75_13:
	ldr	x19, [sp, #8]
	add	x1, sp, #264
	mov	w2, #504
	str	x25, [sp, #264]
	add	x0, x19, #8
	bl	memcpy
	mov	w8, #1
	str	x8, [x19]
	add	sp, sp, #768
	.cfi_def_cfa_offset 96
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
.Lfunc_end75:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table, .Lfunc_end75-_RNvNtCsemcRClSg8DH_9native_vm4whir14subspace_table
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table:
.Lfunc_begin76:
	.cfi_startproc
	sub	sp, sp, #336
	.cfi_def_cfa_offset 336
	stp	x29, x30, [sp, #256]
	stp	x26, x25, [sp, #272]
	stp	x24, x23, [sp, #288]
	stp	x22, x21, [sp, #304]
	stp	x20, x19, [sp, #320]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	mov	x8, sp
	mov	x20, x2
	mov	x23, x1
	add	x21, x8, #8
	mov	x19, x0
	mov	w1, wzr
	mov	x0, x21
	mov	w2, #248
	mov	x22, x3
	bl	memset
	cbz	x20, .LBB76_3
	add	x25, x23, #8
	mov	x26, x20
.LBB76_2:
	ldp	x23, x1, [x25, #-8]
	mov	x0, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	str	x0, [x21], #8
	mov	x0, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	mov	x24, x0
	mov	x0, x23
	mov	x1, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	subs	x26, x26, #1
	eor	x22, x0, x24
	add	x25, x25, #16
	b.ne	.LBB76_2
.LBB76_3:
	mov	x1, sp
	mov	x0, x19
	mov	w2, #256
	str	x20, [sp]
	bl	memcpy
	ldp	x20, x19, [sp, #320]
	ldp	x22, x21, [sp, #304]
	ldp	x24, x23, [sp, #288]
	ldp	x26, x25, [sp, #272]
	ldp	x29, x30, [sp, #256]
	add	sp, sp, #336
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end76:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table, .Lfunc_end76-_RNvNtCsemcRClSg8DH_9native_vm4whir17subspace_at_table
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening:
.Lfunc_begin77:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #464
	.cfi_def_cfa_offset 560
	mov	x8, x5
	mov	x26, x7
	mov	x22, x6
	ldr	x9, [x8], #8
	mov	x24, x5
	mov	x25, x4
	mov	x29, x3
	mov	x21, x2
	cmp	x9, #161
	mov	x23, x1
	mov	x20, x0
	csel	x19, x9, xzr, lo
	mov	w9, #8
	csel	x28, x8, x9, lo
	cbz	x19, .LBB77_7
	mov	x8, xzr
	add	x9, x23, #128
	mov	x10, x28
	mov	x11, x19
	b	.LBB77_3
.LBB77_2:
	add	x12, x12, x12, lsl #1
	ldr	x12, [x9, x12, lsl #3]
	cmp	x12, #0
	cset	w12, ne
	subs	x11, x11, #1
	add	x10, x10, #904
	add	x8, x12, x8
	b.eq	.LBB77_5
.LBB77_3:
	ldr	x12, [x10]
	cmp	x12, #209
	b.ls	.LBB77_2
	subs	x11, x11, #1
	add	x10, x10, #904
	add	x8, xzr, x8
	b.ne	.LBB77_3
.LBB77_5:
	add	x27, x8, #2
	cmp	x27, #512
	b.hi	.LBB77_27
	add	x0, sp, #56
	mov	x1, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	cmp	x27, #162
	b.ls	.LBB77_8
	b	.LBB77_27
.LBB77_7:
	add	x0, sp, #56
	mov	x1, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	mov	w27, #2
.LBB77_8:
	add	x0, sp, #56
	add	x1, x26, #8
	mov	x2, x27
	str	x20, [sp, #8]
	add	x20, x26, #8
	str	x27, [x26]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	ldr	x8, [x26]
	str	x21, [sp, #48]
	cmp	x8, #163
	csel	x26, x8, xzr, lo
	mov	w8, #8
	csel	x20, x20, x8, lo
	mov	w8, #24
	cbz	x26, .LBB77_10
	ldp	x9, x10, [x20]
	add	x27, x20, #24
	ldr	x11, [x20, #16]
	stp	x9, x10, [sp, #304]
	str	x11, [sp, #320]
	b	.LBB77_11
.LBB77_10:
	mov	x27, x20
	stp	xzr, xzr, [sp, #312]
	str	xzr, [sp, #304]
.LBB77_11:
	add	x0, sp, #80
	add	x1, sp, #304
	mov	x2, x29
	stp	x25, x24, [sp, #24]
	madd	x21, x26, x8, x20
	str	x22, [sp, #40]
	str	x29, [sp, #16]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x29, [sp, #80]
	cbz	x19, .LBB77_20
	mov	w8, #904
	add	x22, x23, #128
	mul	x25, x19, x8
	ldp	x24, x19, [sp, #88]
	b	.LBB77_16
.LBB77_13:
	stp	xzr, xzr, [sp, #312]
	str	xzr, [sp, #304]
.LBB77_14:
	add	x0, sp, #160
	add	x1, sp, #304
	add	x2, x28, #880
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #160]
	ldr	x10, [sp, #176]
	eor	x19, x10, x19
	eor	x29, x8, x29
	eor	x24, x9, x24
	str	x19, [sp, #96]
	stp	x29, x24, [sp, #80]
.LBB77_15:
	subs	x25, x25, #904
	add	x28, x28, #904
	b.eq	.LBB77_21
.LBB77_16:
	ldr	x8, [x28]
	cmp	x8, #209
	b.hi	.LBB77_15
	add	x8, x8, x8, lsl #1
	ldr	x8, [x22, x8, lsl #3]
	cbz	x8, .LBB77_15
	cmp	x27, x21
	b.eq	.LBB77_13
	ldp	x9, x8, [x27, #8]
	ldr	x10, [x27], #24
	stp	x9, x8, [sp, #312]
	str	x10, [sp, #304]
	b	.LBB77_14
.LBB77_20:
	ldp	x24, x19, [sp, #88]
.LBB77_21:
	cmp	x27, x21
	b.eq	.LBB77_23
	ldp	x9, x8, [x27, #8]
	ldr	x10, [x27]
	str	x10, [sp, #304]
	stp	x9, x8, [sp, #312]
	b	.LBB77_24
.LBB77_23:
	stp	xzr, xzr, [sp, #312]
	str	xzr, [sp, #304]
.LBB77_24:
	ldp	x25, x21, [sp, #40]
	add	x0, sp, #160
	add	x1, sp, #304
	add	x2, x25, #728
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #160]
	add	x0, sp, #304
	ldr	x10, [sp, #176]
	ldr	x22, [x23, #16]
	mov	x2, x21
	stp	x26, x23, [sp, #112]
	eor	x8, x8, x29
	eor	x9, x9, x24
	mov	x1, x22
	stp	x8, x9, [sp, #80]
	eor	x8, x10, x19
	add	x19, sp, #304
	stp	x8, x20, [sp, #96]
	ldp	x9, x8, [sp, #16]
	stp	x9, x8, [sp, #128]
	ldr	x8, [sp, #32]
	stp	x8, x25, [sp, #144]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder
	ldr	w8, [sp, #304]
	tbz	w8, #0, .LBB77_27
	add	x0, sp, #160
	add	x1, x19, #8
	mov	w2, #144
	bl	memcpy
	ldr	x5, [sp, #456]
	cmp	x5, #7
	b.hs	.LBB77_27
	ldp	x8, x9, [sp, #80]
	cmp	x5, #0
	ldr	x6, [sp, #560]
	ldr	x10, [sp, #96]
	add	x3, sp, #104
	ldr	x0, [sp, #8]
	add	x4, sp, #160
	mov	x1, x22
	stp	x8, x9, [x6]
	ldr	x8, [sp, #160]
	stp	x10, xzr, [x6, #16]
	csel	x2, xzr, x8, eq
	str	xzr, [x6, #752]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir11whir_levels
	b	.LBB77_28
.LBB77_27:
	mov	w0, wzr
.LBB77_28:
	add	sp, sp, #464
	.cfi_def_cfa_offset 96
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
.Lfunc_end77:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening, .Lfunc_end77-_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir6ladder,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder:
.Lfunc_begin78:
	.cfi_startproc
	sub	x16, x2, #1
	sub	x15, x1, #16
	cmp	x16, #4
	ccmp	x15, #15, #2, lo
	b.hs	.LBB78_11
	cmp	x1, #20
	b.ge	.LBB78_3
	mov	x8, xzr
	mov	x12, xzr
	mov	x14, xzr
	mov	x9, xzr
	mov	x11, xzr
	mov	x10, xzr
	mov	w13, #3
	b	.LBB78_8
.LBB78_3:
	cmp	x1, #24
	add	x8, x2, #9
	b.ge	.LBB78_5
	mov	x14, xzr
	mov	x9, xzr
	mov	x11, xzr
	mov	x10, xzr
	mov	w12, #4
	mov	w13, #4
	b	.LBB78_8
.LBB78_5:
	cmp	x1, #28
	add	x9, x2, #12
	b.ge	.LBB78_7
	mov	x11, xzr
	mov	x10, xzr
	mov	w13, #5
	mov	w12, #4
	mov	w14, #4
	b	.LBB78_8
.LBB78_7:
	add	x10, x2, #15
	mov	w13, #6
	mov	w12, #4
	mov	w14, #4
	mov	w11, #4
.LBB78_8:
	mov	w17, #120
	adrp	x18, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.19
	add	x18, x18, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19
	madd	x17, x16, x17, x18
	ldr	x17, [x17, x15, lsl #3]
	cmp	x17, x13
	b.ne	.LBB78_11
	mov	w17, #720
	adrp	x18, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.18
	add	x18, x18, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18
	madd	x16, x16, x17, x18
	mov	w17, #48
	sub	x6, x13, #1
	cmp	x6, #2
	add	x1, x2, #3
	madd	x5, x15, x17, x16
	add	x17, x2, #6
	ldp	x18, x16, [x5]
	ldr	x15, [x5, #16]
	b.ne	.LBB78_12
	mov	x3, xzr
	b	.LBB78_13
.LBB78_11:
	str	xzr, [x0]
	ret
.LBB78_12:
	ldr	x3, [x5, #24]
	cmp	x6, #3
	b.ne	.LBB78_16
.LBB78_13:
	mov	x4, xzr
.LBB78_14:
	mov	x5, xzr
.LBB78_15:
	mov	w6, #6
	stp	x8, x3, [x0, #88]
	mov	w8, #1
	stp	x6, x2, [x0, #8]
	mov	w2, #4
	stp	x18, x2, [x0, #24]
	stp	x1, x16, [x0, #40]
	stp	x2, x17, [x0, #56]
	stp	x15, x12, [x0, #72]
	stp	x14, x9, [x0, #104]
	stp	x4, x11, [x0, #120]
	stp	x10, x5, [x0, #136]
	str	x13, [x0, #152]
	str	x8, [x0]
	ret
.LBB78_16:
	ldr	x4, [x5, #32]
	cmp	x6, #4
	b.eq	.LBB78_14
	ldr	x5, [x5, #40]
	b	.LBB78_15
.Lfunc_end78:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder, .Lfunc_end78-_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row:
.Lfunc_begin79:
	.cfi_startproc
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	stp	x29, x30, [sp, #48]
	stp	x28, x27, [sp, #64]
	stp	x26, x25, [sp, #80]
	stp	x24, x23, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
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
	mov	x21, x2
	mov	x20, x1
	mov	x19, x0
	cbz	x4, .LBB79_8
	mov	w8, #24
	mov	x22, x3
	madd	x23, x4, x8, x3
	b	.LBB79_3
.LBB79_2:
	add	x22, x22, #24
	cmp	x22, x23
	b.eq	.LBB79_8
.LBB79_3:
	lsr	x21, x21, #1
	cbz	x21, .LBB79_2
	mov	x24, xzr
	add	x25, x20, #24
	add	x26, x20, #16
	b	.LBB79_6
.LBB79_5:
	add	x24, x24, #1
	add	x26, x26, #24
	add	x25, x25, #48
	cmp	x21, x24
	b.eq	.LBB79_2
.LBB79_6:
	cmp	x24, #31
	b.hi	.LBB79_5
	ldp	x8, x9, [x25]
	mov	x0, sp
	ldp	x27, x28, [x25, #-24]
	add	x2, sp, #24
	ldur	x29, [x25, #-8]
	ldr	x10, [x25, #16]
	mov	x1, x22
	eor	x8, x8, x27
	eor	x9, x9, x28
	stp	x8, x9, [sp, #24]
	eor	x8, x10, x29
	str	x8, [sp, #40]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	ldr	x10, [sp, #16]
	eor	x8, x8, x27
	eor	x9, x9, x28
	stp	x8, x9, [x26, #-16]
	eor	x8, x10, x29
	str	x8, [x26]
	b	.LBB79_5
.LBB79_8:
	cbz	x21, .LBB79_10
	ldp	x8, x9, [x20]
	ldr	x10, [x20, #16]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	b	.LBB79_11
.LBB79_10:
	stp	xzr, xzr, [x19, #8]
	str	xzr, [x19]
.LBB79_11:
	ldp	x20, x19, [sp, #128]
	ldp	x22, x21, [sp, #112]
	ldp	x24, x23, [sp, #96]
	ldp	x26, x25, [sp, #80]
	ldp	x28, x27, [sp, #64]
	ldp	x29, x30, [sp, #48]
	add	sp, sp, #144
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
.Lfunc_end79:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row, .Lfunc_end79-_RNvNtCsemcRClSg8DH_9native_vm4whir8fold_row
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of,@function
_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of:
.Lfunc_begin80:
	.cfi_startproc
	cbz	x0, .LBB80_4
	mov	w8, #171
	mul	w8, w2, w8
	lsr	w9, w8, #9
	ubfx	w10, w8, #9, #7
	ubfx	x2, x8, #9, #7
	add	w9, w10, w9, lsl #1
	tst	w9, #0xff
	b.eq	.LBB80_12
	cmp	x2, #1
	add	x9, x1, #16
	add	x10, x3, #16
	csinc	x8, x2, xzr, hi
.LBB80_3:
	ldp	x11, x12, [x9, #-16]
	subs	x8, x8, #1
	ldr	x13, [x9], #24
	stp	x11, x12, [x10, #-16]
	str	x13, [x10], #24
	b.ne	.LBB80_3
	b	.LBB80_12
.LBB80_4:
	cbz	x2, .LBB80_12
	lsl	x12, x2, #3
	mov	x8, x3
	sub	x10, x12, #8
	add	x9, x1, x12
	cmp	x10, #24
	b.lo	.LBB80_9
	lsr	x8, x10, #3
	add	x13, x12, x1
	add	x12, x3, #48
	sub	x13, x13, #16
	add	x10, x8, #1
	mov	w8, #24
	and	x11, x10, #0x3ffffffffffffffc
	and	x14, x10, #0x3ffffffffffffffc
	madd	x8, x11, x8, x3
	sub	x9, x9, x11, lsl #3
.LBB80_7:
	ldp	x16, x15, [x13]
	sub	x14, x14, #4
	stp	xzr, xzr, [x12, #-16]
	stp	xzr, xzr, [x12, #32]
	stp	x15, xzr, [x12, #-48]
	ldp	x15, x17, [x13, #-16]
	stp	xzr, x16, [x12, #-32]
	sub	x13, x13, #32
	stp	x17, xzr, [x12]
	stp	xzr, x15, [x12, #16]
	add	x12, x12, #96
	cbnz	x14, .LBB80_7
	cmp	x10, x11
	b.eq	.LBB80_12
.LBB80_9:
	mov	w10, #24
	sub	x11, x9, #8
	madd	x10, x2, x10, x3
	mov	x9, x11
.LBB80_10:
	ldr	x12, [x9], #-8
	str	xzr, [x8, #16]
	stp	x12, xzr, [x8], #24
	cmp	x8, x10
	b.eq	.LBB80_12
	cmp	x11, x1
	mov	x11, x9
	b.ne	.LBB80_10
.LBB80_12:
	mov	x0, x2
	ret
.Lfunc_end80:
	.size	_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of, .Lfunc_end80-_RNvNtCsemcRClSg8DH_9native_vm4whir8lanes_of
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field10bit_length,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length,@function
_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length:
.Lfunc_begin81:
	.cfi_startproc
	lsr	x8, x0, #32
	mov	w10, #32
	mov	w11, #16
	mov	w12, #8
	cmp	x8, #0
	csel	x8, x0, x8, eq
	csel	x10, xzr, x10, eq
	lsr	x9, x8, #16
	cmp	x9, #0
	csel	x8, x8, x9, eq
	csel	x11, xzr, x11, eq
	lsr	x9, x8, #8
	cmp	x9, #0
	csel	x8, x8, x9, eq
	csel	x12, xzr, x12, eq
	lsr	x9, x8, #4
	cmp	x9, #0
	csel	x8, x8, x9, eq
	orr	x9, x11, x10
	mov	w11, #4
	lsr	x10, x8, #2
	orr	x9, x12, x9
	csel	x11, xzr, x11, eq
	mov	w12, #2
	orr	x9, x11, x9
	cmp	x10, #0
	csel	x11, xzr, x12, eq
	csel	x8, x8, x10, eq
	orr	x9, x11, x9
	cmp	x8, #1
	cinc	x9, x9, hi
	cmp	x8, #0
	cinc	x0, x9, ne
	ret
.Lfunc_end81:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length, .Lfunc_end81-_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from,@function
_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from:
.Lfunc_begin82:
	.cfi_startproc
	mov	w8, #1
	stp	xzr, xzr, [x0, #8]
	str	x8, [x0]
	cbz	x3, .LBB82_4
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	str	x30, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	add	x8, x3, x3, lsl #1
	mov	x19, x1
	mov	x1, x2
	mov	x20, x0
	lsl	x21, x8, #3
.LBB82_2:
	ldp	x8, x9, [x19]
	mov	x0, sp
	ldr	x10, [x19, #16]
	add	x2, sp, #24
	add	x22, x1, #24
	eor	x8, x8, #0x1
	str	x10, [sp, #40]
	stp	x8, x9, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	mov	x0, sp
	ldr	x10, [sp, #16]
	add	x2, sp, #24
	mov	x1, x20
	eor	x8, x8, #0x1
	str	x10, [sp, #40]
	stp	x8, x9, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	add	x1, sp, #24
	ldr	x10, [sp, #16]
	mov	x0, x19
	stp	x8, x9, [x20]
	ldp	x8, x9, [x19]
	str	x10, [x20, #16]
	ldr	x10, [x19, #16]
	stp	x8, x9, [sp, #24]
	str	x10, [sp, #40]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	subs	x21, x21, #24
	mov	x1, x22
	b.ne	.LBB82_2
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #48]
	ldp	x22, x21, [sp, #64]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
.LBB82_4:
	ret
.Lfunc_end82:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from, .Lfunc_end82-_RNvNtCsemcRClSg8DH_9native_vm5field14index_mle_from
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight:
.Lfunc_begin83:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	str	x30, [sp, #96]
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
	mov	x20, x3
	mov	x21, x2
	mov	x19, x0
	mov	w8, #1
	stp	xzr, xzr, [sp, #8]
	str	x8, [sp]
	cbz	x2, .LBB83_3
	mov	w8, #24
	mov	x22, x1
	mov	x24, xzr
	madd	x23, x21, x8, x1
.LBB83_2:
	lsr	x8, x20, x24
	ldp	x25, x26, [x22]
	ldr	x28, [x22, #16]
	add	x0, sp, #24
	add	x1, sp, #48
	mvn	w8, w8
	add	x2, sp, #72
	add	x24, x24, #1
	and	x27, x8, #0x1
	stp	xzr, x25, [sp, #64]
	stp	x27, xzr, [sp, #48]
	stp	x26, x28, [sp, #80]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	eor	x8, x25, x27
	add	x0, sp, #48
	add	x1, sp, #72
	mov	x2, sp
	stp	x8, x26, [sp, #72]
	str	x28, [sp, #88]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x11, [sp, #48]
	add	x22, x22, #24
	ldp	x9, x10, [sp, #24]
	cmp	x22, x23
	ldr	x12, [sp, #40]
	ldr	x13, [sp, #64]
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [sp]
	eor	x8, x13, x12
	str	x8, [sp, #16]
	b.ne	.LBB83_2
.LBB83_3:
	lsr	x8, x20, x21
	add	x1, sp, #72
	mov	x2, sp
	mov	x0, x19
	str	xzr, [sp, #88]
	mvn	w8, w8
	and	x8, x8, #0x1
	stp	x8, xzr, [sp, #72]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x20, x19, [sp, #176]
	ldr	x30, [sp, #96]
	ldp	x22, x21, [sp, #160]
	ldp	x24, x23, [sp, #144]
	ldp	x26, x25, [sp, #128]
	ldp	x28, x27, [sp, #112]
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
.Lfunc_end83:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight, .Lfunc_end83-_RNvNtCsemcRClSg8DH_9native_vm5field14padding_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field14selector_point,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point,@function
_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point:
.Lfunc_begin84:
	.cfi_startproc
	cbz	x2, .LBB84_8
	add	x8, x2, x2, lsl #1
	lsl	x9, x8, #3
	sub	x8, x9, #24
	cmp	x8, #72
	b.hs	.LBB84_3
	mov	x10, xzr
	mov	x8, x1
	b	.LBB84_6
.LBB84_3:
	mov	x10, #-6148914691236517206
	mov	x11, xzr
	add	x13, x1, #48
	movk	x10, #43691
	umulh	x8, x8, x10
	lsr	x8, x8, #4
	add	x12, x8, #1
	mov	w8, #24
	and	x10, x12, #0x1ffffffffffffffc
	madd	x8, x10, x8, x1
.LBB84_4:
	lsr	x14, x0, x11
	add	x15, x11, #1
	add	x16, x11, #2
	lsr	x15, x0, x15
	cmp	x11, #63
	lsr	x16, x0, x16
	and	x14, x14, #0x1
	stur	xzr, [x13, #-32]
	csel	x14, xzr, x14, hi
	and	x15, x15, #0x1
	stur	xzr, [x13, #-8]
	stp	x14, xzr, [x13, #-48]
	and	x14, x16, #0x1
	csel	x15, xzr, x15, hi
	add	x16, x11, #3
	stp	x15, xzr, [x13, #-24]
	csel	x14, xzr, x14, hi
	lsr	x15, x0, x16
	stp	x14, xzr, [x13]
	add	x11, x11, #4
	stp	xzr, xzr, [x13, #32]
	and	x14, x15, #0x1
	csel	x14, xzr, x14, hi
	cmp	x11, x10
	stp	xzr, x14, [x13, #16]
	add	x13, x13, #96
	b.ne	.LBB84_4
	cmp	x12, x10
	b.eq	.LBB84_8
.LBB84_6:
	add	x9, x1, x9
.LBB84_7:
	lsr	x11, x0, x10
	cmp	x10, #63
	str	xzr, [x8, #16]
	add	x10, x10, #1
	and	x11, x11, #0x1
	csel	x11, xzr, x11, hi
	stp	x11, xzr, [x8], #24
	cmp	x8, x9
	b.ne	.LBB84_7
.LBB84_8:
	ret
.Lfunc_end84:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point, .Lfunc_end84-_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled,@function
_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled:
.Lfunc_begin85:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	stp	x29, x30, [sp, #32]
	stp	x28, x27, [sp, #48]
	stp	x26, x25, [sp, #64]
	stp	x24, x23, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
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
	cmp	x1, #8
	mov	w8, #8
	mov	x20, x3
	csel	x24, x1, x8, lo
	mov	x23, x1
	mov	w3, #8192
	mov	x1, x24
	mov	x21, x2
	mov	x22, x0
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	cmp	x0, #1
	b.ne	.LBB85_27
	lsl	x19, x0, x23
	cmp	x23, #9
	b.lo	.LBB85_28
	add	x8, x24, x24, lsl #1
	mov	x0, x20
	mov	x24, x1
	lsl	x26, x8, #3
	add	x22, x22, x26
	mov	x1, x22
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	cmp	x24, #2, lsl #12
	b.hi	.LBB85_27
	add	x25, x24, x24, lsl #1
	mov	w10, #196608
	mov	w11, #43691
	movk	w11, #43690, lsl #16
	lsl	x9, x25, #3
	sub	w10, w10, w9
	lsr	w10, w10, #3
	mul	w10, w10, w11
	add	x11, x23, x23, lsl #1
	lsl	x27, x11, #3
	cmp	x10, x24
	csel	x28, x10, x24, lo
	cbz	x28, .LBB85_6
	add	x29, x21, x9
	mov	x23, x21
.LBB85_5:
	add	x0, sp, #8
	mov	x1, x20
	mov	x2, x23
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	ldp	x8, x9, [sp, #8]
	subs	x28, x28, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x29]
	str	x10, [x29, #16]
	ldp	x9, x10, [x23]
	ldr	x12, [x23, #16]
	ldp	x11, x13, [x29, #8]
	add	x29, x29, #24
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x23]
	eor	x8, x13, x12
	str	x8, [x23, #16]
	add	x23, x23, #24
	b.ne	.LBB85_5
.LBB85_6:
	add	x8, x26, #24
	cmp	x8, x27
	b.ne	.LBB85_8
.LBB85_7:
	mov	w0, #1
	b	.LBB85_28
.LBB85_8:
	add	x1, x22, #24
	mov	x0, x20
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	cmp	x24, #1, lsl #12
	b.hi	.LBB85_27
	lsl	x8, x25, #4
	mov	w10, #196608
	mov	w11, #43691
	movk	w11, #43690, lsl #16
	lsl	x9, x24, #1
	sub	w10, w10, w8
	lsr	w10, w10, #3
	mul	w10, w10, w11
	cmp	x10, x9
	csel	x28, x10, x9, lo
	cbz	x28, .LBB85_12
	add	x29, x21, x8
	mov	x23, x21
.LBB85_11:
	add	x0, sp, #8
	mov	x1, x20
	mov	x2, x23
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	ldp	x8, x9, [sp, #8]
	subs	x28, x28, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x29]
	str	x10, [x29, #16]
	ldp	x9, x10, [x23]
	ldr	x12, [x23, #16]
	ldp	x11, x13, [x29, #8]
	add	x29, x29, #24
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x23]
	eor	x8, x13, x12
	str	x8, [x23, #16]
	add	x23, x23, #24
	b.ne	.LBB85_11
.LBB85_12:
	add	x8, x26, #48
	cmp	x8, x27
	b.eq	.LBB85_7
	add	x1, x22, #48
	mov	x0, x20
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	cmp	x24, #2048
	b.hi	.LBB85_27
	lsl	x8, x25, #5
	mov	w10, #196608
	mov	w11, #43691
	movk	w11, #43690, lsl #16
	lsl	x9, x24, #2
	sub	w10, w10, w8
	lsr	w10, w10, #3
	mul	w10, w10, w11
	cmp	x10, x9
	csel	x28, x10, x9, lo
	cbz	x28, .LBB85_17
	add	x29, x21, x8
	mov	x23, x21
.LBB85_16:
	add	x0, sp, #8
	mov	x1, x20
	mov	x2, x23
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	ldp	x8, x9, [sp, #8]
	subs	x28, x28, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x29]
	str	x10, [x29, #16]
	ldp	x9, x10, [x23]
	ldr	x12, [x23, #16]
	ldp	x11, x13, [x29, #8]
	add	x29, x29, #24
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x23]
	eor	x8, x13, x12
	str	x8, [x23, #16]
	add	x23, x23, #24
	b.ne	.LBB85_16
.LBB85_17:
	add	x8, x26, #72
	cmp	x8, x27
	b.eq	.LBB85_7
	add	x1, x22, #72
	mov	x0, x20
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	cmp	x24, #1024
	b.hi	.LBB85_27
	lsl	x8, x25, #6
	mov	w10, #196608
	mov	w11, #43691
	movk	w11, #43690, lsl #16
	lsl	x9, x24, #3
	sub	w10, w10, w8
	lsr	w10, w10, #3
	mul	w10, w10, w11
	cmp	x10, x9
	csel	x28, x10, x9, lo
	cbz	x28, .LBB85_22
	add	x29, x21, x8
	mov	x23, x21
.LBB85_21:
	add	x0, sp, #8
	mov	x1, x20
	mov	x2, x23
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	ldp	x8, x9, [sp, #8]
	subs	x28, x28, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x29]
	str	x10, [x29, #16]
	ldp	x9, x10, [x23]
	ldr	x12, [x23, #16]
	ldp	x11, x13, [x29, #8]
	add	x29, x29, #24
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x23]
	eor	x8, x13, x12
	str	x8, [x23, #16]
	add	x23, x23, #24
	b.ne	.LBB85_21
.LBB85_22:
	add	x8, x26, #96
	cmp	x8, x27
	b.eq	.LBB85_7
	add	x1, x22, #96
	mov	x0, x20
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled4fill
	cmp	x24, #512
	b.hi	.LBB85_27
	lsl	x8, x25, #7
	mov	w9, #196608
	mov	w10, #43691
	movk	w10, #43690, lsl #16
	sub	w9, w9, w8
	lsr	w9, w9, #3
	mul	w9, w9, w10
	lsl	x10, x24, #4
	cmp	x9, x10
	csel	x22, x9, x10, lo
	cbz	x22, .LBB85_7
	add	x23, x21, x8
.LBB85_26:
	add	x0, sp, #8
	mov	x1, x20
	mov	x2, x21
	bl	_RNvMs1_NtCsemcRClSg8DH_9native_vm5fieldNtB5_6Scaled3mul
	ldp	x8, x9, [sp, #8]
	subs	x22, x22, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x23]
	str	x10, [x23, #16]
	ldp	x9, x10, [x21]
	ldr	x12, [x21, #16]
	ldp	x11, x13, [x23, #8]
	add	x23, x23, #24
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x21]
	eor	x8, x13, x12
	str	x8, [x21, #16]
	add	x21, x21, #24
	b.ne	.LBB85_26
	b	.LBB85_7
.LBB85_27:
	mov	x0, xzr
.LBB85_28:
	mov	x1, x19
	ldp	x20, x19, [sp, #112]
	ldp	x22, x21, [sp, #96]
	ldp	x24, x23, [sp, #80]
	ldp	x26, x25, [sp, #64]
	ldp	x28, x27, [sp, #48]
	ldp	x29, x30, [sp, #32]
	add	sp, sp, #128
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
.Lfunc_end85:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled, .Lfunc_end85-_RNvNtCsemcRClSg8DH_9native_vm5field16eq_kernel_scaled
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field3dot,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field3dot,@function
_RNvNtCsemcRClSg8DH_9native_vm5field3dot:
.Lfunc_begin86:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	stp	x30, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	cmp	x4, x2
	mov	x19, x0
	csel	x22, x4, x2, lo
	cbz	x22, .LBB86_3
	mov	x20, x3
	mov	x21, x1
	mov	x23, xzr
	mov	x24, xzr
	mov	x25, xzr
.LBB86_2:
	add	x0, sp, #8
	mov	x1, x21
	mov	x2, x20
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #8]
	subs	x22, x22, #1
	ldr	x10, [sp, #24]
	add	x20, x20, #24
	add	x21, x21, #24
	eor	x23, x8, x23
	eor	x24, x9, x24
	eor	x25, x10, x25
	b.ne	.LBB86_2
	b	.LBB86_4
.LBB86_3:
	mov	x23, xzr
	mov	x24, xzr
	mov	x25, xzr
.LBB86_4:
	stp	x23, x24, [x19]
	ldp	x22, x21, [sp, #64]
	str	x25, [x19, #16]
	ldp	x20, x19, [sp, #80]
	ldp	x24, x23, [sp, #48]
	ldp	x30, x25, [sp, #32]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	ret
.Lfunc_end86:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field3dot, .Lfunc_end86-_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field4kinv,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv,@function
_RNvNtCsemcRClSg8DH_9native_vm5field4kinv:
.Lfunc_begin87:
	.cfi_startproc
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	mov	w1, #1
	mov	x19, x0
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #1
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #3
	mov	x19, x0
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #6
	mov	x20, x0
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #12
	mov	x20, x0
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #24
	mov	x21, x0
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #12
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	w1, #3
	bl	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	mov	x1, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	ldp	x20, x19, [sp, #16]
	mov	w1, #1
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	b	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
.Lfunc_end87:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field4kinv, .Lfunc_end87-_RNvNtCsemcRClSg8DH_9native_vm5field4kinv
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field4kmul,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul,@function
_RNvNtCsemcRClSg8DH_9native_vm5field4kmul:
.Lfunc_begin88:
	.cfi_startproc
	sub	sp, sp, #112
	.cfi_def_cfa_offset 112
	stp	x29, x30, [sp, #16]
	stp	x28, x27, [sp, #32]
	stp	x26, x25, [sp, #48]
	stp	x24, x23, [sp, #64]
	stp	x22, x21, [sp, #80]
	stp	x20, x19, [sp, #96]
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
	and	x11, x0, #0x1111111111111111
	and	x10, x1, #0x1111111111111111
	and	x3, x0, #0x2222222222222222
	and	x15, x1, #0x8888888888888888
	mul	x9, x10, x11
	and	x4, x1, #0x4444444444444444
	and	x5, x1, #0x2222222222222222
	rbit	x6, x0
	rbit	x1, x1
	mul	x8, x15, x3
	and	x2, x0, #0x4444444444444444
	and	x13, x0, #0x8888888888888888
	and	x7, x6, #0x1111111111111111
	and	x19, x1, #0x1111111111111111
	and	x21, x6, #0x2222222222222222
	and	x22, x1, #0x8888888888888888
	and	x24, x6, #0x4444444444444444
	and	x25, x1, #0x4444444444444444
	and	x6, x6, #0x8888888888888888
	and	x1, x1, #0x2222222222222222
	mul	x20, x19, x7
	stp	x8, x9, [sp]
	mul	x23, x22, x21
	mul	x26, x25, x24
	mul	x27, x1, x6
	eor	x20, x20, x23
	mul	x28, x1, x7
	mul	x29, x19, x21
	eor	x23, x26, x27
	mul	x30, x22, x24
	eor	x20, x20, x23
	mul	x8, x25, x6
	eor	x26, x28, x29
	ldp	x28, x27, [sp, #32]
	mul	x9, x25, x7
	mul	x25, x25, x21
	eor	x8, x30, x8
	ldp	x29, x30, [sp, #16]
	mul	x21, x1, x21
	eor	x8, x26, x8
	and	x8, x8, #0x2222222222222222
	mul	x1, x1, x24
	mul	x24, x19, x24
	eor	x9, x9, x21
	mul	x7, x22, x7
	mul	x22, x22, x6
	mul	x6, x19, x6
	eor	x7, x7, x25
	ldp	x26, x25, [sp, #48]
	mul	x12, x4, x2
	eor	x21, x24, x22
	ldp	x24, x23, [sp, #64]
	mul	x14, x5, x13
	eor	x9, x9, x21
	eor	x1, x1, x6
	and	x6, x20, #0x1111111111111111
	and	x9, x9, #0x4444444444444444
	mul	x16, x5, x11
	eor	x1, x7, x1
	orr	x8, x6, x8
	and	x1, x1, #0x8888888888888888
	ldp	x22, x21, [sp, #80]
	mul	x17, x10, x3
	orr	x9, x9, x1
	orr	x8, x8, x9
	eor	x12, x12, x14
	mul	x18, x15, x2
	rbit	x8, x8
	mul	x0, x4, x13
	eor	x9, x16, x17
	mul	x19, x4, x11
	mul	x4, x4, x3
	eor	x14, x18, x0
	mul	x3, x5, x3
	eor	x9, x9, x14
	and	x9, x9, #0x2222222222222222
	mul	x5, x5, x2
	mul	x2, x10, x2
	mul	x11, x15, x11
	mul	x15, x15, x13
	mul	x10, x10, x13
	ldp	x1, x13, [sp]
	eor	x11, x11, x4
	eor	x13, x13, x1
	eor	x14, x2, x15
	lsr	x15, x8, #62
	eor	x12, x13, x12
	eor	x13, x19, x3
	eor	x10, x5, x10
	eor	x13, x13, x14
	eor	x10, x11, x10
	and	x11, x12, #0x1111111111111111
	eor	x12, x15, x8, lsr #61
	and	x13, x13, #0x4444444444444444
	and	x10, x10, #0x8888888888888888
	orr	x9, x11, x9
	orr	x10, x13, x10
	eor	x8, x12, x8, lsr #1
	orr	x9, x9, x10
	ldp	x20, x19, [sp, #96]
	eor	x9, x9, x8, lsl #1
	eor	x9, x9, x8, lsl #3
	eor	x9, x9, x8, lsl #4
	eor	x0, x9, x8
	add	sp, sp, #112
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
.Lfunc_end88:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul, .Lfunc_end88-_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field4kpow,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow,@function
_RNvNtCsemcRClSg8DH_9native_vm5field4kpow:
.Lfunc_begin89:
	.cfi_startproc
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	cbz	x0, .LBB89_5
	mov	x19, x0
	mov	w20, #1
	mov	w21, #2
	b	.LBB89_3
.LBB89_2:
	mov	x0, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	lsr	x19, x19, #1
	mov	x21, x0
	cbz	x19, .LBB89_6
.LBB89_3:
	tbz	w19, #0, .LBB89_2
	mov	x0, x20
	mov	x1, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field4kmul
	mov	x20, x0
	b	.LBB89_2
.LBB89_5:
	mov	w20, #1
.LBB89_6:
	mov	x0, x20
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end89:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field4kpow, .Lfunc_end89-_RNvNtCsemcRClSg8DH_9native_vm5field4kpow
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field5clmul,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul,@function
_RNvNtCsemcRClSg8DH_9native_vm5field5clmul:
.Lfunc_begin90:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	stp	x29, x30, [sp, #32]
	stp	x28, x27, [sp, #48]
	stp	x26, x25, [sp, #64]
	stp	x24, x23, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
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
	and	x9, x0, #0x1111111111111111
	and	x12, x1, #0x1111111111111111
	and	x14, x0, #0x2222222222222222
	and	x11, x1, #0x8888888888888888
	mul	x8, x12, x9
	and	x13, x0, #0x4444444444444444
	and	x17, x1, #0x4444444444444444
	and	x4, x1, #0x2222222222222222
	rbit	x1, x1
	mul	x10, x11, x14
	and	x19, x1, #0x1111111111111111
	and	x22, x1, #0x8888888888888888
	and	x25, x1, #0x4444444444444444
	and	x1, x1, #0x2222222222222222
	mul	x3, x4, x9
	mul	x5, x12, x14
	stp	x8, x10, [sp, #16]
	and	x10, x0, #0x8888888888888888
	rbit	x0, x0
	mul	x8, x17, x13
	and	x7, x0, #0x1111111111111111
	and	x21, x0, #0x2222222222222222
	and	x24, x0, #0x4444444444444444
	mul	x2, x4, x10
	and	x0, x0, #0x8888888888888888
	mul	x20, x19, x7
	str	x8, [sp, #8]
	mul	x8, x11, x13
	mul	x23, x22, x21
	mul	x26, x25, x24
	str	x8, [sp]
	ldp	x18, x8, [sp, #16]
	mul	x27, x1, x0
	mul	x28, x1, x7
	eor	x8, x18, x8
	ldp	x18, x6, [sp]
	mul	x29, x19, x21
	eor	x2, x6, x2
	eor	x8, x8, x2
	eor	x2, x3, x5
	eor	x3, x20, x23
	mul	x30, x22, x24
	eor	x5, x26, x27
	and	x8, x8, #0x1111111111111111
	eor	x3, x3, x5
	mul	x16, x25, x0
	eor	x5, x28, x29
	ldp	x28, x27, [sp, #48]
	mul	x6, x17, x10
	mul	x15, x25, x7
	eor	x16, x30, x16
	ldp	x29, x30, [sp, #32]
	mul	x25, x25, x21
	eor	x16, x5, x16
	eor	x18, x18, x6
	and	x16, x16, #0x2222222222222222
	mul	x21, x1, x21
	mul	x1, x1, x24
	mul	x24, x19, x24
	eor	x15, x15, x21
	mul	x7, x22, x7
	mul	x22, x22, x0
	mul	x0, x19, x0
	eor	x6, x7, x25
	ldp	x26, x25, [sp, #64]
	mul	x19, x17, x9
	eor	x5, x24, x22
	ldp	x22, x21, [sp, #96]
	mul	x17, x17, x14
	ldp	x24, x23, [sp, #80]
	eor	x0, x1, x0
	mul	x14, x4, x14
	mul	x4, x4, x13
	mul	x13, x12, x13
	eor	x14, x19, x14
	ldp	x20, x19, [sp, #112]
	mul	x9, x11, x9
	mul	x11, x11, x10
	mul	x10, x12, x10
	eor	x12, x15, x5
	eor	x15, x6, x0
	and	x0, x3, #0x1111111111111111
	and	x12, x12, #0x4444444444444444
	and	x15, x15, #0x8888888888888888
	orr	x12, x12, x15
	eor	x9, x9, x17
	eor	x15, x2, x18
	eor	x11, x13, x11
	orr	x13, x0, x16
	eor	x11, x14, x11
	orr	x12, x13, x12
	eor	x10, x4, x10
	rbit	x12, x12
	and	x11, x11, #0x4444444444444444
	eor	x9, x9, x10
	and	x10, x15, #0x2222222222222222
	and	x9, x9, #0x8888888888888888
	orr	x8, x8, x10
	lsr	x1, x12, #1
	orr	x9, x11, x9
	orr	x0, x8, x9
	add	sp, sp, #128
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
.Lfunc_end90:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field5clmul, .Lfunc_end90-_RNvNtCsemcRClSg8DH_9native_vm5field5clmul
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field5sum_e,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e,@function
_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e:
.Lfunc_begin91:
	.cfi_startproc
	cbz	x2, .LBB91_3
	stp	x22, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_remember_state
	cmp	x2, #4
	b.hs	.LBB91_4
	mov	x9, xzr
	mov	x10, xzr
	mov	x11, xzr
	mov	x8, xzr
	b	.LBB91_9
.LBB91_3:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w22
	stp	xzr, xzr, [x0]
	str	xzr, [x0, #16]
	ret
.LBB91_4:
	.cfi_restore_state
	ldp	x9, x11, [x1]
	and	x8, x2, #0x1c
	ldp	x10, x13, [x1, #48]
	cmp	x8, #4
	ldp	x16, x12, [x1, #16]
	ldp	x15, x18, [x1, #32]
	ldp	x3, x14, [x1, #64]
	ldp	x17, x4, [x1, #80]
	b.eq	.LBB91_8
	ldp	x5, x20, [x1, #96]
	cmp	x8, #8
	ldp	x21, x6, [x1, #112]
	eor	x9, x5, x9
	ldp	x7, x5, [x1, #144]
	eor	x12, x6, x12
	ldp	x6, x19, [x1, #160]
	eor	x11, x20, x11
	ldp	x20, x22, [x1, #176]
	eor	x10, x7, x10
	eor	x13, x5, x13
	eor	x16, x21, x16
	eor	x14, x19, x14
	ldp	x7, x19, [x1, #128]
	eor	x17, x20, x17
	eor	x3, x6, x3
	eor	x4, x22, x4
	eor	x15, x7, x15
	eor	x18, x19, x18
	b.eq	.LBB91_8
	ldp	x5, x20, [x1, #192]
	cmp	x8, #12
	ldp	x21, x6, [x1, #208]
	eor	x9, x5, x9
	ldp	x7, x5, [x1, #240]
	eor	x12, x6, x12
	ldp	x6, x19, [x1, #256]
	eor	x11, x20, x11
	ldp	x20, x22, [x1, #272]
	eor	x10, x7, x10
	eor	x13, x5, x13
	eor	x16, x21, x16
	eor	x14, x19, x14
	ldp	x7, x19, [x1, #224]
	eor	x17, x20, x17
	eor	x3, x6, x3
	eor	x4, x22, x4
	eor	x15, x7, x15
	eor	x18, x19, x18
	b.eq	.LBB91_8
	ldp	x5, x20, [x1, #288]
	ldp	x21, x6, [x1, #304]
	eor	x9, x5, x9
	ldp	x7, x5, [x1, #336]
	eor	x12, x6, x12
	eor	x11, x20, x11
	eor	x16, x21, x16
	ldp	x6, x20, [x1, #320]
	eor	x10, x7, x10
	ldp	x7, x19, [x1, #352]
	eor	x13, x5, x13
	eor	x15, x6, x15
	eor	x18, x20, x18
	eor	x14, x19, x14
	ldp	x19, x22, [x1, #368]
	eor	x3, x7, x3
	eor	x17, x19, x17
	eor	x4, x22, x4
.LBB91_8:
	eor	x16, x18, x16
	eor	x18, x4, x3
	eor	x11, x15, x11
	eor	x13, x17, x13
	eor	x12, x12, x9
	eor	x14, x14, x10
	cmp	x2, x8
	eor	x9, x18, x16
	eor	x10, x13, x11
	eor	x11, x14, x12
	b.eq	.LBB91_11
.LBB91_9:
	mov	w12, #24
	umaddl	x12, w8, w12, x1
	sub	x8, x2, x8
	add	x12, x12, #16
.LBB91_10:
	ldp	x13, x14, [x12, #-16]
	subs	x8, x8, #1
	ldr	x15, [x12], #24
	eor	x11, x13, x11
	eor	x10, x14, x10
	eor	x9, x15, x9
	b.ne	.LBB91_10
.LBB91_11:
	ldp	x20, x19, [sp, #16]
	ldp	x22, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	stp	x11, x10, [x0]
	str	x9, [x0, #16]
	ret
.Lfunc_end91:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e, .Lfunc_end91-_RNvNtCsemcRClSg8DH_9native_vm5field5sum_e
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field6powers,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field6powers,@function
_RNvNtCsemcRClSg8DH_9native_vm5field6powers:
.Lfunc_begin92:
	.cfi_startproc
	sub	sp, sp, #80
	.cfi_def_cfa_offset 80
	stp	x30, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	mov	w8, #1
	stp	xzr, xzr, [sp, #8]
	str	x8, [sp]
	cbz	x2, .LBB92_3
	add	x8, x2, x2, lsl #1
	mov	x20, x1
	mov	x19, x0
	lsl	x21, x8, #3
.LBB92_2:
	ldp	x8, x9, [sp]
	add	x0, sp, #24
	ldr	x10, [sp, #16]
	mov	x1, sp
	mov	x2, x19
	stp	x8, x9, [x20]
	str	x10, [x20, #16]
	add	x20, x20, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #24]
	subs	x21, x21, #24
	ldr	x10, [sp, #40]
	stp	x8, x9, [sp]
	str	x10, [sp, #16]
	b.ne	.LBB92_2
.LBB92_3:
	ldp	x20, x19, [sp, #64]
	ldp	x30, x21, [sp, #48]
	add	sp, sp, #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end92:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field6powers, .Lfunc_end92-_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field6prod_e,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e,@function
_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e:
.Lfunc_begin93:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	stp	x30, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	mov	x20, x1
	mov	x21, x2
	mov	x19, x0
	mov	w8, #1
	stp	xzr, x1, [sp, #48]
	add	x0, sp, #8
	add	x1, sp, #32
	mov	x2, x20
	stp	xzr, xzr, [sp, #16]
	str	x8, [sp, #8]
	stp	x8, xzr, [sp, #32]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #8]
	add	x0, sp, #8
	ldr	x10, [sp, #24]
	add	x1, sp, #32
	add	x2, x20, #24
	stp	x8, x9, [sp, #32]
	add	x8, x20, #24
	stp	x10, x8, [sp, #48]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	cmp	x21, #2
	b.eq	.LBB93_3
	ldp	x8, x9, [sp, #8]
	add	x0, sp, #8
	ldr	x10, [sp, #24]
	add	x1, sp, #32
	add	x2, x20, #48
	stp	x8, x9, [sp, #32]
	add	x8, x20, #48
	stp	x10, x8, [sp, #48]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	cmp	x21, #3
	b.eq	.LBB93_3
	ldp	x8, x9, [sp, #8]
	add	x2, x20, #72
	ldr	x10, [sp, #24]
	add	x0, sp, #8
	add	x1, sp, #32
	stp	x8, x9, [sp, #32]
	stp	x10, x2, [sp, #48]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
.LBB93_3:
	ldp	x8, x9, [sp, #8]
	ldr	x10, [sp, #24]
	ldp	x30, x21, [sp, #64]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	ldp	x20, x19, [sp, #80]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end93:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e, .Lfunc_end93-_RNvNtCsemcRClSg8DH_9native_vm5field6prod_e
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval:
.Lfunc_begin94:
	.cfi_startproc
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	str	x30, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	cmp	x4, x2
	mov	x19, x0
	mov	w8, #1
	csel	x22, x4, x2, lo
	stp	xzr, xzr, [sp, #16]
	str	x8, [sp, #8]
	cbz	x22, .LBB94_3
	mov	x20, x3
	mov	x21, x1
.LBB94_2:
	ldp	x8, x9, [sp, #8]
	add	x0, sp, #8
	ldr	x10, [sp, #24]
	add	x1, sp, #32
	add	x2, sp, #72
	stp	x8, x9, [sp, #32]
	ldp	x11, x8, [x21]
	ldp	x12, x9, [x20]
	stp	x10, x21, [sp, #48]
	eor	x11, x11, x12
	ldr	x12, [x20, #16]
	eor	x8, x9, x8
	eor	x10, x11, #0x1
	ldr	x11, [x21, #16]
	stp	x20, x10, [sp, #64]
	eor	x9, x12, x11
	stp	x8, x9, [sp, #80]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	subs	x22, x22, #1
	add	x21, x21, #24
	add	x20, x20, #24
	b.ne	.LBB94_2
.LBB94_3:
	ldp	x8, x9, [sp, #8]
	ldr	x10, [sp, #24]
	ldp	x22, x21, [sp, #112]
	ldr	x30, [sp, #96]
	str	x10, [x19, #16]
	stp	x8, x9, [x19]
	ldp	x20, x19, [sp, #128]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.Lfunc_end94:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval, .Lfunc_end94-_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field7ksquare,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare,@function
_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare:
.Lfunc_begin95:
	.cfi_startproc
	lsr	x8, x0, #32
	bfi	x0, x0, #16, #48
	orr	x8, x8, x8, lsl #16
	and	x9, x0, #0xffff0000ffff
	orr	x9, x9, x9, lsl #8
	and	x8, x8, #0xffff0000ffff
	orr	x8, x8, x8, lsl #8
	and	x9, x9, #0xff00ff00ff00ff
	orr	x9, x9, x9, lsl #4
	and	x8, x8, #0xff00ff00ff00ff
	orr	x8, x8, x8, lsl #4
	and	x9, x9, #0xf0f0f0f0f0f0f0f
	orr	x9, x9, x9, lsl #2
	and	x8, x8, #0xf0f0f0f0f0f0f0f
	orr	x8, x8, x8, lsl #2
	and	x9, x9, #0x3333333333333333
	orr	x9, x9, x9, lsl #1
	and	x8, x8, #0x3333333333333333
	orr	x8, x8, x8, lsl #1
	and	x9, x9, #0x5555555555555555
	and	x8, x8, #0x5555555555555555
	lsr	x10, x8, #61
	orr	x10, x10, x8, lsr #60
	eor	x8, x10, x8
	eor	x9, x9, x8, lsl #1
	eor	x9, x9, x8, lsl #3
	eor	x9, x9, x8, lsl #4
	eor	x0, x9, x8
	ret
.Lfunc_end95:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare, .Lfunc_end95-_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel,@function
_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel:
.Lfunc_begin96:
	.cfi_startproc
	sub	sp, sp, #128
	.cfi_def_cfa_offset 128
	stp	x29, x30, [sp, #32]
	stp	x28, x27, [sp, #48]
	stp	x26, x25, [sp, #64]
	stp	x24, x23, [sp, #80]
	stp	x22, x21, [sp, #96]
	stp	x20, x19, [sp, #112]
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
	mov	w8, #1
	lsl	x19, x8, x1
	cmp	x3, x19
	b.hs	.LBB96_2
.LBB96_1:
	mov	x23, xzr
	b	.LBB96_9
.LBB96_2:
	mov	x21, x2
	mov	w23, #1
	stp	xzr, xzr, [x2, #8]
	str	x23, [x2]
	cbz	x1, .LBB96_9
	mov	w8, #24
	mov	x20, x3
	mov	x22, x0
	madd	x25, x1, x8, x0
	mov	w23, #1
	mov	w26, #24
	mov	w27, #1
	b	.LBB96_5
.LBB96_4:
	add	x22, x22, #24
	lsl	x27, x27, #1
	cmp	x22, x25
	b.eq	.LBB96_9
.LBB96_5:
	subs	x8, x20, x27
	b.lo	.LBB96_1
	cmp	x8, x27
	csel	x28, x8, x27, lo
	cmp	x20, x27
	b.eq	.LBB96_4
	madd	x29, x27, x26, x21
	mov	x24, x21
.LBB96_8:
	add	x0, sp, #8
	mov	x1, x24
	mov	x2, x22
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #8]
	subs	x28, x28, #1
	ldr	x10, [sp, #24]
	stp	x8, x9, [x29]
	str	x10, [x29, #16]
	ldp	x9, x10, [x24]
	ldr	x12, [x24, #16]
	ldp	x11, x13, [x29, #8]
	add	x29, x29, #24
	eor	x8, x8, x9
	eor	x9, x11, x10
	stp	x8, x9, [x24]
	eor	x8, x13, x12
	str	x8, [x24, #16]
	add	x24, x24, #24
	b.ne	.LBB96_8
	b	.LBB96_4
.LBB96_9:
	mov	x0, x23
	mov	x1, x19
	ldp	x20, x19, [sp, #112]
	ldp	x22, x21, [sp, #96]
	ldp	x24, x23, [sp, #80]
	ldp	x26, x25, [sp, #64]
	ldp	x28, x27, [sp, #48]
	ldp	x29, x30, [sp, #32]
	add	sp, sp, #128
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
.Lfunc_end96:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel, .Lfunc_end96-_RNvNtCsemcRClSg8DH_9native_vm5field9eq_kernel
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval,@function
_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval:
.Lfunc_begin97:
	.cfi_startproc
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	stp	x30, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	mov	w8, #24
	lsl	x9, x2, #3
	mov	x19, x3
	madd	x8, x2, x8, x1
	mov	x20, x0
	stp	xzr, xzr, [x0, #8]
	sub	x21, x9, x2, lsl #5
	str	xzr, [x0]
	sub	x22, x8, #8
.LBB97_1:
	ldp	x23, x24, [x22, #-16]
	add	x0, sp, #8
	ldr	x25, [x22], #-24
	mov	x1, x20
	mov	x2, x19
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #8]
	adds	x21, x21, #24
	ldr	x10, [sp, #24]
	eor	x8, x8, x23
	eor	x9, x9, x24
	stp	x8, x9, [x20]
	eor	x8, x10, x25
	str	x8, [x20, #16]
	b.ne	.LBB97_1
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x30, x25, [sp, #32]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	ret
.Lfunc_end97:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval, .Lfunc_end97-_RNvNtCsemcRClSg8DH_9native_vm5field9poly_eval
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim:
.Lfunc_begin98:
	.cfi_startproc
	ldr	x8, [x0]
	cmp	x8, #159
	b.hi	.LBB98_3
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_remember_state
	mov	w9, #904
	mov	x19, x0
	mov	x20, x4
	madd	x21, x8, x9, x0
	str	x1, [x21, #8]!
	mov	x0, x21
	mov	x1, x2
	mov	x2, x3
	str	xzr, [x0, #8]!
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj24_E6extendB4_
	tbz	w0, #0, .LBB98_4
	ldp	x8, x9, [x20]
	mov	w0, #1
	ldr	x11, [x19]
	ldr	x10, [x20, #16]
	str	x8, [x21, #880]
	add	x8, x11, #1
	str	x9, [x21, #888]
	str	x10, [x21, #896]
	str	x8, [x19]
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.LBB98_3:
	mov	w0, wzr
	ret
.LBB98_4:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end98:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim, .Lfunc_end98-_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight:
.Lfunc_begin99:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #992
	.cfi_def_cfa_offset 1088
	mov	x23, x2
	mov	x24, x1
	str	x0, [sp, #8]
	add	x0, sp, #40
	mov	w1, wzr
	mov	w2, #864
	mov	x20, x5
	mov	x22, x4
	str	x3, [sp, #24]
	bl	memset
	cbz	x23, .LBB99_13
	add	x8, x23, x23, lsl #1
	mov	x9, x23
	lsl	x8, x8, #3
	str	x8, [sp, #32]
	add	x8, sp, #40
.LBB99_2:
	ldp	x10, x11, [x24]
	subs	x9, x9, #1
	ldr	x12, [x24, #16]
	add	x24, x24, #24
	stp	x10, x11, [x8]
	str	x12, [x8, #16]
	add	x8, x8, #24
	b.ne	.LBB99_2
	cmp	x22, x23
	mov	x26, xzr
	mov	x24, xzr
	csel	x8, x22, x23, lo
	mov	x23, xzr
	str	x8, [sp, #16]
	cbz	x22, .LBB99_10
	mov	x28, xzr
.LBB99_5:
	add	x8, x20, x28
	ldp	x27, x29, [sp, #16]
	ldp	x9, x10, [x8]
	add	x22, sp, #40
	ldr	x8, [x8, #16]
	str	x9, [sp, #904]
	str	x10, [sp, #912]
	str	x8, [sp, #920]
.LBB99_6:
	ldr	x8, [sp, #904]
	ldr	x9, [sp, #912]
	add	x0, sp, #904
	ldr	x10, [sp, #920]
	add	x1, sp, #928
	add	x2, sp, #968
	str	x8, [sp, #928]
	ldp	x11, x8, [x22]
	str	x9, [sp, #936]
	ldp	x12, x9, [x29]
	str	x10, [sp, #944]
	str	x22, [sp, #952]
	eor	x11, x11, x12
	ldr	x12, [x29, #16]
	eor	x8, x9, x8
	eor	x10, x11, #0x1
	ldr	x11, [x22, #16]
	str	x29, [sp, #960]
	str	x10, [sp, #968]
	eor	x9, x12, x11
	str	x8, [sp, #976]
	str	x9, [sp, #984]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	subs	x27, x27, #1
	add	x22, x22, #24
	add	x29, x29, #24
	b.ne	.LBB99_6
	ldr	x27, [sp, #904]
	ldr	x29, [sp, #912]
	add	x22, sp, #40
	ldr	x21, [sp, #920]
	ldr	x25, [sp, #32]
.LBB99_8:
	add	x0, sp, #928
	mov	x1, x22
	add	x19, x22, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	ldr	x8, [sp, #928]
	ldr	x9, [sp, #936]
	subs	x25, x25, #24
	ldr	x10, [sp, #944]
	stp	x8, x9, [x22]
	str	x10, [x22, #16]
	mov	x22, x19
	b.ne	.LBB99_8
	add	x28, x28, #24
	eor	x24, x27, x24
	eor	x26, x29, x26
	cmp	x28, #1536
	eor	x23, x21, x23
	b.ne	.LBB99_5
	b	.LBB99_15
.LBB99_10:
	add	x8, x20, x22
	ldr	x25, [sp, #32]
	add	x21, sp, #40
	ldp	x19, x27, [x8]
	ldr	x28, [x8, #16]
	str	x28, [sp, #920]
	str	x19, [sp, #904]
	str	x27, [sp, #912]
.LBB99_11:
	add	x0, sp, #928
	mov	x1, x21
	add	x29, x21, #24
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW6square
	ldr	x8, [sp, #928]
	ldr	x9, [sp, #936]
	subs	x25, x25, #24
	ldr	x10, [sp, #944]
	stp	x8, x9, [x21]
	str	x10, [x21, #16]
	mov	x21, x29
	b.ne	.LBB99_11
	add	x22, x22, #24
	eor	x24, x19, x24
	eor	x26, x27, x26
	cmp	x22, #1536
	eor	x23, x28, x23
	b.ne	.LBB99_10
	b	.LBB99_15
.LBB99_13:
	mov	x26, xzr
	mov	x24, xzr
	mov	x8, xzr
.LBB99_14:
	add	x9, x20, x8
	add	x8, x8, #24
	ldp	x11, x10, [x9, #8]
	ldr	x9, [x9]
	cmp	x8, #1536
	eor	x24, x9, x24
	eor	x26, x11, x26
	eor	x23, x10, x23
	b.ne	.LBB99_14
.LBB99_15:
	ldr	x9, [sp, #8]
	mov	w8, #1
	stp	x26, x23, [x9, #16]
	stp	x8, x24, [x9]
	add	sp, sp, #992
	.cfi_def_cfa_offset 96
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
.Lfunc_end99:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight, .Lfunc_end99-_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack:
.Lfunc_begin100:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	stp	x30, x21, [sp, #160]
	stp	x20, x19, [sp, #176]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_remember_state
	mov	x19, x2
	mov	x20, x0
	mov	x0, sp
	mov	x2, x3
	mov	x21, x1
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir6ladder
	ldr	x8, [sp]
	cbz	x8, .LBB100_2
	ldr	x8, [sp, #152]
	sub	x8, x8, #7
	cmn	x8, #6
	b.hs	.LBB100_3
.LBB100_2:
	ldp	x20, x19, [sp, #176]
	mov	w0, wzr
	ldp	x30, x21, [sp, #160]
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.LBB100_3:
	.cfi_restore_state
	ldp	x8, x9, [sp, #8]
	mov	w10, #1
	mov	x0, x20
	mov	x3, x19
	ldp	x20, x19, [sp, #176]
	subs	x11, x21, x8
	ldp	x30, x21, [sp, #160]
	lsl	x2, x10, x8
	csel	x8, xzr, x11, lo
	add	x1, x8, x9
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	b	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState15read_commitment
.Lfunc_end100:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack, .Lfunc_end100-_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight:
.Lfunc_begin101:
	.cfi_startproc
	str	x29, [sp, #-48]!
	.cfi_def_cfa_offset 48
	stp	x30, x21, [sp, #16]
	stp	x20, x19, [sp, #32]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_offset w29, -48
	sub	sp, sp, #1584
	.cfi_def_cfa_offset 1632
	mov	x8, x5
	ldr	xzr, [sp]
	mov	x19, x0
	mov	x5, sp
	mov	x0, x1
	mov	x1, x2
	mov	x2, x3
	mov	x3, x4
	mov	x4, x8
	mov	x20, x7
	mov	x21, x6
	stp	xzr, xzr, [sp]
	stp	xzr, xzr, [sp, #16]
	stp	xzr, xzr, [sp, #32]
	stp	xzr, xzr, [sp, #48]
	stp	xzr, xzr, [sp, #64]
	stp	xzr, xzr, [sp, #80]
	stp	xzr, xzr, [sp, #96]
	stp	xzr, xzr, [sp, #112]
	stp	xzr, xzr, [sp, #128]
	stp	xzr, xzr, [sp, #144]
	stp	xzr, xzr, [sp, #176]
	stp	xzr, xzr, [sp, #160]
	stp	xzr, xzr, [sp, #192]
	stp	xzr, xzr, [sp, #224]
	stp	xzr, xzr, [sp, #208]
	stp	xzr, xzr, [sp, #240]
	stp	xzr, xzr, [sp, #256]
	stp	xzr, xzr, [sp, #272]
	stp	xzr, xzr, [sp, #288]
	stp	xzr, xzr, [sp, #320]
	stp	xzr, xzr, [sp, #304]
	stp	xzr, xzr, [sp, #336]
	stp	xzr, xzr, [sp, #368]
	stp	xzr, xzr, [sp, #352]
	stp	xzr, xzr, [sp, #384]
	stp	xzr, xzr, [sp, #416]
	stp	xzr, xzr, [sp, #400]
	stp	xzr, xzr, [sp, #432]
	stp	xzr, xzr, [sp, #464]
	stp	xzr, xzr, [sp, #448]
	stp	xzr, xzr, [sp, #480]
	str	xzr, [sp, #520]
	stp	xzr, xzr, [sp, #504]
	str	xzr, [sp, #496]
	str	xzr, [sp, #544]
	str	xzr, [sp, #536]
	str	xzr, [sp, #528]
	str	xzr, [sp, #568]
	str	xzr, [sp, #560]
	str	xzr, [sp, #552]
	str	xzr, [sp, #592]
	str	xzr, [sp, #584]
	str	xzr, [sp, #576]
	str	xzr, [sp, #616]
	str	xzr, [sp, #608]
	str	xzr, [sp, #600]
	str	xzr, [sp, #640]
	str	xzr, [sp, #632]
	str	xzr, [sp, #624]
	str	xzr, [sp, #664]
	str	xzr, [sp, #656]
	str	xzr, [sp, #648]
	str	xzr, [sp, #688]
	str	xzr, [sp, #680]
	str	xzr, [sp, #672]
	str	xzr, [sp, #712]
	str	xzr, [sp, #704]
	str	xzr, [sp, #696]
	str	xzr, [sp, #736]
	str	xzr, [sp, #728]
	str	xzr, [sp, #720]
	str	xzr, [sp, #760]
	str	xzr, [sp, #752]
	str	xzr, [sp, #744]
	str	xzr, [sp, #784]
	str	xzr, [sp, #776]
	str	xzr, [sp, #768]
	str	xzr, [sp, #808]
	str	xzr, [sp, #800]
	str	xzr, [sp, #792]
	str	xzr, [sp, #832]
	str	xzr, [sp, #824]
	str	xzr, [sp, #816]
	str	xzr, [sp, #856]
	str	xzr, [sp, #848]
	str	xzr, [sp, #840]
	str	xzr, [sp, #880]
	str	xzr, [sp, #872]
	str	xzr, [sp, #864]
	str	xzr, [sp, #904]
	str	xzr, [sp, #896]
	str	xzr, [sp, #888]
	str	xzr, [sp, #928]
	str	xzr, [sp, #920]
	str	xzr, [sp, #912]
	str	xzr, [sp, #952]
	str	xzr, [sp, #944]
	str	xzr, [sp, #936]
	str	xzr, [sp, #976]
	str	xzr, [sp, #968]
	str	xzr, [sp, #960]
	str	xzr, [sp, #1000]
	str	xzr, [sp, #992]
	str	xzr, [sp, #984]
	str	xzr, [sp, #1024]
	str	xzr, [sp, #1016]
	str	xzr, [sp, #1008]
	str	xzr, [sp, #1048]
	str	xzr, [sp, #1040]
	str	xzr, [sp, #1032]
	str	xzr, [sp, #1072]
	str	xzr, [sp, #1064]
	str	xzr, [sp, #1056]
	str	xzr, [sp, #1096]
	str	xzr, [sp, #1088]
	str	xzr, [sp, #1080]
	str	xzr, [sp, #1120]
	str	xzr, [sp, #1112]
	str	xzr, [sp, #1104]
	str	xzr, [sp, #1144]
	str	xzr, [sp, #1136]
	str	xzr, [sp, #1128]
	str	xzr, [sp, #1168]
	str	xzr, [sp, #1160]
	str	xzr, [sp, #1152]
	str	xzr, [sp, #1192]
	str	xzr, [sp, #1184]
	str	xzr, [sp, #1176]
	str	xzr, [sp, #1216]
	str	xzr, [sp, #1208]
	str	xzr, [sp, #1200]
	str	xzr, [sp, #1240]
	str	xzr, [sp, #1232]
	str	xzr, [sp, #1224]
	str	xzr, [sp, #1264]
	str	xzr, [sp, #1256]
	str	xzr, [sp, #1248]
	str	xzr, [sp, #1288]
	str	xzr, [sp, #1280]
	str	xzr, [sp, #1272]
	str	xzr, [sp, #1312]
	str	xzr, [sp, #1304]
	str	xzr, [sp, #1296]
	str	xzr, [sp, #1336]
	str	xzr, [sp, #1328]
	str	xzr, [sp, #1320]
	str	xzr, [sp, #1360]
	str	xzr, [sp, #1352]
	str	xzr, [sp, #1344]
	str	xzr, [sp, #1384]
	str	xzr, [sp, #1376]
	str	xzr, [sp, #1368]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1400]
	str	xzr, [sp, #1392]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1448]
	str	xzr, [sp, #1440]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1504]
	str	xzr, [sp, #1496]
	str	xzr, [sp, #1488]
	str	xzr, [sp, #1528]
	str	xzr, [sp, #1520]
	str	xzr, [sp, #1512]
	str	xzr, [sp, #1552]
	str	xzr, [sp, #1544]
	str	xzr, [sp, #1536]
	str	xzr, [sp, #1576]
	str	xzr, [sp, #1568]
	str	xzr, [sp, #1560]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point
	cmp	x0, #1
	mov	x8, xzr
	b.ne	.LBB101_2
	mov	x2, x1
	add	x0, x19, #8
	mov	x1, sp
	mov	x3, x21
	mov	x4, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7eq_eval
	mov	w8, #1
.LBB101_2:
	str	x8, [x19]
	add	sp, sp, #1584
	.cfi_def_cfa_offset 48
	ldp	x20, x19, [sp, #32]
	ldp	x30, x21, [sp, #16]
	ldr	x29, [sp], #48
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end101:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight, .Lfunc_end101-_RNvNtCsemcRClSg8DH_9native_vm5stack13column_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight:
.Lfunc_begin102:
	.cfi_startproc
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	str	x30, [sp, #80]
	stp	x24, x23, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -64
	mov	w8, #24
	cmp	x1, x7
	mov	w9, #8
	madd	x8, x1, x8, x6
	mov	x23, x3
	csel	x24, x1, x7, lo
	mov	x22, x4
	mov	x19, x0
	mov	x0, sp
	mov	x20, x6
	mov	x21, x5
	csel	x3, x9, x8, hi
	subs	x8, x7, x1
	lsr	x9, x2, x1
	csel	x4, xzr, x8, lo
	cmp	x1, #63
	csel	x2, xzr, x9, hi
	mov	x1, x4
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field10eq_eval_fnNCNvMNtB4_7programNtBP_7Program8evaluate0EB4_
	add	x0, sp, #24
	mov	x1, x23
	mov	x2, x22
	mov	x3, x20
	mov	x4, x24
	mov	x5, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack11ring_weight
	ldr	x8, [sp, #24]
	cbz	x8, .LBB102_2
	ldp	x8, x9, [sp, #32]
	add	x0, x19, #8
	ldr	x10, [sp, #48]
	mov	x1, sp
	add	x2, sp, #56
	stp	x8, x9, [sp, #56]
	str	x10, [sp, #72]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	mov	w8, #1
.LBB102_2:
	str	x8, [x19]
	ldp	x20, x19, [sp, #128]
	ldp	x22, x21, [sp, #112]
	ldr	x30, [sp, #80]
	ldp	x24, x23, [sp, #96]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.Lfunc_end102:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight, .Lfunc_end102-_RNvNtCsemcRClSg8DH_9native_vm5stack17ring_claim_weight
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood,@function
_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood:
.Lfunc_begin103:
	.cfi_startproc
	cmp	x1, #30
	b.hi	.LBB103_3
	sub	sp, sp, #96
	.cfi_def_cfa_offset 96
	str	x30, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -32
	.cfi_remember_state
	mov	x19, x2
	mov	x2, x1
	mov	x20, x0
	mov	x1, x19
	str	x2, [x1], #8
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState17sample_challenges
	add	x0, sp, #8
	mov	x1, x20
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState11read_scalar
	ldr	x8, [sp, #8]
	cbz	x8, .LBB103_4
	ldp	x8, x9, [sp, #16]
	mov	w0, #1
	ldr	x10, [sp, #32]
	stp	x8, x9, [sp, #40]
	str	x10, [sp, #56]
	str	x8, [x19, #728]
	str	x9, [x19, #736]
	str	x10, [x19, #744]
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #64]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.LBB103_3:
	mov	w0, wzr
	ret
.LBB103_4:
	.cfi_restore_state
	mov	w0, wzr
	ldp	x20, x19, [sp, #80]
	ldr	x30, [sp, #64]
	add	sp, sp, #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.Lfunc_end103:
	.size	_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood, .Lfunc_end103-_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f,@function
_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f:
.Lfunc_begin104:
	.cfi_startproc
	sub	sp, sp, #400
	.cfi_def_cfa_offset 400
	stp	x29, x30, [sp, #304]
	stp	x28, x27, [sp, #320]
	stp	x26, x25, [sp, #336]
	stp	x24, x23, [sp, #352]
	stp	x22, x21, [sp, #368]
	stp	x20, x19, [sp, #384]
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
	add	x8, sp, #96
	mov	x19, x0
	adrp	x1, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.5
	add	x1, x1, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.5
	add	x0, x8, #16
	mov	w2, #192
	bl	memcpy
	ldp	x17, x11, [x19, #96]
	ldr	x23, [x19, #192]
	ldp	x12, x9, [x19, #48]
	str	x19, [sp, #16]
	ldp	x10, x0, [x19, #80]
	ldp	x16, x8, [x19, #64]
	ldp	x3, x21, [x19, #160]
	ldp	x2, x1, [x19, #128]
	stp	x9, x8, [sp, #56]
	ldp	x9, x8, [x19, #16]
	ldp	x7, x26, [x19, #176]
	ldp	x6, x25, [x19, #112]
	stp	x11, x9, [sp, #80]
	mov	w9, #16
	str	x8, [sp, #72]
	ldp	x4, x22, [x19, #144]
	ldp	x27, x11, [x19]
	ldp	x18, x5, [x19, #32]
.LBB104_1:
	eor	x20, x10, x25
	eor	x28, x3, x27
	eor	x29, x0, x2
	eor	x30, x21, x11
	str	x17, [sp, #24]
	eor	x20, x20, x28
	eor	x28, x29, x30
	eor	x29, x17, x1
	mov	x17, x16
	mov	x14, x2
	ldp	x2, x16, [sp, #64]
	ldr	x15, [sp, #88]
	mov	x13, x0
	eor	x8, x22, x23
	mov	x0, x23
	mov	x23, x7
	mov	x24, x22
	eor	x30, x7, x15
	eor	x19, x2, x6
	mov	x7, x1
	ldr	x1, [sp, #80]
	mov	x22, x21
	ldr	x21, [sp, #56]
	eor	x29, x29, x30
	eor	x8, x19, x8
	eor	x28, x28, x12
	eor	x19, x17, x1
	eor	x30, x4, x26
	eor	x8, x8, x18
	eor	x29, x29, x21
	eor	x20, x20, x5
	eor	x19, x19, x30
	eor	x30, x8, x28, ror #63
	eor	x8, x29, x8, ror #63
	eor	x19, x19, x16
	eor	x29, x20, x29, ror #63
	eor	x28, x28, x19, ror #63
	eor	x20, x19, x20, ror #63
	eor	x19, x25, x30
	eor	x25, x3, x30
	eor	x3, x16, x8
	ldr	x16, [sp, #24]
	str	x19, [sp, #48]
	eor	x19, x13, x29
	eor	x13, x14, x29
	eor	x14, x22, x29
	eor	x27, x27, x30
	eor	x5, x5, x30
	eor	x10, x10, x30
	str	x14, [sp, #32]
	eor	x14, x15, x28
	eor	x15, x18, x20
	eor	x2, x2, x20
	eor	x16, x16, x28
	eor	x18, x1, x8
	eor	x30, x6, x20
	eor	x4, x4, x8
	eor	x6, x24, x20
	eor	x20, x0, x20
	eor	x12, x12, x29
	str	x14, [sp, #40]
	eor	x14, x21, x28
	eor	x21, x17, x8
	eor	x22, x7, x28
	eor	x8, x26, x8
	ror	x7, x15, #37
	ror	x15, x16, #21
	ror	x26, x18, #39
	ror	x16, x4, #43
	ror	x18, x20, #50
	eor	x11, x11, x29
	eor	x28, x23, x28
	ror	x12, x12, #20
	ror	x1, x11, #63
	ror	x24, x3, #36
	ror	x23, x5, #28
	ror	x3, x14, #58
	ror	x14, x2, #44
	ror	x13, x13, #19
	ror	x2, x28, #3
	bic	x11, x16, x15
	bic	x5, x18, x16
	ror	x10, x10, #61
	bic	x29, x15, x12
	eor	x20, x11, x12
	eor	x11, x5, x15
	bic	x15, x27, x18
	bic	x12, x12, x27
	str	x11, [sp, #88]
	eor	x11, x15, x16
	bic	x16, x24, x2
	eor	x18, x12, x18
	bic	x12, x2, x13
	str	x11, [sp, #72]
	eor	x16, x16, x13
	bic	x13, x13, x10
	eor	x11, x12, x10
	bic	x10, x10, x14
	ror	x4, x25, #46
	ror	x12, x6, #56
	eor	x5, x10, x24
	bic	x10, x14, x24
	str	x11, [sp, #56]
	eor	x11, x13, x14
	eor	x10, x10, x2
	bic	x13, x1, x4
	ror	x8, x8, #8
	str	x10, [sp, #64]
	bic	x10, x4, x12
	eor	x13, x13, x12
	eor	x17, x10, x26
	bic	x10, x26, x3
	ror	x14, x22, #49
	str	x13, [sp, #80]
	bic	x12, x12, x26
	ror	x13, x19, #54
	eor	x15, x10, x1
	bic	x10, x3, x1
	eor	x0, x12, x3
	bic	x12, x7, x8
	eor	x6, x10, x4
	bic	x10, x8, x14
	eor	x4, x12, x14
	bic	x12, x14, x13
	eor	x1, x10, x13
	bic	x10, x13, x23
	ldp	x3, x13, [sp, #40]
	ldr	x14, [sp, #32]
	eor	x2, x12, x23
	add	x12, sp, #96
	eor	x25, x10, x7
	bic	x10, x23, x7
	ldr	x12, [x12, x9]
	ror	x13, x13, #23
	ror	x14, x14, #62
	ror	x24, x21, #9
	ror	x21, x30, #25
	ror	x19, x3, #2
	eor	x22, x10, x8
	bic	x8, x14, x13
	eor	x10, x12, x27
	add	x9, x9, #8
	bic	x12, x21, x24
	eor	x7, x8, x21
	bic	x8, x13, x21
	eor	x3, x12, x19
	eor	x21, x8, x24
	bic	x8, x24, x19
	bic	x12, x19, x14
	cmp	x9, #208
	eor	x23, x8, x14
	eor	x26, x12, x13
	mov	x12, x11
	mov	x11, x20
	eor	x27, x29, x10
	mov	x10, x15
	b.ne	.LBB104_1
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #64]
	ldp	x20, x19, [sp, #384]
	stp	x16, x9, [x8, #64]
	ldp	x29, x30, [sp, #304]
	stp	x10, x0, [x8, #80]
	ldp	x10, x9, [sp, #80]
	stp	x6, x25, [x8, #112]
	stp	x4, x22, [x8, #144]
	stp	x11, x9, [x8, #8]
	ldr	x9, [sp, #72]
	stp	x3, x21, [x8, #160]
	ldp	x22, x21, [sp, #368]
	stp	x7, x26, [x8, #176]
	ldp	x26, x25, [sp, #336]
	str	x23, [x8, #192]
	ldp	x24, x23, [sp, #352]
	stp	x9, x18, [x8, #24]
	ldr	x9, [sp, #56]
	str	x27, [x8]
	ldp	x28, x27, [sp, #320]
	stp	x17, x10, [x8, #96]
	stp	x2, x1, [x8, #128]
	stp	x5, x12, [x8, #40]
	str	x9, [x8, #56]
	add	sp, sp, #400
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
.Lfunc_end104:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f, .Lfunc_end104-_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair,@function
_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair:
.Lfunc_begin105:
	.cfi_startproc
	sub	sp, sp, #80
	.cfi_def_cfa_offset 80
	.cfi_offset w30, -16
	ldp	x8, x9, [x1]
	stp	x8, x9, [sp]
	ldp	x8, x10, [x1, #16]
	mov	x1, sp
	stp	x8, x10, [sp, #16]
	ldp	x8, x9, [x2]
	stp	x8, x9, [sp, #32]
	ldp	x8, x10, [x2, #16]
	str	x8, [sp, #48]
	stp	x10, x30, [sp, #56]
	bl	_RINvNtCsemcRClSg8DH_9native_vm6keccak15keccak256_wordsNCNvB2_10hash_words0EB4_
	ldr	x30, [sp, #64]
	add	sp, sp, #80
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	ret
.Lfunc_end105:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair, .Lfunc_end105-_RNvNtCsemcRClSg8DH_9native_vm6keccak9hash_pair
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms:
.Lfunc_begin106:
	.cfi_startproc
	cmp	x0, #720
	b.hi	.LBB106_2
	adrp	x8, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.20
	add	x8, x8, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20
	adrp	x11, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.21
	add	x11, x11, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21
	add	x8, x8, x0, lsl #4
	ldp	x9, x8, [x8]
	add	x10, x8, x9
	cmp	x10, x9
	add	x9, x11, x9, lsl #5
	mov	w11, #1096
	ccmp	x10, x11, #2, hs
	mov	w10, #8
	csel	x1, x8, xzr, lo
	csel	x0, x9, x10, lo
	ret
.LBB106_2:
	mov	x1, xzr
	mov	w0, #8
	ret
.Lfunc_end106:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms, .Lfunc_end106-_RNvNtCsemcRClSg8DH_9native_vm6layout10form_terms
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point:
.Lfunc_begin107:
	.cfi_startproc
	stp	x30, x19, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	subs	x9, x4, x0
	mov	x8, x2
	csel	x2, xzr, x9, lo
	mov	x9, xzr
	add	x19, x2, x3
	cmp	x19, #66
	ccmp	x19, x3, #0, ls
	b.lo	.LBB107_4
	mov	w9, #24
	madd	x9, x3, x9, x5
	cbz	x3, .LBB107_3
.LBB107_2:
	ldp	x10, x11, [x8]
	subs	x3, x3, #1
	ldr	x12, [x8, #16]
	add	x8, x8, #24
	stp	x10, x11, [x5]
	str	x12, [x5, #16]
	add	x5, x5, #24
	b.ne	.LBB107_2
.LBB107_3:
	lsr	x8, x1, x0
	cmp	x0, #63
	mov	x1, x9
	csel	x0, xzr, x8, hi
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field14selector_point
	mov	w9, #1
.LBB107_4:
	mov	x0, x9
	mov	x1, x19
	ldp	x30, x19, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end107:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point, .Lfunc_end107-_RNvNtCsemcRClSg8DH_9native_vm6layout11stack_point
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout:
.Lfunc_begin108:
	.cfi_startproc
	sub	x8, x0, #1
	eor	x9, x0, x8
	cmp	x9, x8
	b.ls	.LBB108_10
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #1712
	.cfi_def_cfa_offset 1808
	.cfi_remember_state
	ldr	xzr, [sp]
	mov	x21, x2
	mov	x19, x1
	mov	x22, x3
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	sub	x20, x0, #5
	sub	x8, x19, #1
	cmn	x20, #5
	ccmp	x8, #29, #2, ls
	b.hi	.LBB108_11
	ldr	x28, [x21]
	mov	w8, #1073741824
	cmp	x28, x8
	b.hi	.LBB108_11
	ldr	x27, [x21, #8]
	mov	w8, #1
	movk	w8, #16384, lsl #16
	cmp	x27, x8
	b.hs	.LBB108_11
	ldr	x26, [x21, #16]
	cmp	x26, x8
	b.hs	.LBB108_11
	ldr	x25, [x21, #24]
	cmp	x25, x8
	b.hs	.LBB108_11
	ldr	x24, [x21, #32]
	cmp	x24, x8
	b.hs	.LBB108_11
	ldr	x23, [x21, #40]
	cmp	x20, #30
	ccmp	x23, x8, #2, ls
	b.hs	.LBB108_11
	subs	x8, x28, #1
	mov	x21, x22
	stp	x19, x20, [x22]
	csel	x0, xzr, x8, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	subs	x8, x27, #1
	str	x0, [x21, #32]!
	csel	x0, xzr, x8, lo
	str	x28, [x21, #48]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	subs	x8, x26, #1
	str	x0, [x21, #8]
	csel	x0, xzr, x8, lo
	str	x27, [x21, #56]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	subs	x8, x25, #1
	str	x0, [x21, #16]
	csel	x0, xzr, x8, lo
	str	x26, [x21, #64]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	subs	x8, x24, #1
	str	x0, [x21, #24]
	csel	x0, xzr, x8, lo
	str	x25, [x21, #72]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	subs	x8, x23, #1
	str	x0, [x21, #32]
	csel	x0, xzr, x8, lo
	str	x24, [x21, #80]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	mov	w8, #9
	cmp	x0, #9
	mov	x1, x19
	csel	x8, x0, x8, hi
	add	x0, sp, #8
	mov	x2, x20
	mov	x3, x21
	str	x8, [x21, #40]
	str	x23, [x21, #88]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas
	add	x0, sp, #1688
	add	x1, sp, #8
	add	x2, x21, #96
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of
	ldr	x0, [sp, #1688]
	cbz	x0, .LBB108_12
	ldr	x8, [sp, #1696]
	ldr	x9, [sp, #1704]
	stp	x8, x9, [x22, #16]
	b	.LBB108_12
.LBB108_10:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w22
	.cfi_same_value w23
	.cfi_same_value w24
	.cfi_same_value w25
	.cfi_same_value w26
	.cfi_same_value w27
	.cfi_same_value w28
	.cfi_same_value w30
	.cfi_same_value w29
	mov	w0, wzr
	ret
.LBB108_11:
	.cfi_restore_state
	mov	w0, wzr
.LBB108_12:
	add	sp, sp, #1712
	.cfi_def_cfa_offset 96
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
.Lfunc_end108:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout, .Lfunc_end108-_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas:
.Lfunc_begin109:
	.cfi_startproc
	ldp	x9, x8, [x3, #32]
	ldr	x10, [x3]
	stp	x1, x1, [x0]
	stp	x10, x10, [x0, #48]
	add	x11, x8, #6
	stp	x10, x10, [x0, #64]
	stp	x2, x11, [x0, #32]
	ldr	x11, [x3, #8]
	stp	x10, x10, [x0, #80]
	stp	x10, x10, [x0, #96]
	stp	x10, x10, [x0, #112]
	stp	x10, x10, [x0, #128]
	stp	x10, x10, [x0, #144]
	stp	x10, x11, [x0, #160]
	stp	x11, x11, [x0, #176]
	stp	x11, x11, [x0, #192]
	stp	x11, x11, [x0, #208]
	stp	x11, x11, [x0, #224]
	stp	x11, x11, [x0, #240]
	stp	x11, x11, [x0, #256]
	stp	x11, x11, [x0, #272]
	ldp	x10, x11, [x3, #16]
	stp	x1, x1, [x0, #16]
	stp	x10, x10, [x0, #288]
	stp	x10, x10, [x0, #304]
	stp	x10, x10, [x0, #320]
	stp	x10, x10, [x0, #336]
	stp	x11, x11, [x0, #352]
	stp	x11, x11, [x0, #368]
	stp	x11, x11, [x0, #384]
	stp	x11, x11, [x0, #400]
	stp	x11, x11, [x0, #416]
	stp	x11, x11, [x0, #432]
	stp	x11, x11, [x0, #448]
	stp	x11, x9, [x0, #464]
	stp	x9, x9, [x0, #480]
	stp	x9, x9, [x0, #496]
	str	x9, [x0, #512]
	str	x9, [x0, #520]
	str	x9, [x0, #528]
	str	x9, [x0, #536]
	str	x9, [x0, #544]
	str	x9, [x0, #552]
	str	x9, [x0, #560]
	str	x9, [x0, #568]
	str	x9, [x0, #576]
	str	x8, [x0, #584]
	str	x8, [x0, #592]
	str	x8, [x0, #600]
	str	x8, [x0, #608]
	str	x8, [x0, #616]
	str	x8, [x0, #624]
	str	x8, [x0, #632]
	str	x8, [x0, #640]
	str	x8, [x0, #648]
	str	x8, [x0, #656]
	str	x8, [x0, #664]
	str	x8, [x0, #672]
	str	x8, [x0, #680]
	str	x8, [x0, #688]
	str	x8, [x0, #696]
	str	x8, [x0, #704]
	str	x8, [x0, #712]
	str	x8, [x0, #720]
	str	x8, [x0, #728]
	str	x8, [x0, #736]
	str	x8, [x0, #744]
	str	x8, [x0, #752]
	str	x8, [x0, #760]
	str	x8, [x0, #768]
	str	x8, [x0, #776]
	str	x8, [x0, #784]
	str	x8, [x0, #792]
	str	x8, [x0, #800]
	str	x8, [x0, #808]
	str	x8, [x0, #816]
	str	x8, [x0, #824]
	str	x8, [x0, #832]
	str	x8, [x0, #840]
	str	x8, [x0, #848]
	str	x8, [x0, #856]
	str	x8, [x0, #864]
	str	x8, [x0, #872]
	str	x8, [x0, #880]
	str	x8, [x0, #888]
	str	x8, [x0, #896]
	str	x8, [x0, #904]
	str	x8, [x0, #912]
	str	x8, [x0, #920]
	str	x8, [x0, #928]
	str	x8, [x0, #936]
	str	x8, [x0, #944]
	str	x8, [x0, #952]
	str	x8, [x0, #960]
	str	x8, [x0, #968]
	str	x8, [x0, #976]
	str	x8, [x0, #984]
	str	x8, [x0, #992]
	str	x8, [x0, #1000]
	str	x8, [x0, #1008]
	str	x8, [x0, #1016]
	str	x8, [x0, #1024]
	str	x8, [x0, #1032]
	str	x8, [x0, #1040]
	str	x8, [x0, #1048]
	str	x8, [x0, #1056]
	str	x8, [x0, #1064]
	str	x8, [x0, #1072]
	str	x8, [x0, #1080]
	str	x8, [x0, #1088]
	str	x8, [x0, #1096]
	str	x8, [x0, #1104]
	str	x8, [x0, #1112]
	str	x8, [x0, #1120]
	str	x8, [x0, #1128]
	str	x8, [x0, #1136]
	str	x8, [x0, #1144]
	str	x8, [x0, #1152]
	str	x8, [x0, #1160]
	str	x8, [x0, #1168]
	str	x8, [x0, #1176]
	str	x8, [x0, #1184]
	str	x8, [x0, #1192]
	str	x8, [x0, #1200]
	str	x8, [x0, #1208]
	str	x8, [x0, #1216]
	str	x8, [x0, #1224]
	str	x8, [x0, #1232]
	str	x8, [x0, #1240]
	str	x8, [x0, #1248]
	str	x8, [x0, #1256]
	str	x8, [x0, #1264]
	str	x8, [x0, #1272]
	str	x8, [x0, #1280]
	str	x8, [x0, #1288]
	str	x8, [x0, #1296]
	str	x8, [x0, #1304]
	str	x8, [x0, #1312]
	str	x8, [x0, #1320]
	str	x8, [x0, #1328]
	str	x8, [x0, #1336]
	str	x8, [x0, #1344]
	str	x8, [x0, #1352]
	str	x8, [x0, #1360]
	str	x8, [x0, #1368]
	str	x8, [x0, #1376]
	str	x8, [x0, #1384]
	str	x8, [x0, #1392]
	str	x8, [x0, #1400]
	str	x8, [x0, #1408]
	str	x8, [x0, #1416]
	str	x8, [x0, #1424]
	str	x8, [x0, #1432]
	str	x8, [x0, #1440]
	str	x8, [x0, #1448]
	str	x8, [x0, #1456]
	str	x8, [x0, #1464]
	str	x8, [x0, #1472]
	str	x8, [x0, #1480]
	str	x8, [x0, #1488]
	str	x8, [x0, #1496]
	str	x8, [x0, #1504]
	str	x8, [x0, #1512]
	str	x8, [x0, #1520]
	str	x8, [x0, #1528]
	str	x8, [x0, #1536]
	str	x8, [x0, #1544]
	str	x8, [x0, #1552]
	str	x8, [x0, #1560]
	str	x8, [x0, #1568]
	str	x8, [x0, #1576]
	str	x8, [x0, #1584]
	str	x8, [x0, #1592]
	str	x8, [x0, #1600]
	str	x8, [x0, #1608]
	str	x8, [x0, #1616]
	str	x8, [x0, #1624]
	str	x8, [x0, #1632]
	str	x8, [x0, #1640]
	str	x8, [x0, #1648]
	str	x8, [x0, #1656]
	str	x8, [x0, #1664]
	str	x8, [x0, #1672]
	ret
.Lfunc_end109:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas, .Lfunc_end109-_RNvNtCsemcRClSg8DH_9native_vm6layout13column_kappas
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13constraints_w,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13constraints_w,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13constraints_w:
.Lfunc_begin110:
	.cfi_startproc
	cmp	x0, #4
	b.ne	.LBB110_5
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	str	x30, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -48
	.cfi_remember_state
	mov	x19, x3
	cmp	x2, #5
	b.ls	.LBB110_6
	ldp	x8, x9, [x1, #120]
	cmp	x2, #12
	ldr	x10, [x1, #136]
	stp	x8, x9, [sp, #72]
	str	x10, [sp, #88]
	b.ls	.LBB110_7
	ldp	x8, x9, [x1, #288]
	cmp	x2, #13
	ldr	x10, [x1, #304]
	stp	x8, x9, [sp, #48]
	str	x10, [sp, #64]
	b.ne	.LBB110_9
	mov	x20, xzr
	mov	x21, xzr
	mov	x22, xzr
	b	.LBB110_8
.LBB110_5:
	.cfi_def_cfa wsp, 0
	.cfi_same_value w19
	.cfi_same_value w20
	.cfi_same_value w21
	.cfi_same_value w22
	.cfi_same_value w30
	mov	x0, xzr
	ret
.LBB110_6:
	.cfi_restore_state
	.cfi_remember_state
	stp	xzr, xzr, [sp, #80]
	str	xzr, [sp, #72]
.LBB110_7:
	mov	x20, xzr
	mov	x21, xzr
	mov	x22, xzr
	stp	xzr, xzr, [sp, #56]
	str	xzr, [sp, #48]
.LBB110_8:
	add	x0, sp, #24
	add	x1, sp, #72
	add	x2, sp, #48
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #24]
	mov	x0, sp
	ldr	x10, [sp, #40]
	add	x1, sp, #72
	add	x2, sp, #24
	str	x22, [sp, #40]
	eor	x8, x8, x20
	eor	x9, x9, x21
	stp	x8, x9, [x19]
	eor	x8, x10, x22
	eor	x9, x20, #0x1
	str	x8, [x19, #16]
	stp	x9, x21, [sp, #24]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp]
	mov	w0, #2
	ldr	x10, [sp, #16]
	ldp	x22, x21, [sp, #112]
	ldr	x30, [sp, #96]
	stp	x8, x9, [x19, #24]
	str	x10, [x19, #40]
	ldp	x20, x19, [sp, #128]
	add	sp, sp, #144
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	ret
.LBB110_9:
	.cfi_restore_state
	ldp	x20, x21, [x1, #312]
	ldr	x22, [x1, #328]
	b	.LBB110_8
.Lfunc_end110:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13constraints_w, .Lfunc_end110-_RNvNtCsemcRClSg8DH_9native_vm6layout13constraints_w
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of:
.Lfunc_begin111:
	.cfi_startproc
	stp	x29, x30, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x26, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -72
	.cfi_offset w29, -80
	sub	sp, sp, #1, lsl #12
	.cfi_def_cfa_offset 4176
	ldr	xzr, [sp], #-176
	.cfi_def_cfa_offset 4352
	mov	x22, x2
	mov	x20, x1
	mov	x19, x0
	mov	x0, sp
	mov	w1, wzr
	mov	w2, #864
	mov	x23, sp
	bl	memset
	add	x0, sp, #864
	mov	w1, wzr
	mov	w2, #864
	add	x26, sp, #864
	bl	memset
	mov	x21, xzr
	mov	x8, xzr
	mov	w9, #1680
	adrp	x24, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.22
	add	x24, x24, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22
	adrp	x25, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.23
	add	x25, x25, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.23
	b	.LBB111_2
.LBB111_1:
	subs	x9, x9, #8
	add	x8, x8, #1
	b.eq	.LBB111_6
.LBB111_2:
	ldrb	w10, [x24, x8]
	cmp	w10, #255
	b.ne	.LBB111_1
	ldrb	w10, [x25, x8]
	cbnz	w10, .LBB111_1
	cmp	x21, #108
	b.hs	.LBB111_29
	ldr	x10, [x20, x8, lsl #3]
	str	x8, [x23, x21, lsl #3]
	str	x10, [x26, x21, lsl #3]
	add	x21, x21, #1
	b	.LBB111_1
.LBB111_6:
	add	x0, sp, #1728
	mov	w1, wzr
	mov	w2, #864
	bl	memset
	cmp	x21, #109
	b.hs	.LBB111_29
	add	x0, sp, #864
	add	x2, sp, #1728
	mov	x1, x21
	mov	w3, #108
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets
	cmp	x0, #1
	b.ne	.LBB111_29
	mov	x23, x1
	add	x0, sp, #2592
	mov	w1, wzr
	mov	w2, #1680
	add	x26, sp, #2592
	bl	memset
	cbz	x21, .LBB111_13
	add	x8, sp, #1728
	mov	x9, sp
	mov	x10, x21
.LBB111_10:
	ldr	x11, [x9], #8
	cmp	x11, #210
	b.hs	.LBB111_29
	ldr	x12, [x8], #8
	subs	x10, x10, #1
	str	x12, [x26, x11, lsl #3]
	b.ne	.LBB111_10
	ldr	x8, [sp, #2632]
	b	.LBB111_14
.LBB111_13:
	mov	x8, xzr
.LBB111_14:
	mov	x9, xzr
	add	x10, x22, #16
	b	.LBB111_16
.LBB111_15:
	add	x9, x9, #1
	stp	xzr, xzr, [x10, #-16]
	cmp	x9, #210
	str	xzr, [x10], #24
	b.eq	.LBB111_22
.LBB111_16:
	ldrb	w12, [x24, x9]
	ldr	x11, [x20, x9, lsl #3]
	cmp	x12, #255
	b.eq	.LBB111_20
	cmp	x11, #64
	b.hs	.LBB111_29
	lsl	x12, x12, x11
	adds	x12, x8, x12
	b.hs	.LBB111_29
	mov	w13, #1
	add	x9, x9, #1
	stp	x13, x11, [x10, #-16]
	cmp	x9, #210
	str	x12, [x10], #24
	b.ne	.LBB111_16
	b	.LBB111_22
.LBB111_20:
	ldrb	w12, [x25, x9]
	tbnz	w12, #0, .LBB111_15
	ldr	x12, [x26, x9, lsl #3]
	mov	w13, #1
	add	x9, x9, #1
	stp	x13, x11, [x10, #-16]
	cmp	x9, #210
	str	x12, [x10], #24
	b.ne	.LBB111_16
.LBB111_22:
	cmp	x23, #16
	mov	w8, #16
	lsl	x10, x21, #3
	mov	x9, xzr
	csel	x8, x23, x8, hi
	add	x11, sp, #864
	mov	w12, #1
.LBB111_23:
	cbz	x10, .LBB111_26
	ldr	x13, [x11], #8
	cmp	x13, #64
	b.hs	.LBB111_29
	lsl	x13, x12, x13
	sub	x10, x10, #8
	adds	x9, x13, x9
	b.lo	.LBB111_23
	b	.LBB111_29
.LBB111_26:
	sub	x10, x8, #6
	cmp	x10, #64
	b.hs	.LBB111_29
	mov	x11, #-1
	lsl	x11, x11, x10
	mvn	x11, x11
	adds	x9, x9, x11
	b.hs	.LBB111_29
	lsr	x9, x9, x10
	stp	x8, x9, [x19, #8]
	mov	w9, #1
	str	x9, [x19]
	b	.LBB111_30
.LBB111_29:
	str	xzr, [x19]
.LBB111_30:
	add	sp, sp, #1, lsl #12
	.cfi_def_cfa_offset 256
	add	sp, sp, #176
	.cfi_def_cfa_offset 80
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x26, x25, [sp, #16]
	ldp	x29, x30, [sp], #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end111:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of, .Lfunc_end111-_RNvNtCsemcRClSg8DH_9native_vm6layout13placements_of
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets:
.Lfunc_begin112:
	.cfi_startproc
	cmp	x3, x1
	b.hs	.LBB112_2
	mov	x0, xzr
	ret
.LBB112_2:
	stp	x29, x30, [sp, #-64]!
	.cfi_def_cfa_offset 64
	stp	x24, x23, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -56
	.cfi_offset w29, -64
	sub	sp, sp, #864
	.cfi_def_cfa_offset 928
	.cfi_remember_state
	mov	x20, x2
	mov	x21, x1
	mov	x22, x0
	mov	x0, sp
	mov	w1, wzr
	mov	w2, #864
	mov	x19, x3
	mov	x24, sp
	bl	memset
	lsl	x23, x21, #3
	cbz	x21, .LBB112_5
	sub	x8, x23, #8
	mov	x11, sp
	cmp	x8, #23
	b.hi	.LBB112_6
	mov	x8, xzr
	mov	x9, sp
	b	.LBB112_9
.LBB112_5:
	mov	x0, sp
	mov	x1, xzr
	mov	x2, x22
	mov	x3, xzr
	b	.LBB112_12
.LBB112_6:
	lsr	x8, x8, #3
	mov	w12, #1
	add	x10, x8, #1
	and	x8, x10, #0x3ffffffffffffffc
	add	x9, x11, x8, lsl #3
	add	x11, x11, #16
.LBB112_7:
	sub	x13, x12, #1
	add	x14, x12, #3
	add	x15, x12, #2
	stp	x13, x12, [x11, #-16]
	add	x13, x12, #1
	cmp	x14, x8
	add	x12, x12, #4
	stp	x13, x15, [x11], #32
	b.ne	.LBB112_7
	cmp	x10, x8
	b.eq	.LBB112_11
.LBB112_9:
	add	x10, x24, x23
.LBB112_10:
	str	x8, [x9], #8
	cmp	x9, x10
	add	x8, x8, #1
	b.ne	.LBB112_10
.LBB112_11:
	mov	x0, sp
	mov	x1, x21
	mov	x2, x22
	mov	x3, x21
.LBB112_12:
	bl	_RINvNtCsemcRClSg8DH_9native_vm6layout14insertion_sortNCNvB2_13stack_offsetss_0EB4_
	mov	x8, xzr
	mov	x9, sp
	mov	w10, #1
	b	.LBB112_15
.LBB112_13:
	mov	x11, xzr
.LBB112_14:
	lsl	x11, x10, x11
	sub	x23, x23, #8
	adds	x8, x11, x8
	b.hs	.LBB112_19
.LBB112_15:
	cbz	x23, .LBB112_20
	ldr	x11, [x9], #8
	cmp	x11, x19
	b.hs	.LBB112_19
	cmp	x11, x21
	str	x8, [x20, x11, lsl #3]
	b.hs	.LBB112_13
	ldr	x11, [x22, x11, lsl #3]
	cmp	x11, #63
	b.ls	.LBB112_14
.LBB112_19:
	mov	x0, xzr
	add	sp, sp, #864
	.cfi_def_cfa_offset 64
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
.LBB112_20:
	.cfi_restore_state
	subs	x8, x8, #1
	csel	x0, xzr, x8, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field10bit_length
	mov	x1, x0
	mov	w0, #1
	add	sp, sp, #864
	.cfi_def_cfa_offset 64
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
.Lfunc_end112:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets, .Lfunc_end112-_RNvNtCsemcRClSg8DH_9native_vm6layout13stack_offsets
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes:
.Lfunc_begin113:
	.cfi_startproc
	sub	sp, sp, #288
	.cfi_def_cfa_offset 288
	str	x29, [sp, #240]
	stp	x30, x21, [sp, #256]
	stp	x20, x19, [sp, #272]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_offset w29, -48
	.cfi_remember_state
	mov	x19, x2
	mov	x20, x1
	mov	x21, x0
	mov	x0, sp
	mov	w1, wzr
	mov	w2, #192
	bl	memset
	mov	x1, sp
	mov	x0, x21
	mov	w2, #8
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	cbz	w0, .LBB113_12
	ldp	x8, x9, [sp, #8]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #32]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #56]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #80]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #104]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #128]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #152]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldp	x8, x9, [sp, #176]
	orr	x8, x8, x9
	cbnz	x8, .LBB113_12
	ldr	x8, [sp, #24]
	ldr	x9, [sp, #48]
	ldr	x10, [sp, #72]
	ldr	x21, [sp, #168]
	ldr	x1, [sp]
	stp	x8, x9, [sp, #192]
	ldr	x8, [sp, #96]
	ldr	x9, [sp, #120]
	sub	x11, x21, #1
	stp	x10, x8, [sp, #208]
	ldr	x10, [sp, #144]
	cmp	x11, #3
	stp	x9, x10, [sp, #224]
	b.hi	.LBB113_13
	add	x2, sp, #192
	mov	x0, x20
	mov	x3, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout12build_layout
	cbz	w0, .LBB113_13
	ldr	x8, [x19, #16]
	sub	x8, x8, #16
	cmp	x8, #15
	cset	w0, lo
	mov	x1, x21
	ldp	x20, x19, [sp, #272]
	ldp	x30, x21, [sp, #256]
	ldr	x29, [sp, #240]
	add	sp, sp, #288
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB113_12:
	.cfi_restore_state
	.cfi_remember_state
	mov	x0, xzr
	mov	x1, x21
	ldp	x20, x19, [sp, #272]
	ldp	x30, x21, [sp, #256]
	ldr	x29, [sp, #240]
	add	sp, sp, #288
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB113_13:
	.cfi_restore_state
	mov	x0, xzr
	mov	x1, x21
	ldp	x20, x19, [sp, #272]
	ldp	x30, x21, [sp, #256]
	ldr	x29, [sp, #240]
	add	sp, sp, #288
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end113:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes, .Lfunc_end113-_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate,@function
_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate:
.Lfunc_begin114:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	stp	x29, x30, [sp, #96]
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
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	str	x0, [sp, #8]
	cbz	x2, .LBB114_7
	mov	x20, x4
	mov	x21, x3
	mov	x22, x2
	mov	x23, x1
	mov	x24, xzr
	mov	x25, xzr
	mov	x26, xzr
	mov	x27, xzr
	mov	w29, #24
	b	.LBB114_3
.LBB114_2:
	ldp	x8, x9, [sp, #16]
	add	x27, x27, #1
	ldr	x10, [sp, #32]
	cmp	x27, x22
	eor	x26, x8, x26
	eor	x25, x9, x25
	eor	x24, x10, x24
	b.eq	.LBB114_8
.LBB114_3:
	add	x8, x23, x27, lsl #5
	mov	w12, #2
	ldrh	w19, [x8]
	add	x9, x8, #2
	ldp	x10, x11, [x8, #8]
	ldr	x8, [x8, #24]
	cmp	w19, #2
	csel	x28, x12, x9, hi
	tst	w19, #0x7fff
	str	x8, [sp, #32]
	ccmp	w19, #2, #2, ne
	stp	x10, x11, [sp, #16]
	b.ls	.LBB114_5
	b	.LBB114_2
.LBB114_4:
	umaddl	x8, w8, w29, x21
	ldp	x9, x10, [x8]
	ldr	x8, [x8, #16]
	str	x8, [sp, #88]
	stp	x9, x10, [sp, #72]
	add	x0, sp, #16
	add	x1, sp, #40
	add	x2, sp, #72
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	subs	x19, x19, #1
	b.eq	.LBB114_2
.LBB114_5:
	ldr	x10, [sp, #32]
	stp	x10, x28, [sp, #56]
	ldrh	w8, [x28], #2
	ldp	x9, x10, [sp, #16]
	cmp	x20, x8
	stp	x9, x10, [sp, #40]
	b.hi	.LBB114_4
	stp	xzr, xzr, [sp, #80]
	str	xzr, [sp, #72]
	add	x0, sp, #16
	add	x1, sp, #40
	add	x2, sp, #72
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	subs	x19, x19, #1
	b.ne	.LBB114_5
	b	.LBB114_2
.LBB114_7:
	mov	x24, xzr
	mov	x25, xzr
	mov	x26, xzr
.LBB114_8:
	ldr	x8, [sp, #8]
	ldp	x20, x19, [sp, #176]
	ldp	x22, x21, [sp, #160]
	stp	x26, x25, [x8]
	ldp	x26, x25, [sp, #128]
	str	x24, [x8, #16]
	ldp	x24, x23, [sp, #144]
	ldp	x28, x27, [sp, #112]
	ldp	x29, x30, [sp, #96]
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
	.cfi_restore w29
	ret
.Lfunc_end114:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate, .Lfunc_end114-_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase:
.Lfunc_begin115:
	.cfi_startproc
	sub	sp, sp, #224
	.cfi_def_cfa_offset 224
	stp	x30, x23, [sp, #176]
	stp	x22, x21, [sp, #192]
	stp	x20, x19, [sp, #208]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w30, -48
	mov	x22, x0
	mov	x21, x1
	add	x0, sp, #8
	mov	x1, x22
	mov	x19, x3
	mov	x20, x2
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	add	x0, sp, #32
	mov	w1, wzr
	mov	w2, #120
	add	x23, sp, #32
	bl	memset
	add	x0, sp, #8
	add	x1, sp, #32
	mov	w2, #5
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field6powers
	add	x8, x20, #35, lsl #12
	add	x0, sp, #152
	add	x1, x23, #48
	add	x3, x8, #576
	mov	w2, #3
	mov	w4, #3
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	add	x1, x21, #32
	add	x3, sp, #32
	add	x4, x23, #48
	add	x5, sp, #152
	mov	x0, x22
	mov	x2, x20
	mov	x6, x19
	bl	_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck
	ldp	x20, x19, [sp, #208]
	ldp	x22, x21, [sp, #192]
	ldp	x30, x23, [sp, #176]
	add	sp, sp, #224
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w30
	ret
.Lfunc_end115:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase, .Lfunc_end115-_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms:
.Lfunc_begin116:
	.cfi_startproc
	sub	sp, sp, #384
	.cfi_def_cfa_offset 384
	stp	x29, x30, [sp, #288]
	stp	x28, x27, [sp, #304]
	stp	x26, x25, [sp, #320]
	stp	x24, x23, [sp, #336]
	stp	x22, x21, [sp, #352]
	stp	x20, x19, [sp, #368]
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
	ldp	x8, x27, [sp, #384]
	adrp	x19, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.12+8
	add	x19, x19, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12+8
	mov	x20, x7
	mov	x25, xzr
	mov	x21, xzr
	mov	x24, xzr
	mov	x23, xzr
	mov	w28, #240
	mov	x26, x19
	stp	x4, x5, [sp, #40]
	stp	x2, x3, [sp, #24]
	str	x1, [sp, #56]
	str	x0, [sp, #16]
	stp	x8, x6, [sp, #80]
.LBB116_1:
	ldr	x29, [x26], #40
	cmp	x29, #138
	b.hs	.LBB116_6
	ldr	x0, [sp, #56]
	add	x1, x27, #736
	mov	x2, x29
	str	x29, [x27, #728]
	bl	_RNvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB5_6TState12read_scalars
	cbz	w0, .LBB116_6
	ldur	x0, [x19, #-8]
	add	x1, x27, #736
	add	x3, sp, #96
	mov	x2, x29
	stp	x24, x23, [sp, #64]
	stp	xzr, xzr, [sp, #128]
	stp	xzr, xzr, [sp, #112]
	stp	xzr, xzr, [sp, #96]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout13constraints_w
	ldr	x8, [sp, #24]
	mov	w9, #24
	cmp	x25, #2
	madd	x8, x25, x9, x8
	mov	w23, #8
	ldr	x19, [x19, #8]
	mov	x4, x0
	add	x0, sp, #144
	add	x3, sp, #96
	csel	x1, x23, x8, hi
	mov	w8, #2
	subs	x8, x8, x25
	csel	x8, xzr, x8, lo
	cmp	x19, x8
	csel	x2, x19, x8, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	ldr	x8, [x20]
	add	x9, x20, #8
	add	x0, sp, #264
	add	x3, x27, #736
	mov	x4, x29
	cmp	x8, #248
	csel	x1, x9, x23, lo
	csel	x2, x8, xzr, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	ldp	x8, x9, [sp, #264]
	add	x0, sp, #264
	ldr	x10, [x20, #7912]
	ldr	x11, [sp, #280]
	add	x3, x27, #736
	mov	x4, x29
	stp	x8, x9, [sp, #168]
	mov	w8, #7920
	cmp	x10, #248
	add	x8, x20, x8
	csel	x2, x10, xzr, lo
	str	x11, [sp, #184]
	csel	x1, x8, x23, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	ldp	x8, x9, [sp, #264]
	add	x22, sp, #168
	ldr	x10, [x20, #15824]
	ldr	x11, [sp, #280]
	add	x0, sp, #264
	add	x3, x27, #736
	mov	x4, x29
	stp	x8, x9, [x22, #24]
	mov	w8, #15832
	cmp	x10, #248
	add	x8, x20, x8
	csel	x2, x10, xzr, lo
	stur	x11, [x22, #40]
	csel	x1, x8, x23, lo
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout8evaluate
	ldp	x8, x9, [sp, #264]
	add	x0, sp, #264
	ldp	x23, x24, [sp, #144]
	add	x3, sp, #168
	ldr	x1, [sp, #32]
	ldr	x29, [sp, #160]
	mov	w2, #3
	stp	x8, x9, [x22, #48]
	ldr	x8, [sp, #280]
	mov	w4, #3
	stur	x8, [x22, #64]
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field3dot
	ldp	x8, x9, [sp, #264]
	add	x0, sp, #264
	ldr	x10, [sp, #280]
	ldr	x22, [sp, #80]
	add	x2, sp, #240
	eor	x8, x8, x23
	eor	x9, x9, x24
	mov	x1, x22
	stp	x8, x9, [sp, #240]
	eor	x8, x10, x29
	str	x8, [sp, #256]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldr	x9, [sp, #88]
	ldp	x29, x23, [sp, #264]
	ldr	x24, [sp, #280]
	mov	x0, x27
	str	xzr, [x27]
	ldr	x8, [x9], #8
	str	x9, [sp, #88]
	ldp	x1, x9, [sp, #40]
	cmp	x8, x9
	csel	x2, x8, x9, lo
	bl	_RNvMNtCsemcRClSg8DH_9native_vm3bufINtB2_3BufNtNtB4_5field2EWKj1e_E6extendB4_
	tbz	w0, #0, .LBB116_6
	eor	x21, x24, x21
	ldr	x24, [sp, #64]
	mov	w8, #23736
	add	x25, x19, x25
	subs	x28, x28, #40
	add	x27, x27, #4024
	eor	x24, x23, x24
	ldr	x23, [sp, #72]
	add	x22, x22, #24
	add	x20, x20, x8
	mov	x19, x26
	str	x22, [sp, #80]
	eor	x23, x29, x23
	b.ne	.LBB116_1
	ldr	x9, [sp, #16]
	mov	w8, #1
	stp	x24, x21, [x9, #16]
	stp	x8, x23, [x9]
	b	.LBB116_7
.LBB116_6:
	ldr	x8, [sp, #16]
	str	xzr, [x8]
.LBB116_7:
	ldp	x20, x19, [sp, #368]
	ldp	x22, x21, [sp, #352]
	ldp	x24, x23, [sp, #336]
	ldp	x26, x25, [sp, #320]
	ldp	x28, x27, [sp, #304]
	ldp	x29, x30, [sp, #288]
	add	sp, sp, #384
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
.Lfunc_end116:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms, .Lfunc_end116-_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights:
.Lfunc_begin117:
	.cfi_startproc
	sub	sp, sp, #368
	.cfi_def_cfa_offset 368
	stp	x29, x30, [sp, #272]
	stp	x28, x27, [sp, #288]
	stp	x26, x25, [sp, #304]
	stp	x24, x23, [sp, #320]
	stp	x22, x21, [sp, #336]
	stp	x20, x19, [sp, #352]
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
	mov	w8, #1
	str	x0, [sp, #16]
	stp	xzr, xzr, [sp, #88]
	stp	x3, x8, [sp, #72]
	stp	xzr, xzr, [sp, #112]
	str	x8, [sp, #104]
	stp	x8, xzr, [sp, #128]
	stp	xzr, xzr, [sp, #160]
	stp	xzr, x8, [sp, #144]
	stp	x8, xzr, [sp, #176]
	stp	xzr, xzr, [sp, #208]
	stp	xzr, x8, [sp, #192]
	cbz	x5, .LBB117_6
	mov	w8, #24
	ldp	x10, x11, [x1]
	madd	x9, x5, x8, x4
	ldp	x8, x29, [x1, #32]
	mov	x20, x4
	mov	x22, xzr
	add	x19, sp, #80
	add	x21, x2, #16
	stp	x10, x9, [sp, #56]
	ldp	x9, x10, [x1, #16]
	stp	x9, x11, [sp, #40]
	stp	x8, x10, [sp, #24]
	b	.LBB117_4
.LBB117_2:
	ldp	x8, x9, [x21, #-16]
	ldr	x10, [x21]
	eor	x26, x10, x23
	eor	x8, x8, #0x1
	eor	x25, x9, x24
.LBB117_3:
	ldr	x27, [x20], #24
	ldr	x9, [sp, #56]
	add	x0, sp, #224
	add	x1, sp, #80
	add	x2, sp, #248
	cmp	x22, x9
	eor	x28, x8, x27
	csel	x8, x28, x27, lo
	csel	x9, x25, x24, lo
	stp	x8, x9, [sp, #248]
	csel	x8, x26, x23, lo
	str	x8, [sp, #264]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	add	x0, sp, #224
	ldr	x10, [sp, #240]
	add	x1, x19, #24
	add	x2, sp, #248
	stp	x8, x9, [sp, #80]
	ldr	x8, [sp, #48]
	str	x10, [sp, #96]
	cmp	x22, x8
	csel	x8, x28, x27, lo
	csel	x9, x25, x24, lo
	stp	x8, x9, [sp, #248]
	csel	x8, x26, x23, lo
	str	x8, [sp, #264]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	add	x0, sp, #224
	ldr	x10, [sp, #240]
	add	x1, x19, #48
	add	x2, sp, #248
	stp	x8, x9, [x19, #24]
	ldr	x8, [sp, #40]
	stur	x10, [x19, #40]
	cmp	x22, x8
	csel	x8, x28, x27, lo
	csel	x9, x25, x24, lo
	stp	x8, x9, [sp, #248]
	csel	x8, x26, x23, lo
	str	x8, [sp, #264]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	add	x0, sp, #224
	ldr	x10, [sp, #240]
	add	x1, x19, #72
	add	x2, sp, #248
	stp	x8, x9, [x19, #48]
	ldr	x8, [sp, #32]
	stur	x10, [x19, #64]
	cmp	x22, x8
	csel	x8, x28, x27, lo
	csel	x9, x25, x24, lo
	stp	x8, x9, [sp, #248]
	csel	x8, x26, x23, lo
	str	x8, [sp, #264]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	add	x0, sp, #224
	ldr	x10, [sp, #240]
	add	x1, x19, #96
	add	x2, sp, #248
	stp	x8, x9, [x19, #72]
	ldr	x8, [sp, #24]
	stur	x10, [x19, #88]
	cmp	x22, x8
	csel	x8, x28, x27, lo
	csel	x9, x25, x24, lo
	stp	x8, x9, [sp, #248]
	csel	x8, x26, x23, lo
	str	x8, [sp, #264]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	cmp	x22, x29
	ldr	x10, [sp, #240]
	add	x0, sp, #224
	add	x1, x19, #120
	add	x2, sp, #248
	stp	x8, x9, [x19, #96]
	csel	x8, x28, x27, lo
	csel	x9, x25, x24, lo
	stp	x8, x9, [sp, #248]
	csel	x8, x26, x23, lo
	stur	x10, [x19, #112]
	str	x8, [sp, #264]
	bl	_RNvMNtCsemcRClSg8DH_9native_vm5fieldNtB2_2EW3mul
	ldp	x8, x9, [sp, #224]
	add	x21, x21, #24
	ldr	x10, [sp, #240]
	add	x22, x22, #1
	stp	x8, x9, [x19, #120]
	ldr	x8, [sp, #64]
	stur	x10, [x19, #136]
	cmp	x20, x8
	b.eq	.LBB117_6
.LBB117_4:
	ldp	x24, x23, [x20, #8]
	ldr	x8, [sp, #72]
	cmp	x22, x8
	b.lo	.LBB117_2
	mov	w8, #1
	mov	x25, x24
	mov	x26, x23
	b	.LBB117_3
.LBB117_6:
	ldr	x0, [sp, #16]
	add	x1, sp, #80
	mov	w2, #144
	bl	memcpy
	ldp	x20, x19, [sp, #352]
	ldp	x22, x21, [sp, #336]
	ldp	x24, x23, [sp, #320]
	ldp	x26, x25, [sp, #304]
	ldp	x28, x27, [sp, #288]
	ldp	x29, x30, [sp, #272]
	add	sp, sp, #368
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
.Lfunc_end117:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights, .Lfunc_end117-_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck:
.Lfunc_begin118:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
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
	sub	sp, sp, #928
	.cfi_def_cfa_offset 1024
	ldp	x8, x9, [x1]
	mov	x19, x1
	mov	x20, x2
	mov	x23, x0
	add	x0, sp, #32
	mov	w2, #720
	mov	x24, x6
	mov	x26, x5
	cmp	x9, x8
	mov	x21, x4
	mov	x22, x3
	csel	x8, x9, x8, hi
	ldp	x10, x9, [x1, #16]
	cmp	x10, x8
	csel	x8, x10, x8, hi
	cmp	x9, x8
	csel	x8, x9, x8, hi
	ldp	x10, x9, [x1, #32]
	mov	w1, wzr
	cmp	x10, x8
	csel	x8, x10, x8, hi
	cmp	x9, x8
	csel	x25, x9, x8, hi
	bl	memset
	cmp	x25, #30
	mov	w0, wzr
	b.hi	.LBB118_8
	add	x0, sp, #752
	add	x4, sp, #32
	mov	x1, x23
	mov	x2, x26
	mov	w3, #4
	mov	x5, x25
	bl	_RINvMs0_NtCsemcRClSg8DH_9native_vm10transcriptNtB6_6TState8sumcheckNCNvB2_14sumcheck_plain0EB8_
	ldr	x8, [sp, #752]
	cbz	x8, .LBB118_7
	lsr	x8, x25, #1
	cbz	x8, .LBB118_5
	mov	w9, #24
	add	x10, sp, #32
	madd	x9, x25, x9, x10
	add	x10, x10, #16
	sub	x9, x9, #8
.LBB118_4:
	ldp	x11, x12, [x9, #-16]
	sub	x8, x8, #1
	ldp	x13, x14, [x10, #-16]
	stp	x11, x12, [x10, #-16]
	ldr	x11, [x10]
	ldr	x12, [x9]
	stp	x13, x14, [x9, #-16]
	str	x11, [x9], #-24
	str	x12, [x10], #24
	cbnz	x8, .LBB118_4
.LBB118_5:
	add	x8, x20, #32, lsl #12
	add	x9, x20, #34, lsl #12
	mov	w10, #8
	ldr	x8, [x8, #11344]
	add	x9, x9, #3160
	ldr	x26, [sp, #760]
	ldr	x27, [sp, #768]
	ldr	x28, [sp, #776]
	add	x0, sp, #752
	cmp	x8, #64
	add	x4, sp, #32
	mov	x1, x19
	csel	x2, x9, x10, lo
	csel	x3, x8, xzr, lo
	mov	x5, x25
	add	x29, sp, #752
	bl	_RNvNtCsemcRClSg8DH_9native_vm6tables13table_weights
	add	x0, sp, #896
	add	x4, sp, #32
	mov	x1, x23
	mov	x2, x22
	mov	x3, x21
	mov	x5, x25
	mov	x6, x19
	mov	x7, x20
	stp	x29, x24, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_terms
	ldr	w8, [sp, #896]
	tbz	w8, #0, .LBB118_7
	ldr	x8, [sp, #904]
	ldr	x9, [sp, #912]
	ldr	x10, [sp, #920]
	cmp	x8, x26
	ccmp	x9, x27, #0, eq
	ccmp	x10, x28, #0, eq
	cset	w0, eq
	b	.LBB118_8
.LBB118_7:
	mov	w0, wzr
.LBB118_8:
	add	sp, sp, #928
	.cfi_def_cfa_offset 96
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
.Lfunc_end118:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck, .Lfunc_end118-_RNvNtCsemcRClSg8DH_9native_vm6tables14table_sumcheck
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables18public_input_phase,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables18public_input_phase,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables18public_input_phase:
.Lfunc_begin119:
	.cfi_startproc
	str	x29, [sp, #-48]!
	.cfi_def_cfa_offset 48
	stp	x30, x21, [sp, #16]
	stp	x20, x19, [sp, #32]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_offset w29, -48
	sub	sp, sp, #848
	.cfi_def_cfa_offset 896
	.cfi_remember_state
	mov	x20, x1
	mov	x1, x0
	add	x0, sp, #8
	mov	x19, x3
	mov	x21, x2
	bl	_RNvMNtCsemcRClSg8DH_9native_vm10transcriptNtB2_7SpongeW7squeeze
	add	x8, sp, #32
	mov	w1, wzr
	mov	w2, #720
	add	x0, x8, #24
	bl	memset
	mov	x0, x20
	mov	x1, xzr
	bl	_RNvMs2_NtCsemcRClSg8DH_9native_vm6layoutNtB5_7LayoutW9placement
	cmp	x0, #1
	csinc	x20, x0, xzr, hi
	cmp	x0, #31
	b.hi	.LBB119_5
	ldp	x8, x9, [sp, #8]
	add	x0, sp, #776
	ldr	x10, [sp, #24]
	add	x2, sp, #800
	add	x4, sp, #8
	mov	w1, #2
	mov	w3, #2
	mov	w5, #1
	stp	x8, x9, [sp, #32]
	ldr	x8, [x21]
	str	x10, [sp, #48]
	str	x8, [sp, #800]
	ldr	x8, [x21, #16]
	str	xzr, [sp, #808]
	str	xzr, [sp, #816]
	str	x8, [sp, #824]
	str	xzr, [sp, #832]
	str	xzr, [sp, #840]
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	add	x2, sp, #32
	add	x4, sp, #776
	mov	x0, x19
	mov	x1, xzr
	mov	x3, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB119_4
	ldr	x8, [x21, #8]
	add	x0, sp, #776
	add	x2, sp, #800
	add	x4, sp, #8
	mov	w1, #2
	mov	w3, #2
	str	x8, [sp, #800]
	ldr	x8, [x21, #24]
	mov	w5, #1
	str	xzr, [sp, #808]
	str	xzr, [sp, #816]
	str	x8, [sp, #824]
	str	xzr, [sp, #832]
	str	xzr, [sp, #840]
	bl	_RINvNtCsemcRClSg8DH_9native_vm5field19multilinear_eval_byNCNvB2_16multilinear_eval0EB4_
	add	x2, sp, #32
	add	x4, sp, #776
	mov	x0, x19
	mov	w1, #1
	mov	x3, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB119_4
	adrp	x4, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.0
	add	x4, x4, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.0
	add	x2, sp, #32
	mov	x0, x19
	mov	w1, #2
	mov	x3, x20
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
.LBB119_4:
	add	sp, sp, #848
	.cfi_def_cfa_offset 48
	ldp	x20, x19, [sp, #32]
	ldp	x30, x21, [sp, #16]
	ldr	x29, [sp], #48
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB119_5:
	.cfi_restore_state
	mov	w0, wzr
	add	sp, sp, #848
	.cfi_def_cfa_offset 48
	ldp	x20, x19, [sp, #32]
	ldp	x30, x21, [sp, #16]
	ldr	x29, [sp], #48
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end119:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables18public_input_phase, .Lfunc_end119-_RNvNtCsemcRClSg8DH_9native_vm6tables18public_input_phase
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims,@function
_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims:
.Lfunc_begin120:
	.cfi_startproc
	str	x30, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x26, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w30, -80
	ldr	x9, [x0, #728]
	mov	w8, #8
	mov	x19, x1
	mov	x20, x0
	adrp	x25, .Lanon.a75d6d9e6a8990b4224ef13f18552af8.23
	add	x25, x25, :lo12:.Lanon.a75d6d9e6a8990b4224ef13f18552af8.23
	add	x10, x9, x9, lsl #1
	cmp	x9, #138
	add	x9, x0, #736
	csel	x21, x9, x8, lo
	lsl	x10, x10, #3
	csel	x26, x10, xzr, lo
	cbz	x26, .LBB120_6
	mov	x8, x20
	mov	w10, #8
	mov	w24, #6
	ldr	x9, [x8], #8
	cmp	x9, #31
	csel	x22, x8, x10, lo
	csel	x23, x9, xzr, lo
	b	.LBB120_4
.LBB120_2:
	mov	x0, x19
	mov	x1, x24
	mov	x2, x22
	mov	x3, x23
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB120_37
.LBB120_3:
	subs	x26, x26, #24
	add	x21, x21, #24
	add	x24, x24, #1
	b.eq	.LBB120_6
.LBB120_4:
	sub	x8, x24, #6
	cmp	x8, #203
	b.hi	.LBB120_2
	ldrb	w8, [x25, x24]
	tbz	w8, #0, .LBB120_2
	b	.LBB120_3
.LBB120_6:
	ldr	x8, [x20, #4752]
	mov	w10, #4760
	add	x9, x8, x8, lsl #1
	cmp	x8, #138
	add	x8, x20, x10
	mov	w10, #8
	lsl	x9, x9, #3
	csel	x21, x8, x10, lo
	csel	x26, x9, xzr, lo
	cbz	x26, .LBB120_12
	ldr	x8, [x20, #4024]
	add	x9, x20, #4032
	mov	w10, #8
	mov	w24, #21
	cmp	x8, #31
	csel	x22, x9, x10, lo
	csel	x23, x8, xzr, lo
	b	.LBB120_10
.LBB120_8:
	mov	x0, x19
	mov	x1, x24
	mov	x2, x22
	mov	x3, x23
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB120_37
.LBB120_9:
	subs	x26, x26, #24
	add	x21, x21, #24
	add	x24, x24, #1
	b.eq	.LBB120_12
.LBB120_10:
	sub	x8, x24, #21
	cmp	x8, #188
	b.hi	.LBB120_8
	ldrb	w8, [x25, x24]
	tbz	w8, #0, .LBB120_8
	b	.LBB120_9
.LBB120_12:
	ldr	x8, [x20, #8776]
	mov	w10, #8784
	add	x9, x8, x8, lsl #1
	cmp	x8, #138
	add	x8, x20, x10
	mov	w10, #8
	lsl	x9, x9, #3
	csel	x21, x8, x10, lo
	csel	x26, x9, xzr, lo
	cbz	x26, .LBB120_18
	ldr	x8, [x20, #8048]
	mov	w9, #8056
	mov	w10, #8
	add	x9, x20, x9
	mov	w24, #36
	cmp	x8, #31
	csel	x22, x9, x10, lo
	csel	x23, x8, xzr, lo
	b	.LBB120_16
.LBB120_14:
	mov	x0, x19
	mov	x1, x24
	mov	x2, x22
	mov	x3, x23
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB120_37
.LBB120_15:
	subs	x26, x26, #24
	add	x21, x21, #24
	add	x24, x24, #1
	b.eq	.LBB120_18
.LBB120_16:
	sub	x8, x24, #36
	cmp	x8, #173
	b.hi	.LBB120_14
	ldrb	w8, [x25, x24]
	tbz	w8, #0, .LBB120_14
	b	.LBB120_15
.LBB120_18:
	ldr	x8, [x20, #12800]
	mov	w10, #12808
	add	x9, x8, x8, lsl #1
	cmp	x8, #138
	add	x8, x20, x10
	mov	w10, #8
	lsl	x9, x9, #3
	csel	x21, x8, x10, lo
	csel	x26, x9, xzr, lo
	cbz	x26, .LBB120_24
	ldr	x8, [x20, #12072]
	mov	w9, #12080
	mov	w10, #8
	add	x9, x20, x9
	mov	w24, #44
	cmp	x8, #31
	csel	x22, x9, x10, lo
	csel	x23, x8, xzr, lo
	b	.LBB120_22
.LBB120_20:
	mov	x0, x19
	mov	x1, x24
	mov	x2, x22
	mov	x3, x23
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB120_37
.LBB120_21:
	subs	x26, x26, #24
	add	x21, x21, #24
	add	x24, x24, #1
	b.eq	.LBB120_24
.LBB120_22:
	sub	x8, x24, #44
	cmp	x8, #165
	b.hi	.LBB120_20
	ldrb	w8, [x25, x24]
	tbz	w8, #0, .LBB120_20
	b	.LBB120_21
.LBB120_24:
	ldr	x8, [x20, #16824]
	mov	w10, #16832
	add	x9, x8, x8, lsl #1
	cmp	x8, #138
	add	x8, x20, x10
	mov	w10, #8
	lsl	x9, x9, #3
	csel	x21, x8, x10, lo
	csel	x26, x9, xzr, lo
	cbz	x26, .LBB120_30
	ldr	x8, [x20, #16096]
	mov	w9, #16104
	mov	w10, #8
	add	x9, x20, x9
	mov	w24, #59
	cmp	x8, #31
	csel	x22, x9, x10, lo
	csel	x23, x8, xzr, lo
	b	.LBB120_28
.LBB120_26:
	mov	x0, x19
	mov	x1, x24
	mov	x2, x22
	mov	x3, x23
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB120_37
.LBB120_27:
	subs	x26, x26, #24
	add	x21, x21, #24
	add	x24, x24, #1
	b.eq	.LBB120_30
.LBB120_28:
	sub	x8, x24, #59
	cmp	x8, #150
	b.hi	.LBB120_26
	ldrb	w8, [x25, x24]
	tbz	w8, #0, .LBB120_26
	b	.LBB120_27
.LBB120_30:
	ldr	x8, [x20, #20848]
	mov	w10, #20856
	add	x9, x8, x8, lsl #1
	cmp	x8, #138
	add	x8, x20, x10
	mov	w10, #8
	lsl	x9, x9, #3
	csel	x21, x8, x10, lo
	csel	x24, x9, xzr, lo
	cbz	x24, .LBB120_36
	ldr	x8, [x20, #20120]
	mov	w9, #20128
	mov	w10, #8
	add	x9, x20, x9
	mov	w23, #73
	cmp	x8, #31
	csel	x20, x9, x10, lo
	csel	x22, x8, xzr, lo
	b	.LBB120_34
.LBB120_32:
	mov	x0, x19
	mov	x1, x23
	mov	x2, x20
	mov	x3, x22
	mov	x4, x21
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack10push_claim
	cbz	w0, .LBB120_37
.LBB120_33:
	subs	x24, x24, #24
	add	x21, x21, #24
	add	x23, x23, #1
	b.eq	.LBB120_36
.LBB120_34:
	sub	x8, x23, #73
	cmp	x8, #136
	b.hi	.LBB120_32
	ldrb	w8, [x25, x23]
	tbz	w8, #0, .LBB120_32
	b	.LBB120_33
.LBB120_36:
	mov	w0, #1
.LBB120_37:
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x26, x25, [sp, #16]
	ldr	x30, [sp], #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w30
	ret
.Lfunc_end120:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims, .Lfunc_end120-_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution,@function
_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution:
.Lfunc_begin121:
	.cfi_startproc
	sub	sp, sp, #144
	.cfi_def_cfa_offset 144
	str	x30, [sp, #48]
	stp	x28, x27, [sp, #64]
	stp	x26, x25, [sp, #80]
	stp	x24, x23, [sp, #96]
	stp	x22, x21, [sp, #112]
	stp	x20, x19, [sp, #128]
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
	mov	x20, x1
	ldr	x1, [x1, #32]
	mov	x19, x2
	mov	x2, x4
	mov	x21, x4
	mov	x24, x3
	mov	x22, x0
	bl	_RNvNtCsemcRClSg8DH_9native_vm6layout20read_announced_sizes
	cmp	x0, #1
	b.ne	.LBB121_13
	ldp	x25, x2, [x21, #16]
	mov	x23, x1
	mov	x0, x22
	mov	x3, x23
	mov	x1, x25
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack12commit_stack
	cbz	w0, .LBB121_14
	mov	w26, #5168
	mov	x0, x22
	mov	x1, x25
	add	x2, x21, x26
	bl	_RNvNtCsemcRClSg8DH_9native_vm5stack8read_ood
	cbz	w0, .LBB121_14
	mov	w25, #52552
	mov	w28, #5920
	mov	x0, x22
	movk	w25, #2, lsl #16
	add	x2, x21, x28
	mov	x1, x21
	add	x3, x21, x25
	bl	_RNvNtCsemcRClSg8DH_9native_vm3bus18verify_bus_balance
	cbz	w0, .LBB121_14
	mov	w27, #28408
	add	x2, x21, x28
	mov	x0, x22
	movk	w27, #2, lsl #16
	mov	x1, x21
	add	x3, x21, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm6tables11table_phase
	cbz	w0, .LBB121_14
	add	x0, x21, x27
	add	x1, x21, x25
	bl	_RNvNtCsemcRClSg8DH_9native_vm6tables19table_column_claims
	cbz	w0, .LBB121_14
	add	x3, x21, x25
	mov	x0, x22
	mov	x1, x21
	mov	x2, x24
	bl	_RNvNtCsemcRClSg8DH_9native_vm6tables18public_input_phase
	cbz	w0, .LBB121_14
	mov	w24, #592
	ldr	x1, [x21, #72]
	add	x8, x21, #90, lsl #12
	movk	w24, #5, lsl #16
	add	x2, x21, x27
	add	x3, x8, #2840
	add	x4, x21, x24
	mov	x0, x22
	bl	_RNvNtCsemcRClSg8DH_9native_vm10keccak_gkr12keccak_phase
	cbz	w0, .LBB121_14
	mov	w27, #3000
	add	x8, x21, #80, lsl #12
	mov	x0, x22
	movk	w27, #5, lsl #16
	add	x1, x8, #1464
	add	x2, x21, x27
	bl	_RNvNtCsemcRClSg8DH_9native_vm11ring_switch11ring_switch
	add	x8, x21, #82, lsl #12
	add	x9, x21, #81, lsl #12
	add	x3, x21, x27
	add	x8, x8, #264
	add	x4, x21, x24
	add	x5, x21, x25
	add	x6, x21, x26
	add	x7, x9, #464
	mov	x0, x22
	mov	x1, x21
	mov	x2, x23
	str	x8, [sp]
	bl	_RNvNtCsemcRClSg8DH_9native_vm4whir22verify_stacked_opening
	cbz	w0, .LBB121_14
	add	x8, x21, #36, lsl #12
	add	x9, x21, #36, lsl #12
	mov	w10, #8
	add	x22, x8, #2472
	add	x9, x9, #2480
	add	x0, sp, #16
	ldr	x8, [x22]
	mov	x1, x20
	mov	x2, x19
	cmp	x8, #68
	csel	x4, x8, xzr, lo
	csel	x3, x9, x10, lo
	add	x8, x21, #131, lsl #12
	add	x9, x21, #179, lsl #12
	add	x5, x8, #3864
	add	x6, x9, #3864
	bl	_RNvMNtCsemcRClSg8DH_9native_vm7programNtB2_7Program8evaluate
	ldr	x8, [sp, #16]
	cbz	x8, .LBB121_13
	ldr	x8, [sp, #24]
	ldr	x9, [x22, #1616]
	mov	w0, wzr
	cmp	x8, x9
	b.ne	.LBB121_14
	ldr	x8, [sp, #32]
	ldr	x9, [x22, #1624]
	cmp	x8, x9
	b.ne	.LBB121_14
	ldr	x8, [sp, #40]
	ldr	x9, [x22, #1632]
	cmp	x8, x9
	cset	w0, eq
	b	.LBB121_14
.LBB121_13:
	mov	w0, wzr
.LBB121_14:
	ldp	x20, x19, [sp, #128]
	ldr	x30, [sp, #48]
	ldp	x22, x21, [sp, #112]
	ldp	x24, x23, [sp, #96]
	ldp	x26, x25, [sp, #80]
	ldp	x28, x27, [sp, #64]
	add	sp, sp, #144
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
.Lfunc_end121:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution, .Lfunc_end121-_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6verify4seed,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6verify4seed,@function
_RNvNtCsemcRClSg8DH_9native_vm6verify4seed:
.Lfunc_begin122:
	.cfi_startproc
	sub	sp, sp, #240
	.cfi_def_cfa_offset 240
	str	x30, [sp, #208]
	stp	x20, x19, [sp, #224]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -32
	ldp	x8, x9, [x1]
	mov	x19, x2
	mov	x20, x0
	mov	w2, #136
	stp	x8, x9, [sp, #8]
	ldp	x8, x10, [x1, #16]
	mov	w1, wzr
	stp	x8, x10, [sp, #24]
	add	x8, sp, #8
	add	x0, x8, #64
	bl	memset
	ldp	x8, x9, [x19]
	add	x0, sp, #8
	stp	x8, x9, [sp, #40]
	ldp	x8, x10, [x19, #16]
	stp	x8, x10, [sp, #56]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6keccak8keccak_f
	add	x1, sp, #8
	mov	x0, x20
	mov	w2, #200
	bl	memcpy
	ldp	x20, x19, [sp, #224]
	ldr	x30, [sp, #208]
	add	sp, sp, #240
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	ret
.Lfunc_end122:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6verify4seed, .Lfunc_end122-_RNvNtCsemcRClSg8DH_9native_vm6verify4seed
	.cfi_endproc

	.section	.text._RNvNtCsemcRClSg8DH_9native_vm6verify6verify,"ax",@progbits
	.p2align	2
	.type	_RNvNtCsemcRClSg8DH_9native_vm6verify6verify,@function
_RNvNtCsemcRClSg8DH_9native_vm6verify6verify:
.Lfunc_begin123:
	.cfi_startproc
	str	x29, [sp, #-80]!
	.cfi_def_cfa_offset 80
	stp	x30, x25, [sp, #16]
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	.cfi_offset w29, -80
	sub	sp, sp, #992
	.cfi_def_cfa_offset 1072
	ldp	x8, x9, [x0]
	mov	x21, x0
	mov	x22, x1
	add	x1, sp, #736
	mov	x19, x5
	mov	x23, x4
	mov	x24, x3
	mov	x20, x2
	str	x8, [sp, #736]
	ldp	x8, x10, [x0, #16]
	add	x0, sp, #768
	str	x9, [sp, #744]
	str	x8, [sp, #752]
	str	x10, [sp, #760]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6verify4seed
	add	x0, sp, #8
	add	x1, sp, #768
	mov	w2, #224
	str	xzr, [sp, #984]
	add	x25, sp, #8
	str	xzr, [sp, #976]
	str	xzr, [sp, #968]
	bl	memcpy
	add	x0, x25, #232
	mov	w1, wzr
	mov	w2, #112
	str	xzr, [sp, #232]
	bl	memset
	add	x0, sp, #8
	mov	x1, x21
	mov	x2, x22
	mov	x3, x20
	mov	x4, x19
	stp	x24, x23, [sp, #376]
	stp	xzr, xzr, [sp, #392]
	stp	xzr, xzr, [sp, #408]
	stp	xzr, xzr, [sp, #424]
	stp	xzr, xzr, [sp, #440]
	stp	xzr, xzr, [sp, #456]
	stp	xzr, xzr, [sp, #472]
	stp	xzr, xzr, [sp, #488]
	stp	xzr, xzr, [sp, #504]
	str	xzr, [sp, #520]
	str	xzr, [sp, #528]
	str	xzr, [sp, #536]
	str	xzr, [sp, #544]
	str	xzr, [sp, #552]
	str	xzr, [sp, #560]
	str	xzr, [sp, #568]
	str	xzr, [sp, #576]
	str	xzr, [sp, #584]
	str	xzr, [sp, #592]
	str	xzr, [sp, #600]
	str	xzr, [sp, #608]
	str	xzr, [sp, #616]
	str	xzr, [sp, #624]
	str	xzr, [sp, #632]
	str	xzr, [sp, #640]
	str	xzr, [sp, #648]
	str	xzr, [sp, #656]
	str	xzr, [sp, #664]
	str	xzr, [sp, #672]
	str	xzr, [sp, #680]
	str	xzr, [sp, #688]
	str	xzr, [sp, #696]
	str	xzr, [sp, #704]
	str	xzr, [sp, #712]
	str	xzr, [sp, #720]
	str	xzr, [sp, #728]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6verify16verify_execution
	ldr	x8, [sp, #384]
	cmp	x8, #0
	csel	w0, wzr, w0, ne
	add	sp, sp, #992
	.cfi_def_cfa_offset 80
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x30, x25, [sp, #16]
	ldr	x29, [sp], #80
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end123:
	.size	_RNvNtCsemcRClSg8DH_9native_vm6verify6verify, .Lfunc_end123-_RNvNtCsemcRClSg8DH_9native_vm6verify6verify
	.cfi_endproc

	.section	.text._RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq,"ax",@progbits
	.p2align	2
	.type	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq,@function
_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq:
.Lfunc_begin124:
	.cfi_startproc
	stp	x30, x19, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset w19, -8
	.cfi_offset w30, -16
	mov	w19, w1
.LBB124_1:
	bl	_RNvNtCsemcRClSg8DH_9native_vm5field7ksquare
	subs	w19, w19, #1
	b.ne	.LBB124_1
	ldp	x30, x19, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w30
	ret
.Lfunc_end124:
	.size	_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq, .Lfunc_end124-_RNvNvNtCsemcRClSg8DH_9native_vm5field4kinv2sq
	.cfi_endproc

	.section	.text.leanvm_verify,"ax",@progbits
	.globl	leanvm_verify
	.p2align	2
	.type	leanvm_verify,@function
leanvm_verify:
.Lfunc_begin125:
	.cfi_startproc
	ldr	x4, [x0, #8]
	ldr	x1, [x0, #24]
	mov	w9, #34660
	ldr	x10, [x0, #72]
	movk	w9, #1, lsl #16
	orr	x11, x1, x4
	and	x11, x11, #0xffffffff00000000
	cmp	x10, x9
	ccmp	x11, #0, #0, hs
	b.eq	.LBB125_2
	mov	x0, xzr
	ret
.LBB125_2:
	ldr	x5, [x0, #64]
	mov	x8, x0
	mov	x9, xzr
	cbz	x5, .LBB125_13
	and	x10, x5, #0x7
	cbnz	x10, .LBB125_13
	ldr	x0, [x8, #16]
	mov	x9, xzr
	cbz	x0, .LBB125_13
	and	x10, x0, #0x7
	cbnz	x10, .LBB125_13
	ldp	x9, x10, [x8, #32]
	ldp	x11, x12, [x8, #48]
	cbz	x4, .LBB125_9
	ldr	x3, [x8]
	cbnz	x3, .LBB125_10
	mov	x0, xzr
	ret
.LBB125_9:
	mov	w3, #1
.LBB125_10:
	cmp	x1, #5
	b.hs	.LBB125_12
	mov	x0, xzr
	ret
.LBB125_12:
	sub	sp, sp, #48
	.cfi_def_cfa_offset 48
	stp	x12, x30, [sp, #24]
	.cfi_offset w30, -16
	mov	x2, sp
	stp	x9, x10, [sp]
	str	x11, [sp, #16]
	bl	_RNvNtCsemcRClSg8DH_9native_vm6verify6verify
	ldr	x30, [sp, #32]
	mov	w9, w0
	add	sp, sp, #48
	.cfi_def_cfa_offset 0
	.cfi_restore w30
.LBB125_13:
	mov	x0, x9
	ret
.Lfunc_end125:
	.size	leanvm_verify, .Lfunc_end125-leanvm_verify
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	2
	.type	memcpy,@function
memcpy:
.Lfunc_begin126:
	.cfi_startproc
	orr	w8, w1, w0
	orr	w8, w8, w2
	tst	x8, #0x7
	b.eq	.LBB126_4
	cbz	x2, .LBB126_7
	mov	x8, x0
.LBB126_3:
	ldrb	w9, [x1], #1
	subs	x2, x2, #1
	strb	w9, [x8], #1
	//APP
	//NO_APP
	b.ne	.LBB126_3
	b	.LBB126_7
.LBB126_4:
	cbz	x2, .LBB126_7
	mov	x8, xzr
.LBB126_6:
	ldr	x9, [x1, x8]
	str	x9, [x0, x8]
	add	x8, x8, #8
	//APP
	//NO_APP
	cmp	x8, x2
	b.lo	.LBB126_6
.LBB126_7:
	ret
.Lfunc_end126:
	.size	memcpy, .Lfunc_end126-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	2
	.type	memset,@function
memset:
.Lfunc_begin127:
	.cfi_startproc
	orr	w8, w2, w0
	tst	x8, #0x7
	b.eq	.LBB127_4
	cbz	x2, .LBB127_7
	mov	x8, x0
.LBB127_3:
	subs	x2, x2, #1
	strb	w1, [x8], #1
	//APP
	//NO_APP
	b.ne	.LBB127_3
	b	.LBB127_7
.LBB127_4:
	cbz	x2, .LBB127_7
	and	w8, w1, #0xff
	mov	x9, #72340172838076673
	mul	x8, x8, x9
	mov	x9, xzr
.LBB127_6:
	str	x8, [x0, x9]
	add	x9, x9, #8
	//APP
	//NO_APP
	cmp	x9, x2
	b.lo	.LBB127_6
.LBB127_7:
	ret
.Lfunc_end127:
	.size	memset, .Lfunc_end127-memset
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
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000 \000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000 \000\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.2, 2304

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3:
	.asciz	"4\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\b\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\t\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\020\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.3, 1728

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
	.asciz	"\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000*\000\000\000\000\000\000\000\006\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000L\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000R\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000X\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000^\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000a\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000j\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000p\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000v\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000|\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000}\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\200\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\203\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\214\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\222\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\225\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\236\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\244\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\245\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\251\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\262\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\270\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\276\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\304\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\307\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\320\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\326\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\334\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\342\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\344\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\345\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\346\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\351\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\362\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\370\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\376\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\004\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\007\001\000\000\000\000\000\000\t\000\000\000\000\000\000\000\020\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\026\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\034\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\"\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000)\001\000\000\000\000\000\000\017\000\000\000\000\000\000\0008\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000>\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000D\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000J\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000P\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000V\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\\\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000b\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000h\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000n\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000t\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000z\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\200\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\206\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\214\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\222\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\230\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\236\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\244\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\252\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\260\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\266\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\274\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\302\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\310\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\316\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\324\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\332\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\340\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\346\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\354\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\357\001\000\000\000\000\000\000\017\000\000\000\000\000\000\000\376\001\000\000\000\000\000\000\006\000\000\000\000\000\000\000\004\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\n\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\020\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\026\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\034\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\"\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000(\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000.\002\000\000\000\000\000\000\006\000\000\000\000\000\000\0004\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000:\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000@\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000F\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000L\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000R\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000X\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000^\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000d\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000j\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000p\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000v\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000|\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\202\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\210\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\216\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\224\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\232\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\240\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\246\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\254\002\000\000\000\000\000\000\006\000\000\000\000\000\000\000\262\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\263\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\264\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\265\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\266\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\267\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\270\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\271\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\272\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\273\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\274\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\275\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\276\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\277\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\300\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\301\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\302\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\303\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\304\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\305\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\306\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\307\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\310\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\311\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\312\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\313\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\314\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\315\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\316\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\317\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\320\002\000\000\000\000\000\000\001\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.10, 2544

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
	.asciz	"\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\002\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\211\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\211\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.12, 240

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.13,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\347\335\341@y\217%\361\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\212G\3003\371\314\325\204\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\356\251Z\246\036&\230\325\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000MI\200o0G\025\275\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000W\320Sb\005N(\213\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\324o\216\177-\244\227\377\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\304GF\244\240\345\376\220\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000v.\031\326\f\332[\214\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\234\005\031\033\367\2460\255\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000d\374\217\320\267Z\2230\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0005\326\027#?\251Z\353\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003!q\r&\346\246\251\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000_U\317\333\026|\245\201\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000&\310G\003\3151\270C\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\237V\245\021\032/\362\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000a\256\331!Zc\345\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\362p\311\214\362\376\276d\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\021f\304{\225p6a\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\313\016\320OUZ|\270\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\3102\317\034\212\350>\214\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\024&:\256\"y\f\224\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\344\t\305\242$\371A\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\302e\004\347&5\365\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000;\2410\177\351D\366u\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000I\242\354\\{\377\361\352\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\356\251Z\246\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\347\335\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\347\335\341@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\347\335\341@y\217\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\341@y\217%\361\212G\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000y\217%\361\212G\3003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000%\361\212G\3003\371\314\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\3003\371\314\325\204\356\251\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\371\314\325\204\356\251Z\246\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\325\204\356\251Z\246\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000Z\246\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.13, 4896

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.14,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\035\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000$\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000'\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000(\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0002\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000A\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000B\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000D\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000E\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000F\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000G\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000H\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000I\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000J\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000K\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000L\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000M\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000N\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000O\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000P\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000Q\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000R\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000S\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000T\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000U\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000V\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000W\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000X\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000Y\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000Z\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000[\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\\\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000]\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000^\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000_\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.14, 880

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.15,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15:
	.asciz	"\000\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\037\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\002\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000)\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000*\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000+\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000,\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0007\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\004\000\000\000\000\000\000\0009\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000:\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000;\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000`\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000a\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000b\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000c\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000d\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000e\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000f\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000g\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000h\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000i\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000j\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000k\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000l\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000m\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000n\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000o\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000p\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000q\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000r\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000s\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000t\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000u\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000v\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000w\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000x\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000y\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000z\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000{\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000|\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000}\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000~\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\177\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.15, 880

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.16,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16:
	.asciz	"\000\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\"\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000#\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000.\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000/\000\000\000\000\000\000\000\003\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\0001\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000=\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000?\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\200\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\201\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\202\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\203\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\204\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\205\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\206\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\207\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\211\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\212\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\213\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\214\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\215\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\216\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\217\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\220\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\221\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\222\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\223\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\224\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\225\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\226\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\227\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\230\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\231\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\232\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\233\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\234\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\235\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\236\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.16, 784

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.17,"a",@progbits
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17:
	.ascii	"\000\300`@0& \033\030\025\023\021\020\016\r\f\f\013\n\n\t\t\b\b\b\007\007\007\006\006\006\006\006\005\005\005\005\005\005\004\004\004\004\004\004\004\004\004\004\003\003\003\003\003\003\003\003\003\003\003\003\003\003\003\003\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\002\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.17, 193

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.18,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18:
	.asciz	"\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\036\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\037\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\337\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\340\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\340\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\340\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\340\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\340\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\341\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\341\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\341\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\342\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\033\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000p\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000q\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000q\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\034\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000K\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\r\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\000\000\000\000\000\000\000\0008\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\f\000\000\000\000\000\000\0009\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\f\000\000\000\000\000\000\0009\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\f\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.18, 2880

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.19,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19:
	.asciz	"\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\006\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.19, 480

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.20,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20:
	.asciz	"\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\007\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\013\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\f\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\021\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\022\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\035\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\037\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000!\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000(\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000/\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0002\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0003\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0004\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\000\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000<\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000>\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000@\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000B\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000G\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000H\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000M\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000N\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000O\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000P\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000Q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000R\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000S\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000T\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000X\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000Y\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000Z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000[\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\\\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000]\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000^\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000_\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000`\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000a\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000d\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000i\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000m\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000n\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000o\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000p\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000q\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000r\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000s\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000t\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000u\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000v\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000w\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000x\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000y\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000z\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000{\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000|\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000}\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\200\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\201\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\202\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\203\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\204\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\205\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\206\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\207\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\213\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\220\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\224\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\226\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\227\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\230\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\231\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\232\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\233\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\234\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\235\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\236\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\237\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\240\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\241\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\242\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\243\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\244\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\245\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\247\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\250\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\251\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\252\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\253\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\254\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\255\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\256\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\257\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\260\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\261\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\262\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\263\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\264\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\265\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\266\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\267\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\270\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\271\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\272\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\273\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\274\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\275\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\276\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\277\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\300\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\301\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\302\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\303\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\304\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\305\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\306\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\307\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\310\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\311\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\312\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\313\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\314\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\315\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\316\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\317\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\320\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\321\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\322\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\323\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\330\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\333\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\336\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\337\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\340\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\341\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\342\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\344\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\345\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\346\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\347\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\350\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\351\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\352\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\353\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\354\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\355\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\356\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\357\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\360\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\361\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\362\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\363\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\364\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\365\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\366\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\370\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\371\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\376\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\001\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\005\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\006\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\007\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\b\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\t\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\n\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\013\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\f\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\r\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\022\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\025\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\034\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\035\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\036\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\037\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000 \001\000\000\000\000\000\000\001\000\000\000\000\000\000\000!\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000(\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000/\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0001\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0002\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0003\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0004\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\001\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000<\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000A\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000B\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000G\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000H\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000M\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000N\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000O\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000P\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000Q\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000R\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000S\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000T\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000X\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000Y\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000Z\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000[\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\\\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000]\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000^\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000_\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000`\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000a\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000b\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000c\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000d\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000e\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000f\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000g\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000j\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000m\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000n\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000o\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000p\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000q\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000t\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000w\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000x\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000y\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000z\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000{\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000~\001\000\000\000\000\000\000\004\000\000\000\000\000\000\000\202\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\203\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\204\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\205\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\206\001\000\000\000\000\000\000\004\000\000\000\000\000\000\000\212\001\000\000\000\000\000\000\004\000\000\000\000\000\000\000\216\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\217\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\220\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\221\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\222\001\000\000\000\000\000\000\004\000\000\000\000\000\000\000\226\001\000\000\000\000\000\000\004\000\000\000\000\000\000\000\232\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\233\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\234\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\235\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\236\001\000\000\000\000\000\000\004\000\000\000\000\000\000\000\242\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\245\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\247\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\250\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\251\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\254\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\257\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\260\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\261\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\262\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\263\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\266\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\271\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\272\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\273\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\274\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\275\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\300\001\000\000\000\000\000\000\003\000\000\000\000\000\000\000\303\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\304\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\305\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\306\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\307\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\310\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\311\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\312\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\313\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\314\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\315\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\316\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\317\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\320\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\321\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\322\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\323\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\324\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\325\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\326\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\327\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\330\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\331\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\332\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\333\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\334\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\335\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\336\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\337\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\340\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\341\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\342\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\344\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\345\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\346\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\347\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\350\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\351\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\352\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\353\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\354\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\355\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\356\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\357\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\360\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\361\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\362\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\363\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\364\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\365\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\366\001\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\001\000\000\000\000\000\000\024\000\000\000\000\000\000\000\013\002\000\000\000\000\000\000\025\000\000\000\000\000\000\000 \002\000\000\000\000\000\000\001\000\000\000\000\000\000\000!\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\002\000\000\000\000\000\000\027\000\000\000\000\000\000\000;\002\000\000\000\000\000\000\031\000\000\000\000\000\000\000T\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000Z\002\000\000\000\000\000\000\007\000\000\000\000\000\000\000a\002\000\000\000\000\000\000\005\000\000\000\000\000\000\000f\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000g\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000h\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000i\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000k\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000n\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000q\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000r\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000s\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000t\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000v\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000y\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000|\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000}\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000~\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\177\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\201\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\204\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\207\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\210\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\211\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\212\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\214\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\217\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\222\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\223\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\224\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\227\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\232\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\235\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\236\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\237\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\240\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\242\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\245\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\246\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\247\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\250\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\251\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\253\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\254\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\255\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\256\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\257\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\260\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\262\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\263\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\264\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\265\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\266\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\267\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\271\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\272\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\273\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\274\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\275\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\276\002\000\000\000\000\000\000\002\000\000\000\000\000\000\000\300\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\301\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\302\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\303\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\304\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\305\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\306\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\307\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\310\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\311\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\312\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\313\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\314\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\315\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\316\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\317\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\320\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\321\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\322\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\323\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\324\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\325\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\326\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\327\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\330\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\333\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\336\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\337\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\340\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\341\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\342\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\345\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\350\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\351\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\352\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\353\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\354\002\000\000\000\000\000\000\003\000\000\000\000\000\000\000\357\002\000\000\000\000\000\000\004\000\000\000\000\000\000\000\363\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\364\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\365\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\366\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\002\000\000\000\000\000\000\004\000\000\000\000\000\000\000\373\002\000\000\000\000\000\000\004\000\000\000\000\000\000\000\377\002\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\003\003\000\000\000\000\000\000\004\000\000\000\000\000\000\000\007\003\000\000\000\000\000\000\004\000\000\000\000\000\000\000\013\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\f\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\r\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\016\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\003\000\000\000\000\000\000\004\000\000\000\000\000\000\000\023\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\026\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\035\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000 \003\000\000\000\000\000\000\001\000\000\000\000\000\000\000!\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000'\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000*\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\003\000\000\000\000\000\000\003\000\000\000\000\000\000\0001\003\000\000\000\000\000\000\003\000\000\000\000\000\000\0004\003\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\003\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\003\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\003\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\003\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000<\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000A\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000B\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000G\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000H\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000I\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000J\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000K\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000L\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000M\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000N\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000O\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000P\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000Q\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000R\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000S\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000T\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000U\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000V\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000W\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000X\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000Y\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000Z\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000[\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\\\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000]\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000^\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000_\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000`\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000a\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000b\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000c\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000d\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000e\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000f\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000g\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000h\003\000\000\000\000\000\000\024\000\000\000\000\000\000\000|\003\000\000\000\000\000\000\025\000\000\000\000\000\000\000\221\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\222\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\223\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\224\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\225\003\000\000\000\000\000\000\027\000\000\000\000\000\000\000\254\003\000\000\000\000\000\000\031\000\000\000\000\000\000\000\305\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\306\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\307\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\310\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\311\003\000\000\000\000\000\000\007\000\000\000\000\000\000\000\320\003\000\000\000\000\000\000\005\000\000\000\000\000\000\000\325\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\326\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\327\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\330\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\331\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\334\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\337\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\340\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\341\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\342\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\343\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\346\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\351\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\352\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\353\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\354\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\355\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\360\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\363\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\364\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\365\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\366\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\367\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\372\003\000\000\000\000\000\000\003\000\000\000\000\000\000\000\375\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\376\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\377\003\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\004\000\000\000\000\000\000\003\000\000\000\000\000\000\000\004\004\000\000\000\000\000\000\003\000\000\000\000\000\000\000\007\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\b\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\t\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\n\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\013\004\000\000\000\000\000\000\003\000\000\000\000\000\000\000\016\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\017\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\020\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\021\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\022\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\023\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\024\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\025\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\026\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\027\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\030\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\031\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\032\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\033\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\034\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\035\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\036\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\037\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000 \004\000\000\000\000\000\000\001\000\000\000\000\000\000\000!\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000\"\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000#\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000$\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000%\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000&\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000'\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000(\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000)\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000*\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000+\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000,\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000-\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000.\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000/\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0000\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0001\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0002\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0003\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0004\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0005\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0006\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0007\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0008\004\000\000\000\000\000\000\001\000\000\000\000\000\000\0009\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000:\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000;\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000<\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000=\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000>\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000?\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000@\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000A\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000B\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000C\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000D\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000E\004\000\000\000\000\000\000\001\000\000\000\000\000\000\000F\004\000\000\000\000\000\000\001\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.20, 11536

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.21,"a",@progbits
	.p2align	3, 0x0
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21:
	.asciz	"\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000\007\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\005\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\006\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\003\000\007\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\005\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\006\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\005\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\006\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\r\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\007\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\002\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\003\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\004\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\210\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\005\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000j\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\022\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\022\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\023\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\023\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\022\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\006\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000k\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\024\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\024\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\023\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\025\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\025\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\024\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\007\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000l\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\026\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\026\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\025\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\027\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\027\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\026\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000m\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\030\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\030\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\027\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\030\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\031\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\030\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000n\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\032\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\033\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000o\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\034\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\035\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000p\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\036\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\037\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000q\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000 \000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000!\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000r\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\"\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\017\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000s\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000#\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000$\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000t\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000%\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000&\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000u\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000'\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000(\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000v\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000)\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000*\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000w\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\r\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000x\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\016\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000y\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\016\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000z\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000{\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000+\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000T\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000U\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000V\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000W\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000,\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000T\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Y\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Z\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000[\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000|\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000-\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000T\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000U\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000.\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000W\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000X\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Y\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000}\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000}\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000[\000}\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000/\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000[\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000~\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000~\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\177\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\177\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\200\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\200\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\201\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\201\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0008\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\200\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\202\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\202\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0009\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000:\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\203\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\203\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000;\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\204\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\204\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000<\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000=\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\205\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\205\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000>\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000?\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\206\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\206\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000@\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000A\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\207\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000R\000\207\000\000\000\003\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000B\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000C\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\210\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\b\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\013\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\f\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\016\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\005\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000j\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\022\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\022\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\023\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\023\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\022\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\006\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000k\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\024\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\024\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\023\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\025\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\025\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\024\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\007\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000l\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\026\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\026\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\025\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\027\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\027\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\026\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000\\\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000m\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\030\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\030\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\027\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\030\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\031\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\030\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\032\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\031\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\033\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\032\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000Q\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000o\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\034\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\033\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000]\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\035\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\034\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000p\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\036\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\035\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\037\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\036\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\t\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000q\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000 \000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\037\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000!\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000 \000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\n\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\"\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000!\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\017\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\017\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\"\000O\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000s\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000#\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000$\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000%\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000&\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000u\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000'\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000(\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\013\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000v\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000)\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000*\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\r\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000w\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000^\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000_\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\r\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000x\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000`\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\016\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000y\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000a\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000b\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\016\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000z\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Q\000c\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000{\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000+\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000T\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000U\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000V\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000W\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\020\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000,\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000T\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000+\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000G\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Y\000d\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000F\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Z\000e\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000E\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000[\000f\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000|\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000-\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000T\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000U\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000,\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000J\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000I\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000H\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000.\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000-\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000T\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000U\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000V\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000W\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000W\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000D\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000X\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000X\000h\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000M\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000Y\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000Y\000i\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000L\000Z\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000K\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000}\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000/\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000.\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000N\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\004\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000[\000g\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000/\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\021\000[\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000~\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0001\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0000\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0002\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0001\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\177\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0003\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0002\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0004\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0003\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000 \000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\200\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0005\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0004\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0006\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0005\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000@\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\201\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0007\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0006\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0008\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0007\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\200\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\202\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\0009\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0008\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000:\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\0009\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\203\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000;\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000:\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000;\000P\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\204\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000<\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000=\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\004\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\205\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000>\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000?\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\b\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\206\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000@\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000A\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\001\000\f\000\000\000\000\020\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\207\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000B\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000C\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000j\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000k\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000l\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000m\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000n\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000o\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000p\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000q\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000r\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000s\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000t\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000u\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000v\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000w\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000x\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000y\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000z\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000{\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000|\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000}\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000~\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\177\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\200\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\201\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\202\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\203\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\204\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\205\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\206\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\207\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\210\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.21, 35040

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.22,"a",@progbits
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22:
	.ascii	"\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\37723456789:;<=>?\377\377\377\377\000\001\002\003\004\005\006\007\b\t\n\013\f\r\016\017\020\021\022\023\024\025\026\027\030\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.22, 210

	.type	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.23,@object
	.section	.rodata..Lanon.a75d6d9e6a8990b4224ef13f18552af8.23,"a",@progbits
.Lanon.a75d6d9e6a8990b4224ef13f18552af8.23:
	.asciz	"\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000"
	.size	.Lanon.a75d6d9e6a8990b4224ef13f18552af8.23, 210

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
