// K inverse: c = a^(2^64 - 2), with PMULL.

// Spec's chain of u_n = a^(2^n - 1): n = 1, 2, 3, 6, 7, 14, 15, 30, 31, 62, 63.

// In:  v0 = [a, _], v2 = [0x1B, 0x1B], x0 = the tables: word 256j + 16p + n is (n << 4p)^(2^r), r = 7, 15, 31.

// Out: v0 = [c, _].

// Each product: hi:lo = x * y, [t, s] = hi * 0x1B, [u, 0] = s * 0x1B, x * y = lo ^ t ^ u.

mov     v6.16b, v0.16b

// u2 = u1^2 * u1.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v6.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b

// u3 = u2^2 * u1.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v6.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
mov     v7.16b, v0.16b

// u6 = u3^(2^3) * u3.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v7.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b

// u7 = u6^2 * u1.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v6.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
mov     v7.16b, v0.16b

// u14 = u7^(2^7) * u7, the power by table 0.
fmov    x9, d0
ubfx    x10, x9, #0, #4
ldr     x12, [x0, x10, lsl #3]
ubfx    x10, x9, #4, #4
add     x10, x10, #16
ldr     x13, [x0, x10, lsl #3]
ubfx    x10, x9, #8, #4
add     x10, x10, #32
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #12, #4
add     x10, x10, #48
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #16, #4
add     x10, x10, #64
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #20, #4
add     x10, x10, #80
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #24, #4
add     x10, x10, #96
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #28, #4
add     x10, x10, #112
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #32, #4
add     x10, x10, #128
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #36, #4
add     x10, x10, #144
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #40, #4
add     x10, x10, #160
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #44, #4
add     x10, x10, #176
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #48, #4
add     x10, x10, #192
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #52, #4
add     x10, x10, #208
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #56, #4
add     x10, x10, #224
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #60, #4
add     x10, x10, #240
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
eor     x12, x12, x13
fmov    d0, x12
pmull   v3.1q, v0.1d, v7.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b

// u15 = u14^2 * u1.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v6.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
mov     v7.16b, v0.16b

// u30 = u15^(2^15) * u15, the power by table 1.
fmov    x9, d0
ubfx    x10, x9, #0, #4
add     x10, x10, #256
ldr     x12, [x0, x10, lsl #3]
ubfx    x10, x9, #4, #4
add     x10, x10, #272
ldr     x13, [x0, x10, lsl #3]
ubfx    x10, x9, #8, #4
add     x10, x10, #288
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #12, #4
add     x10, x10, #304
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #16, #4
add     x10, x10, #320
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #20, #4
add     x10, x10, #336
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #24, #4
add     x10, x10, #352
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #28, #4
add     x10, x10, #368
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #32, #4
add     x10, x10, #384
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #36, #4
add     x10, x10, #400
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #40, #4
add     x10, x10, #416
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #44, #4
add     x10, x10, #432
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #48, #4
add     x10, x10, #448
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #52, #4
add     x10, x10, #464
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #56, #4
add     x10, x10, #480
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #60, #4
add     x10, x10, #496
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
eor     x12, x12, x13
fmov    d0, x12
pmull   v3.1q, v0.1d, v7.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b

// u31 = u30^2 * u1.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v6.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
mov     v7.16b, v0.16b

// u62 = u31^(2^31) * u31, the power by table 2.
fmov    x9, d0
ubfx    x10, x9, #0, #4
add     x10, x10, #512
ldr     x12, [x0, x10, lsl #3]
ubfx    x10, x9, #4, #4
add     x10, x10, #528
ldr     x13, [x0, x10, lsl #3]
ubfx    x10, x9, #8, #4
add     x10, x10, #544
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #12, #4
add     x10, x10, #560
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #16, #4
add     x10, x10, #576
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #20, #4
add     x10, x10, #592
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #24, #4
add     x10, x10, #608
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #28, #4
add     x10, x10, #624
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #32, #4
add     x10, x10, #640
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #36, #4
add     x10, x10, #656
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #40, #4
add     x10, x10, #672
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #44, #4
add     x10, x10, #688
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #48, #4
add     x10, x10, #704
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #52, #4
add     x10, x10, #720
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
ubfx    x10, x9, #56, #4
add     x10, x10, #736
ldr     x11, [x0, x10, lsl #3]
eor     x12, x12, x11
ubfx    x10, x9, #60, #4
add     x10, x10, #752
ldr     x11, [x0, x10, lsl #3]
eor     x13, x13, x11
eor     x12, x12, x13
fmov    d0, x12
pmull   v3.1q, v0.1d, v7.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b

// u63 = u62^2 * u1.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
pmull   v3.1q, v0.1d, v6.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b

// The inverse: u63^2.
pmull   v3.1q, v0.1d, v0.1d
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
