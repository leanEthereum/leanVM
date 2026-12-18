// E inverse, step 1: the operands of m = s * frob(s), for s = frob(x) = [x0, x2, x1 ^ x2], frob(s) = [x0, x1 ^ x2, x1].

// In:  v0 = [x0, x1], v1 = [x2, _].

// Out: v0 = [x0, x2], v1 = [x1 ^ x2, x1 ^ x2], v2 = [x0, x1 ^ x2], v3 = [x1, x1].

// x kept: v29 = [x0, x1], v30 = [x2, _].
mov     v29.16b, v0.16b
mov     v30.16b, v1.16b
ext     v3.16b, v0.16b, v0.16b, #8
zip1    v3.2d, v3.2d, v3.2d
zip1    v5.2d, v1.2d, v1.2d
eor     v1.16b, v3.16b, v5.16b
zip1    v0.2d, v29.2d, v30.2d
zip1    v2.2d, v29.2d, v1.2d
