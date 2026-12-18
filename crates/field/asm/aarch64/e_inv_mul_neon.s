// E inverse, step 4: the operands of m * n, n the inverse of the norm.

// In:  v0 = [n, _], v2 = [0x1B, 0x1B], v29 = [m0, m1], v30 = [m2, m2].

// Out: v0 = [m0, m1], v1 = [m2, m2], v2 = [n, n], v4 = [0x1B, 0x1B].
mov     v4.16b, v2.16b
zip1    v2.2d, v0.2d, v0.2d
mov     v0.16b, v29.16b
mov     v1.16b, v30.16b
