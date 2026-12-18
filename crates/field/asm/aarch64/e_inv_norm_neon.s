// E inverse, step 2: the operands of the norm x * m.

// In:  v0 = [m0, m1], v1 = [m2, _], v29 = [x0, x1], v30 = [x2, _].

// Out: v0 = [x0, x1], v1 = [x2, x2], v2 = [m0, m1], v3 = [m2, m2]; m kept: v29 = [m0, m1], v30 = [m2, m2].
mov     v2.16b, v0.16b
zip1    v3.2d, v1.2d, v1.2d
mov     v0.16b, v29.16b
zip1    v1.2d, v30.2d, v30.2d
mov     v29.16b, v2.16b
mov     v30.16b, v3.16b
