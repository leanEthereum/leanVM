// E square: c = a^2 mod (y^3 + y + 1), with PMULL.

// In:  v0 = [a0, a1], v1 = [a2, _], v4 = [0x1B, 0x1B].

// Out: v0 = [c0, c1], v1 = [c2, _].

// Squares: v5, v6, v7 = a0^2, a1^2, a2^2.
pmull   v5.1q, v0.1d, v0.1d
pmull2  v6.1q, v0.2d, v0.2d
pmull   v7.1q, v1.1d, v1.1d

// Fold by y^4 = y^2 + y: d0 = a0^2, d1 = a2^2, d2 = a1^2 ^ a2^2.
eor     v6.16b, v6.16b, v7.16b

// Reduce each d = lo + hi x^64 by x^64 = 0x1B: hi * 0x1B = [t, s], s * 0x1B = [u, 0], c = lo ^ t ^ u.
pmull2  v23.1q, v5.2d, v4.2d
pmull2  v24.1q, v7.2d, v4.2d
pmull2  v25.1q, v6.2d, v4.2d
pmull2  v26.1q, v23.2d, v4.2d
pmull2  v27.1q, v24.2d, v4.2d
pmull2  v28.1q, v25.2d, v4.2d
eor     v5.16b, v5.16b, v23.16b
eor     v5.16b, v5.16b, v26.16b
eor     v7.16b, v7.16b, v24.16b
eor     v7.16b, v7.16b, v27.16b
eor     v1.16b, v6.16b, v25.16b
eor     v1.16b, v1.16b, v28.16b

// Pair c0 and c1.
zip1    v0.2d, v5.2d, v7.2d
