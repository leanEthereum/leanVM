// The reductions of K of an unreduced E element: c_k = d_k mod (x^64 + x^4 + x^3 + x + 1), with PMULL.

// In:  v0, v1, v2 = d0, d1, d2, each a 128-bit carry-less sum, v4 = [0x1B, 0x1B].

// Out: v0 = [c0, c1], v1 = [c2, _].

// Reduce each d = lo + hi x^64 by x^64 = 0x1B: hi * 0x1B = [t, s], s * 0x1B = [u, 0], c = lo ^ t ^ u.
pmull2  v23.1q, v0.2d, v4.2d
pmull2  v24.1q, v1.2d, v4.2d
pmull2  v25.1q, v2.2d, v4.2d
pmull2  v26.1q, v23.2d, v4.2d
pmull2  v27.1q, v24.2d, v4.2d
pmull2  v28.1q, v25.2d, v4.2d
eor     v5.16b, v0.16b, v23.16b
eor     v5.16b, v5.16b, v26.16b
eor     v6.16b, v1.16b, v24.16b
eor     v6.16b, v6.16b, v27.16b
eor     v1.16b, v2.16b, v25.16b
eor     v1.16b, v1.16b, v28.16b

// Pair c0 and c1.
zip1    v0.2d, v5.2d, v6.2d
