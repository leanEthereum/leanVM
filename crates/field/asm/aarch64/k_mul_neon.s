// K product: c = a * b mod (x^64 + x^4 + x^3 + x + 1), with PMULL.

// In:  v0 = [a, _], v1 = [b, _], v2 = [0x1B, 0x1B].

// Out: v0 = [c, _].

// Product: v3 = lo + hi x^64.
pmull   v3.1q, v0.1d, v1.1d

// Reduce by x^64 = 0x1B: hi * 0x1B = [t, s], s * 0x1B = [u, 0], c = lo ^ t ^ u.
pmull2  v4.1q, v3.2d, v2.2d
pmull2  v5.1q, v4.2d, v2.2d
eor     v3.16b, v3.16b, v4.16b
eor     v0.16b, v3.16b, v5.16b
