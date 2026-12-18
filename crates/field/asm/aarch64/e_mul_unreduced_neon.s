// E product before the reductions of K: d = a * b folded by y^3 = y + 1, with PMULL.

// In:  v0 = [a0, a1], v1 = [a2, a2], v2 = [b0, b1], v3 = [b2, b2].

// Out: v6, v17, v18 = d0, d1, d2, each a 128-bit carry-less sum.

// Swapped halves: v5 = [a1, a0].
ext     v5.16b, v0.16b, v0.16b, #8

// Products a_i b_j: v6, v7 = a0 b0, a1 b1; v16, v17 = a1 b0, a0 b1; v18, v19 = a0 b2, a1 b2; v20, v21 = a2 b0, a2 b1.
pmull   v6.1q, v0.1d, v2.1d
pmull2  v7.1q, v0.2d, v2.2d
pmull   v16.1q, v5.1d, v2.1d
pmull2  v17.1q, v5.2d, v2.2d
pmull   v18.1q, v0.1d, v3.1d
pmull2  v19.1q, v0.2d, v3.2d
pmull   v20.1q, v1.1d, v2.1d
pmull2  v21.1q, v1.2d, v2.2d

// v22 = a2 b2.
pmull   v22.1q, v1.1d, v3.1d

// Fold by y^3 = y + 1, with v19 = a1 b2 ^ a2 b1.

// d0 = a0 b0 ^ v19, d1 = a0 b1 ^ a1 b0 ^ v19 ^ a2 b2, d2 = a0 b2 ^ a1 b1 ^ a2 b0 ^ a2 b2.
eor     v19.16b, v19.16b, v21.16b
eor     v6.16b, v6.16b, v19.16b
eor     v19.16b, v19.16b, v22.16b
eor     v17.16b, v17.16b, v16.16b
eor     v17.16b, v17.16b, v19.16b
eor     v20.16b, v20.16b, v22.16b
eor     v18.16b, v18.16b, v7.16b
eor     v18.16b, v18.16b, v20.16b
