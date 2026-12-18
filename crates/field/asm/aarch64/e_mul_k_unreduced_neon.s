// E times K before the reductions of K: d = a * k, with PMULL.

// In:  v0 = [a0, a1], v1 = [a2, _], v2 = [k, k].

// Out: v5, v6, v7 = a0 * k, a1 * k, a2 * k, each a 128-bit carry-less product.
pmull   v5.1q, v0.1d, v2.1d
pmull2  v6.1q, v0.2d, v2.2d
pmull   v7.1q, v1.1d, v2.1d
