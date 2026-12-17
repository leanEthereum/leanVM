# Interpolation using two conjugates

**Partial result.** Write `n=4096` and let `Ω=W_4({0,…,2^28−1})`, a binary vector space of cardinality `n²` in `K`. This includes the indices below the cutoff. Use `u=W_4(x)` and `v(u)=(p_i(u))_(0≤i<n)` from [the interpolation argument](base.md). In particular `deg p_i=i`. Let `V_u` be the binary row space in `F₂^n` obtained by expanding the vector in a binary basis of `K`.

## A basis before reading individual bits

The `n²` tensors

`D_u=v(u)⊗v(u)^n,    u∈Ω`

form a basis of `K^n⊗K^n`. Powers on a vector are entry by entry. Indeed `p_i(T)p_j(T)^n` have all distinct degrees `i+nj` from zero to `n²−1`. They are a basis of polynomials of degree below `n²`, and evaluation on `Ω` is invertible. Both factors of `D_u` lie in `V_u` extended to `K`, since raising to `n` preserves binary linear combinations.

Every dual basis element in the tensor product of the two dual spaces has matrix rank at most two. Put `Z(T)=∏_(u∈Ω)(T+u)`. It is additive, as one sees by growing the subspace one basis vector at a time. At the next vector `a`, the polynomial for the larger space is `Z(T)(Z(T)+Z(a))`. Write `Z(T)=Σ_(k=0,…,24) c_k T^(2^k)`, with `c_0≠0` by the distinct roots. The Lagrange polynomial at `u` is

`L_u(T)=Σ_(k=0,…,24) (c_k/c_0)(T+u)^(2^k−1)`.

All terms with `k<12` are polynomials of degree below `n` times the constant second factor. The rest have a common first factor `(T+u)^(n−1)` times a polynomial of degree below `n` in `T^n`. Expand each part in the two bases `p_i(T)` and `p_j(T)^n`. This gives at most two outer products. Evaluations on `D_w` are the values of `L_u(w)`, as required.

For example, if a binary space `U` of dimension `r` contains `V_u` for `b` points, then `b≤r²`. If only one binary projection of each point lies in `U`, the proof of that count fails. Membership of one row in `U` need not put either of the two field vectors of `D_u` in its scalar extension.

## A sufficient count for new points

In [the rank question](early.md), after `j` successful draws the space `U` of all earlier binary rows has dimension `r=64j`. For each remaining point with `V_u∩U≠0` choose a nonzero binary row `w_u` of the intersection. Let `B` be this set of points. If the binary dimension of the span of

`w_u⊗w_u,     u∈B`

were always at least `(18/25)|B|` for these histories and some such choices, then `|B|≤25r(r+1)/36`. This follows by writing the symmetric matrices in a basis of `U`. The product of the resulting conditional success bounds from `j=2` to `56` exceeds `1/400000` by [an exact check](tensor.py). The first two draws are covered by [the split calculation](splits.md). This would suffice for the probability condition.

This dimension bound is **open**. It is not claimed for arbitrary sets of points. On the full eligible domain it is false even in the ambient space, since `n(n+1)/2<(18/25)(2^24−2^17)`. In particular, replacing the independent field tensors by their selected binary projections is a substantive gap.
