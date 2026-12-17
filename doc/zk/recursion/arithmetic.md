# Finite tests for the large arithmetic layout

**Implementation lemmas.** The following are sufficient conditions for two parts of [the early placement](early.md). They use public challenges only. See [the driver](prototype/src/arithmetic.rs).

## Three counts on the same address

Use the [distinct value version](tree-energy.md#using-distinct-values-throughout). The low and high limbs of one designated cell are `z,h∈K` and have coefficients `λ₀,λ₁`. A cell with only one limb uses `h=0`. Require `λ₀,λ₁` independent over `K` as before. Divide the memory fingerprint by `λ₀`. Write

`T=(β+α₀g)/λ₀,  U=α₁/λ₀,  V=α₂/λ₀,  w=λ₁/λ₀`.

At address `i` and count `j` the normalized value is

`z+w h+T+U g^i+V g^j`.

The order argument uses `j=0,1,2`. It needs the three constants in `z` to have degree three over `K` and distinct orbits under the `K` Frobenius, even when we fix the high limb. Require `Tr_(E/K)(V)≠0`. Distinct counts now have distinct relative traces at the same address with the same high limb. Conjugation preserves that trace. This condition costs `1/|K|` by the independent count coefficient. In the implementation the relative trace of `(v₀,v₁,v₂)` equals `v₀` by adding the three conjugates.

Let `Q` be a nonzero linear functional over `K` with kernel `span_K(1,w)`. For example use `Q(v)=v₁w₂+v₂w₁`. Require `Q(U)≠0`. For each count require

`Q(T+V g^j)/Q(U) ∉ {0} ∪ {g^i : 0≤i<2^27}`.

Then the constant in `z` lies outside `K` for **all** high limbs. It has degree three since the extension degree is prime. There is no zero for any choice of low limb. The extra exclusion of zero on the right supplies the degree and orbit tests when the address term is removed in the argument on six fresh factors. The three excluded values are computed once and compared with the powers of the generator in one pass. No loop over the high limbs is needed.

Condition on the independent limb coefficients. The nonzero test on `Q(U)` costs `1/|K|`. The shift `β` is still uniform, so a union bound for the remaining tests gives a total including the trace of at most `(2+3(2^27+1))/|K| < 2^-35`. This replaces the orbit charge of [the combined comparison](coverage.md) for these designated cells. It says nothing about the orbit condition on a pair of *equal* cells at different addresses. That case is not used here.

The local dereferences use two addresses with the same word. There the test only separates the four shifts. It suffices that `α₁,α₂` are independent over `K` since the two addresses and the two counts give nonzero differences in `K`.

## A stronger multiplication rank

In each of the forty disjoint sets take the 34 extension profiles in [the multiplication calculation](early.md#multiplication-when-the-addition-weight-is-zero). Append the 57 base profiles `φ_(16j)(x_t)` for the selected row numbers `16j+15`. Test for row rank 91 over `E`.

Why this suffices can be seen without splitting coordinates. Write `X_j=a(A_j)` with the ordinary three limb coefficients of the word fingerprint. The test lets us prescribe all 34 extension sums on `X` and the 57 extra sums on `X` independently. The latter sums have coefficients in `K`. Each therefore determines the three corresponding sums on the limbs of `A`, and conversely, since `a` is an isomorphism over `K`. Each actual query only needs a single combination of these three sums. Its coefficient on limb 1 is nonzero, by the location of that column and the query cutoff. The same disjoint sets witness that any nonzero test on the desired data sees at least forty groups. The larger matrix is only an independence test. The extra outputs need not be retained in the product comparison.

The rank witness of the early placement applies directly. In the displayed specialization the first 34 rows vanish on the reserved positions and have rank 34 on the others. The 57 base rows have full rank on the 64 consecutive reserved positions by the triangular polynomial degrees. These are ranks over the splitting field, so the same polynomial charge applies. Try a small subset first and use the entire set on a failure. Only failure on the entire set can reject.

## Other test positions

Use the first 57 positions and the 75 vertices from [the local word argument](wide-active.md#positions-for-the-extra-dereferences) in the matrix of order 132 for the extra dereferences. With the indicated specialization, rows for the 75 field profiles have pivots on the last 75 positions, and vanish on the first 57. The per-residue multiplication triples use the particular two fresh reads allocated in each group, including when other offsets of the same residue have also been assigned. The pointer test uses the actual addresses of the first 512 order switches. These are the extra zero targets allocated before any call pairs. The [secondary count ranks](combined.md) use two matrices of size 384 by 400.
