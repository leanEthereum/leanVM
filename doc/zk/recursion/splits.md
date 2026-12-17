# Which query blocks can overlap

**Partial result.** Keep the actual 4096 columns in [the probability question](early.md). Number the factors by `4,…,15`. Throughout, `W_j` denotes the normalized subspace polynomial returned by `Subspace::at` in `crates/verifier/src/whir.rs`. The denominator is the value at the basis vector of index `j`, so `W_j` is one there. See [the interpolation argument](base.md). The query at `x` only depends on `x >> 4`. Write `v_A(x)` for the vector of all square-free products of the factors `W_j(x)` with `j∈A`, including the empty product. All ranks below are over the binary field unless specified otherwise.

## A complete group of 32 queries

The 128 entries of `v_{9,…,15}(x)` depend only on `x >> 9`. I checked that they span the base field `K` for each integer quotient from `2^12` through `2^19-1`. The [release program](prototype/src/weights.rs) uses the verifier's subspace recurrence, multiplies out the 128 entries and uses one binary pivot per leading bit. Running `--high-ranks` on h3 returned 520192 instances of rank 64 for that case. Using only the first 80 entries gave 16 instances of rank 63.

Fix one such quotient. All 32 positions in it, with distinct quotients by 16, can be prescribed simultaneously. Indeed at each of the 32 low monomials, the switches for the high monomials give an arbitrary coefficient in `K`, the same at all these queries. The low monomials are polynomials of degrees 0 through 31 with nonzero leading coefficients in `W_4`. The 32 arguments are distinct. Interpolation gives every target list. The claim also applies to any subset of such a group. This checks all single-query ranks and all pairs inside one group.

## A test for two different groups

A dependence of the binary rows for two different points `x,y` gives a nonzero linear form on the 64 bits at each of them, since either block alone has full rank. Denote these forms by `ℓ_x,ℓ_y`. For a split `A,B` into two sets of six factors the two binary matrices

`(ℓ_x(a b))_{a∈v_A(x), b∈v_B(x)}` and `(ℓ_y(a b))_{a∈v_A(y), b∈v_B(y)}`

must agree entry by entry in the common subset order. Each entry is one of the 4096 coordinates of the dependence. For any nonzero linear form `ℓ` on `K` the pairing `ℓ(ab)` is nonsingular. Multiplication by a nonzero element is onto. Consequently the matrix at `x` is invertible exactly when **both** factor lists span `K`. This condition is independent of the unknown form. Thus a single split where this Boolean test differs between the points rules out any dependence.

Changing bit 4 of the index just changes `W_4` by one and leaves the higher factors unchanged. This acts by a binary change of basis on the formal subset products. The Boolean results therefore agree for the two quotients with the same `x >> 5`. If we need to decide such a tie, it is already covered by the 32-query argument. The same invariance holds on a list with lowest factor `k` when changing bit `k` and all lower bits.

## Counting

The [split program](prototype/src/splits.rs) starts with each of the 84 choices having all three lowest factors in the same half. The other half has its lowest factor at least seven. Thus its binary rank is shared among all eight representatives differing only in bits 5 through 7. There are 8323072 representatives. On h3 the first stage produced 7673264 classes, with largest size 5447 and 30038871 unordered tied pairs of different representatives.

For the 869275 representatives in classes of size greater than one, the second stage used the remaining 126 choices with factors 4 and 5 together and factor 6 on the other side. The combined 210 tests separated every representative. The program uses integers for the bit vectors and sorts the entire keys, without hash collisions. In particular there was no need to test the joint rank separately on any pair of distinct representatives.

Together these two computations imply rank 128 for any two admissible query blocks with different quotients by 16. A dependence among the 3648 rows, if one exists, must involve at least three distinct query blocks. Equality of two matrices is central here. An invertible binary matrix can be a sum of singular matrices, so the same proof does not apply to three blocks.

A second calculation used `--confirm-signatures`. It evaluated all 210 splits at each of the 8323072 representatives with bit 4 **set**, used the verifier's base multiplication and eliminated from the high bit down. It sorted the 210-bit keys and compared each adjacent pair. It too found no ties. Both computations use the same subspace recurrence in the verifier.

## A bound for the full list

Here is a bound well short of the desired full rank. It quantifies one limit of the interpolation argument on the actual 4096 positions. Put `N=2^24−2^17`, the number of allowed quotients. Draw them without replacement, and let `R_j` be the binary rank supplied by the first `j` queries. The calculations above give `R_2=128`. Work with `2≤j<57` and write `r=R_j`.

Fix the past. For each `i=0,…,22` choose a binary polynomial combination `f_i` of the first `r+i+1` novel polynomials vanishing on the past and independent of the previous choices. These spaces are nested of dimension at least `i+1` by the definition of `r`. There is room since `64·56+23<4096`. In the variable `W_4` each nonzero combination with largest chosen index `i` is nonzero as a polynomial of degree at most `r+i`. Its chance of vanishing at the next query is at most `(r+i-j)/(N-j)` after subtracting the known distinct roots.

The increase in rank is the rank on the kernel of the previous queries. On the 23-dimensional subspace just chosen, two to the negative rank is exactly the fraction of the combinations vanishing at the new point. On the entire kernel it can only be smaller. Averaging the zero combination and the `2^i` combinations at each index gives

`E[2^(−R_(j+1)) | past] ≤ 2^(−r) (r+21−j+(N−r+2)/2^23)/(N−j)`.

The right side as a function of `z=2^(−r)` is concave, being a positive multiple of `−z log₂ z` plus a linear term. It is increasing for `0<z≤2^-128` since the parenthesis exceeds two there. Consequently an upper bound on `E z` can be inserted in the right side by Jensen. Rounding the resulting negative logarithm **up** inside the parenthesis is safe. The exact rational recurrence in [moment.py](moment.py) gives

`2^956 E[2^(−R_57)] < 0.713`.

In particular `Pr[R_57≥957]>0.287` and `Pr[R_57<829]<2^-128`. There is no bound here on the chance of getting 3648. The moment estimate uses only the degree of a polynomial and the size of the argument set at each step after the first two queries. It does not use the correlations among the values at a single point that matter for receiving 64 independent bits.
