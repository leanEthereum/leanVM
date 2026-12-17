# Counting the product characters of small rank

This is the base case of [the candidate batch theorem](batch.md). Use its notation for `G` and take no other characters. We need a bound on the **expected count** of nonzero characters of rank at most `2u` over the independent input pairs. All tape estimates here are before conditioning on the public tests.

## Graphs on the slots

For each label the 31-dimensional residual test is a functional on the span of the off-diagonal products `d_i d_j` of the public embedding polynomials. Write its values as an edge array on the sixteen slots. On one pack parity this is the whole edge array. On the other add a scalar multiple of `d_i(s)d_j(s)`, with `s` the packing point, for the extra endpoint in `G`. Remove the common nonzero old equality factors. These descriptions are precisely [the first endpoint calculation](endpoints.md). In particular the two arrays determine the character, and if the extra scalar is nonzero their difference is nonzero on every edge.

On the left use slots 2 to 15 in each pack outside the fixed prefix. Call this the restriction. By direct binary elimination of the public polynomial coefficients in [quadratic.py](quadratic.py), the full edge span has dimension 31 and the restriction has dimension 29. The only edges whose individual removal lowers the full rank are `(2,3)` and `(4,5)`. Thus a nonzero functional that is zero on the restriction must be nonzero on **at least two** edges. These calculations use only the packing code. Extension to `E` preserves the ranks.

Write `C_(t,i,j)` for an edge array in a given parity. On one pack the binary polar matrix of the test is alternating, and its off-diagonal entries are

`tr(sum_t A_t(P) C_(t,i,j) M_t(D_(t,i),D_(t,j)))`.

Here `tr` is the absolute trace, `A_t` the old pack weight and `D_(t,i)` the pair of array differences from the random input pair in slot `i`. The bilinear form `M_t` is the one in [the pack calculation](packs.md), with the old segment coordinate. The off-diagonal entries come from multiplying two distinct slots. Single-slot terms are unary functions of one switch and vanish on taking the polar form. Thus the rank of the full matrix on the tested packs is at least twice the number `B` of packs with a nonzero matrix. Use a two by two principal minor at any nonzero edge. The blocks are disjoint across packs. The rank on the required first kernel is at least `2B-384` by the right-side correction in [the batch theorem](batch.md).

## Scalar tests on up to three edges

Outside an exceptional tape set, for each label and any nonzero field combination supported on up to three distinct edges,

`Pr[sum_(i,j) a_(i,j) M_t(D_i,D_j) = 0] ≤ 1/100`.

Here the probability is over the random pairs in one pack. The coefficients may be chosen after the public tape, and even the locations of the three edges may be chosen then. No independence between arrays on the same call is used.

First specialize the old segment coordinate to zero. For one selected edge condition on every slot except its endpoints. Both first-array differences are independent uniform binary vectors. The scalar has the single-array bilinear form on this edge, with a nonzero factor, plus affine terms. Its probability of zero is at most `2^-16` on the local weight event of [the joint calculation](joint.md). Indeed in each five-cycle the scalar character of the bilinear form has binary rank at least two if it detects any selected coefficient. Adding an affine term cannot increase the bound `1/4` on that cycle's absolute mean, by averaging first over one of the vectors. Average over characters on the 42 independent entries as in that calculation.

For a set of `k≤3` edges take four independent samples of their `k` values. At segment zero the probability of failing to span `E^k` is at most `binom(4,k-1)·2^(-16(5-k))≤6·2^-32`. In case of failure some `k-1` samples span all the others inside a proper subspace. Apply the scalar bound to any nonzero functional killing that span. For any successful sample one nonzero minor has degree at most three in the old segment coordinate. On the actual independent segment draw, the fraction of samples losing rank exceeds `2^-27` with probability at most `3·2^27/q`. If the assertion about scalar tests failed, the four rows would fall in one hyperplane with probability above `10^-8`. This contradicts `6·2^-32+2^-27<10^-8`. Sum over fewer than `2^22` choices of labels and edge sets.

Fix a parity and a label with at least `a` nonzero edges, where `1≤a≤3`. On all tested edges take a common random subset, with independent fair inclusion bits. For this label, the probability that the sum of the corresponding scaled field entries is nonzero is at least

`(1-2^-a)·99/100`.

To prove it, fix the input pairs. Condition on the subset outside `a` selected edges. The most likely value of the sum on the selected edges has probability equal to the mass at zero, by linearity on their subset bits. Average this mass over the input pairs. The empty subset always gives zero. Each nonempty one has probability at most `1/100` by the scalar estimate. This reasoning also applies when some edges share a slot.

## From scalar tests to a number of packs

For `n=15,17` use the bounds `W_s` in `weights[n]` of [the certificate](quadratic.py) on the number of nonzero traces in the corresponding code on `n` pack bits. The coefficients of the old pack weights are arbitrary elements of `E` on a support of size `s≤12`. Constant nonzero scales can be removed. For `s≥2` use [the weight recurrence](weights.md) with starting charge 158 and one initial entry. The certificate uses positive decreasing weights `z^w` for the Hamming weight `w`. It checks the two needed bounds on logarithms by integer powers. In a start with `j` ratios the polynomial zero cost per label is at most `2^(-192+bit_length(j))`. Thus a start of size `m` uses the exponent

`min(floor(m log₂(2/(1+z))), (192-bit_length(j))s) - charge`.

At each subsequent ratio double this exponent, finally subtract `192s` and divide by `log₂(1/z)`. The integer bounds round the saving down. The charge per check is at most `2^(2-charge)`.

For one label take two disjoint sets of six low bits. A list of the 64 monomials fails independence with probability at most `6·2^64/(q-1)`. Both failures cost the square. With any successful list divide the remaining bits into two disjoint extensions of `floor((n-6)/2)` bits, omitting a spare bit. Check by the same argument with charge 77. Each extension gives the bound on its own subcube at every nonzero scale, hence the same fraction on the whole cube. Conditional on the common low list both failures cost at most `(6·2^-75)²`. Count both choices for the list and all twelve labels. These arguments, like all code estimates here, need no efficient distance test. They are probability calculations. The high probability events used in the proof need not be located by the sampler.

For any `s` designated labels assume each has at least `a` nonzero edges on the slots in use. The common random subset just studied gives a field vector with expected number of nonzero coordinates among those labels at least `s(1-2^-a)·99/100`. The certified weights increase weakly and `W_j/j` decreases weakly for positive `j`. Therefore the expected number of positions with nonzero trace on the whole cube is at least `(1-2^-a)·(99/100) W_s`. Use the **same** pair data and random subset to sum this expectation across positions, since their marginal law is the same everywhere. For fixed data the subset trace is one with probability exactly one half on a nonzero binary graph, zero otherwise. Doubling the bound gives a lower bound on `E B`. For `a=1,2,3` we use the rounded factors `0.98,1.48,1.71` respectively.

For the ordinary parity cubes use 17 free bits. Delete up to 128 fixed packs per parity, subtracting 128 from each lower bound. In the protected set use 15 free bits and all sixteen slots without deletion. In that use the edge arrays on the two parities coincide. For the actual experiment with independent pairs across packs the nonzero indicators are independent, although their probabilities can differ.

## Classes and tail bounds

Call a restricted graph small if at most two edges are nonzero, including an empty graph. The following four cases give the count exponents `m`, the lower means `μ` after rounding down and the number `n` of trials used in `histograms` of the certificate.

1. Both restrictions vanish for every label. All endpoint coefficients are zero. If `s≥1` labels have a nonzero residual, they have at least two nonzero edges each in the protected set. Count at most `2^(384s+12)` choices for the residuals and their support. Use that set with the factor for two edges. This gives twelve classes.
2. Every restriction is small and at least one is nonzero. Again all endpoint coefficients vanish since the difference otherwise has every edge. Per label choose at most two edges among 91, their two field entries and the residual lift of dimension at most two. This costs at most `2^781` choices. Use one nonempty restriction and the one-edge bound on both parities.
3. At least one restriction is large, but no label has two large restrictions. In each label choose one small side, its array, a lift and the extra scalar. This costs at most `2^974` choices. Use the three-edge bound on just one parity.
4. For `s≥1` labels both restrictions are large. Count `2^6144` choices for each such label, `2^974` for the others and `2^12` for the support. Use the three-edge bound on both parities with those `s` labels. This gives twelve further classes.

If the rank is at most `2u` then `B≤u+192`. The expected count within one class is at most

`2^(m - floor(72 max(0, μ-u-192)²/(25n)))`.

Indeed the independent indicators have lower tail at distance `a≥0` from their mean bounded by `exp(-2a²/n)`. For a single centered indicator the log moment generating function and its first derivative vanish at zero, and its second derivative is a Bernoulli variance under tilted weights, at most `1/4`. Integrate twice and use the exponential moment at `-4a/n`. Use `1/ln 2>36/25`. There is no union bound over all linear characters of the large disclosed array. This expected count is what enters the [final summation](batch.md).
