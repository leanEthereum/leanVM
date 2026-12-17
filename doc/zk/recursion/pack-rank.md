# Rank across a pack split

This page gives the left-side estimates for [the candidate batch theorem](batch.md). It adapts the [independent input calculation](packs.md) to a rank on switch bits. The difference matters. A switch variation is zero half the time. In return we estimate the probability of a kernel directly.

## One rectangle

For `1≤k≤17` fix bit `k` to one value and fix the high bit to zero. For `k=18` just fix the high bit to zero. Group the packs by all the remaining bits above `k`. There are `g=2^(17-k)` groups for `k<18`, one group for `k=18`. Split each group on bit `k-1`. Use just slots 2 to 15 in the two sides. Each side has `n=14·2^(k-1)` positions before deleting fixed calls.

For a character whose last nonzero piece is at bit `k` let `s` be the number of active labels on the fixed value of that bit. Contributions from the other side of bit `k` and all earlier rounds vanish across this split. The rank on the union of these disjoint rectangles before the linear correction is the sum of their ranks. After correction subtract 384 once. The field factor in each label is its tested coefficient, the old equality factor on the higher coordinates, and the product of the two opposite factors on the new coordinate `k-1`. The remaining factors within each side are the new slot weights and the equality profile on the new coordinates strictly below `k-1`. This follows by expanding the cofactor at an endpoint as in [the pack calculation](packs.md).

For a binary matrix of rank `r` the mean of the sign of its bilinear form on independent uniform bit vectors is `2^-r`. Average one vector first. Thus, averaged also over the input pairs in a rectangle, this quantity equals

`F(c)=E ψ(sum_t c_t M_t(A_t,D_t))`.

Here `M_t` is the old-segment form in [the pack calculation](packs.md) and `ψ` is the absolute trace sign. Each array on one side, `A_t` or `D_t`, is the sum with the indicated new low weights of independent variables `ξ ΔS_t`. A variable uses a fresh random input pair to give its array difference `ΔS_t`, and a fair bit `ξ` common to all labels in that position. Set the difference to zero at a fixed input. The scalars `c_t` include the higher factors above. The product of these nonnegative numbers over groups bounds the expected inverse power of two of the rank, with equality before the correction. The sums over labels are tested jointly. Only the two sides and different positions have independent input pairs.

## Small and intermediate groups

Use this estimate for `k≤11`. For the moment fill even the fixed positions independently. Take `2^j` groups varying the first `j` higher bits, and average the product of their factors over the `s` nonzero starting coefficients. As in [the weight calculation](weights.md), one can first allow zero and pay a factor below two. The unrestricted average is the probability that each of the `s` field coefficients of the test is zero in the expanded expectation. We bound its mean over the internal tape parameters. Remove scales and use independent nonzero ratios for the `j` higher bits. For all uses of ratios we couple to the independent native draws as in [the pack calculation](packs.md).

For a label, the coefficient is a polynomial in these higher ratios, the new low pack coordinates, the packing draw, the old segment and the local draw producing the position weights. These sets of variables are independent across labels. The potentially shared pack points enter only at disjoint low and high coordinates in these two roles. The degree is below 256. In detail the two embeddings together use degree at most 92 after the quadratic substitution, the low coordinates at most `2(k-1)`, the old segment one, the higher ratios at most 17 and the local weights at most 13.

Here is an identity test for that polynomial for fixed paired data and variation bits. A zero polynomial has every coefficient of the distinct higher monomials zero. Within each group specialize the low coordinates to a Boolean vertex, selecting one matched pair of packs across the split. Set the old segment to zero. With probability at most `2·2^-14` one or both sets of active slots in this pair are empty. Otherwise a product of two selected embedding polynomials is nonzero. Before substituting the quadratic packing point take a degree with a nonzero coefficient in one such product. Substitution of a nonconstant polynomial is injective, so the identity can be checked in the original variable. The coefficient matrix on the two sets of slots is then a nonzero binary matrix.

For the tested polynomial to be identically zero, the bilinear coefficient at this degree must vanish separately at each of the 1600 bit positions. For the first layer select a complete word by a Boolean specialization. Its 64 binary coefficients are separated by the basis powers. For other layers use the local point and combiner zero, followed by invertibility of the public transpose. This is an argument about formal coefficients. It does not require independence of states in different layers.

On the first arrays of the selected differences use two disjoint adjacent pairs in each five-cycle, giving 640 independent tests at this label. In each pair the coefficient is a nonzero binary bilinear form on independent uniform bit vectors. In particular the forward and reversed terms use disjoint coordinates and cannot cancel identically. A nonzero binary bilinear form is zero with probability at most `3/4` by averaging over one vector. Thus the remaining chance is below `2^-265`. Matched pairs of packs are disjoint. The chance of a polynomial identity at any active label is at most

`s·(2·2^-14 + 2^-265)^(2^(k-1+j)) ≤ s·2^(-12.9·2^(k-1+j))`.

On the other data use the polynomial zero bound with independent parameters per label, costing at most `2^(-184s)`. For this last inequality on nonzero field elements use the strict degree bound, at most 255. These arguments do not condition on the success of the tape coupling.

Put `d=min(184s, floor(12.9·2^(k-1+j))-4)`. Add `2^-d` to the product in each starting group of `2^j` rectangles and normalize by `1+2^-d`. The expected mean of this modified quantity is at most `2^(2-d)`. Indeed the identity term before allowing the extra summand is at most `(12/16)2^-d`, and the polynomial term at most `2^-d`. The support adjustment is `(q/(q-1))^s`, much less than the factor two used above.

Use the squaring recurrence of [the weight calculation](weights.md) for the remaining high bits. At the start set `b=d-2-c`, with `c=148` for one label and 159 for more. Except at cost `2^-c` per check the final mean is at most `2^(-(g/2^j)b)`. Each new ratio acts by an independent multiplier in every active label. The expected next mean conditional on all preceding parameters is exactly the current mean squared. These tests concern the mean over all starting coefficients, not one specified character.

Sum over the fewer than `2^(192s)` actual coefficient vectors. To discard the groups meeting the fixed prefix lose at most `d·2^max(0,7-k-j)` bits, since the modified numerator is at least `2^-d`. Undoing the normalization costs less than one bit for any start used for a positive saving. The remaining product is an upper bound with fixed inputs as well, since each omitted factor costs at most one. Markov's inequality over the direction pairs now gives a rank at least

`(g/2^j)b - d·2^max(0,7-k-j) - 1 - 192s - c`

simultaneously on that support, except at further cost `2^-c`. Specifically sum the expected `2^-rank` over all its coefficients and bound the chance that one rank is too small. The choice of `j` maximizing this certified bound is made before any draw. This is `block_bound` in [quadratic.py](quadratic.py).

## Larger groups

For `9≤k≤18` take the weight `w` in `low_weight` of the certificate. Use `k-1` ratios and fourteen independent low weights, charge 147 for support one and 158 otherwise, taking the minimum over supports. For `k≥11` improve the one-label estimate using three disjoint triples of ratios to obtain 112 independent elements. The failure of a triple costs at most `3·2^112/(q-1)` given the common slots. As for [the 15-bit and 17-bit estimates](product-rank.md), given a successful triple use two disjoint extensions and require only one to work, with charge 78. The failure charges use all three possible choices for each of the twelve labels. The first term in the expansion of the weight mean uses a list of length fourteen or 112 times the number of monomials. A nonempty subset still gives a nonzero polynomial for each label.

Use the collision probability `p_t(v)=Pr[v·ΔS_t=0]` with the ordinary pair difference. Given `A`, first average over the independent positions on side `D`. At a position the signed mean of a test of an ordinary difference is the square of the corresponding single-input signed mean. With the extra switch bit the factor is one half plus one half of this square. These factors are nonnegative. The sum of their deficits from one is at least `w(1-y)` if any active label has `p_t(M_t(A_t,·))≤y`. To see this, use one common random pair to calculate the sum of deficits. If the indicated label gives a nonzero field coefficient the weight estimate applies to that vector, regardless of the other coefficients. The same statement holds for a test of `A_t` in one label. The bound on the product is therefore

`J(y)=exp(-w(1-y)) ≤ 2^(-36w(1-y)/25)`.

For incomplete groups use the original list with up to 4096 positions deleted and subtract 4096 from `w` on both sides, or use the trivial bound. This is a loss on just one group for these sizes.

### Lists

At `k=9,10,11` use the [short list argument](packs.md) with `(h,x)=(8,0.210),(10,0.281),(14,0.402)` respectively and `y=x`. The lists in the auxiliary tests use ordinary input differences, without the extra switch bit. The new folded sums enter that proof only through the single-label and many-label bounds called `J` there. Substitution gives

`F(c) ≤ J(x) + 24 x^(-h) (J(x)+2 x^(-h) q^(-(h-7)))`.

In particular `x^(2h)>2^-37` as needed for the list certificate. Since `x^(-h)<2^19` this gives the saving in `short_list`. Ignore the incomplete group. Charge the same list rank exception as in the earlier calculation with these three lengths.

### A weighted cover

At `12≤k≤18` the following modification of [the subspace cover](packs.md) is useful. It avoids paying for the number of pieces. Write `p` for the relative mass threshold, `d` for the binary dimension cutoff, using `p/100` for the code parameter named `p`. Put `y=p+1/32`. Work with the measure of an ordinary difference on the binary pair space. While remaining mass exceeds `1/64`, restrict to a subspace of codimension at least `d+1` in the current subspace whenever that retains at least fraction `p` of the current conditional measure. Remove the piece in the resulting subspace and repeat. This is a finite argument on measures. The pieces need not be computed.

After `l` restrictions the retained mass exceeds `p^l/64` and is at most `2^(1600-l(d+1))` by uniformity on the first array. Thus the depth is less than the integer `depth` in the certificate. Every carrying space projects onto at least `1600-a` binary dimensions in the first array with `a=floor(log₂(64/p^depth))`. For each pair of spaces the old-segment form has rank at least `R=1280-2a` on them at segment zero, by restricting the public rank-1280 form. Loss of this rank on a segment draw costs at most `1280/q` for each fixed pair. Weight the pairs by the product of the two piece masses. Except at cost `2^14·1280/q` the total mass of bad pairs is at most `2^-14`. Thus spaces that have more than `1/128` bad partner mass have total mass at most `1/128`.

If `p_t(v)>y`, spaces whose image by `v` has binary dimension at most `d` have mass above `1/64`. Otherwise on all but at most `1/64` such mass and `1/64` remainder the kernel captures at most fraction `p`, contradicting the inequality. There are at most `2^(2+d(192-d))` binary subspaces of dimension `d` in the field by counting bases.

Apply this to `v=M_t(A_t,·)`. If the collision threshold is exceeded then more than `1/128` mass lies on carrying spaces `H` with a small image and bad partner mass at most `1/128`. Average over these outer spaces instead of taking their union, multiplying the bound by 128. For each fixed such `H` sum over candidate binary image spaces `B` of dimension `d`. By orthogonality the probability that `M_t(A_t,H)⊆B` is the mean signed linear test of `A_t` against `M_t(·,sum_i z_i h_i)`, where `h_i` is a binary basis of `H` and the `z_i` are independent uniform in the trace orthogonal complement of `B`.

This mean is bounded by `J(y)` except for coefficients with collision probability above `y`. In that case more than `1/128` partner mass has small image and good pair rank. Again multiply by 128, take the weighted sum and sum over the possible partner image spaces. For each such pair take `R` pivot rows and columns, fix all other `z_i`, and apply injectivity. The `R` inputs have `(192-d)R` random bits. At most `dR` bits of output are allowed. The probability is bounded by `2^(-(192-2d)R)`.

With `L=2+d(192-d)+7` the two estimates give

`F(c) ≤ J(y) + 12·2^L (J(y)+2^(L-(192-2d)R))`.

The code `cover` uses the smaller saving less five bits for the three summands and constants. The weighted bad-pair estimate is over ordinary differences only and remains valid when the folded sums use the switch bits.

### Finishing the pack ranks

Multiply the bounds over the `g` disjoint rectangles for each fixed side and coefficient vector. The exponent is the value computed by `large`. Count at most `2^(192s)` coefficients per support and use Markov's inequality with charge 159. In `pack_bounds` choose the larger of the two precomputed estimates, then take off 384 bits for the linear correction. The final rank lower bound is independent of all lower character coefficients.

The small-group and large-group estimates in the overlap may use common variables. No product of their success probabilities is needed. The charges in [the certificate](quadratic.py) cover both choices. Use up to 22 side tests for the small groups, eighteen checks apiece, and up to 36 final Markov tests across all groups. At the last Markov step one needs only the preselected better estimate. This is why there is only one such charge per side and support in the [joint bound](batch.md).
