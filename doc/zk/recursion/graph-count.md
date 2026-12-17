# A count using the rank of a whole pack

**New paper argument for review.** The [integer certificate](compressed.py) uses the entire binary rank of the sixteen-slot polar matrix, instead of giving every nonzero matrix a credit of two. This closes a numerical gap in the proposed `2^22` batch. The credit is for the comparison in [the compression argument](compression.md). The counts here do not include any additional commitments or bus products.

## Positions and cuts

Use 18 pack bits. On the side with bit 17 zero, called the left, the following positions are available for testing. In each of them take a pair of independent uniform inputs and one fair switch. Choose all pairs independently in this calculation. Ultimately one can fix the pairs as public advice by averaging over them and rejecting some public tapes.

- In every left pack use the nine slots `2,3,5,7,8,10,11,13,14`, called the restriction.
- In every left pack with bit 16 one, use all sixteen slots.
- Put the fixed calls on the **right**. There are no deletions in the tested packs.

Refer to the groups of characters in [the large calculation](batch.md). The earlier pieces are `G` and the two endpoints at each pack bit `1,…,17`. In place of the segment piece use the eight functions in each of the twelve labels of [the compressed comparison](compression.md), with `δ=11`. The character count needs the following three rank properties of the other positions.

1. A left variation can be corrected on the right to fix all the required linear data except at most two field equations. It therefore costs at most 384 binary ranks to use the left rectangles.
2. At the right endpoint of bit 17 on `s` active labels there is a lower bound `192(57s-34)` independent of the earlier coefficients.
3. A test with a complementary coefficient in `s` labels has rank at least `192·11s` independently of all the earlier terms, on the kernel used for this support.

We work conditional on these properties. Only the first is used to bound the rank of a product test alone.

For the left endpoint ranks use [the pack estimate](pack-rank.md), with the following changes. For `k<16` calculate separately for the two halves on bit 16, one with nine slots and one with sixteen. There are `2^(15-k)` groups in each half. The rectangles use disjoint rows and columns and there are no cross terms between them for a last active bit `k`. Add their rank bounds and subtract 384 just once. For `k=16,17` use nine slots in one group, taking the indicated value of bit 16 for `k=16`. The right endpoint at bit 17 has its separate bound.

In the small-group calculation with `n` slots the identity probability for one matched pair and label is at most `2·2^(-n)+2^-265 ≤ 2^(-(n-1.1))`. Use `n=9,16` in the code weight on the low positions too. Charge 28 for the public exceptional tests. The list lengths, thresholds, subspace parameters and choices between the estimates are in `pack_part` of the certificate. The low list has independent entries since it uses a subset of the embedding basis. No deleted group or missing pack has to be paid for. Use the larger applicable lower bound. The charges concern tests of the public pairs and the public tape. They will be included in the rejection probability.

## Field tests on an arbitrary set of edges

The scalar on an edge of the product test is `M_t(D_i,D_j)` in the notation of [the original product count](product-rank.md). Here the `D_i` are differences of arrays at two independent inputs. With a small public exception, in any one label and for **every** nonzero linear combination of distinct edges the probability of zero is at most `2^-21`.

To see this, fix one edge with a nonzero coefficient and all the inputs outside it. The test now has its bilinear term on this edge plus separate affine terms. If its zero probability is `p`, then drawing two independent copies on each end gives all four corners zero with probability at least `p⁴`. This follows by applying Cauchy-Schwarz twice to the zero indicator. Adding the four corners leaves just the original nonzero coefficient times `M_t(D_i+D_i',D_j+D_j')`. That event no longer involves any of the coefficients of the test.

At old segment coordinate zero each end of this last form is an independent uniform binary array in its first component. Choose 128 entries of the public position weight vector, one in each of 128 disjoint five-cycles. In the first label use all 64 positions in two rows of lanes, one full lane in each. In later labels choose any such entries. They are independent over the binary field except at cost at most `128·2^128/q` per label. For the first label, specializing to a word containing a selected nonempty subset gives a nonzero sum of basis powers. For later labels set the combiner to zero, use invertibility of the binary transpose and select a nonzero coefficient by a Boolean specialization. This is a test of public weights only.

As in [the joint argument](joint.md), a character detecting the chosen coefficient in one cycle has binary bilinear rank at least two there. Characters on the selected coefficients give 128 independent bits. Averaging the signs therefore bounds the probability of zero by `(5/8)^128 < 2^-86`. For every sample nonzero at old segment coordinate zero the probability over the old segment draw of becoming zero is at most `1/q`. Thus outside a set of draws of probability at most `2^85/q` the additional probability is at most `2^-85`. The fourth root gives the stated bound simultaneously in all coefficients. There is no need to union over the edge sets.

## Inverse powers of the rank

For one parity and label write `C_(t,i,j)` for the edge coefficients, as in [the original definition](product-rank.md). The two arrays in that label differ by the extra endpoint coefficient times the nonzero packing weight product on every edge. The binary matrix `D_p` on a pack has diagonal zero and entries

`tr(sum_t A_t(p) C_(t,i,j) M_t(D_i,D_j))`.

Use just the slots in a chosen set. The matrix rank is a binary rank. For independent uniform binary vectors `x,y` indexed by those slots,

`2^(-rank D_p) = E_(x,y) (-1)^(xᵀ D_p y)`.

Each vertex has one of four colors given by `(x_i,y_i)`. An edge contributes to the field combination exactly when its two colors are distinct and nonzero. Say the coloring misses the graph if no edge with nonzero coefficient contributes. If this has probability at most `p₀` for one designated label, that label has a nonzero combined scalar with probability at least `(1-p₀)(1-2^-21)` by the preceding argument. Other labels can be arbitrarily dependent on it.

On a cube of `N=2^n` packs use the same random coloring and input differences in calculating the sum of the expectations over packs, since the marginal is identical. By the [weight bound](weights.md) the total number of negative signs is at least `w_n` whenever at least one field coefficient is nonzero. The [certificate](compressed.py) uses `w_15=11172` and `w_16=25328`, with a starting charge of `15+ceil(log₂ binom(12,s))` for support size `s`. All label scales on a subcube are nonzero and can be removed. Consequently

`mean_p E 2^(-rank D_p) ≤ 1 - (2w_n/N)(1-p₀)(1-2^-21)`.

The matrices at different packs use independent pairs, so the expected inverse power of two for the sum of ranks is a product. Apply the arithmetic-geometric mean inequality. Write `S(p₀,n)` for a lower bound on the negative base-two logarithm of that product. In `score` the mean is rounded up to a multiple of `2^-24`, then raised to power 4096 and bounded by a power of two, before accumulating the groups of 4096.

One can apply this on all packs of one parity using the restriction, giving `n=16`. Alternatively use one parity on each value of bit 16 with `n=15`, on the restriction when bit 16 is zero and all the slots when bit 16 is one. If the endpoint coefficients vanish one can also use all sixteen slots with bit 16 one, both parities together, at `n=16`.

## Missing every edge

Here is the graph extremum used by `profiles`. For each size `n` and number of edges `e`, write `p_n(e)` for the greatest probability that a uniform coloring misses the graph. Shift edges from vertex `b` to vertex `a<b`, moving exactly the edges `bi` for which `i≠a` and `ai` was absent. This weakly increases the number of misses.

Indeed fix a coloring on the remaining vertices. If it already detects an edge there is nothing to count. Otherwise the allowed nonzero colors of `a,b` before testing `ab` form two palettes `P,Q`. Each is empty, a singleton or the full three colors. Zero is always allowed. After shifting, the first palette is `P∩Q` and the second contains `P∪Q`. For comparable palettes the number of possible pairs cannot decrease even if `ab` is present, by symmetry. For incomparable palettes there were two different singletons and all the common neighbors have color zero. The new palettes are empty and full. With no edge `ab` both counts are four. With the edge, the count is `1+|P|+|Q|+|P∩Q|` before the shift and four after it.

Every nontrivial shift reduces the sum of vertex indices over all edge ends. In the resulting graph either the last vertex is isolated or the first is universal. Indeed if `in` is present the edge `1n` must be present, and then all `1j` must be present. Removing that vertex and repeating gives the recurrence. Adding an isolated vertex multiplies the miss count by four. Adding a universal vertex to a graph on `j-1` vertices gives the old count for color zero and `3·2^(j-1)` additional choices. Maximize over the two possibilities. Each construction is itself a graph, proving exactness. Deleting edges also shows that `p_n(e)` decreases weakly.

If no one vertex touches every edge, the maximum degree `d` is less than `e`. At a vertex of degree `d` color zero contributes at most `p_n(e-d)/4`. A nonzero color contributes at most `(3/4)·2^(-d) p_n(max(0,e-d²))`. Indeed its neighbors are restricted to two colors and deleting them removes at most `d²` edges including those at the center. Also a greedy matching has at least `ceil(e/(2d-1))` edges, each independently missed with probability `5/8`. Take the smaller of these two bounds, maximize over `d`, and retain also the general bound. This is `miss_bound`.

## Counting the edge arrays

The binary ranks of the 120 full and 36 restricted products are 31 and 24. The 36 restricted products are distinct and nonzero. Some of the 120 full products coincide. Removing any one vertex leaves rank at least 30 in the full graph and at least 21 on the restriction. These are finite checks on the public arrays in [the certificate](compressed.py).

In one label with at most `e` restricted nonzero entries on a specified parity, `core_cost(e)` bounds the cost in bits, including the extra endpoint scalar. One option is to use all `32·192` bits. Another specifies the support among 36 edges and its entries, then eight field elements for a lift. For the last option, the `36-e` zero positions contain at least `r=ceil(log₂(37-e))` linearly independent products. This follows by counting distinct nonzero vectors in a binary space. Select `r` independent zeros in at most `binom(36,r)` ways. Each imposes a separate field equation even with the extra endpoint present. Use `32-r` free field values.

Suppose at least one extra endpoint scalar is nonzero. On that label the two restricted supports together contain all 36 edges. Take `e` to be the smaller of the two maxima across labels, one maximum per parity. Choose the smaller side at cost one bit. The price for the class is at most `1+12 core_cost(e)`. The other maximum is at least `max(e,36-e)`. For the saving add `S(p_9(e),16)` and `S(p_9(max(e,36-e)),16)`. This is `mixed`.

Otherwise the two parity graphs agree. In one nonzero label let `e,f` be the restricted and full counts. Price it at the least of the following costs.

- Use `core_cost(e)-192` since the endpoint is fixed.
- Use the full support of size at most `f` and its entries. They determine the functional.
- If the restriction is a nonempty star, use four bits for its center and ten field values. Removing the center gives at least 21 independent zeros.
- For a full star use four bits and one field value.

Group the characters by the parameters `e,f` and the two star flags of a label of largest price `b`. The number of characters in that group is at most `2^(12(b+3))`. To justify the three bits, for each label there are six possible tests for price at most `b`. They are the unrestricted count, the two support cutoffs, the independent zeros and the two stars. The support cutoffs are nested, so take the largest qualifying support in each. For the independent zeros take the smallest qualifying number, since more independent zeros also give this number. Thus each test contributes at most `2^b` possibilities and the zero label can be included. No label index is needed for this bound.

Use the designated label to bound the miss probabilities `a,z` on the restriction and full graph respectively. The three ways of using the packs described above give a saving of at least

`max(2 S(a,16), S(z,16), 2(S(a,15)+S(z,15)))`.

In this formula each product uses disjoint packs. The maximum only selects which bound to use. This is `same`.

## Putting the counts together

For each product class of price `m` and saving `v`, the expected number of its nonzero characters of rank at most `2u` is bounded by

`2^(m + min(0,2u+384-v))`.

This is Markov's inequality applied to the inverse rank power before the possible loss of 384. The estimate applies with the indicator of the successful public tests, since dropping the indicator after using the rank inequality can only increase the expectation.

Fix one term of the subset expansion in [the comparison](compression.md). Count the retained characters of rank at most `u` downwards as in [the larger calculation](batch.md). A nonzero top part has rank at least `192·11s`, with at most `1536s` bits plus the support. Use `u` for that part. Once the later pieces are fixed, any two choices have difference of rank at most `2u`. For `1≤k≤16` charge both endpoint supports together. Use the rectangle cutting bit `k-1` at **both** values of bit `k`. It is block diagonal before linear correction. Each term at a smaller bit has no entry across this cut, while at the current bit the two endpoints have disjoint row and column sets. Thus the ranks add. Subtracting 384 in each nonempty block is conservative, since the simultaneous correction costs at most 384 in all. For support sizes `i,j` use `binom(12,i) binom(12,j) 2^(192(i+j))` choices when the sum of these rank bounds is at most `2u`. Include the empty choice. At bit 17 use the two separate counts at `2u`. This gives `later(u)` in bits. For each such choice there is at most one uncharged product character. It can be omitted below `u=192·11` since then all later pieces are zero and the zero character is excluded. The remaining choices are bounded by the product count above, applied to differences with the representative. This is a count of differences, so no independence from the choice of representative is needed.

On each interval on which `later` is constant, the margin `u-later(u)-min(0,2u+384-v)` is the maximum of two affine functions. Check the integer ends and the two integers bracketing `(v-384)/2` if in range. The certificate verifies a margin of at least 395 after paying `m` in each of fewer than `2^13` product classes, and at least 470 for the uncharged term when included. Above `192·12(32+34+8)+450` use just the total number of characters. Summing over the ranks gives an expected sum of inverse rank powers below `2^-360` for each comparison, including the indicator of the good events. The passage from this expectation to a public choice of pairs and tapes must account for all the subsets of labels. It is done in [the smaller batch calculation](compressed-batch.md).
