# Removing the large group distance tests

**Draft for review.** In the [shared row variant](shared.md) we may also omit the minimum distance checks on large groups. The resulting rule uses only linear independence tests for the two families of public pack weights. The expected number of trials remains below 16 under the [two base rank conditions](bands.md). This result would still need a way to generate the fixed advice efficiently and a proof of the probability of the base ranks. The verifier is unchanged.

Use the [rank calculation](compressed.py) with `--groups`, which calls [groups.py](groups.py) and [shared.py](shared.py), and run the [budget check](budget.py) with the same option. Use the construction and comparison in [fresh calls](fresh.md) as modified in [shared rows](shared.md) with the following changes. Use at most 1472 trials. The bounds below are for the complete attempt including its success flag.

## Weights on one side of a split

Use the fifteen pairs `(n,k)` of `short` and `covers` in the rank calculation. Each has `n=9` or `16` slots and `j=k-1` low ratios. Thus one side of a rectangle has `N=n·2^j` positions. Test independence over the binary field of the list of slot weights in each label times the first four ratios in the nine-slot case, or the first three in the sixteen-slot case, taking all subset products. This gives 144 or 128 entries. Retain the independent slot tests of [the pack argument](packs.md). Conditional on the slot weights being independent, the additional failure is at most `4·2^144/(q-1)` per list, by the nonempty subset polynomial test. This uses the coupling of ratios to independent nonzero draws. The slot weights and the new low ratios are independent before these tests.

Use the [stopped estimate](fresh.md#one-charge-for-an-entire-sequence) as in [the calculation for the old weights](shared.md#old-pack-weights-used-in-the-proof). Define lower bounds `w_h` on the number of negative signs when exactly `h` field coefficients are nonzero. For `h≥2` take `distance(j,h,162,n)`. For `h=1` take the best of this value at one label and the following finite list, before the draws. Take a prefix of `b` ratios from the independence check, possibly empty. Split the rest into `r` disjoint extensions of length `l=floor((j-b)/r)` for `1≤r≤3`, ignoring any leftover bits. Use

`2^(j-b-l) distance(l,1,ceil(153/r)+2,n·2^b)`.

Conditional on the independent prefix, failure requires failure on every extension. A good extension gives the full weight by scaling for each choice of the other bits. The failure probability is at most `(4·2^(-ceil(153/r)-2))^r≤2^-153`. We need no conditioning on the remaining independence tests. For all fifteen sizes charge at most

`15(4096·2^-160+12·2^-153)`

in the distance. As in the earlier pack proof the scalar factors outside these lists may depend on all the parameters. The weight bound is simultaneous in the field coefficients.

## Using several labels in the same test

Fix all public parameters on the required events, and fix one rectangle and a nonzero field coefficient vector on `s` labels. Use `F(c)` and the random sums `A,D` of [the pack rank proof](pack-rank.md#one-rectangle). For a functional `v` at label `t` let `p_t(v)` be the probability of a zero field value on the ordinary difference of two uniform inputs, before multiplying by the fair bit.

Consider a signed linear test of the sum on one side. Suppose at least `a` of its labels have `p_t(v_t)≤y`. Put

`W_a = min_(1≤h≤12) floor(w_h·a/min(h,a))`, `J_a(y) = (1-(1-y)W_a/N)^N`,

with `W_0=0` and `J_0=1`. For one ordinary difference shared across positions in the calculation of the sum of means, let `h` be the number of nonzero field outputs over all labels and `h'` the number among the selected `a`. The number of negative signs is at least `W_a h'/a` for `a>0`, since `h'≤min(h,a)`, including the case `h=0`. Its expectation is at least `W_a(1-y)`. Multiplying the difference by a fair bit gives a nonnegative mean at each position, whose deficit from one is exactly the negative sign probability before that bit. Independence of the actual input pairs and bits across positions, and the arithmetic-geometric mean bound, give a mean between zero and `J_a(y)`. There is no independence between labels in this step.

## Simultaneous large collision probabilities

For each choice of parameters below there is a threshold `y`, a cost `L` and an exponent `D₀>0`. Let `1≤b≤s`. Condition on `A` first in `F(c)`. Either at least `a=s-b+1` active labels have collision probabilities at most `y` for their tests of the opposite side, or some subset of `b` labels has all these probabilities above `y`. A nonzero multiplier does not change a collision probability. The first event contributes at most `J_a(y)`.

For any one subset of size `b` the second event has probability at most

`2^(bL) sum_(t=0)^b binom(b,t) 2^(-tD₀) J_(b-t)(y)`.

To see this, use the single-label witnesses below. For each label whose collision probability exceeds `y` they dominate its indicator by a weighted sum of indicators of homogeneous field or binary linear conditions on `A`. The sum of the weights is at most `2^L`. Multiply these bounds pointwise and fix one tuple of conditions. Apply character orthogonality to their intersection. Draw independent dual coefficients for each condition. This is exact even for redundant equations, since the mean sign for any failed equation is zero. For each selected label the probability of drawing a functional with collision probability above `y` is at most `2^-D₀`. These events are independent for fixed witnesses because they use independent dual coefficients, each affecting just its label. If exactly `t` are bad the preceding linear estimate gives `J_(b-t)(y)`. A union bound over which `t` are bad gives the displayed result. The joint linear estimate is necessary since `A` itself uses the same input at all labels within one position.

We give both witness constructions to specify the charges.

1. In the [short list estimate](packs.md#a-test-with-short-lists) take `8≤h≤20` and the smallest thousandth `y` with `y^h≥2^-15`. Take `L=16` and `D₀=192(h-7)-16`. Use the rank threshold `h-7` there. At segment zero the exceptional mass is at most `2^(h-1280)+4·2^-64`. Charge the loss of that minor at most `h·2^33/q` per label and length. On remaining draws this adds at most `2^-33` to the exceptional mass, leaving it below `2^-32≤y^(2h)/4`. A right list is good if at most `y^h/2` left lists fail. For a collision probability above `y`, good right lists on which all `h` values vanish have probability at least `y^h/2`. The list measure multiplied by `2^16` suffices. For any fixed good right list use independent uniform dual elements in `E^h`. Each bad dual vector is killed by a matrix of rank at least `h-7` on a fraction at least `y^h/2` of left lists. Counting in the other order gives bad fraction at most `2^16 q^(-(h-7))`.
2. In the [weighted cover](pack-rank.md#a-weighted-cover) take odd `d=9,…,31` and odd `p=3,…,23`, with relative threshold `p/100`. Set `y=p/100+1/32` and `L=9+d(192-d)`. Use the same integer depth, codimension and rank `R` as in that proof. Put `D₀=(192-2d)R-L` and use the choice only if this is positive. A bad functional has small image on more than `1/128` mass of spaces with good partner mass as required there. The witnesses are a space and a candidate image of dimension `d`, with weight 128 times the space mass per candidate. Their total weight is at most `2^L`. For a fixed witness, draw the dual coefficients in the trace orthogonal complement of the image. The same partner count and pivot bound give a bad fraction at most `2^L 2^(-(192-2d)R)`. Charge the weighted rank exception `1280·2^14/q` for each of the 132 parameter choices per label.

All these exceptional events concern only the laws on ordinary differences and the public parameters. The proof needs no test of those laws by the prover.

## The count

Thus `F(c)` is at most `J_(s-b+1)(y)` plus the simultaneous bound times `binom(s,b)`. In `savings` the code rounds each base in `J` upwards in multiples of `2^-24`. It bounds the logarithm by comparing integer 512th powers and using that 512 divides `N`. For a given `b` take the smallest saving over `t` after adding `tD₀`, subtract `bL`, then take the minimum with the first saving. Deduct `b+bit_length(binom(s,b))+2` for the sums. Take the best certified value or zero for each `s`. There are `2^max(0,15-k)` disjoint groups, so multiply this saving by their number. The support and final Markov deductions remain `192s+160`. None of these choices use a draw.

In the h3 check the margins are 472 for the uncharged term and 853 for the other terms. This suffices for the [shared count](shared.md#numerical-conclusion). The total exceptional charge in the fresh-call comparison, including both families of untested weight bounds, is below `2^-139`. The loss on tested events conditional on the query restriction, before the two base ranks, is below 0.095. The budget uses 0.10. With half coverage the lower bound on success exceeds 0.065. The comparison including exhaustion then costs less than `2^-134`. Even with no such coverage, the distance between the two experiments that both permit failure is below `2^-128`. This last statement alone does not give completeness.
