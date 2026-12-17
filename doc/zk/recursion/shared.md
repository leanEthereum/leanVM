# A row space shared by all tests with the same top coefficients

**New variant for review.** Use [fresh calls](fresh.md) with the same two base field rank conditions. Drop the three old pack weight distance tests from the rejection rule. In their place use just a binary rank check on the first seven coordinates of each of those cubes for each label. All 128 entries of this list must be binary independent. Keep the large group distance tests for now. The following count gives the same candidate bounds as the fresh-call comparison. The [integer certificate](shared.py) is run by [compressed.py](compressed.py) with `--shared`, and the [budget check](budget.py) takes the same argument.

## What is shared

Work in one fixed term of [the subset comparison](compression.md). Write `K₀` for the kernel of the binary disclosure of that term, `R` and `L` for the switches in the right and left halves. View a polar map as rows indexed by `K₀` with entries in the full dual. Its rank in the character estimate is its rank before restricting any columns.

Fix the coefficients of the top functions, with `s` active labels. By the [combined rank calculation](combined-weights.md#the-polar-rank-after-the-changes), on rows `K₀ ∩ R` and columns `L` the rank is at least `r_s=2112s`. Every other character piece, including both endpoints of bit 17, has **zero** entries on this rectangle. Thus for two tests with these top coefficients and ranks at most `u`, the row spaces **after projecting to the left columns** contain the same space of dimension at least `r_s`. Each row of the difference lies in the sum of the two row spaces. It follows that

`rank(difference on K₀ × L) ≤ 2u-r_s`.

This uses the common rows themselves. A lower bound on the rank of the two separate maps alone would not give the subtraction.

Put `v=u-1056s`, an integer at least `1056s`. In [the count by last nonzero piece](graph-count.md#putting-the-counts-together), every bound used on differences tests its second argument only on left columns **except** the bound for the right endpoint at bit 17. Its variations across bit 16 in the right half still use the old threshold `2u`. The left endpoint at bit 17 is zero on that rectangle, so their choices may be bounded separately. In every other difference bound use `2v`. In particular the product classes now use `2v+576` in the Markov step. The correction by right rows does not require any right column in these latter tests.

The count of top choices is at most `binom(12,s) 2^(1536s)`. Since the inverse rank is bounded by summing at the exact ranks `u`, the change of variable to `v` leaves only `480s` bits in the exponent in addition to the support choice. In the function `shifted_count` take the maximum of

`480s + ceil(log₂ binom(12,s)) + count(v+1056s,right)`

over the thirteen choices with `1056s≤v`. Pay a factor 13 outside. Here `count(w,right)` bounds the binary logarithm of the number of choices for that endpoint when the rank threshold is `2w`. It includes the empty support. The other pack terms in `later(v)` are unchanged. Include every step in this new function as well as the interior bend in the product comparison. For the uncharged product representative a nonzero top requires `v≥1056`. With zero top the nonzero higher endpoint terms already require that much rank, and when all later terms are zero take the zero product as representative, which is excluded. The high rank tail at `u>end` is unchanged.

## Old pack weights used in the proof

For the three cubes of 15 or 16 bits use lower bounds `w_n(h)` on weight for `h` nonzero field coefficients, starting at `h=0`. They are nondecreasing and concave in `h`.

- `w_15 = (0,4720,7738,9517,10071,…,10071)`.
- `w_16 = (0,9440,16447,20137,22025,22811,23210,23292,23348,23395,23421,23421,23421)`.

The [weight calculation](weights.md) with the stopping rule in [the fresh-call argument](fresh.md#one-charge-for-an-entire-sequence) gives these as follows. In the notation of `distance` in [quadratic.py](quadratic.py), the real bit weight parameter is `z=i/512`. The integer estimates use a lower bound for `log₂(2/(1+z))` and an upper bound for `log₂(1/z)`. At a fixed starting dimension `j` the expected mean is at most four times the power of two from the minimum in that function. Indeed `j≤2^ceil(log₂(j+1))` and the factors replacing `q-1` by `q` and including zero coefficients cost less than two together. Thus a deduction of `c` bits in the formula costs at most `4·2^-c` for the whole sequence. Optimize the start and `z` before any draw.

For `h≥2` use `c=160`. For `h=1` use the independent list of 128 as low weights. The failure of its binary independence is tested and costs at most `7·2^128/(q-1)` per list. Given the low weights, use two disjoint extensions of four ratios each with `c=79`. One successful extension suffices since the other coordinates just replicate the bound with nonzero scaling. This gives failure at most `(4·2^-79)²=2^-154`. All these estimates are before any conditioning on the other success tests. Beyond the 128-entry rank tests add only

`3(4096·2^-158+12·2^-154)`

to the distance budget. No weight enumeration on these three cubes is needed in an attempt.

## Using more than one graph

At each of two parities a label has a graph on the nine restricted slots and a graph on all sixteen slots. Write `p_t` for a lower bound on the probability of hitting an edge by the four colors of [the graph count](graph-count.md#missing-every-edge), in one chosen graph. Recall that for each label the resulting field coefficient is then nonzero except with conditional probability at most `2^-9`. This conditioning fixes only the coloring. There is no independence claim between labels.

Choose **any** order of labels `t=1,…,12`. For indicators `I_t` of nonzero field coefficients, concavity gives

`w_n(sum_t I_t) ≥ sum_t (w_n(t)-w_n(t-1)) I_t`.

Indeed the right side selects that many differences from a nonincreasing list. Hence the expected number of negative trace signs on the corresponding cube is at least

`(511/512) sum_t (w_n(t)-w_n(t-1)) p_t`.

The common sample of colors and call differences is used just to compute a sum of means, exactly as in the earlier graph count. The inverse rank means still multiply over independently sampled packs.

Assign a price to each label using the smaller of its prices at the two parities. At a parity take the [four upper estimates of the earlier count](graph-count.md#counting-the-edge-arrays) for an equal graph with no extra endpoint. Use their minimum where applicable, and add 192 if the extra endpoint is nonzero. At fixed endpoint this graph is a translation of the ordinary evaluation of the 31 coefficients. Thus specifying the supported entries or requiring independent zeros leaves at most the same number of choices. The vertex deletion bounds for stars still apply. If a graph is zero its parity price without the endpoint is zero, since the full 120 products span. A nonzero character at this label has positive minimum price.

Round up the price to a multiple of 64 and write `i` for that multiple divided by 64, at most 96. For one label with this index the number of choices is at most `2^(64i+5)`. In fact the six methods in the earlier bound are nested within each of their own cutoffs. For the star cases take all stars at their stated price. Include zero in a support cutoff. There are only two choices of parity and two choices of whether to include the endpoint. Thus fewer than 32 methods suffice at every cutoff, including the zero case. The two support bounds use the largest allowed support, the independent-zero method the smallest sufficient number of zeros. Rank conditions on translated coefficients are affine and cost no more than in the homogeneous case.

For each index lower bound the **average** hit probability over the two parities. Both individual prices, rounded up, are at least `i` in units of 64. For each parity we can use the minimum hit bound over all parameter choices allowed by this inequality. If the extra endpoint is nonzero the union of the two graphs at the same slot set contains every edge. Use one common coloring to evaluate the two marginal probabilities. Their sum is at least the probability of hitting the complete graph. Thus we can take the maximum of the preceding minimum and half the complete-graph hit probability in this case. Take the smaller estimate over the two possibilities for the endpoint. This is the function `hits` in the certificate. It rounds probabilities down in units of `2^-20`. It allows a zero graph on one parity even with a nonzero endpoint.

Order the indices by decreasing value. For each possible total `t` of the twelve indices, take three minima of the weighted sum of hit bounds in this order, omitting the factor `511/512` for now. Use the restriction at length `2^16` and the restriction and the full graph separately at length `2^15`. The minima `A,B,C` may use different price lists. The function `min_weights` computes them. After placing `j` labels, keep for every possible sum and lower cutoff on the last index the smallest cost of a nonincreasing list of length `j`. To append index `i`, use the preceding minimum at lower cutoff `i` and add its contribution. Taking suffix minima gives the new table. The initial value is zero for an empty list of sum zero only.

Put

`S_n(a) = -2^n log₂(1-2(511/512)a/2^n)`.

This is increasing and convex. By the arithmetic-geometric mean bound for each parity and by convexity between the two parities, the negative logarithm of the expected inverse rank, before the linear correction, is at least

`2 max(S_16(A), S_15(B)+S_15(C))`.

The two arguments use respectively all packs of a parity on the restriction, or the two halves with their own slot sets. In each argument the positions used for different terms are disjoint. The certificate rounds the means upward and then the savings downward. The support price at total `t` is at most `64t+12(5+7)` bits, since even specifying twelve ordered indices in the original label order takes only `12·7` bits.

## Numerical conclusion

There are 1152 nonzero price totals. The count on h3 gives margins 472 for the uncharged term and 1260 for the other terms. Even using 470 and 410, the bound

`13(end+1)(2^-470+1152·2^-410)+2^-450 < 2^-360`

suffices in each subset comparison. The [budget](budget.py) with `--shared` includes the additional untested exceptions and the small rank checks. The claimed distance and attempt bounds of [the fresh-call variant](fresh.md) still hold. These calculations do not eliminate the large group distance tests or the fixed advice search.
