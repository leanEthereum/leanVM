# A fold with a prescribed product

The [low bus rounds](calculation.md) use one sum of quartics over many pairs. This section explains why independent unused memory can hide that sum even when some linear measurements of the same words are retained. Use the [field estimates](estimates.md).

## A pair of rows

Take two rows of four independent uniform nonzero words `x_(i,l)`, `i = 0,1` and `0 ≤ l < 4`. The products `p_i` of the rows are retained. The row after a fold at `t ≠ 0,1` has entries `Y_l = (1+t)x_(0,l) + t x_(1,l)`. Also retain the two free coefficients of

`h(X) = prod_l ((1+X)x_(0,l) + X x_(1,l))`,

for instance degrees three and four. Its other values at `0,1,t` are supplied by the row products and `prod Y_l`.

Write `r_l = x_(1,l)/x_(0,l)` and `f(r) = 1+t+t r`. Discard zero folded entries at cost at most `4/(q-1)`. Then the four ratios are independent, uniform away from 0 and the root of `f`. Conditional on them the four `Y_l` are independent uniform nonzero elements. In particular

`S = prod r_l = p_1/p_0`, `D = prod f(r_l) = (prod Y_l)/p_0`.

Given `p_0,p_1,Y`, the ratios have exactly the law conditioned on `S,D`. The joint law of `p_0,p_1,Y` differs by at most `1/q` from independent uniform nonzero values. Indeed start with `Y`, replace `S,D` by two fresh products by the two-product bound, and use the displayed bijection. Make this replacement only **after** handling the free coefficients and any linear measurements of the unfolded rows.

## A local character bound

Take a linear additive test of the eight entries, with coefficients `b_(i,l)`, and an additive test of the two free coefficients of `h`. Call an index `l` active if `b_(1,l) ≠ t b_(0,l)/(1+t)`. Let `a` count these indices. The following bounds are on the **mean squared** conditional character average given `p_0,p_1,Y`.

| Test on the two coefficients | `a = 0` | `a = 1` | `a ≥ 2` |
| --- | ---: | ---: | ---: |
| Zero | 1 | `64/q` | `64/q²` |
| Nonzero | `64/q` | `64/q` | `64/q^(3/2)` |

To prove this, draw two sets of ratios independently with the same `S,D`, and compute the difference test. Since `h(X) = (prod Y_l) prod_l(1+X+X r_l)/D`, the mean square is the average over the two ratio sets and independent nonzero `Y_l` of

`ψ(A prod_l Y_l + sum_l B_l Y_l)`.

Here `A` is the difference in the coefficient test on the normalized polynomials, divided by `D`. The coefficient `B_l` is the difference of `(b_(0,l)+b_(1,l)r)/f(r)` at the two ratios. This fraction is injective exactly at an active index. With a nonzero polynomial test, `A` vanishes with probability at most `32/q` by the collision bound.

Let `b` count the nonzero `B_l`. When `A = 0` the absolute average over `Y` is `(q-1)^(-b)`. When `A ≠ 0` and `b < 4` first average over a missing index, giving `(q-1)^(-1-b)` in absolute value. For `A ≠ 0` and `b = 4` expand the product term in multiplicative characters. The sum has at most `q-1` terms, each bounded by `(√q/(q-1))^5` by the Gauss sum, so the result is at most `2 q^(-3/2)`. For at least two active indices the case `b = 0` has probability at most `4/q²` and the case `b = 1` at most `16/q`. For one active index use `4/q` for `b = 0`. Substitution gives the table. No linear independence of products of the same leaves was used.

## Applying the pair bound

The seven unused sectors on the two sides are identical. Thus the sumcheck mixes each such term with a factor `1+λ`, where `λ` is its tree combiner. Require this and all equality weights in use nonzero. At each size `s` start with the independent nonzero entries in those sectors. Keep the complete parent product arrays. All higher layers are functions of these arrays and the other sectors. Pair consecutive rows of four children, within each unused sector. Apply the bound jointly to the **sum** of the free coefficients, with the equality weights on all indices yet to be folded. Any nonzero coefficient test is nonzero on every pair. With no other measurements, at least seven pairs contribute, so the conditional distance to two uniform coefficients is at most `q (64/q)^(7/2)/2`.

After that replacement, replace the folded rows by independent nonzero rows, independent of their old parent products, at the pair cost above. When another low bit remains, the two next endpoints are weighted sums of the new row products on disjoint halves, plus contributions from elsewhere. The coefficient on every unused term is nonzero. These sums are within `2/q` of two independent uniform elements since one nonzero product on each half suffices. Keep the products for the next pair calculation until that calculation has made the next rows independent of them. Thus these endpoints can be replaced when the products are no longer needed. This order retains their effect on the evaluation of the preceding round. The initial endpoints are fixed separately. The last evaluation uses the actual final rows.

At the end the four final entries in each unused sector give its `F_s`. At the next size start again with the retained genuine parent arrays. They are marginally independent nonzero words since they are disjoint products. This bottom-up comparison, one size at a time, leaves the products of size `L/2` intact. It uses no resampling of an ancestor independently of its actual children while both are still required. Replacing a final uniform nonzero field element by a uniform field element costs `1/q`.

At the leaf size the first two folds also have to carry measurements from the opening. The [joint calculation](passive.md) gives the extra comparison before discarding those rows. At the other sizes the argument above applies directly. There are fewer than `2^28` pairs in the entire calculation, even if charged once for each of the seven sectors per index in a single sector. Including zero and endpoint costs, the distance from these replacements is below `2^34/q`.
