# Finite field estimates

Here `q = 2^192` and `E` is the field of that order. All characters below take complex values. These arguments concern the protocol's field arithmetic. They impose no condition on any permutation.

## Comparing a vector with uniform

For a random variable `W` on a finite abelian group, write `b(λ) = E λ(W)` for its character averages. The squared total variation distance to uniform is at most `(sum_(λ≠1) |b(λ)|²)/4`. Indeed, nontrivial characters sum to zero by translation, so orthogonality gives the sum on the right without the divisor as the mean square of the density minus one. Apply Cauchy-Schwarz. For conditioning data `Z` use the mean of the squared conditional averages on the right. This bounds the joint distance, by another application of Cauchy-Schwarz. The same argument works on a coset, using one representative per character of its translation group.

For a vector with joint characters `λ,ν` on `W,U` that one wishes to make uniform only in `W`, use the sum over `λ ≠ 1` and all `ν`, comparing with independent uniform times the original marginal on `U`. The coefficients at `λ = 1` cancel. Products of independent variables multiply their character averages. We use these facts also after conditioning on some of the input variables.

An additive character on an array of field entries has the form `ψ(sum a_i x_i)` with `ψ(x) = (-1)^Tr(x)` and absolute trace. This is the nondegenerate trace pairing. Each base field linear measurement of an extension word therefore gives a coefficient on the original word for each output character. We count `d` independent `K` entries as `d/3` extension entries when counting characters.

## Products and a shift

Use multiplicative characters on `E*`. In sums over the field extend them by zero at zero, even for the trivial character. For `d ≠ 0` and at least one of `χ,η` nontrivial,

`|sum_x χ(x) η(x+d)| ≤ √q`.

For completeness, rescale to `d = 1`. With just one nontrivial character the answer has modulus one. With inverse nontrivial characters substitute `x/(x+1)`, again giving modulus one. Otherwise multiply the sum by the Gauss sum of `χη`. Grouping two Gauss sums by the sum of their inputs gives that product, since the zero sum of inputs contributes zero. A Gauss sum of a nontrivial character with a nontrivial additive character has modulus `√q`. To see this, square its modulus and group by the ratio of the inputs. The inner additive sum over the nonzero denominator is `q-1` for ratio one, `-1` otherwise.

Consequently four independent ratios `r` uniform off `0` and the root of `1+t+t r` give a pair of products `(prod r, prod (1+t+t r))` within `1/q` of uniform on `(E*)²`, for `t` different from 0 and 1. The bound is `(q-1)(√q/(q-2))^4/2` by the preceding calculation.

We also need an additive twist. For at least one nontrivial multiplicative character and arbitrary `a`,

`|sum_x χ(x) η(x+d) ψ(ax)| ≤ 2 q^(3/4)`.

Interchange the two characters by translation if necessary so `η` is nontrivial. Square the modulus and group by the difference `h`. The terms `h = 0,d` cost at most `2q` in all. At another difference the inner sum, apart from a unit factor, uses `χ((x+h)/x) η((x+h+d)/(x+d))`. Substitute `(x+h)/x = λw` with `λ = 1+h/d`. The second ratio becomes `(1+λ²w)/(λ(1+w))`. Up to a unit factor and one omitted summand this is

`A(v) = sum_(w≠0) χ(w) conjugate(η(1+w)) η(1+vw)`, with `v = λ²`.

The `v` are distinct. The sum of `|A(v)|²` over all `v` is at most `2q²`. Equal indices in the square cost at most `q²`. For distinct indices, the ratio of the two affine functions of `v` runs once through the field missing at most one value, so its character sum has modulus at most one. Cauchy-Schwarz now bounds the squared modulus of the original sum by `3q + √(2q³)`. This proves the estimate.

In a product measurement only, define a factor at zero to be 1. This gives a group-valued measurement even on a full uniform word. It differs from the original only on the zero event. The normalized bounds just obtained become at most `3 q^(-1/4)` for a nontrivial multiplicative test with any twist, and `2 q^(-1/2)` with no twist. A purely additive nontrivial test still has mean zero exactly.

## A rule for several product measurements

Divide independent uniform words into disjoint groups. From each group keep the products of the words and of their translates by `d`, using the convention at zero. Also keep a linear measurement of size at most `q^D`. A nontrivial multiplicative test on a group of size `n` contributes at most `(3 q^(-1/4))^(2n)` to a squared character average. A group with trivial multiplicative test forces the additive test to vanish on every word in it, or the average is zero.

For example, on groups of size at least eight, summing over the fewer than `q²` nontrivial product tests of one group costs at most `q^(-1.8)`. With at most `2^16` groups, a test forced to use at least `r` groups thus costs at most `2 q^(-1.7r)` after summing over sets of groups and their tests. Then sum over at most `q^D` linear tests. Tests with zero linear part and nonempty support can use the stronger untwisted estimate, giving a sum below `q^-5` for all such groups. This proves joint uniformity up to the stated Fourier bounds even if all group products are retained.

For a single product of unshifted words in a group, one nontrivial product test costs at most `(2/√q)^(2n)` by the Gauss sum. For a single trivial test the same exact vanishing rule holds.

## Two factors that determine two roots

Suppose `r_1,…,r_4` are uniform and independent off the two excluded values above. Condition on `S = prod r_i` and `D = prod (1+t+t r_i)`. Given the first two entries and these products the last two have a known sum and product, hence at most two orders. When two independent conditional samples are compared, the average chance that a specified coordinate agrees is at most `4/q`, and for two specified coordinates at most `4/q²`. Indeed, with one entry fixed there are at most `2q` completions and with two at most two. Bound each conditional collision probability by the largest conditional mass and average over at most `q²` conditions with total sample size `(q-2)^4`.

The polynomial `P(X) = prod_i (1+X+X r_i)` takes the prescribed values `1,S,D` at `0,1,t`. Any nonzero linear test on the remaining two coefficients has average collision probability at most `32/q`, by the same argument. There are at most `q` polynomials per tested value in each fiber, each with at most `24` orderings of its four factors, including constant factors. These estimates concern the conditional law averaged over its actual conditions. They do not assert the same bounds for rare fixed conditions.
