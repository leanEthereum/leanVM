# Product messages and position sumchecks together

**Partial theorem on paper.** Consider a batch of `2^22` ordinary permutation calls. At most 256 packs of sixteen are fixed arbitrarily. In every other pack take sixteen independent uniform inputs, independently between packs. In the independent native challenge experiment the joint distribution of the following data is within `2^-133` of a public simulation.

- The entire native challenge tape.
- All twelve 47-coefficient polynomials.
- All twelve arrays of 1600 extension elements entering the position sumchecks.

Thus the simulator also gives the 132 position rounds and all 36 terminal values. The arrays are supplied for the comparison, even though the arrays themselves are not disclosed. The result joins [the product calculation](products.md) to [the position calculation](positions.md). Adding the two marginal error bounds would not justify it. The proof here uses only the public formulas of the reduction, including the projection of a packed product, and uniform marginals for each array that is a bijective image of a uniform input. The arrays of the same call can be arbitrarily dependent subject to these identities.

The remaining messages include the normalized sumchecks over packs and segments, the first scalar for the middle state, the table columns and the final reduction to slices. This theorem is not about their conditional distribution. Nor does it give a layout for the rest of a proof of this size. The conjecture for the small wrapper remains open.

## A public simulation

Use the notation of [the product calculation](products.md). The space `H` of pack polynomials is the span over `E` of the 47-entry coefficient vectors of `d_i d_r`, where `d_i` are the sixteen binary embedding polynomials. All linear terms of a pack polynomial are in this space too. Projection `Π` maps `H` onto `E^16`, since `Π(d_i²)` is unit vector `i`. Let `H_×` be the kernel. It has dimension at most 31 and is spanned by the products `d_i d_r` with distinct indices. Indeed those products project to zero, and the sixteen squares are independent modulo the kernel. Choose the section taking a unit vector to the corresponding square. Write a polynomial as its projection and its residual in `H_×`.

For each of the thirteen labels use the pack point and segment coordinate `u` of the corresponding group in [the product calculation](products.md). Put `A_p = e(pack,p)`, suppressing the label in this notation. In labels 1 to 12 write `W(X)=(1+u)U(X)+uV(X)` for the array in [the position calculation](positions.md), using the layer immediately **preceding** the group. Let

`Z = sum_p A_p sum_i μ_i W(X_(p,i))`.

This is that layer's entire array of 1600 extension entries. The sixteen `μ_i` come from that layer's packing point. All are nonzero. In labels 1 to 11 also keep

`D_i = sum_p A_p d · W(X_(p,i))`,

where the field vector `d` here is the preceding local point's three shifted equality vectors combined by `1,β,β²`. These are the weights before the linear transpose. They are unrelated to the embedding polynomials `d_i`. Moving the public transpose back as in Annex C shows that the sixteen entries `D_i` are precisely the projection of this group's product, up to the known additive constants. More explicitly, the preceding arrays entering the pack computation are obtained from this group's outputs by the linear map of the next forward step. Thus weighting them by `d` gives exactly the weighting by the transposed `d` of this group's projected outputs after the constants are added. Group 12 has only `Z`. In group 0 there is only `D`, with `W` the segment-weighted pair of output bit arrays and `d` the output word weights. The same convention accounts for each segment's constants in this group too.

The simulator takes uniform `Z,D`, subject only to

`sum_i μ_i D_i = d · Z`

whenever both are present. It translates `D` by the required public constants to obtain the projections. It takes independent uniform residuals in `H_×` for every product. These steps use only the public coefficients. They make sense on all tapes, with a fixed fallback for an exceptional parameter. This specifies the distribution even when more of it is computed later by the verifier, such as the position polynomials. The rest of this page proves the comparison.

## Two halves of packs

Cut on the highest pack bit. Each half has `N = 2^17` packs. Use the first for the linear data `Z,D` and the second for the residuals. Both halves contribute to all messages. Fixed packs in either half give signed factors of magnitude one in a character average. At most 256 positions are deleted from either calculation.

We use the following bound for the weight rows `A_(t,p)` of the thirteen labels restricted to either half. For every vector `a` of field elements supported on `s` labels at least `W_s` of the remaining packs have `tr(sum_t a_t A_(t,p)) = 1`. Here `tr` is absolute trace.

| `s` | 0 | 1 | 2 | 3 | 4 | 5 to 8 | 9 | 10 to 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `W_s` | 0 | 11000 | 22000 | 33000 | 36000 | 42000 | 46000 | 49000 |

The `W_s` increase weakly and `W_s/s` decreases weakly for positive `s`. Both halves use the same first seventeen ratios. The high bit only contributes a scale, which we require nonzero. Use the [weight calculation](weights.md) with no low list except one. The [integer checks](joint.py) give the starting sizes. With `v=7/8` for support one, `v=1` for sizes 2 to 9, and `v=1/2` thereafter, take `α = 0.372,0.414,0.228` respectively. Start at `m = 512,1024,2048,4096,8192` for sizes 1, 2 to 3, 4 to 8, 9, 10 to 13, respectively. In the recurrence for `mean_a 2^(-v w(a))` use `b = floor(min(αm,187s)) - c`, with `c=147` for support one and `158` otherwise. The starting expectation is at most `2^(-b-c+2)`. The proof of the weight bound gives

`w(a) ≥ ((N/m)b - 192s)/v - 256`

after the deletions. At most nine checks per support cost at most `9·13·2^-145 + 9·2^13·2^-156`, plus the cost of excluding zero and one and coupling the ratios, below `2^12/(q-1)`.

One consequence will be used repeatedly. Suppose a random coefficient vector has at least `k` designated labels, each nonzero with probability at least `ρ`, without independence. Its expected weight is at least `ρ W_k`. Indeed, among the designated labels let `J` count the nonzero ones. The total weight is at least `W_J ≥ J W_k/k` pointwise. We will also use the bound `floor(W_s/s)` times the expected number of nonzero coefficients when the support is contained in `s` labels.

## Linear data on the first half

Fix the tape. For every nonzero field vector `l` use the collision probability `p(l)` of the scalar `l·W(X)` on two independent inputs, separately for each label. Require the following good events.

1. The degree of every `u` is at least 64 and at most one is below 192. The failure probability is at most `13·2^49/q + binom(13,2)(2^97/q)²`. Use the degree count in [the position calculation](positions.md) and independence of segment challenges.
2. Every `p(l) ≤ 63/64`. The cost is at most `13·1601(64/63)^1792/q` by that calculation, applied also to the output arrays of group 0.
3. Where present, `d` is nonzero with `p(d)≤1/16`. This follows for groups 1 to 11 from the [triple argument](triples.md), using its bound for all linear combinations. For group 0, `d` has binary rank at least 64 on lane 5 alone, on the exceptional point test in [the product calculation](products.md). The same matrix proof with eight pairs therefore works.

The counting argument of [the position calculation](positions.md) with `r` sampled pairs gives at most

`q^(1600-r+floor(r/degree(u))) a^(-r) / (1-2^(r-1600)/a)`

functionals with `p(l) ≥ a`. For `a=1/50, r=1592` this is below `2^12058` when the degree is 192. For `a=22/25, r=1597` it is below `2^2407`. The exceptional label of lower degree costs at most another factor `2^3072` in each bound.

### Count characters only once

When `Z,D` are both present, a character has a coefficient `l` for `Z`, taken modulo the line `E d`, and one scalar `a_i` for each `D_i`. Choose a fixed representative in each coset, zero for the zero coset. This indexes exactly the characters of the space with the one relation, since adding `b d` to `l` and adding `b μ_i` to each `a_i` leaves the character unchanged. Its test on the input at slot `i` has vector

`l_i = μ_i l + a_i d`.

For group 0 take just `a_i d`. For group 12 take just `μ_i l`, with no quotient. Call a label active if it has some nonzero vector. For a nonzero coset all sixteen vectors are nonzero. For such a coset let `p_*` be the maximum of `p(l+a d)` over scalars `a`. Without a quotient use `p(l)`. Each slot has the same maximum since nonzero rescaling does not affect collision probability.

For a fixed character, the squared mean on the first half factors over the sixteen slots and the independent packs in the half. At a given slot, summing one minus each squared mean over packs gives twice the expected weight of the coefficient vector with entries `l_i · (W(X)+W(X'))`, just as in [the weight proof](weights.md). This uses the same random pair in calculating the sum, with no assumption on dependence between labels.

### At least one nonzero coset with small collision probability

Suppose `k ≥ 1` labels have a nonzero coset with `p_* ≤ 1/50`. Here and below a nonzero vector for the label without a quotient counts as a nonzero coset. There are at most twelve such labels. At every slot each of them has a nonzero difference with probability at least `49/50`. By the expected weight bound, followed by arithmetic mean versus geometric mean, the squared mean on the first half is at most

`(1 - 2(49/50) W_k/N)^(16N)`.

Use all `N` factors, giving the deleted ones magnitude one. Those `k` labels have at most `2^(310272k)` choices since `192(1600+16)=310272`. Each other label has fewer than `2^18300` choices, by the count at `1/50` including the possible low degree and the sixteen free scalar coefficients. The zero coset is included by adding one to the coset count. The integer checks bound the product of the count and the squared mean by `2^-1000` for each designation of the `k` labels.

### Other nontrivial characters

Fix the set of `s ≥ 1` active labels. Put `C = (72/25) floor(W_s/s)`. Since `1/log_e(2)>36/25`, the bound `1-x ≤ exp(-x)` on each squared mean gives an upper bound of

`prod_(t,i active) 2^(-C(1-p(l_i)))`,

with one factor for every nonzero slot vector of every label. For each active label sum over its choices as follows.

- A zero coset with nonzero scalars costs at most `(1+2^(192-C·15/16))^16-1 ≤ 2^(197-C·15/16)`. This case also covers group 0.
- For `1/50 < p_* ≤ 22/25` use the coset count and charge all sixteen coefficients. The bound is `2^(12058+3072-16C·3/25)` at full degree.
- For `p_*>22/25` there is at most one maximum choice in each slot. Indeed, two different choices both vanishing on a difference force `d` to vanish there too. The sum of their probabilities is at most `1+1/16`. Any other choice thus costs a factor at most `2^(-2C/3)` relative to the maximum. Summing over all sixteen slots costs a relative factor at most `(1+2^(192-2C/3))^16 < 2`. Without the scalar choices this step is unnecessary. Use the coset count at `22/25` and the worst probability `63/64`. The bound at full degree is `2^(2407+1-C/4)`.

Use the largest of these bounds times four per active label, and multiply once by `2^3072` for the possible exceptional degree. The integer checks give less than `2^-700` per support. Together the two cases give a sum of squared nontrivial linear character means below `2^-680` on the first half. This compares the **full linear vector** with uniform on its specified space.

## Cross terms on the second half

Fix a nontrivial character on the residuals of the product polynomials. Allow **any** character of the linear data at the same time. In a label with a nontrivial residual test, its coefficient on `d_i d_r`, `i≠r`, is a symmetric matrix entry `c_(i,r)` in `E`. Extend the functional to vanish on the sixteen squares. The nonzero entries define a nonempty graph on the sixteen slots, since the cross products span the kernel. The matrix, with zero diagonal, determines the residual test.

Choose a cut of the sixteen slots into sets `I,J`. In a pack, the terms of the linear data are a sum of functions of individual inputs, regardless of their dependence across layers. Cauchy-Schwarz twice on the independent inputs in `I,J` bounds the fourth power of the absolute mean by the signed average on four corners. Explicitly, if the sign function is `f(x,y)`, the bound is

`|E f|^4 ≤ E f(x,y) f(x',y) f(x,y') f(x',y')`

for independent `x,x'` from one side and `y,y'` from the other. This follows by first squaring the average over one side and then squaring over the other. All unary terms and all interactions within a side disappear. The remaining sign is the character of `sum_t A_(t,p) R_t`, with `R_t` the sum of the crossing products on differences in label `t`. Its law is the same at each independent pack of the second half.

### A label hit by the cut

Suppose the cut separates some edge `i,r` of a label. We bound `Pr[R_t = 0]` even if the residual character depends on the tape. Fix all other slots. In the two remaining independent slots, use the four-corner inequality again, now on the **indicator** of `R_t=0`. If the four indicators are all one, the sum of the four field values is zero. It contains only the interaction of these two slots. Divide by the nonzero coefficient `c_(i,r)`. The resulting quantity is

`(1+u) B_0 + u B_1`,

where each `B_m`, in its own segment, has the same formal expression

`sum_j w_j (X_(j+1) Y_(j+2) + Y_(j+1) X_(j+2))`.

The `X,Y` in one segment are independent uniform binary arrays, each a sum of differences of independent copies of that slot. The two segments can be dependent. The shifted indices are the ones in the public pack product. There is no residual character left in this expression. The fourth power of the conditional probability is bounded by the probability this single expression vanishes.

The entries of `w` have binary span of dimension at least 42 on the local good events in [the product calculation](products.md). Select 42 independent entries. For uniform binary arrays, the probability `B_0=0` is the average of the signed means over a uniform additive character. In a group of five positions where a selected coefficient is detected, the matrix of the binary bilinear character between `X` and `Y` has rank at least two. On the corresponding two indices its diagonal is zero and both off-diagonal entries are one. The mean on that group is at most `1/4`, since averaging in `Y` leaves just the kernel in `X`. The group variables are disjoint. Exactly the calculation with `f(k)=(1+3·2^(-k))/4` in the product argument gives `Pr[B_0=0] ≤ 2^-16`.

For each sample with `B_0≠0` the segment draw makes the expression zero with probability at most `1/q`. The weights `w` use no such draw. By Markov, outside segment draws of measure at most `2^20/q` in this label, the additional zero probability on `B_0≠0` is at most `2^-20`. The estimate applies at once to all choices of the graph and cut because the two-slot expression has the same law for every pair. We conclude

`Pr[R_t = 0] ≤ (2^-16 + 2^-20)^(1/4) < 1/15`.

### Count the residual tests

If `k` labels have an edge crossing the cut, apply the expected weight bound to the four-corner signed means. As in the linear calculation, first sum across packs and then apply arithmetic mean versus geometric mean. The second half's **squared** character mean is at most

`(1 - 2(14/15) W_k/N)^(N/2) ≤ 2^(-8000k)`.

The last inequality for `1 ≤ k ≤ 12` is in the integer checks. This bound is uniform over the accompanying linear character.

For each nonempty graph let `r` be sixteen minus the number of connected components, including isolated vertices. A uniformly random cut misses it with probability `2^-r`. If `r ≤ 4` the graph has at most ten edges. Indeed a component on `h+1` vertices has at most `h(h+1)/2` edges and these `h` sum to `r`. There are at most `2^120 q^10 = 2^2040` tests with such graphs, by counting choices of edges and their labels. For `r ≥ 5` use the dimension bound `q^31 = 2^5952`. If the two classes contain `a,b` labels respectively, some cut hits at least `a/2 + 31b/32` labels by averaging. Use that cut for this character. After counting tests the bound is `2^(-1960a-1798b)`. There are at most `3^12` designations of classes including absent labels.

## Combining without paying for every linear character

The following step is essential since there are far more linear characters than the second half alone could pay for. Write `L` for the first half's linear data. For the fixed residual test let `R` be its sign on the first half. Sum over all linear characters `λ`. Orthogonality on the stated linear space gives, for independent copies,

`sum_λ |E R λ(L)|² = |space| E [R R' · 1_(L=L')] ≤ |space| Pr[L=L'] = sum_λ |E λ(L)|²`.

The right hand side is below `1+2^-680` by the first-half estimate. On the second half we have a bound uniform over those linear characters. The independent halves multiply their character means. Summing the residual bounds and including the linear-only case gives a total squared nontrivial Fourier sum below `2^-679`. This proves the conditional comparison by [the character estimate](estimates.md).

The exceptional events are the weight tests above, the degree and collision tests for the linear data, the local tests in the product and triple calculations, and at most `12·2^20/q` for the crossing test. The local tests here require only the lane minors, the first 42 slice weights, the output weight and the triple collision test. The larger matrix test on 63 pairs from the separate product calculation is not used. Adding the displayed bounds gives distance less than `2^-133`. This error charges exceptional tapes directly. There is no witness-dependent success test or choice of native challenges by the guest.

The integer script runs with `python3 -I doc/zk/recursion/joint.py`. It checks constants and finite inequalities. The distributional argument is on paper. The pack split at the start of this proof works because each product and each folded array is a sum over packs. Earlier normalized sumcheck polynomials can also contain terms joining two packs that were in different halves. Extending the proof to them requires another argument.
