# Weighted sums and products on one hash column

**Candidate lemma for review.** This is a way of treating the products and the sums below them simultaneously. It has a linear span condition and does not yet include the dereference products. It uses only the bus and independent public choices of dummy cells. See [the paired reads](paired-reads.md) for the two count orders.

## Conditional statement

Take one hash access column of length `M=2^22` with the same cell available in actual accesses at selected positions. Use ten disjoint aligned intervals of size `B=2^16`, called blocks. All special pairs have their own independent order bits. Use the same mode on these pairs and an ordinary cell holding two full base limbs. It can be an input cell or an output cell. In the selected rows the underlying values are sampled by taking a uniform call input, the same on the two rows of a pair where specified. Other designated random rows use independent uniform call inputs. Hence the two limbs in the selected column are uniform and independent. The calculation averages over these choices, **including all of them in the side information**. They may be made in advance and do not depend on the witness. The order bits themselves are fresh for each execution.

Use the two products `P,D` on the pull and push sides, respectively. Retain the product pair of every block. In each block consider `s=4,16,64,256,1024,4096,16384`. For each of the four child positions `c` in a group of `4s`, retain the two weighted sums of the corresponding size-`s` products, aggregated over all ten blocks. The weights can be arbitrary fixed nonzero field elements at each position. They are the corresponding equality weights for the actual application. All sizes in this lemma divide `B`. No interval contributing to a sum crosses a block boundary.

Also retain an affine measurement `A` of the order bits, with linear part fixed independently of the sampled values. Its image on the first block must contain all contributions from the other nine blocks, and have binary dimension `d≤32000`. Both requirements are part of the statement. This condition is important for the opening of the count columns. An independent test of it for an actual placement is still necessary. Give the observer no other information depending on the order bits. Fixed parts of the blocks can be conditioned on if they have nonzero fingerprints, independently of the designated random cells. Exclude the exceptional conditions on the tape described below.

Compare with independent uniform block product pairs on `G=(E*)²`, independent uniform field values for all the weighted sums, and uniform on the affine image of `A`. A candidate bound on the distance is `2^-170`, averaged over the given random cells. The intended use is with a public test of the tape, including the linear condition, made independently of the cell values. We detail zero events separately.

## A rule for adding one height

Use unnormalized Fourier coefficients of the probability law, so they are character expectations. Call their sum of squared moduli the energy. It is one plus the sum used to bound four times squared distance to uniform. On the affine output use characters of the actual image rather than all formal coordinates, translating by any one origin.

Start with the linear data and the pair of products of the first block. Add one height at a time in increasing order. At a step take fresh blocks, adding their product pairs and the eight field entries for the sums at this height. All lower sums and the linear data now include the fresh blocks as well. Consider only the blocks introduced so far. At the end every sum includes all ten blocks, including the first.

Fix a character `λ` of the new eight entries. Call the old variables `U` with characters `φ`. Their number of coordinates can be large. On the old blocks the sum over `φ` of squared coefficients after including the new phase is at most the old energy. Indeed for any complex function `h` of absolute value one,

`sum_φ |E h φ(U)|² = |range group| sum_u |E h 1_(U=u)|² ≤ |range group| sum_u Pr[U=u]²`.

There is no independence claim about the old variables and the new sums. The only independence used to factor a character is between bits in disjoint blocks. On the fresh blocks we need a bound `b(λ)`, uniform in **each fixed** `φ`, on the sum over their product characters of the squared averages there. It may be an expectation over fresh public cells. The old coefficients must then be independent in absolute value of those fresh cells. The linear span condition means the same `φ` index set suffices on both sides. The expected energy increases by a factor at most `sum_λ b(λ)`. These rules apply even if every block contributes to every height.

For a subset of the bits in a fresh block, let `V` denote its pair of products, incorporating any fixed factors there. If its other phases are arbitrary of modulus one, the sum over all characters of `V` of the squared coefficients is at most the untwisted energy of `V`. This is the same inequality again. We can therefore reserve a disjoint part whose product pair has small energy to sum the product characters, bounding the absolute coefficient on the rest. The phases must split across these parts. A sufficient separation at step `s` is by aligned intervals of length `s`. Contributions at smaller sizes respect these intervals.

## Product estimates

Use the public degree and orbit checks of [the paired calculation](paired-reads.md) wherever that calculation is applied. They concern the fingerprint as a function of one random low limb. In an ordinary full cell use the high limb among the variables conditioned on there. We can include the good-event indicator in all expectations below. To obtain a bound for fixed tape with the averages in the statement, draw the independent high limbs conditional on passing their single-pair tests, keeping the low limbs uniform. One may instead fix any passing high limbs on those same-value pairs. Other random cells acting as multipliers below use the unrestricted law. The special cells and questions about the probability of reaching these conditions are specified below.

For an isolated group of `n` equal-value pairs write `ρ=(1+17/√k)/2` and `k=2^64`. Its expected product energy is at most `1+(q-1)² ρ^n`, `q=k³`. With `n=512` this is below `1+2^-127`, and with `n=768` below `1+2^-383`. For the initial block take `d+768` such pairs. Including `A` the expected energy is at most `1+2^-383` by the paired estimate. A nontrivial linear test alone vanishes in that first block since we use independent coordinates on the image.

In all the blocks added below, the zero character `λ` costs at most `(1+2^-383)^j` for `j` new blocks. Use at least 768 equal-value pairs per block. The lower phases are arbitrary and the full product energy is at most that of those pairs, by independence of the other factors given the public cells.

## Sizes 4 to 1024

Use one new block per size. For each `c` mark `m` distinct size-`s` intervals in that child position. In each such interval keep `n` independent pairs in one quarter if `s≥16`. For `s=4` use just one pair. Outside the pairs use the specified number of independent ordinary calls for extra multipliers. Use distinct cells with initial count one. All remaining factors are nonzero and independent of these random choices.

| `s` | `n` | `m` per child | Extra multipliers per interval | Bits of saving per active child |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 800 | 2 | 790 |
| 16 | 2 | 400 | 6 | 790 |
| 64 | 8 | 100 | 6 | 790 |
| 256 | 32 | 25 | 6 | 790 |
| 1024 | 56 | 14 | 6 | 770 |

Reserve a further aligned run of 2048 positions for 768 equal-value pairs, disjoint at the current size. This fits since `4ms+2048≤B` in every line. For each fixed product character the reserve is independent in its bits of all the marked intervals. It pays for the product character sum by the preceding rule. The following bounds on a marked interval hold for each fixed product character and all lower phases.

### A four-leaf interval

Here the two values at the selected pair can be **different**. Give the two calls independent uniform inputs. The auxiliary dereferences still read the two targets, and the two local words must be supplied in the chosen order. Their values now vary. Assume these varying words have been dealt with separately or are absent from the retained data. The variable part of `A` must still obey the stated rule. Counts and pointers do.

Write `X,Y` for the parts of the two fingerprints before adding the count. The pull product changes by `Δ=(t₀+t₁)(X+Y)` under the order switch, and the push product by `gΔ`. For the two other leaves write `U,V` for their pull fingerprints, with push fingerprints `U+d₀,V+d₀` where `d₀=t₀+t₁≠0`. For coefficients `a,b` on the pull and push, including the nonzero equality weight, the difference of the two additive arguments is

`Δ (a U V + g b (U+d₀)(V+d₀))`.

All other bit-dependent factors in the character ratio are independent of `U,V`. These include the block product test, since the two other leaves cancel in its ratio. Let `H` be the base plane spanned by the two limb weights. Require them independent over `K`. Products of elements of `H` span `E` over `K`, since scaling to `1,h` gives `1,h,h²` with `h` of degree three.

When `a+gb≠0` and `Δ≠0`, the absolute trace in the additive sign has a nonzero bilinear part on the two independent translated planes for `U,V`. Indeed take first the relative trace to `K` and use the product span and nondegeneracy of trace. Its signed mean has absolute value at most `1/k` by averaging a nonzero linear test on either plane, allowing its affine offset. The chance `Δ=0` is at most `1/k²`. When `a=gb≠0`, the test is linear in `U,V` with coefficient `a d₀ Δ`. As `Δ` ranges over its translated plane, this coefficient kills the entire plane for `U` with probability at most `1/k`, again by the product span. Thus for either nonzero test the expected squared bit average is at most `(1+2/k)/2`. This gives the first line.

### Larger marked intervals

In the first quarter use `n` equal-value pairs. Take the six fresh multipliers from the rest of this interval. All tests below size `s` split by quarter. In the squared bit average compare two independent bit lists. Their other phases have modulus one after cancellation of the fixed parts. They do not depend on the six fresh multipliers.

For two distinct lists the products in their variable quarter differ in either chosen side except at cost `2n/k` on that side. Indeed take the low limbs of the common pair values as independent variables. Each factor is a quadratic with the same nonzero leading coefficient in its own variable and has two possible constant terms differing by a nonzero field value. Two products from different lists cannot be identical polynomials. Compare the coefficients with the maximal powers in all but one changed variable, and degree zero there. Apply the polynomial zero bound. This only uses the uniform low limbs, so the high limbs of these pairs may be fixed.

Suppose the product difference on an active side is nonzero. Up to fixed nonzero factors, the additive difference left to average is a nonzero functional on the pair of products of the six fresh factors. Let `λ₀` be the common low limb weight. With the six high limbs specialized to zero, after scaling, the pull and push factors for fresh leaf `i` are

`z_i + a + r_i b,    z_i + a' + r_i b`,

with `r_i=g^(address_i)` distinct, `a=(β+α₀g+α₂)/λ₀`, `a'=(β+α₀g+gα₂)/λ₀`, `b=α₁/λ₀`. Require `a,a'` of degree three in distinct Frobenius orbits. The coefficient pairs on the **nonconstant** monomials span `E²` over `K`. For `0≤j≤5` they include the products of the constant pairs at every subset of size `j`. In the span are also the pairs `(a^j,(a')^j)`. Interpolate one factor at a time at `r=0`, using two unused distinct addresses for that factor with the other factors fixed. At every step at most four other addresses are required. The six powers then span by the Chinese remainder theorem on the two cubics.

Consequently the relative trace of the tested polynomial has at least one nonconstant monomial with nonzero coefficient. Allowing the other six high limbs back as independent variables preserves this fact. The polynomial is affine in each limb separately. Choose a variable that occurs. The probability that its nonzero coefficient polynomial vanishes is at most `5/k`. Otherwise averaging that variable makes the character mean zero. This proves an upper bound on the expected squared average in the marked interval of

`2^-n + (2n+5)/k`.

Use the trivial bound on equal bit lists. The other cases use the two preceding estimates. Multiply over the marked intervals of each active child to obtain the table. In applying the argument the exceptional event of a zero at a fresh multiplier can be included by bounding the nonnegative squared bit average without its indicator. The additive phase at zero still makes sense. The product character on these fixed leaves has already been canceled in the squared average.

## Sizes 4096 and 16384

At `s=4096` take one new block and use three size-`s` intervals per child position. In each use two separate quarters with 512 equal-value pairs apiece. This fits since the quarter has length 1024. Use a further size-`s` interval for the reserve of 768 equal-value pairs. At `s=16384` take three fresh blocks and in **each** of their four intervals use two quarters with 512 pairs apiece. There is then no separate reserve.

For one such interval write `V` for the product pair. Apart from the size-`s` additive test all earlier phases split by quarter. For each quarter with 512 pairs let `f_i(χ)` be the expectation of the other phase there times the product character `χ`. Its squared sum over `χ` is at most the untwisted product energy `J_i`. The function of the common product character for the whole interval is a pointwise product of the four functions before the size-`s` test is added. Its sum of absolute values is at most `sqrt(J₁ J₂)` by Cauchy-Schwarz on the two marked quarters. The other factors have absolute value at most one.

Let `r` be the number of nonzero sides of the size-`s` test at this child position. On `G` expand its additive sign in multiplicative characters. Every coefficient has absolute value at most `(√q/(q-1))^r` by the elementary Gauss sum estimate. Thus **after** the size-`s` test, the squared average for any fixed product character is at most

`(q/(q-1)²)^r J₁ J₂`.

Arbitrary twists in the other phases are permitted because the only bounds on them were the two energies. The two marked quarters use independent random cells, so their energies have product expectation below `(1+2^-127)²`.

At `s=4096` multiply the bound over the three marked intervals per child, using the extra reserve to sum the product characters. At `s=16384` write `r_c` for the number on each child and `r=sum_c r_c`. In each new block omit a child with minimum `r_c` from the preceding bound. Sum the product characters with that child's untwisted energy, using both its sets of 512 pairs. There is no loss of a full group of product characters here. The new bound contains the factor

`(q/(q-1)²)^(3(r-min_c r_c))`.

For `r≥1` the exponent is at least `r+2`. This pays for the at most `(q-1)^r` coefficient choices on a specified nonempty support.

## Total and scope

The [finite check](tree-energy.py) sums these energy bounds. At the five smaller sizes count the nonempty supports among four child positions, at most `q²` choices per active child. At the two larger sizes count among eight side coordinates. The expected energy minus one is below `2^-360`, giving distance below `2^-180` by Cauchy-Schwarz, with slack for the stated bound.

One way of making the fixed tape conditions independent of **all** selected cells is the following. For each leaf require the translate of the two-limb plane to miss zero for each possible count. This costs at most `1/k` per choice by the uniform `β`. For the six-element tests take a union over all `k` high limb values, costing at most `40/k` per pair. Use the same degree and distinctness test on `a,a'`. The common plane and nonzero scale checks also have failure of order at most `1/k` each. These tests involve no permutation state. With them the low and high limbs in the calculation may all be sampled without conditioning. Fixed factors not involving selected cells must remain nonzero as in the statement. The ordinary zero-event charge for the other leaves is separate.

There is room for ten aligned blocks in one column. Starting with one chosen block, at each successive parent add a single marked block in each of the three other children. There are three levels between `B` and `M`, giving exactly ten. If the roots on these ten blocks are uniform, multiplying by fixed nonzero siblings lets us use the [conditional parent calculation](active.md) at the next three heights. For that calculation take **two** such paths, one in each of two columns of a sector. Each gives one parent with four uniform children at each size. A single path does not supply that estimate.

This local result depends on the stated linear span condition. It does not show that the extra read products can be retained as information, or that the needed columns and cells can be supplied together. In particular it cannot be used if those extra reads give away the order bits. A complete comparison needs a placement, an elimination of the auxiliary nonlinear measurements, a bound for all linear span tests and a common accounting of the probability of all tests.

## Using distinct values throughout

One can use **independent uniform** call inputs on both rows of every pair, provided the changing local words of the extra reads are removed before this comparison. The affine measurement `A` is subject to the same restriction. The two designated cells have separate addresses and the independent calls can be from a region used for the hash rank estimates. The following replacements to the proof suffice.

For a pair put `X,Y` for the two fingerprints before adding the count. In the product character argument condition on `Y`. The constant quotients on that leaf have modulus one. On `X` use only the three elements `(X₀+t_j)/λ` for `j=0,1,2`. The two outer powers again detect the two characters, now with a modulus of degree nine. Thus `8/√k` suffices in place of `17/√k`. Use the same nonzero tests on every leaf. The six-element test may be relaxed to the corresponding three-element test. For a single occupied limb at a separate product-only pair, use the same three-element argument without a high limb.

For the larger marked intervals, keep the high limb of every first cell and the complete second cells fixed for the product difference estimate. On either side each order gives a nonzero factor times `X+t_i`, with two distinct roots in the low limb for the two orders. The two products for different lists are distinct by factoring at a changed variable. The total degree of the difference is now at most `n`. This improves the zero probability used there. The calculation for four leaves already uses distinct values. No other change to the estimates is needed.

If every selected position is an independent uniform public pair of full inputs and the hint chooses one independently, the selected inputs are independent uniform in the joint draw of the public pairs and the bits. The preceding costs can therefore be averaged with that draw, even allowing the public pairs as side information, since the comparisons condition on the selected values. This does not assert the cost on every fixed list. Using the same list for another estimate requires a common averaging argument or a public filter. The expansion of the other estimate must not condition the order bits on the hash rank events. The latter depend only on public pairs and the tape.
