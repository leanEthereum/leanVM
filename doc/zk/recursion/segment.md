# The last segment and the position sumchecks

**Partial theorem on paper.** One can jointly simulate the two segment endpoints in each of the twelve layers, all the position sumchecks and their triples, with distance below `2^-189` on each accepted public tape. The construction uses `2^22` calls in packs of sixteen. Up to the first 4096 calls can be fixed arbitrarily. Each of the prescribed dummy calls uses one fair hint bit. This is an existence result with public preprocessing that can take exponential time. No property of the joint law of two intermediate states is required. The theorem is for a different batch and different hints from [the working driver](prototype/).

The main change from [keeping both arrays](switches.md) is to retain their combination and at most 23 further coordinates per label, some only for a rank argument. We handle the exceptional case in which some mixture of the two segment tests has very low rank. The estimates below are for formal arrays and the public verifier weights. They do not require testing any concrete round.

## Setup

Fix a label, that is, a layer of the reduction. Write `S=(U,V)` for its two binary arrays of length 1600 on one input. Each of the two projections takes all binary values, by bijectivity. Let `H` be the span of differences of pairs of images, initially over the binary field, and use the same name after extension of scalars. Its dimension is `1600+d` with `0≤d≤1600`. It is spanned by images of edges of the connected input graph of [the choice construction](switches.md). Both projections map `H` onto the full 1600-dimensional space.

Write `X` for the pair of arrays after folding over all the pack bits with the new pack point and the sixteen new in-pack weights. This is the sum with coefficients `A_t(p)` of [the choice construction](switches.md), before combining the two segments. It lies in a known translate of `H`. One origin is the pair from using all zero inputs with the same weights. Write `v` for the fresh segment coordinate. The position checks use only

`Z=(1+v)U(X)+v V(X)`.

Here `U,V` also denote the corresponding projections. The two endpoint values are affine quadratic functions `f,g` of the respective components of `X`. Their polar forms are `B` on the respective components, with

`B(x,y) = sum_j w_j (x_(j+1)y_(j+2) + y_(j+1)x_(j+2))`,

using the public cycles of length five and the weights of [the pack calculation](packs.md). The linear terms, including those from the choice of origin, are kept in the functions. The last cofactor evaluated at `v` is a function of `Z`. Thus the two endpoints, `Z` and the public tape also determine that cofactor polynomial, provided `v` differs from zero and one. They need not determine the preceding cofactor without further data.

All choices of edges in the proof will first be made over the rational function field of the free native challenge variables, with coefficients in `E`. This is just a way to choose fixed finite lists before the tape. We give a specialization argument below. There is no choice of challenge in a guest.

## Why there can be at most one problem ratio

The map `X ↦ Z` on differences has rank 1600, by setting `v=0`. Write `K` for its kernel on `H`. For the pencil of polar forms define

`D(a,b) = polar(af+bg) restricted to K × H`.

The two individual matrices `D(1,0), D(0,1)` each have rank at least `d/2` over the rational function field.

To see this, set `v=1` for the former. Its first argument then ranges over a fixed binary subspace of dimension `d` in the first component. The second projects onto the full first component. With `v=0` the same argument applies to the other matrix on the other component. Equivalently, stack the map whose kernel we take above the linear map to the dual. Subtracting 1600 from the stacked rank gives the restricted rank, so it suffices to exhibit these specializations.

On any fixed subspace of dimension `d` a generic `B` has rank at least `d/2` as a map to the full dual. Take two independent symbolic choices of the weights. Their two full maps together are injective. In each five-cycle every edge weight is nonzero, and a nonzero kernel vector has all five entries nonzero by the recurrence at the vertices. A common such vector would make the ratios of adjacent edge weights agree at the two choices. This would make those two weight polynomials proportional. At the first layer one can select a full word containing one bit and then another full word, by the Boolean specializations of the output weights. At a later layer one can set the combiner to zero and select each local coordinate, before the fixed invertible transpose. Hence no such proportionality holds for the distinct coordinates in a cycle. Each of the two restricted maps has the same symbolic rank. Their ranks sum to at least `d`.

If `d<24` keep the entire pair in linear coordinates. There is then no quadratic test left in this label. Otherwise both individual ranks are at least twelve. Any two distinct projective ratios have ranks summing to at least twelve, since the individual matrices are in their span. The following rules include all ratios over the algebraic closure.

1. If all ranks are at least four, keep `Z` as the linear data. Test both endpoints.
2. Otherwise there is exactly one ratio of rank `r≤3`. Keep its value by means of extra linear data and test just one complementary endpoint.

In the second case use `r` linear coordinates on `H` whose joint kernel on `K` is the radical there against all of `H` for that ratio. They can be taken as evaluations of the polar form against `r` basis vectors of `H`. To make the value itself determined, add at most two more coordinates. Indeed on that radical the homogeneous quadratic part is a sum of squares of the coordinates in a basis, with field coefficients. After the tape is fixed take the square root of each coefficient in the finite field and extend the resulting linear function from the radical to `H`. Also extend the linear part. If both vanish on a difference in the radical, the difference changes the exceptional value by zero, at every starting point of the translate. This includes linear terms even in characteristic two.

The choices for the second case can be made before the tape without using formal square roots. The homogeneous quadratic part on the radical is the square of a linear form after adjoining square roots. In the specializations below, use the equations for its square, or square the entries of the whole matrix containing this row before taking minors. The linear map to this extra coordinate is understood on the actual finite field. For the complementary endpoint take `f`. Its rank drops by at most `r+2≤5` on the smaller kernel, so at least seven remain.

Let `P` denote the resulting linear data and `K'` its kernel on `H`. Discard dependent coordinates by choosing independent rows. For each nontrivial field combination of the endpoints still to be tested, the rank on `K' × H` is at least four. There are at most `1605` linear coordinates when `d≥24`.

## A short list for every ratio

For a homogeneous pencil of matrices of generic rank at least four, with rank at least four at every projective point over the algebraic closure, at most eight columns suffice to preserve this lower bound at every point. Start with a nonzero four by four minor. Its homogeneous determinant has degree four. At each of its roots, including infinity, the rank defect of that minor is at most the multiplicity of the root. Indeed constant row operations at the root give as many vanishing rows as the defect in local coordinates. At that root append at most the defect in columns from the full matrix, using all rows, to restore rank four. The sum of multiplicities is four. This proves the assertion. For a single matrix four columns suffice.

Apply this to `K' × H` using an edge basis of `H` as columns. For every chosen column `a` append to `P` the two linear functionals `polar(f)(·,a)` and `polar(g)(·,a)`, dropping dependent rows. Call the larger map `P⁺`. Its dimension is at most `1605+16=1621` for the large case, at most `1623` in all cases. With all twelve labels the sum of these dimensions is at most 19476.

Suppose the switches give the following two properties.

- The aggregate differences map onto the product of the twelve images of `P⁺`.
- Every chosen test column in its own label can be produced in the aggregate differences with arbitrary field scale and **zero** in all other labels, on the full pair arrays.

The first property gives exact uniformity of the product of the `P` images, translated by the public origins. It also supplies variations fixing all those linear data and prescribing independently the remaining polar responses available on each `K'`. The second supplies tests of those variations on a second, unrestricted argument. Thus for a character with `s` active labels, the binary polar rank on the kernel of all the `P` data against all switch bits is at least `4·192s`. This uses the nondegenerate trace pairing. A rank-four field-valued response provides four independently variable field entries, and pairing them with arbitrary field coefficients tests all 768 binary dimensions. Dependence of an image on several labels at a single call is allowed.

By [the asymmetric rank estimate](switches.md), the squared distance times four, averaged as there over the disclosed linear data, is bounded by

`(1 + 2^(384-768))^12 - 1 < 2^-380`.

For this count the two remaining endpoints in one label have at most `2^384` possible binary characters. The simulator samples the linear data, solves for an arbitrary lift to the public translate, computes the determined values and samples each remaining endpoint independently uniformly. It solves for the other endpoint when there is one exceptional ratio. The coefficient on `g` in that ratio is nonzero because the rank for `f` alone is at least twelve. Only the linear data, not this arbitrary lift, are used to run the position computation. This proves the distance bound once the two properties hold.

## Fixed positions and challenges

Apply the backward basis construction of [the switch proof](switches.md) to `P⁺`. The notion of growth is now independence of the projected columns over the extension field, label by label. We only need the growth decisions to be fixed before the draws, as justified below. A column need not be binary in that basis. The binary switches still set arbitrary extension coefficients on the images of the chosen edges. This supplies the first property.

For each of at most 96 test edges, also reserve a separate step with all twelve labels irrespective of growth. The full pair difference is fixed at those positions. Independent control of the twelve coefficients therefore supplies the second property, even if some of the same edges occurred earlier.

Use `192s+16` positions for `s≥2` labels and 200 for one label, with the single-label templates of [the thirteenth-label argument](switches.md). Here each half has just three base-128 digits. There are `16384+3584+784+84=20836` templates per half. At most 60 meet the first 4096 calls. Use the same templates in both halves. At most 19476 are needed. The total load is at most

`19476·200 + 96·2320 = 4117920`.

Balancing the other steps gives a load at most `2058960+1048` per half. This fits even with the fixed prefix. All remaining calls may be set to public constants. As before, each edge can differ in just one input cell. The twelve weights for each site use independent new pack points between labels, and the sixteen slot weights within a label are independent over the binary field. No conditioning on the outcome of another rank test is needed for these bounds.

The main failure terms are bounded by

`(48·2^-8 + (9738+96)·2^-16) q/(q-1) < 0.34`.

The remaining terms for the first pieces, the shorter pieces and the ratio coupling are below `2^-14` by the same subset argument, using degree at most seventeen and at most twelve labels. These tests use only public data.

## Specialization of the finite lists

Here are details of passing from symbolic choices to a public test. They are useful since choosing edges after seeing the challenges would invalidate the construction.

If the small ratio exists it is rational in the free challenge variables. Here is an argument that also covers inseparability. Let `W` be the column space at the exceptional ratio `(1,z)`, over the field containing `z`. It has dimension `r`. Projection to `r` pivot coordinates is injective on `W`. The columns of the form `x+z y` in `W`, with `x,y` over the smaller field, hence have smaller-field dimension at most `2r`. If `1,z` are independent, taking either coefficient is a well-defined linear operation on this space. The rank of each coefficient matrix is therefore at most `2r≤6`, a contradiction. Thus the ratio is rational, including in characteristic two.

After clearing denominators, take the two coordinates of the ratio relatively prime. They divide the end coefficients of any homogeneous minor nonzero at both coordinate axes, by the polynomial factor theorem and unique factorization. A minor nonzero at one axis suffices if factors of the other variable are first removed. In the latter case use the first and last nonzero coefficients. The exceptional ratio has both coordinates nonzero.

For clarity one can implement specialization entirely with minors and polynomial identities.

- Fix the binary bases and independent projected columns selected at each label. Check that the indicated pivots do not vanish. Dependences over the rational function field persist by the larger vanishing minors. For the one square root row, square **all** the entries of a matrix before taking its minors. Squaring preserves rank on the finite field. With ordinary denominators cleared, these squared entries are polynomials over the rational function field. The independent rows of `P` determine the full linear data. On the radical the square row is obtained by using nonpivot coordinates in a kernel basis, recording the homogeneous quadratic value on each basis vector and extending by zero on the pivot coordinates.
- In the exceptional case check the indicated rank `r` and the four independent responses on the smaller kernel. A restriction to a kernel can always be tested by stacking the new rows under the kernel equations and subtracting their rank. Where the ratio is fixed, preserve one nonzero minor.
- In the two-test case the four-row minors of the pencil restricted to the chosen columns and to `K` have no common projective zero. Choose a nonzero minor and a constant linear combination of all minors nonzero at each of its at most four roots. Such a combination with coefficients in `E` exists, since each root forbids at most a `1/q` fraction of choices by varying one coefficient. Preserve the nonzero resultant. Explicitly the two forms of degree four times the four monomials of degree three each give a square matrix in degree seven. The eight rows are independent precisely when the forms have no common factor over the algebraic closure. In the coprime case a relation requires one form to divide a polynomial of degree at most three. With a common linear factor the image lies in a space of dimension at most seven. This gives an ordinary minor test.

One loose degree bound is as follows. A weight, homogeneous coefficient or linear coefficient on the translate has degree below 128 in the native challenges. The origin uses only the sum of the sixteen slot weights since all pack equality weights sum to one. The generator of the kernel of `Z`, using Cramer's rule and a common denominator, has entries of degree at most 1600. Hence a twelve-row pencil determinant has coefficient degrees below `2^15`, bounding the exceptional coordinates as well. The `r≤3` additional rows defining the radical have degree below `2^16`. Together with the `Z` rows their pivot determinant and common-denominator kernel basis have degree below `2^18`. Evaluating a quadratic on these vectors and clearing its denominator, also allowing for the ratio, needs degree below `2^20`. In each remaining matrix all rows, after simultaneous squaring when needed, have degree below `2^22`. There are at most 3200 columns in a basis and at most eight factors in the resultant. Thus even `2^39` per certificate suffices. One needs fewer than `2^20` certificates, since for each label one can check an entire nested list of independent projected edges by one final minor, together with the rank and radical tests just listed. Failure costs below `2^59/q` by the polynomial zero bound. The other exclusions such as `v=0,1` cost below `2^12/q`. In particular the public test including the switch weights passes with probability over `0.65` in the independent tape experiment.

This test can use advice consisting of the chosen edges, their images and the finite polynomial certificates. The argument imposes no distribution assumption on the map producing the two states. It gives no fast algorithm for discovering the spans or the list of edges for arbitrary maps.

## What it leaves out

The law of a projection of the two **final** arrays is being studied. There is no joint assertion yet with the products at the start of a layer, the earlier normalized endpoints, the table evaluations, the literal table share or the reduction to slices. The batch is also much larger than the verified wrapper. The switch distributions here and the independent uniform calls in [the earlier pack theorem](packs.md) are different.

One useful variant is to put the growth steps for `P⁺` in one half of a `2^23` batch and the test edges in the other half. Each set has its own split for the coefficient test. The displayed bounds still hold, with the same number of weight tests and at most one extra pack bit where applicable. The lower pack rounds have no interactions across the two halves. Thus a character testing segment endpoints and any lower quadratic data still has the same rank bound from that rectangle, as long as no further linear data are being fixed. Summing over the lower characters needs another argument.
