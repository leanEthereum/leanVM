# Using fixed lists on a random tape

**Paper lemma for review.** The low rank subspace in [the compressed comparison](compression.md) can first be chosen over the algebraic closure of the rational function field of the public challenge tape. For the three examples below the necessary linear maps have bases of bounded degree after taking a power of two. One can choose the edges for all their linear images before the tape. The rejection cost for specialization of these maps and the exceptional rank test, over all twelve labels together, is less than `2^-28`. This is a finite preprocessing statement. The tests can be very expensive.

The proof uses two basic degree rules, the affine Bézout inequality and the bound on degree under linear projection. See [Krick, Pardo and Sombra, section 2 on degree](https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page=13). We give the details particular to this application, including how to handle inseparability.

## The incidence set

Use `k` for an algebraic closure of the finite field `E`, `q=|E|`, and `t` for all the independent field draws. In particular use the original independent coordinates for algebraic tests, without dividing by any rejection probability. Let `p` be their number. In one label take one of the following parameter sets.

| Early rounds | Measurements `m` | Rank test `δ` | Dimension of `Y` | Larger of the bounds for `C` |
| --- | ---: | ---: | ---: | ---: |
| 2 | 8 | 10 | 400 | 696 |
| 2 | 8 | 11 | 400 | 720 |
| 3 | 11 | 13 | 200 | 717 |

The [arithmetic check](compression.py) gives the sample sizes and thresholds for the two possible ranges of `d`. For δ equal to 11 take `n=26,R=35` at `d≥22` and `n=37,R=39` otherwise. With up to eleven pencil directions the two bounds on the dimension are 696 and 720. In the third line the parameters are `n=31,R=44` when `d≥26` and `n=45,R=46` otherwise. Its bound on the probability of failure to find the common directions by random sampling is below `1/200`, in each example over all twelve labels. Fix a successful list, with the additional pencil directions. These are formal choices of differences of inputs.

Let `V` be the incidence set of the pairs `(t,a)` where `a` is a projective coefficient vector for which the rank on `ker Y × A` is less than `δ`. Use each of the `m` charts with one coordinate of `a` set to one. Write `Y` also for its matrix on the ambient binary basis of `H`, extended to the field in use. It has its full stated rank generically, by setting the segment coordinate to zero. Exclude its dropping rank by one maximal minor. Stack the polar responses at the columns of `A` under `Y`. Use all minors of size `rank(Y)+δ` of the stack **that include the rows of** `Y`. This describes the incidence condition on good tapes. Indeed these minors test independence of the additional rows modulo the independent rows already present.

All defining polynomials have degree at most `δ` in the coefficient variables and total degree below `D=2^14`. Each entry of `Y` has degree at most four. Each polar entry before multiplying by a coefficient has degree below 128. The segment weights are the public local or word weights. The position weights are folded with at most three more factors. The quadratic part uses two copies of a combined array, each folded with at most three more factors in addition to the segment variable. The slot weight sum and translation affect the affine terms only. Even these terms have degree below 128 using the degree 46 packing weights, the fact that the pack weights sum to one, and at most one constant shift by that same packing factor. Equivalently for translation use one origin call at every position in the layer. The origin pair and the all-one packed value have the same scalar multiplier, so the translated forms have degree at most twice 46 plus the weight and fold factors. We need the bound for a fixed label, with the next label's weights computed directly from challenges.

Write `W` for the span of all low coefficient vectors over the algebraic closure of `k(t)`. We want a basis and a way to keep all low vectors inside it upon evaluation. We do not require every vector in this span to have low rank.

## Exceptional components

For polynomials of degree at most `D` on an affine space, the sum of degrees of their irreducible components of codimension `c` is at most `D^c`. Start with the ambient space and at every stage retain finished components. Intersect the remaining ones with one general scalar combination of the polynomials. Such a combination cuts each unfinished component properly, since the base field is infinite. Each step raises codimension by one on the new pieces and multiplies the sum of degrees by at most `D`. Every desired component appears by the step of its codimension, since all the cuts contain it. This proves the bound even for an arbitrarily long list of equations.

For an affine variety of dimension `b` and degree `h` over `k` the number of points whose coordinates lie in `E` is at most `h q^b`. On a positive-dimensional irreducible component slice by one nonconstant coordinate. Each slice has dimension at most one less, and degree at most the degree of the component. Sum the induction over the `q` possible values and then over components. A closed projection means the Zariski closure of the image.

In a chart discard the tapes in the closed projections of all components of `V` that do not dominate the tape space. In codimension `c` their projected dimensions are at most `min(p-1,p+m-1-c)`. Since linear projection cannot increase degree, their total probability in a chart is at most

`sum_(c≥1) D^c q^(-max(1,c-m+1)) < 2 D^m / q`.

For all other components any polynomial identity holding at their generic points holds on the entire component. In particular, a polynomial containment test for the low vectors in a space constructed at generic `t` will transfer without another elimination step.

## A polynomial description of the span

For a component dominating the tapes, choose a subset `z` of the unfixed coefficient coordinates forming a transcendence basis over `k(t)`. The other `h` coordinates, denoted `y`, are algebraic over `k(t,z)`. Thus `h≤m-1`. Adjoin an auxiliary vector `u` of length `m` and the equation `u·a=0`. On this component it defines an irreducible set, since one entry of `a` is one. The closed projection onto `(t,z,u)` is a hypersurface, since the projection has generically finite fibers and eliminates `h` coordinates. Let `F(t,z,u)` be its irreducible equation.

Here is a degree bound that keeps the small degree in the coefficient variables. Before projecting substitute `y_i=b_i+w_i^L` with `L=D-1`, choosing constants so that `y_i-b_i` is nonzero at the generic point. This is a finite surjective change of variables, with `L` distinct lifts in each coordinate at such points. Every equation after the substitution has degree at most `D+δL`, including the extra incidence equation. The components lying over the chosen component have codimension `h+1`. To see this, the substitution is finite free, and over the open set where no shifted coordinate is zero the equations for the roots have distinct roots. Alternatively their components over the generic point have the original dimension by algebraicity and cannot be contained in the inverse image of a strictly larger original component. The graph equation still solves for one entry of `u`.

A general linear section in the image coordinates down to dimension zero meets the hypersurface in `deg F` distinct points in the open set with finite nonempty fibers and nonzero shifted coordinates. Each has at least `L^h` lifts on these components. The degree of these components bounds the number of isolated points in the lifted section, by repeated linear cuts. Hence

`deg F ≤ (D+δL)^(h+1) / L^h < 2^57`.

For `m=8` even `2^43` suffices. Existence of the open set also follows by clearing denominators in the algebraic equations for the eliminated coordinates to make their ring integral over an open subset of the image. The subsets omitted have smaller dimension.

Over an algebraic closure of `k(t,z)` the factors of `F` in `u` are linear, with normals the conjugates of the generic coefficient vector `a`. Indeed the chosen coordinate of `a` is one. Treat the corresponding entry of `u` as the unknown and all others as independent variables. Its value is the linear combination of the other entries with the algebraic coefficients `a_i`. The irreducible equation is its minimal polynomial up to a factor in the coefficient field, by primitivity. Distinct conjugate vectors give distinct values on these independent variables. Each root has the same multiplicity `j`, a power of two including one. Thus `F` is a polynomial in the entries `u_i^j`. This reasoning allows a purely inseparable coefficient extension.

Differentiate with respect to the variables `u_i^j`. Regard the gradient as a vector polynomial. The span of its coefficient vectors over the closure of `k(t,z)` is exactly the span of the conjugate vectors `a^(j)`, where powers on vectors are entrywise. One inclusion follows by differentiating a product of distinct linear factors in those variables. For the other, evaluate at a point on just one of the hyperplanes. This gives its normal up to a nonzero scalar. In the original coordinates the point exists as well since raising to `j` is bijective over an algebraically closed field.

Take the coefficients also in `z`, which is independent over `k(t)`. This gives polynomial vectors in `t` alone. Their annihilator over the algebraic closure of `k(t)` is exactly the set of linear relations on the powered generic vectors of the component. In detail, a row over that closure kills all the coefficient vectors if and only if it gives a polynomial identity in the independent `z`, hence kills the full gradient and all the normals just described. These include every generic branch over the tape field. Polynomial relations on generic points of the geometric components hold everywhere on them. This suffices even when a component splits after extending the tape field.

Raise all these vectors to make the common power `J₀=2^57`, using `J₀/j` on the vectors already at power `j`. Take their union over components and charts. The span is `W^(J₀)`, and the polynomial degrees in `t` are at most `2^114`. Constants in `k` can be removed. The span is invariant under the `q`-power automorphism on constants fixing `t` because the original equations are over `E`. Expand each vector on a basis of a finite constant extension over `E`. Each coefficient vector is in the span by applying the trace-dual basis, which gives a linear combination of constant conjugates. Conversely their span contains each original vector. This gives polynomial generators over `E` with the same degree bound.

Choose a basis among these generators and complete it by coordinate vectors. Require an invertible minor on evaluation. For every remaining component the membership of `a^(J₀)` in this span is given by the vanishing of the larger minors. These are polynomial identities, and persist on the entire component. Taking unique roots in `E` gives the desired basis on the actual tape. There is no need for low points or algebraic coefficients to be sampled by the prover.

## The other linear rows and costs

Use all polar responses against a fixed basis of `H` for the chosen basis of `W`. Although this basis need not consist of low vectors, the combined rank modulo `Y` is at most `(R-1) dim W`. This follows by changing to a low basis over the closure. Choose pivots for this row list with `Y`. On their common kernel take a kernel basis by minors and use the square root of the quadratic part and the affine linear part for each basis vector of `W`, as linear functionals of the free coordinates. Extend by zero on the pivot coordinates. Add the responses against `A` of the complementary forms. This gives `C` with exactly the bound of the [compressed comparison](compression.md). All pivot choices can be made symbolically, and the larger vanishing minors remain zero on specialization.

For a loose accounting, after raising to `J₀` the original linear and polar rows including their coefficients have degree below `2^116`. Pivot determinants and a common-denominator kernel basis have degree below `2^128` since `dim H≤3200`. After evaluating the quadratics and squaring all rows to handle the square roots, clearing the common denominators row by row gives degree below `2^131`. One final image minor of order at most 3200 therefore has degree below `2^143`. This allows testing independence of an entire list of projected edges by one minor. The denominators, original pivot tests, the test for `Y`, the coefficient basis test and these final minors need fewer than 20 such nonvanishing tests per label. Even charging `m` charts and all twelve labels, the failure in the independent tape experiment is at most

`12 (2m D^m + 20·2^143)/q < 2^-28`.

The public rejection test may directly check the coefficient containment on the specialized field by enumeration. The discarded component bound is only used to prove that enough tapes pass. No efficient algorithm for these tests follows from this argument. Other failures, including binary coefficient rank on the repeated edges and the comparison with earlier quadratic checks, have separate costs.
