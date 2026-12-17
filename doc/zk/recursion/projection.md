# Fewer linear responses at the last checks

**Proposed refinement of the abstract batch theorem.** The [previous bound](compressed-batch.md) for the linear map `C` in one label was 720 extension entries. Here it is 582 at the same cut. All sixty common directions used below are already supplied on the left in that construction. No further left positions are needed. The [finite checks](projection.py) give 418464 unused positions on the right before allocating the extra openings and bus masks of the larger layout. The count for a cut after three position rounds is 512, with different requirements on the left and a different top rank count. This page uses no property of a concrete hash beyond the hypotheses of the batch theorem.

There are two savings. In the low-rank part, all responses against the kernel of the segment fold are contributed by just the two segment functions. In the other part, one can take general linear combinations of the available test columns. There is a small family of combinations that preserves the required thresholds for **every** coefficient vector. These formal test columns do not need to be the images of individual dummy calls.

## Notation

Use the [compressed comparison](compression.md) over an algebraic closure of the rational function field of the tape. Write `H` for one label's space of pairs of formal arrays, `Z` for the segment combination, `Y` for the later fold and

`K₀=ker Z ⊆ K₁=ker Y`.

Here `K₁` denotes a space of first arguments, unrelated to the base field. Put `d=dim K₀`. Let `B_a` be the polar form for a coefficient vector `a` in the `m` functions still to be checked. Write

`T_a : H → K₁*`,   `T_a(y)(x) = B_a(x,y)`.

Use the following parameters. The sample size for the first test is 60 in both cases.

| Position rounds | `m` | `δ` | `dim Y` | `l` | `s=δ+m-1` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 8 | 11 | 400 | 15 | 18 |
| 3 | 11 | 14 | 200 | 20 | 24 |

## Sampling before the tape

Choose the sixty common differences as in the smaller batch. In every label with `d≥2δ` append at most `δ` directions to test the segment pencil on `K₀×H`, by the pencil argument of the [compressed comparison](compression.md). The existing common sample gives a nonzero `δ`-minor in the first matrix except for a cost of `2^(δ-60)`. At the roots of that minor add the needed directions. If the rank on the full test list is less than `δ` for a particular coefficient vector, its rank on `K₀×H` must be less than `δ`. Indeed the position terms vanish there. For `d<2δ` append nothing. Call the list `A`. Thus whenever `rank T_a(A)<δ`,

`dim T_a(K₀) ≤ e`, with `e=δ-1` for `d≥2δ` and `e=2δ-1` otherwise.

This follows by symmetry and restriction of the first argument. We also have simultaneously

`dim T_a(H) - dim T_a(K₀) < l`

for every such `a`, for a good choice of the common directions. To see this consider a fixed parameter with the difference at least `l` and `b<δ` previous independent responses. The set of samples hitting their span projects into a subspace of `Z` of codimension at least `l-b`. Indeed after adjoining `T_a(K₀)` to that span, take the inverse image under `T_a` and quotient by `K₀`. Hence the hit probability is at most `2^(b-l)` by the symbolic subspace bound in [the sampling proof](compression.md). Its simultaneous bound applies with effective rank `l`. The events used to count hit patterns still ask for the original tests of inclusion in the span, given by the same minors of degree `b+1`. The enlargement of the span is needed only for the probability at one parameter. The sum of the sampling and initial pencil failures over the twelve labels is less than `1/200` in [the check](projection.py). This replaces the corresponding item of the old sampling budget.

## A projection independent of the tape

For a family of matrices `T_a(A)` linear in `a` there is a matrix `D` over the actual field `E` with `s` columns such that, over the whole algebraic closure,

`rank T_a(A) ≥ δ  ⇒  rank T_a(A D) ≥ δ`.

The converse is immediate. The notation `A D` means taking formal linear combinations of the columns in the list. In particular their use in the rectangle of the polar rank proof is allowed because the left supplies each column of `A` in isolation with arbitrary extension coefficient.

Here is a finite-field justification. Use projective coordinates for `a` and choose `δ` independent rows of `T_a(A)`. Their number of choices is at most `binom(3200,δ)`. A rank drop after multiplying by `D` implies the existence of a nonzero projective row combination `u` on these rows giving zero on all `s` columns. On the open locus where the row combination before projection is nonzero, this gives `s` independent linear equations on the entries of `D` for fixed `a,u`. The two coefficient parameters have at most `m-1+δ-1=s-1` dimensions in total. Thus the closure of this bad incidence has dimension strictly less than the number of entries of `D`. Equivalently, solve in any one nonzero coordinate of the combination, separately in each column.

On a pair of affine charts the equations have degree at most three in all unknowns together. The components meeting the open locus have sum of degrees at most `3^s` by the affine degree bound of [the specialization lemma](specialization.md). Their projected closures still have that degree bound. The point count on coordinates from `E` therefore costs at most

`m δ binom(3200,δ) 3^s / |E| < 1`.

The argument works over the symbolic tape field, counting matrices with entries in its finite constant subfield. Choose `D` once before drawing any tape. There is no probabilistic loss on the actual tape from this existence calculation. Apply specialization to the smaller list `A D` itself.

## Counting the linear data

Let `W` be the span of all the low coefficients and `w=dim W`. Choose a basis consisting of low coefficients in the symbolic closure. For any one of them, after the responses on `K₀` are included one needs at most `l-1` further rows on `K₁`. For **all** of them together, the rows from `K₀` have joint rank at most `e min(2,w)`. Indeed only the first two coefficients contribute on that space. Select at most two of the low basis elements whose first two coefficients span those of the basis. Every other restriction is the same linear combination of their restrictions. The two further rows per function determining the square and affine parts are counted as before. For the complement keep responses against just `A D`. The total dimension is at most

`dim Y + (l+1)w + e min(2,w) + (m-w)s`.

For two early rounds the maximum is 582. For three it is 512. The use of a low basis only bounds this dimension. In forming the actual map one can take all the polar responses of the specialized basis of `W` against `H`, with dependent rows discarded. Their span modulo `Y` is invariant under a basis change. The two additional rows are then constructed for that basis as before. This deals with the possibility that the low basis itself does not descend to `E`.

For the second line, the same specialization estimate with `D₀=2^14` still applies at `δ=14`. Indeed the defining minors including `Y` have degree at most `4·200+128·14+11<D₀` and `(D₀+14(D₀-1))^11/(D₀-1)^10<2^57`. The bound on all twelve exceptional sets is below `2^-28`. For the first line all the old degree bounds apply unchanged.

Use the smaller list also in the complementary rank proof. A high combination is detected on it, and the low combinations can be computed using their complete polar data. The formal combinations need no extra positions at the left and do not alter the right-hand growth argument. For two early rounds all the rank counts of [the smaller batch](compressed-batch.md) apply with the same thresholds. For three early rounds the change in the number of upper characters and the placement are independent issues. The saving here is in the map on one label.
