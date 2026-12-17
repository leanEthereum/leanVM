# Fewer linear coordinates for the last checks

**Work in progress.** This page records two useful bounds and a way to pose the small batch problem. The [large batch](batch.md) currently uses at least 3,686,400 binary choices just for 1600 linear values in each of twelve labels. In the messages only three values per position round are sent. At any cut in the position sumcheck one can store the folded array at the cut and treat the earlier checks as a short list of quadratic measurements. A common small list of directions can test a whole family of quadratic forms.

## A bound for one subspace

Let `U,V` be 1600-bit arrays, each a bijective function of a uniform input. Write `Z_v=(1+v)U+vV`. Fix `v` of degree `D` over the binary field. For any subspace of codimension `l` in `E^1600`, the probability that a difference of two independent copies of `Z_v` lies in that subspace is at most

`min(1, 2^(floor(1600/D) - l))`.

This holds even fixing the second input. Among all differences lying in the subspace choose as many as possible, say `b`, with binary independent first-array differences. The corresponding `b` vectors of `Z_v` have rank at least `b - floor(b/D)` by the [minor multiplicity argument](positions.md) at zero. Hence `b ≤ 1600-l+floor(1600/D)`. All possible first-array differences in the event belong to the binary span of those `b` differences. The first array is uniform. For degree 192 the loss is at most eight bits. This bound does not need a probability estimate for the correlation between the two arrays.

## Preserving a whole family of ranks

Let `T_a` be matrices linear in `a ∈ E^m`, on a fixed domain of dimension 1600, whose ranks are at least `R` for all nonzero `a` under consideration. The index set can be any subset. Draw `n` independent differences as above. For a desired rank `r ≤ R` the probability that some matrix has rank below `r` on the sampled columns is at most the following sum, capped at one.

For each `0 ≤ b < r` put `t=n-b`, `l=R-b-floor(1600/D)` and `N=t 2^l`. For positive `l` and `t` use the term

`2 binom(n,b) (1+N(b+1))^m (3t/N)^t`.

Otherwise use one. Here the matrices, the index set and the tape are fixed independently of the sampled columns.

**Proof.** Choose `b` pivot positions and fix their samples. For a parameter making their images independent, a new sample hits their image span with probability at most `2^-l` by the subspace bound. If all `t` further samples hit for some parameter, select a witness parameter before drawing `N-t` further independent samples. With probability at least one half at most `2t` of those further samples hit, by Markov's inequality.

For a fixed combined list of `N` samples, the possible sets of hits have cardinality at most `(1+N(b+1))^m` as a family. Indeed a hit is the vanishing of all minors of size `b+1`, of degree at most `b+1` in the parameters. For each distinct set of misses choose a witness parameter, and for each missed index choose one such minor nonzero at that witness. Multiply these chosen minors over the set. The resulting polynomial is nonzero at its witness and vanishes at any witness whose set of misses does not contain the given set. Ordered by cardinality, the evaluation matrix is triangular with nonzero diagonal. The polynomials are independent, and have degree at most `N(b+1)`. Count even all separate exponents from zero to this bound in the `m` variables.

By exchangeability, the `t` true samples are a uniform subset of the combined list. The probability that all occupy a particular hit set of size at most `3t` is at most `(3t/N)^t`. Take the union over sets, pivot positions and `b`, and charge the factor two for the extra sampling. This proves the bound. It avoids paying for `2^(192m)` choices when only a short parameter list needs to be controlled.

The same proof applies to affine families. To preserve a rank restricted to a kernel, one can stack the kernel equations above the test and subtract their rank. Repeating the estimate for independent row and column samples requires conditioning on the first sample, with a rank margin left for the second estimate.

## The cut in the position sumcheck

Work in a single label with the notation of [the segment calculation](segment.md). Fold the combined array `Z` through `J` low position coordinates. For `J=4` and the real length 1600 the resulting array has 100 entries. The folded array determines the later position messages and triples. In each of the first `J` position rounds of the cubic sumcheck keep the three nonconstant coefficients in the variable shifted by the round challenge. The constant follows from the next round's endpoint sum or the final folded array. The known public weights undergo the same folds. At a given pair write the interpolated array as `Y+tΔ` and the weights as `w+te` at that shift. For the quadratic part `Q_w` with polar form `B_w` the three contributions in increasing powers are

`B_w(Δ,Y)+Q_e(Y), Q_w(Δ)+B_e(Δ,Y), Q_e(Δ)`.

The affine terms must also be included for sampling. For a low rank combination of measurements one can use extra linear coordinates as in the [segment argument](segment.md). Repeat on the smaller kernel. There are at most `3J+2` measurements including the two segment endpoints. This is a way to organize a proof, without presuming that every combination has high rank.

## Remaining questions

The segment argument includes up to 23 extra linear coordinates beyond `Z`. A random set preserving the rank on `Z` need not capture a rare response in an extra coordinate. The smaller construction must supply those directions, including the interactions of the two segment endpoints with the position messages. It must also preserve the rank arguments for the earlier pack and product checks. Finally the stack and the bus depend on the actual size and placement of the hash table. A smaller count of formal directions by itself would not prove a theorem for an execution.

## A cheaper comparison for low ranks

**Candidate reduction on a fixed tape.** Here is a way around the growth in the cost of repeatedly restricting kernels. We do not need to condition on the linear responses of the low rank parts of an active label.

Use one label. The ambient difference space is `H` of the [segment calculation](segment.md). Write `Y` for `Z` after the first `J` low folds. Its dimension is `1600/2^J` for `0≤J≤6`. Put `K=ker Y` on `H`. The two segment endpoints and the first `J` position polynomials are specified, given `Y`, by `m=2+3J` quadratic functions, including their affine terms. Write `B_a` for the polar form of the combination with coefficients `a`. Consider a list `A` of test columns in `H` and an integer `δ`. Suppose every combination of rank below `δ` on `K × A` has rank below `R` on `K × H`.

Let `W` be the linear span of the low combinations on `K × A`. The span could contain combinations of higher rank. Choose a basis of `k` low combinations for it. For each one keep at most `R-1` linear polar responses on `K` sufficient to determine all its polar responses against `H`. Extend each by the actual evaluation on `H`. Keep at most two more coordinates, the square root of the quadratic part on the remaining radical and the linear part at the public origin, extended as in the segment argument. These data and `Y` suffice to compute every value in `W`. Complete the basis by any `m-k` combinations. Keep their polar responses against all of `A`. Denote this enlarged linear map by `C`. It has dimension at most

`1600/2^J + k(R+1) + (m-k)|A|`.

This step can first be done over an algebraic closure. For a result over a finite field one needs a descending linear space and the rank inequalities after specialization. That issue is separate from the dimension bound.

For a fixed finite-field basis of `W` and a complement, the reference law uses the linear data for computing `W` and samples the complementary values independently uniformly. To compare it with the joint law including earlier quadratic checks, expand the product of operators `I = U + (I-U)`, one operator per label. Here `U` averages the complementary values of that label over uniform translations. For each nonempty set `S` take `I-U` on `S` and `U` elsewhere. In the Fourier transform this term keeps precisely the tests using a complementary coefficient at each label of `S` and nowhere else. To bound its norm, for labels outside `S` give the linear data determining `W` and reconstruct its values **after** the bound. For labels in `S` give only `Y` and keep all `m` quadratic values. Keep the other common linear data and the earlier quadratic values. The averaging operators commute with this readout, so the triangle inequality and contraction on signed measures give an upper bound by the sum of these norms. For each norm use Parseval and the [asymmetric rank argument](switches.md), summing only the retained tests. For support `s=|S|` this costs at most `2^(192ms)` upper characters, even when all the other labels have many low combinations. The term taking `U` everywhere requires only the low linear data and the earlier quadratic checks.

Suppose the right half supplies all the `C` images separately, jointly with the other linear data, and the left half supplies each test direction separately in its label, zero in the others, with arbitrary field coefficient. For `t∈S` first variations on the right need only fix `Y` in that label and can reproduce all responses from `K`. The measurements not disclosed in this comparison need not be fixed. In particular this holds for the extra linear data for computing `W` on an active label. Other changes required in the right half can have image zero. Earlier product and pack terms vanish on the rectangle. Therefore the rank is at least `192δs` for any retained character, in the presence of any earlier quadratic terms. One must still sum over those terms. This explains why low directions do not have to be removed one after another with smaller and smaller kernels.

## Getting the test columns before the tape

Here is a symbolic argument for the rank implication in the previous section. It does not require the two arrays of a call to be independent. Use the algebraic closure of the rational function field of the public tape. Write `K₀=ker Z`. For a subspace of codimension `l` in the `Z` space the first subspace bound on this page now holds without the eight-bit loss, by evaluating a nonsingular minor at `v=0`. The counting proof for a family of ranks holds over this field too, since the set of possible samples is finite.

Suppose `d=dim K₀≥2δ`. Consider the pencil obtained from the two segment endpoints with first argument in `K₀`. Its first matrix has rank at least `δ` by the segment proof. Take `n` independent uniform input differences as common columns across all twelve labels. At `v=1` the first matrix is a map applied to the first array alone and has rank at least `δ` symbolically in the other weights. Its images on the sample span at least `δ` dimensions except at cost `2^(δ-n)`. Indeed whenever the dimension is `i<δ` the next failure probability is at most `2^(i-δ)` by uniformity of the binary first array. Compare to drawing binary independent-uniform `δ`-tuples and use the union bound over their nonzero functionals. On success a nonzero `δ`-minor persists symbolically. At the roots of this pencil minor add columns until attaining the lesser of `δ` and the actual pencil rank. As in the segment proof this takes at most `δ` further columns in each label. Thus any combination with rank below `δ` on the selected columns already has rank below `δ` on `K₀ × H`. Position terms vanish on this last rectangle with first argument in `K₀`.

For a combination of rank at least `R` on `K × H` but rank at most `e=δ-1` on `K₀ × H`, test the map from the second argument to the dual of `K`. Its rank on `K₀` is at most `e` by symmetry. Hence the preimage of a span of `b` responses projects into a subspace of `Z` of codimension at least `R-b-e`. Apply the simultaneous rank estimate above with `l=R-b-e`. The candidate family can be fixed before any of the columns. In the case `d<2δ` use `e=2δ-1` with no pencil columns required.

For example, take `J=2, m=8, δ=10`. For `d≥20` take `n=25,R=33` and allow ten additional columns. For `d<20` take `n=36,R=36` with no additional columns. The two cases can use prefixes of the same list of 36 common directions. The dimension of `C` is at most 680 and 696 respectively. See [the specialization argument](specialization.md) and [the integer checks](compression.py). These are preliminary counts. The [large batch theorem](batch.md) used 1623 in that place. What remains is review of the specialization, the full count of earlier characters, and the layout. In particular the comparison does not yet show that a smaller execution works.
