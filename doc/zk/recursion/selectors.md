# Separating the high selectors of the first opening

**Partial reduction.** The [first word comparison](combined-weights.md#supplying-the-base-word-coefficients) supplies 57 independent base scalars on each of up to fifty differences of inputs and middle states. Only thirteen differences need to be tested everywhere. The rest can use shorter lists of queries chosen at verification time from predetermined subsets of the high indices. This is a statement about the linear image. It gives no lower bound on the probability of binary rank for the thirteen directions. The [reviewed placement](probes.md) still uses the full fifty sets.

## The determinant

Work over `K`. Let `V⊆K^50` be the span of one-cell edge differences. For the query `x` let `z=W₂₂(x)`. It depends only on `y=x >> 22` and takes different values on the 64 possible high indices by the kernel of the subspace polynomial. The recurrence gives `W₂₃(x)=c(z²+z)` for a fixed nonzero scalar `c`. Write `b=c(z²+z)`. The vector `T_x D` in the earlier calculation is obtained by multiplying consecutive groups of four entries of `D` by

`(1,z,b,zb)`

and summing within each group. The last group has length two and uses `(1,z)`. Thus there is a polynomial matrix `T(z)` with twelve rows of degree at most three and one of degree at most one.

Take any ordered spanning list of one-cell differences. Over `K(z)` choose from their images a basis of size `r≤13`. These are actual directions, without forming new combinations of calls. Choose `r` rows giving a nonzero determinant `P` on these columns. Its degree is at most `min(3r,37)`. For each high index `y` let `δ_y` be the dimension missing from `T(z)V` after taking the chosen columns at that value. Then

`Σ_y δ_y ≤ deg P ≤ 37`.

Indeed the specialized rank on the whole list is at most `r` since every larger minor vanishes identically. The chosen square minor loses at least `δ_y` in rank. At that point constant row operations make at least that many rows zero in the specialization, so the root has at least this multiplicity. The 64 points are distinct.

## Additional directions

Process the remaining directions in any order, keeping a direction only if it increases the image at some high index. Record the set `S_j` of high indices where this happens. Each increment is one and each `S_j` is fixed before any query is drawn. Then `Σ_j |S_j| = Σ_y δ_y ≤ 37`. The total number of directions is at most `r+37≤50`. Each new direction outside the rational basis also increases the span in `V`, since a dependence over `K` would still hold after applying every selector.

For the first `r` directions supply the full query profiles as before. On each further direction supply only the profiles for queries with `y∈S_j`, jointly with its ordinary scalar profiles. The other query profiles on that direction must still be included as translations in the linear map. Here is the reason that these tests suffice.

Take a binary character in the dual of the claimed product image. Express the base part by trace functionals on each `T_x V`. After removing the earlier hybrid terms as in the grid argument, all nuisance terms at a fixed slot in the first right quarter are included in the ordinary scalar profiles of the direction being tested. At the first `r` directions the full tests therefore kill the character on their images at every query. At a later direction its base images outside `S_j` already lie in the earlier spans and thus have coefficient zero. Inside `S_j` the joint test kills the remaining coefficients. By induction this holds at all directions, hence on all of `T_x V` for every queried `x`. The same reasoning applies to the linear correction with zero ordinary scalars in the last rectangle. In the forward construction one sets the last new coordinates first, correcting their effects in earlier spans afterwards.

## How many short profiles

For the cutoff `x≥2^21`, the probability of one high index is at most `2/127`. Conditional on the cutoff and different quotients by sixteen, those quotients are sampled uniformly without replacement. The expected number of extra base scalars, counting an index once for each direction in which it increases rank, is at most `57·37·2/127<34`. This figure concerns queried coordinates. It is not an allocation of physical calls, which must be made before seeing the indices.

A conservative allowance independent of the matrix test can be obtained by first bounding the chance that any recorded subset occurs more often than allowed, then dividing by the probability of distinctness. Alternatively for a fixed subset of size `k`, the probability of at least `t` hits under the two restrictions is at most `binom(57,t)(2k/127)^t` by specifying the hit positions. Such losses cannot be charged conditional on the binary rank unless one has also paid for that conditioning.

Even when all extra directions are free, using [the long interpolation test](base.md) on thirteen generic directions would require `13·229632>2^21` positions in the full-rank case. This exceeds the right half before any other reservations. A different argument for the main directions is still necessary.
