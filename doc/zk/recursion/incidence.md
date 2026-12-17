# Why pair ranks, bases and root counts do not imply coverage

**Obstruction to a class of arguments.** The [split calculation](splits.md) and [partition](bases.md) give precise information about the binary rows. The following example gives the same conclusions and the same binary root counts while violating [the probability target](early.md). It is a family of linear maps. It does not use the novel polynomials of leanVM.

## Statement

Use `N=2^24−2^17` points. Fix any partition into `M=N/64` groups of 64. There exist binary linear maps `A_x` from 4096 bits to 64 bits, one per point, with the following properties.

1. Stacking the maps for any two distinct points gives rank 128. On each prescribed group the rank is 4096.
2. For `0≤i<4096` every nonzero binary combination of columns numbered zero through `i` is zero at at most `i` points. The column numbered zero can be the same unit at every point.
3. For any history of at most 56 distinct points each further distinct point raises the rank by at least 24.
4. On 57 points sampled uniformly without replacement the probability of rank 3648 is less than `2^-32`.

Here property 2 is only the root count on **binary** combinations. It says nothing about degrees as polynomials in the actual query variable. Property 3 strengthens the conditional moment estimate used in [the calculation of small ranks](bases.md) since `2^-24` is below the stated upper bound there. The example also permits the grouping of 32 consecutive points used for single-group interpolation by keeping both halves of each prescribed pair of groups together.

## The 40 rows that can prevent full rank

First construct maps `L_x` from 2560 bits to 40 bits. Take thirteen independent copies of the following schedule. Each copy has its own 192 columns split into eight sets of 24 columns. Each point uses three different sets and has one row supported on each. Use the following list within each group of 64 points.

- Take all 56 triples of different sets.
- Take eight more triples of cyclically consecutive sets, one for each starting set.

Each set occurs `21+3=24` times. Independently for each group and copy permute the points and the set labels uniformly. Thus one specified point sees a uniform three-element subset, independently across groups and copies.

Within a set, use the 24-bit coordinates of a field of size `2^24` and a generator `u` of its multiplicative group. For group `g=0,…,M−1` assign the 24 occurrences to the rows `u^(24g+j)` for `0≤j<24` in any order. The rows form a binary basis in this group, by multiplication by a nonzero element and the degree of `u`. Across groups no rows of this set repeat, since `24M<2^24−1`. The 39 rows so far use 2496 columns. Add one row per point on 64 fresh columns, using the same construction with degree 64 and all 64 points per group. This gives `L_x`.

Within a prescribed group the stacked rows of `L_x` form a basis of the 2560 columns. For two points the rows are independent too. In each set there are at most two such rows and any two distinct nonzero binary vectors are independent. Both properties hold on every schedule.

## Bounding the chance of 57 successes

If more than 24 of the drawn points hit the same set of one copy, there is a dependence. First consider one point from each of `n` distinct groups. In one copy let `D_i` count uses of set `i`. Its marginal law is binomial with parameters `n,3/8`. Write `p_n=Pr[D_i≤24]`. Then

`Pr[all eight D_i≤24] ≤ p_n^8`.

Indeed fix one set and condition on the points using it. The other seven sets see an independent uniform pair on each such point and an independent uniform triple on each other point. An upper bound of 24 on the loads of any specified other sets becomes weakly easier as more points use the first set. Couple by deleting a uniformly random member from a triple. By exchangeability the conditional chance depends only on the first load and increases weakly with it. The indicator that the first load is at most 24 decreases weakly with it. Their covariance is nonpositive, as follows by multiplying the two differences on independent copies. Peel off one load bound at a time. Independence of the thirteen schedules now gives the bound `p_n^104`.

In the actual draw write `r` for the number of points after the first in their group. Keep just one point per occupied group, selecting these by draw order, independently of the schedules. At any draw the conditional probability of a repeat group is at most `a=56·63/(N−56)`. Thus `Pr[r≥j]≤binom(57,j)a^j` by prescribing the repeated steps. A necessary condition for full rank is that the retained points satisfy all the load bounds. Averaged over schedules its probability is at most

`Σ_(j=0,…,7) binom(57,j) a^j p_(57−j)^104 + binom(57,8) a^8 < 2^-32`.

The [integer check](incidence.py) uses rational arithmetic. Fix a schedule at or below the average. No assertion about a random schedule is needed from here on.

## Adding the root counts

Take the first 1536 input bits as the coefficients of a polynomial `P` of degree below 64 over the field with `2^24` elements. Use 24 consecutive bits per coefficient, constant term first, starting with a basis vector equal to one. Label the points by distinct elements `z_x` of this field. Call the remaining 2560 input bits `v`. Set

`A_x(P,v)=(P(z_x)+B_x v, L_x v)`

with `B_x` binary linear maps to the 24-bit field. The output may be identified with 64 binary coordinates in `K`, taking the first basis vector to one. Interpolation on up to 64 points gives full rank on the first outputs by varying `P`. Consequently the claims about two points, the prescribed bases and the minimum gain follow for all choices of `B_x`. Any dependence among the last outputs remains a dependence in the whole matrix.

If `v=0` and `P≠0`, the root count follows from the degree of `P`, at most the highest nonzero bit index. Otherwise that index is at least 1536. Choose the `B_x` independently uniformly. For any fixed `P,v` with `v≠0`, even just the first output vanishes at 1537 or more points with probability at most

`binom(N,1537) 2^(−24·1537) ≤ 1/1537! < 2^-4096`.

A union bound over all inputs gives a simultaneous choice. This proves the four properties.

## Scope

This result only excludes arguments that retain the stated facts about the query matrix and discard the other structure. In particular the maps need not be restrictions of the degree-ordered polynomials over `K`, have the multiplicative relations among their columns, or have the specific split matrices of [the two-point proof](splits.md). The result gives no lower bound on failure for leanVM and no reason to change its verifier.

## Even exact tests of common projections are insufficient

The example can also be made to have all the properties below, with **no change** to any of the four properties in the statement. Identify the points with the eligible quotients in [the query question](early.md). Write `e` for the constant first column of `A_x`.

- For each nonzero fixed linear map `ℓ` to one bit, on **every** set of at most 57 distinct points the rows `ℓ A_x` are independent.
- For every such map and each of the 127 classes given by fixing the top seven bits, the rank of these rows across the class is 4095 if `ℓ(e)=0` and 4096 otherwise.
- On 57 uniform points without replacement, except with probability below `2^-50`, no relation on the list uses maps of span of dimension at most `d` on a support of size at least `t`, for **any** of the following pairs `(d,t)`. Use `(2,6),(3,10),(4,16),(6,25),(8,36),(10,50)`.

To see this, take the maps already constructed. Replace `A_x` by `Q_x A_x` using independent uniform invertible binary matrices `Q_x` fixing `e`. This preserves every stacked rank, even on individual lists. It preserves zeros of all column combinations and the constant first column. For fixed nonzero `ℓ` the induced functional `ℓ Q_x` is uniform on all nonzero functionals taking the same value at `e`. Indeed a basis starting with `e` can be chosen to put either kind of functional in a common form.

Fix `3≤s≤57` points. In any dependence on this support the coefficients on the 24 outputs of polynomial evaluations before the changes of basis vanish. This follows by varying `P` with `v=0` and using interpolation. Thus only maps killing `e` need be considered, and the space of possible relations on these points has dimension at most `40(s−2)` by independence of the 40 rows at any pair of points. For any specified list of nonzero functionals at these positions the probability of a relation is at most

`q_s=2^(40(s−2))/(2^63−1)^s`.

Independence here is across the random basis changes, with the original example fixed. Even when one functional is chosen in common on all positions, its transformed versions are independent on distinct points. The cost of any common-functional relation **anywhere in the domain** is at most

`(2^63−1) Σ_(s=3,…,57) binom(N,s) q_s < 2^-14`.

The smaller supports are excluded deterministically. On a list of 57 positions the expected cost of a relation in the last bullet for particular `d,t` is at most

`Σ_(s=t,…,57) binom(57,s) 2^(63d+ds) q_s`.

Choose `d` generators in the annihilator of `e` and write the functionals in their span. Overcounting is harmless. The sum over the six pairs is below `2^-54` by the [rational check](incidence.py). By Markov the chance of a choice of bases giving loss at least `2^-50` in this bullet is below `1/16`.

Finally fix a high class, `ℓ` and a nonzero input vector `f` other than the first unit vector. There are at most `2·4095` positions on which `A_x f` is zero or `e`, by applying the root count to `f` and to `f` plus the first unit vector. Elsewhere `Q_x A_x f` is uniform outside `{0,e}`. Its chance of being killed by `ℓ` is at most one half. Union over the classes, functionals and inputs gives a cost at most

`127·2^(64+4096) 2^(−(2^17−2·4095)) < 2^-14`.

The three exception probabilities sum to less than one. This proves simultaneous existence. Thus the [common projection bounds](fixed.md) on whole high classes and on supports are compatible with very poor coverage. We have **not** matched the stricter triangular property on every 4096-point cube for `ℓ(1)=1`, nor the degree and product identities of the novel polynomials.
