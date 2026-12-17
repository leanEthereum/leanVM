# Joint simulation of the 47 coefficients and terminal triples

**Partial paper theorem.** Use `2^22` calls, in packs of sixteen as in Annex C. Up to 256 packs can be arbitrary fixed data. In all other packs take independent uniform calls. In the independent native tape experiment the marginal consisting of the tape, all twelve 47-coefficient messages and all twelve terminal triples admits a public simulator within `2^-134`. It need not know the data in the fixed packs.

There are 600 field entries here. They are not independent. The simulator below keeps their linear relations exactly. This is a theorem about the algebraic messages of the reduction on a large batch. The assumed array uniformity is just that of a permutation of a uniform state. It allows arbitrary dependence between the different arrays obtained from one input. The estimates concern the public packing and sumcheck expressions on formal arrays. They require no estimate for the action of the concrete permutation on a test.

The earlier [triples result](triples.md) needs many fewer calls. This extension does **not** include the terminal table columns, the separate scalar for the committed middle state, the sumcheck polynomials, the final opening or the rest of the proof. A bigger layout would need its own proof for the bus and commitment. The result does not give a cost estimate for a complete scheme.

## Group messages by their common pack point

Number the twelve verifier layers 0 through 11. Write `G_a` for the product polynomial of layer `a`, and `T_a` for its terminal triple. Use thirteen groups.

| Group | Entries | Pack point |
| --- | --- | --- |
| 0 | `G_0` | The table point above its low four bits |
| `a = 1,…,11` | `G_a, T_(a-1)` | The pack point from the preceding sumcheck |
| 12 | `T_11` | The last sumcheck's pack point |

In each group the contributions of the two segments are weighted by `1+u,u`. In group 0 this is the first segment draw. In every other group it is the segment coordinate of the sumcheck producing the group's pack point. These thirteen points, including their segment coordinates, are independent on the tape. The remaining public parameters in the following per-pack maps use no pack coordinate. In group 0 the low four table coordinates are separate from the pack coordinates.

For one segment let `B` be the formal rectangular array of 1600 positions by 16 calls entering the pack products, with one bit per cell. Write `d_i` for the embedding polynomial of basis vector `i`, `d = sum_i d_i`, `S_j = sum_i d_i B_(j,i)` and

`P_j(B) = d S_j + (d + S_(j+1)) S_(j+2)`.

Here and below shifts of positions run within the same five lanes at the same slice, exactly the `along` indexing of the public verifier. Use the projection `Π` of Annex C. In groups 1 through 11 denote by `v^k_j` the three arrays obtained by taking the preceding local equality weights shifted to give the `k`-th terminal entry, and applying the verifier's linear transpose, separately for `k=0,1,2`. Use the preceding packing point's instance weights `μ_i` and the preceding combiner `β`. The nonconstant part of the contribution of one segment is the following vector `F(B)`, all operations linear in the polynomials `P_j`.

- The polynomial part is `sum_j w_j P_j`. In group 0 the `w_j` are the verifier's `output_weights`. In the intermediate groups `w_j = v^0_j + β v^1_j + β² v^2_j`.
- The triple part in the intermediate groups has entries `sum_j v^k_j sum_i μ_i Π_i(P_j)`.

Indeed, applying `Π` to the pack product gives the required bits before the public round constant. Moving the shift and the linear map onto the weights gives the three preceding terminal evaluations. This is the same linear identity used in `verify_layer`, used separately for the three entries before batching. Add the public contribution of the round constant for each segment. In group 12 there is just the triple, linear in the array as in [the triples calculation](triples.md). For every group the nonconstant map is the same for the two segments. Only the known additive terms can differ.

Let `H` be the span over `E` of the coefficient vectors of this map in the distinct nonconstant square-free monomials in the formal bits. This is also the span of the differences of its values. Evaluate at zero, at unit vectors and at pairs of unit vectors to isolate the coefficients, since the degree is at most two. The dimensions of the spaces `H` in order are at most `47,49,…,49,3`. For an intermediate group the dimension bound follows from the one relation with the triple combination `T_0 + β T_1 + β² T_2` given by projecting the polynomial part against `μ`. The subscripts in this last expression index the three entries of **one** triple. The span prescription also handles any additional relations.

The simulator computes these spaces by linear algebra on the public expressions. In each group sum the known constants with the stated weights and add a uniform element of that group's `H`, independently between groups. Every real contribution, even from a fixed pack, belongs to this affine space after adding the appropriate constant. We show that the uniform variables model the **joint** law.

## A single group on formal independent bits

Discard the local exceptional points in [the triples calculation](triples.md), using 42 independent slice weights instead of 32. The first 42 of the 64 equality weights are independent over the binary field except with probability at most `6·2^42/q`, by the same Boolean specialization on six variables. The lane minor has the same bound `15/q` as before. Require the output weight for lane 5 to be nonzero, which fails with probability at most `7/q` since it is one entry of an equality table. Only this full lane contributes there, since the windows use the first twenty bytes.

Consider any linear functional `l` on a group's `H`, nonzero there. Extend it to the ambient vector space. For a group with a polynomial part, `l F(B) = sum_j L_j(P_j(B))` for linear forms `L_j` on the coefficients. Some pair `i,r` gives a vector

`c_j = L_j(d_i d_r)`

not identically zero. Otherwise all the quadratic coefficients and also the linear ones vanish, since `d = sum_i d_i`. The coefficient at position `j` is on the two distinct bits `B_(j+1,i), B_(j+2,r)`. That unordered pair cannot come from another position, because the five cyclic forward edges are distinct.

The entries of `c` have binary span of dimension at least 42. In group 0 the vector is a nonzero multiple of `w`. Its chosen lane alone gives the 64 binary basis weights of a full word, up to a common scale. In the intermediate groups it is a nonzero combination of the three arrays `v^k`. The verifier's transpose is an invertible binary change of coordinates, so it preserves the binary span of all the entries. This uses only invertibility, which is necessary for a bijective step factoring through that linear map. Before this change the vector is a lane vector times the slice vector. The lane minor makes the lane vector nonzero for every nonzero combination. One nonzero lane suffices.

For clarity, the next bound is a general fact about a vector of quadratic measurements on formal independent bits. Suppose 42 distinct quadratic monomials have independent field coefficients, and the polynomial splits over disjoint groups of bits, at most five of the selected monomials in each group. For independent uniform arrays `B,B'` the collision probability of the field measurement is at most `2^-16`. To see this, use the character identity for collision probability, the average over additive characters of their squared means. In each group where the character detects any selected coefficient, holding all but the corresponding two bits fixed leaves the binary polynomial `xy+a x+b y+c`. Its signed average has magnitude `1/2` by summing first over `x`. The squared mean for that group is at most `1/4`. The group means multiply. A uniform character gives independent fair bits on the 42 independent coefficients. A group containing `k` of them therefore costs at most

`f(k) = (1+3·2^(-k))/4`.

The product is largest when the groups are as full as possible. The ratio `f(k+1)/f(k)` increases with `k`, so moving a unit from a smaller positive group to a larger one of size below five cannot decrease it. Thus the product is at most `f(5)^8 f(2) < 2^-16`. For our measurement the disjoint groups are sets of five positions at a common slice, each with its full pack. This proves the collision bound. In group 12 the bound `2^-42` follows directly from linearity.

## Keep the segment dependence

For a whole dummy pack `X` the two arrays `B(X),C(X)` individually have independent uniform bits. This is because a uniform input goes through bijections and the sixteen inputs are independent. No independence between `B` and `C` is used. The variable contribution is

`W_u(X) = (1+u) F(B(X)) + u F(C(X))`.

For a space of dimension `h ≤ 49` use 63 independent pairs of packs. Form the matrix of differences of `W_u` in a basis of `H`. At `u=0` a failure to span is witnessed by a set of 48 rows whose span is proper and contains all the rest. The collision estimate, applied to any nonzero functional on `H` killing those 48 rows, bounds the probability by `binom(63,48) 2^(-16·15) < 1/q`. A nonzero full rank minor at zero has degree at most 49 in `u`. The average chance of failure over the pairs and `u` is at most `50/q`. A zero dimensional space needs no check.

If any nonzero functional has collision probability over `3/5` for a fixed `u`, then all 63 rows fall in its kernel with probability greater than `(3/5)^63`. Thus the exceptional segment draws have probability at most `50 (5/3)^63 / q` per group. This bound is uniform over the choice of the functional **after** the tape.

## Public weight calculation on packs

There are `n = 2^18` packs and thirteen labels. Use the [public weight calculation](weights.md) with a single low coefficient one, eighteen coordinates, and the weighted average `F_j = mean_a 2^(-v w_j(a))`. Set `α ≤ 1-log₂(1+2^(-v))`. At a starting size `m=2^j` the expectation is at most `4·2^(-min(αm,187s))`, using `18/(q-1) < 2^-187`. The same induction with `b = floor(min(αm,187s)) - 158` gives

`w_18(a) ≥ ((n/m) b - 192s)/v`

except with probability at most `10·2^-156` per support. These choices suffice.

| Support size `s` | `m` | `v` | `α` |
| --- | ---: | ---: | ---: |
| 1 | 512 | 1 | 0.414 |
| 2 to 8 | 2048 | 1 | 0.414 |
| 9 to 13 | 8192 | 1/2 | 0.228 |

The last bound on `α` follows by raising `2/(1+1/√2)` to the power 250 and comparing with `2^57`. Substitution, subtracting up to 256 positions for the fixed packs, gives weight at least `8470s` for `s ≤ 12` and `8000s` for every `s ≤ 13`. This event holds simultaneously except with probability below `2^-139`. Excluding zero and one and coupling the ratios to uniform nonzero elements costs at most `2^12/(q-1)`.

## Joint comparison

The argument at the end of [the weight estimate](weights.md) applies to the thirteen spaces, taking one functional on each. For character support `1 ≤ s ≤ 12` the squared mean is at most `exp(-2·8470·(2/5)s)`. The difference vector cannot introduce a new label. There are at most `2^13 2^(192·49s)` such characters per size. For `s=13` use `exp(-2·8000·(2/5)·13)` and at most `2^(192·589)` characters, since `47+11·49+3=589`. The sum is below `2^-330`. Thus the conditional statistical distance on good tapes is below `2^-165`. Adding the bad tapes, including `13·50 (5/3)^63/q` for the segment test and the local failures, gives the stated `2^-134` bound.

The proof used that these particular messages are sums over independent **packs**. Once a sumcheck multiplies two folded arrays there are products from different packs. The last step cannot simply be applied to a vector enlarged by those messages.
