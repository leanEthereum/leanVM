# A joint bound for the normalized pack endpoints

**Partial theorem on paper.** Take `2^22` calls in packs of sixteen. The first 256 packs may be fixed arbitrarily. All remaining calls are independent uniform inputs. On an independent native challenge tape the joint law of that tape and the two cofactor endpoints in all eighteen pack rounds of each of the twelve layers is within `2^-130` of the tape and 432 independent uniform elements of `E`.

This is a separate marginal. It includes the first endpoints whose weighted sum is an evaluation of the product polynomial. It does not simultaneously supply those polynomials, the two **segment** endpoints per layer or the position data. See [the reconstruction](endpoints.md) for the distinction between endpoints and polynomials. The theorem is for a large batch only. The integer checks for the bounds below are in [packs.py](packs.py). The proof concerns the reduction on formal arrays. It does not use any estimate for a correlation of the underlying permutations.

## One cut and the highest bit in a character

Use `q=2^192`. A label `t` here is one of the twelve verifier layers. Let `U_t(X),V_t(X)` be the two 1600-bit arrays entering that layer's pack products at a single call. Each separately is uniform for a uniform input since it is a bijective image. Dependence within a call is allowed. All variables relating to different calls are independent except in the fixed packs. Write `S_t=(U_t,V_t)`, and use `ΔS_t` for the sum of two independent copies. It has uniform marginals too.

Number the pack bits from zero. For a character of the field entries in the theorem, let `k` be the **highest** bit whose endpoint pair is tested in any layer. Assume first that `k≥1`. Write `b` for the value of bit `k`, and suppose that exactly `s≥1` labels have a nonzero coefficient at this endpoint. In this part of the calculation use just the packs with bit `k` equal to `b`. They are partitioned into `g=2^(17-k)` blocks by their remaining higher bits. Each block has `2^k` packs. The endpoints of all rounds up to and including `k` are sums over these blocks and the two values of `b`. No earlier round has a product joining two such blocks.

In one block split the calls on bit `k-1`. This gives two sides with `n=2^(k+3)` calls each. All lower rounds have no interaction across this cut. The endpoint at `k` uses the arrays folded over the first `k` pack bits. Its cross term between the two sides is bilinear. In the notation of [the product calculation](products.md), let `w_j` be the layer's public position weights and define

`B_t(x,y)=sum_j w_j (x_(j+1)y_(j+2)+y_(j+1)x_(j+2))`,

using the public five-position indexing. Let `u_t` be the segment coordinate weighting this product message, and put

`M_t((x,x'),(y,y'))=(1+u_t) B_t(x,y)+u_t B_t(x',y')`.

The weight vector `w` is independent of `u_t`. In particular this `u_t` is **not** the new segment coordinate drawn after the pack rounds of this layer.

For each label and on each side form a weighted sum of independent differences, denoted by `A_t` and `D_t` on the two sides. The coefficient of a call is its in-pack weight `μ_i` at the layer's packing point times the equality weight of its first `k-1` pack bits at the new challenges of this layer. Use zero difference at fixed calls. Define

`F(c)=E ψ(sum_t c_t M_t(A_t,D_t))`,

with `ψ` the sign given by absolute trace. For one pack block, the fourth power of the character mean in absolute value is at most `F(c)`. Indeed apply the four-corner inequality from [the joint calculation](joint.md) to the two sides. The within-side terms vanish. The remaining expression is the displayed polar form of the quadratic part, with the factors of the bit `k-1` challenge on opposite sides multiplied together. This gives `0 ≤ F(c) ≤ 1`, also directly by averaging one set of differences first.

Here `c_t` is the tested coefficient times the equality weight on the higher bits at the **old** point, times the product of the two opposite challenge factors just described. Absorb any common nonzero scales into the arbitrary tested coefficients. The old pack point is the table point above its low four coordinates at the first layer, then the preceding layer's new pack point. Its coordinates strictly above `k` are independent of every parameter in `F` for every active label. In particular any overlap between successive layers' pack points uses disjoint coordinate ranges in these two roles. Require every ratio or solved weight used here to be defined and nonzero. The exceptional cases of zero or one cost less than `2^14/(q-1)` including coupling all ratios to independent uniform nonzero field elements.

In the coupling keep the native coordinates for every use in a polynomial zero test. Couple one copy of the ratio of each to a fresh nonzero field element for the estimates that need such ratios. At fixed `k` the higher coordinates used in the recurrence and the low native coordinates in its starting estimate are disjoint. Charge all coupling mismatches once. No polynomial estimate conditions native coordinates on a successful coupling.

All bounds on `F` below allow arbitrary signed functions on the two sides before the four-corner calculation. This is why the lower endpoint characters do not enter those bounds.

## Many blocks, for small values of k

For `1 ≤ k ≤ 7` and also `k=8,s≥2` use the variation of `c_t` across blocks. The law defining `F` is the same on every block free of fixed packs. Temporarily use that law for every block.

Average `F(c)` over all coefficients nonzero on the active labels. Allow zeros in those labels first. This gives the probability that every `M_t(A_t,D_t)` is zero as a field element. Going back to the required coefficient law costs a factor less than two, since `F` is nonnegative.

Here is a bound on the latter probability averaged over the parameters in `F`. Fix the position weights on their good events. In each layer they have binary span at least 42 as shown in [the product calculation](products.md). For fixed arrays of differences the expression is a polynomial in the fresh packing draw, the first `k-1` new pack coordinates and the old segment draw. Its degree is at most `92+2(k-1)+1 < 128`. The sets of these variables are independent between labels. Each term of degree up to 46 in the packing point is evaluated at a nonconstant quadratic in the packing draw.

To see when a polynomial is nonzero, specialize the segment coordinate to zero and the new pack coordinates to a Boolean vertex. This selects a pair of packs from opposite sides. Before substituting the quadratic, the resulting formal polynomial in the packing point has degree at most 46. Its projection by `Π` gives, for each of the sixteen matched slots, the value of `B_t` on the two independent binary arrays of differences there. This is just `Π(d_i d_j)=0` for `i≠j` and `Π(d_i²)` equal to unit vector `i`. For each such value the zero probability is at most `2^-16` by the two-array rank calculation in [the joint proof](joint.md). They are independent across slots and across the `2^(k-1)` choices of vertex. A nonzero polynomial remains nonzero under substitution of a nonconstant quadratic. Thus the probability of an identically zero polynomial for any active label is at most `s·2^(-256·2^(k-1))`. Dependence across labels does not enter this union bound.

Otherwise the polynomial zero bound, separately in the different sets of draws, gives at most `2^(-185s)`. Put `d=min(185s,256·2^(k-1)-4)`. The expected mean over nonzero coefficients of `F` is at most `2^(2-d)`. More precisely it is bounded by `(q/(q-1))^s (2^(-185s)+s·2^(-256·2^(k-1)))`. The bound `2^(2-d)` therefore still holds after replacing `F` by `(F+2^-d)/(1+2^-d)`.

Use the squaring recurrence of [the weight calculation](weights.md) on the **product of these modified factors over the higher bits**. Initially take their mean over the stated support, then at each new bit double the number of factors with fresh common coordinate multipliers. The conditional expectation of the new mean is the square of the old mean. Start with `b₀ = d-2-c`, using `c=150` for `s=1` and `c=160` otherwise. Except at cost `2^-c` per check the final mean is at most `2^(-g b₀)`. Hence every single coefficient vector has product at most `2^(192s-g b₀)`. Undoing the normalization costs a factor less than two overall. Omitting up to `l=max(1,2^(7-k))` whole blocks containing the fixed packs costs at most `2^(dl)`, since every unnormalized factor is at least `2^-d`. All remaining factors dominate the true means to the fourth power.

Consequently the squared absolute character mean on this part is at most `2^-G` with

`G = floor((g b₀ - 192s - d l - 1)/2)`.

We will also use this argument when one bit strictly above `k` is fixed. The number `g` is then halved, with the same allowance `l`. The recurrence just omits the fixed coordinate. Its contribution is another nonzero scale.

## The weights within a side

For `8 ≤ k ≤ 17` we use a second estimate. At `k=8` it is needed only for one label. Use the [weight estimate](weights.md) on the `n` low positions, including the sixteen binary independent weights `μ_i`. The estimate below is for complete sides. The next two sections handle the fixed calls.

| `k` | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Weight `w` | 60 | 200 | 548 | 1316 | 2880 | 6240 | 26016 | 52032 | 118144 | 236288 |

For each nonzero coefficient vector at least `w` positions have nonzero binary trace. Use the starting calculations of `distance` in [packs.py](packs.py), taking the maximum certified bound for each support size **before** the draw. A starting size `2^j` with independent low list of length `2^a` uses `j-a` ratios. One can replace 187 in the exponent of the polynomial zero estimate by `192 - bit_length(j-a)`. The charge subtracted in the starting exponent is 147 for one label, 158 for more. The check cost per step is at most `2^(-charge+2)`. Only the best preselected starting test for that size and support is needed.

For `k ≥ 14` the one-label case uses an improvement. Three additional ratio bits give a low list of length 128, independent over the binary field except with probability `(2^128-1)·3/(q-1)` by the nonempty subset calculation. Try three **disjoint** triples. Conditional on the sixteen in-pack weights their failures are independent. The probability all three fail is below `2^-185`. For each possible good triple, divide the remaining bits into two disjoint sets of equal size, leaving out one unused bit if necessary. A test of the 128 low positions times one such set controls the fraction of nonzero trace positions on the full cube. For any fixed values of the other bits the only change is nonzero scaling. Conditional on the common low list, the two tests have independent random coordinates. Hence to fail the full bound **both** estimates would have to fail. Use starting charge 77 for these tests on `2^floor((log₂(n)+7)/2)` positions. Count all three possible choices of the common triple. No chosen low list depends on a dummy input.

### From a weight to a bilinear character bound

Let `p_t(v)=Pr[v·ΔS_t=0]` for a vector on the two formal arrays. Conditional on `A`, the average over `D` in `F` is a product of squared real character means, one per position. If all active labels satisfy `p_t(c_t M_t(A_t,·)) ≤ y`, the squared means sum to at most `n-2w(1-y)`. Indeed for a single fresh `ΔS` the vector of scalar tests has a nonzero entry with probability at least `1-y`, and then its weight is at least `w`. Arithmetic mean versus geometric mean gives an upper bound

`J(y) = (1-2w(1-y)/n)^n`.

The same rule bounds the mean over `A_t` of a fixed linear test built from a single label when its corresponding collision probability is at most `x`, giving `J(x)`. If one side is incomplete, replace `w` by its value after subtracting the number of missing positions and put factors one at all missing positions. We keep the original `n` in the formula.

It remains to bound the chance over `A_t` that the functional `M_t(A_t,·)` has collision probability larger than `y`. Its nonzero scale `c_t` is immaterial. The next two estimates address that question without any union over the possible coefficients.

We use one further local test. All 1600 public weights `w_j` in each layer are nonzero except at cost below `2^20/q`. For the first layer specialize the equality table on words to the full word containing the bit. The resulting weight is a nonzero basis element. For a later layer specialize the combiner to zero and the local point to a vertex selecting a nonzero entry in the corresponding column of the invertible binary transpose. Each degree is at most 13. Thus `B_t` has rank at least 1280 over `E`. On each disjoint set of five positions the minor on four consecutive positions is a path matrix. Its determinant is the square of the product of the two alternating edge weights. This calculation concerns only the public bilinear form.

## A test with short lists

For `8 ≤ k ≤ 13` use these parameters.

| `k` | `x` | `y` | `h` |
| --- | ---: | ---: | ---: |
| 8 | 0.168 | 0.244 | 8 |
| 9 | 0.260 | 0.296 | 10 |
| 10 | 0.368 | 0.380 | 13 |
| 11 | 0.488 | 0.496 | 18 |
| 12 | 0.600 | 0.600 | 25 |
| 13 | 0.700 | 0.704 | 36 |

Here `(xy)^h > 2^-37`. For one label take two independent lists `X_i,Y_j` each of `h` independent differences `ΔS_t`. Form the matrix with entries `M_t(X_i,Y_j)`. First consider the specialization `u_t=0`. The first components are independent uniform binary vectors of length 1600. A linear map over `E` of rank `r` on such a vector hits zero with probability at most `2^-r`, by fixing all but `r` pivot bits. The same applies to any prescribed image and to a quotient of the target using its new rank.

With probability of failure below `2^(h-1280)` the `h` left rows after applying `B_t` are independent over `E`. At step `i` the quotient by the previous rows has rank at least `1280-(i-1)`. Condition on success. Now grow the column space of the sampled matrix. A column failing to enlarge it when the current dimension is `r` has probability at most `2^(-(h-r))`. If the first eight failures occur at positions `j_1 < … < j_8` numbered from one, their probability is at most `prod_i 2^(-(h-j_i+i))`. Put `a_i=h-8+i-j_i`. These nonnegative integers are weakly decreasing. Summing the bounds, even without the upper bound on `a_1`, gives at most

`2^-64 prod_(i=1)^8 (1-2^-i)^(-1) < 4·2^-64`.

This uses the independent gaps `a_i-a_(i+1)` with `a_9=0`. The first two denominator factors give `3/8` and the remaining ones give at least `1-1/4`.

For each sample having rank at least `h-7` at zero, one witnessing minor has degree at most 36 in `u_t`. Outside a set of segment draws of probability at most `36·2^40/q` the fraction of samples losing this rank is at most `2^-40` by Markov's inequality. Thus on a good draw the total sample failure probability is at most `2^-39 < (xy)^h/4`. The lists are a device for the proof only.

Call a right list good if the fraction of left lists failing the rank test is at most `x^h/2`. The chance of a bad right list is at most `y^h/2`. For any `A_t` with `p_t(M_t(A_t,·)) > y`, a fresh right list is good and has every `M_t(A_t,Y_i)=0` with probability at least `y^h/2`.

Conversely fix any good right list. The probability over `A_t` of all these equalities is the mean over uniform `z` in `E^h` of the character mean of the linear test `v=M_t(·,sum_i z_i Y_i)`. When `p_t(v) ≤ x` this is at most `J(x)`. For any other `z` the probability over the left list that the matrix kills `z` and has rank at least `h-7` is at least `x^h/2`. On a matrix of that rank a uniform `z` is killed with probability at most `q^(-(h-7))`. Counting the pairs in both orders bounds the fraction of the other `z` by `2 x^(-h) q^(-(h-7))`.

Average over right lists. For each label this bounds the probability over `A_t` of the event with threshold `y` by `2 y^(-h) (J(x)+2 x^(-h) q^(-(h-7)))`. Taking the union over at most twelve labels gives

`F(c) ≤ J(y) + 24 y^(-h) (J(x)+2 x^(-h) q^(-(h-7)))`.

The calculation `sample(k)` rounds the saving in the squared character mean down, taking half the exponent because the four-corner bound concerns the fourth power. Ignore the entire block that might contain fixed calls. For `g` blocks use `G=(g-1) sample(k)`.

## A cover by binary subspaces

For `14 ≤ k ≤ 17` use the law of `ΔS_t` on the binary space of dimension 3200. Partition most of this measure into pieces, each carried by a binary subspace `H`. Begin with the full measure. While the remaining mass exceeds `1/50`, start in the whole space with that remaining measure. Restrict to a subspace of codimension at least 44 in the current space whenever it contains at least `37/50` of the current conditional measure. Repeat until no such restriction exists. Remove from the remaining measure the piece in the final subspace and start the next piece.

After `d` restrictions in a piece the mass is greater than `(1/50)(37/50)^d`, while the dimension is at most `3200-44d`. The mass on a dimension `m` subspace is at most `2^(m-1600)` by uniformity of the first projection. The two inequalities conflict at `d=37`. Every removed piece therefore has mass above `2^-21.5`. There are fewer than `2^21.5` pieces. Each carrying space projects to at least 1579 binary dimensions on the first component, by the same uniformity. The pieces have disjoint measure even if their carrying spaces intersect.

If `p_t(v)>19/25`, some carrying space has binary image dimension at most 43 under `v`. Otherwise each piece has at most a `37/50` fraction inside the kernel, and at most `1/50` additional mass is left. This cover is fixed independently of the segment draw.

For every pair of carrying spaces the matrix of `M_t` on their binary bases has rank at least `1280-2·21=1238` over `E` at `u_t=0`. Binary ranks of projections agree with their ranks after scalar extension, and restricting either side loses at most its codimension. By a minor for each pair, the same bound holds at the actual draw except at cost at most `2^43·1238/q` per label.

Any binary image of dimension at most 43 lies in a binary subspace `B` of dimension 43 in `E`. There are at most `4·2^(43·149) = 2^6409` such spaces. Count ordered bases and use `prod_(i=1)^43 (1-2^-i) > 1/4`. Thus there are at most `2^6431` choices of `H,B`. To bound the chance that `p_t(M_t(A_t,·))>19/25` we may sum the probabilities of `M_t(A_t,H) ⊆ B` over all these choices.

Fix such a pair, and a binary basis `y_1,…,y_d` of `H`. By character orthogonality the desired probability is the mean of the linear character of `A_t` with test `v=M_t(·,sum_i z_i y_i)`, with the `z_i` independent uniform in the trace orthogonal complement of `B`, of binary dimension 149. When `p_t(v) ≤ 19/25` the character mean is at most `J(19/25)`. Otherwise some pair `H',B'` satisfies `M_t(H',sum_i z_i y_i) ⊆ B'`. For this fixed second pair use 1238 pivot columns and rows in the matrix on the two bases. Fix all other `z_i`. The map from the pivot coefficients to those rows is injective. There are `2^(149·1238)` equally probable inputs and at most `2^(43·1238)` allowed outputs. Hence this event costs at most `2^(-106·1238)`.

Summing twice and then over the labels gives, with `J=J(19/25)`,

`F(c) ≤ J + 12·2^6431 (J + 2^(6431-106·1238))`.

The calculation `cover(k,w)` bounds the saving in the squared character mean with this formula. All fixed calls are in at most one block. On its incomplete side subtract 4096 from the weight, using that smaller bound on both sides. Put `G=(g-1) cover(k,w) + cover(k,w-4096)`.

## Summing characters

Write `G(k,e,s)` for the saving above with `g=2^(17-k-e)`. Here `e=0` for the full cube and `e=1` for one more fixed bit strictly above `k`. For a nonempty test on one side `b` of bit `k`, the saving after summing its possible coefficients is at least

`S(k,e) = min_(s=1,…,12) (G(k,e,s)-192s-ceil(log₂ binom(12,s))) - 4`.

This is uniform over all lower coefficients. The four bits allow the twelve support sizes. All these savings are positive in their stated ranges.

For a highest bit `k≥1` with both sides active, the two parts use disjoint sets of inputs. A bound on the sum of squared character means is `2^(4608k-2S(k,0))`, counting the `24k` field coefficients at all lower bits. If only one side is active, apply its bound uniformly in the lower coefficients. On the other side we sum the squared means of the lower tests. Those are the same tests on a cube with one higher bit fixed. Equality factors from that bit can only rescale each coefficient by a nonzero element. A bound on this latter sum is `2^B` for

`B = max(4609, max_(1≤j<k) (4608j-S(j,1)+2)) + 5`.

Indeed the trivial test and tests using only bit zero cost at most `2^4609`. At any other highest bit `j` count all lower coefficients and apply the saving on each active side. There are at most three choices of sides and fewer than 32 choices of highest bit including the base case. The sum for one active side at `k` is thus bounded by `2^(B-S(k,0))`, with two choices of that side.

The integer calculations check `2S(k,0)-4608k>650` and `S(k,0)-B>650` for every `k`. For a logarithm they use `1/ln(2)>36/25` and the first 64 terms of the power series for `-ln(1-z)` on `0 ≤ z < 1`. For the first inequality, `exp(25/36)>2` follows already by keeping terms up to degree four.

It remains to sum tests on bit zero alone. Use the second half of packs and the parity cut in [the first endpoint calculation](endpoints.md). On either parity every nonzero scalar for a layer tests the evaluation at the packing point. Its matrix is the complete graph times a nonzero scale. A single nontrivial cut hits every such label at once. The saving in the squared mean is at least 3900 per nonzero coefficient. The other half contributes magnitude at most one. Including both parities the sum for nonzero tests is at most `(1+2^(192-3900))^24-1 < 2^-3600`.

Together these bounds give a nontrivial squared Fourier sum below `2^-640`. On a good tape the distance is below `2^-320` by [the character estimate](estimates.md).

## Exceptional tapes

The list `charges` in [the integer checks](packs.py) bounds the following probabilities in order.

1. The nonzero scales, coupling of ratios, nonzero position weights and local tests for the 42 independent weights.
2. For the small values of `k`, at most eight choices of `k`, eighteen restrictions including the full cube, and eighteen checks for each support. A fixed higher bit has two values but both bounds use the same ratios, up to nonzero scaling.
3. For the other values, at most ten choices and eighteen weight checks per support.
4. For the four largest values, the three trials of the low list and the two independent tests for each possible choice.
5. The list rank test for six sizes in twelve layers.
6. The rank test on all pairs of carrying spaces, once per layer.
7. The parity weights and two-slot bound for bit zero.

The sum of these charges and the distance on good tapes is below `2^-130`. This integrates over the independent tape. No test here conditions the guest or calls for finding a good tape. In particular the covering spaces need never be computed. To check the numerical inequalities run `python3 -I doc/zk/recursion/packs.py`.
