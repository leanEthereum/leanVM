# Reading the same bit at every query

**Partial result.** Let `ℓ:K→GF(2)` be any nonzero binary linear map. Write `v(x)` for the 4096 field entries of [the matrix](early.md) at a query and `R_ℓ(x)=ℓ(v(x))` for one binary row. Throughout this page `W_i` is normalized to one on basis vector `e_i`.

- Over all eligible points these rows span at least 3712 dimensions for **every** `ℓ`. If `ℓ(1)=1` the rank is 4096 even when fixing the bits of `x` at and above 16.
- Draw 57 eligible quotients without replacement. The chance of a relation `Σ_(j∈S) R_ℓ(x_j)=0` for some nonzero `ℓ` and some `|S|≥50` is less than `2^-10`. With `ℓ(1)=1` the same bound holds from size 30.
- This rules out the particular 40 fixed rows used in [the separate example](incidence.md). It leaves the question about different linear maps on different queries. Full binary rank needs the absence of **every** nontrivial relation `Σ_j R_(ℓ_j)(x_j)=0`.

## A triangular calculation

Use variables `b_i` for the bits of `x` from 4 through 27. The lower four have no effect. Write

`W_i(x)=b_i+Σ_(j>i)c_(i,j)b_j,    c_(i,j)=W_i(e_j)`.

This follows from additivity and normalization. A square-free product on a subset `S` of the first `k` factors, fixing all higher bits, has total degree at most `|S|` in the `k` free bits. Its coefficient on the Boolean monomial with index set `S` is one. Any other monomial of that degree has a strictly larger sum of indices, since at least one factor must move to a higher bit. Repeated variables reduce the degree. Boolean multilinear coefficients are unique, by successively taking the difference between evaluations at zero and one in each variable.

Take another factor `a` that is constant on this cube. If `ℓ(a)=1`, multiplying every product by `a` and applying `ℓ` preserves this triangular matrix with diagonal one. Hence the `2^k` rows are independent on these columns. Taking `k=12,a=1` proves the first assertion for `ℓ(1)=1`.

## Every nonzero bit

Fix bit 27 at one to stay inside the allowed range. Split the factors at bit 10. First use just the six high factors, varying the 17 bits from 10 through 26. For a set `S` of `t` factors the coefficient of a monomial on `t` bits `T` is the determinant of `(c_(i,j))_(i∈S,j∈T)`, taking entries zero below the diagonal and one on it. Indeed only the bijections preserve the degree, and all signs are equal in characteristic two.

For each `2≤t≤6`, for each nonempty binary combination of the products of size `t`, I checked that its degree `t` coefficients span `K`. The [program](prototype/src/fixed.rs) uses the verifier for the entries, expands each determinant along the first remaining row, walks all combinations in binary reflected Gray order and tests the resulting 64-bit columns by elimination. On h3 the minimum rank was 64 at each degree.

| Degree | Nonzero combinations | Coefficients per combination |
| ---: | ---: | ---: |
| 2 | 32767 | 136 |
| 3 | 1048575 | 680 |
| 4 | 32767 | 2380 |
| 5 | 63 | 6188 |
| 6 | 1 | 12376 |

The list of all degree-one coefficients of the six forms together also spans `K`. So for every nonzero `ℓ`, all 57 products of size at least two and at least one linear product are independent as binary functions after applying `ℓ`. Take the highest degree of a putative relation to see this.

Use those 58 high products with each of the 64 low products on bits 4 through 9. In a proposed relation take the largest number of low factors appearing and then the smallest sum of low indices at that size. Taking the coefficient of one such low monomial leaves exactly the combination of projected high products attached to it. Indeed the high products do not involve any low variable, and any change at the same low degree would strictly increase the index sum. Independence on the high variables proves rank at least `64·58=3712`. For the separate example the same row used at each point is supported on at most 192 columns for each of its first thirteen triples of output bits, regardless of the choice of coordinates on the output field. An invertible binary change of output coordinates simply changes which `ℓ` to test.

For instance take any history of at most 56 points, with row span `U` of dimension at most 3584. For any fixed `ℓ≠0` there are at least `2^14` eligible points with `R_ℓ(x)∉U`. Discard all products of total degree greater than nine from the independent list. At most `66+12+1=79` are lost. Thus a nonzero combination of the remaining columns annihilates `U`, but after applying `ℓ` gives a nonzero polynomial on the 23 free bits. A nonzero Boolean polynomial of degree at most nine is nonzero at least `2^(23−9)` times. Fix the bits outside a highest degree monomial arbitrarily and its coefficient survives. The points obtained for different `ℓ` need not be the same.

## A probability estimate

First sample independently with replacement from eligible quotients. For a uniform binary vector `f` of length 4096 put `Z_ℓ(f)=E_x (−1)^(f·R_ℓ(x))`. For support size `t` the probability of a zero sum on a specified support equals `E_f Z_ℓ(f)^t`, by character orthogonality and independence.

Starting with the empty product, inspect the highest `d` factors `W_(16−d),…,W_15` for `d=0,…,7`. Stop at the first `D` for which some product `a` among them has `ℓ(a)=1`. Stopping by seven follows from [the enumeration of all seven-factor spans](splits.md). Fixing the bits from `16−D` upwards fixes the stop and the choice of `a`, and leaves all `12−D` lower bits free and uniform. These cylinders partition the allowed domain. By the triangular calculation the rows within each are independent. For uniform `f` the signs on any one cylinder are therefore independent fair signs.

For even `t` the `t`-th moment of the average of `m` independent fair signs is at most `(t−1)!! m^(−t/2)`. Every surviving tuple admits a pairing of equal indices. The triangle inequality for the `L^t` norm, applied to the mixture over cylinders, gives

`E_f Z_ℓ(f)^t ≤ (t−1)!! (E_x 2^(D/2)/64)^t`.

This does not need independence across cylinders. For `ℓ(1)=1` take `D=0`. Odd supports are then impossible since the first column is one. There are `2^63` such maps.

## Counting the other maps

For `ℓ(1)=0` let `r_j` be the binary rank of the `j` linear forms `ℓ(W_15),…,ℓ(W_(16−j))` on the 24 bits. For `j=1,…,6`,

`Pr[D>j] ≤ min(1,(128/127)·2^(−r_j))`.

Indeed all these linear forms must vanish, and eligibility removes a fraction `1/128` from the domain. Take `Pr[D>0]=1` and `Pr[D>7]=0`. Replacing the intermediate tails by these upper bounds can only increase the expectation of `2^(D/2)`.

The [rational check](fixed.py) counts the maps by an upper bound for each rank sequence. Add the linear forms in the stated order. Either a form is a new pivot or it is a binary sum of an earlier subset of pivots. In the second case the corresponding sum of the field-valued forms, including the new one, must have every bit coefficient killed by `ℓ`. Put all such coefficients and the field unit in a list of binary rank `b`. At most `2^(64−b)−1` nonzero maps satisfy this path. We ignore the restrictions that pivot steps increase rank. Use each path's bound on the number of maps with its indicated **actual** ranks. Each possible map has such a path.

Sum the even moment bounds over maps. For odd `t` use the geometric mean of the two neighboring even sums by Cauchy-Schwarz over `f,ℓ`. Multiply by `binom(57,t)` and add over the claimed sizes. Finally divide by `1−binom(57,2)/16646144` to allow for distinctness. The integer checks bound the resulting probabilities as follows.

| Maps | Minimum support | Upper bound |
| --- | ---: | ---: |
| `ℓ(1)=1` | 28 | `2^-3` |
| `ℓ(1)=1` | 30 | `2^-10` |
| `ℓ(1)=1` | 38 | `2^-40` |
| All nonzero `ℓ` | 48 | `2^-4` |
| All nonzero `ℓ` | 50 | `2^-10` |
| All nonzero `ℓ` | 56 | `2^-33` |

The fixed-map rank and the probability estimate use different parts of the calculation. Neither lets us choose a different `ℓ` at every point when asking for rank 3648.

## Varying the projection with the top seven bits

Here is a further result for review. Fix `h=x >> 21` at any of its 127 allowed values. In this part the query varies over the `2^17` quotients in this class. For **each** nonzero `ℓ` the rows `R_ℓ(x)` in the class span at least 3648 dimensions. Therefore the same statement in each class holds if a different `ℓ_h` is chosen for each high value, even with knowledge of the history. It still concerns whole classes, with the map fixed inside a class.

Use the six factors `10,…,15` again. The free coordinates on these factors now number eleven, bits 10 through 20. For `t=1,…,6` use `C_t` for the matrix of highest degree coefficients, with `binom(6,t)` rows and `binom(11,t)` columns. The entries are determinants as above, independent of `h`. Write `r_t` for the binary rank after applying `ℓ` entry by entry. Select `r_t` independent projected products at each degree. The same triangular argument gives at least `64 Σ r_t` rows in rank. For `t=4,5,6` all combinations pass the coefficient test, giving 22 in total. For the lower degrees put `a=r_1, b=r_2, c=r_3`. We need `a+b+c≥35`.

The [short check](prototype/src/fixed.rs) enumerates the following cases. In each case a list of elements of `K` must be killed by `ℓ`. Eliminate on their binary coordinates, take a basis of the nullspace by back substitution on the free bits, and enumerate all its nonzero vectors. For each such vector compute `a,b,c`. A vector can occur more than once. The condition in the first sentence of each case is only used to cover all possibilities.

1. If `c<20`, a nonzero binary combination of rows of `C_3` is killed. Use all entries of that combination as the list. Try every combination.
2. Suppose `c=20` and `a≤2`. Failure requires `15−b>a`. The projected columns at degree one span a space `S⊆GF(2)^6` of dimension `a`. Try zero, all 63 lines and all 651 planes. Each plane is specified once by its two smallest nonzero binary integers `i<j` with `i xor j > j`. For each binary functional killing `S` put all entries of its combination of `C_1` in the list. The kernel on the rows of `C_2` has dimension greater than `a`. Thus it has a nonzero vector among the first `15−a` coordinate directions taken together, by projection onto the other `a` coordinates. Try every such vector, adding the entries of its combination of `C_2`.
3. Suppose `c=20` and `a≥3`. Failure needs `15−b≥4`. Intersect the kernel at degree two with the span of its first thirteen coordinates. The intersection contains a plane. Try every plane as above using both row combinations of `C_2`. The first integer is below 4096 since one of the three nonzero vectors has top bit zero.

The h3 run of `--short-projection` gave the following counts.

| Case | Lists | Nonzero nullspace | Forms checked with repetitions |
| --- | ---: | ---: | ---: |
| Cubics | 1048575 | 1 | 255 |
| Linear rank at most two | 6397237 | 9270 | 636386 |
| Two quadratic combinations | 11180715 | 19 | 307 |

There were nine distinct forms with `a+b+c<35`. For those forms take the seven factors 9 through 15 and twelve free bits 9 through 20. Use the same coefficient matrices at degrees one through seven. The least sum of the seven projected ranks was 120, so the five remaining bits give rank at least `32·120=3840` in these cases. This completes the finite check. It does not require the constant term to contribute any rank.

In particular for any previous span `U` of dimension at most 3584 and any such choice of `ℓ_h`, in **each** class some rows escape `U`. There are at least 256 such points per class. Indeed after discarding total degrees above ten, at most thirteen columns are lost and there are at least 51 independent binary combinations vanishing on `U` in the selected family. On the 17 free bits each nonzero combination is one at least `2^7` times. For a space of exactly 51 such combinations, each point used is counted by `2^50` combinations. Hence their union has size at least `ceil((2^51−1)2^7/2^50)=256`. Escaping `U` for the one selected functional is weaker than independence of a full block.
