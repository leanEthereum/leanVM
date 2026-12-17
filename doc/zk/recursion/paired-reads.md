# Swapping two counts on the memory bus

**Local calculation for review.** The [layout problem](larger-layout.md) needs masks in several blocks of the permutation table. Dummy calls may carry many correlated outputs. One can vary the access counts without changing any input, output or round of a dummy call. The following device also fixes every count product from size four up. The remaining challenges are the weighted sums of products and the extra accesses.

## Two adjacent calls

Use two fresh cells at addresses `a,b` holding the same value. Use them in the same memory column of two adjacent dummy `KECCAK` rows, in an aligned pair. Both rows use that column as an actual access. This applies to a written cell as well by supplying its correct value in advance. Do not use these two cells for any other purpose except the following two reads.

Read one cell just before both calls and the other just after both calls. An independent fair bit chooses which comes first. Use `DEREF` with both flags off, a fresh local cell of the same value for each read, and a fresh pointer cell. With a fixed frame at zero and `b=a+d`, the pointer can contain `1` or `g^d` and the target offset can be `a`. This is ordinary pointer multiplication in `flushes_deref`. Hints can supply these pointers and values. Both orders always pass on the dummy cells. The choices do not select whether to verify a child.

For several selected columns use the before reads together and the after reads together. Use fresh addresses even for two cells of equal value. One way of making the two inputs and all their outputs agree is to use the same uniform full input twice. The calls can both use full even mode. The order of the reads does not change any state used in the hash reduction.

The two target counts seen by the dereferences are `1` before and `g` after. The two in the hash column are `1,g` or `g,1`. Initial counts here are powers of the count generator. Every final count is fixed. Each pointer and local address is touched once. In the count tree the only variable leaves are the swaps in the hash column. Hence every aligned count product of size at least four is fixed. Leaf linear measurements can vary. Low quartic messages involving interpolated leaves can also vary, and need the unused-memory comparison.

At the hash table all entries other than the counts stay fixed. At the dereference rows the local and target values stay fixed. The pointer and the target address change. If the two possible pointer values differ by a fixed amount, all these differences, including those of the affine table forms, are independent of the common cell value. In particular the bit does not multiply a witness word in either literal form. The extra pointer cells still change the memory products.

## The pair of products

Write `K` for the base field of size `k=2^64` and `E` for its cubic extension of size `q`. Fix the bus challenges and one column. Put `t_j=α₂ g^j` for `j=0,1,2` and `u=α₁(g^b+g^a)`. Put `X=β+α₀g+α₁g^a+a(v)` for the remaining part of the first fingerprint on word `v`, in the notation of [the placement](placement.md). For the table pull the two products are

`P₀=(X+t₀)(X+u+t₁),   P₁=(X+t₁)(X+u+t₀)`.

The push has the same formula with both subscripts increased by one, giving `D₀,D₁`. The differences are `P₀+P₁=u(t₀+t₁)` and `D₀+D₁=u(t₁+t₂)`. They are **constant**, which matters for the small subtrees. In particular a switch need not make two products independently uniform. On the target dereference blocks the combined pull times the hash pull and combined push times the hash push are fixed, since the order just assigns the same set of accesses. Giving all the target products away would undo the proposed masking.

Here is a useful local estimate when we need just the hash product pair and linear side information. Write `X=X₀+λ z` with a base limb `z` uniform in `K`, `λ≠0` its coefficient, and condition on all other limbs of this cell. For a uniform call input any one such limb is uniform in its own array even at an output, by bijectivity. Do not condition on a different array of that call when asserting this.

Require the six elements

`(X₀ + e u + t_j)/λ` for `e=0,1` and `j=0,1,2`

to have degree three over `K` and belong to distinct orbits under the base field Frobenius. These are public tests for a chosen dummy pair. For independently sampled challenges and fixed cells the cost, including `λ=0`, is at most `40/k²` per pair. Indeed a single element lies in `K` with probability `1/k²` on the independent `β`. Equality of two elements costs `1/q` using the independent address and count coefficients and the distinct addresses and count powers. Equality to either other conjugate costs at most `1/k²` for one conjugate by varying `β`. More precisely the kernel of the map `x↦x+x^(k^j)` for `j=1,2` is `K`. Thus `1/q+6/k²+15(1/q+2/k²)≤40/k²`. The two words of a pair are the same, so only one `z` occurs.

For any nontrivial pair of multiplicative characters `χ,η` of `E*` we get

`|E_z χ(P₁/P₀) η(D₁/D₀)| ≤ 17/√k`.

To prove this, let `Q` be the product of the six minimal polynomials over `K`. It is squarefree of degree 18. For each of the six elements the evaluation of a polynomial modulo the corresponding factor ranges over `E`. Apply the character assigned by the indicated ratios to each evaluation, using inverse characters for denominators. The result on units is a Dirichlet character modulo `Q` by the Chinese remainder theorem. It is nonprincipal since the outer count factors detect `χ` and `η` separately. Extend it by zero at nonunits. Its mean on the monic linear polynomials `T+z` is the mean in the display, with all powers of `λ` canceled. The coefficient of degree one of the Dirichlet L-polynomial is their sum. The degree is at most 17 and the inverse roots have absolute value at most `√k` by the function field Riemann hypothesis. See [Keating and Rudnick, section 3.4](https://www.math.tau.ac.il/~rudnick/papers/KeatingRudnickIMRNfinal.pdf#page=12). This is a theorem about finite fields. It introduces no conjecture about a hash.

## Linear side information

Take `n` independent pairs in one column. Condition as above on the other limbs, with all six-element tests passing, keeping the `z_i` independent. The toggles are independent fair bits sampled after the cells. Reveal all the cells to the observer as side information. Also reveal any affine binary map of the bits of rank at most `d` whose linear part does not depend on the `z_i`. Consider the two total products on the hash side. Their joint law with this information is at distance at most

`(1/2) sqrt(2^d (q-1)^2 ((1+17/√k)/2)^n)`

from replacing the products by independent uniform nonzero elements. The comparison is **averaged over** the random cells, including them in both laws.

Indeed for a fixed product character pair and any linear sign on a bit the absolute square of the bit average is `(1 ± Re[χ(P₁/P₀)η(D₁/D₀)])/2`. Average over the cell using the preceding estimate, then multiply over independent cells. Sum over the product characters and the `2^d` affine tests. Only nontrivial product characters are needed by the [joint character estimate](estimates.md). For example `n=d+768` with `n≤2^22` gives distance less than `2^-192`. This step fixes the background only for the Fourier expansion. Giving the background to the observer does not let us choose the signs after taking the average over backgrounds. The sum includes the entire fixed set of sign patterns.

For many disjoint groups of toggles in the same column the same calculation uses only the bits in the groups with nontrivial product character. An additive sign nontrivial on any other bit gives zero. Thus for a set `S` of active groups one can count just the dimension of the space of allowed signs vanishing off `S`. This is sometimes much less than the total number of linear measurements.

For pairs touching several columns, the independent cell argument applies separately on the input columns and separately on the output columns when the common call inputs are uniform and no other such random calls overlap. For a fixed product test use the larger number of active bits on one of these two sides and bound the other bit factors by one. The two sets of cell tests must be charged without conditioning the chosen side on the other side. One can drop the additional success indicator in an upper bound on the nonnegative squared average. This loses a factor of at most two in the exponent before counting characters.

## What is missing

The estimate does not condition on the nonlinear products of the pointer cells and target reads. The count root alone is insufficient for the hash-side distribution. A proof of the larger layout needs both an independent source for the auxiliary table products and a way to handle the weighted sums of subproducts at every height. The total number of spare rows has not been established.
