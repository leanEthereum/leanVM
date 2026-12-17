# A last sector with one pair of unknown products

**Local lemma for review.** At the top of the sector containing the extra reads, one pair of products can remain far from uniform. The remaining calculation can use a collision estimate for that pair. This avoids an assumption about character sums on short lists of addresses.

## The proposed placement

Use lengths `M=2^22` and `L=4M`, a memory of `8L` and a bytecode of `4M` instructions, including skipped instructions. Give the permutation, dereference and multiplication tables lengths `M, M/2, M/4` respectively, with the other tables smaller. The bytecode length is a change to the proposed layout, within the existing protocol. In units of `M` after memory, the bytecode block ends at 4, the permutation blocks at 36. On each of push and pull the following sector occupies `[36,40)`. A row here is a block of length `M`. Its four entries are products of length `M/4`.

| Start | 0 | 1 | 2 | 3 |
| ---: | --- | --- | --- | --- |
| 36 | State | State | Code | Code |
| 37 | Pointer `P₀` | Pointer `P₁` | Target `T₀` | Target `T₁` |
| 38 | Local `H₀` | Local `H₁` | State | Code |
| 39 | Operand `A` | Operand `B` | Result `C` | Rest `D` |

Here the state and code products are public. The rest includes the smaller tables and enough padding to finish the sector. With `M/32` XOR rows, 8192 jumps and 2048 sets the rest fits. The multiplication and XOR counts include their work for checking a child. For a prescribed execution one must still arrange the dummy accesses, memory and bytecode.

## Conditional calculation

Work over `E` of size `q=2^192`. For each of the two sides suppose `(P₀,P₁)` takes values in `(E*)²` with arbitrary dependence between the sides. Suppose all sixteen remaining entries `T,H,A,B,C,D` on the two sides are independent uniform nonzero, independently of these pointer products. Additional information may be conditioned on throughout, with this same law. One may also have a separate pool of uniform products subject to one total balance equation on all the entries, provided the pool can always be drawn given the block roots. All displayed weights on the contributions below are nonzero. Suppress public translates and nonzero scales.

Keep the three variable block products per side

`Y=P₀P₁T₀T₁, Z=H₀H₁, W=ABCD`.

They are independent uniform nonzero on both sides together, independent of the pointers. In the four sums per side, the terms at positions 0 and 1 come from `P,H,(A,B)`. The terms at positions 2 and 3 come from `T,(C,D)`. Use any fixed weights on these terms. Write `δ` for an upper bound on the two conditional collision probabilities of the pair `(P₀,P₁)`, one on each side. This is for independent draws given the additional information **before** the six roots, which are independent of the pointers. We may take the bound in expectation over the conditioning. The eight sums together can be replaced by independent uniform field entries given the six roots and the information, at cost at most

`(1/2) sqrt(4096/q² + 32δ/q)`.

### Proof

For a character of the sums, condition on the roots. Average first on each side over the four entries for `W` given their product, and the pair for `Z` given their product. The remaining expectation includes both sides of `P` and the corresponding conditional pairs for `T`. Use mean squares over the roots. All these root averages are independent. For the last part use Jensen's inequality in `P` for the preliminary bound, then take the independent averages on `Y` at each fixed `P`. In a group of `k=2,4` elements with a product specified, if `0<r<k` character coefficients are nonzero the squared average is `(q-1)^(-2r)`. Indeed the `r` entries are independent uniform nonzero. If all are nonzero the mean square over a uniform product is at most `2q^(1-k)` by the Gauss sum calculation in [the smaller layout](active.md).

For one nontrivial side, let `r` count the nonzero coefficients. Sum the preliminary bounds over characters of the specified support. For `r=1` use both the four-entry factor and the affected two-entry factor, giving at most `(q-1)^(-3)` per support. For `r=2,3` the four-entry factor alone gives `(q-1)^(-r)`. In all this costs less than `12/q²`. For `r=4` use all three factors to get at most `8/q`. For two nontrivial sides the product bound just proved costs less than `100/q²` in total, even with arbitrary dependence of the pointer pairs. A sole nontrivial side with `r<4` is already covered.

In the sole remaining case take a single side with all four coefficients nonzero. For the factors for `W,Z` use the same bounds, whose product is at most `4/q⁴` independent of the particular coefficients. Fix the last two coefficients. Write `f_Y(P)` for the conditional character expectation of the two targets, given `T₀T₁=Y/(P₀P₁)`. For every `P` its mean square over `Y` is at most `2/q`. With `p(P)` the actual probability masses on this side, summing over the **first** two coefficients, even allowing zeros, gives

`sum_(a,b) |sum_P p(P) ψ(aP₀+bP₁) f_Y(P)|² = q² sum_P p(P)² |f_Y(P)|²`.

This uses just the nonzero weights on the two pointers and additive orthogonality. Average over `Y` and sum over the last two coefficients. The resulting bound including `W,Z` is `8δ/q` per choice of side. This proves the stated inequality with slack by the [conditional character estimate](estimates.md). The proof never draws the two sides of the pointer products independently.

## Getting a collision bound

Use an additional set of `n` pairs of dereference rows strictly inside the first pointer block. Every pointer cell has a separate fixed address, is used just once and has initial count one. Each pair reads two different fresh zero targets with the same target offset, in either order using a fair bit. Take the target offset zero and the pointer words `g^a,g^b` for target addresses `a,b`. Use fresh zero locals. Each target is touched once. All products over both targets are fixed and the counts are fixed. In particular the targets do not change the pointers' block roots in another position. Lower weighted sums have to be dealt with before this step. The linear measurements on these bits, possibly together with linear terms of other coins, must have rank at most `n-192` on the bits and have linear part independent of the bus fingerprint challenges. It suffices that the same information factors through such a map and other already fixed data.

Given the other choices, give away that linear map on these `n` bits. Two conditional draws coincide in all bits with probability at most `2^-192`. On differing bit strings, on each side the product on the designated pointer leaves is a different formal polynomial in the fingerprint challenges. Indeed its factors have leading coefficient one in `β`. The address coefficient identifies the pointer cell and the low limb coefficient identifies its value. Unique factorization detects a changed bit. Independent sampling of the challenges gives collision probability at most `2n/q` for distinct strings by the polynomial zero bound. All other nonzero pointer factors can be divided out. If zero products are replaced by a convention, charge the probability of any zero once and use the bound on the good event. Other public tests may be imposed by bounding the unconditioned nonnegative sum with their indicator, then dividing by the acceptance probability. For `2n≤M/4` this gives `δ≤(1+2n)/q` before that division. One can condition on other linear data involving these same challenges by first supplying all needed linear measurements **before** multiplication by the challenge coefficients.

This argument pays for the four sums without asking for a uniform pointer product or any cancellation on a sequence of powers of `g`. To use it one still needs the hypotheses about the other products, removal of all smaller sums and the handling of linear disclosures elsewhere. In particular the paired reads from the hash calls cannot themselves be the extra zero-target reads.
