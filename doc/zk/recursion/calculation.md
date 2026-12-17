# Which numbers have to be hidden

Use the [fixed layout](placement.md). Fix all native challenges on an independent tape. This calculation describes the algebraic messages before restoring the native permutation. A proof carries some polynomials with one coefficient omitted. The running claim determines it by `sumcheck_round_poly` in `crates/verifier/src/transcript.rs`. It is equivalent to discuss the reconstructed polynomials. Throughout, `e(x,i)` is the multilinear equality weight of index `i` at point `x`, least significant bit first. On one bit it is `1+x` at zero and `x` at one. Write `q = |E| = 2^192` and `k = |K| = 2^64`.

## Bus

Cut each tree into intervals of length `L`, called sectors below. For a layer with child size `s = 4^t` write `p_s(i)` for the product in aligned interval `i` of size `s`. At and above size `L/2` supply the products themselves. Below it, for each sector on each side supply four numbers

`F_s(c) = sum_i e(x_low,i) p_s(4i+c)`,

with indices relative to the sector. Here `x` is the point drawn by this layer's sumcheck and `x_low` consists of the first `J = log2(L/(4s))` coordinates. The count tree is known in full. For `s = 1`, `x_low = ζ[2..23]` with zero-based half-open ranges, since the last two fresh coordinates go at the front of `ζ`. The pull and push values of `F_1` differ by public constants.

These data suffice for every sumcheck round after the first `J` at this layer and for all the child evaluations at the end of the layer. Indeed each round folds its four arrays from the low end, and the arrays after `J` folds are precisely the supplied values. Layers with a binary step or a child crossing the cut use the supplied products. The half-sector products suffice even when a full sector is needed.

For the first `J` rounds let `h_j` be the quartic cofactor, after removing the equality factor in the current bit, with `1 ≤ j ≤ J`. At the start the two values `h_1(0), h_1(1)` are both known. The point entering this layer starts with the one or two coordinates drawn immediately after the preceding child evaluations. Splitting the children of that preceding layer by their low bit and weighting the other bit, when present, gives the two endpoints separately. This uses the child evaluations separately on each tree and the current batching powers. At the other end `h_J(x_J)` is known from the four arrays, multiplying at each remaining index and summing with the remaining equality weights. Index the coordinates of `x` from one in this formula.

For the intermediate transitions choose both endpoints `h_j(0), h_j(1)`, `2 ≤ j ≤ J`. Their equality-weighted sum fixes the preceding evaluation. Choose the two remaining coordinates of each quartic freely, for example the coefficients of degrees three and four. Values at `0,1,x_j` determine the rest. This gives `4J-2` free field elements. [Unused memory](passive.md) justifies their joint distribution. In particular masking only the common running claim at the start would predict a wrong law.

## Table sumcheck

Use `χ` for this check's terminal point, in the reversed order of `table_sumcheck` in `crates/verifier/src/bus.rs`. It folds bit 17 first. On a table of log height `h` use the verifier's combined form `f` including the constraint powers and the three bus forms with their powers. This form has degree at most two. Write `C_j` for the vector of columns after folding the high bits at `χ[j..h]`, for `0 ≤ j ≤ h`. Set

`U_j = sum_i e(ζ[0..j],i) f(C_j(i))`, and `R = U_h`.

Treat `R` separately for each table. The literal row constraints vanish in `R`. All variable parts of the bus forms in a literal row have a common multiplier `b = ξ^base (1+ξ)`, where `base = xi_form_base`. This follows because push and pull differ by public constants and the counts are public. The contribution of one memory block with selector `w` and variable word `v` is `b w a(v)`. For a jump, the input values in the untaken rows have no effect on its state change. For a multiplication, the result term uses the actual product. Apply the fixed permutation mode to its row as well.

At the step folding bit `j`, each active table (`h > j`) contributes

`D_j (1+ζ_j+X) H_j(X)`,

where `H_j` is the weighted sum over the lower `j` bits of `f` on the interpolated pair in `C_(j+1)`. Here `D_j` is the product of the factors `1+ζ_l+χ_l` for `j < l < h` and `χ_l` for `h ≤ l < 18`. Its quadratic coefficient before multiplication by the equality factor is the sum of the homogeneous quadratic part of `f` on the pair differences. A shorter table (`h ≤ j`) contributes `X R` times all previous high challenges. This follows by extending that table with the selector of all ones on its missing high coordinates.

Let `T_j` be the running value after folding bits 17 down to `j` inclusive. The top value `T_18` is the sum of the `R`. The final value `T_0` follows from the terminal column values. Let `Q_j` be the combined coefficient of `X^2` in `sum D_j H_j` over active tables. Given the `R`, all `T_1` to `T_17`, and the `Q_j`, each polynomial is fixed. Subtract the shorter tables. Use the incoming claim, the value at `χ_j` and the quadratic coefficient to solve for the constant and linear terms of the cofactor. The determinant uses `χ_j + ζ_j` and `1+ζ_j+χ_j`, which we require nonzero.

The table shares at different heights can actually be read. Evaluating that round's polynomial at `1+ζ_j` kills every active contribution and gives the cumulative shorter shares times a known nonzero factor. Taking differences recovers the share of each distinct height. In particular height log 12 belongs only to `KECCAK`. Its `R` is part of the visible hash data.

For `j = 0,1,2,3` we can compute `Q_j` from the two multiplication operands and the two jump operands folded down to 16 entries each. The jump flag, condition, inverse and control columns are public. The remaining tables contribute no secret quadratic term. A fixed pointer and fixed frame mode make the dereference linear in the local value. The flags of `KECCAK` are constant over its entire table with no padding. The other quadratic terms there involve only public columns. See `flushes_keccak` in `crates/verifier/src/layout.rs`. The multiplication tensor in `flushes_arith` is extended from `K` by the very same three bilinear formulas on folded limbs in `E`.

For `4 ≤ j ≤ 17` we will instead sample `Q_j` jointly with the intermediate values. Of the folded multiplication operands for residue 15, B is public and A will come from the reserved rows. The other 15 pairs will come from independent reads. An analogous rule holds for the jumps with the public taken row included in the fold. For addition and dereference only the ordinary terminal columns are needed.

There is one linear relation between the four `F_1` on the table sector and the shares. Combine the four by `e(ζ[0..2],c)` and multiply by the sector's high selector and `b`. The variable part is exactly the variable part of the sum of the shares. Compute the public offset by formally setting all memory values being transmitted in those slots to zero, including the result slots. The other terms are public. We use three coordinates and solve for the fourth. Use the opposite side's public difference for the pull.

## Opening

The root is followed by one out-of-domain (OOD) evaluation at `z`. The first six WHIR rounds fold the lane bits, low bit first. Use `t` for those challenges. Write `G(i)` for the entire folded word at low stack index `i`. Given `G` and the tape the rest of WHIR, except for authenticating the initial leaves, is deterministic. In particular every *later* tree, including its unopened leaves, can be computed exactly.

Write the first 32 lanes as eight columns per limb and eight counter lanes. Use `v` for the three low lane bits, `l` for the next two (limb or counters) and `f` for the top bit. In the upper half only lane 32 can be nonzero. In addition to the bus and table data and the hash outputs in [the theorem](README.md), keep these data from the upper half.

- The 57 level-zero symbols of `V` at the first query positions.
- The two dot products of `V` with `e(z[0..23])` and `e(ζ[0..23])`.

They suffice for all six lane rounds on the upper half. For the first five, both the values and the claim weights there have support only on lane 32, except for the OOD weight. Each dot product with the part supported on that lane is known from the column claims and the ring switch. The OOD part needs the first extra dot product. At the sixth round the two halves mix. The other half's weights are linear combinations of the two equality weights just given and a weight on indices 0 and 1. The first two entries of `V` are public. Equivalently one can use the two endpoints of this round and its evaluation from `G`. The [memory argument](passive.md) handles the lower half jointly with these claims.
