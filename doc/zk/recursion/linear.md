# One set of switches for all the linear data

**Linear calculation on paper.** In an abstract batch of `2^23` calls the segment, position and final opening calculations can share switches with the table outputs and the projections of all twelve product polynomials. We work on a public independent tape. The result includes the first scalar for the middle state. We keep two field coordinates of freedom in the first half for the last pack split of the opening. This page specifies the extra rank checks. The batch does not have the layout of [the tested program](prototype/).

## List of measurements

Use constant even input mode, full state, no value input and no placed output, with a public control schedule. Write `I,J,O` for the binary input, middle and output arrays of a call. Each has length 1600. As in [the joint calculation](joint.md), use labels 0 through 12. Their old pack points are `c_0,…,c_12`, starting at the table point above the low four coordinates. The weights on the sixteen slots are `μ_t`. For zero these are the table equality weights. For labels 1 to 12 they are the embedding polynomials evaluated at the corresponding packing point. Label `t≥1` uses the folded pair of [the segment calculation](segment.md) from the layer just completed. Write `v_t` for its new segment challenge. Write `v_0` for the initial segment draw.

We describe the variable parts only. Public translations, including the constants in the product projections, can be added to the outputs. All dimensions below are over `E`. Form the following fifteen sums, each weighted by its own pack profile and slot weights. At each label use the actual image space of edge differences, in independent coordinates. The full aggregate ranges in the translate through the all-zero input list.

1. At `c_0` use the 25 input lanes, the eight extra input words from the value windows, the 36 output words and one scalar weighting the middle state by the output bit weights. This costs at most 70 dimensions. It includes all the variable column data at the table point. Write `o` and `i` for the output and input functionals of `keccak_claims` in `crates/verifier/src/lib.rs`. Then here the last entry is `o(J)`. The initial committed scalar is `(1+v_0)` times that entry.
2. At `c_t` for `1≤t≤12` use `P` of [the segment calculation](segment.md). Where needed we will even supply `P⁺`, still within 1623 coordinates each.
3. At the pack part of the bus point `ζ` take the literal share from [the table calculation](calculation.md), with the corresponding slot equality weights. It is a fixed linear functional of the variable input and output words, since the flags and mode are common. All block selectors at this height use the same row point. This costs at most one coordinate.
4. Write `z` for the pack part of the new opening point and `ν` for the equality weights of its low four bits. At this point, with weights `ν`, use the two functionals `Q_x,Q_y` below, the twelve sent field entries of the six final slot rounds and the 64 slices, at most 78 in total. Once the step coordinates have been folded, each such entry is linear in the 3200 input and middle bits. Indeed the weights of the slot sumcheck are public, so only one factor in the sumcheck depends on these bits. The 14 other slots of the 64 have public values in the fixed mode, and are included as translations.

There are at most `19625` coordinates including `P⁺`. Here and below the word “slot” refers to the position among sixteen calls unless explicitly referring to the 64 slots of the committed array.

There are also single-slot measurements. For labels 0 through 11 take the sixteen projected entries of the corresponding product polynomial as in [the joint calculation](joint.md), with weights `e(c_t)` over packs and without the factor `μ_t`. Each uses a scalar functional `h_t` of one call. In particular `h_0=(1+v_0)o(J)+v_0 o(O)`. The other `h_t` apply the preceding three combined local evaluation vectors to the segment-weighted array.

For the last step opening put `x=c_0, y=c_12`. Its linear claim on the 3200 bits has two terms,

`Q_x=γ(1+v_0)o(J)+γ² i(I)` and `Q_y=(1+v_12) w·I + v_12 w·J`,

where `w` is the final transposed weight vector and `γ` the batching challenge. The first term is at `x` with `μ_0`, the second at `y` with `μ_12`. Take each of these separately in each of the sixteen slots, again without its factor `μ`. This adds one more family at label 0 and one at label 12. In each family the combination with `μ` is already determined by the fifteen sums. For `Q_y` this is the final combined triple, by the linear transpose. Thus omit slot zero from every family. Denominators in solving are tested nonzero.

Finally keep the two hybrid paths

`sum_(p,i) e(z[0..h],a[h..19],p) ν_i Q_a(X_(p,i))` for `a=x,y` and `1≤h≤18`.

In this display `e` evaluates at pack index `p` on the concatenation of the two coordinate lists. These data supply the opening. The first four rounds follow by folding each single-slot vector against its public weights. For each pack bit the two partial sums at that bit are determined separately for each term by the hybrid evaluations immediately before and after it. Their two by two coefficient matrix has rows `(1+a_j,a_j)` and `(1+z_j,z_j)`. Require the determinant nonzero. The polynomial is the product of the interpolated data sum and the corresponding public affine weight, times the already folded weight factors. Add the two terms. The last six rounds and slices were included above.

## The split and the two edges

Call the high pack bit 0 the left half and 1 the right half. On the right work with just the lower eighteen bits, removing the common nonzero high factors for each profile. Each `h=18` measurement is now already determined by the new opening sum for the same functional. Omit these two coordinates on the right only. On the entire cube keep both.

Take two public input edges `e,e'`, each changing just one bit from zero, respectively outside and inside the two input value windows. The following rank facts hold away from nonzero-polynomial exceptions.

- Every `h_t(e)` and `Q_y(e)` is nonzero, where the notation on an edge means the difference of the two images. For `h_0` specialize the segment to one and select a differing complete word of the output. For other projected entries use segment zero and select a differing bit at the local point with combiner zero. The same argument after the transpose applies to `Q_y`. Here we use that the individual arrays come from bijections.
- The two functionals `h_0,Q_x` have independent responses on these two edges. In the determinant the coefficient of `γ²` is `h_0(e) i(e')` since `i(e)=0`. Selecting the input word containing the changed bit gives a nonzero polynomial for `i(e')`. The same argument works with `Q_y,Q_x`. Also `Q_x(e)≠0` from the middle state's nonzero word difference.

Reserve the following positions in the right half. Every use of an edge supplies independent fair switches per position.

1. At slot zero put edge `e` on the grid of [the hybrid lemma](hybrids.md), using the lower eighteen pack bits. The twelve other pure points there are `c_1,…,c_11` and the pack part of `ζ`.
2. Still at slot zero put edge `e'` on two further sets, one for each value of pack bit 17. In each set require the fifteen pure profiles to span `E^15` on the remaining pack bits over the binary field.
3. At each other slot put edge `e` on one set spanning `E^15` in the same sense, and edge `e'` on a set spanning just `E` for label zero.

Consider a binary character that vanishes on the images of these switches. Use the trace pairing to write its coefficients as field elements. We claim that all its single-slot and hybrid coefficients must vanish.

First use the grid. For each hybrid with `1≤h≤16` the corresponding coefficient multiplies the nonzero `Q_a(e)` and nonzero public factors. These weight profiles are separate rows of the rank test, so all those coefficients vanish. For the fifteen pure profiles the grid also gives zero coefficients, except that the opening profile can still mix with the two `h=17` profiles in the last two rows. The two sets for `e'` give the same conclusion for it, distinguishing all fifteen pure labels separately at each value of bit 17.

In the two remaining rows eliminate the opening profile by taking the determinant against `(1+z_17,z_17)`. For each edge this leaves the sum of the two `h=17` coefficients times `Q_x,Q_y` on the edge, scaled by their nonzero upper factors and `x_17+z_17,y_17+z_17` respectively. Independence on the two edges forces both coefficients zero. Thus every pure-label functional of the character vanishes on both edges. Here we used that slot zero has no single-slot terms and the ordinary slot weights there are nonzero.

At a remaining slot the fifteen-label test on `e` now forces all the single-slot coefficients except the two at zero to vanish. At label zero it forces one equation on the two. The single-label test on `e'` gives the other, since the pure functionals already vanish on that edge. Their independence proves the claim.

## Filling the fifteen images

After this elimination we only need to rule out pure characters. Apply the [backward choice construction](switches.md) to the fifteen pure maps with `P⁺`, adding edges that grow the largest number of still incomplete spans. Although the choice of the maps uses symbolic parameters, the edges and their places are fixed before the native tape. Use a final projected minor per label to preserve the choices as in [the specialization argument](segment.md). In the three extra labels the degrees of the entries are below `2^12`. The opening rounds may be evaluated directly on the folded arrays with public weights. Only the raw two linear weight families contribute. Their selectors have at most 29 bits. All remaining factors are fixed or use at most the local weights, a segment, one combiner and the two powers of `γ`. The nonvanishing tests on the two edges and ordinary scales fit the same loose degree bound.

Here is a bound on the number of growth steps that uses the fact that each of the twelve maps includes `Z`. When the best edge can grow at most `s` labels, at most

`min(19625, 1600s + 581)`

increments, counted with multiplicity, remain.

For each of labels 1 to 12 project the first binary array `U_t` modulo the span of the selected first-array differences. Let `Y_t` be this quotient on a uniform call. If the selected rank at this label is `r_t`, the binary span just used has dimension at most `r_t`. Indeed specialize the `Z` submatrix to `v=0`. Specialization of these polynomial entries cannot raise rank, and the generic map contains the full `Z`. Hence `H(Y_t)≥1600-r_t` in bits, since `U_t` is uniform. If two inputs in one cell fiber change this quotient, their edge would grow this label, by the same argument on adjoining an independent first-array direction. The last implication requires care when the specialization has already lost rank. We address that qualification below.

For independent cells `X_j` and any function `Y` of them,

`H(Y) ≤ sum_j H(Y | all cells except j)`.

Indeed expand `H(Y)=I(Y;X)` by the chain rule. In each information term adding the later cells to the conditioning can only increase that term, since the cells are independent. For a fixed choice of the other cells, resample cell `j` twice. If `p_t` is the probability of changing the quotient, its largest mass is at least `1-p_t`, by the sum of squared masses. Its entropy is at most `1+p_t b_j` for a cell with `b_j` bits, by specifying whether it is the most likely outcome and then at most `b_j` bits. For each pair of values at most `s` labels can change. Summing gives at most `12·13+1600s` bits. The extra dimensions on top of the 19200 needed for the twelve full projections total at most 425, giving the stated estimate.

### The specialization qualification

Use the following slightly larger quotient subspace in the entropy proof. For the currently selected span over the rational function field, first project it to `Z`. Its dimension is at most `r_t`. Take the subspace of all values at `v=0` of vectors in this projected span whose entries are regular there. Its dimension over the remaining rational function field is still at most `r_t`. Otherwise choose too many regular vectors independent at zero. A nonzero minor at zero would give the same independence in the rational field. Intersect that specialized subspace with the binary vectors. Binary independence implies independence over the larger field, so this gives a binary subspace of dimension at most `r_t`. Use this subspace to define `Y_t`. Every edge not growing the label has its `Z` vector in the selected span, regular at zero with value the corresponding first-array difference. Thus the implication about edges and the entropy estimate hold with this quotient.

The best support decreases weakly. If `b_s` is the displayed remaining bound and `b_0=0`, the number of steps is at most `sum_(s=1..15) (b_s-b_(s-1))/s < 5534` by summation by parts. For each step on `s` labels take `192s+16` switches. Along with the special positions above this costs at most

`19625·192 + 5533·16 + 384·448 + 17·2896 + 15·208 = 4080912`

positions in the right half. This leaves 113392 free there.

## Weight tests and remaining freedom

For a set spanning `s` labels use a split on pack bit zero with `192s-104` positions on one side and 120 on the other. All sets can be placed before sampling. The grid is balanced on this bit. At slot zero the unused grid complement at either value of bit 17 has more than enough positions of both parities for the two further sets. Each other slot is empty at this stage. For growth steps use the remaining positions of the chosen parity in any slots. Balance the loads by putting the larger piece on the less occupied side. The difference of the two loads is then at most 2656, far below the free space.

Apply the same probability argument as for [binary choices](switches.md). In each label the slot weights are independent over the binary field. For the three equality profiles on slots this fails with probability at most `3·4·2^16/q` by Boolean specialization. For the twelve embedding profiles it holds at every layer point by the power basis. Removing the parity multiplier leaves independent pack ratios between labels. The dependence of the projected image of an edge on the tape is irrelevant to the test on the weights. For `s≤15` the first-piece dependence bound is at most `2^(-104+5s)≤2^-29`. The 120-element tests together cost at most `15·2^120·17/(q-1)` per set. The high multiplier test costs `2^-16 q/(q-1)`. Together for `5533+17+15` sets, the grid test, denominator and specialization checks, the total failure probability is below `0.087`. This is a calculation in the independent tape experiment. Rejecting the tape does not require the actual verifier to enforce a new condition.

On a passing tape the right half spans the entire product of the fifteen linear images, the omitted-slot families and the hybrid coordinates up to 17, with the two level-18 entries constrained as described. Indeed we have ruled out every nontrivial binary annihilator of that product. With fixed calls elsewhere, take all switches independently fair. Each allowed aggregate then has the same number of preimages.

On the whole cube the extra two coordinates can be supplied separately. For each of `e,e'` reserve 208 positions on the left, spanning the pure opening profile with weights `ν`. Use the same split and charge the two added tests. In the quotient by the right image their effect on coordinate `a=x,y`, after subtracting its multiple of the final pure entry, is the response `Q_a` times the nonzero constant

`(1+a_18) + (a_18/z_18)(1+z_18) = 1+a_18/z_18`

times the common low weighted sum. The two-edge minor gives both entries. The linear image on the whole cube is therefore the product including those two coordinates. Equivalently, for any family of variations confined to the left, its image can be canceled by the right subject to at most two field equations. This conclusion remains true for the smaller map using `P` instead of `P⁺`.

## Including the last segment

Reserve also the at most 96 sets of 2320 positions from [the segment proof](segment.md) on the left. All these fit with the first 4096 fixed calls. Split again on one free pack coordinate. The total failure probability including these sets is below `0.09`. For a variation on the right take all the linear measurements with `P` to be zero, prescribe arbitrary allowed additional responses in `P⁺` on each label separately, and take all the single-slot and hybrid entries to be zero. This is possible by the right image calculation, including the constrained level-18 entries. Test this variation against the isolated columns on the left. All products and pack cofactor endpoints use only one side at a time. Their polar contributions vanish on this rectangle. Thus any character testing the remaining segment values on `s` labels still has rank at least `768s` on the first kernel against the full dual, even if the character contains such earlier measurements.

With no earlier quadratic measurements this proves a joint distance below `2^-189` for the table data, product projections, segment endpoints, position checks and final opening, on the passing tape. The reference sampler draws the full linear product law using `P`, adds the determined values, and uses the segment sampler. For a statement including earlier quadratic measurements we still have to sum their characters. The displayed rank alone is insufficient to pay for that sum.
