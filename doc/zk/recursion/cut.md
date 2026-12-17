# One public base rank and three position rounds

**Conditional comparison for review.** This is a proposed strengthening of [the one-wrapper calculation](coverage.md) with the [two copies](bands.md), [fresh calls](fresh.md), [shared rows](shared.md) and [large groups](groups.md). The added hypothesis is now the following single statement.

**Words coverage.** Take 57 independent uniform query indices below `2^28` conditional on each being at least `2^23` and their quotients by 16 being distinct. With probability at least one half the binary rank of the columns

`(φ_(16i)(x_j))_(j=1,…,57)`,  `0≤i<4096`

is `57·64=3648`. Here `x_j` is the field element of the indicated index, and `φ` is the novel basis of Annex D. There are 4096 columns. The hypothesis has no parameters from a call, an execution or the advice.

With this hypothesis the same claim as [the large group variant](groups.md) uses one wrapper, no verifier change, a cap of 1472 attempts, mean below 16 on the independent tape, and a comparison error including exhaustion below `2^-134`. Even without the hypothesis the comparison including the failure symbol costs less than `2^-128`. As before this does not prove that the prover succeeds. The sizes are checked in [combined.py](combined.py) with `--cut`, the geometry and count in [cut.py](cut.py) and [compressed.py](compressed.py) with `--cut`, and the budget in [budget.py](budget.py) with `--cut`. This version still has a serious cost for finding the public lists.

## Six coefficients with high rank

Keep the [notation of the projection proof](projection.md). Take three early position rounds. The array `Y` after them has 200 entries, since the live part consists of 25 lanes of 8 entries. The weight and shifted arrays in `position_round` in `crates/stable_prover/keccak_gkr/src/layer.rs` use the same low coordinates. The remaining padded lanes stay zero. Keep `m=11` quadratic functions. These are the two segment endpoints and the three nonconstant coefficients per position round, shifted to place the challenge at zero. Recover the missing constants from the next sum and then work backwards as in [the earlier comparison](compression.md). These are coordinates of the comparison. They need not be the entries serialized by the transcript.

Write `Y_j` for the array after `j` position folds, `Y_0=Z`. In position round `j` let `Δ` be the difference of the corresponding pairs of entries before folding. At a shift `t` from the challenge write the state as `Y_j+tΔ` and the weights as `w+t e`. For the quadratic part of the position expression let `Q_w` be the weighted sum of the neighboring products, with polar `B_w`. The coefficients of `t³,t²` have quadratic parts

`Q_e(Δ)` and `Q_w(Δ)+B_e(Δ,Y_j)`.

The first variation may prescribe `Δ=x` and `Y_j=0` arbitrarily on the live entries. Indeed `H→Z` is onto, each preceding fold is onto and interpolation gives both values at this fold. Such a variation lies in `ker Y`. In the second argument allow unrestricted variations `Δ',Y'_j`. For coefficients `a,b` on the two functions the polar on these rows is

`B_(a e+b w)(x,Δ') + b B_e(x,Y'_j)`.

Every live entry of `e` is nonzero as a symbolic polynomial. To see this specialize the previous position folds to Boolean choices. The result sums weights of two distinct positions in a lane. On the first label select their full output word. The two base powers differ. On each other label specialize the previous combiner to zero. The local equality vector can be any coordinate vector. The two output coordinates of the public invertible transpose are distinct functionals. In either case the symbolic sum is nonzero. These facts concern the public weights only.

By the path minors on the five-cycles in [the pack proof](packs.md#from-a-weight-to-a-bilinear-character-bound), `B_e` has rank at least four fifths of the live length, hence at least 160. For `b≠0` use just the `Y'_j` argument. Otherwise use `Δ'` for `a≠0`. Therefore the displayed pencil has rank at least 160 at every projective point over the symbolic algebraic closure.

On the first sixty common pairs require rank at least 31 on those columns for each of these three pencils and every projective point. The [sampling bound](compression.md#preserving-a-whole-family-of-ranks) applies with two parameters and effective rank 160, since the second argument factors through `Z`. Use its symbolic version. Charge `3 sample_bound(2,31,60,160)` per label in choosing the pairs. To keep the rank on the tape take one nonzero homogeneous minor of degree 31 in `a,b` and a constant linear combination of the minors missing all its roots. This is possible over `E` since fewer than `q` proper linear conditions cannot cover the choices. The resultant of these two forms is nonzero by the same argument as in [the segment calculation](segment.md). Its degree in the tape is below `62·31·128`. The row variable `x` is an ordinary array here. The columns are obtained by folding the actual pair differences. No basis for a kernel that depends on the tape occurs in the entries. Retain a test that `H→Z` is onto. Its minor of degree at most 1600 can be charged along with the resultants, still below `2^28/q` over all labels.

Consider the six-dimensional coefficient space taking just these two powers at each round. In any nonzero vector take the earliest active round. The rows above kill all the later terms, as their first arguments are functions of `Y_j`. Thus the full polar from `ker Y` to the dual of the sixty test columns has rank at least 31 for every such vector. In particular with all other five coefficients fixed, at most **one** vector on the six can give rank below 16. The difference of two such vectors would have rank at most 30.

## Low directions and the linear budget

Use the projection proof with low rank threshold 8, `l=13`, the first sixty pairs and at most eight extra pencil directions per label. Use the same 122 common pairs for the last endpoint test as in [the combined comparison](combined-weights.md). The rank of their images in `Y` is 122 except at selection cost at most `2^(122-200)=2^-78` per label, by specialization to zero. The corresponding test was cheaper with 400 entries. The other costs are the same list minor failure as there, the first pencil failure `2^(8-60)`, the test on the six coefficients above and `sample_bound(11,8,60,13)` per label. Their sum over the twelve labels is below `1/100`. Fix a list satisfying them. Let `A` be the whole test list per label including the extra directions.

Use the [specialization proof](specialization.md) for the span `W` of the forms having rank less than 8 **on all of** `A` in this label. With `D=2^14` its bounds `2^57` and `2^-28` apply, since the parameters are `m=11`, threshold 8 and 200 rows. On the actual tape outside these exceptions every coefficient outside `W` has rank at least 8. In the complement retain only responses on 26 linear combinations `A D'` of the test columns. The choice of the constant matrix `D'` is justified below. For `w=dim W` the dimension bound is

`200+14w+e min(2,w)+26(11-w) ≤ 492`,

where `e=7` for `dim ker Z≥16` and `15` otherwise. Indeed the `ker Z` restrictions cost at most `e` for each of two directions, and on top of those the other responses cost at most 12 rows and the affine and square terms at most two per low direction. The low directions used in this dimension estimate may be over the algebraic closure, as before. In the actual map keep a basis of the descended span.

For a fixed finite tape and one coefficient vector having rank at least `r` on `A`, take `r` independent rows. Over a uniform matrix `D'` with 26 columns these rows give a uniform `r` by 26 matrix. Failure to retain rank `r` costs at most `(q^r-1)q^-26/(q-1)` by counting projective left relations. Take `r=8,16` and the at most `(q^11-1)/(q-1)` projective choices of coefficients, in each label. The failure probability is below `32/q` for all labels together. Thus there are constant matrices, fixed before the tapes, for which this is also a bound averaged on the tape. Fix them before choosing the remaining growth directions. Pay this probability in the statistical distance. There is no tape test for the projection. The public conditions ensuring containment in `W` under specialization still apply. This distinction matters for cost, since direct containment testing may require enumeration. The choice does not depend on any real calls to be hidden. All ordinary specialization bounds for the map with these constants are uniform in the constants.

## Counting two classes at the top

Apply [the comparison on subsets](compression.md#a-cheaper-comparison-for-low-ranks) with this cut. Every nonzero active coefficient outside `W` has rank at least 8 after restricting to the 26 columns. In the rank interval 8 to 15, the same upper bound 15 holds before restricting them, outside the exception just charged. Hence there are at most `q^5` such coefficients by the six-dimensional calculation. For rank at least 16 use `q^11`. The left supplies all columns of `A` separately, so it can also supply their 26 combinations. On the right, the responses retained for the complement and the full polar data for `W` suffice for testing all these combinations.

For `i` labels in the first class and `j` in the second, use the shared row calculation with rank

`r=192(8i+16j)`.

Replace the shift `1056s` by `r/2` everywhere. The price before subtracting the shift is at most `192(5i+11j)+ceil(log₂(binom(12,i) binom(12-i,j)))`. Take the maximum including the right endpoint at the unshifted rank and multiply by 91 choices in the final sum. The least positive shift is 768. Recompute the high tail using 11 functions. The remaining terms in the count use no position round length. In the h3 check the uncharged margin is 572 and the margin for the other classes is 654. In particular

`91(end+1)(2^-470+1152·2^-410)+2^-450 < 2^-360`.

This gives the same charge as the [large group comparison](groups.md) apart from the projection exception.

## Moving the count switches

In `L₁` of [the placement](combined.md) exchange the physical indices of the initial block and the block used at size four for the ten-block argument. Thus the initial block is now block 1. In this block mark the following aligned pairs for every first selected column. Give positions relative to the start of the block and name the first row of the pair.

- `16j` for `0≤j<4096`.
- `16j+2,16j+4,16j+8` for `0≤j<320`.

All packs in block 1 now use full output. In block 0 use the size-four schedule in place of the old initial schedule. The first 12800 rows there are in full mode. Keep the second and other columns on the first 1344 consecutive pairs in block 0. These may intersect in rows with first columns, since they use separate cells and order bits. In every other block keep the former restrictions on those columns, using any 1344 of the marked pairs in block 1 where required. The size-four schedule avoids the private packs in the other quarter. No full output gate in these groups sees a changed pattern across the quarters. The auxiliary comparison using blocks 1, 5 and 13 in `L₀` is on column 17 without this gate. The eight columns still have the same ten available block indices. All other placements are as in [the two-copy rule](bands.md) with eight pencil directions per label and the new dimension.

On the first set the 57 base-symbol vectors are precisely the word columns in the hypothesis up to nonzero row factors. The two rows of a pair give a further factor `1+x`. Write `χ` for the terminal and `ζ` for the bus coordinates as in [the earlier count argument](combined-weights.md#counts-at-the-first-block). The set supplies only the even residue of the two `ζ` sums. On the kernel of the base rows choose 140 independent tests. Their terminal values are binary independent except at cost `12·2^140/(q-1)` since each nonempty combination is a nonzero polynomial on the twelve pack odds. Thus at most `2^244` characters on the terminal and the even residue survive.

Cancel each new base contribution using the first set. In offsets 4 and 8 only the even residue is active, with distinct new odds on row bits 2 and 3 for both the terminal and the residue. On the first 144 positions for each offset, require independence of the low coefficients on each of these two profiles. Conditional on the remaining odds, a surviving nontrivial character must obey 144 affine binary equations for each of two independent new multipliers. Use the terminal odds if its coefficient is nonzero and otherwise the residue odds. The corrections use neither fresh multiplier after stripping the common scales. Failure costs at most `2^(244-288)(q/(q-1))²`. Finally the odd residue is present at offset 2. Take 144 indices on each parity of `j`, which supplies a fresh ratio at row bit 4. Only this residue needs to be added now. Thus it has full rank except for the analogous `2^(192-288) q/(q-1)` and the two low list tests. This last estimate is marginal, before requiring success on the even residue. The earlier low lists can already use bit 4. The six low list tests cost at most `6·12·2^144/(q-1)` in all. The combined charge is below `2^-30`. As before the rank condition for the second columns uses their own positions, unaffected by this change.

This removes the counts matrix from the probability hypothesis. The h3 size check gives 190272 full positions in `L₁`, 537344 order bits, 92704 spare positions on the left and 300976 on the right. The upper bound on memory leaves 1503158 cells unused within the active allowance. The number of tested coefficient sets is at most 4985. These are counts on the proposed schedule. This larger schedule has not been executed.
