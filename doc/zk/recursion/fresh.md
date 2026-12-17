# Fresh calls and fewer rejection tests

**New variant for review.** Use the [two-copy placement](bands.md) with fresh uniform 1600-bit inputs on **all** positions of the random list `A` of [the combined comparison](coverage.md). These include the positions used as random pairs on the left, and the additional positions used for the count switches. They use separate memory cells as there. Keep the common pairs, pencil directions, two special edges, bases and growth sets fixed. This distinction matters. Those latter edges can be very hard to find. No claim here makes the entire construction efficient.

There is no offline search for `A`, no test on its samples and no computation of the sum over all quadratic masks. No rejection test needs a probability over a call trajectory. Two remaining tests involve binary code distances on **public field weights**. Direct enumeration for those tests is still enormous. The [two smaller rank conditions](base.md) at the actual size are still hypotheses about the pass rate. There are no changes to the verifier.

Use at most 1536 trials and the same simulator. The candidate bounds are `2^-128` for statistical distance including failure even without coverage, and `2^-134` for the comparison charging exhaustion as well under the two-matrix version of coverage. In that case the expected number of independent trials is below 16. These statements have the same finite model, schedule restrictions, observer and oracle bounds as the combined comparison. The following changes to its argument are needed.

## One charge for an entire sequence

In the [weight argument](weights.md) write `F_j≥0` for the conditional mean, with `E[F_(j+1) | past]=F_j²`. Start the checks at `j₀` with `E F_(j₀) ≤ a·2^-c` for a positive real `a`. Double the exponent of the target at each step, that is, `a_(j₀)=a` and `a_(j+1)=a_j²`. The probability that **any** `F_j>a_j` from that starting point through a fixed last step is at most `2^-c`. Put `Z_j=F_j/a_j`. When `Z_j≤1` its conditional expected successor is `Z_j²≤Z_j`. Freeze its value after its first strict excess over one. The final expectation is at most the initial expectation by induction. Since the stopped value is nonnegative and greater than one on a crossing, the claim follows.

The same proof works with a non-strict failure test. The start may be chosen separately for each support before the draws. No estimate is conditional on the success of another sequence. This replaces a sum over the lengths of the sequences by one charge per sequence. It applies also to the small groups of [the pack estimate](pack-rank.md) with its fixed group of starting coordinates. The product over groups there has the same doubling identity, averaged over nonzero starting coefficients.

## Tests retained

Keep the public tests of the combined comparison and its two-copy variant except for the deletions below. Keep the specialization, nonvanishing, low weight independence, image and basis tests, including all necessary conditions on the fixed lists. Retain the tests of the 128 public position weights in the [edge argument](graph-count.md). For the old pack weights and the larger groups require just the distance bounds already used, with the same parameters. One may test the integer minimum distances instead of the intermediate means. They are implied by the corresponding successful sequences.

For the old weights charge `3·12·2^-13` by the stopped estimate in place of `3·12·17·2^-13`. For the larger groups charge `15·4096·2^-26` in place of `15·17·4096·2^-26`. The powers of two and extra factors here are those in [the combined count](compressed-batch.md#public-tests-and-their-cost). All these tests use only the tape and fixed lists. For example the first family can be checked by enumerating nonzero binary characters over up to twelve labels. This could take exponential time.

## Events used only in the proof

In a comparison one may sample each fresh uniform call as two independent uniform inputs and an independent fair switch between them. The two inputs are given as side information in that comparison and then discarded. The implementation needs only one fresh input. The tape filter must not inspect either representation. No other part of the execution consults the unselected input. Use this representation jointly for the order and call comparisons.

Make the following changes to [the rank estimate](graph-count.md) and [its calculation](compressed.py) with `--fresh`. All the exceptions below are paid in the distance, with cost at most their probability. The fresh pairs and the tape can be coupled identically before comparing the conditional laws. Thus these probabilities need no normalization by the final pass rate at this step. They may even be bounded before restricting the query positions, as the draws used for them are independent of the positions.

1. For the small groups, for support of size one at split 6 charge 147 bits in the doubling estimate. Use 150 bits for size one at all other splits. Use 160 bits for larger supports. Take the better of the small and large estimates in advance using these parameters. Charge at most `4·12(2^-147+10·2^-150)+44·4096·2^-160`. This counts both endpoints and both slot sets, at most eleven splits, and uses the stopped estimate.
2. For the final passage from the expected inverse rank to the simultaneous rank bound per support take 160 bits in **both** estimates. Charge `68·4096·2^-160`. This gives one event on the tape and the fresh pairs. The choices of the small or large estimate and the optimizing start are deterministic.
3. Use the short lists and weighted covers of the pack estimate in the proof only. Their exceptional mass costs at most `12(4·20·2^40+11·1280·2^14)/q`, where `q=2^192`. The four list lengths are 12, 20, 11 and 18. The scalar on the old segment is affine in that coordinate, so the minor degrees are at most the list lengths. These tests evaluate probabilities over full input lists in the proof. They are omitted from the actual rejection rule.
4. In the edge argument charge `12·2^38/q` for the segment event in place of `12·2^85/q`. The probability of zero before taking the fourth root there is at most `2^-86+2^-38<2^-36` off the exception. Use `2^-9` for the probability of zero in the graph estimate in place of `2^-21`. This is still simultaneous in the edge coefficients, by the four-corner calculation.
5. Do not test the sum of inverse powers of ranks. On the events outside the exceptions the modified margins in the count are 472 for the term without a product comparison, 417 for equal parity graphs and 5571 for mixed graphs. The same count gives expected sum below `2^-360` for each of at most `2^12` terms, **with the indicator** of the good events and any other required tape tests. For each term the expectation of its half square root is at most `2^-181` by Cauchy-Schwarz. Sum by the triangle inequality. The charge for the call comparison on these events is below `2^-169`. The estimate concerns the joint law with the tape and the two candidate inputs per position, averaged over all of them. There is no claim concerning every single passing tape.

The factors in the count require attention. For example, in the small estimate with `n` slots, `g` groups, `s` active labels, `2^j` starting groups and initial estimate `d`, the new saving before the correction is

`(g/2^j)(d-2-c) - 1 - 192s - 160`

where `c` is the charge of item 1. In the large estimate take the former saving before the support count and subtract `192s+160`. Use 576 for the linear correction on the left and the right bound `192(58s-35)`. Both endpoints on a split must be counted together as before. The certificate checks the rank margin at the interior bend as well as the endpoints. The total exceptional charge in items 1 through 4, even allowing `2^-170` for the ratio coupling, is below `2^-139`.

## Combining with the bus and openings

The comparison on the order bits is already averaged over the fresh pair choices and the tape with their indicator. Use its bound directly. The mass is bounded by

`8·2^-170 + (7·7+11+3·15+3)·2^-192`.

There is no need to guarantee success for one particular fixed random list. The fixed pairs on the linear sets, the advice specifying the spaces, and the real private calls are still fixed before the tape. None of the pair differences in the rank estimate are differences of the hidden calls.

The order of comparison is unchanged. In particular all extra read terms are removed before the order analysis, and the products and affine information on the order bits are replaced before the call comparison. On the retained tests one can apply the simulator without knowing any of the fresh chosen inputs. On an exceptional draw in the proof the two conditional views can simply be charged distance one.

The [budget](budget.py) with `--fresh` uses these direct costs, the usual `2^-140` and `2^-150`, and the same native allowance. The sum of the other losses in the pass probability is now less than 0.101. Using the looser 0.11 in the calculation gives at least 0.063 per trial under coverage. With 1536 trials the unconditioned comparison costs less than `2^-128` even using the trial cap as a multiplier. Under coverage the exhaustion probability is below `2^-136` and the combined allowance remains below `2^-134`. These changes do not place a time bound on finding the fixed lists or checking the remaining weights.
