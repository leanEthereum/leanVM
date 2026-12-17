# Private retries when a public event is rare

**Candidate argument under review.** The aim is to remove the public rank assumption from the finite theorem. This note treats the native permutation. A separate argument must still fit the algebraic masks into one execution, check their error and give the required pass probability. All probabilities here are for the ideal permutation of the published proof. No guest challenge is chosen by a simulator.

## One trial and two trials

Write `Q` for the uniform native permutation. Fix the statement, a valid child, the public shape and all auxiliary information independently of `Q`. Condition also on any choice of guest made independently of `Q` and the child. The observer has at most `2^32` classical direct queries to `Q` and its inverse in total. We can run it after the proof with its original order of requests for the proof and for oracle replies. The real sampler does not use the observer's answers.

A trial at fixed `Q` has fresh private coins. Write `θ(Q)` for its success probability. In the comparison with an independent challenge tape let `p>0` be the success probability before the extra collision checks below. Use the honest algebraic messages for now. For each observer event write `m` for its probability in the one retained comparison trial, including answers from the comparison permutation. Let `f(Q)` be the conditional probability of success and this event in one real trial. We need the following two estimates for every such event, including the sure event.

`|E f / p - m| ≤ δ,     |E(θ f) / p² - m| ≤ δ.`

In the second experiment run two independent trials against the same `Q`, require two successes and give the observer only the first proof. Neither experiment pays for all the coins of a long sequence.

Set `y=θ/p`. For `θ>0` we have the exact identity

`f/θ = 2 f/p - θ f/p² + (f/θ)(1-y)².`

Use `f/θ=0` at zero. The identity still holds since `0≤f≤θ`. Taking the sure event above gives `E(1-y)² ≤ 3δ`. Thus the subprobability of a retained successful view in indefinite private retries differs from `m` by at most `6δ`. The probability of `θ<p/2` is at most `12δ`. With `T` trials, the failure probability is at most `12δ+exp(-Tp/2)`. Including a failure symbol, distance to the retained comparison experiment is at most `18δ+exp(-Tp/2)`. Indeed the probability of any event on success by the cap is at most its eventual-success mass. Its probability on failure is bounded by the whole failure probability, even if the observer receives further oracle answers. This gives the upper bound on the difference. Apply the same argument to the complementary event for the other sign.

The comparison sampler can draw the public restriction directly. This is important when `1/p` is large. The algebraic comparison is made **once**, after this argument. It is enough to bound the errors given the public restriction in the independent experiment.

## A restriction for the first query

For stack log 30 and rate log 4 use the 57 initial positions in the 28-bit domain. Put `I=[2^17,2^20)`, `a=7/2048` and `r=a^57`. The first nine challenges supply six windows of 28 bits each. The tenth supplies three. Require every position to be in `I`. We target `p≥r/4>2^-469` after the other independent tests. Use `T=2^480`. Require in particular that the two linear forms giving the global out-of-domain value and the first WHIR out-of-domain value together have rank six over `K` on offsets 64 and 65 of the last unused memory sector. Also require rank three for the lane fold on the three limbs of that sector at every offset. These tests depend only on challenges. At fixed challenges the two values are linear on unused words, even though the messages before them depend on the commitments.

For the joint rank, specialize the low bit of the two evaluation points to 0 and 1 respectively and the others to the bits of offset 64. At the global point the remaining three limb weights can form a basis by the lane factors, and at the WHIR point they are the three lane fold weights. The two sets of lane coordinates are independent. The resulting matrix is block diagonal with invertible diagonal blocks. The two triples can use the same choice of lane coordinates. This gives a nonzero determinant polynomial on the base coordinates. Its degree is at most `6·30` since one row uses a product of at most 30 linear factors. Include its failure in the other public tests. In the implementation one must use the order of coordinates in the actual claims.

## Checks by the honest sampler

Use the smallest nonce with at most `2^25` tries at each grind. Count transitions at distinct 1600-bit inputs to the native permutation, including those needed to compute the bytecode IV, padded hashes and failed nonces. A repeated lookup of the same input counts once. Use the bounds of [the native calculation](coverage.md#errors-including-the-native-interaction), fewer than `2^33` transitions for one trial and fewer than `2^20` duplex steps before the first grind. There is no earlier grind. A trial can stop once a check fails.

Reject the trial in the following cases.

1. Two distinct transitions have the same final 512 bits of output, an output has these bits zero, or two distinct transitions have the same first 256 bits of output.
2. The first duplex block agrees with the start of the bytecode hash or a first tree leaf. A pair hash differs at byte 64. A hash of a leaf of any later tree has at most three blocks. The fourth duplex block contains the first root.
3. More than 64 distinct transitions have a challenge whose first six windows lie in `I`. Call these transitions marked. Check the linear challenge map on outputs, irrespective of the use made of that transition.

These are private tests of the published prover's own native permutation queries. They use neither the internal rounds of that permutation nor any observation of a permutation inside the guest. They change no verifier. A prover can check only the prefixes needed for a decision before investing in the rest of a failed trial, with the same distribution.

## Distinct draws at the first query

It suffices first to work with independent uniform replies at unused inputs. For a fixed record of `n` distinct inputs the ratio for sampling a permutation instead is `∏_(i=0)^(n-1) (1-i/2^1600)^(-1)` if the outputs are distinct, zero otherwise. This holds at adaptive inputs as well. For an upper bound discard the distinctness condition. For a comparison keep it on records with distinct capacities. We use `n<2^35` even for two trials and observer queries. This multiplicative estimate on forward computations avoids an additive error divided by a small success probability. Arbitrary direct queries including inverses can be answered from the conditional completion of the permutation after that computation.

Expose the first trial `A` completely, then the second `B`. In each trial consider its ten transitions supplying the windows. The first of these is the **successful** nonce step. Within a trial passing the checks, these ten are fresh when reached. More precisely, in `B` this assertion applies relative to its own earlier inputs. Indeed a padded hash follows a path from zero by adding each message block to the previous output rate and keeping the last 512 bits. Distinct output capacities, none zero, determine the predecessor uniquely. A private duplex step after the three common blocks cannot be a hash step by the initial block test and the lengths of the other hashes. A duplex path does not visit a parent twice. Nonce alternatives at the same parent have different inputs and only the successful transition advances the state.

Consider first records where all twenty of the window draws are fresh globally. In one trial the following rule extracts a factor `r`, and in two it extracts `r²`.

- At a grind split the reply into the success bits in word three, the independent challenge and the remaining independent coordinates. First decide the success bits. For a fresh successful reply choose the six windows uniformly from `I`. For a failed nonce do nothing special. Discard a record using an old successful input for this first draw. The earlier unsuccessful trials carry no factor.
- Do the same for the next eight draws of six windows and the final draw of three. Discard old inputs at these steps. Use ordinary replies everywhere else. Stop a record that cannot lead to success. The factors per completed record are exactly `a^6` or `a^3`. The last nine draws occur consecutively with no intervening prover work.

We can now compare at ordinary probability scale. In the tree of padded blocks use common answers on common prefixes, and sample independent challenge tapes from the fourth duplex block on. Use the conditional window rule above. Roots differing at the fourth block give separate paths. Stop at any capacity collision, repeated output prefix at distinct inputs, failed separation of the first block, or equal first roots in the two-trial experiment. Up to these stops all private duplex steps are disjoint, by tracing predecessors. This includes paths of later trees, which are too short to reach the fourth block. A grind at an as yet unused parent has independent trials. The comparison therefore gives two independent tapes and executions as far as their algebraic messages and test decisions are concerned. Their padded hashes are in a common table. A public test other than the restriction need not be independent of the windows. We bound errors before those other tests. The factors for returning to relative probabilities are at most `r/p≤4` or `r²/p²≤16`.

Here and below a first leaf is the entire image of a leaf in the first tree. At a specified index it has 21 independent base entries from the seven unused regions, since even their prefixes include coefficient zero. Across trials their coincidence costs at most `2^-1344` for a fixed pair of indices, and within one tree the same bound holds since the degree-one coefficients also occur. In the absence of the stops distinct complete padded messages have distinct digests. Thus equal first roots require equal leaves at position zero or a stop. The first block separation uses the independent IV as in [the prefix argument](coverage.md#errors-including-the-native-interaction).

For the collision estimates each of at most twenty forced outputs puts probability at most `2^-239 a^(-6)` on any given 256-bit prefix. This uses the 17 grinding bits only once per output. Ordinary outputs, including other successful grinds, cost at most `2^-239` each. A failed nonce has independent challenge bits. At all other fresh transitions a mark has probability `a^6`. Even allowing twenty forced marks, more than 64 requires at least 45 others among fewer than `2^34` transitions. A union bound over the transition numbers suffices. These estimates apply as outputs are exposed, without conditioning on later tests.

## Hiding the second path from the observer

For the retained proof use the [native view](oracle.md#sampling-the-native-view) with the [larger layout](coverage.md#errors-including-the-native-interaction). First keep the actual algebraic messages. In the two-trial experiment the second independent tape and the computations using it have no visible outputs except for the decision to keep the record. In the tree comparison this decision depends only on that tape, after charging the extra stops and grind tails. Unobserved ordinary hash calls can be left unevaluated in the common table. The only new assignments that must be hidden are on the private duplex path starting with the second root.

The second first tree uses independent unused words even given all the first execution and both tapes. Until a full second leaf is hit, its complete leaf labels and then internal labels can be drawn separately. For any guess of the full message charge the 21 base entries, unioning over candidate indices. A hidden pair contains an independent 256-bit child label until one of the children is hit. Charge that hit first. Include the first execution's other computations among the guesses. Internal labels, repeated complete messages and guesses of the root itself have the same bounds as in [the tree experiment](oracle.md#why-this-order-works). A query of a strict prefix is allowed. A query starting partway down an unobserved path needs an unexposed capacity. The challenge and digest bits do not constrain these 512 bits. The same deferred sampling bounds inverse queries. Therefore one may drop the second path at the stated cost. The first path and all ordinary replies then have the same law as in the single retained comparison. One can keep the entire first tree in this step. The separate `2^-240` guessing estimate for the first proof is needed only when later replacing its hidden nodes for the simulator.

## A reused window transition

Fix the whole record of a successful `A`. Give unused inputs independent replies for `B`. We need an absolute upper bound on the probability that `B` succeeds with any window transition in the record of `A`. Here we have to divide a bound by `p`. The preceding comparison cannot justify treating this case as a collision before conditioning.

First suppose the successful nonce of `B` is fresh, but some later window draw is old. If the first old draw supplies six windows, the preceding fresh output must put its **last 576 bits** at one of at most 64 prescribed suffixes. Indeed `Sponge::duplex` overwrites the first sixteen words and preserves nine. The target must be marked. The first six windows of `B` already lie in `I`. For draw ten alone use the full record size and the first 54 windows. The total bound is

`9·64·2^-576 a^6 + 2^33·2^-576 a^54.`

There is no multiplier for the number of nonces. For any index of the first successful fresh nonce its success bits and all earlier failures are decided without the windows or suffix of this output. The events choosing the successful index are disjoint. For a later preceding output, decide freshness before drawing it. No other input is used between successive window draws.

It remains to treat an old successful nonce. Consider the main duplex path of `B` through this nonce, omitting failed alternatives. After any fresh step the next old step needs the last 576 bits of that fresh reply to be the corresponding suffix of a known input. Call this a return. There are at most `2^33` fresh outputs to try against `2^33` targets, even allowing failed nonce attempts and hash computations. Two returns cost at most `2^132·2^-1152` by exposing the two distinct fresh replies in order.

### One return

Before the first fresh step all private main steps must follow the prefix of `A`. Up to its first grind this prefix has no branches. Indeed a fourth hash block cannot occur below the initial three common duplex blocks. Later continuations of those private steps in `A` occur only on the same duplex path. The two scheduled paths have the same length through the first grind. Once at a common nonce parent, alternatives are distinct and never continue from a failed output. These facts also cover the case of no return below.

Suppose there is exactly one return before or at the successful nonce. Fix the length of the common prefix, the position of the last fresh main step and the old target for the successful nonce. There are at most `2^40·64` choices. There is no need to guess an entire old path. Trace back from the target along the record of `A` for the indicated number of old steps. At each step the preceding old output is unique by its last 512 bits. If any such predecessor is missing the choice is impossible.

Give the intervening fresh main steps independent replies, stopping on any unwanted lookup. In bounding the event above we may draw their replies in advance and ignore the checks that the corresponding steps really are fresh and the old steps really use the indicated inputs. This works by sampling an independent array by step number, separate from the unused replies for padded hashes. There is no grind among these fresh steps. All challenges up to the first grind are now specified by the indices, the old record and this array. None depends on the new unused memory. The last fresh step must give the 576-bit suffix prescribed by the first old step. The successful nonce input has exactly the first WHIR out-of-domain value with its observation tag followed by the nonce and its own tag. This follows from the 24 separate draws immediately before it in `verify_whir`. Thus the value is prescribed. It is uniform over `E` on the unused memory at these fixed challenges by the rank test. If the rank test fails the trial is ineligible. Integrate over the fresh array, retaining the prescribed suffix. This gives

`2^40·64·2^-576·2^-192.`

### No return

Then the main paths agree through the successful nonce. In particular the two roots and the two out-of-domain values used so far are prescribed by `A`. The prefix includes both halves of each digest and the observed values before the corresponding challenges. At these fixed challenges enforce the two linear equations on `B` first. This costs `2^-384` by the joint rank test. Conditional on both, all unused words outside the two solving positions retain their independent law. We may generate the two trees of `B` at the fixed folds with the oracle of `A` and fresh replies at new inputs. Dropping other requirements of prefix agreement gives an upper bound.

At position zero the first leaf has at least four independent unused words, hence probability at most `2^-768` of equality to its prescribed leaf. The second tree at zero contains the first 16 entries of the folded word `G`. The extension commitment encodes rows of 16 entries, and evaluation at zero takes the first coefficient. These 16 entries are independent uniform extension elements by the fold rank on unused words at offsets zero through fifteen. Neither solving position occurs here. The second leaf equality costs at most `2^-3072`.

Use both paths from position zero to the respective roots in `A`, of total length less than 60 nodes. No digest on the first path is on the second path. By the two uniqueness tests in `A`, equal digests would give equal final inputs and tracing back to zero would give identical padded messages. A pair has length 64 bytes and the two kinds of leaves have lengths 512 and 384. If two pairs were equal we could continue down their left children to unequal message lengths.

Charge `2^66·2^-512` for any fresh output of `B` matching the final 512 bits of an output of `A`. Absent this event, if the leaf is different and the root agrees there must be a fresh digest hit on the corresponding path. To see this, start at the common root. If the last step is old, output prefix uniqueness in `A` identifies the final input. Trace predecessors back using capacities. No fresh reply can start such an old suffix, and a successful `B` has no zero output capacity. This gives the same complete message, hence agreement of the left child when at a pair. Continue to the differing leaf. The two required hits must be distinct because the target sets are disjoint. The total no-return bound is therefore

`2^-384 (2^-768 + 2^-3072 + 2^66·2^-512 + (2^33·60·2^-256)²).`

In all three cases we bounded the probability of a subset of real two-success records. No independence of the two success indicators at fixed public challenges was used.

## Numerical allowance and scope

[The rational check](twice.py) uses a common `δ=2^-140` for both estimates. It charges the tree and grind errors before public tests with the worst factor 16. For a repeated window transition it gives the first successful trial at most twice its comparison mass, using the one-trial estimate. The bounds of the preceding section are then divided by `p` just once. With the cap, the distance due to selection is below `2^-135` and the honest failure probability is bounded by `12δ+2^-1024`. The later replacement of the retained first tree is separate and assumes the guessing bound at the new positions. The count uses no truncation assumption about the number of attempts needed on a favorable permutation.

The check also bounds the chance of the following extra restrictions given all positions in `I`. At most 14 are below `2^18`, at most 40 below `2^19` and all quotients by 16 are distinct. The two binomial tails and the pair union bound give joint probability above 0.959. This alone gives no claim about the rest of the test or the algebraic comparison. Even when all these requirements hold, the worst case cap here is far beyond an implementable proving budget.
