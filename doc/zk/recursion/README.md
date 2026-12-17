# Research on one wrapper

[Continue the work](HANDOFF.md) with the current proof obligations and build instructions.

[Read the illustrated guide](output/pdf/leanvm-wrapper.pdf) in the local workspace. To build it with ReportLab and the Lato fonts, run `python3 -I -B doc/zk/recursion/guide.py --timing 'Research prototype'` on a build host. The [measurements](checks.md) give the sample, machine and command.

See [what changes in the guest and prover](integration.md) and [current research status](status.md) for what works, the current gaps and the next directions. The [current finite comparison](routes.md) uses a [single schedule](single.md), [mixed query positions](mixed.md), [certified public lists](certificate.md) and [bounded selection](light.md). See [the prototype](prototype/README.md) and [timings](checks.md#average-over-48-retained-proofs) and [Lean statement](lean.md). The rest of this page concerns the smaller, conditional construction.

The [smaller batch theorem](compressed-batch.md) addresses the whole hash vector with different hints and a batch of `2^22` calls. The earlier [larger batch](batch.md) uses `2^23`. Both are paper results for the batch equations. Neither discharges the condition for the 4096 calls below.

**Conditional theorem, under the batch condition below.** This is a research draft under review. I do not have a proof of the condition for concrete Keccak. The condition concerns one visible part of the proof. It is extra to the two assumptions in `formal/LIMITATIONS.md`. In particular the argument does not establish statistical zero knowledge under those two assumptions alone.

The construction uses one ordinary leanVM proof of a run that verifies the hidden proof. Its coins come from fresh nondeterministic hints. There is no second proof format, verifier or guest proof system. The verifier diff is **0 lines**. The construction changes the guest program and the honest sampling rule. It is not a claim about the privacy of ordinary proofs.

## Statement

Fix a legal child bytecode, public input, child shape and rate. Use a [fixed-address verification schedule](schedule.md) that fits [this layout](placement.md). The witness is any accepted native child proof for those data using concrete Keccak. Let the published execution use a native random permutation and let every guest call use the concrete permutation, as in the question. The observer is classical, makes at most `2^32` forward or inverse native queries, and otherwise has unbounded computation. Fix the statement, witness and auxiliary data independently of the native permutation. The simulator can program that permutation. The comparison includes the observer's oracle replies.

There is an explicit simulator from the public data with the following property. Under the batch condition with error `ε`, the statistical distance of real and simulated views is at most `ε + 2^-145`. In particular `ε ≤ 2^-129` would suffice for a `2^-128` target. The sampling failure probability in the independent challenge experiment is below `2^-250`. The oracle and field estimates below account for the change of experiment. Soundness uses the existing execution guarantee and the deterministic readout of an accepted child. For claims about the child's own soundness retain the recursion assumption.

The size restriction on the schedule matters. No step claims that an arbitrary child admitted by the existing verifier fits this particular wrapper. All circuits, counts, choices of rows and memory addresses must be fixed independently of the child proof bytes. The published program need not itself fit in another copy of this layout.

## The batch condition

Write `c` for a native challenge tape conditioned on the [public tests](tests.md). In particular this is not a tape sampled by the guest. Write `r` for the ordered list of concrete permutation inputs used in checking a particular accepted child. Include the initial permutations and every path hash. Let `r₀` be the list of that length consisting of all-zero permutation inputs. In both lists append `d` independent uniform 1600-bit inputs, where `d = 4096 - length(r)`. Use the fixed modes and the same public column data for both lists. Neither list needs to represent a valid computation for the following finite map.

Evaluate the following vector `B_c` on the resulting list of 4096 calls.

- Evaluate the `KECCAK` table columns at the terminal point of the table sumcheck, including its virtual input and output words.
- Evaluate that table's one literal-row share `R` from [the calculation](calculation.md).
- Produce the scalars of `verify_keccak` in `crates/verifier/src/keccak.rs` for those calls, using the fixed challenges and honest round polynomials. Include the initial committed-output scalar, each product polynomial, sumcheck and terminal triple, and the final reduction to 64 slices.

These quantities concern only a batch of trajectories and public data. The vector does not include any bus product, instruction outside that table, commitment digest, Merkle leaf, WHIR message or bytecode evaluation. Write `N_c(r,y)` for the number of dummy input lists producing vector `y`. The **batch condition** is the single inequality

`max_r E_c sum_y |N_c(r,y) - N_c(r₀,y)| ≤ 2 ε · 2^(1600d)`,

with the maximum restricted to lists from accepted children of the fixed public statement. One can restrict it further to just the witnesses in a given application. It does not require any individual scalar to be uniform or the states in successive rounds to be independent.

### Why this condition, and what would be weaker

The complete challenge tape used here consists of challenges, including the chunks used for queries, that a native observer can obtain by running the verifier. The three parts of `B_c` can also be read. For `R` use the different table heights and the polynomial evaluations in [the calculation](calculation.md). For the others use the proof itself. The distance of this projection in the two independent-tape experiments is **exactly** the left side divided by `2·2^(1600d)` for that witness, by counting. Thus this inequality is necessary at the same error for the stated zero-input simulator in that experiment. Projection cannot increase statistical distance. The other direction, passing from this projection to the complete proof and the observer's oracle access with small loss, is the substance of the argument.

There is no claim that zero inputs are the best possible reference for every simulator. More generally, for any efficient public sampler of the joint tape and batch vector one can use that law as reference in the same comparison, at its joint distance from the true law. Discard malformed outputs by a fixed rule. The simulator below is a common randomized computation on this data. Conversely any efficient full simulator gives a public sampler of this projection by applying the observer just described to its output. Thus existence of a good public sampler for this projection is necessary and sufficient up to the small comparison error. Simply bounding pairwise distances, without giving such a sampler, would leave a simulation problem.

### An equivalent test using quadratic forms

The batch condition has an exact finite expression without constructing histograms of proofs. For each dummy slot pick two independent uniform complete inputs. Choose one with a fair independent bit. Conditional on the pairs, every bit of every state in that slot is affine over `GF(2)` in the one choice bit, regardless of the permutation. At fixed challenges each coordinate bit of `B_c` is a polynomial of degree at most two in the choice bits. The table has fixed flags. The pack products are quadratic, the pack, segment and local sumchecks fold linear arrays before multiplying two entries, and the three evaluations and the final opening are linear. The weights passed to the next layer depend on challenges, not on the claimed value. One must use the honest polynomial sums here, without multiplying previously sent messages as independent data.

For each binary output character `λ` let `Q` be its scalar quadratic test on these bits. Write `Q(x)+Q(0)` for its zero-constant part and `P` for the polar form `Q(x+y)+Q(x)+Q(y)+Q(0)`. The squared signed character mean is zero if the zero-constant part is nonzero on the radical of `P`, and `2^(-rank P)` otherwise. Indeed square the mean and substitute `(x,x+h)`. Averaging over `x` leaves only the radical, on which the zero-constant part is linear. The sign, when needed, follows by splitting off hyperbolic pairs or directly summing the finite quadratic. Average the **signed** results over pairs to obtain `b_c(r,λ)`. By orthogonality the exact same condition is

`max_r E_c E_y |sum_λ (-1)^(λ·y) (b_c(r,λ) - b_c(r₀,λ))| ≤ 2 ε`,

where `y` is uniform over all binary vectors of the output length. This is an identity, not evidence that the bound holds. Summing differences of signed coefficients matters. Verifier identities force correlations, so a test for uniformity of all individual messages together would be false. No analysis or experiment on the round function is used here.

## Proof of the reduction

1. Expand the child and run its checks as in [the schedule](schedule.md). The deferred bytecode evaluation is checked privately. Use the independent dummy instructions and memory fills in [the placement](placement.md). On each rejected native tape use new hints. The verifier reads the ordinary bytes.
2. In the independent-tape experiment fix the calls, real and dummy, and all other child data. The [calculation](calculation.md) identifies sufficient measurements of the execution. [The fold estimate](fold.md) and [unused memory](passive.md) replace the low bus messages, the first opening and all remaining effects of the seven unused sectors. Their only dependence on the other sectors is through identified measurements. [The active sectors](active.md) replace those measurements. Both comparisons use the elementary [field estimates](estimates.md). These comparisons are uniform in the fixed calls. In particular they do not condition the hash inputs on the success of a witness-dependent rank test.
3. What remains is one randomized computation from `c,B_c` and public data. Sample the products and evaluations as specified in the comparisons. Reconstruct the bus, table messages and opening using their identities. Use the supplied hash vector for its share, terminal columns and reduction. Ring switching is deterministic from the slices and challenges. Form all subsequent WHIR data from the sampled `G`. None of these steps tests whether the zero-input calls correspond to a child. The simulator never runs a guest with programmed challenges.
4. Replace the batch data by the zero-input experiment. This costs at most `ε` by the condition and contraction of statistical distance under a common computation. The simulator can sample these data using only public inputs, the real permutation algorithm and uniform dummy inputs. Finally apply the [native oracle argument](oracle.md) to supply all digests and native answers. Its error budget includes the preceding algebraic comparisons. This proves the stated upper bound, subject to the batch condition and the stated schedule requirements.

## Why adding layers is insufficient by itself

For a Markov transition, the largest distance between two rows bounds the contraction factor of total variation. The [Lean proof](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Contraction.lean) also covers preservation by a common subsequent computation. For a chain the state must include everything passed onward, including public data and any shared randomness. If the real transitions have a common upper bound `η` the pairwise bound after `k` steps is `η^k`. A bound of one half gives only three bits in three steps. Two steps need `η ≤ 2^-64` for that calculation alone to reach 128 bits. The programmable native tape is available only at the outermost step. A theorem about it cannot simply be iterated for the concrete inner transitions.

In particular a public deterministic map of the child with different values on two witnesses gives distance one between those two views, regardless of other hints. A visible unaltered deferred point would have exactly this problem whenever it differs. The program in the schedule discharges it inside the run. It does not add an option to skip a check.

## Checks and limits

See [the record](checks.md) for resource costs, checks, gaps and corrections to the proposed reasoning.
