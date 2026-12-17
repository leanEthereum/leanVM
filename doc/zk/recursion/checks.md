# Checks, costs and limits

The source reference is leanVM `19c26904826cac2c5c32ba45cf6d981b83ad398a`, the local `main` when the investigation began. The working tree changed to a different project during the investigation. I left it on the checkout I found, kept research sources on the Mac and used the reference revision in a private directory on h3. No verifier edit is needed for the conditional theorem. There is no proof here that changing the protocol is unavoidable.

## Large diagnostic guest

On h3 the [large schedule](prototype/src/plan.rs) assigned 4864 public pairs and reserved 4096 private call positions. The two child proofs compiled to guests with the same public bytecode digest. The existing layout code returned stack log 30 and 61 lanes. Both runs in `--wide-execute` in release mode with eight threads completed. The executor asserts 7481344 cycles, 134217728 memory cells and no unconstrained reads. There are 540992 order choices at calls plus 512 for the auxiliary zero targets. This instance leaves 1985306 free active cells. The estimate on paper allows extra space for different growth patterns. The test uses the example pairs in [the builder](prototype/src/wide.rs), without a rank claim on them.

A separate h5 release run with `--wide-proof`, 24 threads and low memory mode produced a 240856-byte outer proof for the first child. The ordinary verifier accepted it. The stats were 1018167296 committed entries and table heights 131072, 1048576, 2048, 2097152, 8192 and 4194304 in ISA order. The tracing spans gave 10.8 seconds to build the layout, 3.94 seconds for the large hints, and 32.3 seconds for the prover, of which 4.10 were execution. This is a single measurement of the diagnostic driver. It excludes the cost of finding the required public pairs and of testing all the conditions.

A second run used `--wide-both` on h5 with 40 threads. Both proofs verified. [The transcript replay](prototype/src/tape.rs) matched the bytecode points, scalar offsets, first grinding condition and every index reported by the ordinary verifier. Both lists passed the new query restriction and returned rank 3648. Each of these two proofs used the diagnostic pairs. This run checked the bytecode digest equality again.

| Witness | Bytes | Layout | Generate hints | Prove | Verify |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 241976 | 10.8 s | 4.00 s | 28.3 s | 1.40 s |
| 1 | 240792 | 9.72 s | 3.38 s | 28.4 s | 1.40 s |

The [finite sampling draft](probes.md) has a 593-row allowance. The release driver on h3 passed Clippy with warnings denied, both compact proofs, the small filter test, all three slot counts and both executions with the new allowance. The new layout assigned 6076 pairs and left 594398 active cells free in the example. It used 2404608 pair choices and 541504 order bits including the auxiliary ones. Both executions had zero unconstrained reads. A run of `--wide-both 593` on h5 with 40 threads gave the following results. The verifier accepted both proofs. The query test reported full rank and passed the cutoff on both. This is still a layout diagnostic with example pairs and excludes the public list search, tests and retry costs.

| Witness | Bytes | Layout | Generate hints | Prove | Verify |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 240984 | 11.0 s | 4.03 s | 27.5 s | 1.41 s |
| 1 | 240600 | 9.80 s | 3.40 s | 28.4 s | 1.41 s |

### Weight tests for the large guest

`--wide-ranks 593` passed on h3 in release mode. This check draws the extension challenges and chooses one query each in `[2^21,2^22)` and `[2^22,2^23)`, with the remaining 55 in the previous high range. The run gave the following binary ranks.

| Matrix | Observed | Required |
| --- | ---: | ---: |
| Word coefficients | 3648 | 3648 |
| Count swaps with terminal and two bus residues | 4224 | 4224 |
| Both orientations of the base sets | 6528 each | 6528 |
| Two copies of the path grid with separate base rows | 24192 | 24192 |

All 6144 other coefficient sets in the example had rank 192 times the number of labels. The full rank on a subset of the grid sufficed. Repeating two of the twelve layer profiles reduced the first set to rank 2112. The tape with a segment in the base field failed. The duplicate quotient test failed as intended. This tests actual positions and public scalars only. Testing a list of examples says nothing about whether their images span the required spaces.

On h5 a fresh run of `--wide-both 593` gave two valid proofs with full word ranks. Neither query list met the restriction. A separate run of `--wide-filter 593` then exercised retries on both children. Every proof in the table was accepted by the ordinary verifier. The query restriction, full segment degrees, count, base edges and joint grid tests passed on all three. On the first attempt with child zero coefficient set 1237 reached rank 191 on 208 positions. This attempt was discarded. Only the weights listed here were tested.

| Witness | Attempt | Bytes | Coefficient sets passed | Prove | Verify | Test weights |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 241880 | 6143 | 27.8 s | 1.42 s | 5.27 s |
| 0 | 2 | 240888 | 6144 | 26.3 s | 1.42 s | 5.38 s |
| 1 | 1 | 241368 | 6144 | 28.2 s | 1.41 s | 5.32 s |

### Further arithmetic and opening checks

The release tests of `--wide-layout 593` on h3 passed with a synthetic tape per child. [The opening code](prototype/src/endpoint.rs) checked all 1023 runs using [the truncation test](opening-endpoints.md), and compared a direct computation at three indices with the separated formula. A zero ring map failed. The identity map passed. [The arithmetic tests](arithmetic.md) included 40 matrices of 91 rows, the pointer matrix for 512 order bits, the 132 local positions, the unused half, 256 additions and 80 triples per operand and residue. The address check rejects a constructed bad value at address 557. The code also checks rejection of a zero relative trace and a repeated degenerate field point. A synthetic run with `--wide-ranks 593` also gave rank 384 in both secondary count tests. The implications of these additional tests await independent review.

With the existing prover field for elimination, the arithmetic trace on h3 took 0.66 to 0.69 seconds per successful synthetic run. Before this change it took 8.2 to 8.3 seconds. The fast rank code agreed with the original elimination on synthetic matrices of orders 1 through 20 and on copies with a repeated row. The separate two-stage ring calculation still checks its result at three actual indices.

A new h5 run with `--wide-filter 593` and 40 threads used the combined checks. The verifier accepted every trial. The first witness passed on attempt one. For the second witness attempts one and two each had one query below the cutoff. Attempt three passed. All four had rank 3648. Each accepted list gave ranks 4224 for the initial swaps, 384 for both secondary sets, 6528 in both base orientations and 24192 on the grid. All 6144 other sets and the memory tests passed on those attempts.

| Witness | Attempt | Bytes | Prove | Verify | Test call weights | Test memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 240824 | 28.6 s | 1.41 s | 5.36 s | 0.675 s |
| 1 | 1 | 240216 | 28.3 s | 1.44 s | 9.45 ms | skipped |
| 1 | 2 | 241336 | 26.5 s | 1.46 s | 9.38 ms | skipped |
| 1 | 3 | 240664 | 26.4 s | 1.41 s | 5.32 s | 0.666 s |

These extra checks still do not test the directions of the example pairs, the public advice, or every nonvanishing or weight test in the paper. No implementation of the full rejection rule or the simulator follows from this run.

## Prototype

[The driver](prototype/) builds a child whose witness is a bit, proves it for each value, lowers the existing verifier equations to the guest ISA for its public shape, and proves that run. The parent checks the deferred child bytecode evaluation privately. The verdict on all proofs uses `verifier::verify_execution`. The guest has no new proof format. It specializes the equations to a fixed shape. It does not use the shipped aggregation guest unchanged.

The h3 release run used the experimental prover and inverse rate 16. For both bit values it checked the same padded guest IV and the stack geometry. Both padded proofs verified. The sizes observed were 212232 and 212904 bytes. The two lengths are possible with a fixed table shape since the Merkle paths are pruned.

| Item | Child checking before padding | Padded run |
| --- | ---: | ---: |
| XOR | 94647 | 131072 |
| MUL | 86723 | 262144 |
| SET | 264 | 2048 |
| DEREF | 0 | 2048 |
| JUMP | 4510 | 8192 |
| KECCAK | 2500 | 4096 |
| Memory cells | 216868 | 67108864 |

Each padded run has 409600 cycles and 275425280 committed base field words. The layout has 33 occupied lanes and stack log 29. The driver supplies fresh advice in 59531087 word locations, including all seven passive sectors. Some words contain one or two random limbs. The program uses the host random device as its source of bytes. The mathematical experiment uses independent uniform bits.

The figures are per trial. A separate h3 release run included the public tape filter, using fresh hints each time. On bit zero the filter accepted trial 11 with 212584 proof bytes. On bit one it accepted trial 3 with 212168 proof bytes. Both accepted proofs verified. All twelve discarded trials also passed the native verifier. Public replay checked the first query indices against the readout at every trial. In the independent experiment the paper bound is at most 6.25 trials on average, so the expected cycle count is at most 2560000. Cycle counts do not include the cost of encoding a stack this large. The first Merkle tree alone has `2^27` leaves and needs four permutation blocks per leaf. A time for an ordinary recursive layer is not a time for this layout. A diagnostic run on h3 with 16 threads and `BENCH_TRACING=1` reported 19.6 seconds in the `wrapper_trial` span, including 2.34 seconds for fresh hints, 16.6 seconds for proving, 39.9 milliseconds for native verification and 358 milliseconds for the filter. The first commitment and the next two commitment spans in proving accounted for 5.03, 4.86 and 1.20 seconds. This trial passed on bit zero with 212264 bytes. This is a single trace, without initialization, layout generation or a retry. It gives no few-second bound.

The driver exercises a specific child. It does not establish completeness for every shape, prove correctness of the lowering pass, give a simulator for genuine Keccak, test a programmed oracle or measure a statistical distance. The zero-input experiment and the public tape sampler of the [conditional theorem](README.md) are paper algorithms. A public child for which finding a witness is easy is suitable for checking byte and instruction handling. Its two accepting runs do not show privacy for a hard relation.

## Proof checks

- The [two-query calculation](splits.md) passed in release mode on h3. On 24 threads `--rank-signatures` used 35.8 seconds for the two rounds together. `--confirm-signatures` used 116 seconds for the other bit-4 representatives and a different elimination. The separate `--high-ranks` check returned rank 64 on all 520192 high groups in the 128-column test at shift nine. Neither implementation is verified in Lean. These counts leave the rank probability on 57 queries open.

- Built [Probes.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Probes.lean) on h3. `uncovered_count` bounds the number of probe tuples missing the image of **any** combination of rank at most the tuple length. Dividing by the number of tuples gives `n dim(A) / |E|` for `n` probes and coefficient space `A`. `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for `probe_step`, `probe_growth`, `probe_covers`, `probe_loss`, `probes_loss` and `uncovered_count`. The h3 build took 9.1 billion instructions with the inclusive bound and 9.0 billion with the strict bound. I checked the axiom report for both.

- Built [Pencil.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Pencil.lean) on h3. The eigenvalue proof controls the number of exceptional scalars and the kernel image at maximum rank. Averaging over lines gives the exact counting inequality for one probe. `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for `pencil_onto`, `pencil_kernel` and `pencil_loss`. The module used 6.3 billion instructions.

- The eighth independent review covered [early.md](early.md) and [probes.md](probes.md). It found no blocking flaw under the stated conditions. I clarified rejection on either subfield test, made the linear section explicit, split the mean trial estimates and tightened the assertions in [budget.py](budget.py). The h3 checks pass at 492, 527 and 593 rows per label.

- Built [Eligibility.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Eligibility.lean) on h3. The distance bound includes zero probability of eligibility. The exhaustion bound retains a separate dependence on that probability. `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for each of `tv_mixture`, `pass_step`, `pass_lower`, `tv_retry_eligible` and `reject_retry_eligible`. The module used 2.9 billion instructions. These statements concern independent trials.

- Ran [probes.py](probes.py), [combined.py](combined.py) and [budget.py](budget.py) on h3, the last two with `--probes`. The new sample exception divided by `2^-144` is below 0.57. The count allows 6197 sets, 48880 right slots and 135642 spare active cells. The final upper bound divided by `2^-134` was below 0.794. This is the calculation in [the finite sampling draft](probes.md). It does not test coverage.

- Ran [responses.py](responses.py) and the layout and error scripts with `--responses` on h3. The count gives 527 rows per label, 5405 sets, 213616 unassigned right slots and 957666 active cells free. The bound on losses from exceptional projections was below `2^-139`. This checks the arithmetic of [the recovery proposal](responses.md), without evaluating concrete round data or producing a list of advice.

- The h3 release driver ran `--early-ranks 1024` once with fresh OS bytes. All 1024 lists had binary rank 3648. The numbers of positions below `2^22`, from there to below `2^23`, and at least `2^23` were 459, 951 and 56958. The same test rejected a deliberately repeated column of query values. The sampling rule uses independent words with rejection of small indices and already used quotients. This gives the conditional uniform list in [the earlier range](early.md) in the ideal independent random byte model. Under that model and with correct arithmetic the probability of passing every test if the rank probability is at most one half is at most `2^-1024`. This describes a randomized test. It supplies no unconditional theorem on the matrix.

- Ran [early.py](early.py), [combined.py](combined.py) and [budget.py](budget.py) on h3 with `--early` for the last two. The forty multiplication witnesses, layout, native bound and retry estimates pass. Reran the same joint scripts at their defaults and with `--fresh`, `--bands`, and `--cut`. Also reran [rank.py](rank.py) and [wide.py](wide.py) with the old multiplication pattern.

- Built [Retry.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Retry.lean) on h3 with 3.4 billion instructions. For independent attempts with a common rejection probability, taking the first success scales total variation exactly by the mean number of trials, including the shared failure symbol. `#print axioms` gave `[propext, Classical.choice, Quot.sound]` on each of `reject_bounds`, `reject_retry`, `retry_some`, `trials_bounds`, `trials_mul`, `trials_le_inv` and `tv_retry`. This does not address correlations due to the shared native permutation.

- Built [Squaring.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Squaring.lean) on h3. The three theorems `mean_extendScores`, `reaches_mul_le` and `mean_reaches_le` prove the identity for a common multiplier and the single failure bound for the whole sequence. `#print axioms` gave `[propext, Classical.choice, Quot.sound]` on each. The module used 3.1 billion instructions. The theorem starts with an expectation bound for the initial scores. The application to the public field weights is on paper.
- The seventh review covered the [three-round cut](cut.md) and the changes to the grid, acceptance rule, shared rows and large group count. The draft now separates two marginal failure charges from events involving their random coordinates. It distinguishes the mean comparison on accepted tapes from uniform bounds on individual tapes. In the h3 run with `--cut` the uncharged and charged margins were 572 and 654. The size check gave 4985 sets, 92704 free positions on the left, 300976 on the right and 1503158 unassigned cells. The budget used 3906272755712 native transitions at the cap. No count here evaluates the probability of words coverage.

- Ran [compressed.py](compressed.py) and [budget.py](budget.py) with `--shared` on h3. The margins are 472 and 1260. The code in [shared.py](shared.py) rounds the costs up, the hit probabilities down and the savings down. The bound for 1536 trials uses less than 0.963 of the unconditional comparison allowance and less than 0.879 of the comparison allowance under coverage.

- Ran [compressed.py](compressed.py) and [budget.py](budget.py) with `--fresh` on h3. The margins are 472, 417 and 5571. Using 1536 attempts, the upper bounds divided by their respective targets of `2^-128` and `2^-134` were below 0.945 and 0.867. The latter requires coverage. The first check at 2048 attempts and the older pass bound exceeded the budgets, so both the trial count and the pass estimate matter. The new comparison is [on paper](fresh.md) and awaits review.

- Ran `--high-ranks` in the h3 release prototype. The [exhaustive counts](base.md) cover all 31744 and 3968 eligible high quotients for shifts 1 and 4. The supplementary [calculation](base.py) uses exact fractions. Its rounded upper bounds are 24408 and 94428 per million. The comparison needs much more space than the current layout.

- Ran [combined.py](combined.py) and [budget.py](budget.py) with `--bands` on h3. The two copies occupy 128800 positions. The checks include the high index permutation, the required singleton and pair positions, the intersection size bounds, the split between the two halves in each reserved pool, the 6101 coefficient sets and the numerical charges. There are 76336 spare positions on the right. These checks do not establish the symbolic rank argument or either remaining base field probability.

- The fixed public rank check used a single fresh run of `--grid-ranks 256` after the exploratory 64 draws. Count a run as successful only if all draws have all three ranks. For independent uniform draws with the stated restrictions, if coverage is less than one half the chance of recording a successful run is at most `2^-256`. This is the false certification probability of a randomized test, not a proof of the numerical rank hypothesis. The program uses OS random bytes and stops on a degenerate field draw. A stopped run also fails the check. On h3 all 256 draws gave 3648, 3648 and 15168, with 16384 columns used in the third matrix. No run was repeated.

- Built [Bilinear.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Bilinear.lean) on h3. The formula can have a constant, an additive term and a biadditive map evaluated on the diagonal. The disclosure must be additive and onto. The final upper bound on four times squared distance is the sum of reciprocal sizes of the images of the polar maps with only their shift restricted to the disclosure kernel. The build recorded 6.5 billion instructions. The theorems `bits_cancel`, `quad_diff`, `quad_affine`, `parity_eq_one`, `flat_iff`, `flatCount_eq`, `polar_card` and `tv_bilinear` each gave `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

- The sixth review caught an omitted joint test on two secondary bus columns, the order of the paired comparisons, and the counts of the later trees. The placement now includes both joint tests and uses the reserved addresses for the six multipliers. The reconstruction adds the count contributions before forming the whole terminal columns and literal share. The later tree depths are 27 through 23. With that correction [budget.py](budget.py) on h3 uses 5433133629440 possible native transitions, below `2^43`. The budget for rejection and the two claimed error bounds still pass. The reviewer found no further material error in the projection, rank correction, placement or retry arithmetic under the cited lemmas.
- Built [Binary.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Binary.lean) on h3. It derives the orthogonality condition from the binary mask family. The build recorded 3.9 billion instructions. For `bitSign_add`, `parity_add`, `parity_add_mask`, `parity_square`, `parity_cancel`, `parity_orthogonal`, `parity_quadratic` and `tv_binary`, `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for each.

- Ran [combined.py](combined.py), [compressed.py](compressed.py) with `--wide` and [wide.py](wide.py) in the h3 directory. After adding a joint test on the bus and label zero in each nonzero slot, 9184 positions remain on the left, 33104 on the right and 119658 memory cells are unallocated. The three margins in the count were 472, 1430 and 10625. In a separate h3 release experiment, `--grid-ranks 64` reached binary ranks 3648, 3648 and 15168 on all 64 draws satisfying the query restrictions. The [weight implementation](prototype/src/weights.rs) uses `verifier::Subspace` and compares its elimination to bitwise elimination on small matrices. The test succeeded on a subset of 16384 grid columns each time. This experiment gives no mathematical lower bound on the pass probability.

- Ran [projection.py](projection.py) on h3, including the degree and sampling estimates for the new linear compression. The maximum costs are 582 and 512 entries in the two cases. For the first one this leaves 418464 positions on the right before the new masks. The count is separate from actually testing a choice of positions.
- The fifth independent review checked the one-column energy, unequal-value pairs, pointer products, graph comparisons and the early lane masks. I clarified the new `2^23` lower cutoff and the 1023-run estimate for an unopened leaf. The reviewer checked the repair. Sector `[20,24)` after memory requires special handling because its three value slots are zero. It cannot be treated as two independent columns of uniform words.

- Ran [wide.py](wide.py) on h3. The last-sector proposal has 1018167296 stacked words and 7481344 instructions for 16777216 bytecode slots. Its 15 groups of extra fresh locals and 1024 zero-target reads leave 1046144 pairs of dereference rows. All 32 multiplication minors give rank 34. The path and position counts in the script pass. These are counts and ranks for the mathematical layout. No larger prover run is implied.

- Ran [tree-energy.py](tree-energy.py) on h3. The calculation for the first column of a group uses `45888+d` paired choices and `111112+2d` designated rows, where `d` is the binary dimension of the retained linear data. The script checks the estimates for the energy, the available rows in each block and the numerical bound `d≤32000`. It does not check the rank of those data, the positions in the VM or the distribution of the extra dereferences.

- Ran [compression.py](compression.py) and [compressed.py](compressed.py) on h3. The first checks the sampling and degree bounds for three parameter sets. The second verifies finite ranks on the packing constants, code bounds and a weighted count for a candidate smaller batch. The 36 products restricted to the stated nine slots are distinct. Some other slot pairs give identical products. The graph argument only uses distinctness on the nine. The fourth review identified an omitted minimum in the count. Including that point gave a negative margin in the largest mixed class. Counting the disjoint endpoint blocks together then gave minimum margins of 1430 for equal parity graphs and 10721 for mixed graphs. The reviewer checked the revised argument and found no further material objection. The smaller batch statement records that the projection and transpose identities are required as well as bijections on the individual arrays. The latest check includes the allocation and rejection arithmetic. There are 12896 and 74016 unassigned positions on the two sides. The sum of the listed failure charges is below 0.180. Neither script computes the advice or runs a concrete hash experiment.

- Read the VM and proof specification, in particular sections 03 to 08 and Annexes A to D. Compared the tape order, stack placement, bus blocks and hash messages to the Rust verifier and the guest. The algebraic proofs concern the specified prover and sampling rule. They are not code equivalence proofs.
- Ran [the multiplication minor check](rank.py), [the joint bounds](joint.py) and [the pack bounds](packs.py) on h3. These check finite calculations. The probability arguments need separate justification. No round experiments or bias measurements on Keccak were used.
- The first independent review covered the wrapper comparisons. The order of discarding products, the first fold, the extra leaf test and the limb checks need their stated qualifications. The second reviewer checked the independent-tape hash projections and the first twelve-label choice lemma. The pack calculation now makes the coupling to the auxiliary block distribution explicit. The third reviewer checked [the candidate joint argument](batch.md). I included two missing factors for the twelve label choices in the failure estimate, and specified how to pool the tests across bit 17. The reviewer found no further material objection to the abstract batch result. I clarified the choice of a binary coefficient before the packing substitution. With those changes the arithmetic still gives less than `2^-133` before conditioning in [quadratic.py](quadratic.py). Its h3 run also checked all 136 unordered pairs of the packing identity. I compared both arrays of constants against `main` on h3. No advice search, execution layout or end to end anonymity experiment for this batch has run.
- Built [Polar.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Polar.lean) and [Quadratic.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Quadratic.lean) in the same h3 project. The end theorems are `polar_sum` and `tv_quadratic` in `LeanVM.Privacy`. The latter assumes the character orthogonality identity and the first-difference rule for each quadratic sign. It bounds four times squared distance by the sum of counts of flat directions times the ratio of disclosure size to input size. When the disclosure ranges onto its target and the polar maps have binary ranks `r`, each term is `2^-r`. The reported instruction counts were 3.2 and 4.4 billion for these two new modules. `#print axioms` on `shift_pairs`, `diffSign_cancel`, `polar_sum`, `tv_sq_bound`, `centered_inner`, `centered_mass`, `centered_square`, `centered_bound` and `tv_quadratic` gave `[propext, Classical.choice, Quot.sound]` for each. The code does not instantiate the character family, weights or ranks for the VM.
- Built [Reduction.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Reduction.lean) and [Contraction.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Contraction.lean) on h3 in a separate Lean project. The end results in the former are `tv_joint`, `tv_completion`, `tv_readout` and `tv_fibers`. In the latter they are `tv_of_visible`, `tv_step`, `tv_postprocess` and `tv_chain` in `LeanVM.Privacy`. The output of `#print axioms` for each of these and every other theorem in both files is `[propext, Classical.choice, Quot.sound]`. No machine proof here connects those results to the VM transcript or establishes the batch condition. The repository-wide formal gate has not run.

## Corrections and scope of the brief

1. The execution and its hints fix the prover messages given the whole native permutation and statement. With public retries the sampler has several executions and an acceptance rule. Earlier randomness may also be shared state, so it must be included in a Markov description.
2. The distance contraction is valid for the actual transition kernels. A bound below one does not give a practical layer count by itself, or an efficient simulator. The native ideal tape cannot be reused as a hypothesis for a concrete child verification. Subsequent common computations preserve an existing bound.
3. An ordered sequence of the inputs to a fixed known sponge computation, with the framing known, recovers its absorbed blocks. This does not make the table evaluations disjoint. Arbitrary interleaving also needs an identification of which calls belong to that computation. The guest uses the concrete function throughout.
4. Hints cost no instruction rows. Values read by the computation still enter the constraints, memory bus or other checked relations. There are no protocol coins hidden in a deterministic execution.
5. The quadratic edge identity holds on two valid rows for a quadratic constraint. Folded rows need not satisfy the constraint. Actual transmitted coefficients depend on the known claim and normalization. A split does not always reveal both half sums as independent measurements. The [calculation](calculation.md) and [normalized coordinates](endpoints.md) spell out which are known. Linear masking requires rank of the joint map after all the other visible tests. One input word need not range over the field of the output test.
6. Uniform nonzero leaves give a change of variables to a product and all but one child, not independent values at every node. With zero allowed even the product law changes. Product conditioning, shifted occurrences and both copies of each memory access matter in this bus.
7. The VM uses 24 rounds in two segments with depth 12. There are twelve 47-coefficient messages in an execution proof, followed by an additional reduction to slices. A full input and a full output lane are evaluated at the same table point. The [interface example](interface.md) explains the problem with reasoning from uniform single states.
8. A leftover hash argument needs a fresh independent seed, a universal family for the source being extracted, and entropy after all the conditioning. It does not by itself justify replacing the first tree, programming an inner invocation or treating different messages of one deterministic proof as independent.

## Partition and gain bounds

On h3, `--query-bases` in the [release prototype](prototype/src/splits.rs) returned 260096 disjoint bases on 16646144 positions with 24 threads. Every final edge passed a second rank calculation using the general two-word representation. The release Clippy check passed with warnings denied. The [integer calculation](bases.py) gave 2427206 thousandths as a lower bound on the expectation, 22583 and 168 per million for ranks at least 2400 and 2428, and 128, 69 and 40 bits for the three lower tails in [the argument](bases.md). These computations do not certify the required full rank probability.

## Ninth review and the scope of the rank bounds

The ninth reviewer checked the derivations for the [opening endpoints](opening-endpoints.md), [arithmetic filters](arithmetic.md), [two-query split](splits.md) and [partition](bases.md). The [normalized pack reconstruction](endpoints.md) and the opening test now have separate pages. The reviewer checked the reconstructed formulas against the verifier. I ran [joint.py](joint.py) and the strengthened numerical assertions in [bases.py](bases.py) again on h3. They passed. A link scan found no missing local research pages.

The reviewer pointed out that a legitimate rejection of a random synthetic tape could panic in the positive control. The large diagnostic controls now use a fixed stream, separate from the random samples for the probability question and from all actual proof runs. The initial 8192-byte buffer was short. With 16384 bytes, release Clippy with warnings denied and `--wide-ranks` at 492, 527 and 593 passed on h3. The counts were 4932, 5352 and 6144 sets. Both `--wide-layout 593` checks passed, including the negative controls on the ring map.

The [bound for a separate family](incidence.py) ran on h3 with an upper bound of 231 per trillion on success, rounded up. Its [proof](incidence.md) gives an example by averaging, without constructing the schedule. The ninth review did not include that argument.

## One fixed binary projection

The release check `--fixed-projection` passed on h3 with 24 threads after changing addition to the form supported by the verifier's `K`. Release Clippy passed with warnings denied. The minimum binary rank of the leading coefficients was 64 in each of the five degrees checked in [the fixed projection calculation](fixed.md). [The rational bound](fixed.py) passed on h3. It gave 887177494 units of `2^-40` rounded up for some common projection on at least 50 positions. These two checks use public field arithmetic only.

The follow-up `--short-projection` on h3 first found a quadratic combination of coefficient rank 21, so the full-rank test on all combinations did not extend directly. The rank test with the linear terms added found nine exceptional forms. The seven-factor calculation gave a minimum of 120 on those forms. After formatting, release Clippy with warnings denied and both projection checks passed. See [the enumeration](fixed.md#varying-the-projection-with-the-top-seven-bits) for the exact counts and the scope.

The [change of basis in the separate example](incidence.md) has a simultaneous bound of 18 per million for any common-bit failure and less than `2^-54` for the six other support events in expectation. [The calculation](incidence.py) ran on h3. This uses an abstract family and is compatible with the fixed projection conclusions about common supports and high classes.

The [conditional product](tensor.py) for [two conjugates](tensor.md) ran on h3. It gives at least 3316609 per trillion if the selected symmetric tensors attain the stated fraction `18/25`. It does not test that fraction.

## Narrowing the coefficient space

[The rational checks](narrow.py) and `combined.py --narrow` and `budget.py --narrow` passed on h3. Charging every row the degree of a final square-root row initially exceeded the allowance. The bound now sums over each of the first five groups and charges only the last ten rows at that higher degree. The resulting degree sum including 32 pivots per label is 456849438179328. There are 4541 coefficient sets and 46010638 of 48234496 active cells. The upper bound on the error under the rank condition is less than `0.802·2^-134`. See [the two linear solves](narrow.md). This is a check of counts and degree bounds. No hash trajectories enter it.

[The count alternative](room.py) uses the loss on all 32768 columns. I corrected the calculation for the seven extra fine positions excluded by each coarse draw. It now uses independent fine draws followed by a conditioning bound. The h3 runs gave loss at most 192.560 in expectation, 882224 order bits, 470952 free cells and energy excess below `2^-360`. I reran both modes `--probes` and `--narrow` of the budget and placement checks. These counts have no check of private-word coverage. See [the count comparison](room.md).

[The three-block placement](thirds.py) ran on h3 against the same arithmetic as the two-solve version. The first check incorrectly charged three coordinates in a step with only the terminal and even residue. I changed the check to two and reran it. The selection bound is 733 per million, rounded up. The layout has 321344 full rows in the second quarter, 621888 order bits, 88400 spare positions on the right and 95313 spare active cells. This checks the count and the disjointness of specified intervals, without constructing the public lists or establishing [the rank probability](thirds.md).

The tenth reviewer found a two-pack imbalance in the [count variant](room.md). I reserved 172 packs for placement where the 170 packs are needed and checked the bit flip on the exclusions, the grid and the basis sets. The h3 rerun gives 92508 left positions and 392432 right positions free. The reviewer checked the repair and found no further blocking issue in these arguments.

## Groups in the wider matrix

Release Clippy with warnings denied and `--larger-bases` on h3 passed. The [matching](prototype/src/splits.rs) checked 86698 triples of groups and the last two groups separately. The `--low-cubes` run used the same settings and two binary rank checks on every eligible quotient. The sum of cubed counts of invertible evaluations was 2029117384. The [rational check](threes.py) gave expected rank above 3163.649 and probability at most 421841 per million for a triple carrying a relation without an exceptional pair. These are bounds for [the wider test](threes.md). They say nothing about a failure that needs four or more queries.

## Two lists of probes in Lean

I built [Narrow.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Narrow.lean) in the isolated h3 workspace. `twoSolves_bound` takes the rank premises on one and two distinguished combinations as hypotheses. It proves the dimensions seven and five for **any** two lists. `low_mem_twoSolves` gives coverage on successful probes. `twoSolves_loss` gives a joint bound `n(dim A + m)/|E|` with `m` an upper bound on the dimension after the first solve. Taking `n=7`, `dim A=11`, `m=7` gives `126/|E|`. The concrete rank premises for the permutation argument and the row reconstruction are still on paper.

`#print axioms` gave `[propext, Classical.choice, Quot.sound]` on each of `mem_withinRows`, `responses_bound`, `dim_intersection`, `within_one_round`, `twoSolves_bound`, `low_mem_twoSolves` and `twoSolves_loss`. The module used 7.9 billion instructions including the joint count. With the count omitted it used 6.7 billion. I checked the Lean files for long lines and placeholders.

## Low range and private retries

The h3 run of [twice.py](twice.py) gave a relative error bound of `0.021009·2^-140` rounded up for the selection estimate, before using the factor 18 for the cap. With the extra index restrictions [low.py](low.py) with `--narrow` gave conditional probability at least 0.44972 within the low interval, and selection loss below 0.000739 for the public lists. The construction has 562880 order pairs in the permutation columns, 3861 coefficient sets and 456138 active cells remaining. It leaves 188416 places in `R₀`, 9568 in `R₁` and 89512 on the left before imbalance. The script checked the prefix bounds and the two binomial estimates for the choice in [the proposed program](routes.md). I have not executed this second layout. The eleventh fresh reviewer checked the new native and rank arguments, including the last rectangle and passive counts. I clarified the exhaustion calculation in the presence of further observer queries, conditioning on offered pairs, and the limits of knowledge soundness at very high query counts.

[Twice.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Twice.lean) proves `mean_exhaust` and `tv_capped` on finite laws, given the normalized mass and test estimates for one and two successful trials. The conditional view on failure can be arbitrary. The h3 build recorded 6.0 billion instructions for the new module. `#print axioms` gave `[propext, Classical.choice, Quot.sound]` on each of `mean_capped`, `mean_deviation`, `mean_exhaust` and `tv_capped`. The estimates on the actual native permutation and the algebraic simulation remain on paper.

## Eight cores per attempt

On h5 I pinned `BENCH_TRACING=1 THREADS=8 taskset --cpu-list 24-31 target/release/hint-wrapper --wide-both 593` to eight distinct cores on an AMD EPYC 9575F. The diagnostic used the low memory build. Each witness gave an accepted proof and passed all the implemented public tests on the first attempt.

| Witness | Layout | Hints | Prove | Verify | Public weights | Memory tests | Bytes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 10.9 s | 3.96 s | 48.1 s | 1.42 s | 5.27 s | 0.668 s | 241528 |
| 1 | 9.84 s | 3.35 s | 48.9 s | 1.41 s | 5.40 s | 0.669 s | 241336 |

The rows give 59.4 s and 59.7 s each excluding setup. The process reached at least 175 GiB on the first witness. Both use example pairs. This measures the cost of a single attempt and does not include certification, the complete sampler or retries.

## Public response certificate

I built [the checker](protocol/) in release mode against the pinned stable prover in my own h3 directory. It uses the full ordinary reduction with the prover's transcript transport replaced by a supplied public tape. The checks on the base words including the shorter list on all 64 high parts, the table, opening, eight bus sectors, joint polar matrices and last rectangles all returned true with the 61 full pairs and 315 one-cell pairs. The [proof of sufficiency](certificate.md) is on paper. These are tests on public polynomials. Acceptance by the native verifier and sampling a full wrapper are separate tasks.

The run of `--high-pairs 2032` on h3 finished in 4950 s. It included every eligible group and visited 33824834560 unordered pairs. The projected independence check succeeded for every pair. The [consequence for three-query relations](threes.md) now has zero extra exceptions for pairs.

## Single guest

The h3 checks of [single.py](single.py) with `--narrow` gave 7845498 spare active cells at the first placement, loss 0.007876644 beyond the index and word conditions, and a lower bound 0.97244997 on the [wider position test](mixed.md). I ran the public certificate again after formatting and checked the release build with Clippy, using the workspace lint policy for its included modules. The 12th reviewer checked the argument and source against the pinned verifier equations. I added the remaining nonvanishing conditions and removed a division from the rank argument at the fixed specialization.

On h5 both large executions of the first single placement with `--wide-execute 376` reported 7481344 cycles and 134217728 cells with no unconstrained read on either run. The child bytecode specialization gave the same outer bytecode digest. This guest uses 1909344 nontrivial input choices and 563392 orders including the auxiliary ones. There were 8231050 free active cells in the allocator. Both children have the test shape `[2,0,1,0,0,0,0,4]`. These are genuine ordinary child proofs with two different private input bits.

The first eight-core diagnostic with `--wide-filter 376` used the older cutoff. All three outer proofs verified. On witness zero the first attempt was rejected by the position test. Proving took 48.2 s and 47.1 s on that witness, 48.4 s on the other. Including hints, verification and implemented tests, excluding setup and synthetic route selection, the totals were about 110 and 57 s. This trial was separate from the wider placement. On h3 the latter passed `--wide-ranks 376` with high, mixed and low synthetic queries. Repeating a challenge caused the short rank control to fail as intended.

## Shared guest on eight physical cores

The [single schedule](single.md) at 376 uses the [public certificate list](protocol/src/list.rs), one program, 494 coefficient sets, 1909344 pair choices and 584768 order choices plus 512 for the extra zero targets. The program has 7481344 cycles and the same fixed sizes for both witnesses. The layout driver reports 8143498 spare active cells for this instance. In a release build with tracing on h5, on physical cores 24 to 31 of the EPYC 9575F, the first timing run used `--wide-mean 376 6` with the fast option, before adding the private prefix check and slow path to the driver. It used ordinary proofs and local random bytes. Both child witnesses produced the same public program IV. Each of the twelve proofs passed the native verifier and implemented tests on the first try.

| Witness | Times in seconds in the retained-proof span | Reusable layout in seconds |
| --- | --- | --- |
| 0 | 58.2, 57.7, 56.2, 56.2, 56.2, 56.3 | 10.7 |
| 1 | 57.7, 56.2, 56.2, 56.5, 56.5, 56.8 | 10.0 |

The sample mean was 56.7 seconds including the synthetic selector, hint construction, proof, native verification and implemented public tests. This excludes the child, guest and layout setup. No estimate of a long-run expectation follows from these twelve timings alone. The paper keeps retry counts, diagnostic messages and timing private.

## Prefix check and thirteen reviews

The thirteenth reviewer checked the [cheap prefix check](light.md) against the six WHIR grinds, the two-trial comparison and the mixed placement. I added a finite nonce bound to a [private build](prototype/bounded.py), the 1024-entry prefix count, a ceiling on drawing conditional query lists, a check of the stated rejection bound and the explicit simulator exhaustion charge. [The prefix calculation](light.py) and [placement arithmetic](single.py) with `--narrow` passed on h3. The combined selection allowance on the low path is below `0.105·2^-130`. The previous bound of `0.008` on other tests holds. The reviewer found no remaining blocking error in the new steps. This is a local review and is not a machine check of the whole argument.

The bounded build on h3 passed release Clippy with warnings denied, both compact witness proofs and the public rank controls at 376. The controls include fast, mixed and low lists, a deliberate short-rank failure, failure to draw a synthetic list on a zero stream and the last two increments of a slow counter. No test has executed a complete low path to an accepted proof. Its required query event is too rare for that.

## Rank from public observations in Lean

[Responses.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Responses.lean) builds on h3. It proves that a public readout of rank at least `200+16m`, factoring linearly through 200 live entries and 16 vectors of length `m`, gives rank 16 on the kernel of the live entries for each nonzero combination of the forms. The factorization and computed rank are premises. The code does not import the Rust computation. The initial build reported 4.7 billion instructions. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` on `onto_of_readout`, `onKernel_onto`, `response_rank` and `sixteen_responses`, and `[propext, Quot.sound]` on `onKernel_apply`.

## Standalone proof and public checks

On h6, the [file driver](prototype/README.md#proof-files) created two different children with a common statement and nonzero input. It wrapped child one with the bounded build and the 376 pairs. A fresh process ran `--check` in a directory containing just the statement and the retained ordinary proof. It accepted the 239832 proof bytes. Flipping the last proof bit or removing the last byte each gave `MerkleRootMismatch`. Flipping bit zero of public input byte 16 gave `GkrLayer(28)`. These are rejection tests. They do not measure privacy.

The build starts an absent prototype lock file from leanVM's pinned `Cargo.lock`. On h6, release Clippy with `--offline -j 4 --message-format=short -- -D warnings` and the two compact examples passed in a fresh copy using this rule. The compact examples only check the child verification program.

All 262144 lists in the [separate public experiment](timing.md) passed on h3, using `--mixed-sample`. This is a sample of one public part of the fast test. It does not count full proof attempts.

## Private choice in Lean

On h3, [Selector.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Selector.lean) and [Routes.lean](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Routes.lean) took 4.6 and 3.0 billion instructions in their first builds. The fast choice is sufficiently rare when the synthetic test has small success probability. Given the comparison for the slow path and the fast comparison above the threshold, `private_choice` bounds the distance of the mixture without any premise on the frequency of the rank event. The relation of the actual selection probability to the synthetic draws is a premise. The separate result on mean attempts uses a lower bound on that frequency. `#print axioms` returned `[propext, Classical.choice, Quot.sound]` for `mean_pow_passes`, `selector_bound`, `rare_fast`, `rare_slow`, `all_pass`, `timing_test`, `route_bound`, `private_choice` and `slow_cap`.

## Average over 48 retained proofs

On h5 the [bounded sampler](prototype/README.md#one-program-at-376-pairs) ran on AMD EPYC 9575F physical cores 24 to 31 with `BENCH_TRACING=1` and `THREADS=8`. The release benchmark was `hint-wrapper --wide-mean 376 24`, with the private bound compiled by `doc/zk/recursion/prototype/bounded.py`. Both witnesses had the same public input, shape and program. All 48 retained proofs verified. All choices took the fast path. One attempt failed coefficient test 442. The prover drew fresh hints and the next attempt passed. The mean includes that entire retry.

| Child | Number retained | Attempts | Mean per retained proof | Reusable layout |
| --- | ---: | ---: | ---: | ---: |
| 0 | 24 | 25 | 59.3 s | 10.6 s |
| 1 | 24 | 24 | 57.4 s | 10.3 s |
| Both | 48 | 49 | **58.3 s** | |

The measured span `large_retained` covers the selector, hint generation, outer proving, native verification and private checks. It excludes child creation, compilation and reusable layout. The 49 outer `Prove` spans averaged 47.7 seconds per attempt. The mean length of a retained proof was 240864 bytes. Peak resident memory reported by `/usr/bin/time` was 201339772 KiB, about 192 GiB. These are measurements on a small child with two witnesses, in a large wrapper. The sample says nothing about cost on the fallback path.

Times in seconds in the retained span, in order, using the values printed by tracing.

- Child zero gave 58.1, 56.0, 56.2, 57.4, 56.2, 56.6, 56.5, 56.4, 57.9, 56.6, 56.7, 56.9, 57.0, 58.2, 56.9, 57.1, 57.0, 57.0, 56.8, 57.0, 113, 57.0, 57.2, 57.1.
- Child one gave 57.1, 57.3, 57.0, 57.0, 57.2, 58.4, 57.3, 57.1, 56.8, 57.0, 57.2, 57.1, 58.6, 58.3, 56.9, 57.1, 58.2, 58.3, 57.2, 57.4, 57.4, 57.5, 56.9, 57.0.

## Fourteenth review and Lean comparison

The fourteenth review checked the public response ranks, shared rows, the low image, the 494 sets, count and product calculations and reconstruction of the hash reduction. It found no blocking error in these parts. It identified a difference at pool merges. The [direct count](single.md#cost-of-exceptional-events) now treats the concatenation used in the prototype, and `python3 -B single.py --narrow` passed on h3. The [sampler description](single.md#sampling-the-retained-algebraic-data) gives the 129 retained top coordinates for this specific certificate.

On h3 the reference modules `Spec.Prover.Prove` and `Spec.LeanVm` and the [experiment and comparison](lean.md) built successfully. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for `card_nativeStates`, `child_shape_unique`, `Wrapper.published`, `Wrapper.failure_iff`, `Wrapper.real_eq_attempts`, `Wrapper.failure_mass`, `LowCompletion.bound`, `LowComparison.bound`, `FastComparison.bound`, `tv_false`, `failure_choice`, `wrapper_budget` and `wrapper_comparison`. It reports `[propext, Quot.sound]` for `inverse_consistent` and `no_seed_iff` and no axioms for `read_kept`. The first version of `Experiment.lean` required 62.5 billion instructions. Accepting bytes at the execution interface and keeping acceptance in the experiment's witness type reduced this to 3.5 billion. The comparison module required 3.3 billion.

## Bounded selector and common simulator

On h3 the [mixed ranges](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Mixed.lean) and [statement for the selector](../../../formal/Proofs/lean_vm/LeanVM/Privacy/MixedView.lean) built with the [permutation state](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Native.lean) imported from `LeanVM.Protocol.Compile.Rom.Encoding`. The build recorded 6.9, 2.5 and 3.0 billion instructions respectively. `#print axioms` returned `[propext, Quot.sound]` for `Mixed.eligible_iff` and `[propext, Classical.choice, Quot.sound]` for `Mixed.eligible_lower`, `Mixed.choice_le`, `Mixed.Comparison.core`, `mixed_reduction` and `StatisticalPrivacy.two_children`. The latter two statements require the transcript comparisons and statistical privacy respectively. The selector bound holds without a frequency premise.

## Joint build and axiom report

All 37 modules listed here built in the same private h3 directory. The build used the pinned leanVM modules and the repository build scheduler with warnings as errors. This was a targeted Lean check. It did not run the whole repository gate.

- `Attempts`, `Bilinear`, `Binary`, `Certificate`, `Comparison`, `Compression`, `Contraction`, `Coordinates`, `Eligibility`, `Experiment`, `FastSelection`, `Fourier` and `LeftRectangle`.
- `LowQueries`, `LowSelection`, `MaskCount`, `Mixed`, `MixedView`, `Narrow`, `Native`, `Pencil`, `Polar`, `Probes`, `Quadratic`, `RankBudget`, `Ranks` and `Recover`.
- `Reduction`, `Relax`, `Responses`, `Retry`, `Routes`, `Selector`, `SlowView`, `Squaring`, `Subsets` and `Twice`.

`#print axioms` ran on each of the 241 public theorems, including `mixed_reduction`, `tv_certificate_376` and `LowQueries.Retention.bound`. It reported `[propext, Classical.choice, Quot.sound]` for each except the following. Names omit `LeanVM.Privacy`.

| Theorems | Axioms |
| --- | --- |
| `Coordinates.read_pack`, `Coordinates.read_position`, `Mixed.eligible_iff`, `inverse_consistent`, `onKernel_apply`, `no_seed_iff` | `[propext, Quot.sound]` |
| `fast_transitions`, `LowQueries.eligible_iff` | `[propext]` |
| `read_kept` | None |

The first joint builds recorded 26.2 billion instructions for `LowQueries`, 7.3 for `Certificate`, 4.1 for `Coordinates` and 2.8 for `Recover`. The local [polynomial identities](endpoints.md) require the indicated nonzero denominators and roots. The [Fourier estimate](fourier.md) requires the joint realizations and earlier counts. Axiom reports check the proof terms of these implications. They do not check that the premises hold for the prototype.

## Handoff check

On 17 December the 64 source modules in `formal/Proofs/lean_vm/LeanVM/Privacy` built together on h3, using the pinned sources, normal kernel checking and warnings as errors. This was a targeted Lake build in the isolated project with the repository scheduler. The complete repository gate and a Rust to Lean equivalence check were not run.

I ran `#print axioms` on all 376 public theorems and matched the count to the source declarations. The result for 338, including `Coordinates.twelve`, `Coordinates.read_emits`, `Paths.accepts_of_replay`, `tv_certificate_tests`, `Grind.disintegrate`, `QueryBits.disintegrate` and `mixed_reduction`, was `[propext, Classical.choice, Quot.sound]`. These are all exceptions, with the namespace `LeanVM.Privacy` omitted.

| Axioms | Theorems |
| --- | --- |
| None | `Coordinates.Emits.unique`, `Coordinates.Emits.bind`, `Coordinates.emits_sendList`, `Coordinates.emits_sample`, `endpointBounds_length`, `read_kept` |
| `[propext]` | `Coordinates.unpack_flat`, `Coordinates.Emits.post`, `fast_transitions`, `LowQueries.eligible_iff`, `Paths.StartsWithReads.bind`, `Paths.startsWithReads_readScalars`, `Paths.route_perm`, `Paths.atIndex_index`, `QueryBits.first_level`, `QueryBits.challenges_eq` |
| `[propext, Quot.sound]` | `Coordinates.pack_headers`, `Coordinates.pack_count`, `Coordinates.read_pack`, `Coordinates.read_position`, `Coordinates.emits_positions`, `endpointLimit_ge`, `graphRow_exists`, `Grind.failed`, `Grind.findNonceM_eq`, `Coordinates.posWires_append`, `Coordinates.Tape.first_three`, `Coordinates.along_lt`, `Mixed.eligible_iff`, `inverse_consistent`, `Paths.route_map`, `Paths.restore_indices`, `Coordinates.first_denominators`, `Coordinates.roots_none`, `QueryBits.sample_eq`, `QueryBits.bind_eq`, `onKernel_apply`, `no_seed_iff` |

The fifteenth review was shortened for handoff. It checked the selector, nonce bounds, shared-permutation argument, major guest checks and Lean comparison interfaces. It found a stale order of calls in [the schedule](schedule.md) and I corrected that order against [the current builder](prototype/src/wide.rs). The entire visible first quarter must use dummy calls. The review did not complete an audit of the algebraic replacements, finite rank certificates, hidden-tree coupling or emitted instruction semantics.

In `LowCompletion`, the `2^-170` tree allowance is separate from the `2^-137` algebraic allowance. On records excluded for a zero in the passive fold, keep a private tag with the actual completion on the real side of the comparison. Pay for replacing this exceptional distribution in the algebraic allowance. Applying the conditional leaf estimate to those records or paying for zero exclusions from the tree allowance would leave a gap. Formalizing this allocation is still required.
