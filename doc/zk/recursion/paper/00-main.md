# Statistical privacy of one leanVM wrapper proof

**Consolidated paper proof, in progress. Nothing here is established yet.** Sections 10 to 40 are being written and the gap register at the end is not yet filled. This folder gathers the argument of the [research notes](../status.md) into one document with numbered statements. Each section ends with its exports, imports, open gaps and differences from the notes. A statement marked **GAP** is not proved. The theorem below is not established until every gap is closed and the sections have been reviewed independently. The [gap register](#gap-register) is the current list.

| Section | Content |
| --- | --- |
| this file | Statement, model, proof skeleton, budget, map to Lean |
| [10-native](10-native.md) | The outer random permutation: lazy sampling, one and two attempts, hidden tree nodes, programming |
| [20-hash-linear](20-hash-linear.md) | Placement and the linear image of the hash reduction and word readings |
| [21-hash-quadratic](21-hash-quadratic.md) | Quadratic messages of the hash reduction |
| [30-tables-openings](30-tables-openings.md) | Bus, counts, arithmetic, memory, openings, the order of replacement |
| [31-unused-memory](31-unused-memory.md) | The unused-memory comparison and the leaf guessing bound |
| [32-order-bits](32-order-bits.md) | The ten-block comparison for the order bits |
| [33-realization](33-realization.md) | The joint realization of the quadratic responses (H-real) |
| [34-endpoint-product-ranks](34-endpoint-product-ranks.md) | Endpoint ranks (proved) and the graph moment (reduced) for the common placement |
| [35-deref-targets](35-deref-targets.md) | The masking of the dereference targets of the order pairs |
| [36-graph-moment](36-graph-moment.md) | The three lemmas behind the graph moment (H-prod) |
| [37-arithmetic](37-arithmetic.md) | Partly written: the arithmetic propositions of section 30. Only Proposition 10.4 is proved |
| [40-guest](40-guest.md) | The fixed wrapper program, its shape, completeness and child readout |
| [50-interfaces](50-interfaces.md) | What each section assumes from the others, checked against what they prove; the assembled algebra statement |

## 1. Model

**Field and hash.** `K = GF(2^64)`, `E` its cubic extension. The native permutation acts on `KeccakState`, the 1600-bit states. Inside a guest every hash instruction is the concrete Keccak permutation. Nothing in the proof treats a guest call as random or programs it.

**Statement.** A child statement `s` fixes a legal child program, its public input and the eight announced size words (memory log, six exact row counts, inverse rate log). A child is a byte string `w` that the ordinary verifier accepts for `s` with concrete Keccak and that announces exactly these sizes (`ChildStatement.Accepts`).

**Wrapper.** A wrapper `g` for `s` consists of a public program, an execution function from `(w, r)` to an execution of that program, where `r` ranges over a finite type `R` of private coins, and a private rule `keep fast π proof` (`Wrapper` in `Experiment.lean`). The program, the execution function and the rule are fixed before the child. The execution receives neither the native permutation nor the route.

**Honest prover.** Draw the route bit `fast` from the selector law `choice`, independently of everything else. Draw `cap fast` independent uniform coins, with `cap true = 2^26` and `cap false = 2^480`. For each coin in order compute the ordinary proof of the wrapper's execution at inverse rate 16 with a nonce search limited to `2^25` candidates per grind, verify it with the ordinary verifier at the native permutation `π`, and apply `keep`. Publish the first proof that passes, or the failure symbol.

**Observer.** The statement, the child and any auxiliary data are fixed independently of `π`. The observer receives the published proof or the failure symbol and makes at most `2^32` adaptive forward and inverse queries to `π` in total (`Observer`, `Decision`). Its local computation is unbounded. Queries made before reading the proof are covered by ignoring the proof for those queries. Retry counts, discarded attempts and timing are not part of the view.

**Simulator.** A function from the route bit and a seed in a finite type `S` to a pair of a completed permutation and proof bytes or failure (`Simulator`). It receives neither the child nor the observer.

**What the model leaves out.** Three limits are part of the model, not consequences of the proof.

- *One proof per permutation.* Each experiment publishes exactly one wrapper proof under `π`, and the simulator returns a whole permutation. Two wrapper proofs under the same hash, or a further recursion layer above the wrapper, are not covered. Extending the result needs a simulator relative to a partially programmed permutation.
- *The child's hash and the native permutation are independent objects.* A child is accepted with concrete Keccak and fixed before `π` is drawn. In a deployment both are the same function.
- *No efficiency.* The simulator is any function on a finite seed. Without a bound on it, `StatisticalPrivacy` is equivalent, up to a factor two in the distance, to statistical witness indistinguishability: one direction is `StatisticalPrivacy.two_children`, and for the other the honest experiment at any one fixed accepted child is a valid simulator. The witness-free sampler of step F makes the simulator explicit. It does not make the statement stronger.

**Target.** The agreed target for now is statistical witness indistinguishability: for any two accepted children `w`, `u` of the same statement and any observer, the two real views are within `2^-129`. It suffices to compare each real view with one reference law, which may depend on the observer. The explicit simulator of step F, and with it the programming of a complete permutation, is optional for this target. The hiding of unopened first-tree nodes is still needed, since the reference law must not depend on the child.

## 2. Theorem

**Theorem 1 (finite statistical privacy).** For every child statement `s` supported by the construction of [section 40](40-guest.md) there are a wrapper `g`, a rank predicate `rank` on ordered lists of 57 positions, and a simulator `sim` such that, with `choice = Mixed.choice (Mixed.criteria rank)`:

1. for every accepted child `w` and every observer `a` with at most `2^32` queries, the total variation distance between the real view and the simulated view is below `2^-130` (`StatisticalPrivacy g choice sim`);
2. for every accepted child `w` the probability that the honest prover publishes the failure symbol is below `2^-130` (`RareFailure g choice`);
3. the wrapper program is `wrapperProgram s` for one public function `wrapperProgram` of the statement, it has the fixed public shape of `Wrapper.FixedShape`, and every proof the prover publishes is accepted by the unmodified verifier for that program and the child's public input;
4. from every valid execution trace of `wrapperProgram s` on that public input, at any shape, one reads out, deterministically, a child accepted for `s`.

Items 3 and 4 are what bind the published proof to the child. Without them a wrapper that ignores its child satisfies items 1 and 2. Neither has a Lean statement yet: the target is a predicate `Wrapper.Extracts` composed with the soundness theorem of `formal/Security`.

**Scope.** This is a statement about finite laws. It gives no polynomial bound on the prover or the simulator. The low route's cap `2^480` is not implementable. The query bound `2^32` concerns the privacy observer only. Soundness of the published proof and of what the child attests keep leanVM's existing assumptions and budgets, in particular the recursion assumption of `formal/LIMITATIONS.md`.

**Corollary.** Two accepted children of the same statement give views within `2^-129` (`StatisticalPrivacy.two_children`).

## 3. Proof skeleton

The proof is a chain of reductions. Steps A and B are kernel-checked. Steps C to F are the content of the other sections.

**A. Selector (Lean, done).** `Mixed.choice_le` and `private_choice` show: whatever the frequency `h` of the public rank test on synthetic lists, the route law satisfies `Pr[fast] ≤ Pr[at least 64 passes among 1024]`. If `h < 1/400000` the fast route is chosen with probability below `2^-512`. So it suffices to prove a fast comparison assuming `h ≥ 1/400000` and a low comparison unconditionally. The Lean hypothesis `TranscriptComparisons` currently asks for the fast comparison without that premise, which is stronger than needed (`wrapper_comparison`, `mixed_reduction`).

**B. Retries at one permutation (Lean, done as reductions).**

- *Fast route* (`fastCore`, `fastCore.bound`). Needs a law `positions` on lists, an eligibility predicate, kernels `K i` and `L i` into `Option Z` and a completion `complete`, with: eligible mass at least `0.972 h`; `reject (K i) = reject (L i)`; `tv (K i) (L i) ≤ (124/125)·2^-137` on eligible lists and `0` otherwise; pass probability at least `124/125` on eligible lists; the native comparison `tv (real capped attempts with failure tag) (capped independent retries through K, completed) ≤ fastNative`; and the final simulation bound `tv (capped retries through L, completed) sim ≤ 2^-134`.
- *Low route* (`LowComparison`, `LowComparison.bound`). Needs a strict private rule implied by nothing weaker than the implemented rule, a pass probability `p`, an intermediate law, and: the two moment estimates `AttemptMoments` with `δ = LowSelection.delta ≤ 2^-140` at one shared permutation; every strict success is a success of the implemented rule with the same proof; `extraPass ≤ LowSelection.extra`; and `LowCompletion p`, which contains a native replacement within `2^-170`, the per-tape algebra bound `LowQueries.Retention` with `p ≥ (7/2048)^57/4`, and a final simulation within `2^-134`.

**C. Guest ([section 40](40-guest.md)).** Defines `g.program` and `g.execute`, proves the fixed shape, completeness for every accepted child, and the child readout. It also states the trace interface used by D and E: which cells are public constants, which hold child data, which hold fresh hints and with what law.

**D. Native layer ([section 10](10-native.md)).** Everything that involves `π`. It replaces the replies of `π` at the prover's inputs by independent uniform replies, which turns an attempt into the *independent tape experiment*: independent uniform challenges, a geometric nonce index, the honest algebraic messages. It handles the shared permutation across attempts (a union bound on the fast route, the two-moment argument on the low route), the relaxation from the strict rule to the implemented prefix rule, the hiding of unopened first-tree nodes, the observer's queries in both directions, and the simulator's programming of `π`.

**E. Algebra layer ([20](20-hash-linear.md), [21](21-hash-quadratic.md), [30](30-tables-openings.md)).** In the independent tape experiment, at each eligible list of positions and each tape passing the public tests, the honest algebraic transcript with fresh hints is compared with one public law, uniformly in the child. This supplies `K`, `L`, the equal rejection, the per-list distance and the pass bound of step B. In the Lean hypotheses `K`, `L` and the completion are chosen per child and observer, so only the last comparison with `sim` forces independence of the child. The paper proves the stronger form with one public `L`. The two-moment estimate also needs the coin space to be large, `1/(|R| p) ≤ δ`, since two attempts with equal coins succeed together. The order of replacement is: unused sectors, then extra reads, then order bits, then the call switches, so that no rank bound is applied conditionally on a product that still carries the same randomness. Within the call switches the quadratic coordinates are replaced first, conditionally on the linear readings, and the linear readings last (section 21, Proposition 9.2). Section 30's Definition 13.1 lists these two steps in the opposite order, which is not what either section proves, and must be swapped.

**F. Assembly (optional for witness indistinguishability).** The simulator of Theorem 1 is: the selector with fresh coins; on the fast route the capped independent retries through `L`; on the low route a direct draw of an eligible low list conditioned on the public tests; then the native sampler of section 10 for digests, pruned openings, nonces and the programmed permutation. The budget of the next section adds the charges.

## 4. Budget

| Charge | Bound | Source |
| --- | --- | --- |
| Wrong fast choice when `h < 1/400000` | `2^-512` | Lean, `private_choice` |
| Fast route, distance | `< 2^-133` | Lean `fastCore.bound`, hypotheses from D and E |
| Fast route, failure | `< 2^-134` | same |
| Low route, distance | `< 2^-131` | Lean `LowComparison.bound`, hypotheses from D and E |
| Low route, failure | `< 2^-135` | same |
| Total distance plus failure | `< 2^-130` | Lean `wrapper_budget` |

The inner charges (native collisions, guessing, moments, algebra per tape) are tabulated in the sections and must fit the constants `fastNative`, `LowSelection.delta`, `LowSelection.extra`, `(124/125)·2^-137`, `(4/5)·2^-137`, `2^-170` and `2^-134` of the Lean reductions.

## 5. Map to Lean

| Paper step | Lean | State |
| --- | --- | --- |
| Experiment, observer, simulator | `Native.lean`, `Experiment.lean` | defined |
| A | `Mixed.lean`, `Routes.lean`, `MixedView.lean` | proved |
| B | `Attempts.lean`, `Twice.lean`, `Relax.lean`, `FastSelection.lean`, `LowSelection.lean`, `LowQueries.lean`, `SlowView.lean`, `Comparison.lean` | proved as reductions |
| C | `Paths.lean`, `PathReplay.lean`, `Twelve.lean`, `Recover.lean` and related | interface theorems only; the program is not defined in Lean |
| D | `Grind.lean`, `QueryBits.lean` (`Duplex.lean` and `Lazy.lean` are being written) | sampling identities only |
| E | `Fourier.lean`, `Earlier.lean`, `GraphMoment.lean`, `Probes.lean`, `Narrow.lean` and related | abstract estimates; not instantiated on the protocol |

`ReferenceComparisons g rank ref` in `Indistinguishable.lean` is the conjunction of the hypotheses of step B for the concrete `g` and a reference law `ref`. It is the open obligation for the agreed target. `TranscriptComparisons g rank sim` in `MixedView.lean` is its special case with a simulator.

## Gap register

**State at the end of the session of 17 December 2026.** The [list of remaining work](../TODO.md) is the short form of this register. The open items that block Theorem 1 on paper are the arithmetic propositions of section 30 (10.2, 10.3, 10.5, 10.6), with a placement defect in the prototype found by [section 37](37-arithmetic.md), and the reviews still owed. The entries below are in the order they were found and some record earlier states.

Not yet filled. An empty register means the sections have not reported, not that there are no gaps.

Statement-level items from the first review:

1. The statement-level definitions now exist in Lean. `Indistinguishable.lean` defines `WitnessIndistinguishable` and proves `reference_reduction`: comparisons with a reference law that may depend on the route and observer, the fast one only when the test frequency is at least `1/400000`, give witness indistinguishability and rare failure. `Extracts.lean` defines `Wrapper.Extracts` and `Wrapper.Uniform` and proves that `Extracts` with the knowledge soundness of the unmodified verifier gives an accepted child except with the soundness bound. `Extracts` holds trivially for a program with no valid execution, so completeness is still needed, and the wrapper program itself has no Lean definition (Theorem 1, items 3 and 4).
From [section 21](21-hash-quadratic.md), which reduces the quadratic comparison to an averaged bound `2^-181` under three hypotheses that are all open for the single placement:

- **H-real.** Now proved in [section 33](33-realization.md) for the common placement in all three query ranges, with no new test, and reviewed without a break: a right-supported switch vector has zero polar against every left vector except in the top coordinates, and surjectivity is section 20's Corollary 5.3 with each layer reading enlarged by the responses. It rests on section 20's Theorem 5.1 with test G3 and on the completeness of the reading list. Not yet reviewed. It also found that section 21 has the left half at the wrong value of pack bit 17, which affects the labels of the endpoint blocks in H-end.
- **H-end.** Now proved in [section 34](34-endpoint-product-ranks.md) for the common placement with the table of `EndpointBounds.lean` unchanged: the endpoint forms on the left are block-diagonal rectangles, the kernel correction costs at most 576 bits once per block, and the top right block holds on every passing tape. The other blocks hold outside an untested event of probability `2^-139.57`. Reviewed without a blocking or serious finding. Five minor corrections are being applied.
- **H-prod.** Now closed in [section 36](36-graph-moment.md), reviewed without a break (hand proofs of the shifting lemma, the Lean hypotheses and the reruns): the shifting lemma for colorings is proved and checked by enumerating every graph on up to eight vertices, the label prices hold with a count below `2^(64i+3)`, and the Lean integer rows are derived from the certificate entry by entry. It changes section 34's reduction: the codes must be descriptions decoded by the tape, since a product mask's price depends on the tape, and one tape condition `r^0_1 ≠ 1` is added at cost `2^-192`. No Lean constant changes. The edits to sections 34 and 21 are pending. The earlier state: reduced in section 34, not closed. Proved: the cover by product masks, the factorization over packs, the sign means and the edge field test (where an overcharge of the notes, `2^-103` in distance, is replaced by `2^-151.4`). Open: the extremal miss probabilities of colorings (a shifting lemma), the label pricing with the `hits` table, and the link between `graphRows` and `shared.py`.
- **The binding charge.** The probability `rare ≈ 2^-139.0` of the untested events behind H-end and H-prod is almost all of the per-list algebra charge `2^-138.4`. Section 34 re-derives it for the common placement as `2^-139.52`, which fits, for H-end and the proved parts of H-prod. It stays conditional on the three open items of H-prod.
- With test G3 the rejection on eligible lists is about `0.00792`, still below `0.008` but not recomputed by `single.py`.
- The twelve certificate rank facts rest on a Rust run with no kernel check.
- Each call must depend on at most one switch and no switched input may mix in child data (to check against section 40).
- Bus products that share switches with the hash calls must be functions of the linear readings and retained coordinates (to check against section 30).

From [section 50](50-interfaces.md), which walked the whole transcript and found the reading list complete (every dependence on the switch bits is a declared linear reading, a retained quadratic coordinate, or removed in the first three replacement steps), confirmed against the code that each call depends on at most one switch and mixes in no child data, that the bus sectors have the assumed form, and that the 8.1 million zero cells are never accessed. Interfaces that do not match:

- **Test G3 is in no keep rule and no constant.** Section 40's keep rule and the Lean `LowQueries.other` do not include it. With it the rejection is `0.0079224 < 0.008`.
- **A zero event had no budget on the low route (settled by section 31).** The leaf guessing bound of section 30 holds outside the event of a zero passive leaf or zero folded entry. Section 10 uses it without that condition and does not charge the event. An estimate of its probability, `2^-164.5`, exceeds the `2^-170` that `LowCompletion` allows for the native step. Owed by section 31, then either a proof without the exclusion or a larger Lean constant.
- **An untested condition is missing from section 20.** `a_h ≠ z_h` is needed for all eighteen pack coordinates and both claims, not only the top three. Cost `36/q`.
- Section 30 must export that the first sixteen entries of the folded word are uniform and include the folded word in the transcript handed to section 10. Its low eligibility rule omits the lower tail count. Four keep-rule tests of the prototype are claimed by no section.
- The assembled per-list algebra charge is `2^-138.425` against `(4/5)·2^-137`, of which `2^-139.016` is the inherited term owed by section 34. Without it the total is `2^-139.998`.

From [section 10](10-native.md), which found no counterexample in the native argument, ends at a reference law that depends on the observer but not on the child, and recomputes every native charge within the Lean constants (fast native error `2^-142.4` against `fastNative = 2^-135`, two-attempt moment `2^-145.6` against `2^-140`, extra passes `2^-615.9` against `2^-613`, first-tree replacement `2^-180` against `2^-170`):

- **Leaf guessing is imported.** The hiding of the first tree rests entirely on the `2^-240` guessing bound for an unopened leaf, owed by section 31. `2^-231` would suffice.
- **Imports owed by the guest and algebra layers.** Independent uniform unused words at offsets 0 and 1, out-of-domain values affine of rank six, the first sixteen entries of the folded word uniform, and a comparison law `L` that samples the whole folded word `G` jointly with the rest.
- The count of 1023 main-path calls through the ten window draws rests on a prototype assertion.
- A fresh reviewer attacked the two-moment estimates, the reused-window cases, the relaxation and the format facts without a break. Its eight corrections are applied: the two-attempt proof is now two one-sided chains with `δ_2 = 2^-146.24` against `LowSelection.delta = 2^-145.57`, the coupling is identical until a collision or an exhausted grind, equal leaf images are charged for every pair of positions, and the coin space must satisfy `|R| ≥ 2^1728`. The first-tree replacement totals `2^-185.6` with the bound of section 31.
- Lean: the trie coupling, a prover that records its queries, and the strict rule as a Lean function are not written. The comparison of the lazy sampler with independent replies (`tv_lazy_indep_nil`, `lazy_le_indep_nil`) assumes every query is new on every reply branch, which neither the prover's querier nor an observer satisfies: a stopped or memoized querier with a bound on the stopping probability is needed before those theorems apply. `Wrapper.KeepQ` has no content until a query budget is attached. `Stopped.lean` now supplies the memoized querier, the comparison without the freshness hypothesis, the reference experiment as a list of independent states, and the one-attempt bound under budget hypotheses for the prover, verifier and keep rule. The concrete budgets are not proved.

From [section 20](20-hash-linear.md), which proves that on a passing tape outside an untested exception of probability below `2^-170` the declared linear readings are exactly uniform on a public coset for every child, in all three query ranges and for the one common placement:

- **A missing private test, with a repair.** The grid test covers only the instance 0 and 4 copy, so nothing tested kills the per-instance scalars at instances 1 to 3. Charged in distance this would cost about `2^-58`. Repair, verifier unchanged: a test G3 of three binary ranks of 2688 on the grid sites, about `3·2^-16` more rejection, or three more coefficient sets from the 118416 spare positions of `R₁`. The paper construction adopts G3. The prototype does not run it.
- **Completeness of the reading list.** That the declared readings carry every linear dependence of the view on the switches is not proved. Shared with section 21.
- The `2^-19` grid allowance was derived for other grids and only adapted. The eight bus sectors need confirmation from section 30. There is no kernel bridge for the certificates.

From [section 30](30-tables-openings.md), which found no blocking error and reproduces the per-list algebra charge `2^-138.4`:

- **Unused memory.** Now proved in [section 31](31-unused-memory.md) for every eligible list of the three rules, with distance below `2^-163.4` against the `2^-140` charged. Reviewed: the distance bound and the guessing bound held. One serious gap concerned the pass rate only: the ten memory tests had no degree or failure bound. It is repaired: each test is a named polynomial with a degree, the ring row with its Frobenius powers is handled in three stages of degree two, and the tests fail together with probability below `2^-44.94` against the `2^-12` allowed, so the rejection total stays `0.0079224`. The repair has not been re-reviewed. The ring-row formula and the tail coverage are read from the prototype. Two run-level rank tests rest on prototype certificates that were not rerun.
- **Leaf guessing.** Now proved in section 31 at `2^-268.9` per unopened position, including positions below `2^19` and index zero. The zero event is handled block by block: blocks containing a zero only cost runs, and the single event charged is a zero in block 0, below `2^-185.6`, independent of the tape. The native replacement step totals below `2^-182.7`, inside the `2^-170` of `LowCompletion`. It also proves that the first sixteen entries of the folded word are exactly uniform.
- **Order bits.** Now proved in [section 32](32-order-bits.md) with no change to the placement: the energy factorizes over the ten blocks, a recursion over the seven heights gives distance below `2^-190` per passing tape against the `2^-170` charged, and three multiplier cells suffice where the notes used six. Reviewed without a break, three minor corrections pending. It left one gap, the masking of the `DEREF` target products, swapped local words and pointer products, now closed in [section 35](35-deref-targets.md) with no change to the program or placement: below size `2^20` these products reach the transcript only inside sums the multiplication table masks, and at `2^20` they are vertices of the completed graph. It adds one tape test (nonzero shifts on the 3840 reserved rows, rejection below `2^-180`) that section 30 assumed without listing. **A review found the closure incomplete:** the order-bit comparison (Lemma 32.20) needs all eight variable entries per side independent and uniform, and the section supplies only the targets, the hash entries and the two operand blocks, not the multiplication result flush or the addition, set and jump flushes. This is now repaired in the section with no prover change: the 64 copy rows make the result pair uniform within `2^-5952` and the 256 addition rows make the addition pair uniform within `2^-11434`, so all eight entries per side meet the lemma's hypothesis, and a check on the program the prototype builds confirms the placement facts used, including complete parents in sector 17. The repair has not been re-reviewed. The section is closed modulo statements of section 30's arithmetic part that are still only sketched there: the graph law of Proposition 10.6, the placement of Proposition 10.2 and complete parents in memory sectors 0 to 2, the joint rank and the `6q^(-1/4)` estimate of Proposition 10.4, and Proposition 10.5(1). The completeness of what an order bit changes, and of the transcript items it enters, held under review. It inherits section 30's remaining imports: the joint rank of Proposition 10.4 and complete parents in sector 17.
- Placement facts and rank witnesses that rest on scripts, and the exact data handed to section 20 at the fourth replacement step.

From [section 40](40-guest.md), which found no soundness hole in the child check and no excluded child among supported statements:

- **Only small children are supported.** The child check fits the 4096 reserved hash calls and the free addition rows only up to child stack log 23 at inverse rate 16, with a small child bytecode. A child of stack log 24 or more, a child with a large program, and a proof of the wrapper itself do not fit. The wrapper is already at the largest stack the verifier accepts, so enlarging the private interval means redoing the placement and every algebra count. Theorem 1 is about supported statements only.
- **Readout premise.** `Paths.accepts_of_replay` needs `Replays`: the emitted equations imply the checks of the Lean verifier. This needs a Lean definition of `wrapperProgram` and is unproved. The prototype derives its equations from the Rust verifier.
- The faithfulness of the symbolic lowering and the Lean `execute` are not mechanized.
- About 8.1 million active cells are public zeros in the prototype. No note says whether the algebra needs them uniform (to check against sections 20 and 30).
- Low-route numbers still computed for another placement: `low.py`'s folded-rank exceptions use 179 lists where the common placement has 376 pairs, and the fast-route figures of `routes.md` come from the older cutoff `2^21`.
- The low route has never produced an accepted proof in the prototype. The measured mean covers the fast route on a stack-16 test child.

The route question is settled: one program and one hint law for both routes. The route bit selects only the cap and the query test of the keep rule. The branch of `routes.md` is superseded.

After the editing pass on sections 20, 21, 30 and 40 (the replacement order, the left and right labels, the grid test G3 in the keep rule, the statuses of H-real, H-end and H-prod, the exports of section 31), these smaller items remain:

- Two keep-rule tests of the prototype are claimed by no section: `full(segment)`, and `secondary`, which is probably the span tests of section 30's Proposition 8.7 but is not stated to be.
- `hash_linear_bounds.py` does not include the thirty new untested conditions of section 20 (`Pr[U]` is `2^-178.13` with them).

2. Superseded text: `routes.md` and `low.md` describe a route bit entering the guest and one placement per route. `single.md` and the Lean `Wrapper.execute` have one program and one hint law for both routes. Sections 20 and 40 must confirm that the low-route counts use the common placement.
