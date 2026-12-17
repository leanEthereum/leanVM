# Remaining work on the one-wrapper privacy proof

State at the end of the session of 17 December 2026, on the local branch `zk-for-free-ALMOST-practical`. Nothing is pushed. This file lists what is left before the first version can be called done. The [consolidated paper proof](paper/00-main.md) holds the statement, the skeleton and the gap register. The [handoff](HANDOFF.md) says how to work.

**Target.** Statistical witness indistinguishability of one ordinary wrapper proof: any two accepted children of the same supported statement give views within `2^-129`, with honest failure below `2^-130`, for an observer with at most `2^32` queries to the ideal native permutation. The verifier is unchanged. The model's limits are in [the paper](paper/00-main.md#1-model): one proof per permutation, small children only, no efficiency claim.

## 1. Paper proof

The five layers are written, reviewed by fresh agents and corrected. The open items, most important first:

1. **Arithmetic propositions: open, and one placement defect.** Section 30's Propositions 10.2 to 10.6 (extra reads, additions, multiplications, the product graph) are sketched there. [Section 37](paper/37-arithmetic.md) started writing them out and is unreviewed. Sections 35 and 32 are closed only modulo these.
   - *10.4 proved* (Theorem 37.7): one public test `T_loc` on a 132-row map, failing with probability below `2^-53.37`, distance below `2^-5257`.
   - *10.2 blocked by a defect in the prototype (GAP 37.1).* The comparison is proved (Lemma 37.3), but the placement it needs fails in the program the prototype builds: `memory.rs` computes the partner offsets of the multiplication groups assuming a base-4 digit that is zero, so at size 4 two of the twelve (size, child) pairs fall outside their group. `wide.py` has the intended offsets. Either fix `memory.rs` to match `wide.py` and rerun the program checks of sections 31, 35 and 40, or keep the program and use other words for those two cases. Do this first.
   - *10.5 open* (GAP 37.3, 37.4): `rank.py` weighs the limbs of a multiplication word in one direction, which must be rechecked against the constraint in `layout.rs`, and part (1) with the six addition products is not written. Section 35's Lemma 35.8a uses part (1).
   - *10.6 not started* (GAP 37.5): the law of the product graph and complete parents in memory sectors 0 to 2.
   - *10.3 not re-derived* (GAP 37.2).
2. **Pending edits.** Apply the edit lists at the end of [section 35](paper/35-deref-targets.md) (to sections 30, 32 and 40) and of section 37 (to section 30). Three places in section 30 still say "average over `β`" where Lemma 32.21 now averages over `β` and the tuple weights: the proofs of Propositions 10.7 and 14.1, and Proposition 13.2(b).
3. **Reviews still owed.** The repair of section 35 (the result and addition entries, Lemma 35.8a), the memory tests of section 31 (Definition 31.26 to Proposition 31.29), section 37, and the edits applied to sections 10, 20, 21, 30, 34 and 40 after their reviews. Then one review of the whole paper by a reader who has seen none of it.
4. **Facts read from the prototype and not rerun.** The ring-row formula and tail coverage (section 31, import I3), the run-level rank tests of section 31, the generic degree count for the arithmetic tests `T_ar` of section 30.
5. **Certificates.** The rank facts on public responses (twelve ranks of order up to 376 over `E`, the minors of order 58, the projected tests) are Rust runs of [the response checker](protocol/). They were reproduced on h6. No index sets of the minors are recorded and nothing in Lean checks them.
6. **Tests claimed by no section.** The prototype's `full(segment)` and `secondary` keep-rule tests ([section 40](paper/40-guest.md), the table after Definition 4.24). Where the other parts of the `c.ordinary` flag are counted in the rejection total.
7. **Low-route numbers from an older placement.** [Section 40](paper/40-guest.md), List 4.22: check each item against sections 34 and 36, which re-derive the untested exceptions for the common placement.
8. **Scripts behind the text.** `paper/scripts/hash_linear_bounds.py` lacks the thirty new untested conditions of section 20.

## 2. Construction and prototype

The paper construction differs from the [prototype](prototype/README.md) in ways the prototype must adopt before any measurement speaks for the paper:

- the grid test G3 (section 20, three binary ranks of 2688) and the shift test `T_sh` (section 35) in the keep rule;
- the Lean constant `LowQueries.other` must count G3's three sets. The rejection total with G3 is `0.0079224`, below `0.008`;
- the low route has never produced a proof and cannot be run at its cap. The measured mean of 58.3 s per proof is the fast route on a stack-16 test child.

Only children up to stack log 23 at inverse rate 16, with a small program, fit the reserved interval ([section 40](paper/40-guest.md), Proposition 4.5). Enlarging it means redoing the placement and every count.

## 3. Lean

Kernel-checked and committed this session, all with the standard axioms only: the fresh reply split (`Duplex`), lazy sampling of a uniform permutation with a monadic querier (`Completions`, `Querier`, `Lazy`, `Independent`, `Stopped`), the Spec prover and verifier as queriers (`Natural`, `Oracle`), the target statement and the binding predicate (`Indistinguishable`, `Extracts`), and stages 1, 2, 3, 5 and 6 of the native layer under `Privacy/Native` (`FsTree`, `Labelled`, `Structured`, `Chains`, `Fresh`, `Budget`, `Collisions`).

The open obligation is `ReferenceComparisons g rank ref` of `Indistinguishable.lean` for a concrete wrapper. The plans are in [lean-plan](lean-plan/):

1. **Native layer** ([design](lean-plan/native.md), twelve stages). Next is stage 4, the Spec prover as a structured querier. The design's last section records why the planned equality is false (the winning nonce's call is asked twice, and a waiting rate is flushed once per candidate) and the repair: equivalence after memoization, with five generic lemmas. Then stages 7 to 12: the independent tape experiment and the forcing of the windows, the hiding of unopened nodes, the fast route, the one-attempt and two-attempt low route, the reference law. Stages 8 and 11 carry the risk and have a named-hypothesis fallback. Of the two budget hypotheses of stage 5, the commitment widths are discharged (`Native/Profile.lean`, `Wrapper.verifierBudget`). `Wrapper.TreeCost` is still a named hypothesis. The design gives the plan and a hand estimate of `2^31.5` calls for the honest tree.
2. **Guest** ([design](lean-plan/guest.md), written at the end of the session and not checked against the code everywhere). The wrapper program has no Lean definition. The design recommends a child check written in Lean phase by phase with a refinement proof per Spec phase, an untrusted builder for the dummy work, and a validator whose soundness is proved once. It rules out reusing the compiled recursion guest (its lookups, branches and hash count depend on the child) and a kernel literal (the program is a family indexed by the statement). Its estimate is about 40,000 lines. The Lean generator would become the reference program, so the placement facts of the algebra sections would have to be rerun on its output. `Wrapper.Extracts`, completeness and `Wrapper.FixedShape` are stated or proved on paper only.
3. **Algebra** ([design](lean-plan/algebra.md), about forty stages, written at the end of the session and not checked against the code everywhere). The abstract estimates exist (`Fourier`, `Earlier`, `GraphMoment`, `EndpointBounds` and related). They are not instantiated on the Spec prover's messages, and the certificates have no kernel bridge. The design's estimate: about 13,000 lines to reach the native layer's inputs conditional on one named statement per paper step and on the Rust certificates, and 45,000 to 60,000 lines to prove everything with Weil's bound assumed.

## 4. After the first version

The agreed order is to finish this version, then work on a second one whose goal is a much faster prover. Under zero verifier change and no assumption on Keccak's rounds, one dummy hash call buys one provable bit of mask, so a redesign of this construction gains perhaps five to ten times. A few seconds most plausibly needs a minor verifier change (standard masking of the sumchecks and blinding of the commitments). The route for the second version has not been chosen.
