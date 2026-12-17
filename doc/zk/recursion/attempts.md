# Sampling the first successful proof

The [outer experiment](lean.md) draws the native permutation once. Its attempts reuse that permutation and have fresh private coins. This distinction matters even when the observer sees a single bit. If half the permutations always accept and the other half always reject, the probabilities of one and two successes at the same permutation are both one half. Redrawing a permutation for the second attempt would give one quarter for two successes.

## One permutation, two trials

Write `Q` for the permutation, `θ(Q)` for the probability that a strict attempt succeeds there, and `V(Q)` for the observer's law conditional on success. On exhaustion the observer can use the same permutation and gets the failure symbol. Where success is impossible, its coefficient is zero, so [the formal experiment](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Attempts.lean) can assign the failure law to `V(Q)` there too.

At a fixed `Q`, the probability of no success in `n` attempts is `(1−θ(Q))^n`. The remaining mass has law `V(Q)`. The theorem `step_retry_eq_capped` proves this for the retry recurrence. [`attempts_eq_first`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Relax.lean) identifies the same distribution by drawing all private coins in advance and using the first successful result in order.

Let `p` be the pass probability of the independent comparison and `S` its conditional view. For a test `f` valued in `[0,1]`, write `V(Q)f` and `Sf` for test averages. The two conditions in `AttemptMoments` bound the following absolute differences by `δ`.

* `|E_Q[(θ(Q)/p) V(Q)f] − Sf|`
* `|E_Q[(θ(Q)/p)^2 V(Q)f] − Sf|`

Both are directly about experiments with fresh private coins. In the second, the observer sees only the first proof and the test contributes zero unless both attempts succeed. The equalities `oneView_trial` and `twoView_trial` give these readings. By `AttemptMoments.of_events` it suffices to check indicators, including the sure event. Applying the [two-trial estimate](twice.md) gives distance at most `18δ + (1−p/2)^n` and failure probability at most `12δ + (1−p/2)^n`.

If a shorter test preserves every strict success with the same proof, [`tv_relaxed`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Relax.lean) adds at most `n` times the single-attempt probability of an extra success. Failure can only decrease. The charges in [`LowSelection`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/LowSelection.lean) use the rational expressions of [twice.py](twice.py) and [light.py](light.py). At the low cap of `2^480`, the strict moment allowance is at most `2^-140` and the extra-pass allowance is at most `2^-613` per attempt. Assuming these comparisons and `p ≥ (7/2048)^57/4`, the resulting distance to the intermediate view is below `2^-132` and failure is below `2^-135`.

## Nonces and query bits

[`Grind.findNonceM_eq`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Grind.lean) identifies the counter chosen by the [ordinary prover](../../../formal/Spec/Prover/Run.lean) at a fixed permutation. It is the length of the failed prefix, starting at counter zero. On exhaustion the prover returns no nonce. Reabsorbing the chosen nonce returns the winning state, and the first challenge after grinding comes from that state.

For independent replies, decompose one reply into its work bit and its conditional law at that bit. With success probability `b`, the first success at counter `i` has mass `(1−b)^i b`. [`Grind.disintegrate`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Grind.lean) proves equality of the entire stopped history with a sampler that draws this index first, then `i` independent replies conditioned on failure and one independent reply conditioned on success. On exhaustion the whole prefix is drawn from the failure law. A challenge independent of the work predicate thus retains its law at every successful index. With `b = 2^-17`, stopping after `2^25` candidates changes the output by at most `2^-360` compared with any longer finite search, even if the output reads every failed reply. Applying this to a fixed native permutation still requires a proof about fresh replies.

For the first level at stack log 30 and inverse rate 16, [`QueryBits.sample_eq`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/QueryBits.lean) identifies the [verifier program](../../../formal/Spec/Verifier/Whir.lean) with ten field challenges followed by decoding. Each of the first nine yields six 28-bit positions, and the last yields three. The equivalence `QueryBits.split` keeps the ordered positions and all 324 unused bits. Under independent uniform challenges, one can draw the 57 positions independently, fill those other bits independently and recover the ten full challenges. The equality `query_average` applies to the verifier's `retExp` for every nonnegative test of the list and full history, including those challenges.

## Low lists

[`LowQueries.eligible`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/LowQueries.lean) checks the [implemented criterion](prototype/src/profiles/joint.rs) on 57 independent uniform 28-bit positions. Restricting them all to `[2^17,2^20)` costs a factor `(7/2048)^57`. Inside this interval, the two counts below `2^18` and `2^19` have marginal binomial laws with parameters `1/7` and `3/7`. The former may be at most 14 and the latter must be between 25 and 40 inclusive. A repeated quotient by sixteen costs at most `binom(57,2)·16/(7·2^17)`. The sum of this and both tail probabilities is at most 56%. This uses a union bound and allows the two counts to be dependent.

For each list, `LowQueries.Retention` supplies a law on tapes or rejection. It requires rejection off eligibility. On eligible lists the remaining probability of rejection and the sum of algebraic distances weighted by successful tape mass must fit the charges of [single.py](single.py), including the extra rank terms and the [joint test](twice.md). The rational charges satisfy `other ≤ 8/1000` and `algebra ≤ (4/5)·2^-137`. The successful mass of each tape under the mixture must be `p` times its comparison probability. Summing first over the tapes gives the lower bound on `p` above. Summing the weighted distances before dividing by `p` bounds the distance averaged over retained tapes by `2^-137`.

## Mixed lists and the fast route

[`Mixed.fill`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Mixed.lean) models two policies on the same ordered draws. A raw list rejects when a position is below `2^17` or repeats a quotient by sixteen. A synthetic list skips the draw and can use up to 256 draws. Both apply the same final test, which may inspect the whole ordered list. A synthetic shortfall counts as failure for its pass probability `h`.

With a slot still open, at most 56 quotients have been used. Hence an independent draw is allowed with probability at least `a = 1−(2^17 + 16·56)/2^28`. By induction on remaining draws, with `k` slots open, the raw probability of eventual success is at least `a^k` times the synthetic one. For an allowed draw apply the induction bound with one fewer slot. For a skipped draw the raw continuation bound with the same number of slots applies again. Since `a^57 ≥ 972/1000`, raw eligibility has probability at least `(972/1000)·h`. No assumption about the frequency of the rank test is needed for this comparison.

The selector stops at 64 passes, the first shortfall, or 1024 lists. Choosing fast therefore requires at least 64 passes even on the full sequence of independent lists with all unused outcomes included. [The route bound](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Routes.lean) charges that event when `h < 1/400000`.

At higher `h`, [`fastCore.bound`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/FastSelection.lean) uses equal per-list rejection probabilities and a conditional comparison including the success indicator. A pass probability at least `124/125` on eligible lists controls the independent experiment's exhaustion at cap `2^26`. A comparison to the native experiment must include both the observer response and the failure bit. The resulting bounds, with the stated final simulation allowance, are distance below `2^-133` and failure below `2^-134`.

These are conditional bounds. Applying them to a particular wrapper requires its native couplings, moment estimates, per-list algebraic comparisons and a single simulator for the complete retained view. The [outer statement](lean.md) records these obligations.

## Joining the nonce and query experiments

The two sampling identities above are checked separately. The next step is to combine them in one equality of laws. Start from a single reply with law `p`, work predicate `ok`, bit law `bit` and conditional reply laws `cond`. The input to `Grind.disintegrate p ok bit cond` is the equality `step p (fun a ↦ fixed (ok a, a)) = joint bit cond`. The readout takes the list of failed replies and either a winning reply or `none`. For the first query list it should retain the winning reply, draw nine further independent replies, then decode their ten challenges in order.

For each Boolean `b`, give a conditional sampler `fill b x` on replies whose challenge is `x`, with `cond b = step (uniform E) (fill b)`. Prove that sampling the challenges first preserves all ten replies jointly by using `fill true` at the winner and `step bit (fun b ↦ fill b x)` at each of the other nine draws. Then apply `QueryBits.disintegrate` to draw `Mixed.positions` and `QueryBits.Extra`. The target equality must hold for every stochastic readout of the failed prefix and either the ten full replies with their ordered positions or exhaustion. This preserves the first challenge already stored by the prover. Sampling an eleventh independent challenge in its place would change the joint law.
