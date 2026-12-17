# What the Lean result means

**Reduction to two comparisons.** The [outer experiment](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Experiment.lean) uses `LeanVM.Prover.prove` and `LeanVM.leanVmVerifier`. The theorem [`mixed_reduction`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/MixedView.lean) has explicit hypotheses. It gives statistical distance below `2^-130` and probability of failure below `2^-130` if the hypotheses hold. It does not yet prove them for the wrapper in [the file driver](prototype/README.md#proof-files).

## What is fixed

A [child statement](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Native.lean) consists of a program, public input and eight exact size words. A child is a list of bytes accepted by the ordinary verifier with concrete Keccak and that announcement. The two public statements share the public input. The wrapper program, the execution function from child bytes and private coins and the rule on candidate outer proofs are fixed before choosing a child. The execution receives neither the native permutation nor a route selector. The outer prover has inverse rate 16 and a nonce search of at most `2^25` candidates. The private test sees only the route, native permutation and proof.

The experiment fixes the statement, child and auxiliary information independently of a uniform native permutation. The prover uses that one permutation for all comparisons, attempts and observer answers on a run. The independent private coins are uniform on a finite type. The selector is sampled separately. One branch allows `2^26` attempts, the other `2^480`. Each attempt proves the same program. No branch omits the child by design. Proving this last fact of the concrete guest is a separate obligation.

The observer can apply any test of the proof bytes or failure, with up to `2^32` adaptive classical permutation queries in either direction combined. Each continuation can store the entire query history. A fixed observer can delay any initial queries until after receipt by ignoring the proof for those queries. It can never query the native oracle used by the other experiment. The simulator supplies proof bytes or failure and a completed permutation from the route and fresh randomness, with no argument for the child or the observer. A single simulator must serve every accepted child and every observer. These finite laws impose no polynomial time bound.

## What the theorem uses

| Obligation | What the kernel checks given that input |
| --- | --- |
| Any public rank test on ordered lists of 57 positions | [`Mixed.choice_le`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Mixed.lean) checks the selector with at most 256 draws per list and 1024 lists, stopping at 64 passes or the first shortfall. [`private_choice`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Routes.lean) handles every possible test frequency. |
| Fast independent laws with the same rejection probability per list, conditional error and pass bounds, plus the native and final comparisons | [`fastCore.bound`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/FastSelection.lean) gives distance below `2^-133` and failure below `2^-134` at test frequency at least `1/400000`. |
| Remaining rejection and algebraic error for each eligible low list | [`LowQueries.Retention.bound`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/LowQueries.lean) derives both the retained mass and mean error using the exact low interval and the three tail counts. |
| The one-attempt and two-attempt estimates using a common permutation, a bound on additional successes of the shorter test, and a comparison on the retained view | [`LowComparison.bound`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/SlowView.lean) gives distance below `2^-131` and failure below `2^-135` on the low path. |
| Both route estimates | [`wrapper_budget`](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Comparison.lean) gives a bound below `2^-130` even on the sum of the distance and failure probability for one observer and child. |

`Wrapper.published` identifies the precise successful execution and gives the native verification verdict. `Wrapper.real_eq_attempts` connects taking the first success in a list of independent draws with the finite model of [shared-oracle retries](../../../formal/Proofs/lean_vm/LeanVM/Privacy/Attempts.lean). `StatisticalPrivacy.two_children` bounds the distance of the views for two accepted proofs of the same public statement by `2^-129`, given the comparison to one common simulator. The internal use of a private seed in place of an unbounded list of bytes preserves the exact public distribution. No seed or attempt count is supplied to the observer.

## Remaining work

Construct the specific guest execution, policy and simulator as Lean functions. The [conditional quadratic estimate](fourier.md) now treats one joint disclosure. Connect the protocol measurements to the [linear and quadratic results](certificate.md), including the rank certificates, product comparisons, openings and their public translations. Establish the couplings for the native hash and the one-attempt and two-attempt inequalities for those functions. Check the trace sizes and prove that an extracted execution gives an accepted child. The premise on a retained view requires a joint law on the whole message, including queries and failure. Passing a numerical test, finding an accepting instance or giving an arbitrary comparison law cannot discharge it.

The reference is `19c26904826cac2c5c32ba45cf6d981b83ad398a`. Builds use a private h3 workspace with that specification and Lean and Mathlib v4.36.0. See the [check record](checks.md). No equivalence between the executable Lean model and the Rust prototype follows from these builds.
