# One child, with fresh hint padding

Run from the root of the leanVM reference on a build host. This directory is a separate Rust workspace. See [the checks and costs](../checks.md) and [the current research](../status.md).

## Proof files

Separate verification needs only two files. Use a fresh directory on a build host. In this example Cargo writes the executable under the prototype. If `CARGO_TARGET_DIR` is set, look under that directory instead.

```sh
export THREADS=8
p=doc/zk/recursion/prototype
python3 -I -B "$p/bounded.py" build
exe=${CARGO_TARGET_DIR:-$p/target}/release/hint-wrapper
"$exe" --example private-example
mkdir public-example
cp private-example/statement.bin public-example/
"$exe" --wrap public-example/statement.bin private-example/private-1.proof public-example/outer.proof
"$exe" --check public-example/statement.bin public-example/outer.proof
```

The first command that uses the executable makes two different accepted child proofs for a single statement. Keep both children, the random source and all output on the prover's console private. The default source is `/dev/urandom`. Set `WRAPPER_COINS` to the path of a private byte stream to supply your own coins. The prover checks the supplied child and shape, then uses the [bounded sampler](src/retain.rs). It creates a fresh output file and refuses to overwrite an existing proof.

The public file begins with 32 input bytes, then eight little-endian 64-bit integers giving the memory logarithm, six row counts and the logarithm of the inverse rate. The rest is the stacked bytecode in little-endian 64-bit limbs. Use a trusted statement for the intended program and input. The shape must fit the [fixed schedule](../schedule.md). This research driver expects well-formed local files and can panic on an error.

The [reader](src/files.rs) rebuilds the fixed outer program using only the statement. It passes this program, the public input and the ordinary proof bytes to `verifier::verify_execution`. It has no child or hint stream. It does not check how the prover sampled its coins or selected a proof.

## One program at 376 pairs

Use a release build on a host with ample free memory. The following commands exercise the [single layout](../single.md), [mixed positions](../mixed.md) and [private sampler](src/retain.rs).

```sh
python3 -B doc/zk/recursion/prototype/bounded.py clippy -- -D warnings
THREADS=8 python3 -B doc/zk/recursion/prototype/bounded.py run -- --wide-ranks 376
THREADS=8 python3 -B doc/zk/recursion/prototype/bounded.py run -- --wide-layout 376
BENCH_TRACING=1 THREADS=8 python3 -B doc/zk/recursion/prototype/bounded.py run -- --wide-mean 376 1
```

The last argument is the number of retained proofs per witness. The example child has two different witnesses with the same statement. Each attempt checks that child inside one ordinary guest. The benchmark verifies the retained proof with the existing verifier. Keep the console output private. It reports the witness, retries and diagnostics. The measured span `large_retained` covers the selector and all attempts. Building the reusable program is separate.

The [private build](bounded.py) generates a copy of the prover's nonce search in the target directory. It caps each search and marks exhausted attempts for rejection. Only a successful ordinary proof can be retained. The build checks the presence of the limit at compile time. A normal Cargo invocation leaves the original unbounded search in place. No file under `crates` is changed. The [shared list](../protocol/src/list.rs) is used by the [certificate checker](../protocol/) and the sampler. At 376 the simple example pairs of the older diagnostics are unused.

The [finite comparison](../routes.md#statement) needs genuinely independent uniform bytes and an ideal native permutation. The driver uses the host random device, the ordinary concrete hash and the private benchmark log. It is a research prototype. There is no machine proof linking the code to the paper or implementation of the paper's simulator. A real run of the slow route has an impractical worst case.

## Smaller guest

```sh
cargo run --release --manifest-path doc/zk/recursion/prototype/Cargo.toml -- --layout
cargo run --release --manifest-path doc/zk/recursion/prototype/Cargo.toml -- --compact
THREADS=16 cargo run --release --manifest-path doc/zk/recursion/prototype/Cargo.toml -- --padded
BENCH_TRACING=1 THREADS=16 cargo run --release --manifest-path doc/zk/recursion/prototype/Cargo.toml -- --trial
```

The layout mode builds both child proofs and checks the placement, guest IV and stack sizes. Compact runs the guest with no random padding. Padded runs the fixed layout on both witnesses with independent random advice. Use `--one` for the first padded run only. The diagnostic mode `--trial` verifies a single padded proof and prints the filter decision without retrying. Reserve a host with ample free memory for the padded mode. The first codeword has `33·2^27` base field entries.

[The build script](build.rs) uses the existing verifier sources. It specializes the walk to field expressions that write the guest program. [The transcript](src/transcript.rs) implements the guest sponge on those expressions. [The opening code](src/opening.rs) checks the pruned paths using fixed-length arrays. [The position weights](src/form.rs) use the factored computation of `keccak_form` in the guest. [The placement](src/pad.rs) reserves the dummy rows and relocates the real work. Its random advice goes through the ordinary witness stream and uses the host random device. Each proof verdict uses the unmodified native verifier.

For padded proofs [the tape reader](src/tape.rs) takes the successful verifier read, repeats the public draws using the same sponge source and checks its cursors and first query list. [The filter](src/filter.rs) checks the public conditions in [the sampling argument](../tests.md). The driver retries with new hints at most 1024 times including the first trial. Layout mode exercises the filter on synthetic data with a prescribed set of positions and includes two negative tests. All these are tests of the implementation. The driver does not simulate or estimate the distribution of a hidden proof.

## Large diagnostic guest

The following commands use the same release binary as above. A second argument after any `--wide-` option gives the number of rows per label. Use 492 for [the early rule](../early.md), the default, 527 for [the first linear solve](../responses.md) or 593 for [the finite sampling variant](../probes.md). For instance `--wide-both 593` proves both witnesses with the largest growth allowance.

- `--wide-plan` assigns the physical call positions, modes and order pairs in the [new layout](../early.md).
- `--wide-ranks` exercises the public weights with a fixed synthetic tape including queries in each of the two low ranges. It forces a short segment degree, a repeated pack profile and repeated query quotients in separate controls.
- `--wide-layout` lowers the two child checks, includes all the reserved dummy work and compares the public bytecode digests. It checks the actual stack log and number of lanes with the verifier. It exercises the [arithmetic](../arithmetic.md) and [opening](../opening-endpoints.md) tests on the fixed synthetic tape with negative controls.
- `--wide-execute` additionally supplies the randomized streams, runs both guests with the experimental executor and checks for reads of absent cells.
- `--wide-filter` repeats the diagnostic proof with fresh hints at most six times per child and reports the first pass of the implemented weight, opening and arithmetic checks. This small cap only exercises rejection and does not claim any privacy parameter.
- `--wide-proof` uses the first child, creates one ordinary outer proof in low memory mode and checks it with the existing verifier. Use `--wide-both` to prove both witnesses. These proof modes replay the public transcript through the first 57 queries, checking them against the verifier and reporting the new cutoff test and binary rank separately. When eligible they also run [the public weight tests](src/profiles.rs), followed on success by [the memory tests](src/filter.rs). A failed test here gives a diagnostic and does not trigger a retry. Use a host with ample free memory. A full first codeword alone has `61·2^28` base entries.

The [plan](src/plan.rs) uses two lists of 61 pairs, 96 pencil slots, 50 slots for a basis and the maximum number of additional one-label steps. [Memory placement](src/memory.rs) includes the marked paths, multiplication graph and contiguous region of private words. [The builder](src/wide.rs) interleaves the extra reads with the calls. On a read of an output before its call the actual executor links the two unwritten cells. The later write fills both. The first two slot cells remain pinned to zero. The six groups of fresh untaken jumps start at the next aligned position after the child checks.

**Diagnostic only.** The public pairs in `example_pair` are simple data for testing the memory runs and the ordinary protocol. They do not implement the paper's choice of spanning pairs. These modes have no test of all the required spans, no full tape filter and no simulator.

## Larger layout, public arithmetic

`--rank-signatures` and `--confirm-signatures` run the two exhaustive [split calculations](../splits.md) for dependencies on two queries. Set `THREADS` for the existing prover pool. `--high-ranks` includes the complete check on the seven highest of the twelve factors. `--query-bases` constructs [the partition](../bases.md) of all eligible quotients into bases of 64 points and checks the final pairs again.

`--larger-bases` and `--low-cubes` check the three-group matching and the moment of the low ranks in [the wider matrix](../threes.md). `--high-pairs n` checks the first `128n` eligible groups, where `n` goes up to 2032. The full pair run is long.

`--fixed-projection` checks the coefficients of [the projected functions](../fixed.md) on the high six factors. It covers every nonzero binary sum at each degree from two through six. `--short-projection` checks the smaller domain in each high class and uses seven factors on the exceptional forms.

`--early-ranks 1024` samples 1024 lists under the [weaker restriction](../early.md) and tests the single remaining base matrix. `--high-ranks` checks the high factors for [the larger interpolation bound](../base.md) by enumerating quotients.

`--grid-ranks 64` samples 64 sets of independent field points and positions, conditional on the cutoff and distinct quotients in [the public tests](../combined-weights.md). It checks the three binary ranks. `--base-ranks 64` skips the large grid. The grid check first tries a fixed subset. If that does not have full rank it uses all positions. Both modes use the host random device and the real verifier's normalized subspace polynomial evaluations. They do not build the larger guest or use child proofs or hash states. Sample success is separate from the pass probability needed for the comparison.
