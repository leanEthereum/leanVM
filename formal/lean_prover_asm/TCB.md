# What the prover transcript's machine-code proofs trust

This page lists what stands between the statements of `formal/lean_prover_asm` and the prover's transcript as it runs. Each claim has one of three labels. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a script or a test that runs on concrete inputs or artifacts, and can miss a case. **Trusted**: no proof and no check. [`README.md`](README.md) lists the statement files and the build.

## What is proved

**Not proved: the end theorems.** `ProverAsm.Statement.Transcript.X64.Theorems` and `ProverAsm.Statement.Transcript.Arm.Theorems` have no proof. `ProverAsm.Transcript.X64.theorems_of_open` and `ProverAsm.Transcript.Arm.theorems_of_open` give them from the sixteen lemmas of `ProverAsmTodo/Transcript/{X64,Arm}/` (a `Confined` and a `Correct` lemma per entry point and architecture), which are hypotheses, not theorems. No file of the package holds `sorry` or an axiom.

**Proved.**

- `NativeProver.Transcript.holds_seeded`, `holds_observed`, `holds_sampled` and `holds_nonceBound`: the steps of `state.rs` on lanes (`NativeProver/Transcript/Model.lean`) compute the verifier's `Sponge` transitions that the statements name.
- `NativeProver.Transcript.stateBytes_of_holds` and `holds_of_stateBytes`: the statement's `StateBytes` is the bytes of the model's three values.
- `NativeRustcProver{X64,Arm}.Transcript.rcAt_of_callHyps`: the statement's round constants meet the contract of `keccak_f`.
- `ProverAsm.Witness.stateBytes_exists`: every sponge with at most four scalars waiting has a state.
- In `formal/lean_sig_asm`: the contracts of `keccak_f`, `memcpy` and `memset` on the programs the statements place.

## The statement

- **The specification is the verifier's.** `seeded`, `observed`, `sampled` and `nonceBound` are `Id.run` of `LeanVM.Protocol.Compile`'s `absorb`, `squeeze` and `absorbNonce` at `keccakF1600`, and `seedInput` (`formal/Statement/Verifier/Transcript.lean`). No private model stands in the statement.
- **Trusted: the layout.** `StateBytes` gives the 240 bytes the layout the pinned compiler chose for `FiatShamirState<[u64; 3]>`, read from the pinned assembly: the tag of `ground`, its three limbs, the 25 lanes, the count. Rust does not fix this layout. A compiler that moves a field fails the proofs, not the statement.
- **Hypotheses.** A caller establishes for each call: the stack mapped below the stack pointer for the entry point's budget; the round constants at their label; the state, the inputs and the output mapped, not wrapping, and apart from the stack, the round constants and each other; on x86-64 the GOT slots of `memset` and `memcpy` for `transcript_new`, and the return address at `rsp`; on AArch64 a return address outside the placed programs. `transcript_observe` and `transcript_absorb_nonce` also require that no grind's challenge waits (`sponge.ground = none`): the code traps otherwise (`absorb`'s `assert!`), and the statements say nothing of a trap.
- **At most four scalars wait.** `StateBytes` requires `sponge.pending.length ≤ rateScalars`. Every state the four entry points leave meets it.

## The build

- **Checked: the assembly is this commit's Rust.** `rustc/build.sh --check` builds the two files twice in fresh trees and compares them with `rustc/SHA256SUMS`.
- **Trusted: the limbs are `E`.** The code is compiled at `F = [u64; 3]`, the three limbs of a scalar, since `verifier` needs `std`. The crate's test `the_state_over_limbs_is_the_state_over_e` compares that state with the one over `verifier::E` on a run of the four steps. A test, not a proof, connects the two, and so connects the proved code to what `ProverState` runs.
- **Trusted: the prover runs this code.** Nothing links the pinned assembly into the prover: the prover's build compiles `state.rs` at `verifier::E` with its own flags and target features. The statements are about the pinned assembly's instructions. No linked-ELF checker and no binding ships these entry points.
- **An unstable compiler flag.** `build.sh` passes `-Z inline-mir=no` (under `RUSTC_BOOTSTRAP=1`, for the entry crate only), without which rustc's MIR inliner copies `keccak_f` into each caller and the proved function is not called. `transcript_keccak_f` is exported for the same reason: with a second caller LLVM keeps `keccak_f` outlined. It is a tail jump to `keccak_f` and has no statement.
- **Checked: the shared functions.** The statements place the `keccak_f`, `memcpy` and `memset` programs of `formal/lean_sig_asm`, ingested from its `signatures-*.s`. `rustc/ingest/shared.sh` checks that the transcript assembly's own copies have the same instructions, and the round constants the same bytes. It compares text, after renaming local labels.
- **Checked: the alignment files.** `rustc/ingest/aligns.sh --check`.
- **Not checked yet: the ingestion.** No `faithful.sh` assembles the ingested entry points and compares them with rustc's assembly, as `formal/lean_sig_asm/rustc/ingest/faithful.sh` does there.
- **Trusted, as in `formal/lean_sig_asm`:** Kraken's instruction semantics and parsers, the assembler, and the items of "Assumptions outside the model" in [`../lean_sig_asm/TCB.md`](../lean_sig_asm/TCB.md).

## Open gaps

- The sixteen machine-code lemmas, above.
- `grind`'s search: `dyn Search`, the batched `keccak256::first_nonce`, and the choice of the smallest nonce. Only the step after the search, `absorb_nonce`, is an entry point.
- `ProverState`: its `Vec` transport, `add_scalar` and the proof's bytes.
- `merkle.rs`, every SIMD path, and every thread.
- `from_label` and `sample_vec`, which hash a label and loop over `sample`.
- The link from the proved bytes to a shipped prover: no linked-ELF checker, no binding, no witness on a linked layout.
- No witness that the hypotheses of an entry point hold together on a machine state: `ProverAsm/Witness/` has the layout's only.
- No CI job, no entry in `formal/check-all.sh`, no owner in `.github/CODEOWNERS`.
