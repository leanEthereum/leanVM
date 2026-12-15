# Machine-code proofs of the prover's transcript

This package is to prove that the machine code rustc gives the prover's Fiat-Shamir state (`crates/fiat_shamir_prover/src/state.rs`) computes the verifier's transcript of `formal/Statement/Verifier/Transcript.lean` and stays within its memory, on x86-64 and AArch64, as `formal/lean_sig_asm` proves the signature verifiers. The statements, the pinned assembly, the ingested programs and the model are here. The proofs over the machine code are not: `ProverAsm.Transcript.X64.theorems_of_open` and `ProverAsm.Transcript.Arm.theorems_of_open` give the end theorems from the open lemmas of `ProverAsmTodo/`, and nothing proves those. [`TCB.md`](TCB.md) says what is proved, checked and trusted, and what is out of scope.

The transcript is the first block of the package. Each block has a directory `Transcript/` in every library.

## The entry points

`rustc/transcript.rs` exports four functions over caller memory, each a call of the crate's code at a scalar's three limbs (`FiatShamirState<[u64; 3]>`, 240 bytes):

| entry point | crate | sponge after, in the statement |
| --- | --- | --- |
| `transcript_new(fs, iv, public_input)` | `FiatShamirState::new` | `seeded iv publicInput` |
| `transcript_observe(fs, x)` | `observe` | `observed sponge x` |
| `transcript_sample(fs, out)` | `sample` | `(sampled sponge).2`, the challenge `(sampled sponge).1` at `out` |
| `transcript_absorb_nonce(fs, nonce)` | `absorb_nonce`, the step that ends a grind | `nonceBound sponge nonce` |

`duplex` and `absorb` are not exported: rustc inlines them into the four. A fifth export, `transcript_keccak_f`, has no statement ([`TCB.md`](TCB.md), "The build").

## Statements

- `ProverAsm/Statement/Transcript/Spec.lean`: `seeded`, `observed`, `sampled` and `nonceBound`, each the verifier's `Sponge` transition (`seedInput`, `absorb`, `squeeze`, `absorbNonce`) at Keccak-f[1600].
- `ProverAsm/Statement/Transcript/Layout.lean`: `StateBytes`, the 240 bytes of a state of a sponge.
- `ProverAsm/Statement/Transcript/X64.lean` and `Arm.lean`: for each entry point its hypotheses (`NewHyps`, `ObserveHyps`, `SampleHyps`, `AbsorbNonceHyps`), its regions, and the statements `NewCorrect`, `NewConfined` and the six others; the record `Theorems` holds the eight.

A `Correct` statement says: in any Kraken `Host` that places the entry point's program and those of its callees (`keccak_f` and `memcpy` of `formal/lean_sig_asm`, and `memset` on x86-64), from any entry state that meets the hypotheses, every execution returns to the caller with the state at the first argument a state of the sponge named above, every byte outside the state, the output and the stack frame as at entry, and the callee-saved registers kept. A `Confined` statement is the same from the entry state with every byte outside the declared regions unmapped. These modules import no proof (`formal/tools/statement-scan.py`).

## Libraries

| library | holds |
| --- | --- |
| `ProverAsmStatement` | `ProverAsm/Statement/`, above |
| `ProverAsm` | the root theorems, `ProverAsm/Transcript/{X64,Arm}.lean` |
| `NativeProver` | the model on lanes (`NativeProver/Transcript/Model.lean`: `Holds` and the steps that keep it) and its relation to the bytes (`Layout.lean`) |
| `NativeRustcProver{X64,Arm}Code` | the programs ingested from `rustc/asm/transcript-*.s`, `Transcript/Code/` |
| `NativeRustcProver{X64,Arm}` | the proofs over those programs, `Transcript/Proof/` |
| `ProverAsmWitness` | `ProverAsm/Witness/`: the hypotheses are not vacuous |
| `ProverAsmTodo` | the open lemmas, a structure per entry point and architecture |

## The assembly

`rustc/build.sh` compiles `rustc/transcript.rs` with the compiler `formal/lean_sig_asm/rustc/rust-toolchain.toml` pins, for both musl targets, and writes `rustc/asm/transcript-{x86_64,aarch64}.s`. `rustc/SHA256SUMS` pins the two files.

```bash
rustc/build.sh            # build, and fail if the hashes are not the pinned ones
rustc/build.sh --check    # reproduce the pinned hashes in two fresh trees at different depths
rustc/build.sh --pin      # build and pin the hashes
rustc/ingest/aligns.sh    # write the alignment files the ingestion reads (--check: fail when stale)
rustc/ingest/shared.sh    # keccak_f, memcpy, memset and the round constants are lean_sig_asm's
```

After a change to the Rust or the compiler: `rustc/build.sh --pin`, `rustc/ingest/aligns.sh`, `rustc/ingest/shared.sh`, then `lake build`.

## Building

```bash
lake build    # every library, with warnings as errors
```

The package requires `formal/lean_sig_asm`, `formal/elf` and `formal/Statement` by path, and Kraken and Mathlib at the commits `formal/lean_sig_asm` pins.
