# Limitations

What the end statements do not prove: each project's `<Root>.Statement.Theorems` (`leanvm/Theory/Snark/Theorems.lean`, `leanvm/Security/LeanVm.lean`, the main theorem, `apps/aggregation/Guest/Statement/Theorems.lean`, `leanvm/Theory/Executable/Theorems.lean`, `leanvm/Theory/Pcs/Theorems.lean`, `apps/lean_xmss/LeanXmss/Statement/Theorems.lean`, `apps/lean_sphincs/Sphincs/Statement/Theorems.lean`, `apps/lean_da/LeanDa/Statement/Theorems.lean`) and the corollaries `Zkvm.Statement.Corollaries` (`leanvm/Theory/Zkvm/Corollaries.lean`) and `Guest.Statement.Corollaries` (`apps/aggregation/Guest/Statement/Corollaries.lean`).

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- leanXMSS's theorem is about the specification's key, one tree over all `2^32` one-time keys. A pruned key (a range of leaf indices, the subtrees outside it replaced by random surrogate nodes) is not the statement's scheme.
- Each signature scheme's unforgeability game has one key (`Statement/SufCma.lean`, `forgeryGame`). Several keys of one seed, as pruned leanXMSS keys allow, are not covered.
- Correctness is not proved for leanXMSS or leanSPHINCS: no end statement says that an honest signature verifies.
- leanSPHINCS's end statement covers a key's first 340,000 signatures (`Sphincs.signatureLimit`), and nothing counts them: past the limit the signer keeps signing and the theorem says nothing.
- A statement's digest binds the statement only up to a Keccak-256 collision.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^16` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
- The guest's statement takes its bytecode as data: `Guest.guestProgram` (`apps/aggregation/Guest/Statement/LeanVmGuest.lean`) is the instructions in `apps/aggregation/Guest/Statement/Data/`, which `cd formal/apps/aggregation && scripts/regen-guest.sh` writes (its `export` step, `scripts/guest-export`, compiling `guests/lean_ethereum.py` at the same commit); they are gitignored, never committed (some files are over the repository's 1 MiB cap). No Lean file pins their digest: the pin is the Rust's, the bytecode's Fiat-Shamir IV `1e2ebbeb81707552d1105b08c67fb663d162bfb4b416a03b39f8f93b375dc5dc` at `PROTOCOL_VERSION` 2 (`protocol_version_pins_the_guest`, `crates/aggregation/src/tests.rs`), and `lake exe node-vectors` checks that `deployedIv guestProgram` is the IV the Rust reports, so the generated program is the bytecode the Rust proves.
- M3 instances supply their own table fidelity and hook specification: the generic wire M3's soundness (`Snark.M3.Generic.core_sound`, and through it `Snark.M3.Generic.stacked_sound`) asks each instance for its table fidelity (`TableFid`, at every good read of the bus phase) and its boundary hook's specification (`HookSpec`); leanVM discharges them with its leanISA proofs. Deriving them from the wire's block and placement data (a data-level fidelity) is future work.
- Batch knowledge soundness counts the verifications inside `Q`: the batch adversary pays for verifying the proofs it outputs, so its bound is at its own permutation calls plus every verifier's (for leanVM, `Q + k · 13708 · 2^30` for `k` proofs), not at its own calls alone. Likewise the transcript its extractor reads on a pair (`o.transcript`, `leanvm/Theory/Snark/Compiler/BcsBatch.lean`) is the whole run's, the verifiers' permutation queries across the `k` pairs included, not the adversary's queries alone.
- LeanDA (`lean_da`) is not composed with the zkVM argument: its theorems (position binding, the membership test's soundness) are over the model's permutation, and no end theorem derives them from an accepted leanVM proof of the guest's in-circuit DA check.
- The machine-code proofs (`apps/elf`, `apps/lean_sig_asm`) cover the leanSPHINCS verifier on x86-64 and AArch64 as the pinned build compiles it (`apps/lean_sig_asm/rustc/build.sh`: no `std`, SSE and NEON off), not as a workspace build with `target-cpu=native` does, and not the leanXMSS or leanVM verifiers. They rest on what [`apps/lean_sig_asm/TCB.md`](apps/lean_sig_asm/TCB.md) lists as checked or trusted, not proved: Kraken's instruction semantics and parsers, the assembler, the linker and the loader among them.
- The kernel checks each declaration once, when the build adds it. `lean.yml`'s nightly and manual runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` do not, and `check-all.sh` replays only `apps/elf` and `apps/lean_sig_asm`. The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach until the next nightly run.

## Scope of the generic layers

- One stack per argument: `PolyCommitment` commits one stacked column, the run's first commitment, and the compiler opens every claim on it at the end. A polynomial IOP with several adaptively committed oracles is not covered; several polynomials committed at once are packed into one stack.
- The field, the hash and the caps are fixed, by design: the generic layers abstract the IOP and the commitment scheme, not `K`, `E` or Keccak-f[1600], nor the caps the Fiat-Shamir errors take (proofs of work of at most `64` bits, hash inputs of at most `2^37 + 9` bytes, commitments at most `128` words wide, at most `2^30` permutation calls per verifier query).
