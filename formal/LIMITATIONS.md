# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- leanXMSS's theorem is about the specification's key, one tree over all `2^32` one-time keys. A pruned key (a range of leaf indices, the subtrees outside it replaced by random surrogate nodes) is not the statement's scheme.
- Each signature scheme's unforgeability game has one key (`Statement/SufCma.lean`, `forgeryGame`). Several keys of one seed, as pruned leanXMSS keys allow, are not covered.
- The games charge the adversary only its own calls of `π` and `π⁻¹`, bounded on every path whatever the answers. leanSPHINCS's bound carries an additive 815, under the 829 calls of the forgery's verification: a bound of `q / 2^143` with the verification's calls charged to `q`, or with the calls bounded with probability one rather than on every path, is not stated.
- Correctness is not proved for leanXMSS or leanSPHINCS: no end statement says that an honest signature verifies.
- A statement's digest binds the statement only up to a Keccak-256 collision.
- A declared signature claim names a key and a message only up to a Keccak-256 collision: the guest hashes a signature's hinted claim cells without checking they are a claim's, so the witness may hold a claim by other cells with the same digest (`SignatureClaimsHeld`).
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- leanVM's completeness covers only executions whose `KECCAK` table holds exactly the run's `KECCAK` steps, each once (`Execution.KeccakRowsExact`): a valid execution whose table holds other rows too is not in its scope.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
- The machine-code proofs (`elf`, `lean_sig_asm`) cover the leanSPHINCS verifier on x86-64 and AArch64, and not the leanXMSS or leanVM verifiers. They rest on what [`lean_sig_asm/TCB.md`](lean_sig_asm/TCB.md) lists as checked or trusted, not proved: Kraken's instruction semantics and parsers, the assembler, the linker and the loader among them.
- The kernel checks each declaration once, when the build adds it. `lean.yml`'s nightly and manual runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` do not, and `check-all.sh` replays only `elf` and `lean_sig_asm`. The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach until the next nightly run.
