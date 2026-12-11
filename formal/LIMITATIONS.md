# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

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
- The machine-code proofs cover the pinned leanSPHINCS verifier (`elf`, `lean_sig_asm`) on x86-64 and AArch64, not a workspace build with `target-cpu=native` or the leanXMSS verifier. The leanVM assembly and its proof development (`elf`, `lean_vm_asm`) target protocol v5, not v6. The VM proof assumes the caller supplies the prepared program and does not cover the aggregation wrapper. See [`lean_sig_asm/TCB.md`](lean_sig_asm/TCB.md) and [`lean_vm_asm/TCB.md`](lean_vm_asm/TCB.md) for what is checked or trusted, including Kraken's instruction semantics and the loader.
- The kernel checks each declaration when the build adds it. The nightly and manual `lean.yml` runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` do not. `check-all.sh` replays only the machine-code projects `elf`, `lean_sig_asm` and `lean_vm_asm`. The source scans (`formal/tools`) forbid the ways to skip a check that they can see, but a metaprogram that builds an option name from pieces is out of their reach until kernel replay.
