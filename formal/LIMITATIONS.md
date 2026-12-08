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
- A statement's digest binds the statement only up to a Keccak-256 collision.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
- The machine-code proofs (`elf`, `lean_sig_asm`) prove the contracts of the five functions that rustc's leanXMSS and leanSPHINCS verifiers share, and that rustc's whole leanXMSS verifier `xmss_verify` on x86-64 and AArch64 returns `LeanXmss.verifyWithKeccak` of its byte inputs (`NativeRustc{X64,Arm}.XmssVerifier.verify_correct`, `verify_confined`). That theorem holds wherever the code is placed in a Kraken `Host`; no binding links the proved code, and on AArch64 it assumes a return address in X30 other than the entry. No such theorem exists for leanSPHINCS. Kraken's instruction semantics and parsers, and the assembler, are trusted ([`elf/README.md`](elf/README.md)); Kraken lets `ret` reach a non-canonical x86-64 address, where hardware faults.
- The kernel checks each declaration once, when the build adds it; nothing replays the compiled modules but those of the machine-code proofs (`elf`, `lean_sig_asm`, by `tools/kernel-replay.sh`). The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach.
