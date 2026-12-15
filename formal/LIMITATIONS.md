# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- leanXMSS's unforgeability is not proved here: no end statement bounds the probability of a leanXMSS forgery. Its proof is in [ethereum/lean-xmss](https://github.com/ethereum/lean-xmss).
- leanSPHINCS's unforgeability is not proved here: no end statement bounds the probability of a leanSPHINCS forgery. Its proof is in [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).
- The schemes' key generation and signing (`Statement/LeanXmss.lean`, `Statement/LeanSphincs.lean`, and SHAKE256 in `Statement/HashSignatures.lean`) are read by no theorem, only by `signature-kat`: they are reference definitions checked by known answers, not proved.
- Nothing here proves that `Statement/LeanXmss.lean` and `Statement/LeanSphincs.lean` are the schemes those repositories' unforgeability theorems are about: only the known answers and the reference vectors tie them.
- A pruned leanXMSS key (`LeanXmssExpandedSecretKey::pruned`, which the benchmarks and the tests sign with) is not the specification's key: its public key differs.
- The leanSPHINCS signer does not count a key's signing requests against `SIGNATURE_LIMIT`: keeping within it is the caller's task.
- Correctness is not proved for leanXMSS or leanSPHINCS: no end statement says that an honest signature verifies.
- A statement's digest binds the statement only up to a Keccak-256 collision.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^16` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
- The machine-code proofs (`elf`, `lean_sig_asm`) cover the leanSPHINCS and leanXMSS verifiers on x86-64 and AArch64 as the pinned build compiles them (`lean_sig_asm/rustc/build.sh`: no `std`, SSE and NEON off), not as a workspace build with `target-cpu=native` does, and not the leanVM verifier. The bindings run the proved code on Linux x86-64 and AArch64 only, and only in a binary whose link keeps the proved instructions. The proofs rest on what [`lean_sig_asm/TCB.md`](lean_sig_asm/TCB.md) lists as checked or trusted, not proved: Kraken's instruction semantics and parsers, the assembler, the linker and the loader among them. Kraken's x86-64 `ret` reaches a non-canonical return address, where a processor faults ([AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301)), so for a caller whose return address is non-canonical the x86-64 theorems describe a return the processor does not make (`TCB.md`, "x86-64 return to a non-canonical address").
- The kernel checks each declaration once, when the build adds it. `lean.yml`'s nightly and manual runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` do not, and `check-all.sh` replays only `elf` and `lean_sig_asm`. The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach until the next nightly run.
