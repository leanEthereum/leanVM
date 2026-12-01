# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- No Keccak-256 collision is found in the guest's execution.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- leanXMSS and leanSPHINCS are EthLib's specifications (`EthLib.Cryptography.Xmss`, `EthLib.Cryptography.Sphincs`, at the commit `Statement/lakefile.toml` pins), part of what a reviewer reads; their security proofs are EthLib's, carried to the statement's game.
- The statement's random-permutation model is EthLib's, from two of EthLib's proof modules at the commit `Statement/lakefile.toml` pins: the oracles `π` and `π⁻¹` and their lazy sampling (`EthLib.Cryptography.Proofs.LazyPermutation`), and the finite enumeration of the Keccak state that a uniform state is drawn from (`EthLib.Cryptography.Proofs.Hash.Keccak.StateSpace`). A reviewer reads both as part of the statement, with the five proof modules they import: `EthLib.Cryptography.Proofs.Hash.Keccak.Permutation`, `EthLib.Cryptography.Proofs.Hash.Keccak.State`, `EthLib.Cryptography.Proofs.Hash.Keccak.Basic`, `EthLib.Base.Proofs.Bytes` and `EthLib.Cryptography.Proofs.EvalDistEq`.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
