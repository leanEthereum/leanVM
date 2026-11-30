# Limitations

What the end statements do not prove: each project's `<Root>.Statement.Theorems` (`snark/Snark/Statement/Theorems.lean`, `zkvm/Zkvm/Statement/Theorems.lean`, `guest/Guest/Statement/Theorems.lean`, `pcs/Pcs/Statement/Theorems.lean`, `lean_xmss/LeanXmss/Statement/Theorems.lean`, `lean_sphincs/Sphincs/Statement/Theorems.lean`, `lean_da/LeanDa/Statement/Theorems.lean`) and `Guest.Statement.Corollaries` (`guest/Guest/Statement/Corollaries.lean`).

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- No Keccak-256 collision is found in the guest's execution.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
