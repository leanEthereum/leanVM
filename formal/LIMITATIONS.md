# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- The guest's statements assume no Keccak-256 collision is found.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^17` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.

## leanCircuit (`lean_circuit/`)

`lean_circuit/LeanCircuitFormal/Spec/Theorems.lean` states what is proved for leanCircuit, the Clean circuits (`crates/lean_circuit/clean`) the aggregation backend proves: the leanXMSS leaf for 16 signatures is sound for the circuit relation (`XmssLeafSound`), and a leanXMSS leaf's statement digest binds its claims up to a Keccak-256 collision (`XmssStatementBinds`). The theorems of `Statement/Theorems.lean` are about leanVM and its guest, not about these circuits. Not proved:

- The circuit protocol's knowledge soundness and completeness: that `verify_circuit` accepting a proof implies a witness satisfying the circuit relation (`Spec/Circuit.lean`'s `Satisfied`). Its Lean reference (`Spec/Verifier.lean`) is checked against the Rust verifier by differential tests (`scripts/vectors.sh`), not proved sound. The relation takes the Keccak component as Keccak-f[1600] on every row, which the Keccak reduction is to prove.
- The leanSPHINCS leaf (`sphincs_4`) and the DA leaf (`fixed_da`). Like `guests/lean_ethereum.py`, the DA leaf enforces `1 <= n_blobs <= 32` and pins padding blob roots (`b >= n_blobs`) to `root_of_padding_blob()`, while taking its membership challenge as a committed value bound into `da_digest = H(commitment || z)` for the outer verifier to check against LeanDA's Fiat-Shamir challenge: a theorem about it must state what the statement's consumer checks.
- The recursive verifier, Universal R (`UniversalR.lean`, `Recursion/`): that a valid witness verifies its active children under the circuit verifier, the deferred batching of registered stacks, the claim pool's merging and narrowing (`ClaimBlock`), and the DA selection. The Clean row lemmas of those tables are proved in `crates/lean_circuit/clean`, not their composition.
- The leaf theorem holds for the circuit the generator returns (`buildXmssCircuit 16 = .ok c`); that the generator succeeds, and that its bytes are the deployed artifact, are checked by running it (`generate.sh`), not proved.
