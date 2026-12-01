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
- The guest's statement takes its bytecode as data: `Guest.guestProgram` (`guest/Guest/Statement/LeanVmGuest.lean`) is the instructions in `guest/Guest/Statement/Data/`, which `cd formal/guest && scripts/regen-guest.sh` writes (its `export` step, `scripts/guest-export`, compiling `guests/lean_ethereum.py` at the same commit); they are gitignored, never committed (about 18 MB, some files over the repository's 1 MiB cap). No Lean file pins their digest: the pin is the Rust's, the bytecode's Fiat-Shamir IV `1e2ebbeb81707552d1105b08c67fb663d162bfb4b416a03b39f8f93b375dc5dc` at `PROTOCOL_VERSION` 2 (`protocol_version_pins_the_guest`, `crates/aggregation/src/tests.rs`), and `lake exe node-vectors` checks that `deployedSeed guestProgram` is the IV the Rust reports, so the generated program is the bytecode the Rust proves.
- The generic wire M3's soundness (`Snark.M3.Generic.core_sound`) asks each instance for its table fidelity (`TableFid`, at every good read of the bus phase) and its boundary hook's specification (`HookSpec`); leanVM discharges them with its leanISA proofs. Deriving them from the wire's block and placement data (a data-level fidelity) is future work.
