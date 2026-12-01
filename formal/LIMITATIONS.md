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
- The guest's statement takes its bytecode as data: `Guest.guestProgram` (`guest/Guest/Statement/LeanVmGuest.lean`) is the instructions in `guest/Guest/Statement/Data/`, which `cd formal/guest && scripts/regen-guest.sh` writes (its `export` step, `scripts/guest-export`, compiling `guests/lean_ethereum.py` at the same commit); they are gitignored, never committed (some files are over the repository's 1 MiB cap). No Lean file pins their digest: the pin is the Rust's, the bytecode's Fiat-Shamir IV `1e2ebbeb81707552d1105b08c67fb663d162bfb4b416a03b39f8f93b375dc5dc` at `PROTOCOL_VERSION` 2 (`protocol_version_pins_the_guest`, `crates/aggregation/src/tests.rs`), and `lake exe node-vectors` checks that `deployedSeed guestProgram` is the IV the Rust reports, so the generated program is the bytecode the Rust proves.
- M3 instances supply their own table fidelity and hook specification: the generic wire M3's soundness (`Snark.M3.Generic.core_sound`, and through it `Snark.M3.Generic.stacked_sound`) asks each instance for its table fidelity (`TableFid`, at every good read of the bus phase) and its boundary hook's specification (`HookSpec`); leanVM discharges them with its leanISA proofs. Deriving them from the wire's block and placement data (a data-level fidelity) is future work.
- Batch knowledge soundness counts the verifications inside `Q`: the batch adversary pays for verifying the proofs it outputs, so its bound is at its own permutation calls plus every verifier's (for leanVM, `Q + k · 13708 · 2^30` for `k` proofs), not at its own calls alone.
- LeanDA (`lean_da`) is not composed with the zkVM argument: its theorems (position binding, the membership test's soundness) are over the model's permutation, and no end theorem derives them from an accepted leanVM proof of the guest's in-circuit DA check.

## Scope of the generic layers

- One stack per argument: `PolyCommitment` commits one stacked column, the run's first commitment, and the compiler opens every claim on it at the end. A polynomial IOP with several adaptively committed oracles is not covered; several polynomials committed at once are packed into one stack.
- The field, the hash and the caps are fixed, by design: the generic layers abstract the IOP and the commitment scheme, not `K`, `E` or Keccak-f[1600], nor the caps the Fiat-Shamir errors take (proofs of work of at most `64` bits, hash inputs of at most `2^37 + 9` bytes, commitments at most `128` words wide, at most `2^30` permutation calls per verifier query).
- `Reduction` is kept beside `LinearSigmaIop`: the compiler (`compile`, `snark/Snark/Statement/Compiler/Iop.lean`) and the SNARK of a polynomial IOP (`SnarkPiop`) take a polynomial IOP (`Reduction`, `iop/Iop/Statement/Interface/Reduction.lean`), which a linear Σ-IOP enters through `ClaimReduction.toReduction`. Folding one into the other changes the trusted statement.
- The gadget modules of `snark/Snark/Gadgets/` keep leanVM-era namespaces (`Snark.EndToEnd.Front`, `Snark.EndToEnd.Complete`) though their content is generic.
