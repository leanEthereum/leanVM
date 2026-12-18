# Limitations

What the end statements (`Security/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## leanPCS

- The extractor and the simulator are Lean functions, both `noncomputable` definitions, not cost-machine programs as leanVM's extractor is: the statements do not bound their cost.
- Zero knowledge is for the zero-knowledge layout (`LeanPcs.Zk`), against an honest verifier. It covers one opening of each commitment, at a point with two cell coordinates outside `K`, and the size of the data and the claim's value are disclosed (`Security/LeanPcsZeroKnowledge.lean`). The prover's coins must be uniform.

## The rest

- Classical adversaries only, no quantum security.
- The security of leanXMSS, leanSPHINCS and LeanDA is out of scope: here leanXMSS and leanSPHINCS are only their verifiers (`Spec/Schemes/LeanXmss.lean`, `Spec/Schemes/LeanSphincs.lean`), and LeanDA only what the guest's statements need of it, its commitment and its membership test (`Spec/Schemes/LeanDa.lean`): its encoding and its cell openings have no Lean specification.
- leanXMSS's and leanSPHINCS's key generation and signers have no Lean specification here: nothing checks the Rust signers against one, only against their own known answers.
- A statement's digest binds the statement only up to a Keccak-256 collision.
- The Rust verifier and prover are tested against the Lean, not proved equal to it. Soundness depends on no honest prover, `Spec/Prover/` or `Spec/Guest/Prover.lean` (`tools/statement-scan.py` checks it): a difference between the Rust prover and the Lean one can cost completeness, not soundness.
- Guest completeness is proved only within the deployed capacities (16 children, `2^16` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- The machine-code proofs (`elf`, `lean_sig_asm`) cover the leanSPHINCS and leanXMSS verifiers on x86-64 and AArch64 as the pinned build compiles them (`Bridge/rustc/build.sh`: no `std`, SSE and NEON off), not as a workspace build with `target-cpu=native` does, and not the leanVM verifier. The bindings run the proved code on Linux x86-64 and AArch64 only, and only in a binary whose link keeps the proved instructions. The proofs rest on what [`Proofs/lean_sig_asm/TCB.md`](Proofs/lean_sig_asm/TCB.md) lists as checked or trusted, not proved: Kraken's instruction semantics and parsers, the assembler, the linker and the loader among them. Kraken's x86-64 `ret` reaches a non-canonical return address, where a processor faults ([AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301)), so for a caller whose return address is non-canonical the x86-64 theorems describe a return the processor does not make (`TCB.md`, "x86-64 return to a non-canonical address").
- The kernel checks each declaration once, when the build adds it. `lean.yml`'s nightly and manual runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` do not, and `check-all.sh` replays only `Bridge`, `elf` and `lean_sig_asm`. The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach until the next nightly run.
