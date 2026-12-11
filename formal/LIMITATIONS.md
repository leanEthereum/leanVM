# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- The trusted leanXMSS unforgeability statement covers the full tree of `2^32` leaves. For one fixed contiguous range, `LeanXmss.Pruned.verify_of_prunedSign` proves honest-signature correctness and `LeanXmss.Pruned.exterior_forgery_bound` bounds strong forgeries outside the range. For accepted signatures inside the range, `LeanXmss.Pruned.inside_byte_witness` gives either a collision or honest openings. In the Keccak-256 random oracle, `LeanXmss.Pruned.pr_noncanonical_accept_le` bounds acceptance outside the range or with an altered sibling or WOTS opening by `(q+36)/2^144`. The adversary may depend on the fixed parameter, PRF key, chain starts and surrogates, request signatures adaptively, and make up to `q` direct hash queries. Strong forgery with the genuine path and genuine openings at the submitted codeword remains open.
- Each signature scheme's unforgeability game has one key (`Statement/SufCma.lean`, `forgeryGame`). In the two-hash model, Keccak-256 and SHAKE256 are independent random oracles. Distinct ranges derived from one seed have independent parameter and PRF-key pairs on fresh SHAKE256 inputs. For `m` distinct ranges, their public parameters collide with probability at most `choose(m, 2) / 2^144` in that model. The supplementary `LeanXmss.Pruned.familyScheme` lets the adversary choose the signing and target ranges. With one handle it agrees with the single-range game. `pr_derived_family_site_match_le` bounds parameter collisions and structural matches for a search from an empty Keccak-256 cache with targets fixed by the derived keys. That search runs neither key generation nor signing. A numerical forgery bound for that shared-permutation game remains open.
- The leanXMSS correctness theorem covers every signature returned by the full-key signer. Correctness of honest leanSPHINCS signatures remains open.
- leanSPHINCS's end statement covers a key's first 340,000 signatures (`Sphincs.signatureLimit`), and nothing counts them: past the limit the signer keeps signing and the theorem says nothing.
- A statement's digest binds the statement only up to a Keccak-256 collision.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^16` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
- The machine-code proofs (`elf`, `lean_sig_asm`) cover the leanSPHINCS verifier on x86-64 and AArch64 as the pinned build compiles it (`lean_sig_asm/rustc/build.sh`: no `std`, SSE and NEON off), not as a workspace build with `target-cpu=native` does, and not the leanXMSS or leanVM verifiers. They rest on what [`lean_sig_asm/TCB.md`](lean_sig_asm/TCB.md) lists as checked or trusted, not proved: Kraken's instruction semantics and parsers, the assembler, the linker and the loader among them.
- The kernel checks each declaration once, when the build adds it. `lean.yml`'s nightly and manual runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` do not, and `check-all.sh` replays only `elf` and `lean_sig_asm`. The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach until the next nightly run.
