# Contributing to leanVM

[`AGENTS.md`](AGENTS.md) gives the layout, the commands and what must change together. The Lean proofs have their own rules in [`formal/CONTRIBUTING.md`](formal/CONTRIBUTING.md).

## The change

- One topic per pull request.
- A new check must have a test that it fails, unless it's trivial.
- Do not edit generated files. Run their generator.
- Keep plans, session notes and scratch files out of the repository.
- Keep the change minimal and simple.

## Security and simplicity before speed

Security comes before performance. The verifiers, the guest, the signature schemes and the stable prover stay simple enough to check. Aggressive optimizations, that are not (yet) backed by Formal Verification, belong only in the experimental prover. **A change that removes code, cleans up or simplifies is particularly welcome.**

## The pull request

- The title is a conventional commit (`feat:`, `fix:`, `docs:`, ...), which `pr-title.yml` checks. A breaking change takes `!` (`feat!:`, `fix!:`): a change to a public API or a stored format (keys). A protocol break takes `feat(protocol):` instead (Versions, below).
- Tell which AI agents wrote which parts, and which parts have been human reviewed.
- Give each check you did with its result. Tell which checks you did not do.
- Keep the description simple and concise. Be straightforward and use simple English.

## Versions

- Bump `PROTOCOL_VERSION` (`crates/aggregation/src/lib.rs`) when old proofs or signatures stop verifying or aggregating: a change to the protocol, the proof's bytes, a scheme's signatures or keys, or the guest's bytecode. When the guest changes, the test `protocol_version_pins_the_guest` fails until you bump it and update the guest's Fiat-Shamir IV it pins.
- release-please sets the bindings' version from the pull request titles. Before 1.0, a `feat` title (`feat(protocol):` included) or a `!` moves the minor version (0.19 to 0.20), and a `fix:` title the patch version (0.19.0 to 0.19.1).

## Security issues

leanVM is not in production yet: report security issues openly, in an issue or a pull request.
