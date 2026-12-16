---
name: formal-prover-asm-repair
description: Bring leanVM's machine-code proofs of the prover's Fiat-Shamir transcript (`formal/lean_prover_asm`) back to green after a change to `crates/fiat_shamir_prover/src/state.rs`, `crates/keccak256`, `formal/lean_sig_asm/rustc/mem.rs`, `rustc/transcript.rs`, the pinned compiler, or Kraken. Use when `formal/lean_prover_asm/rustc/build.sh --check`, `aligns.sh --check`, `shared.sh`, `faithful.sh`, `transcript-kat.sh --check`, `prover-check.sh`, `test-gates-mutation-transcript.sh`, `formal/check-all.sh lean_prover_asm` or `lean-prover-asm-formalization` fails.
---

Read `.agents/skills/formal-prover-asm-repair/SKILL.md` and follow it. The request is: $ARGUMENTS
