---
name: formal-sig-asm-repair
description: Bring leanVM's machine-code proofs of the leanSPHINCS and leanXMSS verifiers (`formal/Proofs/elf` and `formal/Proofs/lean_sig_asm`, on their statement `formal/Bridge`) back to green after a change to `keccak256`, `lean_sphincs`, `lean_xmss`, `rustc/*.rs`, the pinned compiler, or Kraken. Use when `rustc/build.sh --check`, `wrappers.sh --check`, `faithful.sh`, `kernel-replay.sh`, `empirical-check.sh`, `lean-sig-asm-formalization`, or `check-linked-elf-{x64,arm}` fails.
---

Read `.agents/skills/formal-sig-asm-repair/SKILL.md` and follow it. The request is: $ARGUMENTS
