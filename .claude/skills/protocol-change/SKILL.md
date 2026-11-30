---
name: protocol-change
description: Make a leanVM change that breaks old proofs or signatures (the proof system, the proof's bytes, the layout, the guest's bytecode, a scheme's signatures or keys), or that changes the protocol itself. Separates the two rules of AGENTS.md, then walks the specification, both prover trees, the three verifiers, formal/, the bindings, PROTOCOL_VERSION and the guest's pin, the gates and the pull request. Use when a change may break old proofs or signatures, when protocol_version_pins_the_guest or a known_answer test fails, or when asked whether a change is a protocol change.
---

Read `.agents/skills/protocol-change/SKILL.md` and follow it. The request is: $ARGUMENTS
