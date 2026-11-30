---
name: formal-repair
description: Bring leanVM's formal/ proofs back to green after a change to the Rust verifier, the guest (guests/lean_ethereum.py), the ISA, a signature scheme, a protocol parameter, the wire encoding, or a Lean dependency (Mathlib, ArkLib, CompPoly, PolyFun, VCVio, Clean). Use when lean.yml's jobs fail after a Rust or guest change, when check-all.sh fails, when a regeneration breaks proofs, or when asked to repair, port or update the formalization. Covers triage by root cause, fixing at the owning layer, and making the repair durable.
---

Read `.agents/skills/formal-repair/SKILL.md` and follow it. The request is: $ARGUMENTS
