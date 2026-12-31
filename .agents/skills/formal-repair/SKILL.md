---
name: formal-repair
description: Bring leanVM's formal/ proofs back to green after a change to the Rust, the guest, the ISA, a scheme, a protocol parameter, the proof's bytes or a Lean dependency. Use when lean.yml or check-all.sh fails after such a change, when a regeneration breaks proofs, or when asked to repair, port or update the formalization. Triage by root cause and fix at the owning layer.
---

# Repair the proofs after a change

A change breaks proofs in clusters: one moved definition, one renumbered body, one new check, and dozens of failures downstream. Repair the cause, at the layer that owns it, not each failure where it shows.

Never edit a statement to make a proof pass (a statement change follows `formal-statements`). Never hand-edit a generated file. Never raise a budget before profiling the timeout (`formal/CONTRIBUTING.md`, "Keep the build fast").

**Done means:** the gate of `formal/AGENTS.md`, "Changing the spec", step 6, passes; a statement that changed is stated clearly in the pull request, with the reason; every raised budget is profiled and on one declaration.

## 1. Follow the loop

`formal/AGENTS.md`, "Changing the spec", gives the loop and each kind of change's path through it: regenerate, templates, adapt the proofs with `--dev --keep-going`, gate. A change can be several kinds: follow each. Keep the list of changed functions that the `changes` step of `regen-guest.sh` prints: those are the proofs to adapt.

For a dependency bump, change the `rev` in every `lakefile.toml` that requires it, update each `lake-manifest.json`, and run `lake exe cache get` before building.

## 2. Group failures by root cause

Sort the errors by the first declaration that broke, not by file:

- **A definition changed shape**, and every proof that unfolds it broke: fix or add its contract lemma in the owning module, and the consumers follow.
- **A guest function's body changed**: its template and its meaning proof (`formal/AGENTS.md`, "Changing the spec", step 4).
- **A module under `Guest/Compiled/Placed/` fails**: fix the compiler or the check, never the generated file (`formal/AGENTS.md`, "When a guest function's placed check fails").
- **A name or position moved**: the proof cited a position. Switch it to the stable name, which survives the next move.
- **A pinned value in the tests changed**: re-derive it from the Rust or the specification, never from the Lean under test.
- **An upstream lemma changed**: fix the uses. If many relied on its old form, prove the old form once as a local lemma.
- **`fast-check.sh` fails**: an executable or a test module runs a statement definition compiled slow. Import the copy module the message names, or copy the new definition where the chain or the executable's root copies its module (`formal/AGENTS.md`, "Compiled code"); a fast form's proof that broke is repaired in `formal/Proofs/fast`.

One root cause, one fix. If the same edit is needed in many files, the missing piece is a lemma or a generator rule.

## 3. Fix at the owning layer

- Repair a layer's contract, not its call sites.
- Fix a generated file in its generator or its input, then regenerate.
- Profile a timeout (`python3 -I tools/profile.py FILE` from `formal/`) and fix its cause.
- If a proof fails because the Rust changed what it does, the Rust may no longer comply with the statement, or the statement must change (`formal/CONTRIBUTING.md`, "The Lean and the Rust"). Stop and report it: that is a finding, not a repair.

Write each repaired proof to `formal-proofs`'s rules. Then use `make-pr-ready`, and say in the description what broke, the root causes and how each was fixed.
