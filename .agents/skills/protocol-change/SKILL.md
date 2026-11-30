---
name: protocol-change
description: Make a leanVM protocol change, one that makes old proofs or signatures stop verifying or aggregating (the proof system, the proof's bytes, the layout, the guest's bytecode, a scheme's signatures or keys). Walks the specification, both prover trees, the three verifiers, formal/, the bindings, PROTOCOL_VERSION and the guest's pin, the gates and the pull request. Use when a change touches the protocol, when protocol_version_pins_the_guest fails, or when asked whether a change is a protocol change.
---

# Make a protocol change

A protocol change lands in one pull request, in every place that implements the protocol. A place left behind makes the verifiers disagree, and a missing version bump lets builds that cannot interoperate claim that they can. The rules are [`AGENTS.md`](../../../AGENTS.md), "What must change together", "Versions" and "Three verifiers, one protocol", with its list "Security and Fiat-Shamir".

**Done means:**

- the specification, both prover trees, the three verifiers and `formal/` describe the same protocol
- `PROTOCOL_VERSION` is bumped and `protocol_version_pins_the_guest` pins the new guest
- the gates below pass, and the description quotes them
- the title is `feat(protocol):`, and the description says which old proofs or signatures stop verifying

## 1. Decide whether it is one

A change is a protocol change if proofs or signatures made before it stop verifying or aggregating. That covers the protocol, the proof's bytes, the layout, a scheme's signatures or keys, and the guest's bytecode. An optimization that keeps the proof bytes is not one, and it lands in the experimental tree alone. If you are not sure, run the gates of steps 3 and 7 on the base and on the branch. A changed guest IV or a changed proof byte answers the question.

## 2. The specification first

Change `doc/leanvm` first, so that every implementation follows one text. Define a new symbol in `doc/leanvm/preamble/macros.tex`, and keep each label that a crate cites. Run `make-drafts.sh` if a section is added, renamed or renumbered. A renamed term changes both provers, `crates/verifier`, the Lean verifier and the guest.

## 3. Both prover trees

Change `crates/stable_prover/` and `crates/experimental_prover/` together. They must give the same proof bytes:

```sh
cargo test --release -p leanvm-bench --test identical_proofs
```

If the experimental tree changes, run the CPU tier check in `AGENTS.md`, "Building and testing". If a layout changes (`placements_of`, the schema), `col_kappas` stays derived from `col_kappa_sources`.

## 4. The three verifiers

1. **Rust**, `crates/verifier`: every check behind `Transcript::checked`, the layout in `layout.rs`, no dependencies, `unsafe` or threads.
2. **Lean**, `formal/Statement/Verifier/` and its constants in `formal/Statement/LeanVmVerifier.lean`: follow `formal/AGENTS.md`, "Changing the spec". `formal/check-all.sh vectors` compares it with the Rust.
3. **Recursive**, `guests/lean_ethereum.py`: every hinted value pinned by a constraint. The guest accepts each stack size and rate that the native verifier accepts, with one opening arm per size and the rate dispatched inside.

## 5. What else moves

Check each item of `AGENTS.md`, "What must change together", against the diff. For a protocol change these usually apply:

- the Rust that `formal/` transcribes (the executor, the hint format, `aggregation`'s witness streams, the wire encoding), with its Lean in the same pull request
- the zkDSL compiler's Lean front end, if the compiler's output changes
- `bindings/`, if the public API or a stored format changes, with `!` and the bindings' version

## 6. Security and Fiat-Shamir

Keep the rules of the list "Security and Fiat-Shamir" in `AGENTS.md`, "Three verifiers, one protocol":

- each verifier message has at most `2^-125` round-by-round error after its grind, and outside the PCS's fixed grinds the grind comes from `grinding_bits`
- `verifier::TAG` and every Fiat-Shamir label stay at `v1`
- nothing that rode the proof stream is observed again
- grinding takes the smallest valid nonce, except where `AGENTS.md` names an exception

## 7. The version

Bump `PROTOCOL_VERSION` in `crates/aggregation/src/lib.rs`. Then update the pair that `protocol_version_pins_the_guest` (`crates/aggregation/src/tests.rs`) asserts: the new version and the guest's new Fiat-Shamir IV.

```sh
cargo test --release -p aggregation protocol_version_pins_the_guest
```

The test's message is "the guest changed: bump PROTOCOL_VERSION". The IV comes from the build, so read it from the failing assertion. Say in the description that it is the new guest's IV, not a known answer.

## 8. The gates

```sh
cargo testall
cargo test --release -p aggregation aggregate_two_to_one
cargo test --release -p leanvm-bench --test identical_proofs
cd formal && ./check-all.sh lean vectors
cd doc/leanvm && latexmk -pdf main.tex
```

Run each as `cmd > "$TMPDIR/gate.log" 2>&1; echo "exit $?"`, and record the command, the exit status and the commit. The benchmark caches (`target/leaves-cache`, `target/signers-cache`) verify a file when they read it, so a leaf that the old protocol proved is proved again.

## 9. The pull request

- The title is `feat(protocol): ...` (`feat(protocol)!:` from 1.0).
- The description says which proofs or signatures made before the change stop verifying, and why the change is worth that.
- It gives the old and the new `PROTOCOL_VERSION` and each gate with its result.
- Then use `make-pr-ready`.
