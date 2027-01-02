# Severity

Warning: This document is still a draft and will evolve in the future.

## Scope

In scope: leanVM, which aggregates signatures, leanPCS opening proofs, blobs and child proofs, in its Rust and Lean implementations and its bindings.

leanXMSS, leanSPHINCS, leanPCS and LeanDA will eventually move to their own repositories. An attack directly on them (not involving leanVM's aggregation) is out of scope.

CI (the GitHub workflows, the release process and the repository settings) is out of scope for now.

## Forgery

A forgery is an accepted proof of a claim that is false, or whose witness (a signature, a leanPCS opening proof, the blobs) the adversary does not know. For example, a signature by an honest key of a message that key never signed.

Its formal counterpart, for classical adversaries, is knowledge soundness: `AggregateKnowledgeSoundness`, in [`formal/Security/AggregateSoundness.lean`](formal/Security/AggregateSoundness.lean).

## Critical

An attack that forges with probability at least 1/2, with computation equivalent to at most 2^120 evaluations of Keccak-f[1600] classically, or 2^60 quantumly.

## High

- Memory corruption that adversarial input can trigger.
- A denial of service on adversarial input: a panic, a crash, a run far longer than usual, or memory significantly above the documented peak ([`bindings/README.md`](bindings/README.md#peak-memory), "Peak memory").
- An aggregation of valid inputs that fails, or that a verifier rejects.

## Medium

A theorem of `formal/Security/` or `formal/Bridge/` weaker than it claims (a vacuous hypothesis, a bound looser than stated), or a proof that escapes the kernel's check.

## Low

- A bug with no known security impact, such as undefined behavior in Rust, or an error in the documentation.
- A bug in leanVM as a general purpose SNARK that does not affect Ethereum's use case of leanVM (our "guest program"). For instance: a bug in the Lean4 zkDSL compiler that does not affect our guest (the guest is formally verified anyway), or a bug in the witness generation specific to a handcrafted leanISA program that doesn't apply to our guest.