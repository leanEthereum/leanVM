# The Lean and the Rust: pitfalls

The statement is the specification (`formal/leanvm/Spec` for what both sides implement: the verifier, the executor, the encodings, the parameters; `formal/leanvm/Security/Isa.lean` for the ISA), and the Rust and the guest follow it in the same pull request. The verifier, the ISA, the executor, hash inputs, encodings and protocol parameters exist on both sides, so keep them easy to compare: the same structure (`leanvm/Spec/Zkvm/Verifier/` follows `crates/verifier/src`'s modules), the same names in Lean's case (`foo_bar` is `fooBar`), the same order of operations. A different shape hides a disagreement.

- When the Lean changes, find everything the Rust side must change with it: constants, helpers, the types read, the checks a caller makes before the call.
- Where the Lean's structure departs from the Rust's, say where and why in a comment next to the line (`CONTRIBUTING.md`, "Writing", D5). Inside the statement, comments cite no Rust (F4): name the `doc/leanvm` section or describe the step in its own terms.
- A disagreement is a finding: the Rust has a bug, or the statement must change by `formal/CONTRIBUTING.md`'s rules. Never edit either side silently to make them agree.

## Pitfalls in this repository

Fields:

- `K = GF(2^64)` and `E = K[y]/(y^2 + x*y + 1)` have characteristic 2: `x + x = 0`, `2 = 0`, `-x = x`, subtraction is addition. A formula from a prime-field paper may carry a sign or a factor 2 that does not belong in characteristic 2; a hypothesis such as `(2 : K) ≠ 0` is false.
- A word of `E` has two limbs, `E.limb : Fin 2 → K`, and a numeral index wraps: `x.limb 2` elaborates and reads limb `0`. Write limbs `0` and `1` only.
- Multiplication in `K` is carry-less; an integer identity does not transfer.

Bytes, limbs and order:

- Byte order, limb order and lane order agree on both sides. Keccak lanes are little-endian 64-bit words (`leanvm/Spec/Common/Keccak.lean`).
- Sizes, padding and padding rows agree on both sides (a table padded to a power of two, a message padded to a block). An off-by-one in a size is a different statement.

Fiat-Shamir and the verifier:

- The transcript observes the same values on both sides, in the same order, and only those. A value that rode the proof stream is bound when it is read; it is not observed again (root `AGENTS.md`, "Three verifiers, one protocol").
- Labels and domain separators are copied byte for byte.
- Grinding: the verifier accepts the smallest valid nonce, except where the root `AGENTS.md` names an exception. State which nonce the verifier accepts, not how the prover finds it.
- Each check of the Lean verifier is a check of the Rust verifier (behind `Transcript::checked`), in the same place. Reading the proof is not a check: a proof that ends early or has bytes left over fails on both sides, in both modes.
- The opening's terminal point is rotated before the basis is evaluated (root `AGENTS.md`, "Three verifiers, one protocol"); every other read of the point stays in round order.

Lean traps:

- `getD`, like `!` and `panic!`, returns a default where the computation should fail: state the failure (an `Option`, an `Except`, a rejection).
- `n - m = 0` for `m > n` in `ℕ` is a junk value too: make sure the source never reaches it, or computes the same value there.
- A recursive definition the kernel cannot unfold (`partial def`) cannot be reasoned about.

## The evidence that it matches

Differential tests compare the Lean with the Rust (`formal/AGENTS.md`, "Commands", lists them and what each compares). Run the ones for what you changed. They are evidence, not proof: they show agreement on what they sample. A pinned value in the tests must come from the specification or an independent computation, never from the code under test.
