# What changes for a wrapper

The design adds an optional use of leanVM. A public statement fixes a legal child program, its public input, memory size, six row counts and rate. The witness is a proof the existing child verifier accepts for that statement and shape. The wrapper publishes a single ordinary proof for a different program. All attempts use the same program. The verifier diff is **0 lines**.

| Part | Rule for the wrapper |
| --- | --- |
| Instruction set and arithmetic | Use only existing opcodes and the ordinary memory and hint semantics. |
| Protocol and proof bytes | Use ordinary commitments, bus, table checks, Keccak reduction, ring switching, WHIR, transcript and proof format. |
| Public statement | Derive the expected wrapper bytecode from the intended statement. Give the native verifier that bytecode and the original public input. |
| Guest | Specialize the child computation to fixed sizes. Verify the bytecode claim inside the run. Reserve extra rows and memory for masks. |
| Honest prover | Generate fresh private hints per attempt. Use a bounded nonce search, check the proof and the selection tests privately, and keep the first success. |
| Verification | Check one ordinary execution proof. No hint, rank test, retry count, path choice or deferred child claim is a new verifier input. |

In particular, a verifier that accepts an arbitrary program chosen by the prover would establish the wrong statement. The [file interface](prototype/README.md#proof-files) uses a public descriptor to reconstruct the expected bytecode. This descriptor is application data. The proof file has the ordinary format.

## The specialized guest

The ordinary aggregation guest remains available unchanged. The prototype [uses the verifier equations](prototype/build.rs) to generate a fixed sequence of leanVM instructions. It is a separate program for one child. It does not run the Python aggregation source verbatim. The [fixed schedule](schedule.md) describes the required checks.

1. Read the child scalars, hash inputs and authentication data from the private witness. Derive every child challenge by real permutation calls in the guest. Check the same reductions, final polynomial and openings as for the ordinary proof.
2. Use fixed arrays for paths, including repeated queries. Enforce agreement of duplicate leaf values and of the ordered pair of inputs to each common parent. This step lets a trace supply the ordinary pruned proof even without any collision assumption.
3. Evaluate the public child bytecode at the point obtained by verification and check its claimed value inside the program. Publishing the point as an ordinary deferred claim could expose child-dependent data.
4. Place the verification work in the reserved region of the [single schedule](single.md). Interleave valid arithmetic, memory accesses and hash calls. Private randomness selects inputs from [public pairs](certificate.md), supplies fresh words and controls swaps of reads. Program positions and the pattern of real checks are fixed independently of the child.

Every attempt verifies the child. No branch accepts a child on the basis of a random bit. The extra work is for honest sampling. A prover can always choose bad randomness, so a verifier verdict by itself is no privacy certificate.

## What a specification would need to add

An optional section could define the supported statements, program construction, [placement](single.md), [private selection](mixed.md), [nonce and prefix limits](light.md) and the output on exhaustion. It would need a separate security statement for this construction. The comparison uses the ideal permutation only outside the guest. The observer has at most `2^32` direct classical forward and inverse queries in total. The statement, child and auxiliary information are independent of that permutation. The prover has independent uniform coins and keeps all attempts, diagnostics and timing private except for the retained proof or failure. Soundness and recursive composition keep their existing assumptions and budgets.

The [status](status.md) distinguishes what runs, what is on paper and what Lean checks. In particular the program must fit the reserved shape. No result here claims privacy for the unmodified aggregation guest or provides a usable worst-case cost bound for the slow selection.
