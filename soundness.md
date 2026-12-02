# Soundness: what is proved, and what it rests on

leanVM comes with machine-checked proofs. This page says, in one place, what they establish about the software a user runs, and what has to be trusted for that to hold: the trusted computing base. It is a map. Each part has a page of its own with the detail, linked below.

Three words are used in one sense each. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a test or a script that ran and passed, on the inputs it was given. **Trusted**: neither.

> **Draft.** The two detailed pages this one links to are not on `main` yet. "Status" at the end says which pull request carries each part; those references become paths as the parts merge.

## Three claims, one on top of another

A proof about a protocol says nothing about a binary until two more things hold. Each claim below depends on the ones above it.

**1. The schemes and the proof system are secure, as specified in Lean.** `formal/Statement/Theorems.lean` lists every end statement: knowledge soundness and completeness of leanVM, the guest's statements for aggregation, strong unforgeability of leanXMSS and leanSPHINCS, and LeanDA's. `lean_vm/LeanVM.lean` proves them (`LeanVM.theorems_hold`). What they do not say is in [`formal/LIMITATIONS.md`](formal/LIMITATIONS.md): above all, that Keccak-f[1600] is modelled as a random permutation, and that recursion composes by that assumption and not by a theorem.

**2. The Rust computes what the Lean specifies.** The theorems of claim 1 are about Lean definitions. For the two signature verifiers this step is proved, by two independent routes described below. For everything else (leanVM's verifier, the prover, the guest, signing and key generation) it is checked, not proved: the Rust is compared with the Lean on test vectors (`formal/check-all.sh vectors`).

**3. What runs is that Rust.** Between source and a running process stand a compiler, an assembler, a linker, a loader and a CPU. One of the two routes proves its claim about the compiler's output, and so does not trust the compiler; the other stops at the source.

```
 claim 1          formal/Statement: the security statements
                        |  about
                        v
                  Lean definitions of the verifiers          (verifyWithKeccak)
                    ^                    ^
 claim 2            | proved             | proved                    | checked on vectors
                    | (source route)     | (assembly route)          | (everything else)
                    |                    |
              Lean translation      rustc's assembly
              of the patched Rust   for one build
                    ^                    ^
                    | hax                | rustc, pinned
                    |                    |
 claim 3       the Rust crates, at one commit  ----- rustc, any ----->  what a user runs
                                                     assembler, linker, loader, CPU
```

## The signature verifiers: two routes

Both routes prove the same sentence about a different object: this `verify` returns what `LeanXmss.verifyWithKeccak` (`Sphincs.verifyWithKeccak`) returns.

| | Source route | Assembly route |
| --- | --- | --- |
| The object | the Lean that hax (Charon, then Aeneas) writes for the Rust `verify` | the x86-64 and AArch64 assembly rustc emits for `verify`, parsed by Kraken |
| Holds for | the source, so every target and compiler, as far as the compiler is correct | one build: one source commit, one compiler version, one flag set, one target, each architecture proved separately |
| Trusted translation | the rustc front end Charon reads MIR from, Charon, Aeneas, and the hax library's models of the standard library | Kraken's parser for assembly text |
| Trusted semantics | Aeneas's model of safe, sequential Rust | Kraken's model of the instruction set |
| The compiler | trusted entirely, from source to machine code | not trusted: the proof is about its output |
| After the compiler | trusted, and not looked at | the assembler, linker and loader are trusted, and their output is checked: a script compares each linked binary with the proved assembly, and the theorem's hypotheses about the loaded program are instantiated on real binaries |
| Weakest link | patches: rewrites of Rust the tools cannot translate. The theorem is about the patched Rust, and tests relate it to the committed Rust | the configuration: a build with vector instructions, another compiler version, or another platform is a different program with no theorem |
| Reads bytes | no: the theorem takes a Rust key and signature | yes: the entry takes the wire bytes, and parsing is inside what is proved |
| Detail | `formal/extraction/TCB.md` | `formal/lean_sphincs_asm/TCB.md` |

The routes share the specification and Lean, and nothing else. Neither implies the other, and nothing relates the Lean translation of the source to the assembly. A defect in one route's trusted base is not a defect in the other's, which is the reason to keep both.

## What every proof here trusts

- **Lean**: the kernel, the elaborator, and the libraries each project's `lake-manifest.json` pins (Mathlib, VCVio, CompPoly and the others).
- **The specification**: `formal/Statement` is read, not proved. A theorem is only as good as the statement it proves.
- **The model**: [`formal/LIMITATIONS.md`](formal/LIMITATIONS.md).

`formal/tools/escape-scan.py` forbids the ways around the kernel (`sorry`, `native_decide` and the like), and the end theorems' axioms are compared with the three standard ones at every build.

## If you build it differently

The question a client team will ask: what do I have if my build is not yours?

| Your build | Source route | Assembly route |
| --- | --- | --- |
| The pinned compiler, flags and target, linked so that the linked-binary check passes | the theorem, trusting the compiler | the theorem, not trusting the compiler |
| Another compiler version or other flags | the same | none, until the proofs are repaired for the new instructions |
| Vector instructions (`target-cpu=native`, which is cargo's default in this repository) | the theorem is about the portable code path; tests compare the vector path with it | none: that code is not in the proved assembly |
| macOS, Windows, another architecture | the same as the first row | none |
| The Rust changed on `verify`'s path | none, until the proofs follow | none, until the proofs follow |

So the assembly route gives the strongest statement about exactly one artifact, and the source route gives a weaker statement about all of them. Formal verification here is a precise claim about a precise object, and each object above is a different one.

## What no proof here covers

- leanVM's Rust verifier, prover and guest against their Lean: checked on vectors.
- Signing and key generation of both schemes, and the encodings' writers.
- The language bindings' glue around the verifiers.
- Side channels, in any of it.
- The operating system, the CPU and the toolchains named above as trusted.

## Open, for the team to decide

- **Which configuration is the reference.** The assembly route needs one compiler, flag set and target named as the artifact that carries the theorem, and a decision on whether releases are built that way.
- **Reproducible builds.** The assembly is reproducible from the source by a pinned compiler. The assembler, the linker and the CI image are not pinned.
- **A guard on statements.** Nothing tells a change to a theorem's statement from a change to its proof. A recorded hash of each end statement, checked in CI, would; so would code owners for `formal/Statement`.
- **Proof repair.** What a change to the Rust or to the compiler costs to re-prove, and what ships when a fix is urgent and the proof is not ready.
- **Dependencies.** How Mathlib, VCVio and the other Lean libraries are reviewed, and Kraken, hax, Charon and Aeneas on the tools' side.

## Status

| Part | Where | Tracked by |
| --- | --- | --- |
| Claim 1 and its limits | `formal/Statement`, `formal/LIMITATIONS.md` | on `main` |
| The source route and its trusted base | `formal/extraction`, `formal/extraction/TCB.md` | #893, #874 |
| The assembly route and its trusted base | `formal/elf`, `formal/lean_sphincs_asm`, `formal/lean_sphincs_asm/TCB.md` | #946, #947, #978, #979, #983, #984 (leanSPHINCS, with the trusted-base page for #870); #960 (leanXMSS, to be re-ported onto that layout) |
| This page | `soundness.md` | #866, #876 |
