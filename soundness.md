# Soundness: what is proved, and what it rests on

leanVM comes with machine-checked proofs. This page says, in one place, what they establish about the software a user runs, and what has to be trusted for that to hold: the trusted computing base. It is a map. The detail is on the pages linked below.

Three words are used in one sense each. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a test or a script that ran and passed, on the inputs it was given. **Trusted**: neither.

## Three claims, one on top of another

A proof about a protocol says nothing about a binary until two more things hold. Each claim below depends on the ones above it.

**1. The schemes and the proof system are secure, as specified in Lean.** `formal/Statement/Theorems.lean` lists every end statement: knowledge soundness and completeness of leanVM, the guest's statements for aggregation, strong unforgeability of leanXMSS and leanSPHINCS, and LeanDA's. `formal/lean_vm/LeanVM.lean` proves them (`LeanVM.theorems_hold`). What they do not say is in [`formal/LIMITATIONS.md`](formal/LIMITATIONS.md): above all, that Keccak-f[1600] is modelled as a random permutation, and that recursion composes by that assumption and not by a theorem.

**2. The code computes what the Lean specifies.** The theorems of claim 1 are about Lean definitions. For the two signature verifiers this step is proved, and it is proved about the machine code of one build, not about the Rust source: the next section says what that covers. For everything else (leanVM's verifier, the prover, the guest, signing and key generation) it is checked, not proved: the Rust is compared with the Lean on test vectors (`formal/check-all.sh vectors`).

**3. What runs is that code.** Between source and a running process stand a compiler, an assembler, a linker, a loader and a CPU. The verifiers' proofs are about the compiler's output, so they do not trust the compiler. They hold for a binary only if it contains the proved instructions, which a checker decides for a linked file. Every other build runs code that no theorem is about.

```
 claim 1     formal/Statement: the security statements
                   |  about
                   v
             Lean definitions of the verifiers and of leanVM
                   ^                         ^
 claim 2           | proved                  | checked on vectors
                   | (the two verifiers)     | (everything else)
                   |                         |
             rustc's assembly           the Rust crates
             for one build
                   ^
                   | checked: the linked file holds these instructions
                   |
 claim 3     a linked binary  ---- loader, CPU, operating system: trusted ---->  what a user runs
```

## The signature verifiers: the machine-code proofs

`formal/lean_sig_asm` proves, for each verifier and each of x86-64 and AArch64, that the assembly rustc emits for `verify` returns what `LeanXmss.verifyWithKeccak` (`Sphincs.verifyWithKeccak`) returns on the same bytes, and leaves memory outside its stack frame as it was. [`formal/lean_sig_asm/TCB.md`](formal/lean_sig_asm/TCB.md) has the detail.

| | |
| --- | --- |
| The object | the x86-64 and AArch64 assembly the pinned rustc emits for `verify` and the functions it calls, parsed by Kraken. The assembly is committed, and a check reproduces it from the checked-out Rust |
| Holds for | one build: one source commit, one compiler version, one flag set, one target, each architecture proved separately |
| Reads bytes | yes. The entry takes the wire bytes, and parsing is inside what is proved. The specification's key, message and signature are those bytes, so claim 1's unforgeability theorem and the machine-code theorem are about the same function |
| Trusted translation | Kraken's parser for assembly text, and the Lean code that turns the committed files into programs. Checked: each program is printed back, assembled, and compared with the object code of rustc's own text |
| Trusted semantics | Kraken's model of the two instruction sets. Checked on x86-64 against the CPU, instruction by instruction, and on AArch64 against an emulator, not hardware |
| The compiler | not trusted: the proof is about its output |
| After the compiler | the assembler, linker and loader are trusted, and their output is checked: a checker written in Lean reads a linked binary, compares its bytes with the proved assembly, and checks the layout the theorem assumes of the loaded program. That an accepted layout meets the theorem's hypotheses on the program is proved. That the checker decodes the bytes correctly is checked, not proved, so this removes nothing from the trusted base |
| The caller | trusted to meet the theorem's hypotheses: buffers of the fixed lengths that hold their bytes during the call, enough stack, and a return address outside the code the call runs |
| Weakest link | the configuration: a build with vector instructions, another compiler version, or another platform is a different program with no theorem |

The two verifiers do not stand in the same place:

| | leanSPHINCS | leanXMSS |
| --- | --- | --- |
| `verify` and the two entry points written for the bindings (`_bool`, `_checked`) | proved | proved |
| In a shipped artifact | yes: the Linux bindings link the proved assembly, and each release artifact that holds it is checked | no: no binding links it. The bindings verify leanXMSS with the Rust crate, so claim 2 for leanXMSS as shipped is checked on vectors, not proved |
| The linked-binary checker runs on | the bindings' binaries, in CI and before a release | test binaries linked from the proved assembly |
| The hypotheses are shown to hold together on a real layout | both architectures | AArch64 |
| Kraken compared with a CPU or an emulator on this code | yes | only on the functions it shares with leanSPHINCS |

Nothing here is a statement about the Rust source. A theorem about the source would hold for every target and compiler, as far as the compiler is correct, and would trust the compiler entirely. There is none.

## What every proof here trusts

- **Lean**: the kernel, the elaborator, and the libraries each project's `lake-manifest.json` pins (Mathlib, VCVio, CompPoly and the others).
- **The specification**: `formal/Statement` is read, not proved. A theorem is only as good as the statement it proves.
- **The model**: [`formal/LIMITATIONS.md`](formal/LIMITATIONS.md).

`formal/tools/escape-scan.py` forbids the ways around the kernel (`sorry`, `native_decide` and the like), and the end theorems' axioms are compared with the three standard ones at every build.

## If you build it differently

The question a client team will ask: what do I have if my build is not yours? For leanSPHINCS `verify`:

| Your build | What you have |
| --- | --- |
| A Linux binding on x86-64 or AArch64 whose binary the linked-binary checker accepts | the theorem, not trusting the compiler |
| A Linux binary the checker rejects, such as one whose linker rewrote the proved instructions | no theorem. `formal/lean_sig_asm/TCB.md` lists which artifacts and link commands keep the proved instructions |
| Another compiler version or other flags | none, until the proofs are repaired for the new instructions |
| A workspace `cargo build` (`target-cpu=native`, which is cargo's default in this repository) | none: that code, vector instructions included, is not the proved assembly |
| macOS, Windows, another architecture | none: the Rust verifier runs |
| The Rust changed on `verify`'s path | none, until the proofs follow. A check fails as soon as the committed assembly is no longer what the Rust compiles to |

For leanXMSS the answer in every row is none: the proved assembly is in no shipped artifact, so every build runs the Rust crate, checked on vectors.

Formal verification here is a precise claim about a precise object, and each build above is a different one.

## What no proof here covers

- leanVM's Rust verifier, prover and guest against their Lean: checked on vectors.
- The Rust source of the signature verifiers, on any build that does not hold the proved assembly. That is every build of leanXMSS.
- Signing and key generation of both schemes, and the encodings' writers.
- Each language binding's own code around the verifiers. The proofs cover the two entry points the bindings call for leanSPHINCS, and nothing outside them.
- Side channels and running time, in any of it.
- The operating system, the CPU and the toolchains named above as trusted.

## Open, for the team to decide

- **Which configuration is the reference.** The proofs need one compiler, flag set and target named as the artifact that carries the theorem, and a decision on whether releases are built that way.
- **leanXMSS in the bindings.** Whether the bindings link the proved `xmss_verify`, as they do `sphincs_verify`.
- **Reproducible builds.** The assembly is reproducible from the source by a pinned compiler. The assembler, the linker and the CI image are not pinned.
- **A guard on statements.** The machine-code proofs keep their end statements in files that hold no proofs. A script (`formal/tools/statement-scan.py`) enforces that, and checks that `.github/CODEOWNERS` names owners for those files and for what they import in `formal/elf` and `formal/lean_sig_asm`. `formal/Statement`, which every theorem here is about, has no owners in that file, and whether an owner's review is required to merge is a repository setting. Whether to add owners for `formal/Statement`, and whether each end statement's hash should also be recorded, is open.
- **Proof repair.** What a change to the Rust or to the compiler costs to re-prove, and what ships when a fix is urgent and the proof is not ready.
- **Dependencies.** How Mathlib, VCVio and the other Lean libraries are reviewed, and Kraken, which is pinned to a commit of a personal fork.
