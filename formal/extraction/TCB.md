# What the proofs about the extraction trust

`formal/extraction/proofs` proves that the Rust `verify` of leanXMSS and of leanSPHINCS, translated to Lean, returns what the statement's verifier returns (`README.md` of each package). This page says what stands between those theorems and the verifier a user runs: what is proved, what is only checked, what is read and not proved, and what is trusted with nothing behind it. `LIMITATIONS.md` says what the extraction leaves out; this page is about what the proved part rests on.

Three words are used in one sense each. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a test that ran and passed, on the inputs it was given. **Trusted**: neither.

## The claim

```lean
lean_xmss.scheme.verify pk m sig =
  ok (LeanXmss.verifyWithKeccak (toPublicKey pk) (toMessage m) (toSignature sig))
```

and the same for `lean_sphincs.scheme.verify`. The left side is the Lean function Aeneas wrote for the Rust `verify`. So the extracted function returns on every input, with no panic, overflow or index out of range, and returns the statement's verdict. There is no hypothesis, and no opaque item is on the path: every function `verify` reaches is extracted with its body, down to Keccak-f[1600].

The theorem is about a Lean term. Everything below is about the distance between that term and the machine code a user runs.

## From the Rust to the theorem, and from the Rust to what runs

Two paths leave the committed source. The proofs are at the end of the first; a user is at the end of the second.

```
                   mechanical.py,        rustc front end                         hax Lean library,
committed Rust --> the patches     -->   (Charon's nightly)  --> Charon --> Aeneas --> CoreModelsExt --> the theorem
      |
      |            rustc, any version, any flags, any target
      +----------------------------------------------------------------------> the machine code that runs
```

| Layer | What it is | Status | Evidence |
| --- | --- | --- | --- |
| The specification | `verifyWithKeccak` in `formal/Statement` | read | it is what the security statement of `formal/` is about |
| The reading of Rust values | `toPublicKey`, `toMessage`, `toSignature` (`Defs.lean` of each package): which key, message and signature a Rust value stands for | read | proved injective (`LeanXmssProofs/Injective.lean`) |
| The extracted `verify` and everything it calls | the Lean of `crates/*/proofs/*/lean`, generated, never committed | proved equal to the specification | the end theorems; `hax.sh check` compares each one's axioms with the package's `axioms` file |
| The library models | the hax Lean library's models of `core` and `alloc`, and `CoreModelsExt` for what it lacks (on the path: `Ord::min`) | trusted | each model the proofs step through is first proved to compute what its Rust counterpart is documented to (`Keccak256Proofs/Library.lean`). That shows the model is the intended function, not that it is the standard library's code |
| Aeneas | LLBC to Lean, with its Lean library of machine integers, arrays and the `RustM` monad | trusted | none here. Its library is taken from a fork carrying two fixes for Lean v4.36.0 |
| Charon | rustc's MIR to LLBC | trusted | none here |
| The rustc front end | parsing, name and trait resolution, type checking, `cfg` evaluation, constant evaluation and MIR construction, by the nightly Charon is built against | trusted | none here |
| The patches | rewrites of Rust the tools cannot translate, applied for the length of an extraction | **checked**, not proved | each patch carries a test of every item it rewrites against the code it replaced, and records a deliberate break the test was seen to catch (`LIMITATIONS.md`, "What the patch tests establish"). Nothing in Lean relates the patched Rust to the committed Rust |
| `mechanical.py` | removes `tracing` spans and names anonymous constants, before the patches | trusted | the same tests run on its output |
| The compiler that builds what runs | rustc, at whatever version and flags the user builds with, from source to machine code | trusted, entirely | the crates' tests. The assembly-level proofs of `formal/native` remove this row for one build |
| Lean | the kernel, the elaborator, Mathlib, and hash-specs, which the proofs use as a pivot for Keccak-f | trusted | the packages contain no `sorry`, `native_decide`, `bv_decide`, `axiom`, `unsafe`, `implemented_by` or `set_option` (`hax.sh check`) |

## The compiler, twice

rustc is in this trusted base in two places, and they are different compilers.

**As the front end of the extraction.** Charon does not read Rust source: it is a rustc driver, and reads the MIR a specific nightly builds. That nightly decides how names and traits resolve, which `cfg` branches exist, what constants evaluate to, and what the MIR looks like. It is fixed by the Charon build pinned in the root `hax.toml` (`charon toolchain-version` prints it, and `hax.sh setup` installs it). A bug there that changed the meaning of the MIR would give a theorem about a different program.

**As the compiler of what ships.** The theorem is about the source. Nobody runs source: a user runs what some rustc made of it, and that rustc is not the nightly above, is not pinned by anything here, and is trusted for every step below MIR that Charon never sees: optimization, code generation, the standard library as compiled, linking. This is the price of a theorem that does not depend on the target: it holds for every build to exactly the extent that the build's compiler is correct.

## What the model of Rust assumes

- **Safe, sequential Rust.** The model has no raw pointers, no threads and no interior mutability. `verify`'s path uses none; the items that do are opaque and not on the path (`LIMITATIONS.md`).
- **Integers are checked.** An overflow or an out-of-range index is a failure in the model, and the theorems show none occurs. A release build wraps or does not check; the theorem covers it because the failure is never reached.
- **`debug_assert!` is a hard assertion** in the model and absent from a release build. The proofs show each one on the path cannot fire from `verify`.
- **`usize`.** The model's is the host's. `proofs/lean_xmss/README.md` records where a cast needs `usize` to be at least 32 bits.
- **The portable code path.** `hax.sh` switches off the hardware features the crates dispatch on, so every `cfg(target_feature)` choice takes its fallback, and the patches give every host one permutation and one chain walk. A build with the vector backends, which is what cargo produces in this repository, runs different code for Keccak and, with the `std` feature, for leanXMSS's chains. That code is compared with the proved code by tests and by nothing in Lean; the AVX-512 single-state permutation is compared with nothing.

## Pins

| | Fixed by | State |
| --- | --- | --- |
| `cargo-hax` | `HAX_REV` in `hax.sh` | pinned |
| Charon, Aeneas | `[tools]` in the root `hax.toml` | pinned |
| The rustc nightly of the front end | the Charon build | pinned through Charon |
| The hax Lean library, Lean | `[versions]` in the root `hax.toml` | pinned |
| Aeneas's Lean library | each `lakefile.toml`, by commit | pinned, to a fork (`dhsorens/aeneas`) until the pinned Aeneas build includes the two fixes |
| Mathlib, hash-specs and the rest | each package's `lake-manifest.json` | pinned |
| The statement | `formal/Statement`, by path | moves with the repository: a change there is a change to what is proved |
| The Rust | the commit checked out | the extraction is made fresh from it on every run; nothing generated is committed, so no stale copy can be proved |
| The compiler of `hax.sh test` | the caller's default toolchain; `stable` in CI | **not pinned**: the patches' tests run on whatever compiler is at hand |
| The compiler of what ships | the user | **not pinned**, by design |

## Where each check runs

| Check | Where |
| --- | --- |
| `hax.sh check`: every scenario extracts, the workspace and the proof packages build, no escape, each theorem's axioms are the recorded ones | CI, `extract` (`extraction.yml`) |
| `hax.sh test`: clippy and the tests on the patched source | CI, `patches` (`extraction.yml`) |
| The patched permutation against x86-64's own | on an x86-64 host only (`crates/keccak256/proofs/keccak256/patches/pre/tests`) |

`extraction.yml` runs weekly, on demand, and on a pull request that changes the extraction. It does not run on a pull request that changes only the Rust, so a change to `verify` can merge with these proofs broken, and the weekly run is what finds it.

## If the Rust or the build changes

| You change | What happens | What you have |
| --- | --- | --- |
| The Rust on `verify`'s path | `hax.sh check` fails at the next run, in a patch that no longer applies, an extraction that no longer translates, or a proof | nothing until the proofs follow |
| The Rust elsewhere in the three crates | nothing, unless it stops translating, which `repair.py` leaves opaque | the theorems as they are |
| The compiler, the flags or the target you build with | nothing | the theorems, as far as that compiler is correct and that build runs the portable path |
| A build with the vector backends or leanXMSS's `std` chain walk | nothing | the theorems about the portable code, and tests that the code you run agrees with it |
| Charon, Aeneas or the hax library | the pins move together (`README.md`, "Versions"); the generated Lean can change shape and the proofs with it | nothing until the proofs follow |

## Not yet

- **The patches are the weakest link.** Each one that is removed, by a fix upstream in Aeneas or the hax library or by a model in `CoreModelsExt`, moves a row of the first table from checked to proved. The three that are not mechanical rewrites (the Merkle fold without its visitor, one permutation on every host, leanXMSS's portable chain walk) are the ones to remove first.
- **The byte encodings are not covered.** The theorem takes a Rust key and signature, not their bytes: `from_bytes` is outside it.
- **The front end's nightly is not the compiler anyone ships with**, and nothing compares the two.
- **Nothing relates the extraction to the assembly** that `formal/native` proves. The two are separate proofs about the same specification.
