# Adversarial review of batch G0 (faithful image, tier A), round 1

Reviewed: `06dea064e..a9ab486c9` on `formal/rv64mc-faithful` (worktree `leanVM-t11`, seven commits), against `campaign/briefs/taskG0.md`, `campaign/scope-faithful-image.md`, `campaign/faithful/review-s0.md` and `runG0/DEFENCE.md`. No tracked file was changed, the worktree's `git status` is clean, nothing is left running. My scratch work is in `scratchpad/review/g0/` (`v0`..`v5b`: build variants; `tools/reach.py`, `tools/cmpcode.py`; `commits/`: per-commit legacy checks; logs).

## Verdict

**Clean: no critical and no major finding. Nine nits.** The image is `crates/verifier` itself under the workspace's profile with no rustflags and no attributes, the two extra settings change no instruction, the root `target-cpu=native` does not reach the build, `gen.py`'s reachability cannot skip a reached function silently, its defaults reproduce today's output file for file, and the legacy image and today's end theorems are untouched. Every claim of the defence that I could rerun reproduced, with one understatement (N3) and three things left unverified (listed at the end).

## What I checked, and the result

### 1. Fidelity

| claim | check | result |
| --- | --- | --- |
| the guest is `crates/verifier` itself | `guest/verifier` is a tracked symlink (mode 120000) to `../../../crates/verifier`; `Cargo.toml` depends on `path = "verifier"`; no copy, no `nostd-verifier.sh`, no `boundaries.txt` on this path | holds |
| the workspace's release profile | root `Cargo.toml`: `lto = "thin"`, `codegen-units = 1`; guest: the same two keys plus `trim-paths = "object"` | holds |
| no rustflags | `guest/.cargo/config.toml` is the target and `build-std` only; `build.rs` passes `-T link.x` and `--emit-relocs` (link arguments); `regen.sh` builds with an empty `CARGO_ENCODED_RUSTFLAGS` | holds |
| no attributes | the patch adds none to `crates/verifier`; `guest/src/main.rs` keeps `#[inline(never)]` on its own `halt` only (glue, documented in `ADAPTATIONS.md`) | holds |
| `imageF.sha256` reproduces | `regen.sh --check` in the worktree: `8174ecc2...`, `gen.py: 137 functions; files that would change: none`, rc 0. A copy of `guest/`, `crates/verifier` and the root `Cargo.toml` at a third path (`review/g0/v0`), plain `cargo build --release --locked`, no config above it: `8174ecc2...` byte for byte | holds |

**The `no_std` patch (`40d4ada81`).** 14 files, +37/-20: `#![no_std]`, `extern crate alloc`, `alloc::{vec, vec::Vec}` imports, `std::` to `core::` (`alloc::collections::BTreeMap`), `core::error::Error`, the two doc strings. No logic line changes. Rerun on the branch head with a scratch target directory: `cargo test --release --locked -p verifier` 12 passed; `cargo clippy --release -p verifier --all-targets -- -D warnings` clean; `cargo fmt -p verifier --check` clean; `cargo doc -p verifier --no-deps` clean; `cargo check --release --locked --workspace --all-targets` rc 0; `cargo test --release -p stable_lean_vm_core portable_verifier` 3 passed (the pin `AGENTS.md` names); `cargo check --release --offline` of `formal/lean_vm/scripts/{rust-verifier-cli,wire-diff,guest-export}` (the other consumers of the crate, which the defence did not check) rc 0. It is minimal and suitable as an upstream PR on its own. Still owed before that PR (the defence says so): `formal/check-all.sh vectors` and `bindings/`'s CI.

**The two settings beyond tier A.** Four out-of-repository builds of the same sources, plain `cargo build --release --locked`:

| variant | sha256 | `.text` bytes | `.rodata` bytes | code against v0 (per function, relocated immediates masked) |
| --- | --- | --- | --- | --- |
| v0: as committed | `8174ecc2...` | 182,328 | 8,200 | |
| v1: without `trim-paths` | `5357ca29...` | 182,328 | 8,384 | 143 of 143 functions equal, same order |
| v2: without the symlink (`../../../crates/verifier`) | `1f2bc88a...` | 182,328 | 8,384 | 143 of 143 equal, another order |
| v3: neither (the scope's tier A) | `98edc94e...` | 182,328 | 9,560 | 143 of 143 equal, another order |

So neither setting changes an instruction; the symlink changes the functions' order in `.text` (the disambiguator enters the symbol names), hence addresses and relocated immediates only. Both are needed for a path-independent hash: v1's `.rodata` names `/home/devops/.cargo/registry/...` and `/home/devops/.rustup/toolchains/...`, and v3's also names the checkout (`.../review/g0/v3/crates/verifier/src/*.rs`). The committed ELF has no absolute path (`strings out/genF.elf | grep -c '/home/\|/tmp/'` is 0).

**`target-cpu=native`.** v5a: the v0 copy with the root `.cargo/config.toml` placed above it, built with `CARGO_ENCODED_RUSTFLAGS=`: `8174ecc2...`, 0 warnings. v5b: the same without the variable: `df11e78d...`, 6,086 "not a recognized feature" lines, `.text` 185,508 bytes. So the root flag does reach a plain build, the empty variable is what stops it, and it does stop it (with it the image equals the one built where no config exists).

### 2. The lift tooling

- **Reachability cannot hide a reached function.** `reachable` follows the candidates of every `Lcall`/`Ltail` from the function at `e_entry`; an item with neither candidate form fails; `(List.range N)` adds every function. Every reached function then goes through `templatize`, which fails on a call whose candidate list is not exactly the callee the `auipc`+`jalr` pair reaches, on any `List.range` and on any `Target.direct`. Three tests:
  - An independent analysis of the raw ELF (`tools/reach.py`: `jal`, conditional branches, `auipc`+`jalr` pairs, across function boundaries too; N4 of review-s0) gives the same set: 137 of 143 functions, 45,007 of 45,582 instructions, and **no computed `jalr` in a reached function**. The six dead ones hold the image's 9 computed `jalr`s.
  - The base's `gen.py` on the faithful ELF fails on `Formatter::pad_integral` (`(List.range 143)`), so the dead code is what the old generator tripped on.
  - Injected fault: one reached call's candidates replaced by `(List.range 143)` in a copy of the lift: the new `gen.py` exits 1 on `pad_integral`. A computed call in reached code makes the generator fail, as claimed.
  - Reachability is tooling in any case, not trust: a function without a template has no link and no contract, so a proof that needed it would not go through; `Index.lean` and `words` still hold all 143.
- **`--ns`, `--image-ns` defaults.** On a fresh `decompile` of `out/gen.elf`: the base's `gen.py` and the new one with no namespace flag write identical trees (`diff -r`: 258 files), identical to the worktree's `Rv64mc/Gen` (but `Layouts.lean`, `type-layouts.sh`'s) and `Gen.lean`. The new `gen.py` on a fresh `decompile` of `out/genF.elf` writes the worktree's `Rv64mc/GenF` exactly.
- **`Rv64mc/Faithful/Image.lean`.** Its four `kernel_eq`s are `Final/End.lean`'s for today's image, on `GenF.image` and `GenF.words`: `all_decode_check`, `wf_check`, `words_in_check`, `entry_check`, and its three theorems go through the same lemmas of `Final/Image.lean` (`allDecode_of_all`, `loaded_exists`, `wordsIn_of_check`). `End.lean`'s `next_check`, `static_region` and `layout_check` are the bump allocator's frame and rightly not ported. `lake build --no-build Rv64mc.Faithful.Image` reports it up to date, so it is built against the current `out/genF.elf`.
- **`imageF.sha256` and the ELF Lean reads.** `sha256sum out/genF.elf out/canonF.elf` and `imageF.sha256` agree (`8174ecc2...`), `GenF/Image.lean`'s text carries the same hash, and `regen.sh --check` rebuilds to it and `cmp`s `out/genF.elf`. As for the legacy image, the tie is `regen.sh --check`'s, not the kernel's (N6).

### 3. The legacy image

- `regen.sh --legacy --check` at the head: `d58fd6eb...`, `gen.py: 230 functions; files that would change: none`, rc 0. I also ran it on a `git archive` of each of the first five commits in scratch (`regen.sh --check` where `--legacy` does not exist yet): `d58fd6eb...` and no file would change at `e22e59034`, `40d4ada81`, `5c6ce48db`, `a88d339a4`, `e50064a96`. The last two commits touch documents only.
- `guest-legacy/` is the base's `guest/` byte for byte, but two sentences of `ADAPTATIONS.md`.
- `git diff 06dea064e..HEAD --stat -- formal/rv64mc/Rv64mc lakefile* lake-manifest.json link-batches.txt boundaries.txt image.sha256`: one file, the new `Rv64mc/Faithful/Image.lean`. No statement and nothing the end theorems import changed.
- `lake build --no-build Rv64mc.Final.CompleteImage Rv64mc.Final.MainSpecWRProof Rv64mc.Final.End Rv64mc.Faithful.Image`: `All targets up-to-date (10182 jobs)`, rc 0. Today's `rv64_safeVerdict_image`, `rv64_boolVerdict_image` and `rv64_completeVerdict_image` stand as built.

### 4. Non-vacuity and inventory

- `rv64mc-run out/canonF.elf` on the defence's `fibonacci-rate4` words (not regenerated by me): flipped `verify: false`, halted after 3,389,629 steps, `a0 = 1`; truncated `decodeInput: none`, 1,484,525 steps, `a0 = 2`; honest `verify: true`, halted after 114,356,400 steps, `a0 = 0`. The three step counts are the defence's. `AllDecode: true` and `Loaded: true (code true, data true, input true)` on all three.
- Inventory, recomputed from `GenF/index.tsv`, `Gen/index.tsv` and `callgraph.py`: 143 functions, 137 reached, 45,007 instructions, 575 dead; size buckets 4 / 10 / 17 / 40 / 66; largest `verify_bus_balance` 3,601; the by-height table sums to 45,007 with `_start`'s 10 and to 137 functions; back-edges 587 against 361; matched by key 114 (8 + 106), 116 gone with 8,859 instructions, 23 new with 1,177; `allocate_first_fit` 79 and `deallocate` 166. All as written. `callgraph.py` with its new argument gives the base script's output on `Gen` (229 entries equal by module).

### 5. Hygiene

- Seven commits, conventional titles, each with the `Co-Authored-By` the brief names. No em or en dash in the diff or the messages.
- `Rv64mc/GenF/`, `Rv64mc/GenF.lean`, `out/` and `guest/target` are ignored (`git check-ignore`), none of `GenF` is tracked; the largest file added is `inventory.md` (323 lines).

## Findings

None critical, none major.

### Nits

- **R1-1 (nit). A machine set up from the handoff archive can no longer run `lake build Rv64mc`.** `lakefile.toml`'s glob `Rv64mc.+` takes `Faithful/Image.lean`, which imports the gitignored `Rv64mc.GenF`. `README.md` now lists both `regen.sh` runs, but `campaign/README.md` (steps 1, 2 and 4) still says Rust is needed only to regenerate the lift, takes `Gen` from `Gen.tar.gz`, and then builds `Rv64mc`. The defence notes the consequence (D8) without fixing the instruction. Fix: say in `campaign/README.md` that `GenF` must be generated (or archived beside `Gen`) before the default target builds, or keep `Faithful/` out of the default glob until the switch.
- **R1-2 (nit). `regen.sh --check` does not run as documented on this host.** `check-relocs.py` calls `riscv64-unknown-elf-readelf` and `-objdump`, which are not installed; the defence's evidence ("`regen.sh --check` passes") needs `runS0/bin`'s wrappers on the `PATH`, which the defence does not say (the README does mention a wrapper, but it is not in the repository). My first two runs failed for this reason. Fix: commit the wrapper under `scripts/`, or let `check-relocs.py` fall back to rustup's `llvm-objdump` and `readelf`.
- **R1-3 (nit, defence). D5 understates what `native` changes.** It lists `main`, `memset` and one `Debug` function. With relocated immediates masked, 114 of the 143 functions differ between `8174ecc2...` and `df11e78d...` (`tools/cmpcode.py`; `.text` grows from 182,328 to 185,508 bytes). The conclusion is unaffected, and stronger.
- **R1-4 (nit). A stale comment in `guest/Cargo.toml`** (line 24): the panic locations are said to name `/cargo/deps/verifier-0.1.0/src/...`; the image names `verifier/src/...` (as `ADAPTATIONS.md` says), since the symlink puts the crate under the workspace root.
- **R1-5 (nit). "`imageF.sha256` holds on every machine" is wider than what was tested** (`ADAPTATIONS.md`, `Cargo.toml`'s comment, the defence's third invariant). Shown: independence of the checkout's location (three paths by the defence, a fourth by me) and of the root config. Not shown: another `$HOME`/`CARGO_HOME`, another host triple (Cargo's metadata hash takes rustc's host), a `CARGO_PROFILE_RELEASE_*` variable or a `[profile]` in a user's Cargo config (the empty `CARGO_ENCODED_RUSTFLAGS` covers rustflags only). `regen.sh --check` would catch each; say "on this toolchain and host, wherever the checkout sits".
- **R1-6 (nit). `GenF.wordsIn` has no axiom pin**, though the defence (D8) says the axioms are pinned: `#guard_msgs in #print axioms` covers `allDecode` and `loaded_nonempty` only. And, as for the legacy image, no Lean fact ties `GenF.image` to `imageF.sha256`: the hash sits in a comment of `GenF/Image.lean` and the check is `regen.sh --check`'s (`ImageOfElf.lean` says the reader is trusted). Worth one sentence in `Faithful/Image.lean`'s header, which now reads as if the hash were checked.
- **R1-7 (nit). One new line over 120 characters**: `gen.py`, the `files[f"../{NS.rsplit(...)}.lean"] = umbrella(...)` line (126). The patch's `Cargo.toml` description (125) and `lib.rs`'s first doc line (124) are single prose lines, which the repository does not wrap; `rustfmt` accepts both.
- **R1-8 (nit). `Gen/Layouts.lean` has no faithful counterpart** and `type-layouts.sh` now serves the legacy guest only. Declared under "Not done" and deferred to F1; recorded here so the switch commit does not forget that `type-layouts.sh` has to be adapted or dropped with `guest-legacy/`.
- **R1-9 (nit). `guest/verifier` is a symlink in the tree.** It works with `git archive` and `cp -a` (`iterate.sh`'s paths), not on a checkout without symlink support (Windows without `core.symlinks`). `ADAPTATIONS.md` explains why it is there; a line that a broken link shows as "`verifier` is not a directory" would save a reader time.

## Drift between the defence and the code

- D5(b), understated (R1-3). D8's "axioms pinned" covers two of three theorems (R1-6). D1 and the invariants' "`regen.sh --check` passes" needs the unmentioned wrapper (R1-2).
- D6's "the same 143 functions, the same 137 reached" against the prototype: confirmed on `runG0/proto/GenF` (same keys and sizes; 43 templates' hashes differ, the data words that hold path strings).
- No change in the diff is unexplained by a decision. `--no-relax` is gone from `guest/build.rs` (the scope found it does nothing; `gen.py` and `check-relocs.py` fail on a relaxation relocation), and `ADAPTATIONS.md`'s last paragraph covers it.

## Not verified

- That the four fixtures' word files are what `export-verifier-fixtures-rust.sh` writes on this tree (I ran the defence's files), and the nine runs other than `fibonacci-rate4`'s three.
- `formal/check-all.sh vectors` and `bindings/` on the patched crate (owed for the upstream PR, not for G0).
- N5 of review-s0 (the highest heap address of a run against the native figure): still open, as the defence says.
