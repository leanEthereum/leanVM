# Scoping a faithful image (batch S0)

Branch `formal/rv64mc-safety` at `cd0486e8e`. Read-only on tracked files: every build and experiment ran in the worktree `leanVM-t11` (its `crates/verifier` patched for the experiment and restored) or in the session scratchpad, `runS0/` (paths below are relative to it unless they start with `crates/`, `formal/` or a directory of `formal/rv64mc`). The heap is `H = 0x78000000 - 0x20000000 = 1,476,395,008` bytes. "Instructions" are 32-bit code words; "templates" are `gen.py`'s, keyed by demangled name without crate hashes, so they match across builds.

## 0. Summary

* **Two deviations of today's build are required by the target, the machine or the lift; the rest are conveniences or do nothing.** Required: `-Zbuild-std` on a nightly toolchain (the target is tier 3 with no prebuilt `core`, and the prebuilt RV64 ones are compressed), and a guest crate around the verifier (entry, input decoding, a halting panic handler, an allocator; `panic = "abort"`, the target's default). The lift and `step` accept every other build tried: without the inline attributes, at `opt-level = 3`, with merged functions, with the default inline threshold, with the workspace's profile. `gen.py` (proof tooling, not the lift) fails on three of them, for two reasons it can be taught (section 1.3).
* **The `no_std` copy can go.** A 13-file upstream patch to `crates/verifier` (`#![no_std]`, `extern crate alloc`, `alloc::` imports, `std::` to `core::`; +35/-18 lines) passes the crate's tests and a check of the whole workspace. With `nostd-verifier.sh` made idempotent, today's guest built from the patched crate is **byte-identical** to today's image (`d58fd6eb…`). So the patch can land on `main` first, without touching the current theorems.
* **Recommended design (tier A):** the guest depends on `crates/verifier` itself, with the workspace's release profile verbatim (`opt-level` 3, `lto = "thin"`, `codegen-units = 1`), no rustflags, no inline attributes, and `linked_list_allocator`'s `Heap` (default features off) as the global allocator. It builds. `AllDecode` holds, and `Loaded` holds on the fixture. It has no computed jump in any reachable function, and `check-relocs.py` passes. `decompile --proved` lifts every function. A prototype `gen.py` (two small changes) templates it, and every generated module builds in Lean, including the kernel's link checks, `check_elf_words` and `Rv64mc.Gen.Image`. On `fibonacci-rate4` the statement's machine halts with `a0 = 0` after 114,356,400 steps. The flipped input gives `1` and the truncated one gives `2`.
* **Allocator: `linked_list_allocator`.** It is first fit over an address-ordered hole list, merged on free, and never absorbs a remainder, so the free list is exactly the heap minus the live blocks. Its peak on the adversarial inputs is 207,467,528 bytes (14.1% of `H`), against 1,746,949,696 for today's bump allocator. It is the lowest of the five algorithms measured, equal to a hand-written first fit. Its code is two out-of-line functions, 245 instructions in tier A (207 under fat LTO). Talc and TLSF peak about 33% higher, have 500 to 700 instructions of allocator code and depend on the order of their bins. A hand-written allocator matches its peak but is not a standard component.
* **The price of fidelity is the proof.** Tier A has 45,007 reachable instructions in 137 templates (`_start` included; 44,997 in 136 from `main`, as `campaign/scripts/callgraph.py` counts), against 20,888 in 230 today, and about 612 loop back-edges against 362. Fourteen of its templates exceed 1,000 instructions, and the largest has 3,601; today's largest has 949. Only 8 of today's 230 templates survive byte for byte (36 instructions). The Model layer (17k lines) carries over, and so do the tactics and the shape of `HoldsT`. The memory frame (`Env.Frame`, built on the bump pointer `NEXT`), the heap budgets and nearly all of `Proof/` and `Table/` (539k lines) do not. A cheaper and still source-faithful fallback (tier C: `opt-level = 2` and `-C llvm-args=-inline-threshold=25`, no source change) has 23,372 instructions in 178 templates, 413 back-edges, and 41 templates identical to today's.
* **2^24 becomes feasible with the new allocator.** Every adversarial and production input fits with at least 3.6 times headroom, so the four end theorems at `maxInputWords = 2^24` need no tight bound, only a first-fit "drift" budget (section 4.3).

## 1. Every deviation from a normal compile (question 1)

### 1.1 Method

`runS0/buildv.sh NAME PREP` copies the guest, applies one change (`PREP`) and builds it exactly as `regen.sh` does (the guest's own rustflags only, an empty target directory). `runS0/check.sh NAME` then runs each check that bears on the lift and on `step`. `an.py` decodes every word against riscv-zkvm's `Instr`, counting `unimp`s, W-operations outside `Instr`, computed `jalr`s and jumps that leave a function. The other checks are `check-relocs.py`, `decompile --to lean --proved` (functions left out, `Labort`s in the lift), `gen.py` into a scratch directory, and `elf-diff.py` against today's image. `reach.py` lists the functions that no direct call reaches from `_start`. The baseline rebuilds byte-identically (`d58fd6eb…`) in 13 s. RISC-V binutils are not installed, and installing them system-wide was refused, so `check-relocs.py` ran on rustup's `llvm-objdump`, behind a wrapper that indents its lines as GNU objdump does (`runS0/bin/`).

### 1.2 The table

Each row removes one deviation from today's build. Counts are functions/instructions. "Passes" means: no word outside `Instr`, no `unimp`, no computed `jalr`, `check-relocs.py` clean, no function left out and no `Labort` in the lift, and `gen.py` succeeds.

| deviation | why it is there | removed: result | verdict |
| --- | --- | --- | --- |
| `-Zbuild-std` (`core`, `alloc`) | `riscv64im-unknown-none-elf` is tier 3: `--print target-spec-json` says `"tier": 3, "std": false`; rustup ships no `rust-std` for it | Prebuilt alternatives are `riscv64imac` and `riscv64gc`, whose `core`/`compiler_builtins` are compressed. Built against `riscv64imac`'s prebuilt `core`: 12,717 16-bit instructions (19 in `memcpy`/`memset` alone), plus 98 float, 17 CSR and 1 atomic word. riscv-zkvm's 32-bit `decode` reads none of them | **required** (by `step`'s decoder, through `AllDecode`) |
| nightly toolchain (`nightly-2026-10-03`) | `-Zbuild-std`, `-Z merge-functions` | `-Z merge-functions` goes (below); `build-std` stays unstable | **required** (by `build-std`); pin kept for reproducibility |
| `no_std` mechanical copy of `crates/verifier` (`nostd-verifier.sh`) | the crate is `std`, the target has no `std` | Upstream patch, `runS0/upstream-nostd.patch` (13 files, +35/-18). `cargo test --release -p verifier`: 12 passed. `cargo check --release --workspace --all-targets`: clean, 0 warnings. Today's guest built from the patched crate, through a `nostd-verifier.sh` that does not add a second `#![no_std]`/`extern crate alloc`: **byte-identical** (`d58fd6eb…`) | `no_std` **required**; the copy a **convenience** (leaving `crates/` untouched) |
| `#[inline(never)]`/`#[inline(always)]` on every function (`inline-attrs.py`, `boundaries.txt`) | stable function boundaries: one template per Rust function, contracts per function | `noattrs`: 156/20,039, passes. 42 templates change, 83 are inlined away, 9 are new | **convenience** (proof modularity) |
| `-C llvm-args=-inline-threshold=25` (also applies to `core`/`alloc`) | little inlining, small functions | `nothresh`: 209/21,620. The lift is clean, but `check-relocs.py` reports 11 errors and `gen.py` fails (`build_layout`: lo12 user does not complete its auipc). Cause: `Bump::alloc` is inlined many times, and LLVM spills the `auipc` of `NEXT` to the stack (`sd a4, 0x48(sp)`) and reloads it into another register before the `%pcrel_lo` store | **convenience** of `gen.py`/`check-relocs.py`, which assume the lo12 user reads the `auipc`'s register (section 1.3) |
| `-C llvm-args=-unroll-runtime=false`, `-unroll-allow-partial=false` | loops stay single loops | `nounroll`: **byte-identical** | does nothing |
| `-C jump-tables=no` | the lift has no computed jump inside a function: `jalr x0, rs` is an indirect tail call whose candidates are function entries, so a jump table goes `wrong`; `gen.py` rejects it | `jt`: **byte-identical**. No faithful build (no flags at all) has a computed `jalr` in any reachable function either | does nothing on this source; the lift **requires** that no jump table appear, which the checks catch |
| `-Z merge-functions=disabled` | a function's code is its own | `merge`: 222/20,798, passes (13 templates change, 8 removed) | **convenience** |
| all four rustflags | | `noflags`: 199/21,452; the same lo12 failure as `nothresh` | convenience |
| `opt-level = 2` (workspace: 3) | smaller code | `o3`: 227/22,457, passes (78 templates change) | **convenience** |
| `lto = "fat"` (workspace: `"thin"`) | whole-program dead-code and drop elimination | `lthin`: 230/21,399. Five `core::fmt` functions (`pad_integral`, `usize as Display`, …; 523 instructions, 8 computed `jalr`s) stay in the image, referenced only from `.rodata` (panic messages' `fmt::Arguments`). No direct call reaches them and no reachable function makes a computed call, so they never run. `gen.py` fails on them. `lto = false`: 282/24,969, with the machine outliner's `OUTLINED_FUNCTION_*` (they return through `t0`: 5 `Labort`s) and a module-name collision in `gen.py` | **convenience** of `gen.py` (dead code); `lto = false` would be blocked by the lift (not proposed: the workspace uses thin) |
| `panic = "abort"` | a panic calls the handler, which halts with `2` | `nopanic` (profile default): only crate hashes change, **0 templates change** (the target's `panic-strategy` is already `abort`). `panic = "immediate-abort"`: 118 `unimp`s, 118 functions left out of the lift, `AllDecode` false | the target's default; `immediate-abort` would be **blocked by the decoder** |
| bump allocator, no-op `dealloc` | simplest contract; LTO deletes loops that only drop | replaced (section 2); makes `BoolVerdict` and `CompleteVerdict` false at `2^24` (`scope-input-bound.md`) | **convenience**, and the reason for this scope |
| blocks start 8-aligned | `Env.Frame` frames memory by doublewords: no two blocks may share one | `linked_list_allocator` gives it unasked: sizes rounded to 8 (at least 16), holes 8-aligned, and the largest alignment any allocation asks for is 8 (measured) | **required by the proofs' frame**, free with the recommended allocator |
| `--emit-relocs` | `gen.py`'s relocatable templates pair each `auipc` with its users | `norelocs`: the same instructions, data and addresses (`elf-diff`: 230 unchanged); `check-relocs.py` and `gen.py` fail | **required by `gen.py`**; metadata only, the loaded image (`imageOfElf`) is unchanged, so not a deviation of the code |
| `--no-relax` | calls stay `auipc; jalr` | `relax`: **byte-identical**: the target's features (`+m,+forced-atomics`) do not enable `relax`, so no `R_RISCV_RELAX` is emitted | does nothing; `gen.py` and `check-relocs.py` already fail on a relaxation relocation |
| `halt` a returning `ecall` plus `j .`, `#[inline(never)]`; `_start` | the machine halts at `ECALL`; no `unimp` after a `noreturn` asm | not tested further (guest code, not the verifier's) | **required** glue |
| `-C target-cpu=native` from the root `.cargo/config.toml` (what a build inside the repository picks up) | not wanted | With it: 230/21,098, 3,220 "not a recognized feature" warnings, and `main` changes (98 words). So it does change the code. `ADAPTATIONS.md`'s "rustc ignores" is inaccurate, and `regen.sh`'s comment is right | excluding it is **required** for a host-independent image (`regen.sh` already does) |

### 1.3 What `gen.py` cannot do yet (tooling, not the lift)

* **Dead functions with computed calls.** Under thin LTO, `core::fmt` code reached only through data stays in the image. Prototype (`runS0/genproto/gen.py`, about 45 lines): compute the functions reachable from `_start` by direct calls and jumps, and template only those. Today's image is unaffected (output identical file for file), and the tier-A image goes through. This is sound because no reachable function has a computed `jalr` (checked by `reach.py`), so control never reaches the others. The same prototype fixes a second corner: `Elf.section_at` matched an empty `.sdata` that sits at the address of the allocator's `.bss` static.
* **A spilled `auipc`.** With default inlining, LLVM sometimes keeps a static's `%pcrel_hi` in a stack slot and completes it from another register. This happens with the bump allocator (`NEXT`), with TLSF's state, and in `layout::tables`. Tier A happens not to contain it, but any source change can bring it in. `check-relocs.py` and `gen.py` should accept a lo12 user whose base register is not the `auipc`'s, and leave the address's provenance to the proofs (the symbolic executor tracks stack slots already). Not prototyped.

## 2. The most faithful buildable design (question 2)

### 2.1 Tiers

All four pass every check above (with the `gen.py` prototype for the thin-LTO ones). Each uses the upstream-patched `crates/verifier` directly (no copy), no inline attributes, `linked_list_allocator`, `--emit-relocs` and `build-std`. Reachable instructions and templates; loop back-edges are approximate (backward branches and `j`s).

| tier | profile | rustflags | reachable instructions | templates | back-edges | templates > 1,000 instructions | largest | identical to today's |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| today | O2, fat, attributes on a copy | 4 | 20,888 | 230 | 362 | 0 | 949 | 230 |
| **A** (recommended) | workspace's: O3, thin, cgu 1 | none | 45,007 | 137 | 612 | 14 | 3,601 (`verify_bus_balance`) | 8 (36 instructions) |
| A-fat | O3, fat | none | 47,317 | 120 | 678 | 11 | 5,161 (`layout::tables`) | 10 |
| B | O2, thin | none | 30,913 | 143 | 590 | 7 | 2,419 | 10 |
| C (fallback) | O2, thin | `-inline-threshold=25` | 23,372 | 178 | 413 | 5 | 1,914 | 41 (1,822 instructions) |

Why A: it is the workspace's own compile, with the verifier unmodified beyond its upstream `no_std` attribute, and it needs no flag. Its cost (section 4) is about twice today's code and 1.7 times its loops, in fewer, larger functions. Default inlining also widens the blast radius of later changes to `crates/verifier`: #738's report (`report/REPORT.md`, "Against #738") is the cautionary data point. Tier C keeps the source and the profile's spirit with two codegen settings, and is the fallback if A's proof cost is judged too high. Choosing between them is the user's call; this scope recommends A.

### 2.2 The guest (tier A)

* `Cargo.toml`: `verifier = { path = "../../../crates/verifier" }`, `linked_list_allocator = { version = "0.10.6", default-features = false }`; `[profile.release]` copied from the root `Cargo.toml` (`lto = "thin"`, `codegen-units = 1`). It stays its own workspace, since a member of the root one cannot have its own target.
* `.cargo/config.toml`: `target = "riscv64im-unknown-none-elf"`, `build-std = ["core", "alloc"]`, nothing else.
* `build.rs`: `-T link.x`, `--emit-relocs`. `link.x`, `_start`, `halt`, the panic handler and the input decoding are unchanged.
* The allocator, the only new code. `LockedHeap` needs `spin`'s compare-and-swap, which the target does not have (`atomic-cas: false`), so the guest wraps the unlocked `Heap` itself:

```rust
struct Heap(UnsafeCell<linked_list_allocator::Heap>);
unsafe impl Sync for Heap {} // one hart, no interrupts
#[global_allocator]
static ALLOCATOR: Heap = Heap(UnsafeCell::new(linked_list_allocator::Heap::empty()));
// first thing in `main`: unsafe { (*ALLOCATOR.0.get()).init(HEAP_START as *mut u8, HEAP_END - HEAP_START) }
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        match unsafe { (*self.0.get()).allocate_first_fit(layout) } { Ok(p) => p.as_ptr(), Err(()) => halt(ABORT) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { (*self.0.get()).deallocate(NonNull::new_unchecked(ptr), layout) }
    }
}
```

The prototype is `runS0/gF/` (`src/heap.rs` has every allocator behind a feature; `runS0/buildF.sh NAME FEATURE LTO [FLAGS]` builds it).

### 2.3 Allocators compared

**Peak heap.** Measured natively by `runS0/nat`, which runs `main`'s body with each allocator's real algorithm over an arena that stands for the heap. The figure is the high-water mark: the most the heap must hold, fragmentation included. Each allocator uses the `realloc` its guest wrapper would: the default (allocate, copy, free), or Talc's own in-place one. The inputs are R0's 11 adversarial inputs (`runR0/syn/`), the 7 production and recursion fixtures (`measure/words/`) and `fibonacci-rate4`. Bump reproduces R0's figure (1,746,949,696 on `keccak-19`). In MiB:

| input | peak live | bump (today) | top-only free | power-of-2 classes | **llff** | Talc 5.1.1 | TLSF (embedded-alloc 0.7) | hand-written first fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `keccak-19` | 141.5 | 1666.0 (over) | 1479.5 (over) | 326.4 | **197.9** | 262.1 | 262.4 | 197.9 |
| `complete-k8-19` (honest, accepted) | 141.7 | 1668.4 (over) | 1481.0 (over) | 327.2 | **197.8** | 262.1 | 262.2 | 197.8 |
| `keccakK4-19` | 77.5 | 1434.1 (over) | 1243.6 | 234.4 | **105.8** | 138.1 | 138.9 | 105.8 |
| `phases` (16.7M empty phases) | 384.0 | 384.0 | 384.0 | 512.0 | **384.0** | 384.0 | 384.0 | 384.0 |
| `paths` | 298.7 | 298.7 | 298.7 | 512.0 | **298.7** | 298.7 | 298.7 | 298.7 |
| `xmss900` (production) | 64.0 | 530.6 | 395.3 | 143.1 | **64.0** | 64.0 | 64.0 | 64.0 |
| `fibonacci-rate4` | 0.4 | 1.6 | 1.3 | 0.6 | **0.4** | 0.5 | 0.5 | 0.4 |

Every other input lies between these (`runS0/matrix.out`, `matrix-ff.out`). `H` is 1408.0 MiB; the worst llff figure is 27.3% of it (`phases`, where everything is one live vector). The largest alignment requested is 8.

**Fidelity, code, proof.**

| | fidelity | code in tier A | state | contract to prove |
| --- | --- | --- | --- | --- |
| **linked_list_allocator 0.10.6** | rust-osdev's, the usual `no_std` heap (blog_os, many kernels); used unmodified, default features off | `HoleList::allocate_first_fit` 79 and `HoleList::deallocate` 166 instructions (`Heap::` 91 and 116 under fat LTO), both out of line, with 176 and 354 call sites | address-ordered hole list, merged on free; a hole whose remainder would be under 16 bytes is skipped, never absorbed (`split_current`), so the free set is exactly the heap minus the live blocks (canonical) | a list-segment invariant over holes; the front-padding branch is dead for alignment at most 8 (holes are 8-aligned) |
| Talc 5.1.1 | widely used | 709 instructions in 3 functions, inlined into `drop_glue`s (384-instruction ones) | binned free lists, boundary tags; which block is chosen depends on bin order | bins, tags, in-place `realloc`; not canonical |
| TLSF (`embedded-alloc` 0.7, rlsf) | the embedded WG's | 523 instructions; a 32 KiB `.bss` bitmap/table; needs a `critical-section` stub | two-level bins, LIFO lists | the most state; not canonical. Its static also produced the spilled-`auipc` pattern (1.3) |
| hand-written first fit (16-byte granules) | none: ours | inlined everywhere unless marked `#[inline(never)]` | the same canonical free set as llff | slightly simpler than llff (no padding branches) |

**Recommendation: `linked_list_allocator`.** It ties for the lowest peak, it is a standard crate used as is, it is the smallest standard allocator in the image (about 10 loop back-edges), and its canonical state is what makes the proofs compositional. A function that frees every temporary leaves the allocator exactly as it found it, plus its outputs. The trade-off: its contract is a linked-list invariant in memory, which is real work (section 4), but it is about 250 instructions, proved once. A hand-written allocator would save a little of that proof and give up the standard component.

## 3. Prototype results (question 3)

All in `runS0/v/` (ELFs and `*.report`), lifted in `runS0/mc/`, generated in `runS0/genp/`.

| image | builds | functions (reachable) | instructions (reachable) | `unimp` | outside `Instr` | computed `jalr` reachable | `check-relocs` | lift | `gen.py` | Lean build of `Gen` | `rv64mc-run` on `fibonacci-rate4` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| today (`base`) | yes | 230 | 20,888 | 0 | 0 | 0 | clean | 230, 0 `Labort` | yes | (the branch's) | `a0 = 0`, 126,817,439 steps (as `notes/non-vacuity.md`) |
| **A** `F-thin-llff` | yes, 0 warnings | 148 (137) | 45,737 (45,007) | 0 | 0 | 0 (8 in 6 dead `core::fmt` functions) | clean | 148, 0 `Labort` | prototype: 137 templates | **all 160 modules**, `Gen.Image`, `Gen.Needs` (48 s wall, 7.5 CPU-min) | `AllDecode`, `Loaded`, `verify: true`, `a0 = 0` after 114,356,400 steps; flipped `a0 = 1` (3,389,629); truncated `a0 = 2` (1,484,525) |
| A-fat `F-fat-llff` | yes | 120 | 47,317 | 0 | 0 | 0 | clean | 120, 0 | today's `gen.py`: 120 | all modules (42 s) | `a0 = 0`, 114,018,532 steps |
| `F-fat-llff-o2` | yes | 122 | 29,609 | 0 | 0 | 0 | clean | 0 | yes | not built | `a0 = 0`, 118,492,683 steps |
| C `F-thin-llff-o2t25` | yes | 192 (178) | 24,041 (23,372) | 0 | 0 | 0 | clean | 0 | prototype: 178 | not built | not run |
| `F-fat-talc`, `F-fat-ff` | yes | 121, 123 | 49,655, 54,194 | 0 | 0 | 0 | clean | 0 | yes | not built | not run |
| `F-fat-bump`, `F-fat-tlsf` | yes | 115, 120 | 43,704, 49,056 | 0 | 0 | 0 | 221 and 21 errors (spilled `auipc`) | 0 | fails | | |
| thin-LTO variants with today's `gen.py` | yes | | | | | 0 | clean | 0 | fails on dead `core::fmt` | | |

The Lean build was done in a scratch Lake project (`runS0/lk/`) that holds only `EndStatement`, `ImageOfElf`, `Link/Basic` and the generated `Gen/`, with `.lake/packages` hard-linked from `leanVM-t11`. So the trusted reader `imageOfElf` takes the new ELF as it is (one executable segment; the `.bss` with the allocator's 48-byte static becomes zero words). The kernel accepts every template's `tmpl_eq` and `wf`, and `Needs` finds no recursion.

## 4. The proof impact (question 4)

### 4.1 Regeneration

`regen.sh` builds the guest, runs `check-relocs.py` and `decompile --to lean --proved`, then runs `gen.py` (templates, link modules, `Words`, `Index`, `Needs`, `Image`, `hashes.tsv`). `type-layouts.sh` writes `Gen/Layouts.lean`. For tier A, `regen.sh` drops the `nostd-verifier.sh` step and builds `crates/verifier` itself. `gen.py` takes the two changes of section 1.3. Generating and building `Gen` costs under a minute of wall time.

### 4.2 Templates: today to tier A

Matched by `gen.py`'s key (`runS0/cmp.py`):

| | tier A (thin) | A-fat | tier C |
| --- | --- | --- | --- |
| today's 230 templates identical (instructions) | 8 (36): `_start`, `halt`, `assert_failed_inner`, `slice_index_fail`, `panic_bounds_check`, `memcmp`, `memcpy`, `memmove` | 10 (110) | 41 (1,822) |
| present in both, changed | 106 | 95 | 100 |
| inlined or gone (today's instructions) | 116 (8,859) | 125 (10,599) | 89 (7,596) |
| new templates (instructions) | 23 (1,177), among them llff's two | 15 (1,034) | 37 (1,273) |
| growth of surviving functions | `ring_switch` 77 to 2,481, `layout::tables` 222 to 2,823, `verify_stacked_opening` 101 to 2,127, `keccak::open` 208 to 1,900, `eq_kernel` 102 to 1,012 | `tables` 5,161, `main` 3,818 | `verify_bus_balance` 1,914 |

`keccak_f`, `Sponge::duplex` and `E` multiplication survive as functions only at `opt-level = 2`. At O3 they are inlined into their callers, so every inlined copy of a loop needs its own invariant.

### 4.3 What carries over

* **Carries over unchanged.** `Model/` (17,280 lines, the Rust semantics, proved equal to the statement's verifier; the upstream patch changes no semantics) and `Model/Complete*` (`ModelComplete`). `Total/` (Lprog total correctness, any instruction set). The symbolic executor (`Tactic/`, `rv_sym`/`rv_symT`) and `LocalRun`. The Bridge and StepMeet to the statement's machine. The `_start` and `halt` proofs, whose templates are identical.
* **Carries over in shape.** `Holds`/`HoldsT` as "a contract of a function template under its callees' contracts". The functional half of each `Spec/` contract (the post-condition stated over a Model function) is reusable wherever the Rust function is still a machine function. For inlined Rust functions it becomes a lemma their callers' proofs apply to the inlined block's Model values. Loop invariants carry over as text to adapt, since the Model gives their shape, but not as proof scripts.
* **Does not carry over.** `Core/Env.lean`'s frame is the bump pointer's: `MayWrite` is the stack, `[NEXT before, NEXT after)`, `NEXT` and `Out`, and `NEXT` only grows. 1,866 files under `Proof/ Spec/ Core/ Table/ Final/` mention `NEXT` or `nextAddr`. The heap budgets (`HoldsB`, `Fits`, `BudgetStop`, `HoldsT.within`, `WalkB.wB`, the `B` contracts of `Bytecode::new`; 522 files) bound `NEXT`'s advance, which no longer exists. `Proof/` (511,678 lines, 1,996 files) and `Table/` (27,539 lines) are per template, and the templates changed.
* **The new heap framework.** `HeapInv live` is llff's hole list as a list segment, equal to the heap minus `live`. A call's frame owns the blocks it allocates (fresh, disjoint from `live`, within the heap) and the blocks it is given to free. The budget becomes `top`, the end of the highest live block, which the canonical state makes a function of `live`. First fit places a block in a hole below `top` or at `top`, so an allocation of `s` never ends above `top + s`. It cannot fail while `top + s + 16 ≤ heapEnd`, because the last hole then fits. A function's budget is a peak (`top` during the call is at most `top₀ + B_f`) and a drift (`top` after the call is at most `top₀ + D_f`). For a loop whose iterations free their temporaries, the drift sums only what each iteration keeps, plus what is live under it when it allocates. On the worst inputs the drift is far below `H` (measured peak 207 MB). So the four theorems at `2^24` need loose, not tight, budgets.

### 4.4 Trusted changes

* `EndStatement.lean`:
  * `maxInputWords := 2^24`.
  * The docstrings that name `2^16` words, "512 KiB" and "`2^11` instructions" (now `2^19`), and `CompleteVerdict`'s.
  * The image bullet of "Weaker than #738, or than intent": the image is the guest built from `crates/verifier` at the commit, with the workspace's release profile, `linked_list_allocator` and no inline attributes; no `nostd-verifier.sh` or `boundaries.txt`.
  * `Loaded`, `inWindow`, `step` and the input format do not change: the heap window `0x20000000..0x78000000` and `inputCapacity = 2^25` stay.
* `image.sha256`: the new image's.
* `ImageOfElf.lean`: no change (checked: `Gen.Image` builds from the tier-A ELF).
* `guest/ADAPTATIONS.md` rewritten. `guest/Cargo.toml`, `.cargo/config.toml`, `build.rs` and `src/main.rs` changed. `boundaries.txt`, `scripts/inline-attrs.py` and `scripts/nostd-verifier.sh` deleted. `regen.sh`, `gen.py` and `check-relocs.py` changed (untrusted tooling).
* **Upstream:** `crates/verifier` gets `#![no_std]` (the patch above), as an issue and then a PR to `main`. The root `AGENTS.md` rule ("a change to `crates/` lands with its `formal/` change") is met trivially: the semantics do not change, so no Lean changes, and `formal/check-all.sh vectors` must still pass (run it). rv64mc is not on `main` and not in CI (`git ls-tree main formal/` has no `rv64mc`; no workflow names it), so the PR carries no rv64mc change. On the rv64mc branch, `nostd-verifier.sh` must become idempotent before that commit is merged in, and its image then stays `d58fd6eb…` (tested).

## 5. Plan (question 5)

The current theorems are about today's image, built from `cd0486e8e`'s sources. They stay valid and buildable on `formal/rv64mc-safety` (PR #878) throughout, and the new campaign runs on a new branch stacked on it (`formal/rv64mc-faithful`). There, `Gen/` is regenerated for tier A on day one and the old `Proof/`/`Table/` are deleted, so the old ones remain in history as reference. Keeping both images in one tree would double every build for no gain. The trusted edits land last, after `main`'s contract is proved at the new image.

| phase | batch | tracks in parallel | size | depends on |
| --- | --- | --- | --- | --- |
| U | U0: issue and PR to `main`: `crates/verifier` `no_std` | 1 | small (the patch exists) | user's go |
| | U1: on #878, `nostd-verifier.sh` idempotent; image unchanged (`regen.sh --check`) | 1 | tiny | none |
| G | G0: new branch; tier-A guest (`guest/` rewritten), `regen.sh` without the copy; `gen.py` and `check-relocs.py`: unreachable functions, empty sections, spilled `auipc`; `Gen` regenerated; `rv64mc-run` non-vacuity on four fixtures; `notes/non-vacuity.md` updated | 1 | small to medium | U0 merged, or a local patch meanwhile |
| F | F1: heap framework: `Core/Env` frame by block ownership, `HeapInv`, `top`, peak and drift budgets; `HoldsT`/`Windows` re-based; `Tactic` lemmas for heap frames; satisfiability witnesses (as `HoldsTWitness.lean`) | 1 (the critical path), with design review | large | G0 |
| | F2: llff: a Lean model of `HoleList` (canonical free set, first-fit lemmas, the no-abort criterion), then `allocate_first_fit` and `deallocate` proved (both partial and total) at the image | 2 (model, machine proofs) | medium to large: 245 instructions, about 10 back-edges, list-segment invariant | F1's statements |
| P | P1..Pn: re-prove the image bottom-up by height, as waves 1 to 8 did (`plan.py` and `frontier_now.py` on the new `cg.json`), each function total (`HoldsT`), partial where the headline needs it, and with its budget | 4 to 8 tracks by call-graph region (bytecode, transcript and hash, layout and bus, WHIR and ring switch, Keccak) | 137 templates, about 45,000 instructions, about 612 loop back-edges; 14 functions over 1,000 instructions | F1, F2 |
| E | E1: `walk`, `main`: `MainSpecT`, `MainSpecB`, `MainSpecWR` at the image; `EnvFacts` re-checked | 2 | medium | P |
| | E2: completeness: `ModelComplete` reused; `CompleteImage` at the new image | 1 | medium | E1 |
| | E3: trusted: `maxInputWords := 2^24`, docstrings, `image.sha256`, `ADAPTATIONS.md`; one full `LEAN_ABORT_ON_PANIC=1 lake build Rv64mc` | 1 | small | E1, E2 |

**Size.** The previous campaign proved 229 templates of 20,888 instructions with about 362 loops, over waves 1 to 8 and completeness batches C0 to C2, writing 512k lines of `Proof/`. Phase P is its machine-proof part again, at 2.2 times the instructions and 1.7 times the loops. The Model, the completeness of the Model, the tactics and the method are reused, which was a large share of the first campaign's cost. The functions over 1,000 instructions are the main risk: the previous campaign's 900-instruction functions did not fit a 3-hour box. Tier C cuts phase P to about 1.1 times the instructions and 1.14 times the loops of the first campaign, with 41 templates identical, so it is the lever if the cost must fall.

**Re-proving at scale.** Use the retargeting method of the `maintaining-lean-projects` skill:
* match old and new templates by key (`cmp.py`);
* for each surviving function, port its `Spec/` post-condition and the shape of its loop invariants, and re-run the proof script against the new template, since the symbolic executor absorbs register and offset changes;
* for each inlined Rust function, turn its spec into a Model-level lemma about the inlined block;
* prove each new large function in parts, as `TryMapW`/`FrameworkW` were split (`/Run`, `/Mid`, `/Fin`).

Build only the changed modules per agent, under `lean-slot.sh` and `timeout`, with one full build at the end.

**Risks.**
* (1) Large inlined functions are expensive, and inlined copies multiply loops: mitigate with tier C, or with block lemmas.
* (2) Default inlining is unstable under later `crates/verifier` changes, and every upstream change can re-shape many templates. This is a maintenance cost the inline attributes existed to avoid. Mitigation: the spilled-`auipc` support, plus a CI check that runs `regen.sh --check` on PRs touching `crates/verifier`, if rv64mc lands on `main`.
* (3) The heap framework F1 is new design and on the critical path, so it should be reviewed before phase P starts.
* (4) llff's list walks make runs longer in steps on fragmented heaps. They were measured fine (0.6 s natively on the worst input, and fewer steps than today on `fibonacci-rate4`). No theorem bounds steps.
* (5) `linked_list_allocator`'s version is pinned in `Cargo.lock`, and an update re-proves two functions.
