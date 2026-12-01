# Defence: batch S0 (faithful image scope)

Scope document: `formal/rv64mc/campaign/scope-faithful-image.md` (main checkout, uncommitted). No tracked file changed; `leanVM-t11`'s `crates/verifier` was patched for the native tests and restored (`git status` clean). Nothing left running.

## Decisions and why

- **Each "required" claim was tested by removing the deviation and running every check on the result.** The checks are an.py, check-relocs, decompile --proved, gen.py and elf-diff, plus reach.py for reachability. Nothing was asserted from reading alone. Four removals are byte-identical (`nounroll`, `jt`, `relax`, and the upstream-patched source through an idempotent `nostd-verifier.sh`). One, `panic`, changes only crate hashes: `gen.py --diff` reports 0 templates changed.
- **"Required" is split by who requires it.** The decoder or `step` (through `AllDecode`) requires `build-std`, a halting panic handler rather than `immediate-abort`, and no compressed words. The lift requires that no jump table and no `t0`-returning outlined function appear. `gen.py` and `check-relocs.py` require `--emit-relocs`, and today also fat LTO and a small inline threshold. That last group is tooling: section 1.3 of the scope says how to lift those limits, and the dead-code one is prototyped.
- **Tier A recommended, tier C the named fallback.** The brief and the user put fidelity first, and tier A is the workspace's own compile with no flags. The cost is stated plainly: 2.2 times the instructions, 1.7 times the loops, and 14 functions over 1,000 instructions. Tier C keeps the source unmodified and costs about what today does.
- **`linked_list_allocator` recommended.** It ties the hand-written first fit for the lowest peak and is a standard crate. Its free set is canonical, which I read from `split_current` (a remainder under 16 bytes makes the hole unsuitable; nothing is absorbed) and from `deallocate`'s merging. Talc and TLSF lose on peak (by 32%), code size and canonicity.
- **Peak measured natively, with the allocators' real algorithms.** This rests on the allocation trace being the same on x86-64 and RV64. It is the same Rust source, the same `alloc` from the same nightly, and every element type has the same size and alignment on both (usize 8). The bump model reproduces R0's guest figure (1,746,949,696 against R0's 1,746,949,648 for `Bytecode::new` alone, plus 48 bytes until the early reject).

## Evidence (all under `runS0/`)

- `ablate-build.log`; `v/*.report` (one per ablation and prototype); `v/*.elf`.
- `upstream-nostd.patch`; `wscheck.log` (workspace check, 0 warnings); `v/upbase.report` (byte-identical image from the patched crate).
- `matrix.out`, `matrix-ff.out` (allocator peaks; harness `nat/`).
- `runs/*.out` (statement machine: base 126,817,439 steps as in `notes/non-vacuity.md`; tier A honest 114,356,400 steps `a0 = 0`, flipped `a0 = 1`, truncated `a0 = 2`; A-fat and O2 `a0 = 0`).
- `genproto/gen.py` (prototype: unreachable functions and empty sections; produces output identical to `gen.py` on today's image and on A-fat); `lk/`, `lk-build.log`, `lk-build-fat.log` (every generated module of tier A and A-fat builds in Lean, `Gen.Image` and `Gen.Needs` included).
- `cmp.py`, `loops.py`, `reach.py`, `top.py`: the template, loop and reachability numbers.

## Claimed invariants a reviewer should check

- Today's image rebuilds byte-identically from the scratch harness (`v/base.elf` sha `d58fd6eb…`), so the ablations differ from today's only by the change named.
- No reachable function of any recommended image has a computed `jalr`: `reach.py` gives "reachable with computed jalr: []". That is what makes skipping the unreachable ones sound.
- The worst peak of `linked_list_allocator` over every input tried is 384.0 MiB (`phases`, all of it live), and 197.9 MiB on the adversarial bytecodes. `H` is 1408 MiB.

## Not done, and why

- The generated Lean of tiers B and C was not built. They pass the same Python checks as A, whose Lean build passed.
- Only `fibonacci-rate4` was run (and its flipped and truncated forms), as the brief asks. The other three fixtures of `notes/non-vacuity.md` belong in batch G0.
- The spilled-`auipc` support in `gen.py`/`check-relocs.py` was not prototyped: tier A does not need it.
- `cargo clippy` and `cargo fmt` were not run on the upstream patch: the components are not installed for this toolchain. They should run before the PR.
- Tooling installed: rustup `llvm-tools` and the `riscv64imac-unknown-none-elf` std, both user-level, for the pinned nightly; `lake build decompile` and `rv64mc-run` in `leanVM-t11`. `sudo apt-get install binutils-riscv64-unknown-elf` was refused by the permission system, so `check-relocs.py` ran behind an `llvm-objdump` wrapper (`runS0/bin/`).
