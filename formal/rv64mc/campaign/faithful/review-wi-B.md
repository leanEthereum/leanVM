# Review B of batch I (tooling and evidence), round 1

- Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-faithful-wi`, diff `51668e0ce..cd4563331`. Nothing in it was edited; `git status` is clean after the review.
- Scope: `type-layouts.sh` on the faithful guest, `capture.py` and its contract modules, the census claims, `status.md` / `cg.json` / `frontier_now.py`. The Lean contract shapes (`CoreH`) are the other reviewer's.
- Everything I ran is in `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wiB/` (a `git archive` copy of the head under `tree/`, logs, two probe scripts). Nothing is left running.

## Verdict

**Not clean: three major findings, all in `capture.py`, none critical.** The evidence batch I produced stands: the layouts are right, `--legacy` is unchanged, `Transcript::merkle` does return a live `Vec`, `MemsetH`'s vacuity at the stack calls is real, and the ledger matches the call graph. What does not stand is the claim that `capture.py` checks the Lean statements exactly. It checks each contract's own `Pre` and its functional post faithfully, but its frame is wider than the four contracts' `StackW`, its stop check never fires, and the emulator does not enforce the statement's windows. None of the three changes a batch I result (reasons under each), but each should be fixed before the tool vets a contract with a stop, a heap shape, or a boundary-sensitive `Pre`.

## Major

### R1-1 (major) A call that does not return is never checked or counted; the stop check is dead code

- **Where:** `capture.py` lines 283 to 288 (`enter`, the `fi_halt` arm) and `check_call`.
- **Issue:** at `halt`, `'halt'` is appended to `c.bad` of every contract call in flight whose contract has `stops = False`. But `c.bad` is only reported by `check_call`, which runs from `finish`, which runs when a call returns. The run ends at the `ECALL`, so the frames in flight are dropped: no failure, and the call is not even in the `calls` count. The defence says the tool checks "the post, the ABI and the stop".
- **Evidence:** `wiB/stop_probe.py` puts a `stops = False` contract on `Main` and runs `hint-rate4-trunc` (which halts in `Start > Main > VerifierRv64.Halt`): result `halt 2 ... cres {} errs []`, zero calls, zero failures. The census shows the same blind spot: `Main | 48` calls over 72 runs (the 24 truncated runs never count).
- **Consequence:** a no-stop contract (`HoldsTH` with the default `Stop := False`) on a function that halts passes with 0 failures. The exact-stop shapes this batch adds (`a0 = 2 ∧ (¬ Room ∨ Fail)`) cannot be fuzzed at all: there is no `stop` predicate hook. The same hole swallows a call that returns with a wrong `sp` (the return hook requires `sp` to match, so it never pops).
- **Batch I's results are unaffected:** every halt stack in the logs is `Start > Main > VerifierRv64.Halt`, so no `keccak_hash`, `memcpy` or `memset` call was in flight.
- **Fix:** on `Halt` and `Fault`, walk `cframes`: for each call whose `Pre` held, fail if `not con.stops`, else evaluate a `con.stop(c, x)`; count these calls; report in-flight calls in the census too.

### R1-2 (major) The frame checked is `HeapW`'s, not the `StackW` of the contracts checked

- **Where:** `capture.py` `may_write` (lines 229 to 234).
- **Issue:** every contract's frame allows the callee's stack, `Out`, **the allocator's static, and any heap address outside the blocks in use at entry** (holes, and blocks allocated during the call). That is `MayWriteH`. All four contracts run (`KeccakH`, `MemcpyGH`, `MemsetH`, and the planned `MemsetGH`) are plain `HoldsTH` with `W = StackW env sp Out`: stack and `Out` only. `KeccakH`'s docstring says "(not the allocator)". `MemcpyGH`'s second post conjunct (every byte outside the destination and the callee's stack kept) is likewise only checked through this tracker plus the edge bytes of the destination's doublewords.
- **Evidence:** `wiB/stop_probe.py`, with a `MemsetGH` call: `may_write heap hole 0x30000000: True`, `may_write allocator static: True`, `may_write caller stack outside Out: False`.
- **Mitigation already there:** shape `none` fails a call that reaches `allocate_first_fit` or `deallocate`, so only a direct write to a hole or to the static would slip through (an overrun past the last live block, say). Low exposure on a compiled image, which is why batch I's four results stand, but it is the lenient direction.
- **Fix:** for shape `none`, use `STACKLIM <= a < f.sp or con.out(c, a)` and nothing else.

### R1-3 (major, low exposure) The emulator does not enforce the windows, and the convention's half of `Pre` is not checked

- **Where:** `emu_fast.py` `load` / `store` (not in the diff, but the tool's claim rests on it); `capture.py` `enter`.
- **Issue:** `HoldsTH` is total over `WinOk`: the machine of `EndStatement.lean` stops at a load or store not wholly inside `0x10000000..0x78000000` or `0xa0000000..0xc0000000`, and at a load from code. `FastEmu` checks alignment and stores into code only; an out-of-window load returns bytes silently. So a contract whose `Pre` admits a call where the image reads outside a window (the reason `ReadOk` rounds to doublewords) passes. Separately, `HoldsH.pre` also requires `sp % 16 = 0` and `stackLimit + need ≤ sp`; neither is checked at the dynamic calls ("checks `Pre` at every dynamic call" covers the contract's own conjuncts only).
- **Scope of the claim:** capture shows `Pre` holds at the observed calls and the post holds on those states. It cannot show a `Pre` is strong enough on states the fixtures do not reach (a buffer ending at a window edge). That needs `fuzz.py`'s random-state mode; the defence's "Not done" says so for `Err` paths but not for this.
- **Fix:** fault on `not in_window(ad, n)` in `load` and `store`; check `sp % 16 == 0` and `STACKLIM + need <= sp` (from `GenF/Needs`) at each contract call.

## Nits

- **R1-4 Evidence that does not reproduce.** The defence (1.2) quotes `frontier_now.py campaign/faithful/status.md` as `ready to prove: 33 functions, 2518 instructions`. At every commit of the branch (`9dc2391d7` to `cd4563331`) it prints `32 functions, 2508 instructions`. The list itself looks right (leaves and functions calling only `P1` rows).
- **R1-5 `waves.md` still says `scoped` for `Transcript::merkle`** (2.3 line 80, `MerkleC`; 3.1 line 135), and W's row lists it as "frozen, T". `status.md` is corrected and its note says so, but T3 freezes `MerkleC` from `waves.md`. Amend `waves.md` under its change rule. Also the census's `returned blocks held by: ret a1:37` is spurious: the function returns through `a0` (sret) and the block is at `*a0 + 8`; `held_by` tests `a0`/`a1` at return before the argument pointers, and `a1` is a scratch register there.
- **R1-6 `type-layouts.py pts()` ignores the crate tag when attaching field lines.** Cargo forwards concurrent rustc stdout line by line, and the faithful `pts.txt` is interleaved (`[core]` 4394 lines, `[compiler_builtins]` 370, `[core]` 7, `[compiler_builtins]` 44, `[alloc]` 1676, `[linked_list_allocator]` 279, `[alloc]` 7, ...). In my run every switch fell on a type boundary, but nothing guarantees it; a cut mid-type would append one crate's fields to another's type. Now that lines are tagged, keep `cur` per crate. The legacy path has the same pre-existing exposure with no tag. Not a soundness matter (a wrong constant fails a proof), and `--check` would show it as a diff.
- **R1-7 `capture.py` always exits 0.** My run ended `65929 failures ... rc 0`. `MemsetH`'s expected `Pre` failures are counted in the summary's failure total, so there is no clean zero to gate on either. Give it an exit status and a way to mark a contract as expected-vacuous.
- **R1-8 The mutation runs cover less than "catches violations" suggests.** They show: `Pre` is evaluated (`keccak-out-heap`), two post comparators work (`keccak-post-off1`, `memcpy-post-off1`), and `Out`'s upper bound is enforced on live blocks and the stack (`memset-out-short`). No negative control exists for the ABI check, the shape-`none` allocator check, the shadow heap, peak, drift, `alloc`/`consume`, the stop (R1-1), the cut predicate, or the Model route (`emul-swap` is defined but has no logged run, and it only flips the Python reference, not the Lean side). The Model route also deduplicates by arguments (`setdefault`), so a second call with the same arguments and a different result is dropped.
- **R1-9 `MemsetGH` and `EMulC` have no Lean definition** (`grep` finds neither in any `.lean`). "`MemsetGH` held at every call" is a statement about `contracts/mem.py`. T1 must transcribe exactly that (`DstOk`, `Out` from `dst / 8 * 8`, edge bytes kept) and rerun.
- **R1-10 `cg.json` is committed but `callgraph.py` writes it in a nondeterministic order.** Regenerating gives the same 136 entries (sorted contents equal) in a different order, so `cmp` fails and the file will churn. Sort before writing.
- **R1-11 Hard-coded image facts in `capture.py`:** `F_AFF`, `F_DEALLOC`, `F_HALT`, the code bound `0x80030000`, `ALLOC = 0xa0002008`; `frontier_now.py` hard-codes `_start` (`n = 10`, callee `Main`). They go stale silently on a regen; read them from `index.tsv` by module name. `model_route.py`'s default work directory is `/tmp/capture-lean`, outside any session directory.

## What I checked and found right

**`type-layouts.sh`.**
- `--legacy --check` in the copy: rc 0, no output. The legacy `Rv64mc/Gen/Layouts.lean` it was compared with has the same sha256 in all 16 worktrees on the host, so the legacy output is byte-identical to today's.
- Default `--check` against the worktree's `GenF/Layouts.lean`: rc 0. The ELF that build produced has sha256 `8174ecc2...`, equal to `imageF.sha256` and `out/genF.elf`: the layouts are read from a build of the very image.
- Offsets against the disassembly of `out/genF.elf`:
  - `Transcript::merkle` (`0x80010aa4`): `ld 0x148(a1)` = `Transcript.proof` 328; `0x158(a1)` = `opening_offset` 344; `lbu 0x160(a1)` = `checked` 352; `0x20`/`0x28` of the proof = `merkle_openings` 24 plus `Vec.ptr` 8 / `len` 16; element stride 24 and `0x38` = `MerklePath` 56; `leaf.len` at 16, `siblings.len` at 40, `leaf_index` at 48.
  - `Sponge::duplex` (`0x80008f50`): `state` 24 (`a0 + 0x18`, 200 bytes), `pending` 224 (`0xe0`, 24-byte entries), `n_pending` 320 (`0x140`).
  - `HoleList::deallocate` (`0x800009a4`): `first.next` 8, `bottom` 16, `top` 24; a hole's `size` 0, `next` 8.
- Against `-Zprint-type-sizes` (the kept `pts.txt`): `Transcript`, `Sponge`, `MerklePath`, `Table`, `Layout`, `ColumnClaim`, `Summary`, `keccak::Claim`, `BusBlock`, `Bytecode`, `BusLayout` all agree with the generated constants, which come from the other source (`rustc_dump_layout`).
- Crate tagging: the tag is the crate being compiled, and a bare name is that crate's own type (the guest prints the allocator's as `linked_list_allocator::Heap`, the allocator crate as `Heap`). Only target crates are printed (`core`, `compiler_builtins`, `alloc`, `linked_list_allocator`, `verifier`, `verifier_rv64`). A tagged or untagged key printed with two layouts dies when used. I found no way to mislabel a type short of R1-6.
- `layoutsF.txt` is `layouts.txt` plus the allocator's entries; every type 2.1 lists is there.

**`capture.py` against the Lean.**
- `KeccakH` `Pre`, post and `Out`: conjunct for conjunct the Lean (`BytecodeNew/Cut.lean` 387).
- `MemcpyGH` `Pre` (`ReadOk`, `DstOk`, apart) and the copy: exact; `Out` exact. `MemsetH` `Pre` (`InHeap`), post and `Out` (`blkW`): exact, with a stricter edge check.
- `ReadOk`, `DstOk`, `InHeap`, `inWindow` in `contracts/common.py` match their definitions; `BOT`, `TOP`, the static and the stack limit match the image.
- `AbiRegs`: `x8`, `x9`, `x18` to `x27` and `sp`, as the Lean.
- Stores are doubleword-exact: every store goes through `Cap.store`, and the emulator faults on a misaligned one, so `a & ~7` loses nothing.
- Shadow heap: each `allocate_first_fit` result and the hole list after it, the hole list after each `deallocate`, `used` at each entry, the hole list at the end, and the complement check, are compared with `llff.py`. They mean what they say.
- One capture run reproduced: `hint-rate4` honest, flip and truncate, contracts mode: `KeccakH 119 calls, Pre fails 0`, `MemcpyGH 20616, 0`, `MemsetGH 66026, 0`, `MemsetH 66026, Pre fails 65929`, 0 shadow or ABI errors. Census mode on the same three: 0 failures, the one `merkle` disagreement.

**The census claims.**
- `Transcript::merkle` returns a live `Vec`: confirmed three ways. The source ends `Ok(paths.iter().map(|path| &path.leaf[..]).collect())` with return type `Result<Vec<&'a [K]>, VerifierError>`. The census has 37 of 37 calls returning a block. My own probe (`wiB/merkle_probe.py`, independent of `held_by`) shows at each of the 3 calls of `hint-rate4` exactly one new block, at the address stored in the result's `Vec.ptr` (`*a0 + 8`), of size `alignSize(16 * cap)`, `len` equal to the query count, later freed inside `verify_stacked_opening`. `alloc` is right; `scoped` was wrong.
- `MemsetH` vacuous at 1,410,877 calls: real, not a checker artifact. The 12 failing sites are exactly the 12 that `MemsetGH`'s table labels `caller stack` (their counts sum to 1,410,877), with destinations such as `0xbffffb68`, above `env.alloc.top = 0x78000000`, so `InHeap` is false in Lean too. The 14 heap sites sum to 1,968 and include `Bytecode::new`'s two, so `newContractT_image`'s use is not vacuous.

**The ledger.**
- `status.md`: 137 rows, no duplicate, one per `cg.json` module plus `Start`; `instr` and `be` equal `cg.json`'s for all 136; `cg.json`'s counts equal `index.tsv`'s; no recursion, no missing callee.
- Every `waves.md` table function has a row; the 20 rows not in the tables are `Start` and the 19 `P1`. Track and wave agree. The heap column differs only at `merkle` (deliberate, noted) and by dropping the "(regrows ...)" qualifiers, which `WFcommon.md` 10's four values require.
- The `P1` theorem names exist as declared, the five commits exist, and `newContractT_image`'s open hypotheses are the three the row lists.
- `inventory.md`'s 143 lifted and 137 reached agree. `sites2.py keccakHash GenF` gives the two sites the defence quotes.
- `frontier_now.py`'s faithful mode does what its header says (apart from R1-4's count).

# Round 2

- Reviewed `cd4563331..ade1f7dcf` for the tooling files (fix commits `cbf497501`, `a34ce6ebc`, `46b97a5e5`), and the defence's "Amendments, round 1". The worktree was not edited; `git status` is clean.
- Reruns are in `wiB/tree2/` (a `git archive` copy of the head), logs `wiB/r2-*.log`, probe `wiB/r2_probe.py`. Nothing of mine is left running. Two `capture.py` processes with `--seed 712` are running on the host from another track's directory; they are not mine and I left them alone.

## Verdict

**Clean: no major finding remains. The tool is fit to vet the waves' contracts**, for what a capture run can show: `Pre` holds at every observed call, and on those states the post, the frame, the heap post, the ABI, the convention, the windows and the stop hold. It still says nothing about states the fixtures do not reach (a buffer at a window edge, an abort under no `Room`, most `Err` paths); the amendment says so, and those need `fuzz.py`'s random-state mode. Four small nits are new (R2-1 to R2-4); none blocks.

## Dispositions

| finding | status | check |
| --- | --- | --- |
| R1-1 stop never checked | **resolved** | see "Stop" below |
| R1-2 frame wider than `StackW` | **resolved** | see "Frame" below |
| R1-3 windows, convention | **resolved** (boundary states out of scope, stated) | see "Windows" below |
| R1-4 frontier count | **resolved** | `frontier_now.py` prints 32 / 2508; the amendment corrects the figure |
| R1-5 `waves.md` merkle, `ret a1` label | **resolved** | `waves.md` lines 80 and 135 say `alloc`; census 901 labels the block `*a0+8` and has 0 disagreements |
| R1-6 `pts()` per crate | **resolved** | `cur` and `off` are keyed by crate tag; `--check` and `--legacy --check` both rc 0 in my copy |
| R1-7 exit status | **resolved** | every control I reran exits 1, the positive run exits 0; `MemsetH`'s expected `Pre` failures are outside the total |
| R1-8 negative controls | **resolved** but for the cut predicate (stated) | see "Controls" below |
| R1-9 `MemsetGH`, `EMulC` not in Lean | **acknowledged, open by design** | T1 and F1 must transcribe and rerun |
| R1-10 `cg.json` order | **resolved** | two runs with different `PYTHONHASHSEED` are byte-equal to each other and to the committed file |
| R1-11 hard-coded image facts | **resolved** | entries come from `index.tsv`, `ALLOCATOR` from the ELF (refuses to run on a mismatch), code bounds from the ELF; `frontier_now.py` reads `_start` from the lift |

## The four points to check hardest

**Stop: a halting call is really checked against its stop predicate.**
- `run_one` now calls `stop_inflight` on `Halt` and on `Fault`. For each contract call in flight: a fault fails it; a halt under `stops = False` fails it; otherwise `con.stop(c, x, mem)` is evaluated on the final registers.
- `Room` in `contracts/common.py` is `τ + P + 16 ≤ top`, the Lean's (`Heap/Frame.lean` 282).
- My probe on the truncated input, three contracts on `Main` at once:
  - `MainStopC` (the real one): 1 call in flight, 0 failures.
  - the same with `Fail` forced false: fails with `stops with Room at P 1476394992 and no Model failure`.
  - the same demanding `a0 = 1`: fails with `not a0 = 1`.
  So the predicate is evaluated and discriminates on both conjuncts; the positive control in log 902 is not passing by default.
- Control 911 rerun: rc 1, `halts (a0 = 2) under a contract with no stop`.

**Frame: shape `none` checks exactly `StackW`.**
- `may_write` is now `STACKLIM <= a < f.sp`, else `Out`, for shape `none`; the allocator static and the heap cases apply only to heap shapes.
- Direct probe, `MemsetGH` (shape `none`): heap hole False, allocator static False, block allocated during the call False, block live at entry False, caller stack outside `Out` False, below the stack limit False, own stack True, `Out` True.
- Same probe, `CloneEC` (shape `alloc`): hole True, static True, new block True, entry block False. `HeapW` is kept where it belongs.

**Windows: loads as well as stores.**
- `emu_fast.py` has the same `inWindow` test on the load path and the store path, on by default in `Cap`.
- The committed control (913) only covers a store, as the amendment says. I tested loads: moving the first `memcpy`'s source to the heap's last doubleword gives `load outside the windows 78000000`, and to `0x80000000` gives `load outside the windows 80000000`. A load from code faults, as the statement requires.
- All 12 honest fixtures ran under the windows check with no fault (logs 919, 920).

**Controls: each fails for the stated reason.** I reran 911 to 917; every count matches the committed log and every one exits 1.

| control | fails by | reason is the stated one |
| --- | --- | --- |
| 911 stop | `halts (a0 = 2) under a contract with no stop` | yes |
| 912 frame-inject | `frame ... writes 77fffff8 a0002030` | yes: the hole and the static, both now outside `StackW` |
| 913 window-store | `fault: store outside the windows 78000000` | yes; the moved call also fails `DstOk`, correctly |
| 914 conv-need | `convention ... need 268436608` | yes |
| 915 abi-clobber | `ABI registers not restored` | yes |
| 916 shadow-skew | `allocate 1608/8: image ...+1600, llff ...1608`, then `used` and hole-list errors | yes |
| 917 ret-sp | `returns with sp ..., entry sp ...` | yes |
| 918 clone as `none` | `allocator reached`, and frame writes into the new block | yes (not rerun) |
| 919, 920 `D`, `P` low | `drift above D`; `peak 112 above P 104` | yes (not rerun; 7 of 24 calls, the ones that allocate at `τ`) |
| 921 model-perturb | Lean prints first limb plus one, 68 of 68 differ | yes (not rerun) |
| 922 emul-swap | `product differs`, 68 of 68 | yes (not rerun) |

## New nits

- **R2-1 The fixed tool has not rerun the full fixture set for the four contracts.** Logs 901 to 903 cover `hint-rate4` only (3 runs); the 72-run logs 701 to 703 predate the fixes. The tighter frame, the convention check and the windows are therefore confirmed for `keccak_hash`, `memcpy` and `memset` on one fixture (the windows on all 12 honest ones, through 919 and 920). One 72-run pass of `keccak,memcpy,memset` with the fixed tool would close this before the freeze.
- **R2-2 `frame-inject` keys on the first contract of the function.** It injects only when `f.cons[0]`'s `Pre` holds. For `memset` that is `MemsetH`, so the 872 caller-stack calls get no injection: log 912 shows `MemsetGH` 19 failures of 891. The control is still valid (3030 of 3030 for `MemcpyGH`), but it does not exercise `MemsetGH`'s stack case. Key on any contract whose `Pre` holds.
- **R2-3 The cut predicate still has no negative control** (the amendment says so).
- **R2-4 The default `stop` of a `stops = True` contract is plain `a0 = 2`.** An author who forgets to override it gets a check weaker than the exact-stop shape. Consider making `stop` abstract when `stops` is true.

## Nothing new broken

- Positive run on `hint-rate4` flip and truncate with `keccak,memcpy,memset,main-stop`: rc 0, 6488 calls, 0 failures, 0 convention failures, no fault.
- `emu_fast.py`'s windows are off by default, so `bytecode_new.py` and `fuzz.py` behave as before.
- `bad_return` produced no false positive on the positive runs or on census 901 (0 errors).
- `type-layouts.sh --legacy --check` still reproduces the legacy file exactly after the `pts()` change.
