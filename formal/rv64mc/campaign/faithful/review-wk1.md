# Review of wave K1 (track K, Keccak GKR), round 1

- **Reviewed:** `formal/rv64mc-faithful-wk1`, `aadb65608..c9d8827e2`, read from a `git archive` of `c9d8827e2` (the worktree was not edited; it has since moved to `formal/rv64mc-faithful-wk2`).
- **Verdict: not clean. One major finding (R1-1), no critical one.** The eight contracts are faithful, two-sided and exact, and every proof rechecks. What is wrong is the defence's claim that the callee copies are the owners' statements: `ESliceH` no longer is, and the proofs do not survive the owner's current statement unchanged.

## What was checked, and how

- **Proofs recheck.** All 46 changed `.lean` files were elaborated from the archived sources against the worktree's oleans (`lean` with the lakefile's options, read-only `LEAN_PATH`): 46 of 46 rc 0, the slowest 36 s. This includes every `#guard_msgs in #print axioms` pin (11 pins, all `[propext, Classical.choice, Quot.sound]`). No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by` in the wave's modules.
- **Disassembly.** `out/genF.elf` (sha256 `8174ecc2...`, equal to `imageF.sha256`) disassembled with `llvm-objdump`; the eight functions, `verify_layer` and `open` read against the contracts and the maps.
- **Callees.** `Callees.lean`'s six definitions compared textually with `Shared/Contracts/{Field,Multilinear}.lean` at `ed4b1d0c9`, at `formal/rv64mc-faithful-wf1` (`b9be43ce5`) and `wf2`, and with `Mem/Defs.lean` at `346e62c79` and `formal/rv64mc-faithful-wt1`.
- **The `ESliceH` change, tried.** An overlay with F's current `ESliceH` in `Callees.lean` and the 23 dependent modules recompiled in order (R1-1).
- **Heartbeats.** `#count_heartbeats in` under `Elab.async false` on scratch copies: `NextWeights.total` 916,052, `LinearTranspose.rstep` 933,164 (the defence: 916,167 and 933,288).
- **Fuzz.** The seven `contracts/k1_*.py` and the unit fuzzers read against the Lean statements; every cited log's last line and summary checked.

Scratch material is under `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wk1/` (`logs/summary.txt` the recheck, `exp/logs/` the overlay, `hb/` the heartbeat counts, `dis/` the listings). Nothing is left running.

## Findings

### R1-1 (major). `Callees.ESliceH` is not F's current statement, and K1's proofs do not survive the replacement

- **Where.** `Keccak/Callees.lean` (`ESliceH`), defence K0-1 ("Each `def` body equals the owner's character for character", "At the merge the lead replaces `Callees.X` by the owner's `X` and deletes the module; no proof changes").
- **Issue.** F changed `ESliceH` in `b9be43ce5` (review of F1): the length and `EListAtH` (over `EAtH`, `GenF.Layouts.E`) replace `SliceArgs EListAt`, and `ptr.toNat % 8 = 0` moved inside the nonempty case. K1's copy is the older form, with alignment asked of empty slices too. The comparison gives: `ClmulC`, `DotPost`, `DotStop`, `DotC`, `MemsetGH` the same as the owners' heads; `ESliceH` different at `wf1` and `wf2`.
- **Evidence.** With F's current `ESliceH` put into `Callees.lean`, 8 of the 14 modules that mention it fail: `SumLocal/Loop`, `SumLocal/Inner`, `SumLocal`, `LaneWeights/State`, `LaneWeights/PartA`, `LaneWeights` (and `PartB` behind them), `LinearTranspose/Common`, `LinearTranspose/Entry`. All three `ESliceH` users break (closure 3, closure 4, `linear_transpose`).
- **How bad.** Not a soundness problem and the contracts stay true: every failure I read is a destructuring of the old shape (`obtain ⟨⟨-, hE⟩, h8, hwin⟩ := hsl`, `hsl.1.1`, `he.keep`), and alignment is used only after the slice is known nonempty (`w_load`, `chunk_slice`, `slice_lo`, the `|ws| = 1600` path of `Entry`). But as merged, `SumLocal.total_image` takes a `DotC` that is not the type of F's theorem, and `LaneWeightsC`, `SumLocalC`, `LinearTransposeC` are stated over a second, stronger slice predicate.
- **Fix.** Either port the eight modules to F's `ESliceH` now (mechanical), or keep K's proofs and add a bridge (F's `DotC` implies `Callees.DotC`, since K's `Pre` is stronger) and say that K's contracts keep the stronger slice. The first is cleaner, since K2 will otherwise have to establish alignment for empty slices at every call. Correct the defence either way.
- **Also.** The defence cites `ed4b1d0c9` for all five F definitions, but `DotC` differs there (it became two-sided in `2768d7a34`). The copy matches `2768d7a34`, not the cited hash. The Python `eslice_ok` helpers follow the old form too.

### R1-2 (nit). `LinearTranspose.total_image`'s `hpb` is not needed

- **Where.** `LinearTransposeImage.lean`, `LinearTranspose/Fill.lean` (`outer`, `rv_symTH hp stop [94] with [hL] using [hpb]`).
- **Issue.** The `panic_bounds_check` at instruction 200 is unreachable under `LtData` (`64 * PI[lane] ≤ 1599`), and `outer` closes that branch by `exfalso`. `NextWeights` and `LaneWeights` close their unreachable panics by stopping at the panic's label, with no stub hypothesis (`stop [128, 268, 296, 338, 348]`). Only `haf` (`assert_failed`, reachable where `|ws| ≠ 1600`) is needed.
- **Fix.** Stop at the panic label in `outer` and drop `hpb`, or leave it and say so: T1 proves the stub for every `need`, so it closes at the merge regardless.

### R1-3 (nit). Copied helpers, against WFcommon 7

- `getMem_setMem_off` is copied in `LinearTranspose/Entry.lean` and again as `ZipNew.getMem_off_off`; the base already has it twice (`BytecodeNew/Front/Pro.lean`, `RingSwitch/Help.lean`). The defence mentions only the `ZipNew` one.
- `ofNat_le`, `ofNat_lt`, `ofNat_succ` (`LaneWeights/PartA`, `PartC`) are `BytecodeNew/Members/RunCount.lean`'s and `RunOrder.lean`'s; `toNat_ofNat_lt` (`Drop/DropGlueClaim.lean`) is `BytecodeNew/Front/Valid.lean`'s.
- Inside the wave: `StableAt live sp a n` is `HdrAtN live [] sp a n`; `LinearTranspose.SlotOk` restates `NwPre`'s slot conjunct; `shl4` and `len_lt` each exist twice with different statements.
- The flagged copies (`LaneWeights/Blocks.lean`, `DataWords`, `cnt_toNat`) are declared in the defence and are fine until the merge.

### R1-4 (nit). The same data word is assumed in two forms

`LaneWeights.total_image` takes `(0xa0000338#64, 0x3333333333333334#64) ∈ env.data` as a literal; `LinearTranspose.total_image` takes the same word as `LtData`'s third conjunct through `T.link`. The literal is right (the ELF holds `0x3333333333333334` at `0xa0000338`), but one named fact would do for both. Likewise `LaneWeights` and `NextWeights` write the needs `160`, `16`, `752`, `336` as literals where `SumLocal` and `LinearTranspose` use `GenF.Needs.*`; the values agree today.

### R1-5 (nit). Heartbeat margins

Both raises carry their reason beside them and are 1.5 times the measured use; both measurements reproduce. They meet the rule. `NextWeights.total` is three executor runs in one declaration at 92% of the 1M ceiling, and `rstep` is at 93%; a cut at label 40 (the defence's own suggestion) would restore margin cheaply. `rstep` does not depend on `ESliceH`, so R1-1's port will not move it.

### R1-6 (nit). Ledger and style

- The eight K1 rows of `status.md` have one cell too many (`| env || \`hash\` |`: 14 fields against the header's 13), so the commit lands in a twelfth column.
- Two Python lines exceed 120 characters: `wk1_small.py:79` (134) and `wk1_sumlocal.py:87` (125). No Lean line does; there are no dashes.

### R1-7 (nit, for K2 and K3). What the maps' corrections leave unsaid

The three corrections to `waves.md` 3.5 are right (below). Two points for the next briefs:

- **`0 < depth` does not come from the index.** `open`'s map says `verify_keccak` discharges `depth ≤ 24` from its earlier `[segments() - 1]`. That covers the upper bound only. `verify_layer`'s `step < depth` at the first call (`step = 0`) needs `0 < depth`, and at `depth = 0` `segments()` is 24, so nothing in `verify_keccak` gives it. Both bounds come from `walk`: `layout::keccak_shape` sets `depth: KECCAK_DEPTH` (12). `verify_keccak`'s `Pre` (K3) must carry `0 < depth ≤ 24` (or `depth = 12`), discharged by track E.
- **`linear_transpose`'s slot is `verify_layer`'s result.** The call at 1642 passes `a0 = result + 0x30`, and `LtPre.SlotOk` is stack-only. So `verify_layer`'s contract must put its result slot on the caller's stack, not `DstOk`'s heap case. True at `verify_keccak`.
- `|mu| = 16` is true at every site and sufficient; the code only needs `16 ≤ |mu|` (the checks at 39 and 84 to 228 are `len ≥ i + 1`). Either is fine.

### R1-8 (nit). Fuzz coverage

Every Python contract matches its Lean statement on `Pre`, the post's value, `Out`, `P`/`D` and the stop hook (`stop_fail` for `SumLocalC`, `stop_exact` with `Fail = False` for `NextWeightsC`, with `len ≠ 1600` for `LinearTransposeC`). The mutations do what they say and each is caught. Two limits:

- All capture mutations but `drops-own-short` perturb the reference value; none perturbs a `Pre`, a stop or `P`. `nw-bufs-none` is defined but has no run. The unit fuzzers do check "halt with room" and "returned where the model fails".
- `k1_sumlocal.py` takes `|ls|` from the `Iter`'s end word, which the Lean `MapAt` leaves unconstrained (the code never reads it). The Python is the narrower statement; harmless.

## The checklist, item by item

### 1. The eight contracts

| contract | faithful to the Rust and Model | two-sided, stop | panics and allocations in the disassembly | written pointers | heap clauses |
| --- | --- | --- | --- | --- | --- |
| `SegmentsC` | yes: the seven comparisons return 0, 1, 2, 3, 4, 6, 8, 12, 24 as `segments_cases` says, 0 above 24 | plain value, no stop | no call | none | none |
| `ZipNewC` | yes: `min(div_ceil, (end - ptr) >> 4)`, the three `Chunks` words loaded before any store | no stop; `chunk ≠ 0` excludes the only panic (`panic_const_div_by_zero`, reached only for a nonempty slice) | 1 call, unreachable | slot `DstOk 56` | none |
| `ClaimDropT`/`C` | yes: frees `16 cap` at offsets 0, `0x18`, `0x30`, each skipped at cap 0 | no stop; every freed block is in `own` | 3 `deallocate` | none through the header | `DropPost`: `live.diff bs`, none left; `P = D = 0` |
| `VecPairsDropT`/`C` | yes: each pair's two buffers over `len`, then `48 cap` | as above | 3 `deallocate` sites | none through the header | as above |
| `LaneWeightsC` | yes: `eq[lane] + beta (eq[s4] + beta eq[s3])` | no stop; `25 ≤ |eqLane|` excludes all three `panic_bounds_check` sites (closed without a stub) | 6 `clmul`, `memcpy`, 3 unreachable | slot `DstOk 400` | none |
| `SumLocalC` | yes: `atLocalRust`, `dot(&eq_z, lane)` in that order | `∃ v`, stop `a0 = 2 ∧ atLocalRust = none` | `dot`, 3 `clmul`; no store outside the frame | none | none |
| `NextWeightsC` | yes: `products`, tied to `nextWeightsRust` by `products_eq` | no Model failure; `HeapStop` at `nwP` | `capacity_overflow` and 2 `panic_bounds_check` unreachable under `e ≤ 1600`, `64 ≤ |zs|` (lane check is `j = max(s, 1600)`); 1 `allocate_first_fit`, `halt` | slot on the caller's stack; the iterator only loaded | `live' = bs ++ live`, fresh; `nwP_le` |
| `LinearTransposeC` | yes: `linearTransposeRust` | `∃ v`, `ContractXTH` with `Fail` the Model's `none` | 2 `memset`, 1 `allocate_first_fit`, `assert_failed`, `panic_bounds_check` (unreachable), `halt` | slot on the caller's stack | `live' = bs ++ live`, fresh; `ltP_eq : ltP = 25600` |

`Pre` held at every dynamic call in the capture runs (0 `Pre` failures over 72 runs each), and I confirmed the `verify_layer` sites against the listing: 1345, 1350, 1602, 1612, 1642 pass what the contracts expect, and `ZipNewPost`'s seven words are `MapAt`'s.

### 2. The image theorems

- Hypotheses are only what the brief allows: none (`Segments`, `ZipNew`); `hae` (the drops); `ClmulC`, `MemcpyGH`, one data word (`LaneWeights`); `DotC`, `ClmulC` (`SumLocal`); `hae`, `ClmulC` (`NextWeights`); `hae`, `LtData`, `MemsetGH`, two `AbortsH` (`LinearTranspose`; one is unneeded, R1-2).
- T1's `MemsetGH`, `assertFailedUsizeUsize_image` and `panicBoundsCheck_image` have exactly the types assumed, for every `need`. `DataWords` is T1's verbatim.
- The copies are not all current: R1-1.
- Axiom pins pass on all eleven theorems.

### 3. The maps

- **`instance_weights` is inlined in `verify_layer`, not `open`.** Confirmed: the `[ONE; 24]` fill and the powers loop are at 575 to 683 of `verify_layer`; the image has no `instance_weights` symbol; `open` has 14 calls, `verify_layer` 66.
- **Inlined `segments()` differs above 24.** Confirmed. `verify_layer` 317 to 341 returns 1 for every `depth > 12`; `open` 21 to 40 returns `slot_bits = 5` there. The Model gives 0 (and `slotBits` 0) above 24. At `depth = 30`, `step = 10` the binary adds an `iota` term (index 19 passes the bound at 428) where the Model's `take 0` adds none, so `depth ≤ 24` is needed for the post, not only for safety.
- **Where `depth ≤ 24` comes from.** `walk`'s `keccak_shape` gives `depth = 12`; `verify_keccak_batch`, which takes `depth` from its caller, is not on `main`'s path. See R1-7 for `0 < depth`.
- **`|mu| = 16`.** Confirmed (R1-7).

### 4 to 6

Fuzz: R1-8. Heartbeats: R1-5. Hygiene: R1-3, R1-6.

## Disposition asked of the worker

Fix or rebut R1-1 before the merge, and amend K0-1. The nits can go in the close-out pass; R1-7 belongs in K2's and K3's briefs.
