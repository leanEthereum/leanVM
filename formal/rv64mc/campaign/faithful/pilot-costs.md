# Pilot P0: what each proved region cost

Pilot P0 (`campaign/briefs/taskP0.md`) proved the heap framework's hardest pieces on the faithful image and measured them. This file is the planning data for phase P. Every figure is measured unless marked as an estimate.

## How it was measured

- **Wall clock** is the harness's duration of each agent run, which is real time. Three agents first reported per-part minutes that were 5 to 7 times too high: they estimated instead of measuring. Their figures are replaced here by the harness's. Per-part times inside a run come from `date +%s` where the agent recorded them.
- **Lines** are `wc -l` of the committed modules, docstrings, definitions and helpers included.
- **Check time** is `lake env lean` or `lake build` of one module on this host (48 cores). **Peak memory** is `/usr/bin/time -v` of one `lake env lean`; about 3.2 GB of it is the imports.
- **Heartbeats** were measured per declaration with `#count_heartbeats in` under `set_option Elab.async false`. Every raise is about 1.5 times the use.
- **Instructions** and **back-edges** are the template's, counted over the region proved. A **natural loop** is a strongly connected region; `verify_stacked_opening`'s 29 back-edges form 9 of them.
- **Allocator call sites** are calls to `allocate_first_fit`, `deallocate`, `__rust_alloc`, `finish_grow`, a `grow_one` or `do_reserve_and_handle`. Most are inlined `GlobalAlloc::alloc`/`dealloc`, with the `used` update in the caller's code.

## Per region

| region | deliverable | instr. | back-edges (loops) | calls (allocator) | proof lines | agent wall | heaviest declaration | check | peak |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| framework in `Core`'s shape (`CoreH`, `Heap/Ghost`) | 0 | | | | 779 | about 45 min (lead) | | 2 to 3 s a module | 3.2 GB |
| `allocate_first_fit`, total, at the image | 1 | 79 | 4 (1) | 0 | about 1,060 | about 50 min | `splitT` 185k (limit 280k) | at most 7.9 s | 3.6 GB |
| `deallocate`: counterexample to the first contract | 1 | | | | 161 | about 15 min | | 1.9 s | 3.4 GB |
| `deallocate`: merge loop and no-hole case | 1 | about 60 (est.) | 1 (1) | 0 | about 740 | about 25 min | `emptyT` 173k (limit 260k) | at most 7.8 s | 3.4 GB |
| allocator contracts as `Prop`s, and their summaries | 2 | | | | about 550 | 15 min | | 2.5 s | 3.2 GB |
| `block_members` trace, composition, classes (model) | 3 | | | | about 2,040 | 31 min | default | 13 s for all | 2.95 GB |
| `Bytecode::new`: one `counting_sort` pass and the eight passes | 4 | about 104 | 5 (4) | 7 (5) | 2,389 (231 copied) | 62 min | `copy_ok` 235k (limit 360k) | at most 12 s | 3.8 GB |
| `Bytecode::new`: the `Filter` collect, and the sorted pairs' free | 4 | about 82 | 3 (2) | 3 (3) | 992 | 37 min | `loop_ok` 98k | at most 11 s | 3.9 GB |
| `main`'s decoding: statement and stop link | 5 | | | | 405 | 9 min | | 2.8 s | 3.2 GB |
| `drop_glue::<Vec<Vec<Form>>>`, total, at the image | 6 | 122 | 6 (3, nested) | 4 (4) | 1,619 | 59 min | `total` 227k (limit 350k) | at most 11 s | 3.8 GB |
| `ring_switch`: entry, `Err` return, first allocation, first challenge step | 7a | 99 | 0 | 5 (2) | about 900 | about 58 min (15 of them learning) | `entry` 375k (limit 560k) | 5 to 17 s a part | 3.9 GB |
| `ring_switch`: 116-instruction chunk of the squaring kernel | 7a | 116 | 0 | 0 | 72 | about 6 min | 63.7k | 4.7 s | 3.4 GB |
| `verify_stacked_opening`: drop region | 7b | 161 | 6 (1) | 12 (12) | 1,026 | 59 min (15 of them mapping) | all under 40k | at most 9.5 s | 3.5 GB |
| `verify_stacked_opening`: `evaluate_basis` loop | 7b | 30 | 1 (1) | 2 (0) | 380 | 9 min | 37.5k | 4.6 s | 3.5 GB |

Not reached in deliverable 4: `group_by_word`'s grouping loop (labels 508 to 561: three calls, a members representation with halfword stores, `AllocAt` under a permuted live set; estimated at 60 to 90 agent-minutes), `block_members`' region and the loop over blocks. The deallocate parts of deliverable 1 and the switch of every user to the corrected `DeallocSpecTC` took a further 15 minutes of fix-up work.

## What drives the cost

1. **Allocator call sites, not instructions.** A part with an inlined allocation or free cost 3 to 4 times a loop part of the same size the first time, almost all of it outside the executor: the case split on the model's result, `memNat`/`getMem` bridges, write-set inclusion, and keeping `AllocAt` across the callee's frame. Once the step lemmas existed (`alloc_step`, `dealloc_step`, `allocAt_keep`), a site cost 6 to 8 min and, with a macro (`drop_part`), 7 lines.
2. **Loops are cheap where a functional model and a legacy invariant exist.** `Bytecode::new`'s count, prefix-sum and placement loops reused the legacy `CountingSortW` invariants and took 2 to 3 min each. A heap loop with a ghost list of blocks (`verify_stacked_opening`'s claims drop) cost about 330 lines; a compute loop with abstract callees about 115.
3. **Executor run length.** One run's cost grows much faster than its length: 116 instructions in 4 s, about 510 in 118 s, about 625 in 535 s (`ring_switch`'s kernel, stepping alone). Cut parts at 100 to 150 instructions. With that, a 2,000-instruction function is not special: tier A holds (S0's review, M3).
4. **Frame-slot invariants across cuts** are the remaining human work in long straight code: naming which stack slots hold live pointers.
5. **Heartbeats.** The pilot raises `maxHeartbeats` for eight declarations; five of them exceed the 200k default. Measured again in P1 (`#count_heartbeats`, `Elab.async false`, after the shared-module re-pointing), each with its raise: `entry` 376k (560k), `err` 267k (400k, lowered from 480k), `alloc0` 261k (400k), `copy_ok` 235k (360k), `total` (`drop_glue`) 228k (350k), `splitT` 185k (280k), `head_ok` 161k (240k); `emptyT` (`Alloc/Deallocate/Empty.lean`, 260k, P0's figure 173k) was not re-measured, its module being track B's. Every raise now carries its measured figure and reason beside it. All other declarations are under the default.

## Projection to phase P

The image: 136 templates reachable from `main`, 44,997 instructions (137 and 45,007 with `_start`, a 10-instruction template, as `inventory.md` and the scope document count them; measured again in P1 with `python3 -I campaign/scripts/callgraph.py . OUT.json GenF`: `reachable 136 of 143 instrs 44997`), 587 back-edges, 1,499 call sites of which 598 are allocator calls (`campaign/scripts/callgraph.py`, a scan of the templates). At `verify_stacked_opening`'s ratio, 587 back-edges are about 180 natural loops.

**Uniform rate (upper bound).** The pilot proved about 850 machine instructions in about 9,900 lines and about 6.2 agent-hours of machine-proof work (allocate and deallocate 78 min, `Bytecode::new` 102, `drop_glue` 59, `ring_switch` 64, `verify_stacked_opening` 68): 11.6 lines and 26 s of agent time an instruction. Scaled to 44,997 instructions: about 520,000 lines and 330 agent-hours. This overstates phase P, because the pilot chose the most heap-dense pieces: 24 allocator sites in 850 instructions, against 598 in 44,997 for the image (2.8% against 1.3%).

**Composed estimate.**

| component | rate | count | lines |
| --- | --- | --- | --- |
| straight code, parts of 100 to 150 instructions | 0.6 (with a macro) to 4 (first instance) lines an instruction; 1.5 assumed | 44,997 | about 67,000 |
| allocator call sites | 7 (macro) to 230 (first instance) lines; 100 assumed | 598 | about 60,000 |
| natural loops | 115 (compute) to 330 (heap) lines; 220 assumed | about 180 | about 40,000 |
| shared heap lemmas, contracts, representations | measured for this pilot: about 3,000 | once, then per type | 10,000 (est.) |
| **safety and heap posts** | | | **about 177,000** |

At the pilot's 27 lines an agent-minute, 177,000 lines are about 110 agent-hours. The pilot's proofs state safety, the heap post and values only where the next part needs them. Functional posts against the Model (completeness-shaped, as the wave 8 conventions ask) are extra; where a legacy functional invariant exists (counting sort) they were cheap, elsewhere the legacy campaign's experience is that they double the work. Estimate: **150 to 250 agent-hours, 4 to 6 agents in parallel, 30 to 60 hours of wall time**. Check cost is small: every module of the pilot checks in at most 17 s at at most 3.9 GB, so a full build of phase P's proofs is a fraction of today's `lake build Rv64mc`.

**Per instruction and per back-edge**, for the planning tables: about 2.2 agent-minutes per 100 straight instructions, 6 to 8 agent-minutes per allocator site, 10 to 35 agent-minutes per natural loop (about 3 to 11 per back-edge), once the shared lemmas of "Before phase P" exist. The first instance of each kind cost 3 to 5 times that.

## Before phase P (what the pilot shows is worth doing first)

1. One shared module for the inlined allocator steps: `alloc_step`, `dealloc_step`, `allocAt_keep`, `allocAt_keep'`, `holesAt_congr`, `GhostOk.used_lt`, `AllocMem`. Four agents wrote or copied them independently.
2. Executor support for the new framework, in `Tactic/` (one full rebuild): windows from `WindowsH` and the allocator's fields, `noCodeAt` from `WindowsH`, callee `WindowsH`, `HoldsTH.post` split as `HoldsT.post` is, `FrameW` and `EnvH.Static` walkers in place of `rv_frameW`/`rv_staticH` (whose `assumption` hits whnf timeouts on long store chains).
3. A contract shape whose `Pre` can name `live`/`own` (`ContractH`'s cannot: every agent wrote `∀ live own τ, HoldsTH …` by hand), and a standard shape for a callee that allocates, frees what it allocates and may abort (`live ⊆ live'`).
4. Sealed callee posts with `some`/`none` reading lemmas (`AffPost` is a `match` that each continuation splits).

## Batch P1: `Bytecode::new` closed end to end (measured)

Batch P1 (`campaign/briefs/taskP1.md`) closed one large function, `Bytecode::new` (951 instructions, 25 back-edges, 49 call sites of which 22 are allocator calls), from its entry to `newContract_image`: exact two-sided result (`newRust`), exact heap (`newFullT`), no abort under `Room`, every allocator contract proved. The figures below replace the projection above, which review P0 (R1-3) judged too low.

### How it was measured

As above: agent wall time is the harness's duration of each agent run; lines are `wc -l` of the committed modules; check times are `lake env lean` of one module (48 cores, 3.2 GB of it the imports); heartbeats `#count_heartbeats` under `Elab.async false`, except `FinishGrow`, `DoReserve`, `GrowOne` (bisected on `maxHeartbeats`: importing `CountHeartbeats` made them run over 15 minutes). One agent (P-B) ran three forks in parallel whose durations the harness did not report: their time is an estimate, marked as such.

### Per package of `Bytecode::new`

| package | regions (labels) | instr. | classes | lines | agent wall | heaviest declaration | slowest check |
| --- | --- | --- | --- | --- | --- | --- | --- |
| map and contract fuzz (C0) | all | 951 | | (Python, 938) | 35 min | | |
| interface and model side (C-M) | | | `Cut`, `NewT`, `NewTSpec` | 668 + 359 + 1,013 | 41 min | under 200k | 3.5 s |
| P-A front, outer loop, theorem | R0 to R7, R17 to R20 | 490 (133 dead stubs) | validation loop (149 instructions a pass), 6 allocator and callee sites, straight code | 2,095 | 137 min | `iv_ok` 2.47M (raise 3.7M); after W0 `iv_pre` 306k | 129 s, 8.6 GB; after W0 18 s, 4.6 GB |
| P-B `group_by_word` | R8 to R11 | 186 new or re-proved, plus the pilot's 104-instruction sort reused | collect loop, idle passes, grouping loop with 4 allocator sites (a header inside a heap buffer) | 4,953 | 147 min, plus three forks (est. 1 to 3 h) | `grep_ok` 2.80M, `gnewA_ok` 2.53M; after W0 `grep_exit` 233k | 120 s, 3.9 GB; after W0 `GPush` 45 s, `GNew` 9 s |
| P-C `block_members`' second half | R12 to R16 | 211 | six loops (two with real invariants), 10 allocator sites | 3,192 | 114 min | `map_step` 565k (raise 850k) | 28 s, 4.3 GB |
| composition and image theorem (C-Z) | | | `Block`, `Total` | 59 + 140 | 11 min | 7k | 3.3 s |
| the pilot's sort passes, reused | R9 | 104 | | about 2,090 | (pilot: about 60 min) | `copy_ok` 235k | 12 s |

**Totals for `Bytecode::new`:** about 14,570 lines (12,480 new in P1, 2,090 reused from the pilot) for 951 instructions: **15.3 lines an instruction**, against the previous campaign's 24.5 (`Rv64mc/Proof`: 511,678 lines for 20,888 instructions) and the pilot's composed 3.9. Agent time: 485 measured minutes in P1, plus P-B's forks (est. 60 to 180) and the pilot's 60 minutes on the reused sort: **about 10 to 12 agent-hours, 38 to 46 s an instruction** (the pilot's uniform rate was 26). Throughput: 19 to 24 lines an agent-minute, depending on the forks' estimate (the pilot's 27). Agent times are the harness's durations (P-A's 137 minutes; the lead's own log rounds it to 131).

### Per region class (from the packages' measurements)

| class | examples | lines an instruction, or a site / loop |
| --- | --- | --- |
| straight code with computed values | prologue and validation setup (87 instr., 185 lines), `Err`/epilogue/`Ok` (33, 155) | 2 to 5 lines an instruction |
| straight code with heap bookkeeping | outer loop head and push (24, 367) | about 15 lines an instruction |
| allocator call sites (inlined `allocate_first_fit`/`deallocate` with the `used` store, `__rust_alloc`, `grow_one`) | IV (6 calls, 552 lines), `order` (199), drops (178, 321), `vec![position]` (332), the two `grow_one` sites (719) | 90 to 360 lines a site (median about 150), even with the shared `alloc_site`/`dealloc_site` |
| loops with real invariants | validation (209 + 94), collect (963), count/prefix/place (816 for three), map (241) | 200 to 950 lines a loop (median about 300) |
| per-function interface, model side, composition | `Cut`, `NewT`, `NewTSpec`, `Whole`, `Block`, `Total` | about 2,600 lines for this function (2.7 an instruction) |

The allocator rate is far above the pilot's "7 lines with a macro": an exact contract (the model step's value, not a summary) makes each site carry the trace step, the exact live set and the stop's model `none`, and the summary call lemmas (`rustAlloc_call`) hide the value an exact proof needs. Loops cost most where the invariant is a functional prefix of the Model (collect: `pairsOf`, the trace prefix, `cap = memCap`).

### Other measured costs

- **The allocator** (Track B): `deallocate` 721 lines, 40 min (once the kernel's deep recursion was diagnosed); `__rust_alloc`, `finish_grow`, eight `grow_one` (one proof), `do_reserve`, `handle_error`: 2,129 lines, 148 min. `finish_grow` (97 instructions) needed 2.8M to 3.0M heartbeats and checked in 115 s at 8.9 GB; after batch W0, 226k and 17 s at 4.4 GB.
- **Infrastructure** (Track A): 1,678 lines added, 504 removed, 36 min.
- **Review**: round 1 of tracks A and B: 8 min, clean (nine nits; their fix, 3 min for two small proofs and an agent, a few minutes for comments). Round 1 of track C: 10 min, one important finding (the defence did not cover the final commit) and eight nits; the fix round 10 min of agent time and one rebuild of the `BytecodeNew` cone (about 2 minutes). So review and fixes added about 5% to the batch's agent time; earlier waves' fix rounds were larger.
- **Build**: a full rebuild of `Rv64mcFaithful` after a `CoreH` edit: 141 s wall, the heaviest modules about 2 minutes and at most 9 GB. Every executor run of 100 to 150 instructions stays under 30 s; the four declarations over 2M heartbeats are executor runs with several calls and up to 28 continuations, the signal to cut smaller.
- **After batch W0** (the four cut, measured with `#count_heartbeats` under `Elab.async false`, `FinishGrow.total`'s before bisected): the cost was mostly not the executor runs. `gnewA_ok` and `grep_ok` spent it unfolding or re-elaborating `sortedPairs (blk ws ib)` (facts naming it in the run's context, `(sortedPairs ..)[t]` in statements); `FinishGrow.total` spent it on glue run under `all_goals` over about 27 goals and on `alloc_site` rebuilt per branch. Cures: clear such facts before a run and read them back after, state the list or the element as a variable with its equation, cut where per-branch work happens once.

  | declaration | before | after (parts) | file check before, after |
  | --- | --- | --- | --- |
  | `iv_ok` | 2.47M | `iv_pre` 306k, `iv_free` 177k, `iv_outer` 94k | 119 s, 8.7 GB; 18 s, 4.6 GB |
  | `gnewA_ok` | 2.53M | `gnew_call` 47k, `gnew_post` 40k, `gnew_tail` 37k | 111 s, 3.9 GB; 9 s, 3.9 GB |
  | `grep_ok` | 2.81M | `grep_ok` 130k, `grep_exit` 233k | 121 s, 3.9 GB; 45 s, 3.9 GB |
  | `FinishGrow.total` | 2.8M to 3.0M | `total` 226k, `fgc_tail` 153k, `fgc_realloc` 105k | 115 s, 8.9 GB; 17 s, 4.4 GB |

  No declaration of `Rv64mcFaithful` now measures over about 1.1M: the largest are `Front/Valid`'s `body_ok` (1069k, raise 1.6M), `gpush_ok` (984k, raise 1.5M), `GGrow`'s grow step (791k) and `DoReserve.total` (600k to 800k, bisected). A full rebuild of `Rv64mcFaithful` after a `CoreH` edit (95 modules): 129 s wall, at most 5.1 GB a process. Slowest modules: `Front/Valid` 63 s (not a W0 target), `Group/GPush` 48 s, `Group/GGrow` 41 s, `Alloc/DoReserve` 32 s, `Members/RunMap` 30 s; `Front/Iv` and `Alloc/FinishGrow` 20 s.

### Re-projection of the waves (answering review P0, R1-3)

R1-3's critique, point by point:

- **The previous campaign's rate.** `Bytecode::new` end to end came to 15.3 lines an instruction, 0.62 times the previous campaign's 24.5, with functional posts and exact stops included. The pilot's 3.9 was an artifact of safety-only parts.
- **Functional posts.** Measured here, not guessed: every region states its Model value. Straight code with computed values cost 2 to 5 lines an instruction; the expensive classes are allocator sites and functional loops, as above.
- **A function over 900 instructions composed from its parts.** Done: the cut invariants (`Cut.lean`, 668 lines) and the composition (`Whole`, `Block`, `Total`, about 540 lines) cost about 8% of the function's lines.
- **Review rounds and exact stops.** Exact stops are in the figures. Review: about 10 minutes a round for the reviewer and 5% of agent time with its fixes in this batch. When a review finds a wrong contract, as in earlier waves, a fix round costs more: 10 to 25% is a guess, not a measurement (`REVIEW.md` records the defects, not their cost).
- **`backT` and the allowance re-derivation.** `backT` is resolved (Track B1). The `verify_execution` allowance re-derivation (`heap-framework.md` 4.2) is not measured here and is not in the figures below.

**Bytecode::new is denser than the image.** It has 2.3% allocator sites (22 of 951) against the image's 1.3% (598 of 44,997), and 2.6% back-edges (25) against 1.3% (587). So the uniform rate overstates the image; the class rates give a lower figure.

| method | lines | agent-hours (at 21 lines a minute, the middle of the measured 19 to 24) |
| --- | --- | --- |
| uniform, `Bytecode::new`'s 15.3 lines an instruction | 690,000 | 550 |
| by class: straight code 44,997 × 3.5; 598 allocator sites × 150; about 350 natural loops × 300 (587 back-edges at `Bytecode::new`'s 15 loops in 25 back-edges; `verify_stacked_opening`'s ratio, 9 in 29, would give 180 and makes the method predict 21% under `Bytecode::new`'s own lines); per-function interface and model 2.7 an instruction | 157,000 + 90,000 + 105,000 + 121,000 = about 470,000 | 375 |
| previous campaign's rate, for comparison | 1,100,000 | 870 |

**Projection: 400 to 700 agent-hours** for phase P's proofs (the class estimate plus 5 to 25% for review and fix rounds at the low end, the uniform rate plus the same at the high end), at the top of the review's 300 to 700 and about three times the pilot's 150 to 250. It rests on one measured function of 951 instructions. With four to six agents in parallel and at most three heavy builds at once, 70 to 175 hours of wall time. The figures prove `Bytecode::new` from three callee hypotheses (`MemcpyGH`, `MemsetH`, `KeccakH`), each fuzzed, whose proofs belong to the waves' count. Unmeasured and outside this range: the `verify_execution` allowance re-derivation, and long field-arithmetic kernels (`ring_switch`'s 17 chunks) whose functional values may cost more than the straight code measured here.

## Batch A0: automation for allocator sites and loops (measured)

Batch A0 (`a0-defence.md`) built two tools, `Rv64mcFaithful/ProofF/Auto/Site.lean` (allocator site contracts) and `Rv64mcFaithful/ProofF/Auto/Loop.lean` (loop combinators), and re-proved real declarations of `Bytecode::new` with them, statements unchanged. Lines are the proof's (from `:= by` to its end, the statement excluded, because it is frozen); heartbeats are `#count_heartbeats` under `Elab.async false`. The "after" heartbeats are the review's (`review-a0.md`, R1-4: each declaration in a copy of its committed file, deterministic over two runs); the batch's own figures, old and new proof in one scratch file, were 10 to 19% lower.

### Allocator sites (`Auto/Site.lean`): pays off

| declaration | sites | proof lines before, after | heartbeats before, after |
| --- | --- | --- | --- |
| `Members.ord_run` | `__rust_alloc` | 28, 16 (-43%) | 20.4k, 8.7k (-57%) |
| `Members.drop_run` | inlined `deallocate` and `used -=`, then `__rust_alloc` | 106, 53 (-50%) | 122.2k, 29.2k (-76%) |
| `Members.starts_run` | inlined `allocate_first_fit` and `used +=`, then `memset` into the block | 107, 70 (-35%) | 78.2k, 50.2k (-36%) |
| total | 4 sites in 3 runs | 241, 139 (-42%) | 220.8k, 88.1k (-60%) |

- The runs also contain the code around the sites (bounds checks, the `d = 0` branch, `memset`'s frame); the saving on the site part alone is larger than the totals show. The old proofs also needed helpers (`rust_post`, 16 lines, kept for `RunSorted`); the new ones need none.
- Not measured, and not in the table: the statement side. A new part's continuation can name `AllocNew env g lv τ s al q g' M'` (one line) where `ord_run`'s `hk` lists seven separate facts (four lines), so new statements are shorter too.
- `GrowSpecT.site` is built and checked but no `grow_one` site was re-proved with it: its saving is unmeasured.
- The three runs have the `used` store first after each call. In 29 of the image's 176 inlined allocations and 1 of its 354 frees the code stores to the stack first (review R1-1); there the post needs one more line (`AllocAtS.under`, `AllocNew.under`).

### Loops (`Auto/Loop.lean`): does not pay off as hoped

| declaration | proof lines before, after | heartbeats before, after |
| --- | --- | --- |
| `Members.cnt2_ok` (count loop, committed) | 57, 52 (-9%) | 41.6k, 43.4k (+4%) |
| `Members.fill_ok` (fill loop, trial, not committed) | 29, 30 (+3%) | 11.4k, 10.9k (-5%) |

- With a frozen, `k`-indexed invariant, the re-proof pays a 2-line bridge into `loopUp`'s `j` and restates the functional part; the frame, static and code parts, which `rv_closeTH` now closes at the back edge, were only 3 to 10 lines of the old proofs.
- A fresh proof saves more than a re-proof: its invariant drops `∃ j, j + k + 1 = n`, the frame, the static data and the code map (about 3 lines of a 6 to 8 line definition, and the same in the exit predicate), and the bridge goes. Estimated 10 to 15% of a small loop, not measured.
- The cost of the loops P1 measured (200 to 950 lines) is their functional invariant and the address arithmetic (`toNat_add_ofNat`, the store lemmas of each representation), not the scaffolding. A combinator does not reach it.

### Re-projection of the two classes

- **Allocator sites:** about 560 sites left (598 in the image) at P1's median 150 lines; at -40% about 90, so about 33,600 lines fewer, about 27 agent-hours at 21 lines a minute, out of P1's 375-hour class estimate. Their heartbeats fall further (-60% over the three runs), which shortens builds of allocating parts.
- **Loops:** about 350 loops at 300 lines; at -5 to -15% about 5,000 to 16,000 lines fewer, 4 to 13 agent-hours. Within the estimate's noise.
- Together about 31 to 40 agent-hours (8 to 11% of the class estimate). The 2x target of `WFcommon` section 13 does not come from these two tools; it rests on the parallelism and the single proof-review round.
