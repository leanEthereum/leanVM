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
