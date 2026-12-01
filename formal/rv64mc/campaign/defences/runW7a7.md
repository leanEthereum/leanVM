# Defence: wave 7, track T1, batch 7 (worker W7a7): `verify::layout::build_layout` (45)

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-total-t1-7`. Base: `ec1e78c52`.

## Plan (written before the proof)

Template `Gen/Tmpl/Verifier/Layout/BuildLayout.lean`, label numbers below (pc = 2 * label + 1). Frame `0x220 = 544` bytes, `top = sp + 544`; thirteen saved words (`ra`, `s0` to `s11`) at `top - 8 .. top - 104`. Arguments: `a0 = sret` (the 192-byte `Result<Layout, VerifierError>`, saved at `sp + 0x28`), `a1` the borrowed `Bytecode` (its length read at `+0x18`, saved at `sp + 8`, stored in the `Layout` at `+0x90`), `a2 = log_memory` (`sp + 0x30`, `Layout + 0x98`), `(a3, a4)` the announced rows.

| part | labels | calls | what |
| --- | --- | --- | --- |
| entry | 0 to 48 | none | prologue; the bytecode's length a power of two (`ctz` by the de Bruijn tables, `d_c8`, `d_c64`: InData, as `MerkleT.tables`); `log_memory - 1 <= 29`; the rows loop (42 to 46, `Total.loop`, every row `<= 2^30`); errors (`Err(1)`, `Err(15)`) stored at `sret` (83 to 86) and the shared return (87 to 101) |
| heights head | 48 to 144 | `alloc`, `handle_error`, `Vec<usize>::reserve` | the minimum-heights table at `sp + 0xf8`; `Vec<usize>::with_capacity(min(rows, 6))` at `sp + 0x148`, `reserve` |
| heights loop | 144 to 179 | none | `Total.loop`: each `log2_ceil(row)` maxed with the minimum stored at the heights buffer's next slot |
| tables | 179 to 212 | `tables` | `tables()` into `sp + 0x40`; `push`, `pull`, `count` empty at `sp + 0x58`, `0x70`, `0x88`; `n = min(6, heights, rows)` |
| outer loop | 212 to 272 | `extend_trusted` x2, `count_columns`, `Vec<BusBlock>::reserve` | per table `k < n`: `push`, `pull` extended from the table's `Flushes`, `count` reserved for the table's count columns |
| inner loop | 272 to 272 | `alloc`, `col`, `clone`, `drop(Vec<Form>)` | per count column: a `BusBlock` (the clone of `col`'s one-`Form` vector, the height, the row, the tag) stored at `count`'s next slot |
| middle | 315 to 411 | `keccak_shape`, `column_kappas`, `stack`, `next`, `alloc` | the kappas, the stack, the shunt over the placements, the first `next`; `None` (empty placements, or the residual's error), else `alloc(96)` and the first placement |
| placements loop | 411 to 428 | `next`, `do_reserve_and_handle` | `Total.loop` over the shunt's cursor |
| tail | 428 to 502 | `drop` x4 (error), `memcpy` (ok) | the residual's error stored at `sret` and the four vectors dropped; or the `Layout` written at `sret` |

Contract (`BuildLayoutBaseT`): `PreT`: `sret` a caller's 192-byte frame object, 8-byte aligned; the bytecode's 32 bytes in a window, 8-byte aligned; the rows none or whole words in a window, aligned. `PostT`: unless the first word is `Err`'s niche `2^64 - 1`, `LayT` of the `Layout` at `sret`: the tables (`+0`) a vector of six 80-byte `Table`s, capacity six, each `TablesBaseT.TabT`; `push`, `pull`, `count` (`+24`, `+48`, `+72`) vectors of 48-byte `BusBlock`s, each one's coordinates `VecFormT`; placements (`+96`) `VecT 24`; heights (`+120`) `VecT 8` of length `min(rows, 6)`; the bytecode pointer (`+144`) and `log_memory` (`+152`) the arguments. `OutT`: `sret`'s 192 bytes. `Stop`: `AbortStop`.

## Findings against callee contracts (raised before the proof)

- F1, `extend_trusted` (176), `ExtendTrustedT.PostT`: it does not say where the old `BusBlock`s' coordinates point after the call (when `reserve` grows the buffer they are moved by its bytes, `after_reserve`, but `MInv` and the post drop it). 45 alternates `push` and `pull` per table; at `pull`'s call `k` its `OutT` (its buffer at entry) must miss `push`'s blocks' footprints, and those after `push`'s call `k` are known only for the new blocks (`FootIn [NEXT at entry, NEXT at exit)`). The notes' 45 entry (the order-of-calls argument) covers the buffers and the new footprints, not the old blocks' footprints after a move. Proposed second contract `ExtendTrustedKT` (`PostT` and the old blocks' three coordinate words the entry's, moved to the buffer at exit), from which 45 recovers `InFoot` of each old block (`InFoot.of_eq`, the `Form` headers kept by the frame).
- F2, `count_columns` (177), `CountColumnsPost`: it gives the slice's words wherever the static data hold, not that the slice is readable (`inWindow`); 45 loads each count column (label 272). Proposed second contract with a new environment fact: the `COUNT_COLUMNS` slices' words in the static data.

## Header

Base `ec1e78c52`. Commits (each builds): `c21d20b6c` `BuildLayoutT.Base`, `Entry`; `6d9b85e8a` `Frame`, `Heights`; the head commit adds the ledger, README and this defence's state. Function 45 is **not total** at the head: the parts below cover labels 0 to 179 (`tables`' call); nothing is instantiated (`Table/LayoutT7a7.lean` not created).

## D1. Contract (`BuildLayoutT.Base`)

- **What**: `PreT`: `StackObj sp sret 192`, `sret` 8-aligned; `InWin bytecode 32`, 8-aligned; rows `(a3, a4)` none or `InWin a3 (8 a4)`, 8-aligned. `PostT`: `m'.getMem sret ≠ 2^64 - 1 → LayT env m' sret a1 a2 (min a4 6)`. `LayT`: tables `VecT 80`, cap = len = 6, `∀ i < 6, TablesBaseT.TabT` at its buffer; `push`, `pull`, `count` `BlkV` (`VecT 48`, each block's coordinates `VecFormT`); placements `VecT 24`; heights `VecT 8` of length `min(rows, 6)`; `+0x90 = a1`, `+0x98 = a2`. `OutT`: `InRange sret 192`. `Stop`: `AbortStop`.
- **Which caller uses which conjunct**: the only caller is `walk` (42), template steps 73 to 79 (`sret = sp + 0x2c0`, `a1 = x19` its own `a1`, `a2 = x20`, `a3 = x9` the 48-byte block `alloc(0x30)` filled at steps 52 to 67, `a4 = 6`). After the call it copies the `Layout` to `sp + 0x200` (three words at steps 93 to 95, `memcpy` of `0xa8` bytes at 89) and reads: `+0x10`/`+0x08` (tables length, pointer: its `n_constraints` loop over the tags at steps 163 to 175, the tags `TabT`'s third conjunct; `table_sumcheck` at 284 with the tables and the heights `+0x80`/`+0x88`); `+0xa8` (stack log, steps 90 and 117; `walk` checks `log - 16 < 15` itself at 96); `+0x68`/`+0x70` (placements, steps 397, 600); `+0xb0`/`+0xb8` (Keccak shape, 534); `+0x98` (`log_memory`, 719); the whole `Layout` to `verify_bus_balance` (133), `extend_desugared` (657) and the drop glue (238). `verify_bus_balance` (48)'s `LayoutT` (branch `formal/rv64mc-total-t3b-3`, `BusBalT/Base.lean`) asks: the `Layout` in a window, aligned, owned (frame facts of 42); tables `VecT 80` and each table's padding `VecT 16` (`LayT`'s first conjunct with `TabT`'s first); `push`, `pull`, `count` `VecT 48` with `BlocksF` (`BlkV`: `VecFormT` unfolds to `VecT 24 ∧ FormsT`, `BlocksF`'s body); the bytecode at `+0x90` (`LayT`'s `+0x90 = a1`: 42 transports its own facts about its bytecode). Not given: the stack log's bound and the placements' values (`StackT.PostT` and `PlacementNextT.PostT` give neither), the Keccak shape's value.
- **Pre at the call site** (`sites2.py buildLayout`/the template above): `sret = sp + 0x2c0` is 42's frame (`StackObj` at 45's stack pointer, which is below), aligned; the bytecode is 42's `a1`, which 48's `LayoutT` already asks in a window and owned (32 bytes), so 42 has it; the rows are a fresh heap block of 48 bytes with `a4 = 6`. Not proved here (42 is not total).

## D2. Parts done

| part | module | pc | calls | lemma |
| --- | --- | --- | --- | --- |
| entry | (in `total`, not written) | 0 to 84/174 | none | `rv_autoT hp stop [84, 174]` with the `ctz` tables (`tables L`, `KeccakFT.table_range`, `byte_in`), checked in a scratch run: five goals, `ret_ok` for the three errors |
| rows loop | `Entry` | 84 | none | `rows_loop` (`Total.loop` over the rows left, `LR`), the error through `err_mem`, `ret_ok` |
| return | `Entry` | 174 | none | `ret_ok` (the thirteen reloads; `Mem.sv`) |
| prologue | `Entry` | | | `ent_ok` (`Mem` of the thirteen stores) |
| log check, stores | `Heights` | 96 to 142 | none | `hd_ok` (`PB`) |
| allocation | `Heights` | 142 to 218 | `alloc`, `handle_error` | `al_ok` (`PA`) |
| reserve | `Heights` | 218 to 288/358 | `Vec<usize>::reserve` | `rs_ok` through `ru_sealed` (`RuPre`/`RuPost`, `@[irreducible]`: the buffer has room, so the frame is kept) |
| heights loop | `Heights` | 288 to 358 | none | `hl_loop` (induction on `6 - j`; `LH` to `TS`); the executor stops at label 139 (a backward jump's target) and is resumed |

- Per-declaration heartbeats: the first cut (96 to 218 in one part) exceeded 200k with its closers (the executor alone used under 60k, measured with `maxHeartbeats 60000`); cut at label 71 (`hd_ok`/`al_ok`), every part now builds under the default. A cut must not separate a call from the `set x1` before it (the executor stops at the call otherwise): `al_ok` stops at label 109, not 110.
- Evidence: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.BuildLayoutT.Heights` -> `Built Rv64mc.Proof.Layout.BuildLayoutT.Heights (9.9s)`, `Build completed successfully (4839 jobs).` No `sorry`, no raised `maxHeartbeats`.

## D3. Plan for the rest (not done)

- **`tables` (358 to 424/630)**: `tables` through a sealed contract (`TablesBaseT.PreT` at `sp + 0x40`: frame facts); then the three empty vectors and `n = min(6, heights, rows) = min(rows, 6)`.
- **Outer loop invariant `OI k`** (label 212, pc 424): `Mem`, `FV`, the frame words (`[sp] = heights cap`, `[sp+0x10] = 6`, `[sp+0x18] = heights len`, `[sp+0x38] = B`, the tables header `(6, B, 6)` at `sp + 0x40`), the heights `BufT`; the tables as `TabT` in `MT` (memory at `tables`' return) with every footprint below `N_T = NEXT` there, and the current memory agreeing with `MT` below `N_T` (every later write is the frame, `sret`, or at or above `N_T`); `push`, `pull`, `count` each `VecT 48`, `BlocksT` (footprints apart from its own buffer), and `Foot48` (its buffer to capacity and its blocks' `InFoot`) inside `[N_T, NEXT)`, the three `Foot48`s pairwise disjoint. `extend_trusted`'s `PreT` follows: sources below `N_T`, the target's buffer at or above `N_T` or empty. A call on one vector keeps the others' blocks since its `OutT` is its header and its buffer, disjoint from the others' `Foot48`; afterwards its `Foot48` is in the old one and `[NEXT at entry, NEXT at exit)` (needs F1's second contract for the old blocks).
- **Inner loop** (label 272): `alloc(24)`, `col` into it, `clone` (`CloneFormsFreshT`: fresh footprint), `drop`, the six stores into `count`'s slot `len` (room from `reserve(len_cc)`: `ReservePost`, `Grown`'s bytes move the old blocks' words, so `count` needs no F1).
- **Middle** (315 to 411): `keccak_shape` (its `Pre` asks the heights as `SliceArgs WordsAt` of some list: take the words' `toNat`s), `column_kappas` (`BufT` of the tables and the heights), `stack` (`BufT` of the kappas), the shunt at `sp + 0x148` and its copy at `sp + 0xd8`, `next` (183) twice (`PlacementNextT.PreT`, the obligation entry for 45 in the notes), `alloc(96)` and `do_reserve_and_handle` in the placements loop (`Total.loop` over the shunt's cursor, `PlacementNextT.PostT`).
- **Tail**: on the residual's error, `Err` at `sret` and the four drops (`DropSliceT` with the lengths as capacities, `DropTablesT.PreT` from `TabT`); else the 96 bytes copied from `sp + 0xd8` by `memcpy` and the twelve stores, then `LayT` at `sret`.

## Not done

- 45 is not total; parts 358 onward are not written. Obstacles besides budget: F1 (a second contract of 176 is owed before the outer loop can be proved) and F2 (a second contract of 177 and a new environment fact). Both are in `notes/total-status.md`'s obligations.
- No review round.

## Where to look hardest

- `LayT` against what 42 and 48 need (D1): whether 42 needs the placements' or the stack log's values for its own safety (its later callees' preconditions), which 45 cannot give from its callees' contracts.
- F1: whether the order-of-calls argument in the notes really fails as claimed (it does not locate an old block's footprint after a grow).

## D4. F2 resolved: `CountColumnsWinT` (`3e4075043`)

- **What**: `Proof/Layout/CountColumnsWinT.lean`: `SpecT` = `HoldsT ... True (CountColumnsPost ∧ SliceIn) AbortStop`; `SliceIn`: each of the returned slice's `a1` words `inWindow` and 8-byte aligned. `total` is `TableT.countColumns_total`'s script plus the last goal: the length word is `CountColumnsData`'s, each word's membership in `env.data` is the new fact `CountColumnsIn` (`∀ k < 6, ∀ m static, ∀ j < len k, ∃ w, (q_k + 8 j, w) ∈ env.data`, `q_k` the pointer word at `d + 16 k`), and `Windows.data_ok` at the entry gives the window and alignment. Instance `Table/LayoutT7a7.countColumnsWin`.
- **Why**: 45 loads every count column (label 272); `CountColumnsPost` gives values, not readability (static data lies outside `InWin`; only `env.data` membership gives `inWindow`). Rejected: stating the slices' addresses (`Model` has no layout of the image's data).
- **Claims**: no existing statement changed (new files; the ledger row 177 gains the second module and instance; the obligation entry marked met; the legend gains `COUNT_COLUMNS slices (CountColumnsIn)`).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.CountColumnsWinT Rv64mc.Table.LayoutT7a7` -> `Build completed successfully (5038 jobs).`; both `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]`.

## State at hand-off

Head `3e4075043`. Commits: `c21d20b6c`, `6d9b85e8a`, `a7908c4c4`, `3e4075043`. Function 45 not total: done are its contract and the parts to `tables`' call (labels 0 to 179, the entry run itself still to be written inside `total`, checked only in a scratch run); next is `tables` (D3), then the outer loop, which waits on F1 (a second contract of `extend_trusted`, 176).

# Session 2 (base `3e4075043`)

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-total-t1-7`. Commits: `5d99a089a` (cherry-pick of `f4a60f04f`, `ExtendTrustedKeepT`, on the coordinator's request), `3d14f1ca4` (`ExtKeep`, `Inv`), `d0302b205` (`Tables`), `67687c5f0` and `7a604849c` (`Fr`, `Mid`), `001751b5f` (`Place`, `Fr.lo`), `17125dce5` (ledger row 45, README, the placements loop's draft in `campaign/wip/Rv64mc/Proof/Layout/BuildLayoutT/Loop.lean`). Head `17125dce5`. Every module builds (`lake build Rv64mc.Proof.Layout.BuildLayoutT.Place` -> `Build completed successfully (4885 jobs).`), no `sorry`, no raised `maxHeartbeats`; `Place.sh_ok` sets `linter.unusedSimpArgs false` (its shared `all_goals` closers use different simp lemmas per goal).

## S1. `extend_trusted`'s second contract (`ExtKeep`)

- **What**: the brief asked for a local hypothesis `ExtKeepSpec`. The coordinator then supplied the real contract (`ExtendTrustedKeepT.SpecT`, branch `formal/rv64mc-total-t1-7e`, commit `f4a60f04f`), cherry-picked here as `5d99a089a`. `ExtKeepSpec` is therefore **an abbreviation of the real one**, nothing to replace at the merge: `abbrev ExtKeepSpec env p i need := ExtendTrustedKeepT.SpecT env p i need`, where `ExtendTrustedKeepT.SpecT env p i need = HoldsT env p i need (ExtendTrustedT.PreT env) (PostKT env) ExtendTrustedT.OutT AbortStop`, `PostKT = ExtendTrustedT.PostT ∧ Kept m m' (regs .x10)`, `Kept m m' a = KW m a (vecPtr m' a) m'`, `KW m a P M = ∀ i < (vecLen m a).toNat, the three words at P + 48 i (+ 0, + 8, + 16) in M equal those at vecPtr m a + 48 i in m`. Its helper `ExtendTrustedKeepT.old_foot` (old blocks' `InFoot` after the call within the entry's) is what the outer loop will use.

## S2. Invariants after `tables` (`Inv`)

- **What**: `Kb N M M'` (every word below `N` kept; the memory is word-keyed, `getMem_setMem_ne` needs only `a ≠ b`); `TabsT` and `TabsT.keep` (the six tables kept by `Kb` below `NEXT` at `tables`' return, through `TablesBaseT.KI.keep`); `VI` (a `BusBlock` vector with `n` blocks: `VecT 48`, `n ≤ cap`, its buffer allocated at or above a bound `N` or empty with pointer at most `8`, each block's coordinates `VecFormT` with footprint off the three buffers, `Off3`), `Disj`, `V3` (the three, pairwise apart), `V3.keep` (kept by `Kb` below `NEXT` and the three headers); `BlkV.move` (the end: a header copied to `sret`); `SF` (the frame after `tables`: `Mem`, `FV`, `FW` words `[sp] = heights cap`, `[sp+0x10] = 6`, `[sp+0x18] = heights len`, `[sp+0x38] = B`, `(6, B, 6)` at `sp+0x40`; `HF` heights; `TF` tables frozen at `MT`; `V3` with the vectors' own lengths, bound `NEXT MT`); `OI k` (D3's outer-loop invariant: `SF`, `x27 = k < hl = x21`, `x19`, `x20`); `MS` (after the loop).
- **Why the design**: D3's sketch kept per-vector footprints inside `[N_T, NEXT)` with pairwise disjoint `Foot48`s; `VI`'s "every footprint off all three buffers" is simpler and is exactly what the cross-vector argument needs: a call on `push` writes `push`'s header and old buffer (`OutT`), so `pull`'s and `count`'s buffers (by `Disj`) and their footprints (by `Off3`) are kept; the new buffer (`KeptOrFresh`) and new footprints (`FootIn [NEXT at entry, NEXT at exit)`) are above everything older; old `push` footprints come back through `Kept` (`old_foot`). The dangling-pointer bound (`ptr ≤ 8` when empty) discharges `ExtendTrustedT.PreT`'s "sources apart from the buffer" when the buffer is empty (sources are heap, at least `0x10000000`).

## S3. Parts done

| part | module | pc | calls | lemma |
| --- | --- | --- | --- | --- |
| tables | `Tables` | 358 to 424 (`OI 0`) / 630 (`MS`) | `tables` | `tb_ok` (eight branch goals; `6 < x18` refuted; `x21 = x18` from `x8 = rows`, `x18 = min(rows, 6)`), `sf_of` |
| freeze | `Fr` | | | `Fr` (sealed: `Mem`, `Kb` below `NEXT M0`, `NEXT` monotone, frame words below `sp + 0xa0` (`Lo`)), `Fr.init`, `Fr.slot`, `Fr.fresh`, `Fr.call`, `Fr.lo` |
| kappas, stack | `Mid` | 630 to 676 (`P338`) | `keccak_shape` (`ColumnKappasT.ks_any`), `column_kappas`, `stack` | `mid_ok` |
| shunt, first `next` | `Place` | 676 to 822 (`PI n`) / 914 (`OkS`) / 864 (`ErrS`) | `next`, `alloc`, `handle_error` | `sh_ok`, `iterT_mk` (`next`'s iterator at `sp + 0xd8` from its words) |

- `PI n` (placements loop head, label 411): `SF` at the loop exit `M0`, `Fr M0`, `x19`/`x24` heights, `x9 = 2`, placements header at `sp + 0x170` `VecT 24` allocated since `M0`, `x22`/`x21` its pointer and length, `x8 = 24 len`, `IterT` at `sp + 0xd8` for result `sp + 0x1a0`, `n = end - cur`. `OkS` (label 457): `SF`, `Fr`, `x22 = sret`, heights registers, placements `(x9, x8, x21)` a buffer with `x21 ≤ x9`. `ErrS` (label 432): `SF`, `Fr`, `x22 = sret`.
- Evidence: `campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mc.Proof.Layout.BuildLayoutT.Place` -> `Built Rv64mc.Proof.Layout.BuildLayoutT.Place (12s)`, `Build completed successfully (4885 jobs).`

## Not done (state at the end of session 2)

- **Placements loop** (pc 822, labels 411 to 427): a draft (statement and executor run only) is in `campaign/wip/` (its README says what was seen: seal `next`'s pre for this site, add pc 802 to the stops). `Total.loop` on `n` from `PI n`: `next` (as in `sh_ok`: `Fr.call`, `iterT_mk` with the cursor advanced, `PlacementNextT.PostT`'s right disjunct gives `cur < end`, so `n` drops by 8), the store of the three words into the placements buffer at `x22 + x8` (`Fr.fresh`: the buffer is allocated since `M0`), `do_reserve_and_handle` when `len = cap` (`DoReserveT.DoReserveSpecT`: `Grown` gives the new buffer fresh, `GrowOut` the header in the frame); exit at label 428 to `ErrS` (residual not `-1`) or, at 454, `OkS` (the `cap = -1` branch to 433 refuted by `cap * 24 < 2^63`).
- **Tail**: `ErrS` (pc 864): `Err`'s three words at `sret` and four drops (`DropSliceSpecT 48` with the lengths as capacities from `V3`'s `VecT`, `DropTablesT.SpecT` from `TF`), then `ret_ok`. `OkS` (pc 914): twelve frame copies, `memcpy` of 96 bytes into `sret` (`MemcpySpecT`), twelve stores, then `LayT` from `SF` at `M0` and `Fr M0`: tables `VecT` from `(6, B, 6)` and `TabsT.keep`; the vectors by `BlkV.move` (`V3`'s `VI` gives `BlkV`); placements from `OkS`; heights from `HF`; `+0x90`, `+0x98` from `FV`.
- **Outer loop** (pc 424 to 630, with the inner loop at 272): from `OI k`, per table `k`: the two `extend_trusted` calls through `ExtKeepSpec` (pre: sources from `TabsT` at `MT` via `TF`; post: `V3` re-established as in S2, using `ExtendTrustedKeepT.old_foot`), `count_columns` through `CountColumnsWinT`, `reserve(count)` (`ReserveSpecT 8 48`; `Grown` moves the old blocks' bytes), the inner loop over the count columns (`alloc(24)`, `col` (`ColAlT`), `clone` (`CloneFormsFreshT`), `drop(Vec<Form>)`, six stores into `count`'s slot `len + j`, its length written back at label 208); `OI (k + 1)` or `MS`.
- **`total`**: the entry run (`rv_autoT hp stop [84, 174]` with the `ctz` tables, D2), then `rows_loop`, `hd_ok`, `al_ok`, `rs_ok`, `hl_loop`, `tb_ok`, the outer loop, `mid_ok`, `sh_ok`, the placements loop and the tail, over `ExtKeepSpec` (now the real `ExtendTrustedKeepT.SpecT`). Not written.
- No `Table` instance (the coordinator's, after the merge). No review round.

## Where to look hardest (session 2)

- `VI`'s buffer clause `(cap = 0 ∧ ptr ≤ 8) ∨ N ≤ ptr` must survive `extend_trusted` with an empty source (`KeptOrFresh` kept branch keeps both words) and `reserve` without growth: checked by reading the contracts, not yet by proof.
- `Fr` freezes every frame word below `sp + 0xa0` after the outer loop: the parts after it write only at `sp + 0xa0` and above (checked by the template listing in the plan; `Fr.call`'s `hout` asks it of each callee's `out`).

# Session 3a (base `17125dce5`)

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-total-t1-7`. Commits: `ac3285edd` (`LoopHead`, `LoopStore`, `Loop`; the wip draft and its README entry deleted), `3ace9fb3f` (`TailErr`), `2becd1f37` (`TailOk`, `mem_out` reordered), `1c46ac546` (`Total`), and the head commit (ledger row 45, this section). Every module builds (`lake build Rv64mc.Proof.Layout.BuildLayoutT.Total` -> `Build completed successfully (4907 jobs).`), no `sorry`, no raised `maxHeartbeats`, no warning from these modules, every Lean line at most 120 columns.

## S3a-1. `PI` misses the residual pointer (`LoopHead`)

- **What**: `Place.PI` (the placements loop's head) does not pin the shunt's residual pointer (the word at `sp + 0xf8`, `it + 32`). `IterT` only says it is a stack object at or above `sp`, aligned, apart from the iterator; `next` (183) writes 8 bytes through it (`PlacementNextT.OutT`'s fourth disjunct). From `PI` alone it may point at a saved register's slot or above `top`, so the loop is not provable from `PI` (`Fr.call` needs `next`'s writes within the frame words above `sp + 0xa0`).
- **Fix without editing `Place`** (the brief forbids editing existing modules; an edit of `Place.lean` was also refused by the permission system): `LoopHead.PR n = PI n ∧ M.getMem (sp + 0xf8) = sp + 0x138`, and `sh_okR`, a copy of `Place.sh_ok` whose continuation takes `PR` (one more conjunct, proved as `iterT_mk`'s `h32` was: the shunt's copy wrote it). `Place.sh_ok` is now unused by `total`; a later cleanup may replace it by `sh_okR` (or add the conjunct to `PI`) and delete the copy.
- **Evidence**: `lake build Rv64mc.Proof.Layout.BuildLayoutT.LoopHead` -> `Build completed successfully (4887 jobs).`

## S3a-2. The placements loop (`LoopStore`, `Loop`)

- `iterT_upd`: `IterT` kept by a memory agreeing on the aligned words from `sp` to `it + 40` but the cursor (`it`) and the count (`it + 16`), the cursor kept or advanced by a word from below the end. Used across `next` (advanced), across the store part and `do_reserve_and_handle` (kept).
- `nx_sealed` (as `Heights.ru_sealed`): `next`'s contract at label 414 from `NxPre` (`x2`, `x10 = sp + 0x1a0`, `x11 = sp + 0xd8`, the residual pointer word, `IterT`, `@[irreducible]`) to `NxPost` (the end, or the cursor advanced from below the end), writing at most `NxOut` (the result, cursor, count, residual `sp + 0x138`). `dr_sealed`: `do_reserve_and_handle` at label 425 from `DrPre` (the header `sp + 0x170` `VecT 24`, `x11` its length, `x12 = 1`, `x13 = 8`, `x14 = 24`) to `DrPost` (room for one more, the new buffer `Fresh`, `RawVecT`), writing at most `DrOut` (the header's capacity and pointer).
- `st_ok` (pc 802 to 822, label 401 to 411): from `PS n` (as `PR`, the buffer allocated since the outer loop's exit with `len < cap`) back to `PR n`: three `Fr.fresh` stores at `ptr + 24 len`, `Fr.slot` for the length, `VecT` with length `len + 1`. pc 802 is a stop of the loop body (it is the back edge's target).
- The body is cut at pc 830 (after `next` returns; one executor run with all closers exceeded 200k heartbeats): `nx_ok` (822 to 830, to `PN n`: `Fr` across `next`, the header `VecT` copied, and, unless the result is the end, `IterT` advanced with `n - 8` bytes left), `ex_ok` (830 to 802 directly or through `do_reserve_and_handle`, to 864 (`ErrS`) or 914 (`OkS`); the `cap = -1` exit to 866 refuted by `cap * 24 < 2^63`). `pl_loop` = `Total.loop` on `n` composing `nx_ok`, `ex_ok`, `st_ok`.

## S3a-3. The tails (`TailErr`, `TailOk`)

- `err_ok` (pc 864): `mem_out` (a store into `sret`, `OutT`, keeps `Mem` and `NEXT`) three times; the three `Vec<BusBlock>` drops' `BufT` (`bufs3`: `V3`'s `VecT` at the exit, headers below `sp + 0xa0` read through `Fr.lo`); the tables' drop (`BufT 6 B 80`, `tabs_drop`: `TabsT` at the current memory by `TabsT.keep`, then `DropTablesT.TablesT` from each `Flushes`' two `VecT`s, transported across the earlier drops by `tablesT_keep`); `Mem.callF` across the four drops (they write nothing); `ret_ok` with `PostT` vacuous (`sret`'s first word `2^64 - 1`). The executor stops at pc 866 (a join point) and is resumed.
- `TailOk`: `cp_ok` (914 to 962: the twelve header words `sp + 0x40 .. 0x98` copied to `sp + 0xd8 .. 0x130`, state `PC`), `mc_sealed` (`memcpy` at label 485 with word-level post `McPost` from `CopyPostT`'s bytes by `getMem_of_bytes`, out `InRange sret 96` from `CopyOut` by `alignToDword_of_aligned`), `fin_ok` (962 to the return: `MemOk.call` across `memcpy`, `mem_out` twelve times, `ret_ok`), `lay_fin` (`LayT` at `sret` from `SF` at the exit: tables `VecT 80` with `(6, B, 6)` and `TabsT.keep`; `push`, `pull`, `count` by `BlkV.move` from `V3`'s `VI`; placements `VecT 24` from `OkS`; heights `VecT 8` from `HF`; `+0x90`, `+0x98` from `FV`).

## S3a-4. `total` and `OuterT` (`Total`)

- `OuterT env p i need` (exact statement):

```lean
def OuterT (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat) : Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → top.toNat % 16 = 0 →
    (∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OI env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩
```

  The other worker's lemma (`hp`, `hL`, `544 + need_k ≤ need`, its callees' contracts as hypotheses) should conclude `OuterT env p i need`, or a statement that `fun Q ret top rest regs m hstop hneed hW h16 h630 => outer_ok hp hL ... hstop hneed hW h16 h630` turns into it.
- `total` (hypotheses: `hp`, `hL`, `DataRef.InData env (tables L)` (the `ctz` tables, the legend's `log2 tables (InData)` at this link), twelve `544 + need_k ≤ need`, the contracts of `alloc`, `handle_error`, `Vec<usize>::reserve`, `tables`, `keccak_shape`, `column_kappas`, `stack`, `next`, `do_reserve_and_handle`, the drops of `Vec<BusBlock>` (`DropSliceSpecT 48`) and `Vec<Table>`, `memcpy`, and `OuterT env p i need`) `: SpecT env p i need`. The entry run is `rv_autoT hp stop [84, 174]`: eight goals (three error returns by `err_mem` and `ret_ok`, two rows-loop heads by `rows_loop` with `LR` at `k = rows`, the two tables' window and alignment by `Hash.KeccakFT.table_range`, the index byte by `byte_in`). Axioms: `[propext, Classical.choice, Quot.sound]` (pinned in the module).

## Not done (state at the end of session 3a)

- **`OuterT`**: its proof (the outer and inner loops, labels 212 to 315), by the other worker in `leanVM-t10`. Its exact statement is in S3a-4.
- **The `Table` instance** of 45 (`Table/LayoutT7a7.lean` exists, with `countColumnsWin`): `total`'s callee contracts at the binary plus `OuterT` from the other worker's lemma at the binary, the environment facts `env`'s two and `DataRef.InData env (tables L)` at 45's link (the ledger's `log2 tables (InData)` names `Transcript::merkle`'s and `sample_queries`' links; 45's needs its own instance or the same words at its link). Then row 45's `total?`, module and `Table` columns, and the README's `Proof/` bullet and `Table/` list.
- `Place.sh_ok` duplicated by `LoopHead.sh_okR` (S3a-1).
- No review round.

## Where to look hardest (session 3a)

- S3a-1: whether `PR`'s extra conjunct is all the loop needs that `PI` lacks (the proof says so: `pl_loop` builds from `PR`).
- `OuterT` against what the other worker's loop actually needs (its `Windows`, `hneed`, `hstop` are the entry's, as for every other part).

# Session 4 (integration; base `85bd79a34`)

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-total-t1-7`. Commits: the merge of `1f7b953c7` (`formal/rv64mc-total-t1-7o`, the outer loop; no conflict), `bdfab676d` (`OuterTn` in `total`), `987f93349` (`LayoutT7a7.buildLayout`), `80d1d92dd` (ledger, README; the head). Function 45 is **total**.

## S4-1. The merge

- `git merge --no-ff 1f7b953c7`: clean (the other branch added only `Outer*.lean`). `lake build Rv64mc.Proof.Layout.BuildLayoutT.OuterE Rv64mc.Proof.Layout.BuildLayoutT.Total` -> `Build completed successfully (4937 jobs).`

## S4-2. Fix (a) of the outer-loop defence: `OIn 0` and `OuterTn`

- **What**: `Tables.tb_ok`'s continuation at pc 424 now takes `OIn env top ret regs m 0 R M` (`OI`'s body and `(env.next m).toNat ≤ (env.next MT).toNat`), closed by `hn0.trans hnx1` (`hn0 := hM.next_le`, `hnx1` the `NEXT` growth across `tables`' call, both already in its context; `MT = m1`). `Tables.lean` imports `OuterA` (where `OIn` lives) in place of `Inv`. `Total.total` takes `houter : OuterTn env p i need` (`OuterStmt.lean`, now imported) and applies it with `hpre`; `Total.lean`'s own `OuterT` copy is deleted (`OuterStmt.OuterT` remains, unused, as the other worker's record of the original statement).
- **Why edit rather than add**: `tb_ok` has one user (`total`), and a copy beside it would duplicate an 80-line proof for one conjunct; the brief allowed editing both files for this. No contract (`SpecT`, `PreT`, `PostT`) changed.
- **Evidence**: `lake build Rv64mc.Proof.Layout.BuildLayoutT.Total` -> `Build completed successfully (4915 jobs).`; `total`'s axiom pin passes.

## S4-3. The `Table` theorem (`Table/LayoutT7a7.lean`)

- `buildLayout (hnext) (hend) (hdata : DataRef.InData env (BuildLayoutT.tables Verifier.Layout.BuildLayout.link)) (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env) (hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3: tables' builders' InData, as LayoutT7a6.tables) (hck : column_kappas' TABLE_WIDTHS InData) (hcl : Vec<Form>::clone's two bounds InData) (hin hcd hcc : count_columns' three, as countColumnsWin) : BuildLayoutT.SpecT env (liftProg fns) Idx.Verifier.Layout.BuildLayout Needs.Verifier.Layout.BuildLayout`, axioms pinned `[propext, Classical.choice, Quot.sound]`.
- Callees' instances: `RuntimeT.alloc` (narrowed to `AbortStop` by `HoldsT.mono_stop`, `fun _ _ _ _ _ h => h.1`, as `BusLayoutT.total` does), `RuntimeT.handleError`, `AllocT.reserveUsize`, `LayoutT7a6.tables`, `LayoutT.keccakShape`, `LayoutT5a.columnKappas`, `LayoutT6c.layoutStack`, `LayoutT2.placementNext`, `AllocT.doReserve`, `VecT.dropVecBusBlock`, `VecT6c.dropVecTable`, `RuntimeT.memcpy (MemT.memcpyT)`; and `outer_ok` over `LayoutT7a7e.extendTrustedKeep`, `countColumnsWin`, `AllocT.reserveBusBlock`, `alloc` (same narrowing), `FormT6e.colAl`, `FormT6a.cloneFormsFresh`, `RuntimeT.dropVecForm`, `RuntimeT.panicNounwindFmt`. Every `544 + need_k ≤ need` by `decide`.
- **The `ctz` tables at 45's link**: the words are the same lists as `MerkleT.tables`' and `SampleQueriesT.tables'` (`d_c8_14ca7de5_words`, `d_c64_b1d69b10_words`, identical in the three templates) at 45's own `DataRef`s (different link fields). Not the same hypothesis as the existing ones (another link), so the legend's `log2 tables (InData)` entry is extended with 45's link (`BuildLayoutT.tables`) rather than a new name.
- **Name clash found by the integration**: `OuterW`'s `DrPre`, `DrPost`, `dr_sealed` (the drop of `Vec<Form>`) collided with `Loop`'s (`do_reserve_and_handle`) once both chains are imported; renamed in `OuterW`/`OuterL` to `DgPre`, `DgPost`, `dg_sealed` (a rename only).
- **Evidence**: `lake build Rv64mc.Table.LayoutT7a7` -> `Build completed successfully (5708 jobs).` (no warning from these modules; the build rebuilt the `Outer*` modules after the rename).

## S4-4. Ledger and README

- Row 45: `yes`, every module, `LayoutT7a7.buildLayout`, its open hypotheses (the union of its callees' plus `log2 tables (InData)`). Struck as met at 45: `next` (183), `column_kappas` (181), `stack` (182), `extend_trusted` (176, both entries), `tables` (175), `count_columns` (177); the drop-glue entry (45 and 42) marked half met (45's). New entry: `walk` (42) calling 45 at step 79 (`sites2.py buildLayout`, one site): what `PreT` asks there and where each conjunct comes from, what `PostT` gives and does not. README: the `Proof/` bullet lists every `BuildLayoutT` module and no longer says "not total yet"; `LayoutT7a7` was already in the `Table/` list. Summary counts left to the merge.

## S4-5. `Place.PI` and `LoopHead.PR` (step 5)

- Left as is: `Place.sh_ok` is unused, duplicated by `LoopHead.sh_okR` (whose continuation takes `PR = PI ∧` the residual pointer word). Replacing it cleanly means editing `Place.lean` (adding the conjunct to `PI`, deleting `sh_okR` and renaming `PR` in `LoopStore`, `Loop`), which an earlier session's permission check refused; not cheap enough to retry here.

## Not done (session 4)

- No review round on the outer loop's or the session-3a/4 code.
- `OuterStmt.OuterT` is now unused (kept as the other branch's statement).

## Where to look hardest (session 4)

- `tb_ok`'s new conjunct: `hn0 : (env.next m).toNat ≤ (env.next M).toNat` is about `M` at pc 358 and `hnx1` across `tables`' call into `m1`, which is `OIn`'s `MT` (the `SF` there is at `m1`).
- The walk (42) obligation's claims about step 79's registers were read from the template (`x13 = x9`, `x14 = 6`), not proved.

## Close-out at the merge (by the coordinator)

Two reviewers (t45a: the contract, parts, `Table`; t45b: the outer loop). t45b clean. t45a's important finding R1-1 is against the ledger, not 45's proofs: walk passes the placements to `committed` (57), whose `CommittedT.specT` asks every element's tag, which `LayT` does not give; walk's branch already has the safety-only second contract `WalkT.cmSafe`, and the ledger now records the obligation. Nits handled at the merge: R1-5 (168's obligation marked met at 45), R1-6 (`Total.lean`'s docstring line wrapped), R1-4 (`old_foot` noted unused). Left: R1-2 (`CountColumnsIn` could be the usual `InData` form), R1-3 (`Place.sh_ok` duplicate of `LoopHead.sh_okR`), R1-7 (`Frame.lean`'s global macros `rdf`, `nxf` duplicate those in `GkrT.Base` and `VerifyKeccakT.Base`: their generated names differ by namespace, so this breaks only a module that imports both and uses the tactic; latent).
