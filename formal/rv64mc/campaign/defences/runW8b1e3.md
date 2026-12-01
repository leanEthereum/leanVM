# Defence: wave 8, track B1e (MainSpecB: layout), batch 3

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e3`.
- Base `9eab6eb0e`. Head `b8a5728f8`.
- Commits:
  - `2914764c9` feat(formal): rv64mc's Env.raise, a lowered heap end's bridge to a plain env
  - `d237d5a1c` feat(formal): rv64mc's stack with no abort, at the image
  - `fac741260` feat(formal): rv64mc's tables' padding rows have their widths, pinned
  - `b8a5728f8` feat(formal): rv64mc's column_kappas with no abort, at the image

Order: items 1, 2, 4, then 3 (item 4 is a two-line `decide`, done before the long item 3 so it could not be crowded out).

Paths are relative to `formal/rv64mc/`.

## Summary

| item | what | where |
| --- | --- | --- |
| 1 | the bridge from a lowered heap end to a plain `env` (R2-2), and the convention written down | `Proof/Runtime/RaiseB`: `Env.raise`, `Env.raise_heapEnd`, `Env.raise_lowerHeap`, `HoldsT.of_heapEnd_le`; `notes/total-correctness.md` |
| 2 | `stack` (182) with no abort | `Proof/Layout/StackB.total`, `preB_lower`, `within`; `Table/BoolB1e3.stackB`, `stackW` (and `stackedBlocksBFE`, `stackedBlocksBFEW`) |
| 3 | `column_kappas` (181) with no abort | `Proof/Layout/ColumnKappasB.total`, `preB_lower`, `within`; `Table/BoolB1e3.columnKappasB`, `columnKappasW` |
| 4 | `tablesRust_padding` (R2-1); the other three `tablesRust` facts pinned (R2-4) | `Proof/Layout/LayoutOkB` |
| 5 | `stackOffsetsRust_log` | not done (budget) |

## Decisions

### D1. The bridge (item 1)

- **What.**
  - `Env.raise env hlo` is `env` with `heapEnd := 0x78000000`, defined only where `hlo : 0x78000000 ≤ env.staticLo.toNat` (the `Env.layout` field needs `heapEnd ≤ staticLo`).
  - `Env.raise_lowerHeap : env.heapEnd.toNat ≤ 0x78000000 → (env.raise hlo).lowerHeap env.heapEnd = env` (structure eta, `cases env`).
  - `HoldsT.of_heapEnd_le : (env.heapEnd.toNat ≤ 0x78000000 → HoldsT env …) → HoldsT env …`: every `HoldsT` precondition carries `Windows`, whose `heapEnd_le` is the bound.
  - `Table/BoolB1e3.stackedBlocksBFE env hnext hlo`: `HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸ BoolB1e2.stackedBlocksBF (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo)`.
- **Why.** R2-2's bridge, as suggested, cannot be a plain `Env` with `heapEnd := 0x78000000` for every `env`: `Env.layout` requires `heapEnd ≤ staticLo`, which an arbitrary `env` need not allow. At the image `staticLo = heapEnd = 0x78000000` (`Final/End.lean`'s `env`: `staticLo := heapEnd`), so `hlo` holds there. `hlo` reads `staticLo`, not `heapEnd`, and `(env.lowerHeap hE).staticLo` is `env.staticLo` by `rfl`, so `within`'s family takes the same `hlo` (`stackW` passes it unchanged). Callers thus keep B0's every-`env` form, with `hlo` as the one extra hypothesis; the convention note in `notes/total-correctness.md` now records this decision.
- **Claims.** No fact reading the heap's end crosses environments: `stackedBlocksBF`'s `hend` is `rfl` at `env.raise hlo`, and the bound `env.heapEnd ≤ 0x78000000` comes from the run's own `Windows`.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Runtime/RaiseB.lean` -> `time 2.26 s`, no message.

### D2. `stack` (182, `Proof/Layout/StackB`)

- **What.**
  - Budget `stBudget = stBase n + 56 n + 92`, `stBase n = 39 + n (24 n + 79)` (`stacked_blocks`' `sbBudget` at `x11 ← x12 = n`), for `n = a2` kappas. Charges: blocks `stBase n`; the blocks' kappas' block `8 nb + 7`; its `reserve(nb)` at capacity `nb`, length `0`, stated `24 nb + 71`; `stack_offsets` `8 nb + 7`; `vec![None; n]` (`try_allocate_in`, 16-byte elements) `16 n + 7`. With `nb ≤ n` the cuts carry `NB` of `c86 = stBase n + 8 n + 7`, `c136 = stBase n + 32 n + 78`, `c142 = stBase n + 40 n + 85`; nothing allocates after `try_allocate_in`, so the second loop and `fin` carry none.
  - `BL M B nb n`: every word of the blocks' buffer `B` (`nb` words) below `n`, stated by address (`B ≤ a < B + 8 nb`, `a - B ≡ 0 mod 8`) so a loop's cursor (`x14`, `x21`, of the form `B + 8 (nb - 1 - k)`) needs only `omega`.
  - `bl_of_usizes`: from P5b's `UsizesAt` of `Model.stackedBlocksRust n` (a filter of `range n`); `length_le`; `bl_store` (a store at or past `B + 8 nb`); `bl_frame` (a callee's frame from a state with `B + 8 nb ≤ NEXT`, its `Out` on the stack).
  - Parts: `loop2B` (`L2B := L2 ∧ BL ∧ B + 8 nb ≤ x12`), `at142B`, `at136B`, `loop1B` (`L1B := L1 ∧ BL ∧ nb ≤ n ∧ B + 8 nb ≤ P ∧ NB c136`), `at86B` (with `nb = 0 ∨ B + 8 nb ≤ x10`), `total`; `StackT`'s `fin`, `hdr_ok`, `store_ok`, `slots_keep`, `saved_ok` reused unchanged.
- **Why.**
  - Both bounds checks read a block as an index (`kappas[block]`, `offsets[block]`); their refutation needs `B[j] < n`, which only `stacked_blocks`' value gives, so `stacked_blocks` is taken under `StackedBlocksBF` (no abort and P5b's value) rather than `StackedBlocksB`.
  - `BL` is kept by: the frames of `alloc`, `reserve`, `stack_offsets`, `try_allocate_in` (the blocks lie below `NEXT` at each call, and each callee's `Out` is on the stack: `GrowOut` at `top - 104/-96`, `SretOut 32` and `tryAllocBytes` at `top - 104`, `alloc` none); the header's three stores (stack); the first loop's stores into `P` (`B + 8 nb ≤ P`, `P` from `alloc` after `stacked_blocks` returned, `AllocPost`'s block at or above `NEXT`); the second loop's two stores into the offsets' block (`B + 8 nb ≤ x12`, `try_allocate_in`'s `Fresh` block at or above `NEXT`, which `B + 8 nb` does not pass).
  - The capacity check before `alloc` (`nb >>> 61 ≠ 0 ∨ isize::MAX - 7 < nb <<< 3`, then `handle_error`) is refuted by `no_ovf` from `nb ≤ n` and `n` small (from `Fits`).
- **Claims.**
  - `SpecB` has no stopping set, so every abort site (two bounds checks, the capacity check, `alloc`'s null check, `try_allocate_in`'s `Err`, the callees' own aborts) is refuted in the kernel-checked proof.
  - `hstop` is `False`-premised in every part; `panic_bounds_check` and `handle_error` are still passed as `Aborts` (their calls are reached only on refuted branches).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Layout/StackB.lean` -> `time 14.54 s`, no message. A first version of `at86B` hit 200000 heartbeats; the cause was `omega` with many disjunctions in context (`omega` splits each): `hret1_18`..`hret1_25` (`reserve`'s VecT pieces, three of them disjunctions) are now cleared right after their last use, and the `BL` facts' disjunction (`nb = 0 ∨ …`) is kept local to the `have` that uses it. No heartbeat option is raised.

### D3. `tablesRust_padding` and the pins (item 4)

- **What.** `tablesRust_padding : ∀ t ∈ tablesRust, t.padding.length = t.width`, by `decide +kernel`; `#guard_msgs in #print axioms` pins on `tablesRust_opcode`, `tablesRust_countColumns`, `tablesRust_coords`, `tablesRust_padding`.
- **Why.** R2-1: `verify_bus_balance` evaluates the bus forms at `layout.tables[owner].padding`, so 146's `IdxOk` there needs the padding's length; R2-4.
- **Claims.** The Keccak padding row (`keccakPaddingRust`, a fold of `List.set` over `List.replicate 92 0`) has its length computed from the spine only: `keccak_f` of the zero state is never forced.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Layout/LayoutOkB.lean` -> `time 2.23 s` for the whole file (review R2 measured 2.43 s for it before this batch's addition), no message.

### D4. `column_kappas` (181, `Proof/Layout/ColumnKappasB`)

- **What.**
  - `PreB := (PreT ∧ Fits ckBudget) ∧ 6 ≤ a6 ∧ OpOk m regs ∧ sp ≤ a0`, with `OpOk`: every table's word at offset `72` (its opcode, the word the outer loop loads) below `6`; `ckBudget = 47 + t (3680 t + 4157)` for `t = a2` tables.
  - `XB env m top j c M`: `NEXT ≤ NEXT₀ + c`, the result's length (`top - 136`) at most `5 + 92 j`, its capacity (`top - 152`) at most `2 len + 8`. `X210` after the result's `reserve`: `NEXT ≤ NEXT₀ + ck (j + 1)`, the length unchanged, capacity at most `2 (len + w) + 8`. `ck regs j = 47 + j (3680 t + 4157)`, with `ck_succ`, `ck_le`.
  - Parts, each `ColumnKappasT`'s with `XB` beside its state: `resvB` (202: `XB j (ck j + 3022)` to `X210`), `copyB` (210: `X210` to `XB (j+1) (ck (j+1))`), `fillB` (`FInvB := FInv ∧ XB`), `zpathB` (138: `XB j (ck j)` to `XB j (ck j + 3022)`), `apathB` (164: `XB j (ck j + 743)` to the fill loop), `outerB` (`OInvB := ∃ j, … ∧ OBase ∧ XB j (ck j)`), `total`; helpers `xb_store`, `xb_keep`, `op_keep`, `init_xb`, `ks_anyB`.
- **Why.**
  - The two bounds checks are `table_log_heights[opcode]` and `TABLE_WIDTHS[opcode]`; `OpOk` and `6 ≤ len` refute both. The opcode word is read as at entry (`op_keep`): the tables lie below `NEXT₀` (`BufT`) and `MemOk`'s frame runs from the entry, so a word there changes only if it is in the frame's `Out`, the result's slot; `sp ≤ a0` puts the slot above the stack pointer, apart from the heap. At the one call site (`BuildLayout`, `x10 = sp + 0xa0`) the slot is in `build_layout`'s frame, so `sp ≤ a0` holds.
  - Charges per table (`w ≤ 92` from `TABLE_WIDTHS`): `vec![h; w]`'s block `8 w + 7 ≤ 743` (`alloc`, or `try_allocate_in` for `h = 0`); its `reserve` (capacity `w`, length `0`, `w` more) stated `24 w + 71 ≤ 2279`; the result's `reserve` `(2 cap + len + w + 8) 8 + 7 ≤ (5 len + w + 24) 8 + 7 ≤ 1135 + 3680 j` by `XB`. Sum `≤ 4157 + 3680 t`.
  - `cap ≤ 2 len + 8` is kept: without growth the capacity is unchanged and the length grows; with growth (`w > cap - len`), `ReservePostB` gives `cap' ≤ 2 cap ∨ cap' ≤ len + w ∨ cap' ≤ 8`, each at most `2 (len + w) + 8`. Initially `cap = len = 5`.
  - `keccak_shape` is taken under `BoolB1e.keccakShapeW` (its `NEXT` kept: the initial `alloc`'s `Fits` needs it); its `6 ≤ a1` and `Placed` heights are closed by the closer from `6 ≤ a6` and `BufT`.
- **Claims.** `SpecB` has no stopping set: the bounds checks, the capacity check `isize::MAX - 7 < 8 w` (refuted from `w ≤ 92`), the dangling branch `8 w = 0` (from `w ≥ 7`), `alloc`'s null check, `try_allocate_in`'s `Err`, `panic_nounwind_fmt` and every callee's own abort are refuted in the kernel-checked proof.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Layout/ColumnKappasB.lean` -> `time 15.28 s`, no message. `apathB` first hit 200000 heartbeats for the reason D2 gives (`omega` splitting disjunctions); `reserve`'s unused VecT pieces are cleared after the call and `Args`' unused disjunctions are not introduced. No heartbeat option is raised.

## New `Pre` conjuncts: which call-site fact discharges each

- **182 `stack`** (`python3 campaign/scripts/sites2.py stack`: one site, `Verifier/Layout/BuildLayout 337`, `x10 = sp + 0xd8`, `x11 = x21`, `x12 = x22`): `PreT` as the total contract's (the slot in `build_layout`'s frame, the kappas `column_kappas`' vector); `Fits stBudget` from `build_layout`'s budget (owed by 45's second contract). The `Table` theorem's `hlo` is an environment fact, true at the image.
- **181 `column_kappas`** (one site, `Verifier/Layout/BuildLayout`, the call after label 330: `x10 = sp + 0xa0`, `x11 = *(sp + 0x38)`, `x12 = *(sp + 0x10)`, `x15 = x19`, `x16 = x24`): `PreT` as the total contract's; `Fits ckBudget` from `build_layout`'s budget (owed by 45); `6 ≤ a6`: the heights' length, `LayoutBounds.heights` (`6`); `OpOk`: the tables are `tables()`, whose opcodes are `0..5` (`LayoutOkB.tablesRust_opcode` with P5's `FormIn`/table representation of the tables in memory, owed by 45's second contract); `sp ≤ a0`: `x10 = sp + 0xa0`.
- **186 at a plain `env`** (`stackedBlocksBFE`): no new conjunct (`StackedBlocksB.PreB`); its one caller is `stack`, discharged in `StackB.total` (`Fits sbBudget` from `stBudget`).

## New `Post` conjuncts: which caller uses each

- No new post conjunct. `columnKappasW`'s `NEXT' ≤ NEXT + ckBudget` feeds `build_layout`'s heap accounting (owed). `stackW`'s `NEXT' ≤ NEXT + stBudget` feeds `build_layout`'s heap accounting (owed). `stackedBlocksBFEW`'s `PostF` value conjuncts (length, `UsizesAt`) feed `StackB.total`'s `BL` and `nb ≤ n`.

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Runtime.RaiseB Rv64mc.Proof.Layout.StackedBlocksBF Rv64mc.Table.BoolB1e2 Rv64mc.Proof.Layout.StackB Rv64mc.Proof.Layout.ColumnKappasB Rv64mc.Proof.Layout.LayoutOkB Rv64mc.Table.BoolB1e3
-> Build completed successfully (5678 jobs).
```

- No warning from these modules (the log's only warning is the pre-existing `Proof/Field/Reverse.lean` module-system note).
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the new and changed files: empty. No line over 120 characters, no em-dash or en-dash.
- Pins: `Table/BoolB1e3`'s six theorems (`stackedBlocksBFE`, `stackedBlocksBFEW`, `stackB`, `stackW`, `columnKappasB`, `columnKappasW`), `StackB.total`, `ColumnKappasB.total`, and `LayoutOkB`'s five `tablesRust_*` theorems, each `[propext, Classical.choice, Quot.sound]`.
- `git status` clean.

## Not done

- **`stackOffsetsRust_log`** (item 5): not started (budget). Obstacle as batch 1 said: `stackOffsetsRust`'s total is a `BitVec 64` sum over `stackPass` folds, so `∀ s ∈ sizes, s ≤ log2CeilRust total` needs both `2^s ≤ total` through the folds and a no-wrap bound on the total (from the sizes' bound, `2^36` each and fewer than `2^20` of them), one induction over the passes and one over each pass's `stackStep`.
- `LayoutOk`'s other fields and 45's second contract (`build_layout`), which discharge the new `Pre` conjuncts above, are later items.

## Where to look hardest

1. `Env.raise`'s `hlo` (D1): that it is the right environment fact (reads no heap end; true at the image), and that `stackedBlocksBFE`'s `▸` rewrites only the environment.
2. `StackB.BL` and its keeping lemmas: `bl_frame`'s use at each call (the `Out` sets are on the stack), and the two ordering facts `B + 8 nb ≤ P` (`at86B`, from `alloc` after `stacked_blocks`) and `B + 8 nb ≤ x12` (`at142B`, from `try_allocate_in`'s `Fresh`).
3. `StackB.total`'s `hnbv`/`hbl1`: the blocks' count word is `ofNat (stackedBlocksRust n).length` and the pointer word is `vecPtr`, both read at `top - 128 + 16` and `+ 8`.
4. The `NB` charges against `stBudget` (`c86`, `c136`, `c142`), all with `nb ≤ n`.
5. `ColumnKappasB.PreB`'s `sp ≤ a0` and `OpOk` (stated on the entry's memory at offset `72` of each 80-byte table) against the call site, and `op_keep`'s frame argument.
6. `ColumnKappasB.resvB`'s capacity case split (`X210`'s `cap ≤ 2 (len + w) + 8` from `ReservePostB`'s three-way bound when the vector grows) and the per-table charge `4157 + 3680 t`.
