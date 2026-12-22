# The thread pool's dispatch sites of C7

This page lists the 8 dispatch trampolines of the pinned `x86v3clmul` prover (`formal/Bridge/rustc_prover/`) that belong to C7: the instruction tables' fill (`lean_vm_core::tables`), the stack's pad (`lean_vm_core::witness`) and the shared columns that `cpu::layout::build` writes. `cpu::prove_execution` (`cpu/mod.rs:229`) runs all of them through `layout::build`; `cpu/mod.rs` has no dispatch of its own. The format is that of `Sites.md`; the lemmas are in `ProverAsm/Runtime/Sites/Witness.lean`.

Each lemma states, for a Rust-shaped model of the task, that every tiling of the tasks among `T` workers, in every order that keeps each worker's claims in order (`DrainSpec`'s postcondition), gives the sequential loop's result. The tables' lemma is on the Tables model (`ProverAsm/Model/Witness/Tables/`): its conclusion is `TableKind.fill`, which `fill_eq` (`Tables/Equiv.lean`) relates to the specification. The shared columns have no model yet; their lemmas state the effect on a minimal model in `Sites/Witness.lean` (`imageCell`, `recommendedChunkSize`).

## C7: `lean_vm_core::{tables, witness}`, `cpu::layout`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `FillCtx::runs<15, cols<15, Xrow, Arith::fill::{closure#0}>>::{closure#2}` (`XOR` and `MUL`) | `for_each_chunk(n.div_ceil(RUN))`, `RUN = 32` (`tables.rs:174`) | disjoint writes, blocks of 32 rows | block `b` writes rows `[32 b, min(32 b + 32, n))` of each window (`stream.copy_uninit`, by `SendPtr`, `tables.rs:188`); reads the trace rows, memory, `gpow`, program (`tables.rs:281`) | `tableFill_deterministic` (`runs_deterministic`, `fillBlock_comm`) |
| `FillCtx::runs<8, cols<8, Srow, SetTable::fill::{closure#0}>>::{closure#2}` | same | same | same, `SET`'s rows (`tables.rs:327`) | `tableFill_deterministic` |
| `FillCtx::runs<15, cols<15, Drow, DerefTable::fill::{closure#0}>>::{closure#2}` | same | same | same, `DEREF`'s rows (`tables.rs:373`) | `tableFill_deterministic` |
| `FillCtx::runs<14, JumpTable::fill::{closure#2}>::{closure#2}` | same | same | same; the block's batched inversion (`acc`) is local to the block (`tables.rs:442`) | `tableFill_deterministic` |
| `FillCtx::runs<137, KeccakTable::fill::{closure#0}>::{closure#2}` | same | same | same; also reads the block's input lanes in `q_keccak`'s states window, which `keccak::Blocks::place` wrote before (`tables.rs:562`, `layout.rs:268`) and no window of the fill covers | `tableFill_deterministic` |
| `layout::build::{closure#5}::{closure#2}` | `for_each_chunk(cells / 1024)` (`layout.rs:318`) | disjoint writes, blocks of 1024 cells | block `b` writes cells `[1024 b, 1024 b + 1024)` of `MEMORY_0`, `MEMORY_1`, `MEMORY_2`, `MEMORY_FINAL_COUNTERS` (`stream.copy_uninit`, by `SendPtr`, `layout.rs:334`); reads its memory page and `gpow` (`layout.rs:303`) | `memoryImage_deterministic` (`Sites/WitnessBuild.lean`) |
| `fill<…, layout::build::{closure#5}::{closure#3}>` (through `for_each_mut`, `chunks_mut`) | `chunks_mut(BYTECODE_FINAL_COUNTERS, recommended_chunk_size(len))` (`layout.rs:340`) | disjoint writes, chunks | writes its chunk's slots `gpow[bytecode_count[i]]`; reads `bytecode_count`, `gpow` | `bytecodeCounters_deterministic`, `recommendedChunkSize_pos` (`Sites/WitnessBuild.lean`) |
| `chunks_mut<…, witness::split_stack::{closure#3}>` | `chunks_mut(rest, FILL_CHUNK)`, `FILL_CHUNK = 2^16` (`witness.rs:81`) | disjoint writes, chunks | zeroes its chunk of the stack's pad tail; reads nothing | `padTail_deterministic`, `zeroChunk_get` (`Sites/WitnessBuild.lean`) |

The three `layout::build` and `split_stack` lemmas are stated on the witness build model (`ProverAsm.Model.Witness.Columns`) and conclude about `build`'s columns and stack. `memoryImage_deterministic` takes `cells % 1024 = 0`: `build` asserts that `cells` is a power of two (`layout.rs:215`), and the dispatch runs only when `cells ≥ 1024` (`layout.rs:308`). A block also stays within one memory page, as `1024` divides `PAGE = 2^16` (`execute.rs:83`), which is what `values`' `i & (PAGE - 1)` needs.

## What remains

- **The windows are separate in the model, not in memory.** The Tables model gives each column its own `Array`; in memory, the windows are slices of one stack (`split_stack`, `split_at_mut` in placement order), of `q_keccak`'s spare slots and of the `KECCAK` output and input words' buffers. The machine instance's `RaceFree` needs that tiling (`split_stack`'s `assert_eq!` that the placements tile from 0), and that the states window that `KECCAK`'s fill reads is apart from every window it writes (`layout.rs:264`, `split_at_mut`).
- **From the model to memory**, as in `Sites.md`: each trampoline's `JobSpec`, with the model's slots read as the bytes it writes (`Confined`). The `runs` and image closures write through non-temporal stores (`primitives::stream`), fenced by `Stream`'s `Drop` (`sfence`) before the claim ends; the instance needs that fence in the claim's effect.
- None of these sites allocates, so `Same` is equality (`Commute.upTo`).
