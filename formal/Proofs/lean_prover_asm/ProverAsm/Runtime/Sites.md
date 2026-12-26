# The thread pool's dispatch sites of lane B

The pinned `x86v3clmul` prover (`formal/Bridge/rustc_prover/`) has 68 dispatch trampolines: the `call` methods of the closures that `parallel::drain` runs (the `FnOnce<(usize, usize)>::call_once` vtable shims). This page lists the 24 that belong to lane B's components: C1 (`primitives`), C6 (`lean_vm_core::cpu`), C9 (`keccak_gkr`) and C11 (`lean_vm_core`'s `prover`, `pcs`, `keccak` and `cpu::prove`). For each site it gives the dispatch, the schema of `ProverAsm.Runtime` that makes it deterministic, what a task writes and reads (from the Rust source), and the model-level lemma.

The schemas (`ProverAsm/Runtime/Sites/Common.lean`):

- **Disjoint writes**, in place on each task's own slots (`mapRange`): chunks of `w` slots (`chunks_deterministic`), one slot per task (`slots_deterministic`), or ranges that follow each other (`consecutive_deterministic`).
- **XOR reduce**: each worker folds its tasks' values into its own accumulator, and the dispatcher combines the accumulators by XOR (`reduce_deterministic`, and with scratch state `reduceState_deterministic`). Every combine at these sites is XOR on words (`F192`'s addition, `F192Unreduced`'s `^`, `Sums::merge`, `add_mul`'s polynomials), so `CommOp` holds by `commOp_xor`.
- **Both**: a task writes its own rows and folds into its worker's accumulator (`pairEff`, `runClaims_pairEff`).
- **`find_first`**: no lane B site uses it (the only one is `FiatShamirState::grind`, C3, lane A).

Each lemma states, for a Rust-shaped model of the task, that every tiling of the tasks among `T` workers, in every order that keeps each worker's claims in order (`DrainSpec`'s postcondition), gives the sequential loop's result. `T` is a parameter: the sites whose chunk sizes depend on `num_threads()` (`recommended_chunk_size`) take the width as a parameter too.

## C1: `primitives`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `field::g_powers::{closure#0}::{closure#0}` | `chunks_mut(v, 4096)` | disjoint writes | writes slots `[4096·ci, min(4096·(ci+1), n))`; reads nothing shared | `gPowers_deterministic` (`ProverAsm.Runtime.GPowers`); on the machine, `gPowers_site` and `gPowers_site_model` (`ProverAsm.Runtime.GPowersSite`), up to the trampoline's `JobSpec` |
| `multilinear::fill_eq_table::{closure#1}` | `chunks_mut(out, rows·L)`, `rows = recommended_chunk_size(high.len())`, `L = low.len()` | disjoint writes | writes entries `[c·rows·L, (c+1)·rows·L)`; reads `high[c·rows ..]` and `low` (shared, read only) | `fillEqTable_deterministic`, `fillEqEntry_at`; on the machine, `ProverX64V3Clmul.Mle.FillTab.fill_spec` (from `DrainSpec`) and `FillPost.entry` (`ProverAsm.Runtime.Sites.FillEqTableSite`), `fill_site_model` and `fill_site_eq` (`ProverAsm.Runtime.Sites.FillEqTableModel`), up to the trampoline's `JobSpec` |
| `multilinear::mle_eval_par` (`map_reduce`) | `map_reduce(table.len() >> low_vars, 0, eval, +)` | XOR reduce | folds `high[row]·⟨low, table's row⟩` into its worker's accumulator; reads `table`, `high`, `low` | `mleEvalPar_deterministic`; on the machine, `ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec` (from `DrainSpec`) and `mle_site_empty` (`ProverAsm.Runtime.Sites.MleEvalParSite`), `mle_site_model` and `mle_site_mleK` (`ProverAsm.Runtime.Sites.MleEvalParModel`), up to the trampoline's `JobSpec` |

## C6: `lean_vm_core::cpu`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `trace::Rows<Srow>::append` (from `RowSet::append::{closure#2}`) | `for_each(tasks.len())` | disjoint writes, consecutive | writes rows `[at_t, at_t + chunk_t.len())` of the table's chunks (by `SendPtr`); reads its source chunk and its part's offsets | `traceAppend_deterministic`; on the machine, `append_site` (`ProverAsm.Runtime.TraceAppendSite`), up to the trampoline's `JobSpec` |
| `trace::Rows<Drow>::append` (from `RowSet::append::{closure#3}`; also `XOR`'s, `MUL`'s and `JUMP`'s, whose trampolines the linker folded into it) | same | same | same | same |
| `trace::Rows<Krow>::append` (from `RowSet::append::{closure#5}`) | same | same | same | same |
| `segments::finish::{closure#2}` | `chunks_mut(run.bytecode_count, 4096)` | disjoint writes | writes the totals of pcs `[4096·i, 4096·(i+1))` and every segment's counts at those pcs (by `SendPtr`); reads them | `finishCounts_deterministic`, `scanCounts`; on the machine, `finishCounts_site` and `finishCounts_site_model` (`ProverAsm.Runtime.FinishSite`), up to the trampoline's `JobSpec` |
| `segments::finish::{closure#0}` | `for_each_mut(outs)`, chunks of `recommended_chunk_size` | disjoint writes | writes its segment's own rows' counts; reads its segment's fixups and overlay | `finishFixups_deterministic`; on the machine, `finishFixups_site` and `finishFixups_site_model` (`ProverAsm.Runtime.FinishSite`), up to the trampoline's `JobSpec` |
| `execute::Plan::new::{closure#0}` | `map_collect(⌈lists / 1024⌉)` | disjoint writes, a slot per task | writes part `t` (its streams' names, their pops, its marks); reads lists `[1024·t, 1024·(t+1))`; allocates | `planNew_deterministic` |
| `segments::dispatch::{closure#2}` | `map_collect(segments)` | its own proof (B2.3) | runs segment `c` speculatively: writes the cells it owns (`pred.own`) in the shared pages (by `SendPtr`), allocates its overlay, links and events; reads the pages | none: `segments::merge` equals the serial run (B2.3) |

## C9: `keccak_gkr`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `witness::run::{closure#1}` | `for_each(shape.n_blocks())` | disjoint writes, a slot per block | writes block `g`'s slot of the extent and its instances' words of every committed lane (`Column::write`, by `SendPtr`), or the padding block's; reads its inputs | `blocks_deterministic`; on the machine, `run_site` (`ProverAsm.Runtime.BlocksSite`), up to the trampoline's `JobSpec`; the column's words the model's, `run_site_model` (`ProverAsm.Runtime.Sites.BlocksLink`) |
| `Witness::from_committed::{closure#1}` | `for_each(written)` | disjoint writes, a slot per block | writes block `g`'s slot; reads the committed lanes' words of its instances; allocates its inputs | `blocks_deterministic`; on the machine, `fromCommitted_site` (`ProverAsm.Runtime.BlocksSite`), up to the trampoline's `JobSpec`; the extent's words the model's, `fromCommitted_site_model` (`ProverAsm.Runtime.Sites.BlocksLink`) |
| `prover::Round::pass` for `Round::fold` | `map_reduce_with_state(segments·tasks)`, combine `Sums::merge` | both | writes its rows `[(live·segment + group·t)·ROW, … + n·ROW)` of `dst` (by `SendPtr`); folds `Sums` (XOR); scratch: its rows buffer | `roundPass_deterministic`, its layout `passConsecutive` |
| `prover::Round::pass` for `Layer::table` | same | both | same | `roundPass_deterministic` |
| `prover::Layer::skip_sums` | `map_reduce_with_state(rounds·written)`, XOR | XOR reduce | folds `add_mul(skip.get(…), groups[2·row + half])` into its polynomials; scratch: a `SkipBlock`; reads the layer's block | `xorReduce_deterministic` |
| `prover::Layer::pack_products_buckets` | `map_reduce_with_state(n_tasks)`, XOR | XOR reduce | folds the block's weighted payload sums; scratch: payload and row parts; reads the block | `xorReduce_deterministic` |
| `open::slot_slices` (`fold_reduce`) | `fold_reduce((n >> CHUNK_VARS)·slots)`, XOR | XOR reduce | folds `high[chunk]·sum` into its accumulator's slot `slot`; reads the committed steps of its chunk and slot | `xorReduce_deterministic` |
| `open::AtInstance::value` (`fold_reduce`) | `fold_reduce(n / chunk)`, XOR | XOR reduce | folds `eq[t]·sums[t][0]` over its chunk; reads `eq`, `sums` | `xorReduce_deterministic` |
| `open::rows_and_sums` for `open::{closure#1}` | `map_reduce_chunks_mut([rows], [ROW_CHUNK])`, XOR | both, chunks | writes its chunk of rows; folds the products at 0 and infinity of its pairs; reads `row` | `chunksReduce_deterministic` |
| `open::rows_and_sums` for `step_sumcheck` | same | both, chunks | same | `chunksReduce_deterministic` |
| `open::step_sums<1>::{closure#1}` | `map_collect(groups.len())` | disjoint writes, a slot per task | writes group `i`'s `BitFold`; reads the weights; allocates | `stepFolds_deterministic` |
| `open::step_sums<1>::{closure#2}` | `chunks_mut(out, STEP_CHUNK.min(n))` | disjoint writes | adds its blocks' folded sums to its own entries; reads the folds and the committed steps | `stepSums_deterministic` |
| `open::step_sums<2>::{closure#1}` | as `step_sums<1>` | same | same | `stepFolds_deterministic` |
| `open::step_sums<2>::{closure#2}` | as `step_sums<1>` | same | same | `stepSums_deterministic` |

`keccak_gkr`'s `fold_reduce` in `lib.rs` (the instance value of the committed outputs) is not a dispatch site of the pinned prover.

## C11: `lean_vm_core`'s `prover`, `pcs`, `keccak` and `cpu::prove`

No dispatch site: these functions dispatch only through their callees (C7, C8, C10, lane A's, and C1, C6, C9 above).

## What remains

- **The allocator in a claim.** A task that allocates (the `map_collect` sites that build a `Vec` or a map, `map_reduce_with_state`'s per-worker state, `Witness::from_committed`'s inputs, `segments::dispatch`) calls `malloc` and `free` concurrently with the other workers, so the blocks it gets depend on the order of the calls. `DrainSpec` states memory up to the job's renaming of those blocks (`UpToBlocks`, `CommuteUpTo`). Each such site's machine instance supplies its `Same` (from its layout: which words point into the new blocks) and shows that its model does not depend on where the blocks are (`DrainPost.inOrder_model`); the model-level lemmas here are about values, not addresses.
- **From the model to memory.** `g_powers`, `fill_eq_table` and `mle_eval_par` are done but for their trampolines' machine proofs (`ProverAsm/Runtime/GPowersSite.lean`, `ProverAsm/Runtime/Sites/FillEqTableSite.lean`, `ProverAsm/Runtime/Sites/MleEvalParSite.lean`), with their links to their models (`GPowersSite`, `Sites/FillEqTableModel.lean`, `Sites/MleEvalParModel.lean`). Each other lemma is on a model of the task's effect. Its machine instance needs the trampoline's `JobSpec`, with the model's slots read as the bytes the task writes (`Confined`), and `RaceFree` from the footprints above.
- **`segments::dispatch`**: B2.3.
