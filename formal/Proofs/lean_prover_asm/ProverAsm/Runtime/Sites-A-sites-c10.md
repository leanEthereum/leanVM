# The thread pool's dispatch sites of C10

C10 is `pcs::whir`, `whir_induce`, `whir_lanes`, `ring_switch` and `stack_open` (with `stack_open::basis`). Its sixteen dispatch trampolines in the pinned `x86v3clmul` prover are listed below in the format of `Sites.md`, with the lemmas of `ProverAsm/Runtime/Sites/Whir.lean`. `open_batch_mixed_whir_stacked` (`stack_open.rs`) has no dispatch of its own: it dispatches through the sites below. `inner_product_base_ext`'s `map_reduce` (`whir.rs:52`) and `fold_ext_elems_naive`'s `map_collect` (`ring_switch.rs:199`, `cfg(test)`) are not dispatch sites of the pinned prover.

Every combine is XOR on words: `F192`'s addition, `Acc8`'s `^=` on a pair (`CommOp.prod` of two `commOp_xor`), `xor_accs` on `[F192; 64]` (`CommOp.pi`). It uses the schema of **slots with one owner** (`Sites/Owner.lean`: `ownerOf`, `ownerOf_deterministic`, an instance of `mapOwn_deterministic`), for tasks whose slots are scattered rather than a range. Slot `j` belongs to the task `owner j`, so disjointness holds by construction, and a site proves that its owner function says which task writes each address (`stageOwner_iff`, `keptOwner_iff`).

## `pcs::whir`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `whir::glue<2>::{closure#0}` (in `chunks_mut`) | `chunks_mut(w, recommended_chunk_size(w.len()))`, `whir.rs:573` | disjoint writes, chunks | adds `Σ scalar · b_new[j]` to its entries `w[j]`; reads `pending`'s two weights at its range (`whir.rs:577`) | `glue_deterministic` |
| `whir::fold_lsb::{closure#0}::{closure#0}` | `chunks_mut(out, ROUND_CHUNK = 2048)`, `whir.rs:496` | disjoint writes, chunks | writes `out[j] = interp(x[2j], x[2j+1], r)` for its chunk; reads `x[2·2048·i ..]` (`whir.rs:497`) | `foldLsb_deterministic` |
| `whir::accumulate_msg_chunks<fold_and_msg_lsb::{closure#0}>` | `map_reduce_chunks_mut([nf, nb], [2048; 2])`, `whir.rs:472` (from `whir.rs:433`) | both, chunks | writes chunk `t` of `nf` and of `nb` (the folds of `f`'s and `b`'s pairs, by streaming stores fenced at the task's end); folds its `(u_0, u_2)` into its worker's `(Acc8, Acc8)` by XOR; reads `f`, `b` at `[2·2048·t, …)` (`whir.rs:395-422`) | `foldAndMsg_deterministic` (the two tables as one slot of pairs) |
| `whir::round_msg_lsb::{closure#0,1,2}` (`map_reduce`) | `map_reduce(n.div_ceil(2048), zero, dots, add)`, `whir.rs:368` | XOR reduce | folds `adjacent_dots(f[at], b[at])` of its chunk into its worker's pair; reads `f`, `b` (`whir.rs:356-363`) | `roundMsg_deterministic` |
| `whir::recursive_prover_with_prepared_basis::{closure#2,3,4}` (`map_reduce`) | `map_reduce(p.len().div_ceil(2048), ZERO, dot, +)`, `whir.rs:742` | XOR reduce | folds `Σ p[i] · eq[i]` over its chunk; reads `p`, `eq` (`whir.rs:745-748`) | `oodValue_deterministic` |

## `whir_induce`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `induce_basis::{closure#0}::{closure#0}` | `chunks_mut(packed, groups)`, `groups = ⌈n_queries / 8⌉`, `whir_induce.rs:105` | disjoint writes, chunks | writes row `j`'s `groups` `Weights8` of `w_i · high_i(j)`; reads `weights`, `high` (`whir_induce.rs:106-112`) | `inducePacked_deterministic` |
| `induce_basis::{closure#1}::{closure#0}` | `chunks_mut(basis, 1 << lo)`, `whir_induce.rs:119` | disjoint writes, chunks | writes `basis[j · 2^lo + k] = dot(packed row j, low row k)`; reads `packed`, `low` (`whir_induce.rs:120-122`) | `induceBasis_deterministic` |
| `transpose_forward_ntt_sparse_ext::{closure#1}` | `for_each_chunk(occupied.len())`, `replicas · rows` windows, `whir_induce.rs:202` | slots with one owner | window `w`, if occupied, writes its `window` elements at `replica · n_keep + (c · rows + row) · strip + s` of `stage` (by `SendPtr`); reads `nonzeros`, `occupied`, the twiddles; allocates its `data` and `transpose_window`'s lists, per claim (`whir_induce.rs:203-217`) | `transposeWindows_deterministic`, its layout `stagePos`, `stageOwner_iff`, `stageOwner_covered` |
| `transpose_forward_ntt_sparse_ext::{closure#3}` | `for_each_chunk(window / strip)`, `whir_induce.rs:239` | slots with one owner | strip `c` writes `kept[r · window + c · strip + s]` for every row `r` (by `SendPtr`, streaming stores fenced at the claim's end); reads `stage`'s occupied strips (pass 1's), `plan`, `ends`, `occupied`; allocates `sum` and `tile`, per claim (`whir_induce.rs:240-267`) | `transposeStrips_deterministic`, its layout `keptPos`, `keptOwner_iff` |

## `whir_lanes`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `fold_lanes::{closure#1}::{closure#0}` | `chunks_mut(out, 8 · CHUNK = 512)`, `whir_lanes.rs:57` | disjoint writes, chunks | writes `out[j] = Σ_l w_l · lane_l[j]` for its 512 words; reads every lane's words `[512c, 512c + 512)` (`whir_lanes.rs:58-66`) | `foldLanes_deterministic` |

## `ring_switch`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `fold_1b_rows::{closure#0,1}`, `xor_accs` (`fold_reduce`) | `fold_reduce(packed_witness.len(), [ZERO; 64], …, xor_accs)`, `ring_switch.rs:166` | XOR reduce, 64 slots | adds `suffix_tensor[i]` to its worker's slot `k` for each set bit `k` of `packed_witness[i]` (`bitRow`); reads both (`ring_switch.rs:170-176`) | `fold1bRows_deterministic` |
| `prove_prepare::{closure#0}` (`map_collect`) | `map_collect(packed_witness.len())`, `ring_switch.rs:411` | disjoint writes, a slot per task | writes `full[y] = eq_lo[y & mask] · eq_hi[y >> shift]`; reads `eq_lo`, `eq_hi` | `eqFull_deterministic` |

## `stack_open::basis`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `equal_blocks::{closure#0}` (`map_collect`) | `map_collect(blocks.len())`, `basis.rs:134` | disjoint writes, a slot per task | writes block `b`'s tag, `b > 0 ∧ block b = block (b − 1)`; reads the two blocks of `stack` | `equalBlocks_deterministic` |
| `Terms::project::{closure#0}` (`map_collect`) | `map_collect(n_lanes · n_ranges)`, `per` and `n_ranges` from `num_threads()`, `basis.rs:186-189` | disjoint writes, a slot per task | writes part `t`, a `Vec` of `n_terms` (allocated), the projection of lane `t / n_ranges` over its blocks `[k · per, min((k + 1) · per, n_blocks))`; reads that lane's words, its `repeats`, the terms; allocates its `Projection` (`basis.rs:190-201`). The dispatcher then sums each lane's parts in order (`basis.rs:203-207`) | `project_deterministic`; the row does not depend on `per`: `rangeFolds_eq` |
| `Terms::lift::{closure#1}::{closure#0}` | `chunks_mut(gs, max(n_patterns, 1))`, `basis.rs:242` | disjoint writes, chunks | writes block `h`'s pattern weights `Σ_c a[c] · γ_c(h)`; reads `a`, `gamma`, `patterns` (`basis.rs:243-246`) | `liftPatterns_deterministic` |
| `Terms::lift::{closure#2}::{closure#0}` | `chunks_mut(b, 1 << low_vars)`, `basis.rs:252` | disjoint writes, chunks | writes block `h`'s words: its live patterns' products, then the ring weights that cover it (`RingWeight::add_chunk`, in its own chunk); reads `gs`, `patterns`, `rings` (`basis.rs:253-273`) | `liftBlocks_deterministic` |

## Sites that need more than a schema

- **`transpose_forward_ntt_sparse_ext`'s two passes** write scattered slots (`SendPtr`), not a range, so they need the owner schema and an address lemma each: `stageOwner_iff` and `keptOwner_iff` prove that the window or strip that writes an address is the one that owns it, and `stageOwner_covered` that pass 1's windows own the whole stage. Pass 2 reads what pass 1 wrote: two dispatches, the first's result is the second's input.
- **`Terms::project`**: its tiling depends on the pool's size (`want = ⌈8 · num_threads / n_lanes⌉`). For a fixed pool, the dispatch is a slot per task. Across pool sizes, the rows agree when a range's part is the sum of its blocks' contributions (`rangeFolds_eq`). That holds of `Projection` (each pattern's `γ_c(h) · Q(h)`, each ring's `Σ e_hi(h) · fold(block h)`, both additive, the run of equal blocks restarted at each range), but is the model's lemma to prove, not the schema's.
- **The allocator in a claim**: `Terms::project` (its `Vec` and `Projection`), and both passes of `transpose_forward_ntt_sparse_ext` (`data`, `sum`, `tile`, `transpose_window`'s lists). As in `Sites.md`, "What remains".
- **Streaming stores**: `accumulate_msg_chunks`'s task and pass 2's claim store with `movnt` and fence in `Stream::drop` before they return, so the machine instance of their `JobSpec` treats the stores as plain once the claim ends.
- **The width of `glue`**: `recommended_chunk_size` depends on the pool's size; each entry's value does not, so far as `add_scaled`'s eight-wide products equal its scalar tail's.

## Rust that a schema does not fit

None. One precondition: `chunks_mut` asserts a positive width (`Chunks::new`), and `induce_basis`'s `groups` is positive only with at least one query, so `inducePacked_deterministic` assumes `0 < groups`; with no query, the Rust panics in the dispatch rather than writing anything. `Terms::lift` guards its width with `max(1)`.
