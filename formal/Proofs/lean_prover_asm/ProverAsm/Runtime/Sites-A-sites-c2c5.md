# The thread pool's dispatch sites of lane A: the commitment (C2 to C5)

This page lists the dispatch trampolines of the pinned `x86v3clmul` prover (`formal/Bridge/rustc_prover/`) that belong to C2 (`keccak256`), C3 (`fiat_shamir_prover`), C4 (`pcs::ntt`) and C5 (`pcs::merkle`, `pcs::ood`): ten of the 68, all in C3 and C4. It follows lane B's `Sites.md`: for each site the dispatch, the schema that makes it deterministic, what a task writes and reads (from the Rust source), and the model-level lemma, in `ProverAsm/Runtime/Sites/Commit/`.

The schemas:

- **Owned slots** (`Commit/Owned.lean`): slot `p` belongs to task `own p` or to none, and task `t` sets each slot it owns to `G v p`, the new state read at `p` (`ownEff`). If `G` at an owned slot reads only its own task's slots and unowned ones (`Reads`), every tiling and order sets each owned slot of a task below `n` to `G v` (`owned_deterministic`). Lane B's `mapRange` gives each slot a function of its own old value; the NTT's tasks read the rows they write, so they need this one. `Reads` comes from a finer key that determines the owner (`ReadsKey.reads`, `ReadsKey.comp_reads`): a layer keeps each row's butterfly partners in the row's block and its residue (`partner_block`, `partner_residue`, `layers_readsKey`).
- **Disjoint writes** and **`find_first`**: lane B's `chunks_deterministic`, `slots_deterministic` and `findFirst_deterministic`.

A task's scratch (`with_scratch`, a thread-local buffer, and its `Stream` of non-temporal stores, fenced when the task's region drops) is dead after the task.

## C2: `keccak256`

No dispatch site. `keccak256::first_nonce` runs inside the grind's tasks (C3), and the leaf hash (`LeafHasher::hash`, `hash_many_from_state_uninit`) inside the Merkle builder's absorbs (C5), both on data their task alone reads or writes.

## C3: `fiat_shamir_prover`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `FiatShamirState::grind::{closure#1}::{closure#0}` (`parallel::find_first`'s closure) | `find_first(window, \|i\| batch(w + i).is_some())` per window `w` of `(0..BATCHES).step_by(window)`, `window = (1 << (bits.min(26) - 2)).div_ceil(BATCH).min(BATCHES)` (`lib.rs:150-153`), from `bits = 10` | `find_first`, then the windows in order | `fetch_min`s its first passing batch into the shared word; reads the template `base` (`lib.rs:139-145`) | `grindPool_findNonceM` (`findFirst_answer`, `findMapWindows_eq`, `grindWindowSize_dvd`, `grindPool_eq`) |

Each window's `find_first` answers the first batch of its window that holds a passing nonce, whatever its tiling and order; a window is `2^(min bits 26 - 8)` batches, which divides `BATCHES = 2^19`, so the windows in order are the sequential scan of every batch (`grindNonce`), which `grindNonce_eq` takes to the specification's `findNonceM`. Below `10` bits the scan runs on the calling thread.

## C4: `pcs::ntt`

| Site (trampoline) | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `DeepPass::in_place::{closure#0}` | `chunks_mut(words, num_ntts << log_task)` (`deep.rs:114`) | owned slots, rows by their block of `2^log_task` | runs layers `deep_start..log_d` on its own rows in place, or (`defer`) in scratch, writing nothing; hands them to the sink (`deep.rs:120-127`) | `deepInPlace_deterministic`, `deepPass_deterministic` |
| `DeepPass::with_message::{closure#1}` | `for_each_chunk(1 << outer)` (`deep.rs:66`) | owned slots, a constant `G` | writes its `task_len` words at `task · task_len` (by `SendPtr`, `deep.rs:89`), the deep layers of the message's replicas built in scratch; reads the message; hands them to the sink (`deep.rs:83-84`) | `deepMessage_deterministic` |
| `GatheredPass::run::{closure#0}` | `for_each_chunk(step / batch)` (`gathered.rs:131`) | owned slots, rows by window block and residue modulo `step` | writes the rows of residues `[t·batch, (t + 1)·batch)` of every block of the window (by `SendPtr`, `gathered.rs:244`, `gathered.rs:257`), layers `layer..layer + g` of the source; reads those rows, or the message's (`Source::Rows`, `Lanes`, read only), or the window's first block at those residues (`Source::InPlace`, written last) | `gathered_deterministic`, `inPlaceSrc_reads`, `residue_covered` |
| `source::replicate::{closure#1}` | `for_each(chunks · replicas)` (`source.rs:86`) | owned slots, a constant `G` | writes chunk `t / replicas` of replica `t % replicas`, none for replica `0` in place (by `SendPtr`, `source.rs:98`); reads the message, or replica `0`, which no task writes | `replicate_deterministic` |
| `openings::Rebuild::run::{closure#0}` | `for_each_chunk((1 << log_step) / BATCH)` (`openings.rs:180`) | owned slots, a constant `G` | writes rows `[t·BATCH, (t + 1)·BATCH)` of every queried sub-block of `built` (by `SendPtr`, `openings.rs:213`); reads the lane-major message | `rebuild_deterministic` |
| `stage::transpose_lane_major::{closure#0}` | `chunks_mut(out, tile_rows · row_words)` (`stage.rs:64`) | disjoint writes, chunks | writes its tile's words; reads the message's lanes | `transposeLaneMajor_deterministic` |
| `openings::built_rows` for `finished_rows<rows::{closure#0}>` (`Codeword::BeforeDeep`) | `chunks_mut(parts, 1)` (`openings.rs:48`) | disjoint writes, a slot per task | writes part `i`'s rows (its `dst`); reads its positions and the kept sub-block | `builtRows_deterministic` |
| `openings::built_rows` for `finished_rows<rows::{closure#2}>` (`Codeword::Nothing`) | same | same | same, the sub-block from `Rebuild`'s output | `builtRows_deterministic` |
| `AdditiveNttF64::hand_over::{closure#0}` | `chunks_mut(words, num_ntts << log_handover_rows)` (`encode.rs:257`) | none: writes nothing | hands its rows to the sink | none: the Merkle builder's encodes never reach it (`ProverAsm.Model.Merkle.Plan.plan_blocks`); `whir_ntt_ext`'s sink does nothing |

**Chunking by the thread count.** `Plan::log_handover_rows` (`plan.rs:98`) and `par_log` (`plan.rs:124`), so `deep_start` and `log_task`, depend on `num_threads()`. The lemmas take them as parameters: the deep pass reads only its tasks' blocks since `log_task ≥ log_d - deep_start` for every thread count (`logSub_le_logTask`), so it is the deep layers for every pool size (`deepPass_deterministic`), and the gathered passes are layers `start..deep_start` for every split. Which layers a pass runs changes with the pool size, not what the transform computes (`ProverAsm.Model.Ntt`'s `runLayers` over the whole domain).

The trampolines `whir_induce::transpose_forward_ntt_sparse_ext::{closure#1, closure#3}` are C10's.

## C5: `pcs::merkle`, `pcs::ood`

No dispatch of their own: `MerkleBuilder::absorb_all` (`merkle.rs:145`) is a test's, and `ood_sample` evaluates through `mle_eval_par` (`ood.rs:20`), C1's site (`mleEvalPar_deterministic`, `Sites.md`).

| Site | Dispatch | Schema | A task writes / reads | Lemma |
| --- | --- | --- | --- | --- |
| `MerkleBuilder::absorb`, as the deep pass's sink (`whir.rs:146`, `whir.rs:239`) | the deep pass's (`deep.rs:66`, `deep.rs:114`), one or two dispatches (`encode_lane_major`'s halves of the cosets) | its own: any order of whole absorbs | claims its block (`Progress::claim`, `merkle.rs:267`: `OnceLock::get_or_init`, `AtomicBool::swap`); writes its leaves or cut tops and its subtree (`Nodes::level_mut` by `SendPtr`, `merkle.rs:211`, `merkle.rs:112`, `climb` `merkle.rs:222`); counts its unit (`arrive`'s `fetch_add`, `merkle.rs:288`), and the unit's last arrival climbs the unit, reading the nodes the other arrivals wrote (`complete`, `merkle.rs:125`) | `merkleDeep_finish` (`tasks_perm`, `absorbOrder_perm`, the model's `absorbAll_finish`) |

Every tiling and order of a dispatch runs each of its tasks once, so the dispatches, whose windows cover the blocks once, absorb a permutation of the blocks, and the `Complete` model takes every permutation to `buildTreeM`'s root and nodes.

## What remains

- **The Merkle sink is linearizable, not race-free.** Concurrent deep claims share the builder: the last arrival at a unit reads nodes that other claims wrote, synchronized by `fetch_add`'s `AcqRel` (`merkle.rs:287-289`). `Commit/MerkleInterleave/` models an absorb as atomic steps (`absorbStep`: the block's own node writes, `complete`'s climbs, each unit's `fetch_add`) and proves the claims `Linearizable` (`Ctx.model_linearizable`, `Pre` the start of a dispatch, `Same` equality; the machine's claims through `Ctx.sim_linearizableL` and `merkle_obligations`): every interleaving of the workers' steps ends with the builder of the claims run whole in index order, which is `absorbAll` over the dispatch's blocks (`Ctx.interleaved_absorbAll`), and a dispatch over every block of a new builder finishes to `buildTreeM`'s tree (`Ctx.interleaved_finish`). The proof is an invariant over every reachable configuration (`Inv`: the written nodes and the units' counts exactly, each group's status as ghost state) kept by every step (`Inv.begin`, `Inv.climb`, `Inv.arrive`), which fixes the builder once no task holds a group (`Inv.builder_eq`). Its memory-model assumption is `TCB-runtime.md`'s: the counters' lock-prefixed RMWs are totally ordered, and each read of another claim's nodes (the unit's climb by its last arrival, `merkle.rs:125-141`) follows that claim's release. A dispatch's end is the next dispatch's start, with the dispatch's blocks begun and every other block still at its first step (`Ctx.interleaved_run`), so `encode_lane_major`'s two dispatches over disjoint halves of the blocks finish to `buildTreeM`'s tree (`Ctx.interleaved_finish₂`).
- **From the model to memory**, as for lane B's sites: each lemma is on a model of the task's effect, and its machine instance needs the trampoline's `JobSpec`, the task's rows read as the bytes it writes (`Confined`), `RaceFree` from the footprints above, and the per-task proof that a task computes `G` (a gathered task's group transform with the global twiddles, a deep task's sub-blocks, the in-place first block written last). The non-temporal stores of `with_message`, `GatheredPass::run`, `Rebuild::run` and `transpose_lane_major` need their `sfence` before the claim ends.
