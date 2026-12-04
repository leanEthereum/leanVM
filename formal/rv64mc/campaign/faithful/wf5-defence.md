# Wave F5 defence: `multilinear_eval::<E>` (`MultilinearEvalEC` at the image)

- **Worktree / branch:** `leanVM-t13b`, `formal/rv64mc-faithful-wf5`, base `11f5f948cf` (faithful head).
- **Brief:** the coordinator's message for wave F5: prove `MultilinearEvalEC` (`Verifier.Multilinear.MultilinearEvalE`, 1009 instructions, 5 callees) at the image, `total` from parts and `total_image`, axiom-pinned; first the map and the cuts with their Python twins (capture, random states with adversarial placements, mutations, liveness with 0 gaps), then a hand-back for an adversarial cut review before any part is proved.
- **Stage:** done: every part proved, `total` and `total_image` at the image, after the proofs' review (`review-wf5-proofs.md`, its fixes B1 and N1 to N5 in one commit). Commits: `f64191d18c` (the cuts), the cut review's fixes (J1 to J5), the parts, `8daa3e99c8` (`total`, `total_image`), `8fb617ce8d` (`inner`), `7a0c6fd938` (`total` and `total_image` without the `InnerGoal` hypothesis).

## What this commit holds

- `campaign/faithful/maps/multilinear_eval_e.md`: the regions, the frame slots, the calls, the cut plan, the charges, the internal stretches of the spread and the inner loop, the lemmas needed, the risks, the dead branches.
- `Rv64mcFaithful/ProofF/Multilinear/MultilinearEvalE/Cut.lean`: `Ctx`, `Fx` (the image facts and callee contracts, one structure the parts take), the Model's intermediate copies `curAt`, `stepAt`, and the cut predicates `HdAt` (111), `TlAt` (138), `PlAt` (161), `InAt` (333), `LtAt` (105), `FnAt` (967), `RetAt` (980), over shared conjuncts `Fr`, `In`, `Sz`, `Fix`, `Ob`, `Hp`, `Pass`, `Pieces`.
- `Rv64mcFaithful/ProofF/Multilinear/MultilinearEvalE/Parts.lean`: eight goals (`EntryGoal`, `HeadGoal`, `TabGoal`, `SpreadGoal`, `InnerGoal`, `LatchGoal`, `FinGoal`, `RetGoal`) in continuation form, and `total_of_parts` proved from them and `Fx`, axiom-pinned (`#guard_msgs`: `propext`, `Classical.choice`, `Quot.sound`).
- `campaign/faithful/contract-fuzz/contracts/f5mle.py` (the twins), `capture_f5mle.py` (capture with them), `wf5_mle.py` (random states, rule 16), `liveness/multilinear_eval_e.args` and `.dead`, and the logs.

## Frozen statements changed

- **`MultilinearEvalEPost` gains `ErrWordOk` on `Err`** (cut review J1, the lead's decision). What: the conjunct `Model.multilinearEvalRust mle pt = none → ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0)` (`Shared/Contracts/Multilinear.lean`), the campaign's policy form (as `MerkleC`, `SumcheckC`, `NextScalarC` state it), not the exact word. Why: the code stores `MultilinearSize` (`0`) at `slot + 8` (label 960), and the three callers that link `multilinear_eval::<E>` (`verify_bus_balance`, `verify_stacked_opening`, `verify_keccak`) forward the error with `?`, so their own `Err` arms' `ErrWordOk` needs it from this contract. Claims: true at every `Err` return (the word is `0 < errVariants = 31`); consumers only gain a conjunct in a hypothesis (no consumer on this branch destructures the post: the contract's users are `MultilinearEvalE/Parts.lean` and modules that take `MultilinearEvalEC` whole). `RetAt` carries the same implication, so `RetGoal` passes it through. Evidence: the twin (`field_f3.MultilinearEvalEC.post`, `f5mle.cut_ret`) checks the word on every `Err`, mutation `mle-ret-errword` (bound `0`) caught; every module importing `Shared/Contracts/Multilinear.lean` rebuilt (below).

## Cut review, round 1 (`review-wf5-mle-cuts.md`)

- **J1** (major): above.
- **J2** (minor): the cut review asked for split points 380, 530, 610, 700, 823 with no stretch over 150 instructions. The proof does otherwise: four stages cut at 485, 666 and 839, so 333 to 485 (152 instructions), 485 to 666 (181), 666 to 839 (173) and 839 to 947 (108), three over 150. Each stage closes within its raised heartbeats (table below), so the finer split was not needed; the map's "Internal stretches" says the same.
- **J3** (minor): `FnAt`'s top bound dropped (`∃ h, AllocAt … (bO :: live)`, as `TlAt`): `FinGoal` frees `bO` and `RetAt` asks no bound, so nothing read it; the twin's `cut_fn` checks `AllocAt` without a top bound.
- **J4** (minor): `wf5_mle.py`'s `table` kind draws `n = 11` too (three table passes, the third at `k = 2` after two frees); the reruns below include it.
- **J5** (minor): the map's dead branches cite only the cuts' length words; none needs `Ob` or a heap bound.

## Decisions

- **The shape of F4.** `eq_kernel` (wave F4, `leanVM-t9`) has the same skeleton: a buffer allocated at entry, passes that each call `Scaler::new`, a table loop through `Scaled::mul` or a plain loop with the product inlined, the table freed at the pass's end. The cuts, `Fx`, `Hp`, the continuation-form goals and `total_of_parts`'s two nested inductions follow F4's `Cut.lean` and `Parts.lean` (frozen there by its cut review), with this function's labels, slots and Model. `MultilinearEvalK` (row 51) is a straight line with nothing called, so only its result's representation (`ResultEAtH`) carries over.
- **Cut points.** One cut per loop head and per join: 111 (the pass head, reached from the entry's jump at 104 and from the latch), 138 (the table loop's head), 161 (the plain spread's start, where the tag test has branched), 333 (the plain inner loop's head), 105 (the latch, the one place both pass kinds rejoin, after the table's free), 967 (the result's read, reached from the latch's exit and from the entry when `n = 0`), 980 (the epilogue, reached from the `Ok` path and from the `Err` path at 959). Each is a point of low liveness on its path (liveness log below).
- **`FnAt` and `RetAt` as separate cuts.** The `Ok` result and the copy's free (967 to 979, one `deallocate`) are entered from two places with different frames (the latch has the prologue's words; the `n = 0` path reaches 967 before most of them are stored, so `FnAt` states registers `s0`, `s1`, `s2`, `a1` and the one slot `0x30` it reads). The epilogue (980) is shared with the `Err` path, which never allocates; `RetAt` states the result (`ResultEAtH` of the Model, both cases) and `AllocAt` with the entry's blocks, which is the scoped post (`live' = live`, drift `0`, and `HeapPost` asks no top bound).
- **The table and the plain passes are separate goals**, as in F4: the table pass (`half >= 256`) calls `Scaled::mul` per step and owns a block; the plain pass inlines the product and owns none. `TlAt` carries `256 <= 2^(n-k-1)`, `PlAt` and `InAt` carry `2^(n-k-1) < 256`; the tag test at 134 decides between them by `Scaler.new`'s rule, which the head gets from `ScalerNewC`. The free at 946 to 958 belongs to `TabGoal`'s last step; `InnerGoal`'s last step takes 946, 947 (the `Plain` tag is not positive) to the latch.
- **The Model's states.** `curAt mle pt k = (pt.take k).foldl mlePass mle` and `stepAt mle pt k i`, the fold of `mleStep (Scaler.new (pt.getD k 0) ((curAt mle pt k).length / 2))` over `range i` from `curAt k`, so that `curAt (k + 1) = (stepAt k half).take half` unfolds `mlePass` directly. Every cut states the copy through `EListAtH (pw bO) (xs.map limbs)` with `xs` the Model list, which pins only the first `|xs|` elements: after a pass the memory past `curAt (k + 1)`'s length is stale (the code truncates without clearing) and nothing reads it.
- **Lengths as numbers.** The registers and slots holding the pass's length and half are stated as `BitVec.ofNat 64 (2 ^ (n - k))` and `2 ^ (n - k - 1)`; the Model's lengths are `List.length`s, bridged by a lemma (`(curAt mle pt k).length = 2^(n - k)` under `Sz`), listed in the map.
- **`bO` fixed for the whole call.** As in F4, `bO` is chosen at the entry's continuation and carried by every cut and goal; the twin identifies it as the call's one new block of `D` bytes and checks it is the same at every visit.
- **Charges.** `D = alignSize (16 t)` at the entry, carried as `Hp (bO :: live) D`. A pass's `Scaler::new` is called at `τ + D`; its stop (`HeapStop` at `τ + D + scalerP`) is at most `multilinearEvalEP t n` above `τ`, since a table pass's half length is at most the first's `t / 2` and a plain pass's `scalerP` is `0`. `TlAt` states only `∃ h, AllocAt … (bT :: bO :: live)` (F4's M2: no part reads a top bound inside a table pass); the free brings the top back under `τ + D` (`Canon.hi_le`, or `Canon.hi_le_top`).
- **Stops.** The entry (the copy's allocation: `halt` at 1001), the head (`Scaler::new`'s own stop) and the table loop (`Scaled::mul`, `deallocate`, which never stop, so its proof will not use it) take `Stops`. The spread, the inner loop, the latch, the result and the return cannot stop: they call nothing that stops (`panic_bounds_check` is never reached).
- **Dead branches** (map, last section): 123 (`half = 0`), 139 and 335 (the loops' bound checks), 966 (the last length `0`): each is refuted by `k < n` and the lengths the cuts state.
- **Callees.** All six have image theorems (`AllocateFirstFit.total_image`, `ScalerNew.total_image`, `Field.ScaledMul.total_image`, `Deallocate.total_image`, `Runtime.Panics.panicBoundsCheck_image`, `Alloc.Halt.halt_image`), so `total_image` will take only environment facts (`hae` and the class mask's word at `d_c8_d07a1b83`); `EqKernelC` is not a callee. They enter as fields of `Fx`, as F4's do.

## Claimed invariants (what the review should attack)

1. Every register and frame slot read on a path out of a cut is pinned by that cut, but `0x1e8` at 161 and 333, dead on purpose (read at 948 only for a positive tag; `PlAt`, `InAt` pin `0x50` to the `Plain` tag `2^64 - 1`).
2. `HdAt k`'s copy is `curAt k`, `TlAt`'s and `InAt`'s are `stepAt k i`, `LtAt k`'s is `curAt (k + 1)`, `FnAt`'s is `curAt n` (one element), and `multilinearEvalRust mle pt = some ((curAt mle pt n).getD 0 0)` under `Sz`.
3. The blocks in use are exactly the entry's plus the copy (plus the table inside a table pass), and at `HdAt`, `PlAt`, `InAt`, `LtAt` the top stays under `τ + D` (`TlAt`, `FnAt`, `RetAt` state none); at `RetAt` they are the entry's.
4. The slot, both slices and the caller's frame are untouched outside `SlotOut` (`Fr`'s `FrameW`), and both slices are read only (`In`).
5. The stop is exactly `HeapStop` at `multilinearEvalEP t n`.
6. Every cut but `RetAt` lies past the size check (`Sz`); `RetAt` is the one cut the `Err` path reaches.

## Evidence

- **Builds.** `lake build Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Parts` (through `lean-slot.sh`, `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`), rc 0, no warning from the new modules; `total_of_parts`'s axiom pin passes. Every module importing `Shared/Contracts/Multilinear.lean` (233, built through their leaves, the same slot settings) rebuilt with the J1 post, rc 0, no error.
- **Capture fuzz** (`run_capture_f5mle_5511.log`): every cut checked at every visit on the 36 fixture traces with one flip each (seed 5511, `--jobs 6`): `72 runs, 558 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, 0 cut failures`, rc 0. The fixtures reach only plain passes, the `Ok` path and `mle-tl` never (the largest table has a half length below `256`), so the table pass, the `Err` path and the stops rest on the random states.
- **Random states** (`run_wf5_mle_5512.log`, 2400 cases, seed 5512): adversarial placements within `Pre` (the slot touching either slice either way, the slot at the caller's `sp`, a slice at `sp` or at the window's end, the slot in a block in use, all three in one block, a slice in the static data, dangling empty slices), heaps with interior holes, `Err` cases (`err_len` 255, `err_n` 114 returns), table passes at 9, 10 and 11 coordinates (155, 65, 70 returns), heaps without room for the copy or the table (205 stops, 21 returns where first fit used an interior hole); overlapping or freed slots built and refused by `Pre` (571). Every cut, the stop against `stop_exact` at `multilinearEvalEP`, the post, the blocks in use, the frame and the exact visit counts per cut; cut visits `mle-fn 1255, mle-hd 6141, mle-in 118245, mle-lt 6025, mle-pl 5530, mle-ret 1624, mle-tl 215040`; last line `rc=0`.
- **Adversarial** (`run_wf5_mle_adv_778.log`, 400 cases, seed 778, `--adv`): one to three pads of 8 to 64 KiB, most freed (the copy and the table in interior holes), `tau` above the top by up to 30000; table passes at 9, 10 and 11 coordinates (79, 35, 43 returns); cut visits `mle-fn 269, mle-hd 1942, mle-in 46159, mle-lt 1937, mle-pl 1655, mle-ret 269, mle-tl 125440`; `rc=0`.
- **Mutations** (`run_wf5_mle_mutation_<m>_5513.log`, 80 cases each, seed 5513), all caught (exit 1), each by the conjunct it mutates (first failure in each log): `mle-hd-model` (`HdAt`'s copy), `mle-tl-cur` (`TlAt`'s `s10`), `mle-tl-cap` (`TlAt`'s `0x50`), `mle-hp-drop` (`TlAt`'s blocks in use), `mle-pl-limb` (`PlAt`'s limbs), `mle-in-piece` (`InAt`'s pieces), `mle-in-idx` (`InAt`'s `0x1d8`), `mle-lt-half` (`LtAt`'s `0x58`), `mle-fn-size` (`FnAt`'s `s2`), `mle-ret-err` (`RetAt`'s `Err` tag, the error cut), `mle-ret-errword` (`RetAt`'s and the post's `ErrWordOk`, bound `0`), `mle-fix-end` (`Fix`), `mle-ob-size` (`Ob`), `mle-sz` (`Sz`), `f3-mle-noapart` (`Pre`: an overlapping slot then passes `Pre`), `f3-stop-P` (the stop: a stop with `Room`).
- **Liveness** (`liveness_multilinear_eval_e.log`, the command in its first line, the arguments in `liveness/multilinear_eval_e.args`): `gaps: 0` at all seven cuts; with `--frees deallocate`, `free pins missing: 0` (both frees have a size from a word the cut pins: the table's capacity copied to `0x50`, the copy's `16 t` in `s2`).
- **Python coverage per conjunct.** Each twin checks every conjunct of its Lean predicate, listed in `contracts/f5mle.py`'s header. The `Err` path, empty slices with dangling pointers, `n >= 64`, table passes, the stops and the overlapping placements come only from `wf5_mle.py`'s constructed states (the fixtures reach only plain passes and the `Ok` path).

## Done

- Every goal of `Parts.lean` is proved: `entry`, `head`, `tab`, `spread`, `inner`, `latch`, `fin`, `ret`; `total` composes them, and `total_image` instantiates `total` at the image. Nothing is left open.

## The inner loop (`InnerGoal`)

- **Template.** `keccak::open`'s inner loop (`ProofF/Keccak/Open/PInner.lean`, `PInnerClose.lean`) is the same inlined `E` product against 24 frame pieces, so the step follows it with this frame's labels and slots. The Model facts are imported, not copied: `row_c0`, `row_c1` (`Keccak/Open/ModelProd`), the class sums `clZ0` to `clZ3` and the masks (`Keccak/Open/ModelCl`), `reverse_net`.
- **Stages.** One step (labels 333 to 947) runs in four executor stages, cut where few registers are live: `inner` (`Inner.lean`, 333 to 485: the elements' limbs, `u`'s low limb's product and its reversed one), `inner_s1` (`InnerS1.lean`, 485 to 666: the low products into the slots, the high limb's products), `inner_s2` (`InnerS2.lean`, 666 to 839: the high product into the slots, the middle product of the limbs' sums and its reversed one), `inner_s3` (`InnerS3.lean`, 839 to the exits: the reversed products completed, Karatsuba, the reduction, element `j` stored by `row_c0`, `row_c1`, the index stepped). Each stage lemma starts from the executor's state at its cut: the stores so far, the dead ones as variables, and the live registers by their values. Within a stage the executor stops where a register holds a whole `clmul_low`, a class sum or a bit reversal, and names it (`total_upd`), so no term grows past one product.
- **`InnerClose.lean`.** The step's end as facts the run leaves: the temporaries `sp + 0x130 .. 0x190` changed (`Sc`), element `j`'s two limbs and the index `2 (j + 1)` stored (`stI`), the Model's step (`stepAt_set`, `newAt`), and `inner_post`, from which `inner_back` gives `InAt` at `j + 1` and `inner_lt` gives `LtAt` after the last step.
- **`InnerTac.lean`.** What the stages share: `in_reads` (the cursors as numbers and the two elements read), `newAt_limbs`, and the macros `in_side`, `in_facts`, `cz_name`, `rev_name`, `rv_rev`, `in_pre`. `in_side`, `cz_name`, `rev_name` and `rv_rev` copy `PInner.lean`'s with this frame's names, since they read local hypothesis names.

## `total` and the image

- **`total`** (`MultilinearEvalE.lean`): `total_of_parts entry head tab spread inner latch fin ret`, over any program holding the template, from the callees' contracts as hypotheses, giving `MultilinearEvalEC env p i need` at `816 ≤ need` (the `0x260` frame over `Scaler::new`'s `208`), the bound `GenF.Needs.Verifier.Multilinear.MultilinearEvalE` states.
- **`total_image`** (`MultilinearEvalEImage.lean`): `total` at `liftProg GenF.fns`, each callee's contract from its image theorem (`AllocateFirstFit.total_image`, `ScalerNew.total_image env hae le_rfl`, `Field.ScaledMul.total_image`, `Deallocate.total_image`, `Runtime.Panics.panicBoundsCheck_image`, `Alloc.Halt.halt_image`). Its hypotheses are env facts only: `hae : env.alloc = AllocEnv.image`, `hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data` (the class mask word, `d_c8_d07a1b83`; the word in `out/genF.elf`'s `.rodata`, with no relocation targeting it), and `hn : 816 ≤ need`. The same `hd` appears in `Dot`, `IndexMle`, `MultilinearEvalK`, `PolyEval`, `EqEval`, `EqAboveImage` and `SubspaceRoots`.

## Heartbeats

Every raise is per declaration (`set_option ... in`), about 1.5 times the measured use, none near 1M. Measured with `#count_heartbeats` under `Elab.async false`, in the commit that added each:

| declaration | measured | raised to |
| --- | --- | --- |
| `seg1` (`Entry.lean`) | 350553 | 530000 |
| `head` (`Head.lean`) | 257316 | 390000 |
| `spread` (`Spread.lean`) | 238170 | 360000 |
| `inner` (`Inner.lean`) | 515641 | 780000 |
| `inner_s3` (`InnerS3.lean`) | 429263 | 650000 |

At the default: `step` 63933, `seg3` 173463, `tab` 57525, `tl_wins` 88887, `free` 35663, `inner_s1` 117450, `inner_s2` 130304, `inner_post` 43180, `in_reads` 25013. `inner`, `inner_s1`, `inner_s2` and `inner_s3` also raise `maxRecDepth` (the stage's long symbolic run builds terms deeper than the default limit).

## Proofs' evidence

- **Build.** `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1 bash campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalEImage`, rc 0 after the review fixes (every `MultilinearEvalE` module rebuilt), with no warning from a `MultilinearEvalE` module.
- **Axioms.** The `#guard_msgs` pins of `entry`, `head`, `tab`, `spread`, `inner`, `latch`, `fin`, `ret`, `total` and `total_image` each give `[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide`, `admit` or `unsafe` in the new files.
- **Statements.** No file under `Shared/` changed after the J1 commit, nor `Cut.lean` or `Parts.lean`.

## Budget at every stop and allocation site

| site | inequality | facts that give it |
| --- | --- | --- |
| entry, the copy's `alloc` (`halt` stop) | `¬ Room τ D → ¬ Room τ (multilinearEvalEP t n)` | `D ≤ multilinearEvalEP t n` once the sizes pass |
| entry, the copy's `alloc` (success) | `g'.hi ≤ τ + D` | `alloc_site`, with `g.hi ≤ τ` from `HeapPre` |
| head, `Scaler::new` called | `HeapPre (bO :: live)` at `τ + D` | `HdAt`'s `Hp (bO :: live) D`, kept through the `0x40`, `0x48` stores (`hd0_w3`) |
| head, `Scaler::new`'s stop | `Room τ P → Room (τ + D) (scalerP half)` | `room_tr`: a table pass has `256 ≤ half ≤ t / 2`, so `P = D + alignSize (16 · 1408)`; a plain pass has `scalerP = 0` and `D ≤ P` |
| head, plain arm | `h'.hi ≤ τ + D` | `ExtendClaims.hi_after` with `scalerP = 0` (`PlAt`'s `Hp D`) |
| head, table arm | none | `TlAt` states no top bound |
| table step, `Scaled::mul` | none | no allocation, no stop |
| table free, `deallocate` | never stops; `h'.hi ≤ τ + D` after | `free_contract`; `Canon.hi_le` with every block's stop under `τ + D` (`bO` by `Ob`, the entry's by `Canon.stop_le_hi` and `g.hi ≤ τ`), else `Canon.hi_le_top` |
| spread, inner | none | no call; `Hp` kept by the frame (`Hp.keepS`) |
| result, `deallocate` of the copy | never stops | `free_contract` |

## Parts (wave F5 parts worker, continuation note)

Proved and committed, each axiom-pinned to `[propext, Classical.choice, Quot.sound]`, no `sorry`:

- `Ret.lean` (`ret`, RetGoal), `Latch.lean` (`latch`, LatchGoal), `Fin.lean` (`fin`, FinGoal), all at the default heartbeats; shared helpers in `Common.lean` (frame offsets, `fr_side`, `Fr.keep`, `In.keep`, `slot_at`, `slot_not_wr`, `elist_frame`, `curAt_succ`, `curAt_length`, `mle_full`).
- `Entry.lean` (`entry`, EntryGoal): `chk` (the size check fails exactly off `Sz`), `err_ret` (the `Err` path to `RetAt`, `ErrWordOk` from the stored `0`), `seg1` (prologue, size check, allocation by `alloc_site`; the `halt` stop by `alloc_site_err` and `galloc_none_not_room`), `step` (one copied element, `elist_push`), the copy loop as an induction on `t - j`, `seg3` (prologue words, to `FnAt` for `n = 0` or `HdAt 0`). Heartbeats measured with `#count_heartbeats` under `Elab.async false`: `seg1` 350553 (raised to 530000), `step` 63933, `seg3` 173463 (default).

Budget arithmetic checked at each stop and allocation site so far (coordinator's request): the `halt` stop needs `¬ Room τ D → ¬ Room τ (multilinearEvalEP t n)`, which holds since the sizes pass there and the peak is at least `D`; the allocation's `Hp … D` comes from `alloc_site`'s `g'.hi ≤ τ + D` with `g.hi ≤ τ` from `HeapPre`. Both are stated. For the head (not yet proved): `Scaler::new` at `τ + D` needs `Hp (bO :: live) D` (stated by `HdAt`) and, for its stop, `Room τ P → Room (τ + D) (scalerP half)`, which holds since a table pass's half `2^(n-k-1) ≥ 256` gives `t / 2 ≥ 256` (so `P = D + tabT`) and a plain pass's `scalerP` is `0`. No cut gap found.

Pitfalls met: `simp only [BitVec.toNat_ofNat]` on a literal near `2^64` (such as `18446744073709551608#64`) leaves a proof the kernel rejects with deep recursion; `toNat_cur` and `toNat_cur8` (in `Entry.lean`) rewrite such cursors with `rw` instead. `exact FrameW.refl _ _` against a store chain times out in `whnf`; `rv_frameTH` proves such frames.

Since then (same worker, second context): `Head.lean` (`head`, HeadGoal) with `Keep.lean`, `Tab.lean` (`tab`, TabGoal: `step_post`, `step_tl`, `step_fat`, `free`), `Spread.lean` (`spread`, SpreadGoal), each axiom-pinned, no `sorry`. Heartbeats (`#count_heartbeats`, `Elab.async false`): `head` 257316 (raised to 390000), `tab` 57525, `tl_wins` 88887, `free` 35663, `spread` 238170 (raised to 360000), `Pass.keepS` 5040; the rest at the default.

Closed since (third context): `InnerGoal`, `total`, `total_image`, described above. The template that was planned for `InnerGoal`: `ProofF/Keccak/Open/PInner.lean` with `PInnerClose.lean`, `ModelProd.lean`, `ModelCl.lean` (this worktree), not F4's eq_kernel: `keccak::open`'s inner loop (labels 1188 to 1801, 614 instructions) is the same inlined `E` product against 24 frame pieces as labels 333 to 945 here (613 instructions), so the port is a relabel (offset 855) and a remap of the frame slots (pieces `0x60 .. 0x118`, masks `0x190 .. 0x1d0`, spills `0x130 .. 0x188`), with `InAt` for `InnerAt`. The step's Model side is `Model.mleStep (Scaler.new r u) cur j` with a `Plain` scaler (`Scaler.mul_new`: `v * r`), `step_limbs`-style. `total` and `total_image`: model on the F4 scratch `wf4/total/EqKernel.lean`, `EqKernelImage.lean` (`hae`, `(0xa0000348#64, 0x8888888888888888#64) ∈ env.data`, `need ≥ 816`).

Pitfalls met in the second context: once a fact the executor uses to close side goals (such as `tl_addrs`'s) is in context before `rv_symTH`, it tries `omega` on every side goal, which made `tab` cost more than ten times as much; keep such facts out and pass them as terms (`tl_wins`). `exact hcode` against a store chain's `.code` times out, and `simp only [MachineState.code_setMem]` inside `fr_side` hits `maxRecDepth` on long chains: rewrite `noCodeAt` through the stores with `Lprog.RiscV.noCodeAt_setMem` (`sp_side` in `Spread.lean`). After `total_upd r`, `rw [Tactic.rf_set_<r>]` puts the register file back in `rf` form; without it every later write nests an `updReg` and the run times out.
