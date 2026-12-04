# Wave F4 defence: `eq_kernel` (`EqKernelC` at the image)

- **Worktree / branch:** `leanVM-t9`, `formal/rv64mc-faithful-wf4`, base `3a02cf9178`.
- **Brief:** the coordinator's message for wave F4: prove `EqKernelC` (`Verifier.Multilinear.EqKernel`, 1012 instructions) at the image, `total` from parts and `total_image`, axiom-pinned; first the map and the cuts with their Python twins, then a hand-back for an adversarial cut review before any part is proved.
- **Stage:** all seven parts, `total` and `total_image` proved and axiom-pinned (`entry` in `45407912e6`, `11501de060`; `head` in `5bda71267e`; `tab` in `0419bfa26e`, with `1d487c2364`; `spread` in `6998004caa`; `inner` in `909c10b93a`, `3aefe77aca`, `f30374f7e4`; `latch` in `523c293f17`; `ret` in `98042e0634`; `total` and `total_image` in `b709012442`); ready for proof review. The sections below the parts record the cut stage as it was.

## What this commit holds

- `campaign/faithful/maps/eq_kernel.md`: the regions, the frame slots, the calls, the cut plan, the charges, the internal stretches of the inner loop, the lemmas needed, the risks, the dead branches.
- `Rv64mcFaithful/ProofF/Multilinear/EqKernel/Cut.lean`: `Ctx`, `Fx` (the image facts and callee contracts, one structure the parts take), the Model's intermediate buffers `init`, `outAt`, `stepAt`, and the cut predicates `HdAt` (116), `TlAt` (150), `PlAt` (180), `InAt` (357), `LtAt` (110), `RetAt` (982), over shared conjuncts `Fr`, `In`, `Fix`, `Masks`, `Ob`, `Hp`, `Pass`, `Pieces`.
- `Rv64mcFaithful/ProofF/Multilinear/EqKernel/Parts.lean`: seven goals (`EntryGoal`, `HeadGoal`, `TabGoal`, `SpreadGoal`, `InnerGoal`, `LatchGoal`, `RetGoal`) in continuation form, and `total_of_parts` proved from them and `Fx`, axiom-pinned (`#guard_msgs`: `propext`, `Classical.choice`, `Quot.sound`).
- `campaign/faithful/contract-fuzz/contracts/f4ek.py` (the twins), `capture_f4ek.py` (capture with them), `wf4_eq_kernel.py` (random states, rule 16), and the logs.

## Decisions

- **Cut points.** One cut per loop head and per join: 116 (pass head, after the latch's jump and the entry's), 150 (the table loop's head), 180 (the plain spread's start, where the tag test has branched), 357 (the plain inner loop's head), 110 (the latch, the one place both pass kinds rejoin), 982 (the epilogue, reached from `n = 0` at 67 and from the latch). Each is a point of low liveness on its path (liveness log below).
- **The table and the plain passes are separate goals.** The table pass (`2^k >= 256`, so `k >= 8`) calls `Scaled::mul` per element and owns a block; the plain pass inlines the product and owns none. `TlAt` carries `8 <= k`, `PlAt` and `InAt` carry `k < 8`; the tag test at 145 decides between them by `Scaler.new`'s rule, which the head proves from `ScalerNewC`.
- **The plain spread is its own goal.** 180 to 356 writes 24 pieces of `r` and three widened masks; `InAt` names each as an explicit `getMem` equality (`Pieces`) rather than reusing `pieces` from `RingSwitch2/Defs` or `Keccak/Open/Cuts`, which would import an unrelated part's tree. Proposal for the lead: move `pieces` to `Shared/` so the three copies become one (deferred by the coordinator to the post-merge dedup pass).
- **Charges.** `D = eqKernelD n` is charged at the entry (the buffer is allocated before any pass) and carried as `Hp (bO :: live) D`. A table pass's `Scaler::new` is called at `tau + D`, so its stop (at `tau + D + tabT`) is `HeapStop` at `eqKernelP n` from `tau`; the free at 167 to 179 brings the top back under `tau + D` by `Canon.hi_le` (`Canon.hi_le_top` when `tau + D` passes the heap's top). So the stops are charged `D + tabT` exactly when a table pass runs (`n >= 9`), which is `eqKernelP n`; `D` otherwise. Since the cut review (M2), `TlAt` states only `∃ h, AllocAt … (bT :: bO :: live)`, no top bound: no part read the bound `D + tabT`, and proving it in `HeadGoal` would have needed `PostRel.hi_le` with a case split for nothing.
- **Stops.** Only the entry (the buffer's allocation, `capacity_overflow` for `n` of 59 to 63), the head (`Scaler::new`'s own stop) and the table loop take `Stops` as a premise (`TabGoal` may use it; `Scaled::mul` and `deallocate` never stop, so its proof will not). The plain spread, the inner loop, the latch and the return cannot stop: they call nothing.
- **Dead branches** (`slice_index_fail` at 119, `panic_fmt` at 121, `k > 59` at 134): each is refuted by `k < n` and a bound on `n` from the successful allocation. At the image the bound is `n <= 26` (`Ob`'s `addr + 16 * 2^n <= alloc.top` with `alloc.top <= 0x78000000`, from `Fx.win`'s `heapEnd_le` or `Fx.hae`). `head` refutes the three checks from `k < n <= 26` (`n_le`); `entry` needs only `n <= 58`, which keeps `16 * 2^n` below `2^64`.
- **Callees without an image theorem** become fields of `Fx` (`hN : ScalerNewC nN`, `hM : ScaledMulC nM`, `hD : DeallocSpecTC 80`, ...); `total_image` will discharge them from `ScalerNew.total_image`, `Field.ScaledMul.total_image` and the allocator's image theorems.

## Claimed invariants (what the review should attack)

1. Every register and frame slot read on a path out of a cut is pinned by that cut (liveness: 0 gaps).
2. `HdAt bO k`'s buffer is `outAt pt k`, `TlAt`'s and `InAt`'s are `stepAt pt k j`, `LtAt`'s is `outAt pt (k+1)`, and `outAt pt n = eqKernelRust pt`.
3. The blocks in use are exactly the entry's plus the buffer (plus the table inside a table pass), and outside a table pass the top stays under `tau + D`.
4. The slot, the point and the caller's frame are untouched outside `SlotOut` (`Fr`'s `FrameW`), and the point is read only (`In`).
5. The stop is exactly `HeapStop` at `eqKernelP n`.

## Evidence

- **Builds.** `lake build` of `Cut` and `Parts` (through `lean-slot.sh`), rc 0; `total_of_parts`'s axiom pin passes.
- **Capture fuzz** (`run_capture_f4ek_4401.log`): every cut checked at every visit on the 36 fixture traces with one flip each (seed 4401); fixtures reach `n` up to 12, so table passes run.
- **Random states** (`run_wf4_eq_kernel_4402.log`, 2400 cases, seed 4402): adversarial placements within `Pre` (the slot and the point touching both ways, the slot at the caller's `sp`, the point at `sp` or at the stack window's end, the slot in a block in use, both in one block, the point in the static data, a dangling empty point), heaps with interior holes, points of 59 to 63 and 27 to 58 coordinates, heaps without room for the buffer or for the table; every cut, the stop against `stop_exact` at `eqKernelP n`, the post, the blocks in use, the top, the frame and the visit counts (`RetAt` once, `HdAt` and `LtAt` once per coordinate, `PlAt` once per plain pass, `TlAt` `2^k` times per table pass). Overlapping or freed slots are built and must fail `Pre`.
- **Mutations** (`run_wf4_eq_kernel_mutation_*_4403.log`, 60 cases each), all caught (rc 1): `ek-fix-end`, `ek-hd-model`, `ek-tl-top`, `ek-tl-cap`, `ek-in-piece`, `ek-in-cursor`, `ek-lt-k`, `ek-ret-bufs`, `ek-pl-limb` (one per cut predicate), `f3-eqk-P` and `f3-stop-P` (the stop), `f3-eqk-noapart` (`Pre`). A first `ek-tl-cap` compared `0x168` with the table's length word, which equals its capacity (`Scaler::new` allocates exactly 1408), so it was an equivalent mutation and went uncaught; it now compares with the pointer word.
- **Liveness** (`liveness_eq_kernel.log`): `gaps: 0` at all six cuts; with `--frees deallocate`, `free pins missing: 0`.
- **A driver correction.** The random-state driver first failed a `noroom` case at `n = 0` that returned: first fit placed the 16-byte buffer in an interior hole below the top, which `Room` (about the top) does not see. The contract allows a return there (a stop is required only to be without `Room`, never the reverse), so the driver now requires a stop only where the buffer cannot fit at all (`n >= 27`).

## Parts proved while the cut review runs (coordinator's go-ahead: the parts the review is unlikely to change)

- **`RetGoal`** (`EqKernel/Ret.lean`, `ret`): the epilogue's thirteen loads and `ret` by `rv_symTH`; the post's `HeapPost` from `RetAt`'s `Hp` with `live' = bO :: live` (`PostRel`: the one new block ends by `τ + D`; `FreshBufs`: `[bO]`, fresh), the point from `In` (the epilogue stores nothing). Axiom-pinned.
- **`LatchGoal`** (`EqKernel/Latch.lean`, `latch`): `rv_symTH … stop [1964, 232]`; the branch's equality of the stepped cursor with the end is `k + 1 = n` (`cur_eq_iff`, from `k < n < 64`). At the end, `RetAt` from `Ob`'s header and `outAt pt n = eqKernelRust pt` (`outAt_full`, `evec_of`); otherwise `HdAt (k + 1)` with `s8`, `s9` stepped (`cur_succ`). Axiom-pinned.
- **`HeadGoal`** (`EqKernel/Head.lean`, `head`; `EqKernel/HeadKeep.lean`): `rv_symTH … stop [300, 360, 334, 1994, 2006]` with `Scaler::new`'s contract at `τ + D` and the blocks `bO :: live`. The three checks are refuted from `k < n ≤ 26` (`n_le`, from `Ob` and the image's heap top). `Scaler::new`'s stop is `eq_kernel`'s (`room_tr`: its table, charged only where `2^k ≥ 256`, so `n ≥ 9`, is within `eqKernelP n - eqKernelD n`). The head's write set `HdW` (the stack below the frame, the frame's `0x40 .. 0x170` and `0x1a0 .. 0x1b8`, the allocator's static, the heap outside `bO :: live`) contains `Scaler::new`'s and the three stores; `hd_keep` keeps the saves, the point (`KeptH`), `Fix`, the header (`SlotH`) and the buffer (inside `bO`). A plain scaler gives `PlAt` (`Hp` by `hi_after`, the drift `0`), a table its one fresh block `bT` and `TlAt` at `j = 0`; each arm refutes the other by the tag word (`-1` against a capacity below `2^60`). Axiom-pinned.
- `EqKernel/Common.lean`: the entry's facts, the frame's offsets, `fr_side`, the Model buffers' lengths, `outAt_full`, `evec_of`. Neither part changed a cut.
- `pieces` stays as `InAt`'s explicit `getMem` lines (coordinator: the move to `Shared/` waits for the post-merge dedup pass).

## Cut review minors (review froze the cuts at fdf1f09e5c, no blocker)

- **M1.** `hdat` is now `(L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data`, the form of `Clmul.total_image`.
- **M2 (applied).** `TlAt` drops its unused `D` and its top bound on `tabT`: the free at the table pass's end gets `LtAt`'s bound from `Ob` and the entry's through `Canon.hi_le` (or `Canon.hi_le_top` where `τ + D` exceeds the heap's top), so the bound was never read. `def tabT` stays in the frozen `Cut.lean`, though no goal or proof names it any more (only `Parts.lean`'s doc comment does); removing it is left to the later dedup pass, as the frozen file is not changed here. The random-state driver's `ek-tl-top` mutation tested only the dropped bound and is removed with its log.
- **M3.** The split points for `SpreadGoal` (about label 242), the inner loop (357 to 535, at about 476) and the tail (812 to 981, near 874 to 900) are private to the parts' files and do not touch `Cut.lean`; each part's proof is kept under about 150 instructions per declaration that way.
- **M4.** The twin's `Hp` check now also requires the allocator's used word to equal the sum of the live blocks' sizes (`hp_ok` in `contracts/f4ek.py`). Not done: a walk of the hole list itself against the live set.
- **M5.** The liveness command, with `--exact-args`, `--arity`, `--sret`, `--site-args`, `--ret`, `--saved` and `--span`, is in `liveness/eq_kernel.args` and in the first line of `liveness_eq_kernel.log` (rerun: `gaps: 0`, `free pins missing: 0`).
- **M6.** New mutations (`run_wf4_eq_kernel_mutation_<m>_4403.log`), all caught: `ek-ob-len` (`Ob`), `ek-masks` (the masks), `ek-hp-drop` (`Hp`'s live set), `ek-tl-s6` and `ek-tl-tab` (`TlAt`'s cursor and table contents), `ek-in-68` (`InAt`'s slot 0x68; 0x158, 0x108 and 0x160 go through the same `InAt` check and were not mutated one by one), `ek-pl-a6` (`PlAt`'s `a6`; `t1` was not mutated separately).
- **M7.** The reviewer's placements (interior holes with freed pads, `τ` above the list's `hi`) are the driver's `--adv` mode: `run_wf4_eq_kernel_adv_777.log`, 400 cases, rc 0.
- **M8.** At the image the bound is `n ≤ 26` (`Ob`'s buffer of `16 · 2^n` bytes lies below the heap's top, at most `0x78000000`). `head` uses that bound (`n_le`) to refute its three checks; `entry` uses only `n ≤ 58`, which keeps `16 · 2^n` below `2^64`.
- **Reruns after the minors.** Capture (`run_capture_f4ek_4401.log`): 72 runs, 783 calls, 0 failures. Random states (`run_wf4_eq_kernel_4402.log`, 2400 cases): rc 0. Adversarial (`run_wf4_eq_kernel_adv_777.log`): rc 0.

## The proof stage (`EntryGoal`, `InnerGoal`, `total`, `total_image`)

- **`EntryGoal`** (`EqKernel/Entry.lean`, `entry`): `seg1` (labels 0 to 50: the capacity check, the allocation), `seg2` (to 60: `memset`, the last element zeroed), `seg3` (to 109: the header, `out[0] = ONE`, the masks). `seg3` runs once to both exits; the `n = 0` exit is closed in place, the `n ≠ 0` exit by `seg3_hd`, stated over the run's registers and memory as two definitions (`s3R`, `s3M`, transcribed from the run's final state) and proved from `s3_ew` (the run's sixteen stores inside `EW`, once instead of five times), `s3_static`, `seg3_a` (`Fr`, `In`, `Fix`, `Ob`) and `seg3_b` (the cursor, `out[0]`, `Hp`). The data word's static fact is proved over the six-store prefix the slot `0x198` reads, not over the whole run (`static_data` against `s3_static`'s memory recursed without end).
- **`InnerGoal`** (`EqKernel/Inner*.lean`): `inner` (357 to 536), `inner_b` (536), `inner_c`, `inner_c2` (684, 726), `inner_d` (874: the middle product and the reduction, to 965), `inner_e` (965: the four stores, to 979), `inner_f` (979: the loop's test, to `inner_next` or `inner_last`), `fr_e`. Three changes took `inner_d`'s single declaration (both exits in one run) under the bound: the product `h = v · r` reaches `inner_e` as a pair `(h0, h1)` with `hh : Model.eMul … = (h0, h1)`, so the executor's `omega` (`arithProve`, which reads every fact of the context) never sees the field terms (the run alone fell from about 4.1M to 0.5M); the 24 pieces are cleared before the run and the weight's facts derived after it; the frame, buffer and register facts are proved once, before the test, as `inner_f`'s hypotheses (the test runs on an opaque state), and the frame by `fr_e` over arbitrary stored values with no context but the five address facts (in the run's context `rv_frameTH` alone cost about 7M).
- **`total`** (`Multilinear/EqKernel.lean`): `total_of_parts` with the seven parts; the `Fx` fields from the hypotheses, as `MultilinearEvalE.total`.
- **`total_image`** (`Multilinear/EqKernelImage.lean`): every callee contract from its image theorem (`Alloc.Halt.capacity_overflow_image`, `AllocateFirstFit.total_image`, `Mem.Memset.memsetH_image`, `ScalerNew.total_image`, `Field.ScaledMul.total_image`, `Alloc.Deallocate.total_image`, `Runtime.Panics.sliceIndexFail_image`, `Alloc.Halt.panic_fmt_image`, `Alloc.Halt.halt_image`), the template and `wf` from `GenF.Verifier.Multilinear.EqKernel`, the allocator's static address by `wf.d_ALLOCATOR`. **Hypotheses:** `env : EnvH`, `hae : env.alloc = AllocEnv.image`, `hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data`, `752 ≤ need` (`GenF.Needs`' value). `hd` checked against the map: `EqKernel`'s link has `d_c8_d07a1b83.addr = 0xa0000348`, and the word at `0xa0000348` in `out/genF.elf` is `0x8888888888888888` (read from the ELF's load segment). These are the same two env facts as `MultilinearEvalE.total_image`, `EqAbove.total_image` and `Powers.total_image`.

### Heartbeats (measured with `#count_heartbeats in` under `Elab.async false`; raises at about 1.5x, a reason comment each)

| declaration | measured | raise |
| --- | --- | --- |
| `inner` | 241089 | 360000 |
| `inner_b` | 105681 | none |
| `inner_c2` | 99392 | none |
| `inner_c` | 23422 | none |
| `inner_d` (before: 7261698, both exits) | 43353 | none |
| `inner_e` | 898009 | 1350000 |
| `fr_e` | 676690 | 1020000 |
| `inner_f` | 9343 | none |
| `seg1` | 241904 | 365000 |
| `seg2` | 77009 | none |
| `s3_ew` | 697454 | 1050000 |
| `s3_static` | 5411 | none |
| `seg3_a` | 586957 | 880000 |
| `seg3_b` | 189003 | 290000 (margin over the default) |
| `seg3_hd` | 283 | none |
| `seg3` (before: 4.86M) | 892546 | 1340000 |
| `head` | 67647 | none |
| `tab` | 209353 | 320000 |
| `spread` | 214950 | 320000 (added after the proof review: over the default under `Elab.async false`) |

No declaration of `Entry` or `Inner*` is above 1M; no `maxHeartbeats 0` is left. The proof review measured the rest: every other declaration of `Head`, `Tab`, `Spread`, `Latch`, `Ret`, `Common` and the `Keep` files is under 50000.

### Evidence

- `lake build` through `lean-slot.sh` of `EqKernel.Entry`, `EqKernel.Inner` and `Multilinear.EqKernelImage` (which builds `Multilinear.EqKernel`): rc 0 each, no warnings from the new files (the package's linters are errors).
- Axioms: `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `entry`, `inner`, `total` and `total_image`; no `sorry`.
- No edit to `Cut.lean`, `Parts.lean` or `Shared/`.

## Open

- Proof review. Golf candidates: `seg3`'s `n = 0` exit repeats `ew_frame` five times over its run (it fits under 1M as is); `fr_e`'s cost is the `first` over four `omega` cases per store.
