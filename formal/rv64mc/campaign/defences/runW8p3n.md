# Defence: wave 8, track P3n (bytecode), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3n`.
- Base: `4d996d8c1` (Merge wave 8 track P3m). Head and commits: see the end of this file ("Commits").

## Decision 1: the pairs' `counting_sort` (220) functionally

**What.** `Rv64mc/Proof/Bytecode/CountingSortPairsW.lean`: `PairAt`, `PreF`, `sorted`, `PostF`, `FnT` (functional total, `Stop := AbortStop`), `specW` (windowed partial, `HoldsW`), `ofT` (by `holds_abort_code`), `total : FnT`. `Rv64mc/Proof/Bytecode/CountingSortW.lean`: the model's `countingSortRust` pass by pass in `StartsB`'s terms (`counts_eq`, `prefix_eq`, `starts_eq`, `place_starts`, `place_succ`, `place_all`), generic in the item type, the key and the key count `K`, so that `counting_sort::<usize>` (219) can reuse it. `Rv64mc/Table/BytecodeP8P3n.lean`: `countingSortPairsF : CountingSortPairsW.FnT env (liftProg fns) Idx… Needs…` and `countingSortPairsW : …specW …`, hypotheses `hnext`, `hend` only.

Contract (for every list `ps : List (Word × BitVec 16)`):
- `PreF env ps := CountingSortPairsT.PreT env ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x12).toNat = ps.length ∧ ArrayAt 16 PairAt m (regs .x11) ps`.
- `PostF env ps := ClonePostT env 16 ∧ ArrayAt 16 PairAt m' (vecPtr m' (regs .x10)) (Model.countingSortRust ps 256 (Model.byteKey (regs .x13).toNat))`.
- `Out := SretVecOut`.

**Why.** The brief asks for `FnT` and `specW` by `ofT` over the T proof's cut points. I took `CountingSortPairsB`'s proof (the no-abort one) rather than `CountingSortPairsT`'s, because it already tracks the `starts` block against the keys (`StartsAt`, `cntG`, `preG`, `plcG`) and has the same cut points as T (62, 88, 100, 130, 174). What had to change: (a) `alloc`'s contract is the total `AllocSpecT` (with `AbortStop` by `mono_stop`, as `CountingSortPairsT.tail` does) instead of B's budgeted one, so `CommonB`'s two budget bounds on `NEXT` are gone (`LInv1F`, `LInv2F` are `LInv1B`, `LInv2B` over `Common`); they were only carried, never used, in B's loops and cleared in B's tail; (b) the placing loop's invariant `LInv3F` is `LInv3B` and, for the `j` its `k` determines, `ArrayAt 16 PairAt M P (place key ps 256 j)`; (c) the stop is `AbortStop`. Rejected: a windows-free partial proof (no reuse of the B/T vocabulary), and deriving the result from B (B needs `Fits`, which no partial caller has).

Key facts proved:
- `keyOf_eq`: the code's byte `((w >>> ((a3 <<< 61) >>> 58 &&& 63)) &&& 255).toNat` is `Model.byteKey a3.toNat (w, h)` (`shift_eq`: the shift is `8 a3 % 64`).
- `arr_step`: one placing step (the word store, the halfword store at `+ 8`, the `starts` store below `P`) turns `ArrayAt 16 PairAt M P l` into `… (l.set v x)`.
- `plcG_congr`: `plcG` only reads keys below the item count, so `keyOf` (read from memory) and `fk` (the model's) give the same `starts[k]`.
- In `loop3`: `hvp` (the loaded `starts[key]` is `plcG (fk …) n j (fk … j)`), `hplace` (`place (j+1)` is `place j` set there to `ps[j]`, `place_succ`); at the exit `place n = countingSortRust` (`place_all`). In `tail`: the copy holds `ps` (`hE0`, from `memcpy`'s bytes as B shows), so `place 0`. The empty case: `place [] … 0 = []`.

**Claims.**
1. No existing statement or proof changed: `git diff 4d996d8c1..HEAD --stat` touches only the three new `.lean` files, `README.md` and `notes/status.md`.
2. `PreF` holds at all eight call sites (`group_by_word`, steps 69, 76, 82, 88, 94, 100, 106, 112): `x10 = sp + 0` (so `(regs .x2).toNat ≤ (regs .x10).toNat` with equality), `x11` the pointer loaded from `sp + 8`, `x12` the count `x9` or loaded from `sp + 16`: the vector whose header sits at `sp`, so `ps` is the list its buffer holds (the previous pass's `PostF` gives exactly `ArrayAt 16 PairAt` of it at `vecPtr`, and `ClonePostT`'s `VecT` its length), and `PreT` is what the T and B proofs already required there. `ArrayAt 16 PairAt m (regs .x11) ps` with `(regs .x12).toNat = ps.length` is met by the list read from memory, so the contract is not vacuous.
3. `PostF`'s second conjunct is what `group_by_word`'s next pass needs as `PreF` (same representation, at `vecPtr m' (regs .x10)` with the header at `sp`), and after the eighth pass what its grouping loop reads; the model's `groupByWordRust` folds exactly `countingSortRust pairs 256 (byteKey byte)` for `byte` in `range 8`. The `a3` at the sites is the pass's byte (not checked here; `group_by_word`'s functional proof will).
4. Axioms: `CountingSortPairsW.total`, `BytecodeP8P3n.countingSortPairsF`, `countingSortPairsW`: `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`.
5. One raised `maxHeartbeats`: `loop3`, 365000, comment "`CountingSortPairsB.loop3`'s run with the sorted list's facts carried through each step's three stores."; measured.

**Evidence.**
- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.CountingSortW Rv64mc.Proof.Bytecode.CountingSortPairsW Rv64mc.Table.BytecodeP8P3n` -> `Build completed successfully (5112 jobs).`, rc 0, no warning from these modules (log `runW8p3n/b3.log`).
- Heartbeats: a scratch copy (`CountingSortPairsWHB.lean`, deleted) with `import Mathlib.Util.CountHeartbeats` and `#count_heartbeats in` before `loop3`, run by `campaign/scripts/lean-check.sh` -> `Used 242914 heartbeats, which is greater than the current maximum of 200000.` Set at 365000 (1.50x). `tail` `Used 111266`, `total` `Used 43296` (under the default, not raised).
- Call sites: `python3 campaign/scripts/sites2.py countingSortTU64U16EGroupByWordClosure2` prints eight sites in `Verifier/Bytecode/GroupByWord`, each with `x10 = set (x2 + 0)`, `x11 = load (x2 + 8)`, `x12 = x9` (first) or `load (x2 + 16)`.
- No `sorry`/`axiom`/`native_decide`/`bv_decide`/`implemented_by`: `grep -nE "sorry|axiom |native_decide|bv_decide|implemented_by" Rv64mc/Proof/Bytecode/CountingSortW.lean Rv64mc/Proof/Bytecode/CountingSortPairsW.lean Rv64mc/Table/BytecodeP8P3n.lean` finds only the `#print axioms` lines.
- Line lengths at most 120 characters (checked with a Python character count), no em- or en-dashes.

## Decision 2: `counting_sort::<usize>` (219) functionally

**What.** `Rv64mc/Proof/Bytecode/CountingSortUsizeW.lean`: `PreF`, `sorted`, `PostF`, `FnT`, `specW`, `ofT`, `item_eq`, `keyOf_eq`, `keys_lt`, `sorted_nil`, `wstep`, `exitF`, `loop1`, `loop2`, `loop3`, `tail`, `total`. Instances `countingSortUsizeF`, `countingSortUsizeW` added to `Table/BytecodeP8P3n.lean` (hypotheses `hnext`, `hend`).

Contract (for all `items lens : List Nat`): `PreF env items lens := CountingSortUsizeT.PreT ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ CountingSortUsizeB.ItemsOk m regs ∧ (regs .x12).toNat = items.length ∧ WordsAt m (regs .x11) (items.map ofNat) ∧ (∀ x ∈ items, x < 2^64) ∧ (regs .x15).toNat = lens.length ∧ CountingSortUsize.LensAt m (regs .x14) lens`; `PostF := ClonePostT env 8 ∧ WordsAt m' (vecPtr m' (regs .x10)) ((countingSortRust items (regs .x13).toNat (CountingSortUsize.key lens)).map ofNat)`.

**Why.** Same route as decision 1, from `CountingSortUsizeB.totalE` (the version that already carries the sorted copy's words from `memcpy`'s bytes, `ElemsBelow`): `try_allocate_in` by `TryAllocSpecZT` (total, `AbortStop`, with the zeroed bytes B used; its `Err` branch now reaches `handle_error`, closed by the executor with `AbortStop`), `alloc` by `AllocSpecT`, `CommonB`'s budget bound dropped, `ElemsBelow` replaced by `WordsAt` of `place (key lens) items keys j`. `ItemsOk` is kept in `PreF`: it is B's precondition, so the bounds checks on `members[item]` and `starts[key + 1]` are discharged exactly as in B, and it gives every key below `keys`, which `CountingSortW` needs (`keys_lt`). `keyOf_eq`: the code's `members[item].1.len()` is `lens[items[j]]` through `LensAt` and `CountingSortUsize.addr_len`.

**Claims.**
1. `PreF` at the one call site (`block_members` step 52: `x10 = sp + 0x18`, so `x2 ≤ x10`; `x11` loaded from `sp + 0x20`): `PreT`, the slot and `ItemsOk` are what `CountingSortUsizeB.PreB` (minus `Fits`) already asks there; the lists are the memory's (`WordsAt` and `LensAt` of what the vector and the members hold), so not vacuous. `block_members`'s functional proof must show `ItemsOk`, as its no-abort proof does.
2. `PostF`'s `WordsAt` is the order `block_members`'s take loop reads (`Model.blockMembersRust`'s `order`).
3. Axioms of `CountingSortUsizeW.total`, `countingSortUsizeF`, `countingSortUsizeW`: `[propext, Classical.choice, Quot.sound]`, pinned. No heartbeat raise (all declarations under the default; the check ran with the lakefile's options).

**Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Bytecode/CountingSortUsizeW.lean` -> no error; `lake build Rv64mc.Proof.Bytecode.CountingSortUsizeW Rv64mc.Table.BytecodeP8P3n` -> `Build completed successfully (5248 jobs).`, rc 0 (the only warnings are the pre-existing `module` hints of `Proof/Field/Reverse.lean`, `ESumBlockT.lean`). `python3 campaign/scripts/sites2.py countingSortUsizeBlockMembersClosure0` -> one site, `Verifier/Bytecode/BlockMembers 52`, `x10 = x2 + 0x18`, `x11 = load (x2 + 0x20)`.

## Not done

- `group_by_word` 218, `block_members` 217, `Bytecode::new` 215 (so `BytecodeOk` of `newRust` is not reached), `E::sum` 23, `Bytecode::evaluate` 161: not started, for time. `group_by_word` is the largest (its B proof is over 3000 lines across `GroupByWord{B,Parts,Loop,Grow,Fresh,Grp,Total}B`); the route is the same: its B proof re-run over the total callee contracts with the pairs list carried, the eight passes through `countingSortPairsW` (each pass's `PostF` is the next's `PreF`), the grouping loop against `Model.groupStep`. `block_members` then uses `countingSortUsizeW` (its `ItemsOk` from its B proof) and `group_by_word`'s; `Bytecode::new` composes `is_valid_encoding` (A), `keccak_hash` and `block_members`.

## Where to look hardest

- `LInv3F`'s second conjunct is quantified over `j` with `j + k + 1 = n` rather than reusing `LInv3B`'s existential; check it is re-established at the back edge (`obtain rfl : j' = j + 1`) and at entry (`j = 0`).
- `exitF`'s `ArrayAt` at `vecPtr`: the rewrite chain `sorted, ← place_all, ← hlen, ← hjn` and `hjn` derived from the loop's exit test.
- `CountingSortUsizeW.total`'s hypothesis indices (`hpre_15`..`hpre_23`, `LensAt` arriving split as `hpre_20`, `hpre_21`) and the dropped `Err` bullet: the executor closes `try_allocate_in`'s `Err` branch through `handle_error` with `AbortStop`.
- `PreF`'s `(regs .x2).toNat ≤ (regs .x10).toNat`: used by `item_keep` (the items survive the run); at the sites it is an equality.

## Commits

- `dc3dd31c1` feat(formal): rv64mc the pairs' counting_sort returns the model's counting sort, windowed (item 1, 220)
- `e51cf7717` feat(formal): rv64mc counting_sort::<usize> returns the model's counting sort, windowed (item 1, 219)

Base `4d996d8c1`, head `e51cf7717`.

# P3o (wave 8, track P3o: bytecode, batch 2)

- Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3n`, base `e51cf7717`. Commits listed at the end of this section. Run directory: `runW8p3o/` beside this file (build logs `b*.log`, the sub-agents' rules `AGENT-RULES.md`).

## Decision P3o-1: `group_by_word` (218) functionally

**What.** `Rv64mc/Proof/Bytecode/GroupByWordW/`: `Base` (the model in stages: `scan block j` the pairs of the first `j` words, `passes ps b` the first `b` sorts, `grp ps j` the groups of the first `j` pairs, each with its step equation, and `groupByWord_eq : groupByWordRust block = grp (passes (scan block |block|) 8) |…|`; the groups in memory `MembersF` (word at `B + 32 j`, count at `+ 24`, halfword `t` at `ptr + 2 t`) and `GrpF` (with every positions' buffer but the last's below the last's); the contract `PreF`, `PostF`, `FnT`, `specW`; the cut points' invariants `LInvAF`, `LInvBF`, `Inv132F`, `InvSF`, `LoopBaseF`, `LInvCF`, `InvRetF`), `Scan` (`loopAF`, `loopBF`), `Sorts` (`readPairs`, `csRead`, `sort_res`, `sorts1F`, `sorts2F`), `Grp` (model steps `grp_same`, `grp_new_nil`, `grp_new_ne`; `pair_read`; `GrpF` analogues of `GroupByWordB`'s `grpD_*`), `Parts` (`InvSameF`, `InvNewF`, `same302F`, `new324F`), `Loop` (`loopCF`), `After` (`membersF_keep`, `inner_keep`, `afterSortsF`, `retPartF`), `Total` (`total : FnT`, `ofT`). `Rv64mc/Table/BytecodeP8P3o.lean`: `groupByWordF`, `groupByWordW`, hypotheses `hnext`, `hend` only.

Contract (for every `block : List Word`):
- `PreF env block := GroupByWordT.PreT env ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x12).toNat = block.length ∧ WordsAt m (regs .x11) block`.
- `PostF env block := PostT ∧ (vecLen m' x10).toNat = (groupByWordRust block).length ∧ MembersF m' (vecPtr m' x10) (groupByWordRust block) ∧ ∀ e < len, InnerT env m m' (vecPtr) (vecCap) (vecPtr + 32 e)`.

**Why.** The brief's route: `GroupByWordT`'s parts (total callees: `AllocSpecT`, `DoReserveSpecT`, `GrowOneSpecT`) with the values carried; the grouping loop from `GroupByWordB`'s (which already introduces the loop's entry `M0` and tracks the halfwords, `GrpD`) without its budget. `GrpD` is not reused: its capacity conjunct (`cap ≤ 2 len + 8`) needs a grow's upper bound that the total `GrowOneSpecT` does not give; `GrpF` keeps only the ordering conjunct (needed to keep the other groups' positions across a store into the last group's) and the exact values. `GroupByWordFreshB.totalF` (no-abort freshness) is not used; its `slot_fresh` shape is reused in `inner_keep`.

The pairs' `counting_sort`'s functional contract is quantified over the items; `rv_symT` only uses instantiated contracts and takes the first matching one (`Tactic/SymT.lean`, `specForT`: a contract whose instantiation still has metavariables is skipped), so four calls with four different item lists cannot share one run. `csRead` restates the contract with the items read from memory at the call (`readPairs m x11 x12`), one instantiated contract for all calls; `readPairs_eq` turns each result back into the model's list.

The slot conjunct `x2 ≤ x10` keeps the result's slot (in the caller's stack frame) apart from the block and the pairs (heap) through the frame (`blk_word`, `pair_read`), and makes the result's three stores keep the whole heap (`membersF_keep`, `inner_keep`).

**Claims.**
1. No existing statement or proof changed: `git diff e51cf7717..HEAD --stat` touches only new files, `README.md` and `notes/status.md`.
2. `PreF` at the one call site (`python3 campaign/scripts/sites2.py groupByWord`: `Verifier/Bytecode/BlockMembers 12`, `x10 = x2 + 0`, `x11`, `x12` `block_members`'s own arguments): `PreT` is what the T proof already required there; `x2 ≤ x10` with equality; `WordsAt` and the length are `block_members`'s own `PreF` (the same conjuncts, `BlockMembersW.PreF := GroupByWordW.PreF`), which `Bytecode::new` supplies from its chunk of the words.
3. `PostF` is what `block_members` reads: the groups' values (its result is their permutation), their counts (the sort's keys) and `InnerT` (the positions survive the takes).
4. The model's three stages compose to `groupByWordRust` (`groupByWord_eq`, by unfolding); the code's grouping step is `Model.groupStep` (`grp_same`, `grp_new_nil`, `grp_new_ne`). No spec found false.
5. Axioms: `GroupByWordW.total`, `BytecodeP8P3o.groupByWordF`, `groupByWordW`: `[propext, Classical.choice, Quot.sound]`, pinned.
6. Heartbeat raises, each measured by `#count_heartbeats in` in a deleted scratch copy: `loopBF` 433437 (650000), `sorts1F` 861390 (1300000), `sorts2F` 1314329 (1975000), `same302F` 321231 (500000), `new324F` 750901 (1150000), `loopCF` 1300297 (2000000). `loopAF` 99463, `retPartF` 77919 (default).

**Evidence.** `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.GroupByWordW.Total Rv64mc.Table.BytecodeP8P3o` -> rc 0 (`runW8p3o/b4.log`), no warning from these modules. `grep -nE "sorry|admit|axiom |native_decide|bv_decide|implemented_by"` over the new files: only `#print axioms` lines. Line lengths at most 120, no dashes (Python check).

**Where to look hardest.** `csRead` (the ghost read at the call: its `PreF`'s last two conjuncts are trivial by construction, so the restated contract is exactly as strong as `FnT` at the memory's list); `sort_res`'s chaining (the next call's `x11`, `x12` loaded from the header the previous call's `PostF` describes); `LInvCF`'s `grp ps (|ps| - (k + 1))` re-established at the back edge in `Parts`; `InvSF`'s freshness conjunct (from each sort's `ClonePostT` freshness and the frames' `NEXT` monotonicity).

**Two-sidedness (the coordinator's rule for the completeness theorem).** `group_by_word`, `block_members` and `E::sum` have no `Err` return: every return writes the Model's value (their only other ends are aborts, `AbortStop`), so their posts are already equalities on every return path. `Bytecode::new`'s `PostF` states `ResultBytecodeAt (Model.newRust ws)`, which is two-sided: `none` is the `Err` tag, `some bc` the `Ok` tag (any but the niche) with `bc`.

## Decision P3o-2: `<E>::sum` (23) functionally

**What.** `Rv64mc/Proof/Field/ESumBlocksW.lean` (`Block`, `bval`, `terms`, `acc`, `acc_succ`, `acc_len`, `ZipData`, `PreF`, `PostF`, `SumFnT`, `specW`, `ofT`, `blockData_keep`, `LInv`, `loop_ok`, `total`), `Rv64mc/Table/FieldP8P3o.lean` (`eSumBlocksF`, `eSumBlocksW`, hypothesis the clmul table). `PreF := ESumBlocksT.SumPreT ∧ ZipData` (blocks from the zip's index: each `ESumBlockW.BlockData` and length word, `hw.length = blocks.length`, the high weights `EListAt` from the index, the low weights through the capture with their length word and ownership); `PostF`: `a0`, `a1` the limbs of `Model.eSum (zipWith (fun b w => eMul w (bval lw b)) blocks hw)`.

**Why.** `ESumBlockW`'s pattern (function 24) one level up: `ESumBlocksT.loop_ok` re-run carrying the partial sum, the block value's ghost-quantified contract instantiated per block before each run, `E::mul` functional (`EMul.Post`) rather than dropped.

**Claims.** `SumPreT` is what `EvaluateT` proves at the call; `ZipData` is owed by `Bytecode::evaluate` (161): the blocks' values from `Spec.Walk.BytecodeAt.blocks` and the weights from `eq_kernel`'s results (`EvaluateT`/`EvaluateB` carry only `VecT`/`BlocksW` today, so 161's functional proof must carry them to the call). The order of the product (weight first) is the code's. Axioms pinned `[propext, Classical.choice, Quot.sound]`. One raise: `loop_ok` 278897 measured, limit 420000. Evidence: `lake build Rv64mc.Table.FieldP8P3o` rc 0 (`runW8p3o/b5.log`).

## Decision P3o-3: `block_members` (217) functionally

**What.** `Rv64mc/Proof/Bytecode/BlockMembersW/`: `Base` (`PreF := GroupByWordW.PreF`; `PostF := PostT ∧ len = |blockMembersRust block| ∧ MembersF m' ptr (blockMembersRust block) ∧ BlockMembersB.PosFresh env m m' ptr len`; `FnT`, `specW`, `ofT`), `Model` (`takeStep`, `acc`, `bm_eq`, `orderOf`, `grp_pos`, `grp_le`, `bm_length`), `Mems` (`MemsAt`, `memsAt_step`, `membersF_of`, `ret_members`), `Sort` (`csRead`, `part46W`, `loop41W`), `Parts` (`retPartW`, `loop83W`), `Total` (`gwRead`, `total`). Table: `BytecodeP8P3o.blockMembersF`, `blockMembersW` (hypotheses `hnext`, `hend`).

**Why.** `BlockMembersB`'s route over total callees (no budget: its `L` bounds set to `2^64`); the placing loop's memory follows the model's `takeStep` exactly, a repeated take included, so no proof that the order has no repeats is needed. `ItemsOk` (`CountingSortUsizeW.PreF`, the item below the members' count, the key below `block.length + 1`) is discharged at 219's site from the model: every group of `groupByWordRust block` has between `1` and `block.length` positions (`grp_pos`, `grp_le`), the lens being `group_by_word`'s `PostF` values. The two ghost-quantified callee contracts are restated with their lists read from memory at the call (`gwRead`, `csRead`), as `GroupByWordW.csRead`.

**Claims.** `PreF` at the one site (`Bytecode::new` 103: `x10 = sp + 0x20`, so `x2 ≤ x10`; `x11`, `x12` a chunk of the words) is owed by `Bytecode::new`'s functional proof (the chunk's `WordsAt`). `PostF` is what `Bytecode::new` needs for `BlockAt` (values, counts, `PostT`'s `ElemT` for capacities, `PosFresh` for liveness and for keeping the positions across later chunks). Axioms pinned. Raises: `loop83W` 330200 (500000), `total` 314990 (475000). Evidence: `lake build Rv64mc.Table.BytecodeP8P3o` rc 0 (`runW8p3o/b6.log`).

**Second contract `FnTE` (`BlockMembersW/Empty.lean`).** Found by `Bytecode::new`'s proof: `PostF` says nothing of the result's pointer when its capacity is `0`, but `Spec.Walk.BlockAt`'s `LiveVecAt` needs `Live m' ptr 0` (pointer at most `NEXT`), and empty blocks do occur on valid input (slots `0` to `2` of every instruction are zero, so whole chunks of `2^14` words can be zero). The binary uses the dangling pointer `8`, so the fact holds. A finding against my own first contract, not the spec: `PostE := PostF ∧ EmptyPtr`, `totalE` (same hypotheses; new parts `retPartE`, `part46E` beside the old ones), `FnTE.fnT`; Table `blockMembersFE`. Raise: `totalE` 321455 measured, limit 485000.

## Decision P3o-4: `Bytecode::new` (215) functionally

**What.** `Rv64mc/Proof/Bytecode/BytecodeNewW.lean` (`total`) and `BytecodeNewW/` (`Base`: `PreF`, `PostF`, `FnT`, `specW`, `ofT`, memory lemmas; `Bytes`, `Hash`, `Loop`, `Pass`, `Tail`: the parts after `BytecodeNewT`'s; `Empty`: `bmT_ofE`). Table `Rv64mc/Table/BytecodeP8P3o2.lean`: `bytecodeNewF`, `bytecodeNewW` (hypotheses `hnext`, `hend`, `hd` the keccak tables). `PreF := BytecodeNewT.PreT ∧ (regs .x2).toNat ≤ (regs .x10).toNat`; `PostF := BytecodeNewT.PostT ∧ Spec.Bytecode.New.ResultBytecodeAt env m' (regs .x10) (Model.newRust ws)`.

**Why.** The brief's target: `ResultBytecodeAt` of the Model's `newRust`, from which `Model.newRust_ok` gives `BytecodeOk`. Two-sided: the invalid path proves `newRust ws = none` from the encoding check's verdict (`IsValidEncodingT.specT` states it) and the `Err` tag; the valid path proves the `some` value exactly (tag, length, the 32 IV bytes, every block's `BlockAt`/`MemberAt`/`LiveVecAt`/`HalvesAt` through `chunksW`). `keccak_hash`: total `KeccakHashSafeT` and partial `KeccakHash.specS` combined by `HoldsT.of_holds` at the one call. `block_members` by its second contract `FnTE` (finding recorded under P3o-3).

**Claims.** `PreF` at the one site (`main`, instruction 27: `x10 = sp + 0xe8`, its own frame, so `x2 ≤ x10`); the rest is the T contract's, already discharged there. No raise. Axioms pinned. Evidence: `lake build Rv64mc.Table.BytecodeP8P3o2 Rv64mc.Table.BytecodeP8P3o Rv64mc.Table.FieldP8P3o` rc 0 (`runW8p3o/b7.log`).

## Not done (P3o)

- `Bytecode::evaluate` (161): not started. Its callee `E::sum` (23) is done; what 161 owes 23 is `ZipData` (the blocks' values from `BytecodeAt`, the weights from `eq_kernel`'s functional results), and the result must be related from the `Limbs` model to `Model.evaluateRust`'s `E`.
- The windows-free `New.spec` (class C row text) is not proved; the windowed second contract is.

## Commits (P3o)

- `2cf8bec3d` group_by_word (218); `c709c8a8a` E::sum (23); `7ed658680` block_members (217, with `FnTE`); `3cb62a83a` Bytecode::new (215). Range `e51cf7717..3cb62a83a`.

## Coordinator note (review R1 of P3n and P3o)

Clean. `Bytecode::new` uses `PostE` (`FnTE`, with `EmptyPtr`), not `PostF`. Golf left: `bmT_of` unused, `EmptyPtr` defined twice, `block_members` proved twice (`total`, `totalE`); two linter options off in `GroupByWordW/Loop` and `Parts` without a reason comment; the names `groupByWordF` and `blockMembersW` also exist in `Table/BoolB1d4`.
