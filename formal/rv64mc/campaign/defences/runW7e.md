# Defence: wave 7, track T5 (bytecode), batch 1: `is_valid_encoding_of_a_leanisa_program` (216), `group_by_word` (218) and the groups' representation; `block_members` (217) and `Bytecode::new` (215) not done

Base: 1aee1aa35b. Head: cf92c6c3f.
Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-total-t5-1`.

## Commits

- 191c26087 `feat(formal): is_valid_encoding_of_a_leanisa_program total with its partial verdict (IsValidEncodingT)`
- c8cb01bb8 `feat(formal): group_by_word total over a representation of a block's groups (GroupByWordT, MembersReprT)`
- cf92c6c3f `docs(formal): what Bytecode::new and block_members owe their calls of 216 and 218`

`git diff --name-status 1aee1aa35b HEAD`: `A` for `Proof/Bytecode/{IsValidEncodingT,MembersReprT,GroupByWordPartsT,GroupByWordGrpT,GroupByWordT}.lean` and `Table/BytecodeT7e.lean`; `M` for `README.md` and `notes/total-status.md` only (1974 insertions, 4 deletions).

## Decisions

### D1. `is_valid_encoding_of_a_leanisa_program` (216): safety, then the partial verdict by `of_holds_post`

- **What**: `Rv64mc/Proof/Bytecode/IsValidEncodingT.lean`: `PreT env ws` (the partial `Pre`, `SliceArgs WordsAt` and `Live`, and the slice's pointer at least `0x10000000` and 8-byte aligned), `specT env p i need := ∀ ws, HoldsT env p i need (PreT env ws) (Post ws) (Stop := AbortStop)`; `safe` (Post `True`), `loopS` (the loop by induction on the instructions left, invariant `InvS`, the partial proof's `Inv` without the verdict so far and with the code map kept), `total` (`(safe …).of_holds_post (hpart ws)`). `Table/BytecodeT7e.isValidEncoding`, the partial instance `Table.Bytecode.isValidEncoding` discharged with `Table.Runtime.panicBoundsCheck`.
- **Why**: class A: keep the partial postcondition. A safety-only proof is the partial proof's loop without the functional closers (`close_bad`, `have_ok`); `KInvT` is the precedent. Rejected: porting `ok` itself (its closers `simp_all` over the whole context; with the window facts and `Windows` added they would slow down, and the port gains nothing over `of_holds_post`).
- **Claims**:
  1. `PreT`'s two new conjuncts hold at the one call site: `Bytecode::new` (215) forwards its slice (`x10 := x11`, `x11 := x12`, `sites2.py isValidEncodingOfALeanisaProgram`: only `Verifier/Bytecode/Bytecode/New 16`), and `main` passes `input.words(n)` (`sites2.py new`: `Main 27`), a sub-slice of the input at `INPUT = 0x10000000` (`guest/src/main.rs`), so the pointer is `0x10000000 + 8 k`, aligned. `Bytecode::new`'s own proof has to state and discharge this (not done, D4).
  2. The `need` is the partial spec's (`Spec.Bytecode.IsValidEncoding.need = 160`), which `of_holds_post` requires to be the same on both sides; `Gen.Needs.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram = 160` (`Gen/Needs.lean` line 659), so the `Table` theorem's statement at `Needs…` is the same by `decide`/defeq.
  3. The bounds checks' panics end the path through `Aborts` (`AbortStop`); none is reachable on a valid shape but the executor does not need to know.
  4. `maxHeartbeats 400000` on `loopS`: the default fails, 300000 fails, 400000 passes (runs below).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.IsValidEncodingT Rv64mc.Table.BytecodeT7e` -> `✔ Built Rv64mc.Proof.Bytecode.IsValidEncodingT (29s)`, `✔ Built Rv64mc.Table.BytecodeT7e (1.3s)`, `Build completed successfully (5030 jobs).` Heartbeats: with `maxHeartbeats 300000` on `loopS`, `lake env lean` reports 2 errors; with 400000, 0. Axioms: `total` and `Table.BytecodeT7e.isValidEncoding` pinned to `[propext, Classical.choice, Quot.sound]`.
- **Uses of `Post`**: the verdict `a0 = 1` iff `Model.validEncodingRust ws` is what `Bytecode::new` branches on (`require(...)?`); its safety does not depend on it, its functional contract would.

### D2. The groups' representation: `Proof/Bytecode/MembersReprT.lean`

- **What**: `ElemT env m e` (group at `e`: its positions' `Vec<u16>` at `e + 8` capacity, `e + 16` pointer, `e + 24` length: `BufT env m cap ptr 2`, `cap * 2 < 2^63`, `len ≤ cap`, `ptr % 2 = 0`), `MembersT env m q n := ∀ j < n, ElemT env m (q + 32 j)`, `MembersVecT env m a := VecT env m a 32 ∧ MembersT env m (vecPtr m a) (vecLen m a)`; `ElemT.keep`, `ElemT.empty`, `ElemT.u16s`, `MembersT.zero`, `keep`, `snoc`, `u16sW`, `MembersVecT.keep`.
- **Why**: one statement in terms of `VecReprT` (`BufT`, `VecT`) that `group_by_word`, `block_members`, `Bytecode::new` and `Bytecode::evaluate` share, as the brief asks. It states only what a reader needs (each group's positions in a window and aligned). Apartness of the inner buffers from the outer buffer is not part of it: readers never need it, and `group_by_word`, which stores into them, keeps its own (`GroupByWordPartsT.InnerT`).
- **The `ESumU16T` risk** (`defences/runW6f.md`, "Known risks", first item: `U16sW` asks every pointer even, empty or not): `ElemT` states `ptr % 2 = 0` unconditionally. `group_by_word`'s groups are never empty (each has capacity at least 1 and an allocated, 8-aligned buffer). `block_members` uses `mem::take`, which leaves `Vec::new()`, capacity 0 and pointer `2` (`u16`'s alignment): `ElemT.empty` covers it (`2 % 2 = 0`), so an element taken twice (`block_members` cannot know `order` is a permutation: `CountingSortUsizeT` is safety-only) still satisfies `ElemT`. No correction of `ESumU16T` is needed.
- **What 161 (`Bytecode::evaluate`, track T3) will need from it**: the `Bytecode`'s `blocks` field a `Vec<Vec<(K, Vec<u16>)>>`: `VecT … 24` of the outer vector and, for every block `i`, `MembersVecT env m (blocksPtr + 24 i)`. `ESumBlockT.SumPreT` asks of a block: the iterator's three words (the block's pointer, end, and the weights' header) and, of the elements, `(e - s) % 32 = 0`, a window and 8-byte alignment unless empty, `Owned` (from `VecT`'s `BufT`: below `NEXT`), and `U16sW`, which `MembersT.u16sW` gives (with `NEXT ≤ heapEnd`). Across `Bytecode::new`'s return and everything `verify_execution` does before `evaluate`, T3 carries `MembersVecT` with `MembersVecT.keep` (the outer header's 24 bytes and the elements' `32 n` bytes kept, `NEXT` not lowered), which a callee's `Env.Frame` gives for memory below `NEXT` at the call. So `Bytecode::new`'s post has to give: the blocks' outer `VecT`, `MembersVecT` of each block, and the whole footprint (outer buffer, block buffers; the inner buffers need not be kept, only `NEXT`-monotone) below `NEXT`, i.e. allocated. Nothing else (no values).

### D3. `group_by_word` (218): safety, cut into parts

- **What**: `Proof/Bytecode/GroupByWordPartsT.lean` (contract `PreT`, `PostT`, `SpecT`; parts `loopA`, `loopB`, `sorts1`, `sorts2`, `afterSorts`), `Proof/Bytecode/GroupByWordGrpT.lean` (`Grp`'s transport lemmas `grp_keep`, `grp_set`, `grp_push`, `grp_grown`), `Proof/Bytecode/GroupByWordT.lean` (`retPart`, `same302`, `new324`, `loopC`, `total`); `Table/BytecodeT7e.groupByWord` (open: `env`).
  - `PreT`: the result's slot a caller's (`SretPre`), in a window, 8-byte aligned; the block `BufT env m len ptr 8`.
  - `PostT`: `MembersVecT env m' sret` and the result's buffer fresh unless its capacity is 0. `Out := SretVecOut`, `Stop := AbortStop`.
  - Cuts: 34 (first scan, `LInvA`, measure: words left), 74 (second scan after the first nonzero word, `LInvB`, the pairs' header `PairsHdr` in the frame), 132 (`Inv132`, the pairs a slice), 179 and 227 (`InvS`, between the sorts: the header a `VecT`), 266 (the grouping loop, `LInvC`, measure: pairs left), 302 (`InvSame`), 324 (`InvNew`), 336 (`InvRet`).
  - The grouping loop keeps `GroupsHdr` (the groups' header in the frame) and `Grp env m M B C n`: `n ≤ C`, `C * 32 < 2^63`, `BufT M C B 32`, the buffer fresh unless empty, `MembersT M B n`, and for each group `InnerT` (its positions' buffer, unless empty, fresh since the entry and apart from `[B, B + 32 C)`). `InnerT` is what keeps the groups' headers across a position's store into a group's buffer.
- **Why**: 193 instructions, 8 calls to `counting_sort`, four other callees, three loops and three halfword stores do not fit one executor run or one declaration's budget; cut where the code joins (loop heads and the three join points after a halfword store).
  - **Halfword stores**: the executor has no read-through or frame lemma for `setHalfword` (only `code_setHalfword`), so each run stops right after one (instructions 62, 102, 302, 324) and the goal's memory is rewritten into its doubleword's store (`setHalfword_aligned` where the address is 8-aligned: the pairs' and a new group's; `setHalfword_eq` with `alignToDword` otherwise: a position into a group's buffer, generalized to a fresh word `wa` with `wa.toNat = a - a % 8`). Rejected: adding halfword support to `Tactic/` (forbidden to edit). Reported here as an executor gap.
  - **`InnerT` apartness is either side** (`p + 2 c ≤ B ∨ B + 32 C ≤ p`): a group's buffer allocated before the groups' buffer was last grown lies below it, one allocated after lies above it.
  - **`counting_sort`'s sret is the slot holding its own items' header** (`sp + 0`); the code loads the items' pointer and length into registers first, so `CountingSortPairsT.PreT`'s `BufT` is from the previous result's `VecT` (`pairs_buf`).
- **Claims**:
  1. `PreT` holds at the one call site, `block_members` (217): `sites2.py groupByWord` (from `formal/rv64mc`; see Evidence): the slot is `block_members`' frame, the block its own argument (a chunk of `Bytecode::new`'s slice). `block_members`' proof discharges it (not done, D4).
  2. `PostT` is what `block_members` needs: `VecT` of the members (its `counting_sort` closure reads `members[index].1.len()` at `+ 24`, bounds-checked) and `ElemT` of each group (copied into its result by `mem::take`); the buffer fresh since `block_members`' entry, so `block_members` may write `mem::take`'s zeros into it within its frame.
  3. Every callee's precondition is discharged at its call by the executor or by the lemmas named (no `sorry`): `alloc` (`AllocPre`), `do_reserve_and_handle` (`GrowPreT 8 16` on the pairs' header at `sp`), `counting_sort` ×8 (`PreT`: `BufT` of the pairs), `grow_one` for `u16` (`GrowPreT 2 2` on a group's header at `E + 8`, inside the groups' buffer: `Owned` as below `NEXT`), `grow_one` for `(K, Vec<u16>)` (`GrowPreT 8 32` on the groups' header at `sp`), and the two aborting callees (`Aborts`).
  4. The loops' measures decrease: `loopA`, `loopB` by `Total.loop` on the words left (`x12 / 8`, the cursor's distance to the end); `loopC` by `Total.loop` on the pairs left (`(x21 - x20) / 16 - 1`), each pass advancing `x20` by 16; `same302` and `new324` take the induction hypothesis at `k' < k` and apply it at `k - 1` only when `x20 + 16 ≠ x21` (so `k ≠ 0`).
  5. No existing statement changed: `git diff 1aee1aa35b --stat` lists new files and `README.md`, `notes/total-status.md`.
  6. Heartbeat raises, each with a comment and measured by lowering: `loopB` 400000 (passes; default fails), `sorts1` 1000000 (600000 fails), `sorts2` 1600000 (1000000 fails), `new324` 1500000 (passes; 1000000 not tried after a pass at 1500000 halving 3000000), `loopC` 1000000 (passes, halving 2000000). Two linter options (`unusedTactic`, `unreachableTactic`) off on `new324` and `loopC` only: their window closers are `first` lists over the goals' four offsets, some never needed on a given path.
- **Evidence**: see "Evidence of the build". Call site: `python3 campaign/scripts/sites2.py groupByWord` -> `Verifier/Bytecode/BlockMembers 12`, `x10 Lopn (set (x10) (bin (add) (reg (x2)) (imm 0x0000#64)))` (`x11`, `x12` its own arguments, `?` to the script). Heartbeat measurements: copies of the two files with the lowered values (`loopB` 400000, `sorts1` 600000, `sorts2` 1000000; `new324` 1500000, `loopC` 1000000) under `lake env lean`: `sorts1` -> `timeout ... maximum number of heartbeats (600000)`, `sorts2` -> `timeout ... (1000000)`, the others pass; so `sorts1` stays at 1000000 and `sorts2` at 1600000 (both passed at those values).
- **Who uses which conjunct of `PostT`**: `block_members` (217): `MembersVecT`'s `VecT` (the members' length, read by its closure and its loop, and their buffer, read and written by `mem::take`) and its `MembersT` (each group `ElemT`, carried into the result); the freshness of the buffer for its frame. Nobody else calls 218.

### D4. Not done: `block_members` (217), `Bytecode::new` (215)

- `block_members` (123 instructions): not started (budget). What it needs is in place: `GroupByWordT.SpecT` for its first call, `CountingSortUsizeT.SpecT` (its `PreT` asks the members `BufT … 32`, from `MembersVecT`'s `VecT`), and `MembersReprT` for its result (a `collect` into a fresh buffer of `32`-byte elements; each element copied from a member then `mem::take`: `ElemT.empty` for the member left behind, `ElemT.keep` / a move for the copied one). The `collect` is a `from_iter` over `Map<IntoIter<usize>, …>`: check whether it is inlined or a call (`Gen/Link/Verifier/Bytecode.lean`'s `BlockMembers.Link`).
- `Bytecode::new` (147 instructions): not started (waits on 217). It calls 216 (its `PreT` needs `0x10000000 ≤ ptr`, `ptr % 8 = 0`, `WordsAt`, `Live`: `Bytecode::new`'s own `PreT` must ask them of `main`'s slice, which `main` (track T6) discharges from the input's position), `keccak_hash` over a `collect`ed `Vec<u8>`, and the blocks' `collect` (`chunks(1 << 14).map(block_members)`); its post must give what D2 says 161 needs.

## Evidence of the build

`cd formal/rv64mc && campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.MembersReprT Rv64mc.Proof.Bytecode.GroupByWordPartsT Rv64mc.Proof.Bytecode.GroupByWordGrpT Rv64mc.Proof.Bytecode.GroupByWordT Rv64mc.Table.BytecodeT7e` ->

```
✔ [5183/5194] Built Rv64mc.Proof.Bytecode.MembersReprT (1.6s)
✔ [5185/5194] Built Rv64mc.Proof.Bytecode.IsValidEncodingT (30s)
✔ [5187/5194] Built Rv64mc.Proof.Bytecode.GroupByWordPartsT (155s)
✔ [5189/5194] Built Rv64mc.Proof.Bytecode.GroupByWordGrpT (1.7s)
✔ [5191/5194] Built Rv64mc.Proof.Bytecode.GroupByWordT (123s)
✔ [5193/5194] Built Rv64mc.Table.BytecodeT7e (1.3s)
Build completed successfully (5194 jobs).
```

No warning from the new modules (the build fails on one); the `#guard_msgs` pins of `IsValidEncodingT.total`, `GroupByWordT.total`, `BytecodeT7e.isValidEncoding` and `BytecodeT7e.groupByWord` pass (`[propext, Classical.choice, Quot.sound]`). Forbidden tokens: `grep -n 'sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom'` over the six new files: empty. Lines: every line of the new files at most 120 characters (counted in characters). No em or en dash in the new files, `README.md` or `notes/total-status.md`'s added lines.

## Ledger

- Rows 216 and 218 set to `yes` (modules, `BytecodeT7e.isValidEncoding` with open `none`, `BytecodeT7e.groupByWord` with open `env`); no new environment fact. Summary counts left to the merge.
- Obligations added (callers checked against `cg.json` by the call sites above: 215 is 216's only caller, 217 is 218's only caller): what `Bytecode::new` owes its call of 216 (its slice's pointer bound and alignment, which `main` must give) and what `block_members` owes its call of 218. None struck.

## Invariants of the whole change

- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new files (grep in "Evidence of the build").
- Every new `Table` theorem and `total` pinned with `#guard_msgs in #print axioms` to `[propext, Classical.choice, Quot.sound]`.
- `Tactic/` untouched; no `Gen/` file touched.

## Where to look hardest

- **`InnerT`'s apartness after `grow_one`s** (`GroupByWordGrpT.grp_grown`, `new324`'s `.inl` case; `loopC`'s inner-grow path `hG5`): the claim is that every inner buffer lies below `NEXT` at the time of the outer grow, so below the new outer buffer, and a buffer allocated after the outer buffer lies above it.
- **`setHalfword_eq`'s doubleword**: the store is modelled as an 8-byte `setMem` at `alignToDword a`, which can extend past a group's 2-byte buffer; the proofs only use that `wa` differs from every word of the groups' buffer and the frame's slots, never that bytes past the buffer are unchanged.
- **`retPart`'s `attribute [local irreducible] PostT`**: without it the executor's closer unfolds `PostT` at the return and runs out of heartbeats; `ret_post` proves `PostT` once and the closer uses it as a hypothesis.
- **`PreT` of 216 at 215** (vacuity): the pointer bound `0x10000000 ≤ ptr` must be stated by 215's contract and proved from `main`.
- **Executor gap** (reported, not fixed: `Tactic/` is not to be edited): `rv_symT` has no read-through, frame, `Static` or `NEXT` lemma for `setHalfword`, only its `code`; every halfword store here is handled by stopping after it and rewriting the memory (`setHalfword_aligned`, `setHalfword_eq`). Any later function with a `sh` (or `sw`) store will need the same, or a behaviour-preserving executor addition.

# Batch 2

Base: cf92c6c3f. Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-total-t5-1`. Commits listed at the end of this section.

## D5. `block_members` (217): safety, with `group_by_word`'s postcondition

- **What**: `Proof/Bytecode/BlockMembersPartsT.lean` (`PreT`, `SpecT`, `Mem`, `Common`, `LInv83`; `members_step`, `step_ok`, `retPart`, `loop83`), `Proof/Bytecode/BlockMembersSortT.lean` (`part46`, `LInv41`, `loop41`), `Proof/Bytecode/BlockMembersT.lean` (`saved7`, `saved7_ok`, `hdr_ok`, `total`); `Table/BytecodeT7e2.blockMembers` (open: `env`).
  - `PreT` is `GroupByWordT.PreT`'s body (slot `SretPre`, in a window, 8-aligned; block `BufT … 8`); the post is `GroupByWordT.PostT` itself (`MembersVecT` of the result, its buffer fresh unless capacity 0); `Out := SretVecOut`, `Stop := AbortStop`.
  - Program counters are template positions (label `k` at `2 k`): cuts at 82 (label 41, the order's index loop, `LInv41`, measure: indices left), 92 (label 46, `part46`: `counting_sort`, the size check, `alloc`), 166 (label 83, the placing loop, `LInv83`, measure: items left) and 206 (label 103, the return).
  - Memory between parts: `SavedT.MemOk` with the seven saved slots (`Mem`), the parts' frame facts all from `MemOk.call_at`, `call_below`, `fresh`, `slot`.
- **Why**: the same representation and post as `group_by_word` (D2), so `Bytecode::new` reads one predicate for each block whichever function made it. `mem::take` leaves capacity 0, pointer 2, length 0 in the group (`ElemT.empty`); the copy is `ElemT` with the group's three words read before the take (`members_step`). The groups (`B`), the sorted order (`O`) and the result (`P`) lie one after another below `NEXT` (`LInv83`: `B + 32 N ≤ O`, `O + 8 N ≤ P`, `P + 32 N ≤ NEXT`), from the allocation order (`group_by_word` fresh, then `counting_sort`'s `Fresh`, then `alloc`), which is all a pass's seven stores need to keep the other groups and the elements already placed.
- **Claims**:
  1. `PreT` holds at the one call site: `python3 campaign/scripts/sites2.py blockMembers` -> `Verifier/Bytecode/Bytecode/New 103` only, `x10 := sp + 0x20` (the frame), `x11 := x18`, `x12` set before the preceding `alloc` call; the chunk's `BufT` is 215's to give (new obligation in the ledger; see D6 for whether it is discharged).
  2. Callee preconditions, all discharged in the proof: `group_by_word` (`PreT` from the entry's; closed by the executor), `alloc` (`(N <<< 3).toNat < 2^63` and `(N <<< 5)` from `cap * 32 < 2^63`), `Vec<usize>::reserve` (`ReservePre`, `VecT` of the order's header `(C, P, 0)`, `hdr_ok`), `counting_sort::<usize, …>` (`CountingSortUsizeT.PreT`, closed by the executor from `part46`'s hypotheses: `BufT` of the order (the `alloc`'d block or none), of the groups (fresh or none) and `1 ≤ block.len() + 1 < 2^59` from `hblk : block.len() < 2^58`, which the block's `BufT` gives), `panic_bounds_check` and `handle_error` (`Aborts`). The two former obligations of 217 (rows' text at "Obligations") are struck with this.
  3. The loops' measures decrease: `loop41` and `loop83` by `Total.loop` on the indices or items left, `k ≠ 0` derived from the back edge's branch (`x14 - 8 ≠ 0`, `N ≠ x13 + 1`), the exit giving `k = 0`.
  4. Impossible paths are refuted, not assumed away: the size `N << 5 = 0` with `N ≠ 0` (`part46`, from `N * 32 < 2^63`), and the `x9 = 0` branch taken on a path where `x9 ≠ 0` (entry, both directions).
  5. No `maxHeartbeats` raised, no linter option changed; no existing statement changed (`git diff cf92c6c3f --stat`: four new files, `README.md`, `notes/total-status.md`).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.BlockMembersPartsT Rv64mc.Proof.Bytecode.BlockMembersSortT Rv64mc.Proof.Bytecode.BlockMembersT Rv64mc.Table.BytecodeT7e2` -> `Built … BlockMembersPartsT (18s)`, `BlockMembersSortT (5.2s)`, `BlockMembersT (10s)`, `Table.BytecodeT7e2 (1.3s)`, `Build completed successfully (5202 jobs).` Axioms of `BlockMembersT.total` and `BytecodeT7e2.blockMembers`: `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`). Grep for `sorry|admit|native_decide|bv_decide|implemented_by|^axiom` over the new files: empty; lines at most 120 characters (Python count).
- **Who uses which conjunct of the post**: `Bytecode::new` (215), its only caller: `MembersVecT` of each block (what 161 reads, D2) and the freshness of the buffer (so that the next block's call, whose frame keeps memory below `NEXT` at the call, keeps this block's header words and elements). `Out = SretVecOut` lets 215 keep everything else of its frame and every earlier block across the call.

## D6. A `Bytecode`'s blocks and the bridge to 161: `Proof/Bytecode/BlocksReprT.lean`

- **What**: `BlocksT env m a n` (the `n` headers `24` bytes apart from `a`, each `MembersVecT`), `After m a n K` (each block's elements, unless its capacity is `0`, at or after the `K`-th header's end), `BlocksT.keep`, `BlocksT.keep_after` (kept by a memory that agrees on the `n` headers and on `[a + 24 K, NEXT)`), `MembersVecT.move` (a block header copied from `s` to `d`, its elements kept), `blocksW_of`.
- **Why**: `Bytecode::new`'s post and 161's pre (`EvaluateT.PreT`: `VecT … 24` of the blocks and `ESumBlocksT.BlocksW … 0 n`) meet here. `ESumBlocksT` is not on this branch (it was merged after `cf92c6c3f`), so `blocksW_of` states `BlocksW`'s body verbatim (copied from the coordinator's checkout, `Rv64mc/Proof/Field/ESumBlocksT.lean` lines 44 to 53); after the merge, `BlocksW env m top a 0 n` follows by `blocksW_of h hnx` up to unfolding the definition. Rejected: importing a file from the other branch (not possible without a merge, which the brief forbids).
- **Claims**:
  1. `blocksW_of` needs only `BlocksT` and `NEXT ≤ heapEnd` (the T3 review's note): ownership of each block's elements is `Owned`'s first disjunct (`ptr + 32 len ≤ NEXT`, from `BufT`'s `Live` and `len ≤ cap`), whatever `top` is.
  2. `BlocksT.keep_after` and `MembersVecT.move` are what `Bytecode::new`'s blocks loop needs (D7): across `block_members` (its frame keeps memory below `NEXT` at the call outside the slot) and across the three header stores into the blocks' buffer (outside the earlier headers, below `a + 24 K`, where `After` puts no element).
- **Evidence**: `lake build Rv64mc.Proof.Bytecode.BlocksReprT Rv64mc.Proof.Bytecode.BytecodeNewPartsT` -> `Build completed successfully (4685 jobs).`

## D7. `Bytecode::new` (215): contract and tail proved, not total

- **What**: `Proof/Bytecode/BytecodeNewPartsT.lean`: `PreT env ws` (the result's `64` bytes a caller's, in a window, 8-aligned; `SliceArgs WordsAt m a1 a2 ws`, `Live`, from `0x10000000`, 8-aligned), `PostT` (the first word `-1`, the error's niche, or `VecT … 24` of the blocks, `BlocksT` of them, the buffer fresh unless empty), `SpecT := ∀ ws, HoldsT … (PreT env ws) PostT (SretOut 64) AbortStop` (the shape of 216's `specT`, whose `ws` it passes on), `Mem` (nine saved slots), `Common`, and `tail` (from instruction 238, label 119: `memcpy` of the IV into `sret + 0x20`, the four header stores, the return, `PostT`'s right disjunct from `BlocksT` and `After` at `K` blocks). No `Table` theorem: `total` is not proved.
- **Pre at the call site** (`sites2.py new`: `Main 27`, `main` passes `input.words(n)`): `main` (track T6) owes the slice's `WordsAt`/`Live` (216's own `Pre`) and its position (`INPUT = 0x10000000`, 8-aligned), and the result's 64 bytes in its frame. Recorded in the existing 216 obligation and the new 217 one.
- **Not done, and the plan** (budget: stopped with context left for the defence):
  - The blocks' loop, from instruction 228 (label 114), measure `k` (blocks left minus one): invariant `Common`, `x21 = K = (len + 0x3fff) >> 14`, `x19 = Bk` (fresh, `24 K` bytes, aligned), `x18 = i`, `x20 = Bk + 24 i`, `x11 = slice + 8 * 0x4000 * i`, `x22 = len - 0x4000 i` with `0x4000 k < x22 ≤ 0x4000 (k + 1)`, `BlocksT M Bk i`, `After M Bk i K`. A pass: the chunk `min(x22, 0x4000)` (its `BufT` from the slice's `Live`), `block_members` at `sp + 0x20` (`MemOk.call_at` with `SretVecOut`, below the slots), the three loads and stores into `Bk + 24 i` (`MemOk.fresh`), `BlocksT.keep_after` twice for the earlier blocks and `MembersVecT.move` for block `i`, its `After` from `GroupByWordT.PostT`'s freshness (`NEXT` at the call at least `Bk + 24 K`). The exit `x22 - c = 0` gives `i + 1 = K`, then `tail`.
  - The entry, to instruction 228 or 238 (the error path returns through label 128): `is_valid_encoding_of_a_leanisa_program` with `(IsValidEncodingT.total …) ws` (its `PreT` from `PreT env ws` through the prologue's stack stores, `WordsAt.keep`); the preimage `Vec<u8>` (`alloc(9 + 8 len)`, `Vec<u8>::reserve`, `ReserveSpecT env 1 1`, a no-op as in `block_members`' order), nine byte stores of `TAG` into the fresh block (the executor's `setByte` support is used by `InputDigestT`), `memcpy` of the words to `P + 9` (`CopyPreT`: the destination fresh, the source the slice), `keccak_hash` into `sp + 0` (`HashPreT`: the digest slot in the frame, `OffStack`; the preimage fresh), then `alloc(24 K)` and the loop's first state. Impossible paths to refute: `K = 0` with `len ≠ 0` and the converse (from `len < 2 ^ 28`, the slice's `Live`).
  - `Table` theorem then: `BytecodeT7e2.bytecodeNew` over `IsValidEncodingT` (`BytecodeT7e.isValidEncoding`), `AllocT.reserveU8`, `CopyUseT.memcpy`, `HashT.keccakHashT` (its keccak tables an environment fact, already in the legend), `blockMembers`, `RuntimeT.alloc`, `handleError`.

## Evidence of the build (batch 2)

`campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.BlockMembersPartsT Rv64mc.Proof.Bytecode.BlockMembersSortT Rv64mc.Proof.Bytecode.BlockMembersT Rv64mc.Table.BytecodeT7e2 Rv64mc.Proof.Bytecode.BlocksReprT Rv64mc.Proof.Bytecode.BytecodeNewPartsT`: see the final run below. No warning from the new modules (one fails the build). No raised `maxHeartbeats`, no linter option. Forbidden tokens: none in the six new files. Lines at most 120 characters.

## Ledger (batch 2)

- Row 217 `yes` (`Proof/Bytecode/BlockMembersT, BlockMembersSortT, BlockMembersPartsT`, `BytecodeT7e2.blockMembers`, open `env`); its two obligations (on 219 and 218) struck as discharged.
- New obligation: `Bytecode::new` (215) calling `block_members` (217) at step 103 (`cg.json`: 215 is 217's only caller), with what `BytecodeNewPartsT.SpecT` states for 215.
- Row 215 stays `no`.

## Where to look hardest (batch 2)

- **`members_step`** (`BlockMembersPartsT`): the copy of group `x` into the result's element `j` reads the group's words from `M` (before the take), and the take's three words are read back from `X`; every other group and element is kept by `rd`, whose seven inequalities come from `B + 32 N ≤ O ≤ P` and the 32-byte strides.
- **`part46`'s executor-closed `counting_sort` precondition**: the closer proved `CountingSortUsizeT.PreT` from `hBf` (a disjunction) and `hO`; the groups' `BufT` with `N = 0` is the left disjunct.
- **Impossible branches** in `total` and `part46` are closed by `absurd` on the two branch outcomes or by arithmetic, not by assumption.
- **`blocksW_of`'s statement** must stay `BlocksW`'s body: if `ESumBlocksT.BlocksW` changed after `cf92c6c3f`'s sibling merge, the one-line bridge after the merge will show it.

## Commits (batch 2)

- 135f749bb `feat(formal): block_members total over group_by_word's representation (BlockMembersT)`
- bda7b7964 `feat(formal): a Bytecode's blocks (BlocksReprT) and Bytecode::new's contract and tail (BytecodeNewPartsT)`
- 8a257118d `docs(formal): batch 2 ledger and README for BlocksReprT and BytecodeNewPartsT`

Final build: `lake build` of the six new modules -> `Build completed successfully (5220 jobs).` Head: 8a257118d.

# Batch 3

Base: 8a257118d. Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-total-t5-1`. Commits listed at the end of this section.

## D8. `Bytecode::new` (215) total

- **What**: four new modules over batch 2's `BytecodeNewPartsT` (contract unchanged: `PreT`, `PostT`, `SpecT` as committed in bda7b7964):
  - `Proof/Bytecode/BytecodeNewLoopT.lean`: `LInv114`, `st3`, `pass_ok`, `loop114` (the blocks loop at instruction 228, label 114, `Total.loop` with measure `k` = chunks left after the current one; `through [196]` because label 98 is a backward goto's target).
  - `Proof/Bytecode/BytecodeNewHashT.lean`: `blocks_toNat`, `size24_toNat`, `hashPart` (from instruction 140: `keccak_hash`, `K = (len + 0x3fff) >> 14`, `alloc(24 K)`, then `loop114` from block 0 or, with `K = 0`, `tail`).
  - `Proof/Bytecode/BytecodeNewBytesT.lean`: `mem_byte`, `mem_byteN`, `next_byteN`, `copyPart` (instruction 124: `memcpy` of the `8 len` bytes to `P + 9` unless `len = 0`), `bytesPart` (instruction 82: the header's `P` and `0` read back, the nine `TAG` byte stores).
  - `Proof/Bytecode/BytecodeNewT.lean`: `saved9`, `saved9_ok`, `hdr_ok`, `total` (`rv_autoT … stop [82]`: prologue, `is_valid_encoding_of_a_leanisa_program` through `(hiv ws)`, the error path's return, `alloc(8 len + 9)`, the header `(8 len + 9, P, 0)` at `sp`, `Vec<u8>::reserve`).
  - `Table/BytecodeT7e2.bytecodeNew` (open: `env`, `keccak tables (InData)`), axioms pinned for it and for `BytecodeNewT.total`.
- **Why**: cut at the program counters where the state is simplest (82 after `reserve`, 124 after the byte stores, 140 after the optional `memcpy`, 228 loop head, 238 tail), each part one or two calls, so every executor run stays under the default heartbeats (no `maxHeartbeats` anywhere). The byte stores are a separate part (82 to 124) because the next part needs `Mem` of the stored memory, which `bytesPart` proves on the goal's explicit memory (`repeat'` over `mem_byteN`/`next_byteN`) once the executor has produced it.
- **Claims**:
  1. Every callee precondition is discharged in the proof: `is_valid_encoding` (`PreT env ws` from 215's `PreT` through the prologue, closed by the executor), `alloc` twice (`8 len + 9 < 2^63` and `24 K < 2^63` from `len < 2^28`, which `Live` below `heapEnd ≤ 0x78000000` gives), `reserve` (`ReservePre env 1 1` and `VecT` of the header, from `hdr_ok` and `alloc`'s post), `memcpy` (`CopyPreT false`: no wrap, the destination `P + 9` fresh so apart from the slice below `NEXT` at entry, both off the stack, the destination in the heap window), `keccak_hash` (`HashPreT`: the digest slot `sp` in the stack window, the preimage in a window), `block_members` (closed by the executor: slot `sp + 0x20`, the chunk's `BufT` from `0x10000000 ≤ x11`, alignment and `x11 + 8 c ≤ slice + 8 len ≤ NEXT`), `handle_error` (`Aborts`, through `hstop`). The two obligations at 215 (on 216 and on 217) are struck in the ledger.
  2. `mem_byte`: a byte store whose doubleword is at or above `NEXT` at entry and below `NEXT` now keeps `Mem`. It uses `frame_fresh` (address below `NEXT`), not `MemOk.fresh` (which asks `a + 8 ≤ NEXT`): when `len = 0` the preimage is 9 bytes and its second doubleword `P + 8` straddles `NEXT = P + 9`.
  3. Impossible branches refuted, not assumed: `K = 0` with `len ≠ 0`, `K ≠ 0` with `len = 0` (`hashPart`, from `blocks_toNat`); `x22 - x22 ≠ 0` (`loop114`, short chunk); alloc's `0` result (closed by the executor through `Aborts`).
  4. The loop's measure decreases: on the back edge `x22 - 0x4000 ≠ 0` with `0x4000 k < x22 ≤ 0x4000 (k + 1)` gives `k ≠ 0` and the new bounds for `k - 1`; both exits give `k = 0`, hence `i + 1 = K` and `x18 + 1 = K` for `tail`.
  5. `pass_ok`: across `block_members` (frame: the slot `[top - 96, top - 72)` below the 72 bytes of slots, `MemOk.call_at`) and the three header stores at `Bk + 24 i` (fresh, `MemOk.fresh`): earlier blocks by `BlocksT.keep_after` (memory kept on `[Bk, Bk + 24 i)` and `[Bk + 24 K, NEXT)`), block `i` by `MembersVecT.move` (its elements at or above `NEXT` at the call, which is at least `Bk + 24 K`, so the stores miss them), `After` for block `i` from `GroupByWordT.PostT`'s freshness.
  6. No existing statement changed. `BlockMembersPartsT` gained `preT_eq` (a new `rfl` theorem) and a rewrapped docstring (review t5b2 R1-1, R1-3).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.BlockMembersPartsT Rv64mc.Proof.Bytecode.BytecodeNewLoopT Rv64mc.Proof.Bytecode.BytecodeNewHashT Rv64mc.Proof.Bytecode.BytecodeNewBytesT Rv64mc.Proof.Bytecode.BytecodeNewT Rv64mc.Table.BytecodeT7e2` -> `Build completed successfully (5236 jobs).`, no warning from these modules (module times: LoopT 7.3s, HashT 3.4s, BytesT 4.9s). `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `BytecodeNewT.total` and `BytecodeT7e2.bytecodeNew`. Grep of the changed `.lean` files for `sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats` and en/em dashes: empty. Lines at most 120 characters (Python count).
- **Pre at the call site** (`sites2.py new`: `Main 27`, `x10 := sp + 0xe8`, `x11 := x11 + 8`, `x12 := ` the word at `x11`): owed by `main` (7), new obligation in the ledger.
- **Who uses which conjunct of the post**: `main` (7), the only caller: the first word `-1` (it compares with `-1` right after the call) and, on the other branch, `VecT … 24`, `BlocksT` and the buffer's freshness, which reach 161 (`EvaluateT.PreT`) through `blocksW_of` after `main` moves the header to its own slot. 161's obligation text was updated by the coordinator on the merged branch; not re-edited here.
- **R1-2 (not done)**: adding the `len` word at `+0x18` and the blocks' elements' freshness to `PostT` was skipped: it changes a stated contract for a fact no caller needs (161 needs neither, the coordinator's note), and `main`'s proof would then have to carry more.

## Where to look hardest (batch 3)

- `LInv114`'s `x22` bounds and `hashPart`'s initial state: `0x4000 (K - 1) < len ≤ 0x4000 K` for `K = (len + 0x3fff) / 0x4000`, `len ≠ 0`.
- `copyPart`'s `CopyPreT` closing (the destination window, `OffStack`, non-overlap): the executor closed the non-overlap and no-wrap goals itself once `e9` and `hsh` were in the context; only the window disjunction is closed by hand.
- `bytesPart`'s `simp only [hmP, hm0, BitVec.add_zero] at *` turns the header loads into `P` and `0` in every goal and hypothesis (the executor does not read memory facts of loaded words).

## Ledger (batch 3)

- Row 215 `yes` (`Proof/Bytecode/BytecodeNewT, BytecodeNewBytesT, BytecodeNewHashT, BytecodeNewLoopT, BytecodeNewPartsT`, `BytecodeT7e2.bytecodeNew`, open `env; keccak tables (InData)`).
- Struck: 215's obligations on 216 (step 16) and 217 (step 103). New: `main` (7) calling 215 at step 27.
- README's `Proof/` bullet for the five modules; `Table/` list already had `BytecodeT7e2`.

## Commits (batch 3)

- 8735eba9d docs(formal): Bytecode::new total in the ledger and README; main's obligation on it
- a1a56ca57 feat(formal): Bytecode::new total (BytecodeNewT, BytecodeT7e2.bytecodeNew)
- c46cce496 feat(formal): Bytecode::new's preimage, tag bytes and words (BytecodeNewBytesT)
- f8536935e feat(formal): Bytecode::new from its hash on (BytecodeNewHashT); BlockMembersT.preT_eq, a docstring rewrapped
- afd2f342b feat(formal): Bytecode::new's blocks loop (BytecodeNewLoopT)

Head: 8735eba9d.
