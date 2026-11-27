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
