# Defence: wave 8, track B1d (MainSpecB: bytecode), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b1d`.
- Base `4542d129d`. Head `6bc788633`.
- Commits (oldest first):
  - `d1384d8a8` feat(formal): rv64mc's is_valid_encoding with no abort, at the image
  - `c5ed4bb6d` feat(formal): rv64mc's counting_sort::<(u64, u16)> with no abort, at the image
  - `552d0736c` feat(formal): rv64mc's counting_sort::<usize> with no abort, BytecodeOk, at the image
  - `a0aa4eeea` feat(formal): rv64mc's E::sum over the u16 positions with no abort, at the image
  - `6bc788633` docs(formal): rv64mc track B1d's no-abort rows, README, the counting-sort note

Paths are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | budget | `Table` |
| --- | --- | --- | --- | --- |
| 216 | `is_valid_encoding_of_a_leanisa_program` | `Proof/Bytecode/IsValidEncodingB.total` (`specB`) | 0 | `BoolB1d.isValidEncodingB`, `isValidEncodingW` |
| 220 | `counting_sort::<(u64, u16), _>` | `Proof/Bytecode/CountingSortPairsB.total` (`SpecB`) | `csBudget = 16 n + 2070` | `BoolB1d.countingSortPairsB`, `countingSortPairsW` |
| 219 | `counting_sort::<usize, _>` | `Proof/Bytecode/CountingSortUsizeB.total` (`SpecB`) | `csuBudget = 8 keys + 8 n + 22` | `BoolB1d.countingSortUsizeB`, `countingSortUsizeW` |
| 26 | `E::sum` over the `u16` positions (B1b's not-done item, on this track's vocabulary) | `Proof/Field/ESumU16B.total` (`SumSafeB`) | 0 | `BoolB1d.eSumU16B` |

Vocabulary: `Proof/Bytecode/BytecodeOkB` (`BytecodeOk`, `BytecodeOk.of_valid`, `PositionsOk`, `BlocksOk`), `Proof/Bytecode/StartsB` (counts `cnt`, `below`, the block's states `cntG`, `preG`, `plcG` and their step lemmas, `place_lt`, `StartsAt K`).

Not done: 218 `group_by_word`, 217 `block_members`, 215 `Bytecode::new`, 161 `Bytecode::evaluate` (below).

## Decisions

### D1. `BytecodeOk`, defined once (`Proof/Bytecode/BytecodeOkB`)

- **What.** `BytecodeOk ws := ∃ n, ws.length = 16 n ∧ n.isPowerOfTwo ∧ n ≤ 2^15`; `BytecodeOk.of_valid : Model.validEncodingRust ws = true → ws.length < 2^16 → BytecodeOk ws`. And the struct-side facts `Bytecode::evaluate` needs: `PositionsOk m q n bound` (every position halfword of the `n` 32-byte members from `q` below `bound`, at the offsets `U16sW` uses: pointer `+ 16`, count `+ 24`) and `BlocksOk env m top a n bound := BlocksW … ∧ ∀ j < n, PositionsOk … bound`.
- **Why.** The brief: against `decodeInput`'s and `Bytecode::new`'s checks, so `main`'s decoder invariant can produce it. The length bound is `decodeInput`'s (`maxInputWords = 2^16`); the shape is `is_valid_encoding`'s verdict, which `IsValidEncodingT.total`'s postcondition (`IsValidEncoding.Post`, `r'.x10 = if validEncodingRust ws then 1 else 0`) states, so `Bytecode::new`'s B contract can take it from there. `bound = min(len, 2^14)` is the length of `evaluate`'s `low_weights` (`BLOCK_LOG = 14`).
- **Claims.** The input bound gives `n < 2^12` (the bytecode is at most `2^16 - 1` words); `2^15` is the brief's figure and enough for `u16` positions. Nothing uses `BlocksOk` yet (it is `evaluate`'s and `Bytecode::new`'s, not done); `PositionsOk`'s offsets match `ESumBlockT.U16sW`. `Model.BytecodeOk` (the walk's functional fact) is a different, existing predicate: the new one lives in `Proof.Bytecode.BytecodeOkB`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bytecode/BytecodeOkB.lean` -> `time 2.30 s`, no message.

### D2. `is_valid_encoding` (`IsValidEncodingB`)

- **What.** `specB := ∀ ws, HoldsT … (IsValidEncodingT.PreT env ws) True` (no stop). The total proof's loop invariant `InvS` did not carry the registers the twelve bounds checks read, so `InvB` adds them: `x11 = 16 N` (the length), `x26 = 128 N`, the indices `x13, x7, x14, x31, x8, x16, x17, x5, x6 = s N + j` for slots `7..15`, and the words left `x9, x18, x19 = (15, 14, 13) N - j` for slots `0..2` (read off the prologue, `Gen/Tmpl/.../IsValidEncodingOfALeanisaProgram.lean` labels 14 to 81). The abort branches close by `ab_close` (`ofNat_inj`/`ofNat_le` with explicit bounds), the back edge by `num_close` (`add_ofNat`, `dec_ofNat`), the entry by `num_entry` (`sub_ofNat`, `shl_ofNat`, `mul_ofNat`).
- **Why.** The precondition is the total one unchanged: every index is below the length once the shape checks passed (`n` a power of two, length `16 n`), so no new conjunct is needed. `preB_lower` is `id` (the precondition reads `NEXT`, not the heap's end).
- **Claims.** `maxHeartbeats 800000` on `loopB` (the T proof had `400000`): measured, `400000` and `600000` fail with `(deterministic) timeout at isDefEq`, `800000` passes. `omega` over `% 2^64` terms with this context fails (a spurious counterexample) or recurses, so the closers rewrite with `Nat.mod_eq_of_lt` lemmas stated in a clean context. `rw` followed by its `rfl` and `assumption`/`exact step_off` on the new goal shapes hit `maxRecDepth`; the closers use `exact (lemma …).trans (congrArg _ (by omega))` and come before `assumption`.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Bytecode/IsValidEncodingB.lean` -> `time 41.95 s, peak 4943004 KB`, no message; with `600000`: `error: (deterministic) timeout at isDefEq, maximum number of heartbeats (600000)`.

### D3. `counting_sort::<(u64, u16)>` (`CountingSortPairsB`, `StartsB`)

- **What.** `PreB := PreT ∧ x2 ≤ x10 ∧ Fits csBudget`, `csBudget = 16 n + 2070` (the `starts` block's 2056 bytes and the copy's `16 n`, each `+ 7`). The one abort `Fits` does not refute is the placing loop's bounds check `sorted[starts[k]]`. Each part's invariant carries the block (`StartsAt 256 M S g`) against the keys (`keyOf m regs j`, the byte of item `j`'s word in the entry's memory): after the counting loop `cntG` (word `b + 1` counts key `b`), after the prefix sums `preG` (keys below `b`), in the placing loop `plcG` (keys below `b` plus keys `b` placed). `place_lt`: `below f (f j) n + cnt f (f j) j < n` for `j < n`. `memset`'s byte contract (`MemsetBytesT.MemsetSpecT`) gives the zeroed block (`starts_zero`) and keeps `NEXT` (its `ByteFrame`); `alloc` is taken in its heap-use shape (`BoolB1a.allocW`). `CommonB` adds `NEXT ≤ S + 2056` and `S ≤ NEXT₀ + 7` so the copy's `alloc` sees `Fits`.
- **Why.** `x2 ≤ x10` (the result's slot in a caller's frame) is what keeps the items readable through the run (`item_keep`: the frame's `out` is the slot, which then cannot alias the items) and makes the slot `Placed` for `within`. All eight call sites pass `x2 + 0` (`sites2.py countingSortTU64U16EGroupByWordClosure2`: `GroupByWord` 69, 76, ..., `x10 = x2`).
- **Claims.** The post is the T contract's (`ClonePostT env 16`): the sorted elements are not stated (see Not done, 218). `omega` in `tail` and `total` hit `maxRecDepth` with the callee's heap-use hypothesis (`hret1_19`, over an `updReg` register file) or the budget facts in the context; they are cleared first (`clear hret1_19`, `clear hfit hnB hSB hI_27 hI_28`), and the `Fits` goal of the first `alloc` is closed after rewriting `NEXT` of the prologue's stores (`saved_ok`), in term mode. No `maxHeartbeats`.
- **Evidence.** `lake build Rv64mc.Proof.Bytecode.CountingSortPairsB` passes; `lean-check` -> `time 12.03 s`.

### D4. `counting_sort::<usize>` (`CountingSortUsizeB`)

- **What.** `PreB := PreT ∧ x2 ≤ x10 ∧ ItemsOk ∧ Fits csuBudget`, `ItemsOk m regs := ∀ j < n, item j < members' count ∧ keyOf j < keys` (memory facts at the entry: `itemAt`, `keyOf` the member's length word at `+ 24`). `csuBudget = 8 keys + 8 n + 22`. `try_allocate_in` is taken in its heap-use shape (`BoolB1a2.tryAllocateInW`), whose `TryAllocPost` gives the zeroed block (`init = 1`) and whose `tag = 0` refutes the `Err` branch (`exact hc hret1_19`). The three loops carry `StartsAt keys` as in D3 (`StartsB` now takes the last index `K`). `CommonB`: `NEXT ≤ NEXT₀ + 8 (keys + 1) + 7`.
- **Why.** `ItemsOk` is exactly what the bounds checks on `members[item]`, `starts[key + 1]` and `starts[key]` need; `rv_symT` closes those three abort branches itself from `item_read`'s facts in the context, so only `sorted[starts[key]]` needs the explicit closer (`place_lt`). The caller (`block_members` 52) passes `x10 = x2 + 0x18`, so `x2 ≤ x10`.
- **Claims.** Unused abort closers behind `try` are flagged by the unused-tactic linter, an error under `lake build`; they were removed where `rv_symT` already closed the branch (noted in `notes/total-correctness.md`).
- **Evidence.** `lake build Rv64mc.Proof.Bytecode.CountingSortUsizeB` passes; `lean-check` -> `time 10.98 s`.

### D5. `E::sum` over the `u16` positions (`ESumU16B`)

- **What.** `SumPreB := SumPreT ∧ PosBelow m q ((e - q) / 2) lw` (every halfword from the iterator's pointer below the weights' length); the loop carries `PosBelow m x14 k lw` and steps it (`PosBelow.tail`); the abort branch (`lw ≤ zeroExtend (getHalfword x14)`) closes from `PosBelow`'s first index.
- **Why.** B1b left it not done for want of this track's positions fact; `PositionsOk` gives `PosBelow` for each member. No `within` corollary and no `Placed` conjuncts: its one caller (the block value, 24) allocates nothing after it, and `evaluate`'s own `within` (when proved) holds at every lower heap end with this contract instantiated there.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Field/ESumU16B.lean` -> `time 4.09 s`.

## New `Pre` conjuncts: which call-site fact discharges each

(`python3 campaign/scripts/sites2.py <link>`; owed by the callers' second contracts, all in this track and not done.)

- `isValidEncodingOfALeanisaProgram` (`Bytecode::new` 16): `PreT` unchanged, as the T contract's (the input slice at `0x10000000`, aligned).
- `countingSortTU64U16EGroupByWordClosure2` (`GroupByWord` 69, 76, 82, 88, 94, 100, 106, 112): `x2 ≤ x10` from `x10 = x2`; `Fits csBudget` from `group_by_word`'s budget (`n` its pairs, at most the block's length).
- `countingSortUsizeBlockMembersClosure0` (`BlockMembers` 52): `x2 ≤ x10` from `x10 = x2 + 0x18`; `ItemsOk` from the order vector `(0..members.len())` (every item a member's index) and `group_by_word`'s groups' lengths at most `block.len()` (the key below `keys = block.len() + 1`); `Fits csuBudget` from `block_members`' budget.
- `sumMapIterU16EvaluateCloH33077ef9` (`SumMapIterTKVecU16EEvaluH09540813` 29, the block value): `PosBelow` from the member's `PositionsOk` with `bound` the `low_weights` length.

## New `Post` conjuncts: which caller uses each

- No postcondition changed: each B contract's postcondition is its T contract's. The `...W` corollaries' `NEXT' ≤ NEXT + B` are for `group_by_word` (between its eight sorts and its grouping loop's allocations) and `block_members` (before the members' collect).

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.IsValidEncodingB Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortPairsB Rv64mc.Proof.Bytecode.CountingSortUsizeB Rv64mc.Proof.Bytecode.BytecodeOkB Rv64mc.Proof.Field.ESumU16B Rv64mc.Table.BoolB1d
-> Build completed successfully (5340 jobs).
```

The only warnings in the log are the pre-existing module-system notes (`Proof/Field/Reverse.lean`, `Proof/Field/ESumBlockT.lean`). `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom"` over the new files: empty. One `maxHeartbeats` (D2). No line over 120 characters (Python `len`), no em- or en-dash. Every `total` and every `Table` theorem carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`. `git status` clean.

## Not done

- **218 `group_by_word`.** Not started. Obstacles: (a) the heap budget through its three loops (the filtered collect's growth through `do_reserve_and_handle`, the eight sorts at `16 n + 2070` each, the grouping loop's `alloc(2)` per group and two `grow_one`s) must be added to proofs that already need `maxHeartbeats` up to `1600000` (`GroupByWordPartsT.sorts2`) and take 154 s to build; (b) its callers need a functional postcondition the T contract does not state: every group's position count at most the block's length (for `counting_sort::<usize>`'s `ItemsOk` in `block_members`) and every position below it (for `BlocksOk`). The positions pass through the eight counting sorts, so `CountingSortPairsB`'s postcondition must first be extended with "every output element's `u16` at `+ 8` is an input element's" (the placing loop writes items only; the initial copy is `memcpy`'s).
- **217 `block_members`, 215 `Bytecode::new`.** Wait on 218 (the groups' lengths and positions), and 215 on 217 and `keccak_hash`'s budget.
- **161 `Bytecode::evaluate`.** Not started beyond its inner sum (26, D5). It needs the B contracts of the block value (24, `ESumBlockT`, adding `PositionsOk` and the positions' buffers `Owned`, since `U16sW` gives only `InWin`) and of the blocks' sum (23, `ESumBlocksT`, adding `BlocksOk`), then `evaluate` itself over B1b's `eqKernelW` twice (budget `eqBudget (min k 14) + eqBudget (k - min k 14)`), with `Placed` conjuncts for its `within`.

## Where to look hardest

1. `StartsB.place_lt` and the three step lemmas (`cntG_step`, `preG_step`, `plcG_step`): that the invariants match what each loop stores (`CountingSortPairsB.hst'` in `loop1`, `loop2`, `hst3` in `loop3`; the same in `CountingSortUsizeB`), in particular that the placing loop's stored value is read from the memory after the two (one) stores into the copy (`hst3`'s generalization over `A, A'`).
2. `item_keep`/`item_read`: the items and the members' length words kept through the run, from the frame with `out` the result's slot and `x2 ≤ x10`.
3. `IsValidEncodingB.InvB`: the register values read off the prologue, and the `maxHeartbeats 800000`.
4. `BytecodeOkB.BytecodeOk`'s bound `n ≤ 2^15` (the brief's; `decodeInput` gives `n < 2^12`) and `PositionsOk`'s offsets against `U16sW`.
5. `CountingSortUsizeB.total`'s `hz`: the zero bytes from `TryAllocPost`'s `init ≠ 0` branch, `init = 1#64` at the call (`by decide`).

# Round 2

Review `review-w8b1d-R1.md` (clean, six nits). Commits `f645a86b8` (R1-1, R1-5), `1e1110a92` (ledger).

### R1-1. 220's post: every sorted element is an item (`CountingSortPairsB.PostB`)

- **What.** `PostB := ClonePostT env 16 ∧ ElemsFrom m m' regs (vecPtr m' x10)`, `ElemsFrom m M regs P := ∀ c < n, ∃ j < n, M.getMem (P + 16 c) = itemW m regs j ∧ M.getHalfword (P + 16 c + 8) = itemH m regs j`. `LInv3B` carries `ElemsFrom m M regs P`.
  - Initially (`tail`): the copy is `memcpy`'s bytes of the items (`hret3_17`), so element `c` is item `c`: `dword_of_bytes` at `+0` and `+8`, then the items kept through the header stores, `alloc` (`keep1_2`) and the frame (`item_keep`); the halfword by `half_of_dword`.
  - Each placing step (`elems_step`): element `v = starts[k]` gets item `j`'s word and the stored halfword, which is item `j`'s through its sign extension and truncation (`half_ext`); the halfword store is the `setMem` of `replaceHalfword` at the aligned `+8` (`extract_replace0`); every other element and the `starts` store are apart.
  - The return (`exitB`, `exit` with `PostB`) reads the header's pointer back as `P`.
- **Why.** `group_by_word` hands on the positions bound: the pairs' `u16`s are positions below the block's length, and after eight sorts every pair is still one of them. Statement chosen as "word and `u16` of some item" rather than a permutation: that is all the bound needs, and the placing loop writes items only.
- **Evidence.** `lake build Rv64mc.Proof.Bytecode.CountingSortPairsB Rv64mc.Proof.Bytecode.CountingSortUsizeB Rv64mc.Table.BoolB1d` -> `Build completed successfully`. `BoolB1d.countingSortPairsW` now states `PostB`. Pitfall met: `toNat_add_ofNat`'s result `a.toNat + (16 c + d)` stated as `a.toNat + 16 c + d` makes elaboration hit `maxRecDepth` (the defeq check unfolds `Nat.add`); stated with the parentheses.

### R1-5. `IsValidEncodingB.add_ofNat` renamed `ofNat_add_ofNat`.

### R1-2, R1-4. Defence wording (D3: eight call sites; D1: `n < 2^12` from the input bound).

### R1-3. The ledger row of 26 says "track B1d, from B1b's list".

# Batch 2

Commits `cc9818f64` (24, 23, 161), `351317336` (218, doubling grows), `7ae56fcaa` (docs). Head `7ae56fcaa`. Items 3 and 1 were done by two sub-workers on new files in this worktree; I rebuilt and reviewed the statements before committing.

Evidence: `lake build Rv64mc.Table.BoolB1d Rv64mc.Table.BoolB1d2 Rv64mc.Table.BoolB1d3` -> `Build completed successfully (5626 jobs)`, no warning from these modules; no forbidden token; every `total` and `Table` theorem pinned to `[propext, Classical.choice, Quot.sound]`.

### B2-D1. `E::sum` 24, 23 and `Bytecode::evaluate` 161 (`ESumBlockB`, `ESumBlocksB`, `EvaluateB`, `Table/BoolB1d2`)

- **What.**
  - 24: `SumPreB := SumPreT ∧ PositionsOk m q n lw ∧ PosOwned env m x2 q n` (every member's positions buffer `Owned`, since `U16sW` gives only `InWin` and the inner sum's iterator lives in this frame). The inner call's `PosBelow` (`pos_at`) reads halfwords through their aligned doublewords, kept by the frame (`kept_lt`, `pos_keep`).
  - 23: `SumPreB := SumPreT ∧ PosW …` (per block `PositionsOk` and `PosOwned`), bound `lw` read through the capture.
  - 161: `PreB := PreT ∧ PosW … (min len 2^14) ∧ Fits evBudget ∧ (k = 0 ∨ point Placed)`, `evBudget = eqBudget (min k 14) + eqBudget (k - min k 14)` written out; after the size check `len = 2^k`, `low_weights` has `2^min(k,14) = min(len, 2^14)` entries (`bound_eq`). `eq_kernel` in its heap-use shape (`BoolB1bI.eqKernelW`), so the second call's `Fits` follows from the first's use. `bytecodeEvaluateW` via `preB_lower` (no extra `Placed`: the slot and struct are `Owned`, blocks from `BlocksW`, positions from `PosOwned`, the point from its conjunct).
- **Claims.** `EvaluateB.tail` keeps `EvaluateT.tail`'s raised heartbeats at `300000` (`200000` times out at `whnf`). The sums have no `within` corollary: they allocate nothing and `evaluate` allocates nothing after them.
- **Owed.** `PosW` at `evaluate`'s callers comes from `Bytecode::new`'s post (not done): positions bound and the buffers fresh since `new`'s entry, hence `Owned`. `BytecodeOkB.BlocksOk` alone lacks `PosOwned`, so `new`'s post must give `PosW`.

### B2-D2. `group_by_word` 218 (`GroupByWord{Grow,Parts,Grp,,Loop,Total}B`, `Table/BoolB1d3`)

- **What.** `PreB := PreT ∧ N ≤ 2^14 ∧ Fits gbBudget`, `gbBudget = 2000 N + 25000` (N the block's words). `PostB := PostT ∧ (every group's count ≤ N) ∧ PositionsOk m' ptr len N`.
  - Each pair's `u16` is the enumerate's position, `< N ≤ 2^14` (`PosOk`), kept through the eight sorts by 220's `ElemsFrom` (R1-1).
  - The grouping loop's invariant `GrpD`: per group, count at most the pairs consumed, every position `< N`, its buffer below the last group's unless empty, and the last group's `cap ≤ 2 len + 8`; the heap by a potential (`NEXT + 62·lastLen` bounded by the consumed pairs and groups).
- **Finding (B1a's grow contracts).** `GrowAmortizedB`, `DoReserveB`, `GrowOneB` bound the new capacity only from above (`CapBound`), while each grow's budget is linear in the old capacity, so under them a push loop's provable heap use is quadratic (about 13 GB for `N = 2^14`), and `Fits` could not be met at a real call site. `GroupByWordGrowB` restates the chain with `2 cap ≤ cap'` (what `max(2 cap, len + additional)` gives), proofs copied; at the image `BoolB1d3.growAmortizedD`, `doReserveD`, `growOneU16D`, `growOneKVecU16D` and their `...DW`. Every later push loop needs these.
- **Call site.** `block_members` (`sites2.py groupByWord`): `PreT` as at the T site; `N ≤ 2^14` from `Bytecode::new`'s `chunks(1 << 14)`, to be carried in `block_members`' `PreB`; `Fits` from its budget. `preB_lower` gets `Placed` from `SretPre`'s `Owned`.
- **Post users.** The counts give `block_members`' `ItemsOk` (`keys = N + 1`); `PositionsOk` with bound N gives `BlocksOk`/`PosW` after `block_members`.
- **Raised heartbeats** (each measured): `loopC` 8M (4M fails), `sorts1`/`sorts2` 2M (1M fails), `retPart`/`same302` 400k (200k fails for `retPart`), `new324` 2M (lower not measured), `gaAfter`, `loopB` 400k (as B1a/T). `loopC`'s module takes 266 s.

## Not done (batch 2)

- **217 `block_members`.** Not started. Inputs ready: `groupByWordW` (counts ≤ N, `PositionsOk`), `countingSortUsizeW` (`ItemsOk` from the order vector's push loop, words `t = t`, and the counts), the doubling grows. Its post must give `PosW` (positions and `PosOwned` from the groups' fresh buffers).
- **215 `Bytecode::new`.** Not started. Needs 217, `keccak_hash`'s no-abort contract (track B1c did only `hash_leaf`: to be stated as a hypothesis), and a doubling grow for the IV preimage's `Vec<u8>`.

## Coordinator note (merge)

Review R2: the doubling grow forms (`GroupByWordGrowB`) are proved; every later push loop over a length-sized count uses them. The merged quadratic budgets are fine at their real sizes (next_scalars about 420 KB per call, stacked_blocks and stack about 620 KB, column_kappas about 157 KB). R2-6: "13 GB" stands for "several GB, above the heap". R2-2: `loopC` (8M heartbeats, 274 s) can be split per branch. Owed by 217 and 215: `N ≤ 2^14`, `PosW` with `PosOwned`.
