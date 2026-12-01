# Defence: wave 8, track B1d (MainSpecB: bytecode), batch 3

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b1d3`.
- Base `b8551d126`. Head `167284097`.
- Commits (oldest first):
  - `d345d337d` feat(formal): rv64mc's counting_sort::<usize> with its sorted words below the members' count
  - `984330562` feat(formal): rv64mc's group_by_word with fresh, nonempty groups, no abort
  - `1c46973bd` feat(formal): rv64mc's block_members with no abort, at the image
  - `795c075e8` docs(formal): rv64mc track B1d batch 3 no-abort rows and README
  - `fa9e4db15` feat(formal): rv64mc's Bytecode::new with no abort, at the image
  - `2ed010f6e` docs(formal): rv64mc's Bytecode::new and keccak_hash no-abort rows and README
  - `167284097` docs(formal): rv64mc's Bytecode::new budget row, exact for an empty slice

Paths are relative to `formal/rv64mc/`. Three sub-workers did D2 (fork A), D3 (fork B) and D6's `KeccakHashB` and `BytecodeNewBytesB` (fork C) on new files and on `GroupByWord*B` in this worktree, against statements I wrote first (`BlockMembersCalleesB`, and the interfaces in D6); I reviewed their diffs and rebuilt before committing.

## Summary

| idx | function | proof | budget | `Table` |
| --- | --- | --- | --- | --- |
| 219 | `counting_sort::<usize, _>` (second post) | `Proof/Bytecode/CountingSortUsizeE.totalE` (`SpecE`) | `csuBudget` (unchanged) | `BoolB1d4.countingSortUsizeE`, `countingSortUsizeEW` |
| 218 | `group_by_word` (second post) | `Proof/Bytecode/GroupByWordFreshB.totalF` (`SpecF`) | `gbBudget` (unchanged) | `BoolB1d4.groupByWordF`, `groupByWordFW` |
| 217 | `block_members` | `Proof/Bytecode/BlockMembersB.total` (`SpecB`), parts `BlockMembersPartsB`, `BlockMembersSortB` | `bmBudget = 2100 N + 25200` | `BoolB1d4.blockMembersB`, `blockMembersW` |
| 122 | `keccak_hash` (heap use) | `Proof/Hash/KeccakHashB.within` | 0 | `BoolB1d4.keccakHashW` |
| 215 | `Bytecode::new` | `Proof/Bytecode/BytecodeNewB.total` (`SpecB`), parts `BytecodeNewPartsB`, `BytecodeNewLoopB`, `BytecodeNewHashB`, `BytecodeNewBytesB`, `BytecodeNewPosB` | `nbBudget` | `BoolB1d4.bytecodeNewB`, `bytecodeNewW` |

## Decisions

### D1. The callees' statements, written once (`Proof/Bytecode/BlockMembersCalleesB`)

- **What.** `CountingSortUsizeB.ElemsBelow M P n b := ∀ c < n, M[P + 8c] < b`; `PostE := ClonePostT env 8 ∧ ElemsBelow m' (vecPtr m' x10) x12 x15`; `SpecE := HoldsT (PreB) (PostE) SretVecOut`. `GroupByWordB.PostF := PostT ∧ (counts ≤ N) ∧ PositionsOk … N ∧ len ≤ N ∧ ∀ e < len, 0 < count_e ∧ InnerT env m m' ptr cap (ptr + 32 e)`; `SpecF := HoldsT (PreB) (PostF) SretVecOut`.
- **Why.** `block_members` needs three facts its callees' merged contracts do not give: (a) the bounds check `members[index]` in the placing loop: the sorted order's words below the groups' count (219's merged post is `ClonePostT` only); (b) its heap budget is over the groups' count `G` (order block `8 G`, `reserve`'s `24 G + 71`, the sort's `8 G`, the result's `32 G`), so `G ≤ N` (218's merged post does not bound `G`); (c) `Bytecode::evaluate`'s `ESumBlockB.PosOwned` asks every member's positions `Owned`, also with count `0`, i.e. a pointer at most `NEXT` or above the stack top; `ElemT` allows any even pointer for capacity `0`. 218's groups are in fact all nonempty (`vec![position]`, then pushes), so (c) is met by "every count positive" plus `InnerT` (the positions' buffer, unless capacity `0`, fresh since the entry and apart from the groups' words). Both are new second contracts beside the merged ones (no statement changed); `GroupByWordFreshB.PostF.postB` recovers `PostB`.
- **Claims.** Statements live in one file importing only `CountingSortUsizeB`, `GroupByWordPartsB`, `BytecodeOkB`, so the forks' proofs and mine were written against the same text.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bytecode/BlockMembersCalleesB.lean` -> `time 2.01 s`, no message.

### D2. 219 with its sorted words below the members' count (`CountingSortUsizeE`, fork A)

- **What.** `totalE`, same arguments as `CountingSortUsizeB.total`, concluding `SpecE`. `LInv3E := LInv3B ∧ ElemsBelow M P n x15`; initial copy from `memcpy`'s bytes (`dword_of_bytes`, `item_keep`), each item below `x15` by `ItemsOk`; each placing step stores item `j` (`below_step`), the `starts` store apart (`S + 8 (keys + 1) ≤ P`); `exitE` reads the header's pointer back.
- **Why.** As R1-1 did for 220's `ElemsFrom`, but a bound is all `block_members` needs.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bytecode/CountingSortUsizeE.lean 1800` -> `time 12.26 s, peak 3958216 KB`, no message. No heartbeat raise. The axioms pin uses `#guard_msgs (whitespace := lax)` with the message on two lines (the one-line form is 121 columns), as `MultilinearEvalEB` does.

### D3. 218 with fresh, nonempty groups (`GroupByWordFreshB`, `GrpD` strengthened; fork B)

- **What.** `GroupByWordGrpB.GrpD M B n N cons` gains a fourth conjunct `n ≤ cons ∧ ∀ j < n, 0 < lenG M B j`. `grpD_zero`, `grpD_of`, `grpD_snoc` (its `lenG X B n = 1`) need nothing new; `grpD_last` takes `(hl0 : 0 < lenG X B (n - 1))`, discharged in its two callers' helpers (`GroupByWordB.grpD_len` behind `same302`: the new count is the old plus one; `GroupByWordLoopB.grpD_inner` behind the grow: the count is unchanged). `grpD_move`, `lastC_le` and the destructurings follow. New file: `slot_fresh` (the result's three slot stores keep `n ≤ N`, every count positive and `InnerT` from the entry, via `grp_older`), `retPartF` (`retPart` concluding `PostF`), `totalF` (`total`'s chain with `retPartF`).
- **Why.** `GrpD` is a proof-internal loop invariant, not a contract; strengthening it changes no statement of `SpecB`, `PostB`, `PreB` or `total`. At the return `InvRetB` carries `GrpD … N N`, hence `n ≤ N`.
- **Claims.** `retPartF` keeps `retPart`'s `maxHeartbeats 400000`; at `200000` it fails with `(deterministic) timeout at whnf` (probe `runW8b1d3/FreshHB200.lean`).
- **Evidence.** `lake build Rv64mc.Proof.Bytecode.GroupByWordFreshB Rv64mc.Proof.Bytecode.GroupByWordTotalB Rv64mc.Table.BoolB1d3` -> `Build completed successfully (5368 jobs)`; `GroupByWordLoopB` 281 s.

### D4. 217 `block_members` with no abort (`BlockMembersPartsB`, `BlockMembersSortB`, `BlockMembersB`)

- **What.**
  - `PreB := PreT ∧ N ≤ 2^14 ∧ Fits bmBudget`, `bmBudget = 2100 N + 25200` (`N` = `x12`, the block's words).
  - `PostB := PostT ∧ PositionsOk m' (vecPtr) (vecLen) N ∧ PosFresh env m m' (vecPtr) (vecLen)`, `PosFresh … := ∀ e < n, (count_e = 0 ∧ ptr_e ≤ NEXT m) ∨ Fresh m m' ptr_e (2 count_e)`. `PosFresh.owned`: `PosFresh` gives `ESumBlockB.PosOwned env m' top q n` for any `top`.
  - The positions are tracked from `group_by_word`'s return `M1` with groups `(B, G)`: `PE env m M1 L B G M q` (count at most `L`; and none with pointer at most `NEXT m`, or a buffer fresh since `m`, below `NEXT M1`, apart from `[B, B + 32 G)`, every position below `L` read in `M1`), `PEs` over `n` elements, and `KeepPos` (every doubleword such a buffer may occupy, `InPos`, as in `M1`). `half_keep` reads a position through `KeepPos`; `PEs.keep` keeps `PE` across a memory keeping the elements' words; `pes_init` gives `PEs` of the groups at `M1` from `PostF`.
  - The T proof's parts get `Extra92`, `Extra41`/`LInv41B`, `Extra83`/`LInv83B`: `KeepPos`, the groups `PE`, the placed result elements `PE`, the order's words their indices (for 219's `ItemsOk`), the sorted words below `G` (from `PostE`, for the bounds check), `G ≤ L` and the remaining heap. One pass (`step_extra` over `stepMem`, the seven stores): group `x` taken becomes `(0, 2, 0)` (left disjunct, `2 ≤ NEXT m`), the result's element `j` gets group `x`'s pointer and count, so `PE` moves with them; the stores are in `[B, B + 32 G)` or at or above `P ≥ NEXT M1`, so `KeepPos` stays.
  - The return (`retPartB`, `ret_extra`): the slot is a caller's (`Owned`), so apart from every `InPos` doubleword; `PositionsOk` from `PE` and `half_keep`; `PosFresh` from `PE` and `NEXT M1 ≤ NEXT m'`.
- **Why.** The order is a permutation of `0..G` in the binary, but nothing needs that: a group taken twice leaves `(0, 2, 0)` in the result, which `PE`'s left disjunct covers. `InPos`'s apartness is stated as `w + 1 ≤ B ∨ B + 32 G ≤ w + 7`, which needs no alignment of `B` (the no-groups path has no aligned `B`).
- **Budget.** `gbBudget = 2000 N + 25000`; then `alloc` `8 G + 7`, `reserve` `(2 G + 0 + G + 8) 8 + 7 = 24 G + 71` (charged though it does not grow: capacity `G`, length `0`, additional `G`), the sort's `csuBudget = 8 (N + 1) + 8 G + 22`, the result's `alloc` `32 G + 7`; with `G ≤ N` at most `2080 N + 25115`. `rem_fit` leaves `100 N + 200` after `group_by_word`.
- **Claims.**
  - `total` needs `maxHeartbeats 400000`: `200000` fails with `(deterministic) timeout at whnf` (the declaration and its line 157), `400000` and `600000` pass (`runW8b1d3/hb400000.log`, `hb600000.log`: no error, 15.6 s).
  - `omega` on this toolchain hits "maximum recursion depth" on `h : a + (2100 b + 25200) ≤ c ⊢ a + (2000 b + 25000) ≤ c` with no imports (`runW8b1d3/om.lean`); the budget facts are combined by `rem_fit` (`calc` and `ring`) and explicit `Nat.add_le_add`, and the large-literal facts are cleared before the parts' `omega`s.
  - The bounds check on `members[index]` is closed by `rv_symT` itself from `hlt` in the context (an explicit closer was flagged unused and removed).
- **Evidence.** `lean-check.sh` -> `BlockMembersPartsB` 13.4 s, `BlockMembersSortB` 8.5 s, `BlockMembersB` 15.5 s, no message. `lake build Rv64mc.Proof.Bytecode.CountingSortUsizeE Rv64mc.Proof.Bytecode.GroupByWordFreshB Rv64mc.Proof.Bytecode.GroupByWordTotalB Rv64mc.Proof.Bytecode.BlockMembersB Rv64mc.Table.BoolB1d3 Rv64mc.Table.BoolB1d4` -> `Build completed successfully (5388 jobs)`, exit 0, no warning from these modules.

### D5. `keccak_hash` needs no hypothesis (finding against the brief)

- **What.** The brief asked to state `keccak_hash`'s no-abort contract as a hypothesis. `Hash.KeccakHashT.KeccakHashSafeT` is `HoldsT env p i need HashPreT (fun _ _ _ _ => True) DigestOut` with no stopping set, i.e. already a no-abort contract, and it is proved at the image (`Table.HashT.keccakHashT env hd`, used as such by B1c's `HashLeafB`). What `Bytecode::new` lacked is its heap use, since `block_members` allocates after it: `KeccakHashB.within` (fork C) gives `NEXT' ≤ NEXT + 0` by `HoldsT.within` under `HashPreBP := HashPreT ∧ Placed (digest slot)` (`preBP_lower`: `InWin.lower`; the data's `inWindow` does not read the heap's end). `BoolB1d4.keccakHashW` instantiates it over `hd`, the same `hd` serving every lowered `env`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Hash/KeccakHashB.lean` -> `time 2.25 s`, no message.

### D6. 215 `Bytecode::new` with no abort (`BytecodeNew{Pos,Loop,Parts,Hash,Bytes,}B`)

- **What.**
  - `PreB env ws := PreT env ws ∧ Fits nbBudget`; `nbBudget = 32 len + 58 + nbTail len`, `nbTail len = 24 K + 7 + pot len (K - 1)`, `K = nbK len = (len + 16383) / 16384`, `pot x k = 2100 x + 25200 (k + 1)`.
  - `PostB := PostT ∧ (err ∨ BPos env (NEXT m) (min len 2^14) m' (vecPtr) (vecLen))`. `BPos env lo bound M a n`: every element `e` of every block `j < n` is `EPos`: count `0` with pointer at most `NEXT M`, or a buffer in `[lo, NEXT M)` with every position below `bound`. With `lo = NEXT m` this is `ESumBlocksB.PosW`'s content: `PositionsOk` directly, `PosOwned` through the first disjunct of `Owned`.
  - The loop (`loop114B`) carries `BPos (Bk + 24 K) (min len 2^14) M Bk i` and the potential `NEXT M + pot left k ≤ heapEnd` (`left` the words left, `k + 1` chunks left). `fit_call` gives each call's `Fits bmBudget` (`N ≤ left`); `fit_step` the potential after it (`bmBudget = 2100 N + 25200`). One pass (`pass_pos`): the blocks before kept by `BPos.keep_after` (the same keep shape as `BlocksT.keep_after`: headers, and everything from the headers' end up to `NEXT`), the new block by `BPos.snoc` from `block_members`' `PostB` (positions below `N ≤ min(len, 2^14)`, `PosFresh` since the call, whose `NEXT ≥ Bk + 24 K`).
  - `bytesPartB`, `copyPartB` (fork C): `bytesPart` carrying `env.next M = Nx` (byte stores miss `NEXT`; `memcpy` keeps it, `keepsNext`). `hashPartB`: `keccakHashW`, `alloc(24 K)` under `Fits`, then `loop114B` with `BPos.zero` and the potential `pot len (K - 1)` from `nbTail`, or `tailB` with no block. `tailB`: `tail` concluding `PostB`; the `BPos` keep through the IV `memcpy` and the header stores (`hkM`), lowered to `NEXT m` (`BPos.mono_lo`). `total`: `is_valid_encoding` in its heap-use shape (`BoolB1d.isValidEncodingW`), `alloc` and `reserve` (exact capacity, so no grow; `reserveBudget 1` charged `24 len + 42`) under `Fits`, the size check refuted by `slt_ofNat`, the alloc's null branch absent.
- **Why.** `ESumBlocksB.PosW`'s bound is `evaluate`'s `min(len word, 2^14)`, and every chunk's length is at most `min(len, 2^14)`, so no power-of-two argument is needed. The positions are stated in the `Bytecode`'s own memory, from the entry's `NEXT`: `evaluate`'s caller keeps them as long as it writes nothing between `NEXT` at `Bytecode::new`'s entry and `NEXT` now.
- **Claims.** No `maxHeartbeats` raise in these files. The potential is a sealed definition (`pot`) so that `omega` never sees its literals (the toolchain issue of D4); `fit_step`/`fit_call` are `calc`/`ring` lemmas.
- **Evidence.** `lean-check.sh`: `BytecodeNewPosB` 2.8 s, `BytecodeNewLoopB` 9.4 s, `BytecodeNewPartsB` 8.6 s, `BytecodeNewHashB` 4.4 s, `BytecodeNewB` 8.0 s, `BytecodeNewBytesB` 5.7 s (fork C), no message. `lake build Rv64mc.Proof.Bytecode.BytecodeNewB Rv64mc.Proof.Hash.KeccakHashB Rv64mc.Table.BoolB1d4` -> `Build completed successfully (5432 jobs)`, exit 0, no warning from these modules.

### D7. Item 3 (review nit R2-2): `loopC`'s 8M heartbeats stay

- **What.** Fork B split `GroupByWordLoopB.loopC` into `loopC_new` (no group yet) and `loopC_grp` (some group), `loopC` reduced to `Total.loop` and the `rcases`. `loopC_new` passes at `400000`; `loopC_grp` alone still fails at `4000000` ("unsolved goals" at the timeout): its cost is one `rv_symT … stop [266, 302, 324, 336]` over all its paths (same word with or without a grow, new group). Lowering it needs `rv_symT` to stop at an intermediate pc inside that branch, a deeper rework. The split was reverted; `loopC` is unchanged but for the `GrpD` destructurings (D3). Probe: `runW8b1d3/LoopB.split-probe.lean`.

## New `Pre` conjuncts: which call-site fact discharges each

(`python3 campaign/scripts/sites2.py <link>`.)

- `blockMembers` (`Bytecode/New` 103, `x10 = x2 + 0x20`, the chunk from `x18`): `PreT` as at the T site; `N ≤ 2^14` from `chunks(1 << 14)` (closed by `rv_symT` from the path condition `x22 < 0x4000` or `x13 = 0x4000`); `Fits bmBudget` from the loop's potential (`fit_call`). `preB_lower` gets `Placed` of the slot from `SretPre`'s `Owned`.
- `keccakHash` (`Bytecode/New` 73, digest slot `x2 + 0`, data the preimage): `HashPreT` as at the T site; the digest slot `Placed` (stack) closed by `rv_symT`.
- `bytecodeNew` (`Main` 27, `x10 = x2 + 0xe8`, the slice from the decoded input): `PreT` as at the T site; `Fits nbBudget` from `main`'s budget (owed by the `main` B proof, not in this track).
- `countingSortUsizeBlockMembersClosure0` (`BlockMembers` 52): `PreB` unchanged (D2 changes only the post), discharged in `part46B`: `x2 ≤ x10` from `x10 = x2 + 0x18`; `ItemsOk` from the order's words `j` (`Extra41`'s fourth conjunct, written by `loop41B`) and each group's count at most `N < N + 1 = keys` (`PE`'s first conjunct); `Fits csuBudget` from the remaining heap.
- `groupByWord` (`BlockMembers` 12): `PreB` unchanged (D3 changes only the post): `N ≤ 2^14` from `block_members`' `PreB`; `Fits gbBudget` from `bmBudget` (`total`'s first goal).

## New `Post` conjuncts: which caller uses each

- `PostE`'s `ElemsBelow`: `block_members`' placing loop bounds check (`loop83B`, `hlt`).
- `PostF`'s `len ≤ N`: `block_members`' budget (`alloc`, `reserve`, sort, result); its counts and positions: `pes_init`; its positivity and `InnerT`: `pes_init` (the right disjunct of `PE`).
- `block_members`' `PositionsOk` and `PosFresh`: `Bytecode::new`'s `BPos.snoc` (D6).
- `keccakHashW`'s `NEXT' ≤ NEXT`: `hashPartB`'s potential.
- `Bytecode::new`'s `BPos` (with the `Bytecode`): `Bytecode::evaluate`'s `PosW` at `VerifyBusBalance` (owed by `main`'s B proof: the `Bytecode` struct and the positions kept from `new`'s return to `evaluate`'s call, then `EPos` gives `PositionsOk` and `PosOwned` from `NEXT m ≤ ptr`, `ptr + 2 count ≤ NEXT`).

## Not done

- Nothing of the brief's list. Item 3 (R2-2) investigated, not lowered (D7).
- `Bytecode::new`'s `PostB` does not restate the length word at `+ 0x18` (`T`'s `tail` stores it; `evaluate` reads its bound `min(len word, 2^14)` from there): `main`'s B proof relates them (the T post already does not state it).

## Where to look hardest

1. `BlockMembersPartsB.PE` and `InPos`: that every store `block_members` makes is outside `InPos` (`stepMem_keepPos`, `loop41B`'s `hkp'`, the frames' `keep*_2` in `part46B` and `total`), in particular the apartness form `w + 1 ≤ B ∨ B + 32 G ≤ w + 7`.
2. `step_extra`: the taken group's `(0, 2, 0)` and the copied element's `PE`.
3. `GroupByWordGrpB.GrpD`'s new conjunct and `grpD_last`'s `hl0` at its two callers (fork B).
4. `BlockMembersCalleesB.PostF`'s `InnerT env m m'` (fresh since the entry `m`, not the loop's `M0`) and `slot_fresh`.
5. The budget arithmetic in `total` (`rem_fit`, the reserve charge on the no-groups path `71`).
6. `BytecodeNewPosB.EPos`/`BPos` and `BPos.keep_after`: that the loop's stores (block headers in `[Bk, Bk + 24 K)`, frame) and `block_members`' frames (memory below their entry's `NEXT` except the slot) keep every element word and position doubleword in `[Bk + 24 K, NEXT)`; and `BPos.snoc`'s use of `PosFresh` since the call.
7. `BytecodeNewB.PostB`: `BPos` from the entry's `NEXT` with bound `min(len, 2^14)`, against `EvaluateB.PreB`'s `PosW`.
8. `KeccakHashB.preBP_lower` (fork C), and D5's claim that no hypothesis is needed.

# Round 2

Review `review-w8b1d3-R1.md` (one important, five nits). Commit `36655e7e0` (R1-1, R1-2). Head `36655e7e0`.

### R1-1. 215's `PostB` states the length word; `BPos.posW`

- **What.** `BytecodeNewPartsB.PostB`'s `Bytecode` disjunct is now `BPos env (NEXT m) (min x12 2^14) m' (vecPtr m' x10) (vecLen m' x10) ∧ m'.getMem (x10 + 24#64) = x12`. `tailB` proves the new conjunct from the tail's last store (`setMem (x10 + 24) x12`, `getMem_setMem_eq`); `Table/BoolB1d4.bytecodeNewB`, `bytecodeNewW` state `SpecB`/`PostB` by name, so they carry it with no edit. New lemma `BPos.posW : BPos env lo bound M a n → ESumBlocksB.PosW env M top a 0 n bound` (any `top`): `PositionsOk` from `EPos`'s second disjunct (vacuous for count `0`), `PosOwned` from `Owned`'s first disjunct (`ptr ≤ NEXT` for count `0`, `ptr + 2 count ≤ NEXT` otherwise; `< 2^64` from `NEXT < 2^64`).
- **How it gives `EvaluateB.PreB`'s `PosW`.** At `evaluate`'s call `x11` is the `Bytecode`; `PosW`'s bound is `min (m.getMem (x11 + 24)).toNat 2^14`. With the length word equal to `new`'s `x12` (kept to the call, R1-2), that bound is `BPos`'s `min x12 2^14`, and `BPos.posW` at that memory gives `PosW env m x2 (vecPtr m x11) 0 (vecLen m x11).toNat bound`, `EvaluateB.PreB`'s second conjunct exactly.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bytecode/BytecodeNewPartsB.lean` -> `time 8.62 s`, no message; the build of R1-3 below.

### R1-2. Obligations owed by `main` (defence and `notes/total-status.md`)

Owed by `main`'s no-abort proof for 215 and 161:
1. `Fits nbBudget` at `Main` 27.
2. From `new`'s return to `evaluate`'s call (in `verify_bus_balance`): the `Bytecode` struct kept (`BlocksW` for `evaluate`'s `PreT`, the length word), and every block's elements and positions kept: no write by `main` or its callees into `[NEXT at new's entry, NEXT at evaluate's call)` but fresh allocations (callees' frames give this), so `BPos` still holds and `BPos.posW` gives `PosW`.
3. `evaluate`'s `Fits evBudget` and the point `Placed` (unless empty), through `verify_bus_balance`'s no-abort contract with `k = log2 len` (`layout.log_bytecode = log2_strict(len) - BUS_BITS`).
4. The environment facts `hnext` and the keccak tables (`InData`).

The "Not done" note of round 1 about the length word is resolved by R1-1.

### R1-3. Final build including `GroupByWordLoopB`

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bytecode.GroupByWordLoopB Rv64mc.Proof.Bytecode.GroupByWordTotalB Rv64mc.Proof.Bytecode.GroupByWordFreshB Rv64mc.Proof.Bytecode.BlockMembersB Rv64mc.Proof.Bytecode.BytecodeNewB Rv64mc.Table.BoolB1d3 Rv64mc.Table.BoolB1d4
-> rc=0, Build completed successfully (5434 jobs)
```

Lake rebuilt only `BytecodeNewPartsB`, `BytecodeNewHashB`, `BytecodeNewB`, `BoolB1d4`; it did not rebuild `GroupByWordLoopB` or its dependents, so its recorded trace (the source's hash) matches the reverted file (the D7 probe left identical content, only a newer mtime). No warning from these modules.

### R1-4 to R1-6

Recorded, no change: the merge reopens the 274 s `loopC` build (three merged proof files edited, statements unchanged); `loopC` stays at 8M (D7); the disabled linters on `loopC` and `GroupByWordB` remain from batch 2.
