# Scoping `maxInputWords = 2^24` for rv64mc (batch R0)

Branch `formal/rv64mc-safety` at `cd0486e8e`. This scope is read-only: no Lean file was edited and no Lean build was run. The native experiments are in the scratchpad (`runR0/`, `measure/ws/`). Paths are relative to `formal/rv64mc/` unless they start with `crates/`. The heap is `H = 0x78000000 - 0x20000000 = 0x58000000 = 1,476,395,008` bytes.

## 0. Summary

* **On the current image, `BoolVerdict` and `CompleteVerdict` are false at `maxInputWords = 2^24`.** `Bytecode::new` alone can use 1,746,949,648 bytes of bump heap, 118.3% of `H`, on a decodable input of 8,388,615 words. This happens on a valid bytecode of `2^23` words, the production size, before the proof is read. The guest then halts with `2` on an input that decodes. For `CompleteVerdict` there is a concrete witness. An honest proof, accepted by the native verifier, of a real program (the verifier tests' chain program, padded with dead `KECCAK`s to `2^19` instructions) is an input of 8,430,699 words, and on it the guest needs 1,749,437,480 bytes (118.5%). Section 1 gives the bound, the argument and the runs.
* **`HaltsSafely` holds at `2^24` with no new proof.** `MainT.total` ignores the bound (`Proof/MainT/Total.lean:69`, `intro words _`), and `EndT.loaded_bounded` needs only `2^24 ≤ inputCapacity = 2^25`.
* **`SafeVerdict` is believed true at `2^24`, because exit `2` is allowed, but its proof does not extend.** `rv64_safeVerdict_image` goes through `MainSpecWR`, whose `walk` call needs the heap budget `CtxB` (`Final/MainSpecW.lean:8-10`). At `2^24` that budget fails on the inputs above. Raising `SafeVerdict` needs one of two things: a functional `walk`/`main` route that allows abort and asks for no heap (the superseded `Proof/WalkW` parts, blocked at `verify_stacked_opening`'s `svBudget`, `notes/walk-obligations.md:19`), or option B below.
* **No bound that covers production inputs (8.41M to 8.44M words, bytecode `2^23` words) makes `BoolVerdict` or `CompleteVerdict` true on this image.** On this image, the largest bound at which they fit rigorously is `2^22 + 7`: every input has at most `2^22 + 6` words, so the bytecode has at most `2^21` words. The worst case there is 1,460,976,312 bytes, with a 15.4 MB margin. Proving that bound needs an exact, slot-aware `Bytecode::new` budget. Bounds that are cheap to prove are `2^20` (current proof shapes, tighter constants) and `2^21` (decoder charged 24 bytes a word, budget aware of the bytecode's shape).
* **Options (the user decides; each one changes the trusted statement or the image):**
  - **A. Split the bound.** `maxInputWords := 2^24` for `HaltsSafely`. A second constant, `maxVerdictWords` (`2^20` or `2^21`), for `SafeVerdict`, `BoolVerdict` and `CompleteVerdict`. Cheap: 2 to 3 batches.
  - **A+.** As A, with `SafeVerdict` at `2^24` through an abort-permitting functional route. Medium to large.
  - **B. Change the image.** A frugal `Bytecode::new` in `crates/verifier` (same output), then regenerate the lift. The worst case at `2^24` becomes 1,415,637,136 bytes (60.8 MB margin) with today's `walk` budget, so all three theorems hold at `2^24`. Large: an upstream change, a regeneration, and re-proofs of the bytecode functions.
  - C. Narrow `BoolVerdict` and `CompleteVerdict` by bytecode length or content. Production stays uncovered. Not recommended.

## 1. The worst case (question 1)

### 1.1 Order of events in `main` (`guest/src/main.rs:125-160`)

1. `Bytecode::new(input.words(n))` takes a slice of the input, with no copy. `is_valid_encoding_of_a_leanisa_program` runs first (`crates/verifier/src/bytecode.rs:35-38`). An invalid bytecode allocates nothing and returns `REJECT`.
2. The proof is decoded. Every `collect` is over a `Range<u64>` or a slice map, both `TrustedLen`, so each `Vec` is allocated once at its exact length when its count is read.
3. `verify_execution`.

The bump allocator never frees, and its `realloc` is the default one (allocate, then copy), so the heap used is the sum of every allocation, each rounded to a multiple of 8.

### 1.2 Bytecode

A valid bytecode has `L = 16 n` words with `n` a power of two. An input of fewer than `W` words has `1 + L + 4 + 1 + 1 ≤ W - 1`, so for `W = 2^24`, `L ≤ 2^23`. The layout is slot-major: word `s n + pc` is slot `s` of instruction `pc` (`crates/isa/src/program.rs:35-40`). So once `n ≥ 2^14`, every block of `2^14` words lies inside one slot. The validity check bounds each slot's distinct nonzero values `d` and its nonzero count `z`:

| slots | allowed values | worst block |
| --- | --- | --- |
| 0, 1, 2 | 0 | `z = 0` |
| 3 | `2^op`, six opcodes | `z = 2^14`, `d ≤ 6` |
| 4, 5, 6 | anything | `z = d = 2^14` |
| 7 to 11 | anything for `KECCAK` (offsets `m0..m3`, `tail`, `b8`, `cap`, `out`); 0 or 1 for `DEREF` 7, 8; else 0 | `z = d = 2^14` (all `KECCAK`) |
| 12 to 15 | 0 or 1 | `z = 2^14`, `d = 1` |

Allocations of one block, read off `bytecode.rs:96-140` with `RawVec`'s growth (`MIN_NON_ZERO_CAP` 4 for these element sizes, doubling):

* `pairs` (`Filter`, not `TrustedLen`) grows 4, 8, ..., up to at least `z`, at 16 bytes each.
* Eight `counting_sort`s, each `vec![0; 257]` (2056 bytes) plus `to_vec` (16 `z`).
* `members` grows 4, 8, ... at 32 bytes each. Each `at` is `vec![p]` (8 bytes after rounding) and then grows 4, 8, ...; this costs at most 8 bytes a position, reached when every position is distinct.
* In `block_members`: `order` (8 `d`), `starts` (`8 (b + 2)`), `sorted` (8 `d`) and the result (32 `d`, exact; the in-place collect does not apply because the element grows from 8 to 32 bytes).

Every term is nondecreasing in `z` and in `d`. So `z = d = 2^14` is the worst block: A = 4,734,864 bytes. With `d = 1` the block costs B = 2,834,624, and an all-zero block costs C = 147,536. A slot-3 block with up to six opcodes adds at most about 40 KB over B.

The IV preimage is `TAG` chained with a `FlatMap` into `[u8; 8]`, which is `TrustedLen`, so it is one exact block of `8 L + 9` bytes. The block headers take `24 L / 2^14` bytes.

**Worst case of `Bytecode::new`**, for `L ≥ 2^18`: `(L / 2^18) (8 A + 5 B + 3 C) + 8 L + 16 + 24 L / 2^14`, about 208.3 bytes a word. This is an all-`KECCAK` program whose eight operand slots are distinct within every block.

| `L` (words) | worst `Bytecode::new` (bytes) |
| --- | --- |
| `2^23` (production size) | 1,746,949,648 (measured; equal to the formula) |
| `2^22` | 873,474,832 |
| `2^21` | 436,737,424 |
| `2^20` | 218,368,720 |

For comparison, production (`xmss900`) uses 553,590,968.

### 1.3 Proof decoding

Each count's `Vec` costs 16 bytes per stream scalar (2 words), 24 per phase (1 word), 56 per path (at least 3 words), 8 per leaf word and 32 per sibling (4 words). That is at most 24 bytes a word. This is exactly `Budget.lean`'s `owe_le_need`, already proved. The worst case is all empty phases: measured 402,652,608 bytes for a 16,777,215-word input (24.0 a word). After a `2^23`-word bytecode, at most 8,388,602 words are left: 201,326,448 bytes.

### 1.4 `verify_execution`

Rigorous bound: `WalkB.wB = 973,907,216`. This is machine-checked, and its precondition does not mention the input's size. Every allowance is a constant at shapes checked before the call (`stack_log ≤ 30`, `log_memory ≤ 30`, the claim counts). `Bytecode::evaluate`'s share is charged at a point of 34 variables, which covers any `L ≤ 2^34`. Measured on honest proofs: 2,261,520 to 2,365,880 bytes. Its true adversarial worst case is not known. Lowering `wB` is the only proof lever above `2^22 + 7` on this image.

### 1.5 Verdict per theorem at `2^24` on this image

| theorem | at `2^24` | numbers |
| --- | --- | --- |
| `HaltsSafely` | holds; the proof is unchanged | `MainSpecT` is bound-free |
| `SafeVerdict` | believed true (exit `2` allowed); current route fails | the route needs `Tb + wB ≤ heapEnd` on every input |
| `BoolVerdict` | **false** | 1,746,949,648 > 1,476,395,008 on a decodable input of 8,388,615 words |
| `CompleteVerdict` | **false** | 1,749,437,480 > 1,476,395,008 on an accepted input of 8,430,699 words |

`CompleteVerdict`'s counterexample assumes two things: that the Lean `verify` agrees with `crates/verifier` (pinned by `formal/check-all.sh vectors`), and that the guest's allocations equal the native simulation (same `alloc` source, toolchain `nightly-2026-10-03`, and the guest's `realloc` is the default). The 270 MB excess dwarfs any plausible difference.

### 1.6 Fit by bound, current image (worst `Bytecode::new` + parse at 24 a word + `wB`)

| bound `W` | max `L` | total (bytes) | fits `H`? |
| --- | --- | --- | --- |
| `2^24` | `2^23` | 2,922,183,312 (the bytecode alone 1,746,949,648) | no |
| `2^23 + 7` | `2^22` | 1,948,045,368 (873,474,832 + 100,663,320 + 973,907,216) | not with `wB`; only if the true `verify_execution` worst is at most 502 MB |
| `2^22 + 7` | `2^21` | 1,460,976,312 (436,737,424 + 50,331,672 + 973,907,216) | yes, 15.4 MB margin (needs an exact slot-aware budget) |
| `2^21` | `2^20` | 1,217,441,616 (218,368,720 + 25,165,680 + 973,907,216) | yes, with room for loose budgets |

## 2. Every use of the bound (question 2)

Rebuild cone of `Rv64mc/EndStatement.lean`: 2170 of 2528 library modules, in effect the whole library (`runR0/cone.py`; `formal/tools/deps.py` does not cover rv64mc). Cones of the budget modules: `MainB.Budget` 56, `MainB.DecodeAt` 65, `Bytecode.BytecodeNewPartsB` 69, `BytecodeNewLoopB` 70, `WalkB.Defs` 164, `BusBalB.Defs` 281.

| use | what changes | kind |
| --- | --- | --- |
| `EndStatement.lean:236` `maxInputWords := 2^16`; docstrings `:14-21`, `:59-63` ("512 KiB", "`2^11` instructions", "`2^15` words"), `:235`, `:247`, `:266-271` | the constant (or constants under option A) | trusted edit, last |
| `Final/EndT.lean:65` `loaded_bounded` (`by decide`: bound ≤ `2^25`) | still holds for `2^24` | none; docstrings `:68`, `:87` |
| `Final/HaltsSafelyImage.lean:17`, `MainSpecTProof.lean:102` docstrings "`2^16`" | text | docstring |
| `Proof/MainT/Total.lean:69` (`intro words _`) | none: `MainSpecT`'s proof never reads the bound | none |
| `Final/MainSpecT`, `MainSpecB`, `MainSpecWR`, `MainSpecW`, `HeadlineWR`, `Headline`, `HaltsSafely`, `StartT`, `Complete`, `CompleteOfGoals`, `CompleteImage`, `MainSpecWRProof` | they pass `words.length < maxInputWords` through | re-elaborate; under A, renamed to `maxVerdictWords` where they serve the three verdicts, plus a monotonicity lemma `HaltsSafely` at `2^24` ⇒ at `maxVerdictWords` |
| `Proof/MainB/DecodeAt.lean:132` `count_lt` (`n < 2^16`, `unfold maxInputWords; omega`) | statement `< 2^16` becomes the new bound | **breaks**; constant edit |
| `Proof/MainB/Budget.lean` `nbMax = 140000000`, `Tb = heapStart + nbMax + 64 * 2^16`, `nb_le`, `tb_wB`, `mainB_heap` | new budget (Section 3) | **re-proof** (small) |
| `Proof/MainB/S14.lean:156` (`unfold maxInputWords`), `s14_newPre` (`hn : n < 2^16`, `nb_le`), `s14_bud` (`L < 2^16`, `Tb_val`) | the new `nb_le`, `Tb` | **breaks**; small re-proof |
| `Proof/MainB/S28B.lean:92-138` (`taP_at`: `< 2^16`; `s28_count`: `< 2^16`) | new bound | **breaks**; constant edit (`16 n + 7 < 2^64` still holds) |
| `Proof/MainB/SPa.lean:166`, `SLe.lean:187` (`unfold maxInputWords at hwl`), `SPh`, `S93`, `SCp`, `SFin` (`Tb`, `count_lt`) | new `Tb` and bound | **breaks**; `omega` steps with new constants (watch the closed-constant `omega` pitfall, `PROVING.md`) |
| `Proof/MainB/Cuts.lean:46`, `Total.lean:45,87` | carry the bound | re-elaborate |
| `Proof/MainWR/S14.lean:102`, `SPa.lean:82`, `SLe.lean:89` (`unfold maxInputWords`), `S28B`, `SPh`, `S93`, `SCp`, `SFin` (`Tb`), `Defs`, `Total` | as `MainB` | **breaks**; same edits |
| `Table/BoolB3h.lean:120`, `Table/MainP8P12.lean:136` | pass-through | re-elaborate |
| `Proof/Bytecode/BytecodeNewPartsB.lean:39-43` `nbTail`, `nbBudget` (`32 L + 58 + 24 K + 7 + pot`), `BytecodeNewLoopB.lean:35` `pot = 2100 x + 25200 (k+1)`, `BlockMembersPartsB.lean:44` `bmBudget = 2100 b + 25200`, `GroupByWordPartsB.lean:42` `gbBudget = 2000 b + 25000` | valid closed forms for any `L`, but about 10 times the true worst (289 a word in an A block). At `2^20` or more, `Fits` cannot hold | **re-proof** with amortised growth (option A) or a new function (option B) |
| `CountingSortPairsB` `csBudget = 16 x + 2070`, `CountingSortUsizeB` `csuBudget` | already tight closed forms | keep |
| `Proof/Bytecode/BytecodeOkB.lean:31-46` (`n ≤ 2^15`, `of_valid` with `< 2^16`, `length_le ≤ 2^19`) | unused anywhere (grep) | docstring or delete |
| `CtxB.pos`, `BytecodeNewPartsB.PostB` `min(len, 2^14)`; `GroupByWordB.lean:286`, `GroupByWordGrpB.lean:71` (`65535`, `u16` positions) | block size, not the input bound | none |
| `WalkB.wB`, `BusBalB.bbB`, `EvaluateB.evBudget` (point of 34) | independent of the input size | none |
| `Tactic/Addr.lean:112` `0x10000` | unrelated | none |

## 3. Budgets (question 3)

`main`'s budget is `Tb - heapStart + wB ≤ H`. Today: `Tb - heapStart = 144,214,016`, `wB = 973,907,216`, total 1,118,121,232.

**Option A, `maxVerdictWords = 2^20` (recommended within A).**

* Keep `wB` and the decoder's 64 bytes a word.
* `Bytecode::new`: `bmBudget' = 400 b + 25200` and `gbBudget' = 380 b + 25000`, so `nbBudget' = 432 L + 25224 K + 65`.
* Argument. `pairs`' collect costs at most 16 times twice its final capacity, so at most `64 z + 128`. The sorts cost `128 z + 16.5K`. `members`' growth costs at most `128 d + 256`. The `at` vectors cost at most `8 d + 8 z`. `order`, `sorted` and the result cost `48 d`, and `starts` costs `8 b + 16`. In total, at most `392 b + 17K`.
* The loop invariant `LInv114B` changes only its per-word constant. `GroupByWordGrowB`'s and `BlockMembersB`'s growth loops need the amortised sum: capacities double, so the sum is at most twice the last capacity.
* `Tb' = heapStart + 432 * 2^20 + 1,614,401`. `s14_bud` becomes `nb(n) + 64 (left) ≤ 432 (n + left)`, using `n ≤ left`.
* Total at most 1,428,506,449, a 47.9 MB margin.

**Option A, `maxVerdictWords = 2^21`.**

* The same `Bytecode::new` budget, made shape-aware: no allocation unless `L = 16 * 2^k`, so `L ≤ 2^20`.
* The decoder's invariant goes to 24 bytes a word: `NEXT + 24 (words left) ≤ Tb + owe`. The largest give-back any read needs is 24 (a phase's count word), and `owe_le_need` is already 24.
* `Tb' = heapStart + nb(2^20) + 24 * 2^20`. Total at most 1,453,672,273, a 22.7 MB margin.
* This re-proves the `64` in every decoder cut of `MainB` and `MainWR`.

**Option B, all three at `2^24`, on a frugal `Bytecode::new`.**

* Same blocks: one scratch buffer for the whole bytecode, `sort_unstable`, each kept vector allocated once at its exact length, members ordered by `sort_unstable_by_key((len, word))`.
* Measured with the same output: 173,294,592 bytes for the blocks at the `2^23` worst, plus the IV preimage 67,108,880 (production: 9,677,256 plus the preimage).
* The worst case at `2^24` is 240,403,472 + 201,326,448 + 973,907,216 = 1,415,637,136, a 60.8 MB margin, with `wB` unchanged.
* The proof needs a slot-aware budget, because a uniform 48 bytes a word does not fit. Either prove that validity leaves at most 8 slots of 16 with distinct values, or use a flat representation (values, run ends, positions: at most 14 bytes a word) and hash the IV without a preimage. With the flat representation every input word pays at most 24 bytes everywhere: `Tb' = heapStart + 24 * 2^24 + c`, total about 1.38 GB, about a 99 MB margin.

A guest-only change is not enough. An in-place `realloc` for the last block still needs 1,632,682,768 bytes at the worst (`heapip` run). A freeing `dealloc` would undo the LTO drop elimination the image relies on (`guest/Cargo.toml:15`). Enlarging the heap within the windows adds at most 256 MB (input capacity `2^24`, heap end at code base `0x80000000`): 1.745 GB, still below the 1.749 GB worst case.

## 4. Plan (question 4)

The trusted change lands last in every option, after its budgets are proved. One full `LEAN_ABORT_ON_PANIC=1 lake build Rv64mc` follows it (2170 modules rebuild).

**Option A (split bound, verdicts at `2^20`):**

* **R1, two parallel tracks.**
  - (a) New `…B2` contracts beside the old ones for `group_by_word`, `block_members`, `Bytecode::new`'s loop and `Bytecode::new` (`gbBudget'`, `bmBudget'`, `pot'`, `nbBudget'`), with their `Table` theorems. About 6 to 8 modules; the amortised growth lemma is the new piece.
  - (b) `MainB.Budget2` (`nbMax'`, `Tb'`, `nb_le'`, `tb_wB'`, `mainB_heap'`) and the `MainB`/`MainWR` cuts restated over a bound parameter `W` (`count_lt` with `W`), so that the trusted edit later only instantiates it. About 20 modules touched, mostly constants.
* **R2.**
  - Switch `S14` and `S14WR` to the `…B2` `Bytecode::new` contract and the `Table`s (`BoolB3h`, `MainP8P12`) to `Budget2`.
  - Satisfiability: `Tb' - heapStart + wB < H` (`PROVING.md` pitfall: closed sums by lemmas over variables).
* **R3, trusted.** `EndStatement.lean`: `maxInputWords := 2^24` (for `HaltsSafely`) and `maxVerdictWords := 2^20` (for `SafeVerdict`, `BoolVerdict`, `CompleteVerdict`), with docstrings ("programs of at most `2^15` instructions"). In `Final/*`, the verdict theorems take `maxVerdictWords`, and a lemma restricts `HaltsSafely`. Then the full build.

For `2^21` instead, add to R1 (b) the 24-byte decoder invariant across `MainB` and `MainWR` (about 12 cut modules).

**Option A+ (`SafeVerdict` at `2^24` as well):** after A, a functional route with no heap budget.

* `verify_stacked_opening`'s functional contract allowing abort (removing `B66`'s `Fits svBudget`).
* `WalkW.totalF` assembled from the P8 parts (`Proof/WalkW`, superseded by `WalkC`).
* `main`'s windowed partial proof over it for every input, then `MainSpecW` at the image.

This is several batches; size it in its own scope.

**Option B (all three at `2^24`):**

* **B0.** Upstream PR to `crates/verifier`: the frugal (or flat) `Bytecode::new`, with the same `evaluate` results; Rust tests; `Model/Bytecode.lean`'s `newRust` and `BytecodeOk` mirror.
* **B1.** In a fresh worktree: `scripts/regen.sh`, a new `image.sha256`, and a diff of `Rv64mc/Gen/` to measure which templates, indices and static-data facts move. This measures the blast radius before committing to B.
* **B2.** Re-prove the changed functions: their T, B and W/C contracts and `Table` theorems; re-check `EnvFacts`.
* **B3.** The decoder and `main` budgets at `2^24` (Section 3).
* **B4.** The trusted edit (one constant) and the full build.

**Proofs the constant's change breaks** (any option, at the instantiation): `MainB.DecodeAt.count_lt`; `MainB.Budget.nb_le`, `Tb`, `tb_wB`, `mainB_heap`; `MainB.S14` (`s14_newPre`, `s14_bud`, the step at `:156`); `MainB.S28B` (`taP_at`, `s28_count`); `MainB.SPa`, `SLe`, `SPh`, `S93`, `SCp`, `SFin`; `MainWR.S14`, `SPa`, `SLe`, `S28B`, `SPh`, `S93`, `SCp`, `SFin`; and through them `MainB.Total`, `MainWR.Total`, `Table.BoolB3h.mainB`, `Table.MainP8P12`, `Final.MainSpecBProof`, `Final.MainSpecWRProof` (`rv64_safeVerdict_image`, `rv64_boolVerdict_image`), `Final.CompleteImage` (`rv64_completeVerdict_image`). `rv64_haltsSafely_image` and `MainT7.main` do not break.
