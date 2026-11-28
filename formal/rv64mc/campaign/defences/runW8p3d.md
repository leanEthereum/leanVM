# Defence: wave 8, track P3d (derive_config and the WHIR mid layer), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3d`. Base `4e459f258`. Head `ab84667c2`. Commits:

* `b70dcd8af` feat(formal): rv64mc WBufW.of_copy and of_grown, a word buffer across a byte copy and grow_one (item 1)
* `ec07ee661` feat(formal): rv64mc derive_config's ladder from whir_queries' answer, and the last fold's bound (item 2, model)
* `8e5d66d35` feat(formal): rv64mc derive_config computes Model.deriveConfigRust, windowed (item 2)
* `ab84667c2` feat(formal): rv64mc ext_row computes Model.extRowRust, windowed (item 3, `ext_row` 82)

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Files: new Lean files; additions (no statement changed) to three existing proof files, `Proof/Runtime/WBufW.lean` (`of_copy`, `of_grown`, two imports), `Proof/Runtime/EBufW.lean` (`push`), `Proof/Whir/DeriveConfigW/Model.lean` (`last_fold_le`, `of_queries`); `README.md` (the `Proof/` bullet, the `P8` list of the `Table/` bullet) and `notes/status.md` (rows 75 and 82). `git diff 4e459f258 --name-status` prints exactly these (13 lines). No trusted statement, spec, existing contract or existing proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` (a Python scan of every new or changed `.lean` file for those words outside `#print axioms` lines prints nothing; it also checks lines over 120 characters counted in characters and U+2013/U+2014: nothing). `decide +kernel` once more, in `DeriveConfigW/Model.lean` (`queriesOk_window`, the pattern of `shapeOk_window` beside it).
* Pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `Table/WhirP8P3d.lean` (`deriveConfigF`, `deriveConfigW`, `extRowF`, `extRowW`), `DeriveConfigW.total`, `ExtRowW.total`, `WBufW.of_grown`, `DeriveConfigW.last_fold_le`, `DeriveConfigW.of_queries`.
* Evidence, after the last edit, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.WhirP8P3d Rv64mc.Table.WhirP8P3c Rv64mc.Table.WhirP8P3b` gives `Build completed successfully (5562 jobs).` (the lakefile sets `warningAsError`, so no warning in any built module; P3c and P3b are rebuilt because `WBufW` and `EBufW` changed). `campaign/scripts/lean-check.sh <f>` on each of the 11 new or changed Lean files prints only its timing (log `scratchpad/runW8p3d/checks.log`; slowest `ExtRowW.lean` 12.8 s, 4.1 GB).
* Caveat found on the way: `lean-check.sh` runs `lake env lean`, which does not read the lakefile's `autoImplicit = false`, so it accepted a free `env` that `lake build` rejected (fixed in `queries_none`). The `lake build` above is the evidence that counts.

## D1. Item 1: `WBufW.of_copy`, `WBufW.of_grown`

* **What**: `of_copy` is `Transcript.WordsAt.of_copy` (already in `Proof/Transcript/Bytes.lean`) under `EBufW.of_copy`'s name and argument order. `of_grown`: a header `h` whose buffer held `ws` (at most its old capacity many) holds them at the new pointer after `grow_one`, from `Grown` (bytes up to the old capacity copied) and the old and new `BufT` (both pointers aligned when there is an element).
* **Why `of_grown` beside `of_copy`**: every `grow_one` caller (`derive_config` four times) has the same shape; the alignment of both ends comes from `BufT`, the length bound from the header.
* **Used by**: `DeriveConfigW.Cts.grow_r`, `Cts.grow_f`.

## D2. Item 2: `derive_config` (75)

* **What**: `Proof/Whir/DeriveConfigW.lean`: `FnT := HoldsT env p i need (PreT env) (PostW env) (SretOut Layouts.ResultWhirConfig.byteSize) (Stop := AbortStop)` with `PostW := DeriveConfigT.PostT ∧ DeriveConfig.Post` (P3c's proposal), `specW` (`HoldsW`, same pre and post), `ofT` by `holds_abort_code`, `total`. The precondition is exactly `DeriveConfigT.PreT`, which already contains `DeriveConfig.Pre`. Table: `Table/WhirP8P3d.deriveConfigF`, `deriveConfigW` (hypotheses: the `WHIR_QUERIES` tables `hdata`, `hnext`, `hend`, the same as `Table/WhirT5b.deriveConfig`).
* **How**: `DeriveConfigT`'s parts re-run, each invariant the old one with conjuncts added at its end (so the executor's hypothesis numbering and the old scripts carry over): `Cts top fs rs M` (`DeriveConfigW/Cts.lean`: `folds`' words at the pointer in slot `top - 184`, `log_inv_rates`' at `top - 160`, and the two buffers apart over their capacities), the passes' count `c.toNat = (log_n - 12) / 4` in the loop's invariants, the read-back rate and fold in `x23`, `x26` (`AInvW`), `r + 3` in `x22` (`G0InvW`, `E2InvW`). The contents are hidden from the executor (`have hX : True → _`) and re-established after each run by `Cts.push_r_stk`, `Cts.push_f_stk`, `Cts.stk_push_f` (the stores of each part, in their order), `Cts.grow_r`, `Cts.grow_f` (`grow_one`: the moved buffer by `of_grown`, the other kept by the frame, the moved one fresh so apart), `Cts.init` (the entry: `[6]`, `[r]`).
* **Values**: the head reads `rates[j+1] = r + 3 (j + 1)` and `folds[j+1] = 4` (`rv_get`, `fv_get` over `ratesOf`, `foldsOf`); the pass stores `r + 3 (j + 1) + 4 - 1 = r + 3 (j + 2)` (`add4m1`, `rv_succ`) and `4` (`fv_succ`). The entry's `r + 3` is the executor's own `regs .x12 + 3#64`.
* **Unreachable paths**, refuted from `QueriesOk` (`adm`: `16 ≤ log_n ≤ 30`, `1 ≤ r ≤ 4`, from `of_queries`): the "no ladder" branch (`-7 <u log_n - 12`), `e3`'s "no further pass" (`(log_n - 12) >> 2 = 0`, `cnt_eq`), and the count check's `Err(QueryCountLadder)` (`of_queries`: the counts are as many as the folds, so `ql = n`).
* **Post** (`Exit.post_of`): from `OkCfg` (the old `PostT`'s content, proved before the stores' contents are needed) and both vectors' words: `Model.deriveConfigRust = some ⟨ratesOf, foldsOf, qs⟩` (`of_queries`), each vector `FreshVecW` (pointer, capacity, length the counts', words, fresh since the entry), the counts' length and `DataWords`. The `Err(WhirShape)` path: `whir_queries` returned null, so `whirQueriesRust = none` (`queries_none`), so `deriveConfigRust = none`, and the slot's first word is the niche.
* **The `Ok`'s stores keep both buffers** (`Exit.KS.tmp`, `KS.sret`): the buffers are fresh since the entry (`Hd`'s last conjunct) and the slot is `Owned` at the entry (below `NEXT` or on the caller's stack).
* **Corollary owed by review R1-1 of P3c**: `DeriveConfigW.last_fold_le`: wherever `deriveConfigRust logN r = some c`, `c.folds.getLastD 0 = 4` and `≤ 2 ^ (logN - c.folds.sum)`, from `shape` and `mu ≥ 2`.
* **Pre at the call site** (`python3 campaign/scripts/sites2.py deriveConfig`): one site, `verify_whir`'s closure 1 (74) step 22, `a0 = sp + 0x140`. `PreF` is `DeriveConfigT.PreT`, which `VerifyWhirT`'s total proof already discharges there (it takes `DeriveConfigT.specT`); nothing new.
* **Post users**: `verify_whir`'s closure 1 (74, class C): the ladder's rates and folds (`Model.verifyWhirRust` zips `config.folds` with `config.logInvRates`), the counts; `MainSpecB` (scope-mainspecB T6): `mu ∈ [2,5]` and at most six levels from `shape`, `fold ≤ 2^mu` from `last_fold_le`. `PostT` is kept so that a total-style caller keeps its window facts.

## D3. Item 3, `ext_row` (82)

* **Why this one first**: the brief's order is `novel_eval`, `Subspace::new`, `subspace_roots`, `ext_row`, `induced_weight`. `novel_eval` calls `novel_basis` (116, class C, no functional contract), `Subspace::new` calls `subspace_roots` (126, class C), and `induced_weight` calls `Subspace::new`: each of the others needs an unlisted or later function's functional contract first, and a `Table` theorem may not take one as a hypothesis. `ext_row`'s callees (`reserve`, `alloc`, `handle_error`) are total and need no values.
* **What**: `Proof/Whir/ExtRowW.lean`: `PreF := ExtRowT.PreT ∧ ExtRow.Pre`, `PostW := ExtRowT.PostT ∧ ExtRow.Post`, `FnT := ∀ ws, HoldsT … (PreF env ws) (PostW env ws) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)`, `specW`, `ofT`, `total` (over `total_raw` with `ExtRow.Pre` sealed as `ExtraS`, P3c's pattern). Table: `Table/WhirP8P3d.extRowF`, `extRowW` (hypotheses `hnext`, `hend` only).
* **How**: `ExtRowT`'s parts re-run with values: `RInvW` (the words `ws` at `a1`, live at the entry), `LInvW` (the words kept, the buffer holding `ev ws (n - k)`, the limbs of the first `n - k` pairs), `FinInvW` (the buffer holding `(extRowRust ws).map limbs`). The loop's pass reads `ws[2t]`, `ws[2t+1]` (`WBufW.get`) and pushes them (`EBufW.push`, new, `ExtRowW.ev_succ` from `take_succ` and `limbs_ofLimbsW`); the last pass gives the whole value (`take_half`: the odd word is dropped). The words are kept by the stores (the buffer is fresh since the entry, the words live before it), by `reserve`'s frame (`WBufW.frame`, `GrowOut` on the stack), and at the entry by `alloc`'s frame and the stack stores (`ws_call`, `ws_stk`).
* **Post** (`post_of`): the header's three stores into the slot give `VecAt EListAt` (pointer, capacity, length `n`, contents kept: the slot is `Owned`, the buffer empty or fresh) and the freshness.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py extRow`): `verify_whir`'s closure 1 (74) step 423 (`a0 = sp + 0x228`, `a1 = x25`, `a2 = x23`), and its closure 0 (86, class D) step 16, a tail call passing its own `a1`, `a2` on. `ExtRowT.PreT` is what the total proofs of those callers already discharge (`ExtRowT.specT`). `ExtRow.Pre` (slot `Owned`, `SliceArgs WordsAt`, `Live` words) is the first contract's precondition; both callers have no partial proof, so this is argued, not checked in Lean: the words are a Merkle opening's row, read into a heap vector before the call.
* **Post users**: `verify_whir`'s lanes (`Model.lanesOfRust` takes `extRowRust row` at levels after the first), class C/D.

## Not done

* **`novel_eval` (80)**: needs `novel_basis` (116) computing `Model.novelBasisRust` first (its only callees are `novel_basis` and the `E::sum` closure 18, which is A). `novel_basis` is class C with a 773-line total proof (`NovelBasisT`): a functional proof carries the basis's words through the products' loop (`base_mul`), `reserve` (which may move the basis: `Grown`, as `of_grown`), the `memcpy` of the products after the basis (`WordsAt.of_copy` into the tail) and the truncation. Not attempted for budget.
* **`Subspace::new` (76)**: needs `subspace_roots` (126, class C, 165 instructions, 4 loops, `memmove` for `layer.remove(0)`, whose contract was found false earlier and corrected but is not proved) computing its value first. Not attempted.
* **`subspace_roots` (126)**: as above; its `memmove` call would need `MemmoveSpec`'s corrected form proved, or a functional `memmove` total contract.
* **`induced_weight` (97)**: needs `Subspace::new` (76) functional.

## Where to look hardest

* `DeriveConfigW/Cts.lean` `Cts.grow_r`, `Cts.grow_f`: the apartness after the move (the new buffer at or above the old `NEXT`, the other buffer live below it) and the header words of the vector not grown read through `grow_one`'s frame.
* `DeriveConfigW/Loop.lean` `a_okW`: the stored word is the executor's term `R .x23 + R .x26 + -1`; only the list is rewritten (`e`), not the memory term, so that the hidden `Cts` matches the executor's memory.
* `DeriveConfigW/Exit.lean` `exitW`: the `Err(QueryCountLadder)` branch refuted by `hqn : ql = ofNat n` from `of_queries` and `XInvW`'s `n = (log_n - 12) / 4 + 2`.
* `DeriveConfigW/Model.lean` `of_queries`: evaluation over the 155 cases of the window, like `shape`; its content is the statement.
* `ExtRowW.lean` `loopW`: `ev ws (n - k)` against the cursors `x19` (`a1 + 8 + 16 t`) and `x11` (`buffer + 8 + 16 t`), and the exit's `k = 1` from `x19 + 16 = x9`.
