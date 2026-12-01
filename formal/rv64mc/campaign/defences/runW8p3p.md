# Defence: wave 8, track P3p (batch 1)

- Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3p`.
- Base `97bb20f34` (Merge wave 8 tracks P3n and P3o). Head `1a751c349`.
- Commits:
  - `8d085fa04` feat(formal): rv64mc Bytecode::evaluate returns the model's evaluate, windowed (item 1, 161)
  - `879f0209e` feat(formal): rv64mc multilinear_eval::<K> returns the model's value, windowed (item 2, 59)
  - `1a751c349` feat(formal): rv64mc Vec<E>::clone copies its source's elements, windowed (item 3, 55)
- Build logs: `b0.log` .. `b5.log` beside this file.

No post in this batch is one-directional: 161 and 59 state `ResultEAt` of the Model's `Option` (a `match`, the tag pinned in both cases); 55 returns a plain copy (no `Err`, no Model `none`), stated as an equality of the result's elements with the source's. Nothing added to `campaign/scope-completeness.md`.

## Decision 1: `Bytecode::evaluate` (161) functionally

**What.** `Rv64mc/Proof/Bytecode/EvaluateW/`:
- `Model.lean`: `evalVal` (the Model's value where the sizes match), `evaluateRust_some`, `evaluateRust_none`, `length_eqKernelRust`, `eSum_map`, `getD_limbs`, `bval_eq` (`ESumBlocksW.bval` of the low weights' limbs is `limbs (blockValueRust LW b)`), `terms_eq`, `terms_take` (the zip truncated to its length gives the same terms), `value_eq` (the sum `ESumBlocksW` returns is `limbs (evalVal bc pt)`).
- `Mem.lean`: `BlocksAt` (`BytecodeAt.blocks`' predicate), `halvesAt_keep`, `memberAt_keep`, `blockAt_keep`, `blocksAt_keep` (kept under `HeapKept` and the header's `Keeps`), `blockData_of`, `blocksData_of` (a block header gives `ESumBlockW.BlockData` and its count).
- `Base.lean`: the contract. `EvalData env bc pt regs m` (structure): `pre : Spec.Bytecode.Evaluate.Pre env bc pt regs m`, `len : bc.len < 2^64`. `PreF := EvaluateT.PreT ∧ EvalData`. `FnT := ∀ bc pt, HoldsT … (PreF env bc pt) (Spec.Bytecode.Evaluate.Post bc pt) (SretOut 24) (Stop := AbortStop)`; `specW` the `HoldsW` form; `ofT`.
- `Tail.lean`: `heapKept_chain`, `elist_take`, `zip_ok` (23's `ZipData` from the iterator's words and the blocks', high and low weights' data), `post_okF`, `tailF` (`EvaluateT.tail`'s run over `ESumBlocksW.SumFnT`, instantiated with `bc.blocks.take n`, `HW.take n`, `LW`, `n = min |blocks| |HW|`).
- `EvaluateW.lean`: `pro_keep'`, `live_of_fresh`, `heapKept_mid`, `shl_eq`, `heapKept_one`, `elist_drop`, `at66F`, `pro_elist`, `pro_live`, `pro_heap`, `shl4`, `total : FnT`.
- `Rv64mc/Table/BytecodeP8P3p.lean`: `bytecodeEvaluateF`, `bytecodeEvaluateW` over `MultilinearP8P2l.eqKernelF` and `FieldP8P3o.eSumBlocksF`; hypotheses `hd` (clmul table), `hdiv` (`Scaled::new`'s word), `hnext`, `hend`.

**Why.** The brief's route: `EvaluateT`'s cut points (prologue, the two `eq_kernel`s, `at66`, `tail`) with values. Both `eq_kernel` calls go through the same callee index with different ghost points; `rv_symT` takes the first matching instantiated contract, so the run is split: one run to the first call's return (instruction 56) with `hek (pt.take (min |pt| 14))`, then one run to 66 with `hek (pt.drop (min |pt| 14))`. The first call's `hret1_*` are copied (`c14` .. `c25`, `ck1`, `ck2`) before the second run shadows them. `ZipData` (owed to 23 by P3o) comes from `BytecodeAt.blocks` kept from the entry: the heap is kept (`HeapKept`, the strict `< NEXT` form, needed for the positions' bytes whose doubleword may straddle `NEXT`) across the prologue (`pro_heap`), both calls (`heapKept_mid`, from the calls' `keep*_2` and their outs in the frame) and the iterator's eight stores (`heapKept_chain`); the bytecode's header is the caller's (`Owned`, below `NEXT` or at or above `top`), kept by `hK''` / `ch_keep`. The low weights' header is in the frame at `top - 160`, kept by the second call (`hk2`, its out at `top - 136`); both eq tables are live because `eqKernelRust` is never empty (`length_eqKernelRust`), so `Fresh` gives `Live`.

The Model's size check is `pt.length < 64 ∧ bc.len = 2 ^ pt.length`; the code compares the length word with `1 << (len & 63)`. `EvalData.len` (`bc.len < 2^64`) makes the word equality imply `bc.len = 2^|pt|` on the `Ok` path (`hev`). The `Err` direction needs no bound: a word inequality implies the `Nat` one. Rejected: putting `bc.len < 2^64` into `BytecodeAt` (an existing statement) or proving `Evaluate.spec` itself (windows-free, would need a partial rerun without `Windows`).

**Claims.**
1. No existing statement or proof changed: `git diff 97bb20f34..HEAD --stat` touches only new files, `README.md` and `notes/status.md` (and, in commit 2, `EvaluateW/Tail.lean`, new in commit 1: `res_ok` moved to `Proof/Field/ResultEOk`).
2. The post is two-sided: `Spec.Bytecode.Evaluate.Post` is `ResultEAt m' (regs .x10) (Model.evaluateRust bc pt)`; the two `Err` returns (point too long, length mismatch) are proved against `evaluateRust_none` with tag `1` and `MultilinearSize = 0 ≠ ResultUnit.Ok.tag`; the `Ok` return against `evaluateRust_some` with tag `0` and the limbs (`Field.res_ok`, `value_eq`).
3. `PreF` at the one call site (`python3 campaign/scripts/sites2.py bytecode_Evaluate`: `Verifier/Bus/VerifyBusBalance 344`, `x10 = x2 + 0x2c8`, `x11 = load (x23 + 0x90)`, `x12` loaded from `x2 + 0x248`): `EvaluateT.PreT` is what the T proof of 48 already discharges there; `EvalData.pre` is `Spec.Bytecode.Evaluate.Pre`, the class-C contract's precondition (slot in `verify_bus_balance`'s frame, so `InFrame`; the bytecode `BytecodeAt` of what `Bytecode::new` built in `main`'s frame, `Owned` there; the point a slice of `bus_balance`'s bytecode point, live); `EvalData.len` holds of any bytecode `Bytecode::new` returns: `Model.newRust ws` has `len = ws.length`, the words in memory, so below `2^64` (`BytecodeNewW.PostF`'s `ResultBytecodeAt`). These are owed by 48's functional proof (row 161 of `notes/status.md` says so).
4. `Post` (the result at the slot) is what `verify_bus_balance` reads after the call: `Model.busRust`'s `TM.ofOption (evaluateRust bc bytecodePoint)` (`Model/Bus.lean:388`), the `Err` tag ending the bus check, the `Ok` value entering the balance.
5. 23's `ZipData` is discharged in Lean (`zip_ok`), each field from the iterator's eight stores read back (`ch_0`, `ch_16`, `ch_32`, `ch_40`, `ch_48`, `ch_c`).
6. Axioms of `EvaluateW.total`, `BytecodeP8P3p.bytecodeEvaluateF`, `bytecodeEvaluateW`: `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`.
7. Heartbeat raises, each measured by `#count_heartbeats in` on a deleted scratch copy (run with `campaign/scripts/lean-check.sh`): `tailF` `Used 343078` (limit 515000), `total` `Used 462989` (limit 700000). `at66F` `Used 8703` (default).

**Evidence.** `campaign/scripts/lean-slot.sh --timeout 3500 lake build Rv64mc.Proof.Field.ResultEOk Rv64mc.Proof.Bytecode.EvaluateW.Tail Rv64mc.Proof.Bytecode.EvaluateW Rv64mc.Table.BytecodeP8P3p Rv64mc.Proof.Multilinear.MultilinearEvalKW Rv64mc.Table.MultilinearP8P3p` -> `Build completed successfully (5534 jobs).`, rc 0, no warning from these modules (`b4.log`). `grep -nE "sorry|admit|axiom |native_decide|bv_decide|implemented_by"` over the new files: only `#print axioms` lines. Line lengths at most 120 and no dashes (Python check).

## Decision 2: `multilinear_eval::<K>` (59) functionally

**What.** `Rv64mc/Proof/Multilinear/MultilinearEvalKW.lean`: `FnT := HoldsT … (MultilinearEvalKT.PreT env) Spec.Multilinear.MultilinearEvalKV.Post (SretOut 24) (Stop := AbortStop)`, `specW`, `ofT`, `limbs_eNew`, `eval_eq` (`multilinearEvalRust [a, z] [r] = some (a + (Scaler.new r 1).mul (a + z))`), `IInvF` (`KT.IInv`, the buffer's four words `a1, 0, a2, 0`, the scaler `ScalerAt` of `Scaler.new (ofLimbsW (a3, a4)) 1` at `top - 120`), `fin_okF`, `mid_okF`, `entry_okF`, `total`. `Rv64mc/Proof/Field/ResultEOk.lean`: `res_ok`, shared with decision 1. Table `Rv64mc/Table/MultilinearP8P3p.lean`: `multilinearEvalKF`, `multilinearEvalKVW` (named apart from `BoolB1bI.multilinearEvalKW`), over `MultilinearP8P3k.scalerNewF`, `MultilinearT.scalerMul`, `RuntimeT.alloc`, `AllocT.reserveE`, `RuntimeT.handleError`; hypotheses `hd`, `hdiv`, `hnext`, `hend`.

**Why.** `MultilinearEvalKT`'s run with values: `Scaler::new` and `Scaler::mul` by `MultilinearEvalEW.newVal`, `mulVal` (their functional total contracts), the one fold by `MultilinearEvalEW.step_pair`; the arguments `a1` .. `a4` carried in `x21`, `x20`, `x19`, `x18` from the prologue to the stores and `Scaler::new`'s call. The brief asks for two-sidedness on `MultilinearSize`: the compiled function has no size check (its one call site's sizes are compiled in, `MultilinearEvalKV`'s docstring), and the Model's check passes for two entries and one coordinate (`eval_eq`); the post is `ResultEAt` of the Model's `Option`, so a `none` would have to show the `Err` tag, which is the two-sided form. The precondition is `KT.PreT` alone: the template reads no slice, so `MultilinearEvalKV.Pre` (the slot owned) is a conjunct of it.

**Claims.**
1. `PreT` at both call sites (`sites2.py multilinearEvalK`: `Verifier/Walk 436` and `484`, `x10 = x2 + 0x2c0`, a slot of `walk`'s frame): what `MultilinearT7d.multilinearEvalK`'s callers' T proofs already discharge; no value conjunct is asked, so not vacuous.
2. `Post` is what `walk` reads at both sites: the public-input claim's value, `Model.multilinearEvalRust [K(low), K(high)] [public_challenge]`.
3. Axioms of `MultilinearEvalKW.total`, `multilinearEvalKF`, `multilinearEvalKVW`: `[propext, Classical.choice, Quot.sound]`, pinned. No heartbeat raise.

**Evidence.** Same build as decision 1 (`b4.log`), rc 0.

## Decision 3: `Vec<E>::clone` (55) functionally

**What.** `Rv64mc/Proof/Runtime/CloneEF.lean`: `Src es` (the source `EListAt es`, `|es|` in `a2`, apart from the slot or empty), `Dst es` (the result's buffer `EListAt es`, its capacity `a2`), `ClonePreF := CloneT.ClonePreT env 16 ∧ Src`, `ClonePostF := ClonePostT env 16 ∧ Dst`, `CloneSpecF`, `specW`, `ofF`, `dst_nil`, `src_len`, `dst_copy` (two words per element through `CloneUsizeF.word_of_copy`), `e_totalF`. Table `Rv64mc/Table/RuntimeP8P3p.lean`: `cloneEF`, `cloneEW` (hypotheses `hnext`, `hend`).

**Why.** `CloneUsizeF`'s pattern on `CloneT.e_total`: the same run (`clone_closeF 4`), the copied bytes read back as words, an element's two limbs the words `2k` and `2k + 1`. The apartness conjunct is `CloneESpecR`'s (the slot's header is written before `memcpy` reads the source).

**Claims.**
1. `ClonePreF` at its sites (`walk` 353, 429, 477, `Spec/Runtime/CloneR`'s docstring): `ClonePreT` is the T proof's; `Src` is the source vector's memory list, and the slot is in `walk`'s frame while the source is in the heap or empty, as `CloneESpecR` records.
2. `ClonePostF` gives `walk` the copy's elements (`Dst`) and the T post (`VecT`, the length, freshness).
3. Axioms of `CloneEF.e_totalF`, `cloneEF`, `cloneEW`: `[propext, Classical.choice, Quot.sound]`, pinned. No heartbeat raise.

**Evidence.** `campaign/scripts/lean-slot.sh --timeout 3500 lake build Rv64mc.Proof.Runtime.CloneEF Rv64mc.Table.RuntimeP8P3p` -> `Build completed successfully (5030 jobs).`, rc 0, no warning from these modules (`b5.log`).

## Not done

- Item 3's other leaves, not started for context: `Vec<(StackWeight, E)>::extend` 64, `from_elem` 159/160, the shunts 171, 172, 183. Routes: 172 (`GenericShunt` over `multilinear_eval::<E>`) over `MultilinearEvalEW.FnT`, its residual `Err` stored iff the Model's `mapM` fails; 171 over `next_scalars`' functional contract; 183 over `PlacementNextT`; 64 over `ExtendDesugaredWT`'s weights; 159/160 over `FromElemFormT`/`FromElemVecFormT` with the clones' values (`CloneFormsFreshT`).
- The windows-free `Spec.Bytecode.Evaluate.spec`, `MultilinearEvalKV.spec`, `CloneESpecR`: not proved (the windowed contracts are).
- 48's functional proof must discharge `EvalData` at its site 344 (claim 1.3).

## Where to look hardest

- `EvaluateW.total`'s two runs: the first call's facts copied before the second run (`c14` .. `ck2`); in the branch `|pt| ≥ 14` the first call's names are `hret2_*`/`m2` and the second call's `hret1_*`/`m1` (the executor's numbering), check they are passed to `at66F` in call order.
- `hev`: `bc.len = 2^|pt|` from the word equality and `EvalData.len`; the `Err` branches' `evaluateRust_none`.
- `tailF`'s `hsu`: the instance `(bc.blocks.take n) (HW.take n) LW` with `n = min |bc.blocks| |HW|`, and `h40` per branch (`hbL`, `hhL`, the branch's `hc`).
- `heapKept_mid`/`heapKept_one`: the calls' outs are frame ranges, so every word below `NEXT` is kept.
- `MultilinearEvalKW.mid_okF`: the buffer's four words read at `m1` through `Scaler::new`'s `keep1_2` (`kq`).

## Process note

A scratch file holding the first version of `EvaluateW.total` was deleted by a chained `rm` after a failed edit script; `total` was rewritten from the session's edits and re-checked (the committed version is the one built in `b2.log`/`b4.log`, heartbeats re-measured on it).

## Coordinator note (review R1)

R1-1: claim 3 is wrong: 48 cannot supply `EvalData.len` from `VerifyBusBalance.Pre`/`PreR` (only `BytecodeAt.len`, unbounded), and `specR` is false without `bc.len < 2^64`; rows 161 and 48 and `notes/walk-obligations.md` record it. The length bound in `Bytecode::new` comes from `New.Pre`'s slice and `newRust`'s `len = ws.length`, not from `ResultBytecodeAt`.
