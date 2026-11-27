# Defence: wave 7, track T1, batch 3 (worker W7a3): `flushes_arith` (188)

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-total-t1b-2`. Base: `1e8421369`. Head: `7d3609089`. Commits: `6c51ff14c` (frame invariant, the join's tail, the sums' branch), `5d16617d8` (`addA_ok`, `addB_ok`), `1bf8e4ddc` (`cols_ok`, `cpB_ok`), `006513b1a` (`bc_ok`, `bc_fin`), `7d3609089` `FlushesArithT.total`, `Table/FlushesT7a4.flushesArith`, ledger, README. The intermediate commits are checkpoints of the same function (each builds); a merge takes them all.

Check: `cd formal/rv64mc && campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesArithBaseT Rv64mc.Proof.Layout.FlushesArithPartsT Rv64mc.Proof.Layout.FlushesArithT Rv64mc.Table.FlushesT7a4` -> `Build completed successfully (5496 jobs)`, no warning from these modules (env `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`). Built times: `FlushesArithPartsT` 27 s, `FlushesArithT` 26 s, `FlushesT7a4` 1.4 s.

## D1. Contract (`FlushesArithPartsT.PreT`, `PostT`, `OutT`, `SpecT`)

- **What**: `PreT`: `sret` (`a0`) `StackObj sp sret 48`, 8-aligned; nothing on `opcode` (`a1`, passed to `bytecode` as `a2`, which asks nothing of it) or `flag` (`a2`, only branched on). `PostT`: `FlushesFormT env m' sret ∧ ∀ x, FFoot m' sret x → next m ≤ x`. `OutT`: `InRange sret 48`. `Stop`: `AbortStop`. Safety only (class D).
- **Why**: exactly what review 6g R1-1 says `tables` (175) needs of the builders called after its `alloc(480)` (the footprint above `NEXT` at entry, so apart from `x9`'s buffer; `Out` only `sret`, so the `Flushes` already in `tables`' frame keep their footprints).
- **Pre at call sites** (`sites2.py flushesArith`): `Tables` steps 64 and 87, `x10 = sp + 0x118` both times (frame slot of `tables`, 16-aligned `sp`), so `StackObj` and alignment are frame facts. `tables`' proof discharges it (not yet written).
- **Who uses the post**: `tables` (175), `FlushesMoveT.move`'s `hf` for the copies into `x9`, as the `tables` obligation in the ledger now records.

## D2. The frame invariant (`FlushesArithBaseT`)

- **What**: `Base env ret top regs m M := SavedT.MemOk env top F cs [ret, s0..s3] m M ∧ FlushesFormT env M (top - 376) ∧ ∀ x, FFoot M (top - 376) x → next m ≤ x` (the `Flushes` at `sp + 8` of the 384-byte frame). Carried by: `base_call` (a callee leaving the `Flushes` alone: its `out` in the frame below the slots and off the header, or allocated since entry, below the call's `NEXT` and off the footprint; returns the footprint inclusion), `base_flush` (a `Flushes` step with `PairT.OutT`, whose post gives `FlushesFormT` and `PairFootT.Grows`; `SlotOut` lies in the footprint, `slot_foot`), `base_stores` (frame stores), `base_write` (stores into the frame and into a fresh region below the footprint's start, used for the operands' block), `keep_self` (`FlushesMoveT.move` to the same address), `form_mv`, `frame_heap`, `tbl_win` (a static table's words in one window, aligned, from its `InData`).
- **Why not `PairFootT.Grows` chained + `Grows.of_empty`**: equivalent (the invariant is `Grows.of_empty`'s conclusion carried forward; `base_flush` is `Grows.trans`/`of_empty` in one step), and it composes with the part structure without threading the memory at the default store. The coordinator later pointed to T1's `Proof/Layout/FlushesBuildT.lean` (`FInv`, in commit `e474c1b77` of the other branch): I had already built `FlushesArithBaseT` and kept it, as the coordinator allowed. A later cleanup could unify them; `Base` is specific to 188's frame (384 bytes, `self = sp + 8`, five saved registers).
- **Start**: `FlushesArithT.st0_ok`: the prologue's five saved words and `Flushes::default()` (`(0, 8, 0, 0, 8, 0)` at `sp + 8`) give `Base` by `FlushesDefaultT.default` (empty footprint, so the bound holds vacuously) and `state_step`'s precondition.

## D3. Parts (cut at list indices; continuation style as `RingSwitchT`)

| part | from | calls | module |
| --- | --- | --- | --- |
| `total` entry run | 0 | `state_step`, `alloc` (failure: `panic_nounwind_fmt`), `col(2,0)` into the block `B`, `col(3,0)`, `col(4,0)` | `FlushesArithT` (post-run reasoning in `en_fin`) |
| `bc_ok` | 76 | `constant(0)` twice, the operands' stores (`cpB`), `bytecode` | `FlushesArithT` (`bc_fin`, `cpB_ok`) |
| `cols_ok` | 164 | `prod(1,2,0)`, `memory_cols`, `prod(1,3,0)`, `memory_cols`, branch on `flag` | `FlushesArithT` |
| `sumA_ok` | 222 | the two sums over the static triples, moved to `sp + 0xe0` (`shf_ok`) | `FlushesArithPartsT` |
| `addA_ok` | 310 | `col(5,0)`, `col(7,0)`, `add`, moved to `sp + 0x80` (`sha_ok`) | `FlushesArithPartsT` |
| `addB_ok` | 370 | `col(6,0)`, `col(8,0)`, `add`, moved to `sp + 0x98`, the first sum kept | `FlushesArithPartsT` |
| `fin_ok` | 432 | values copied to `sp + 0x50` (`cpv_ok`), `prod(1,4,0)`, `memory`, copy to `sret` (`cpS_ok`), return | `FlushesArithPartsT` |

Callee pres and posts sealed (`MPre`, `MPostF`, `SPre`, `SPost`, `MCPre`, `MCPost`, `BPre`, `BPost`, `SSPre`, `SSPost`, `PreS`), `MemoryIfT.APre`/`APost` reused.

## D4. Callees' preconditions at 188's sites (all proved)

- `state_step` (step 18): `st0_ok` (`self` the default `Flushes`).
- `alloc` (21): `AllocPre`, by the executor.
- `col`/`constant`/`prod` (27, 32, 37, 42, 47, 87, 101, 159, 164, 189, 194, 233): `ColPre`/`SretWin` closed by the executor (the slot `B` at 27 is the heap block: `Owned` since `B + 24 ≤ NEXT`). Their results: `col_ok` (frame slot `top - k`: `Base`, `FormT` by `TermAlT.formT_of`, `Fresh40` since the call's entry, frame `Form`s kept), `heap_keep` for the heap `Form` at `B`.
- `bytecode` (81): `cpB_ok` (`self` from `Base`; `operands` the header `(5, B, 5)` at `sp + 0x38`, `VecT` from `alloc`'s block (`BufT`, `Live`), `FormsT` of the five: `B`'s own `col` kept, the four frame `Form`s moved into `B + 24 .. B + 120`, each with its terms at or above `B + 120` (`TAbove`, they were allocated after `B`), so the stores into `B` do not touch them).
- `memory_cols` (95, 109): `mc_pre` (`address` `prod`'s result, the columns' window and alignment from the arrays' `InData` by `tbl_win`). Discharges the obligation at 188's two sites.
- sum over the mapped triples (116, 137): `s_pre` (`tbl_win`, lengths 6 and 9 words). Discharges the obligation at 188.
- `add` (170, 200): `add_pre'` (over `MemoryIfT.add_pre`: `self` `col`'s result fresh since that `col`'s entry, `other` the next `col`'s, from there). `add_ok`: `add` writes `self`'s block, fresh since the first `col`'s entry, so off the `Flushes`' footprint (below that `NEXT`: `base_call`'s heap disjunct) and off the earlier result's terms (below it), which `addB_ok` carries.
- `memory` (239): `mem_pre` (the values moved by `cpv_ok`, `address` `prod`'s).

## D5. Engineering

- `maxHeartbeats` was hit once (`bc_ok` as a single declaration with the executor run and the operands' reasoning); fixed by moving the post-run reasoning into `bc_fin` (and the entry run's into `en_fin`), not by raising the limit. No `maxHeartbeats`, `maxRecDepth` options.
- `omega` hit maximum recursion depth on goals like `top - 384 ≤ b` from `top - 376 ≤ b` inside lambdas with implicit metavariables; fixed with `Nat.le_trans (Nat.sub_le_sub_left ..)` or by giving implicits explicitly. `rfl` for `top + c + 8 = top + d` recurses: use `StateDerivedT.add_add rfl`.
- The executor reads registers through `updReg` (`(updReg ..) .x10`): passed as `rfl` facts (`r10 : R .x10 = c`) to lemmas (`termOut_in`, `termOut_stack`).
- The executor folds `env.next` of a store chain to `env.next` of its base, so `prod_ok` and `col_ok` take the `FormIn`'s lower bound as a separate `N` with `N = env.next M`.
- Memory is word-addressed (`get_ne` needs only a different address), so the chains' read lemmas exclude store addresses, not intervals (`cpB_ok`'s `rd`).

## Evidence

- Build above. Axioms: `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `FlushesArithT.total` and `FlushesT7a4.flushesArith`.
- `git diff --name-status 1e8421369 HEAD`: `A` for the three proof modules and `Table/FlushesT7a4.lean`, `M` for `README.md` and `notes/total-status.md`. No existing Lean file changed.
- `grep -E 'sorry|admit|native_decide|bv_decide|implemented_by|maxHeartbeats|^axiom'` over the four new files: none. No em or en dash. Lines at most 120 characters (checked by character count).
- `Table` hypotheses: env, clmul table, `bytecode bound`, `[&[Form]] concat bound`, `Vec<Form>::spec_extend bound`, `Form::sum map tables` (as the callees' instances ask), and the new `flushes_arith tables (InData)` (the four static tables at 188's link), added to the legend.

## Ledger

Row 188 `yes`; the `tables` obligation (188 proved, citing `FlushesDefaultT.default` and `Grows.of_empty` as the coordinator asked); notes at 188's sites in the `state_step`, `memory`, `memory_cols`, `bytecode`, `add` and sum-over-mapped-triples obligations; legend entry `flushes_arith tables (InData)`; README `Proof/` bullet and `Table/` list.

## Not done

- `flushes_deref` (190): not started; I stopped for context budget, not for an obstacle. Notes for whoever takes it: its frame and `self` offset differ (`self = sp + 0x30`), so `FlushesArithBaseT.Base` does not apply as is (it is specific to 188's 384-byte frame); T1's `FlushesBuildT.FInv` may fit. The coordinator's tip applies: 190 stores `Flushes::default()` only after five calls, so the bound obtained from the default store is `NEXT` at that point; weaken it to `NEXT` at 190's entry by `NEXT`'s monotonicity across those calls. Callees all total: `sumChain` (203, `SumChainT`), `sum3` (204), `memory`, `memory_cols`, `bytecode`, `state_step`, `col`, `prod`. The lemmas `col_ok`, `heap_keep`, `shf_ok`-style store-chain lemmas, `tbl_win`, `mc_pre`, `mem_pre` show the shapes it will need.

## Where to look hardest

- `base_call`'s heap disjunct and `add_ok`: `add` writes `self`'s whole block at entry (`FormAddT.OutT`); the proof that this block avoids the `Flushes`' footprint goes through `hfoot : ∀ x, FFoot M self x → x < N` with `N` the first `col`'s entry `NEXT` (inclusions `sub1`, `sub2` back to the memory before the `col`s).
- `cpB_ok`: the operands' `VecFormT` (header words, `BufT` from `alloc`'s block, five `Form`s); `TAbove` (capacity-based) is what keeps the four moved `Form`s' terms outside `[B, B + 120)`.
- `en_fin`'s `hFB` (the footprint below `B`): `FFoot` after the `col`s is included in `FFoot` after `state_step`, which lies below `NEXT` there, at most `B` (`alloc`'s post).
