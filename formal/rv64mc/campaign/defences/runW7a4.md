# Defence: wave 7, track T1, worker W7a4: `flushes_deref` (190)

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-total-t1b-3`. Base: `118b8c2d2`.

## Plan (written before the proof)

Frame 480 bytes (`top = sp + 480`); saved `ra, s0..s4` at `top - 8 .. top - 48`; `self` (the `Flushes`) at `sp + 0x30 = top - 432`; the two sums at `sp = top - 480` and `sp + 0x18 = top - 456`. Body (labels = instruction numbers, pc = 2 * label + 1):

| part | from | calls | what |
| --- | --- | --- | --- |
| `total` | 0 | `col`, `prod` x4, `memcpy` | five `Form`s at `top - 168 .. top - 48`, the first iterator's header at `sp + 0x30`, the three copied to `sp + 0x48`; then the stores of the second iterator (labels 50 to 64) |
| `p65` | 65 | `sumChain`, `col`, `prod`, `prod`, `sum3` | the sums at `sp`, `sp + 0x18` |
| `p90` | 90 | `state_step`, `alloc` | `Flushes::default()` at `self`; `FInv` starts here, with lower bound `NEXT` at label 90 (`m0`), weakened to the entry's at the end |
| `p103` | 103 | `col` into `B`, `col` x4 into `top - 264, -240, -216, -192` | as 189's `p19` |
| `p128` | 128 | `bytecode`, `prod` | the copy into `B` and the header `(5, B, 5)` at `top - 216` (`x18 = 5`), as 189's `p44` |
| `p167` | 167 | `memory_cols` (`d_c8`, 1), `prod` | |
| `p181` | 181 | `memory` (values: the sums), `prod` | |
| `p193` | 193 | `memory_cols` (`d_c16`, 2), copy to `sret`, return | as 189's `p84` |

Invariants after label 90: `MemOk` (six saved words), `FInv env m0 self N M` (`FlushesBuildT`, its lower bound `next m0`), and `Sums`: both sums `FormT` with their terms below `next m0`. Every call after label 90 writes only frame words at or above `self`, the block `B` or memory at or above `next m0` (fresh, or the `Flushes`' spare slots, which `FInv` places at or above `next m0`), so `Sums` is kept (`Sums.keep`); this is why `FInv` is instantiated at `m0` rather than at the entry: the sums' terms lie in `[next m, next m0)`, which a lower bound of `next m` would not separate from the spare slots.

The plan was followed, with one change: the first executor run (`total`) stops at label 41 (pc 83), not 65, and `p41` covers the first iterator's header stores, `memcpy` and the second iterator's stores (one call).

## Header

Head: `a4e0bc5f4`. Commits (each builds): `d6f52efb9` `FlushesDerefBaseT`; `ead09be33` `FlushesDerefTailT` (`cpb_ok`, `p193`, `p181`, `p167`); `72d6446ba` (`p128`, `p103`); `817a5e973` `FlushesDerefT` (`p90`); `9c91c8e0b` (`p65`); `1a346af02` (`p41`); `3b55d276b` `total`, `Table/FlushesT7a6.flushesDeref`; `a4e0bc5f4` ledger, README. The checkpoints are parts of one function; a merge takes them all.

## D1. Contract (`FlushesDerefBaseT.PreT`, `PostT`, `OutT`, `SpecT`)

- **What**: `PreT`: `sret` (`a0`) `StackObj sp sret 48`, 8-aligned. `PostT`: `FlushesFormT env m' sret ∧ ∀ x, FFoot m' sret x → next m ≤ x`. `OutT`: `InRange sret 48`. `Stop`: `AbortStop`. Safety only (class D). The same shape as 188's and 189's.
- **Why**: what review 6g R1-1 says `tables` (175) needs of the builders called after its `alloc(480)`.
- **Pre at the call site** (`sites2.py flushesDeref`): `tables` step 127 (one site), `x10 = sp + 0x118`, a frame slot of `tables` (the slot every builder after the alloc writes, its `Flushes` then moved), 16-aligned `sp`. `tables`' proof (not written) discharges it.
- **Who uses the post**: `tables` (175), `FlushesMoveT.move`'s `hf` for the copy of this `Table` into the `x9` buffer; `Out` keeps the `Flushes` already in `tables`' frame.

## D2. Invariants and why `FInv` starts at label 90

- `FlushesBuildT.FInv` reused unchanged (not `FlushesArithBaseT.Base`, which is 188's frame). `FInv env m0 self N M` with `m0` the memory after `Flushes::default()` (`ds_ok`, `FInv.init` at `m := m0`), not the entry. The sums' terms were allocated between the entry and `m0`; with `m0` as lower bound, every write after label 90 (the `Flushes`' spare slots, fresh blocks, `B`, frame words at or above `self`) is at or above `next m0` or in the frame above the sums' headers, so the sums are kept (`FlushesDerefBaseT.Sums`, `Sums.keep`, threaded through `fstep`, `pstep`, `alloc_step`, `cpb_ok`). At the end `fin_ok` weakens the footprint bound from `next m0` to `next m` (entry) by `hm0 : next m ≤ next m0` (`MemOk.next_le` at label 90): the coordinator's tip.
- `FInv.step` is used as is: every `Flushes` step of 190 (`state_step`, `bytecode`, `memory_cols` x2, `memory`) is called with `self` and its `Grows` relative to its own entry; no weaker step lemma was needed (190 has no `state_derived`).
- `SavedT.MemOk` with six saved words (`ra`, `s0` to `s4`, `K = 48`); `Hi` the untouched `s5` to `s11`; `x18 = 5` carried into `p128` for the header `(5, B, 5)` (`cpb` takes the stored value `v`, `cpb_ok` asks `v = 5#64`).
- Before label 90 only `MemOk` and the frame `Form`s are carried: `fr_step` (a call writing one frame slot `[d, d + 24)` keeps `MemOk` and every `Form` whose header lies in the frame apart from `d`, by `FlushesBuildT.form_keep`), `col_form` (`TermAlT.formT_of`, the `FormIn` lower bound `lo` given separately because the executor folds `NEXT` of a store chain to its base).

## D3. Parts

| part | pc | calls | lemma(s) |
| --- | --- | --- | --- |
| `total` | 0 to 83 | `col`, `prod` x4 into `top - 168 .. top - 72` | `pro_ok`, `col_form`, `fr_step` |
| `p41` | 83 | `memcpy` (the three `Form`s to `top - 408`) | `cp_mem` (saved words, `NEXT`, heap kept, copied words read from `M` via `SumFlatT.cp_word`), `st2_rd`, `cp_sc` (sumChain's `PreT`: both `IterF`, elements by `mv` = `FormT.move`) |
| `p65` | 131 | sum over the chain, `col`, `prod`, `prod`, `sum3` | `fr_step`, `col_form`, `s3_pre`, `sums_of` |
| `p90` | 181 | `state_step`, `alloc` | `ds_ok`, `fstep`, `alloc_step` |
| `p103` | 207 | `col` into `B`, `col` x4 into `top - 264 .. top - 192` | `pstep` (as 189's) |
| `p128` | 257 | `bytecode`, `prod` | `cpb_ok` (189's, offsets moved, `Sums` added), `fstep`, `pstep` |
| `p167` | 335 | `memory_cols` (`d_c8_aae89fc0`, 1), `prod` | `mc_pre`, `fstep`, `pstep` |
| `p181` | 363 | `memory` (values: the sums), `prod` | `mem_pre`, `fstep`, `pstep` |
| `p193` | 387 | `memory_cols` (`d_c16_5ec0616d`, 2) | `mc_pre`, `fstep`, `fin_ok` (copy to `sret`, `cpo`) |

Sealed: `SCPre`, `S3Pre`, `SPost` (new), and `FlushesSetT.SSPre/SSPost/BCPre/BCPost/MCPre/MCPost`, `FlushesArithPartsT.MPre/MPostF` reused.

## D4. Callees' preconditions at 190's sites (all proved)

- `col`/`prod` (13 sites): `ColPre`/`SretWin` closed by the executor (`B` at 107: `Owned` from `alloc`).
- `memcpy` (49): closed in `p41`'s third bullet (stack windows, `OffStack`, source `inWindow`).
- sum over the chain (68): `cp_sc`; discharges 203's obligation.
- `sum3` (89): `s3_pre`; discharges 204's obligation.
- `state_step` (98): `ds_ok`; noted in 205's obligation.
- `alloc` (101): by the executor; failure path to `panic_nounwind_fmt`.
- `bytecode` (160): `cpb_ok`; noted in 195's obligation.
- `memory_cols` (174, 200): `mc_pre`, windows from the new legend fact `flushes_deref columns (InData)` (`hcw8`, `hcw16` in `total`); noted in 196's obligation.
- `memory` (186): `mem_pre`, the two sums from `Sums`; noted in 197's obligation.

## Evidence

- `cd formal/rv64mc && campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesDerefBaseT Rv64mc.Proof.Layout.FlushesDerefTailT Rv64mc.Proof.Layout.FlushesDerefT Rv64mc.Table.FlushesT7a6` -> `Build completed successfully (5504 jobs)`; no warning from these modules (the only warnings in the log are `Proof/Field/Reverse.lean`'s module-system note, pre-existing). `FlushesDerefTailT` built in 16 s; the other modules a few seconds each when checked with `lake env lean`.
- Axioms: `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `FlushesDerefT.total` and `FlushesT7a6.flushesDeref`.
- `git diff --name-status 118b8c2d2 HEAD`: `A` for the three proof modules and `Table/FlushesT7a6.lean`, `M` for `README.md` and `notes/total-status.md`. No existing Lean file changed.
- `git diff 118b8c2d2 HEAD -- '*.lean' | grep -cE '^\+.*\b(sorry|admit|native_decide|bv_decide|implemented_by|maxHeartbeats)\b|^\+axiom'` -> `0`; no em or en dash added (`-> 0`); Lean lines at most 120 characters (checked by character count).
- `Table` hypotheses: env, clmul table, `bytecode bound`, `[&[Form]] concat bound`, `Vec<Form> spec_extend bound` (as the callees' instances ask), and the new `flushes_deref columns (InData)` (one `InData` list of 190's two arrays), added to the legend.

## Ledger

Row 190 `yes`; obligations updated: 205 (`ds_ok`), 204 (`s3_pre`, the "Argued" sentence replaced), 197 (`mem_pre`), 196 (`mc_pre`), `tables` (190 gives the post), 195 (`cpb_ok`), 203 (`cp_sc`). Legend: `flushes_deref columns (InData)`. README `Proof/` bullet and `Table/` list.

## Engineering notes

- `omega` hit maximum recursion depth once on a goal with the memcpy frame's hypotheses in context (`cp_mem`'s `hout`); fixed by `clear * - h1 h2 h3` before `omega`. `ac_rfl` and `congr 1` on `getMem` of `BitVec` sums also recursed; replaced by `congrArg M.getMem (BitVec.eq_of_toNat_eq ..)`.
- `fr_step`/`col_form`/`sum_out` need the slot `d` given explicitly (`(d := ...)`), or `rfl` instantiates it as an `updReg` term opaque to `omega`.
- No `maxHeartbeats` raised; every part is at most five calls.

## Not done

- Nothing in 190. Not reviewed (no review round was run in this batch).

## Where to look hardest

- `Sums` and the choice of `m0`: that every write after label 90 avoids `[0x10000000, next m0)` and the sums' headers (`fstep`'s `ho`, `pstep`'s `kp`, `alloc_step`, `cpb_ok`'s `kp` with `N ≤ B`).
- `cp_mem`'s `rA` (the copied words through `SumFlatT.cp_word`, index `j` with `y = top - 408 + 8 j`) and `cp_sc`'s `elA` (each element's three words via `rA`, the source address `top + (c + 240)`).
- `p41` asks `R .x19 = 2#64` (the second iterator's end); the tags are not needed (the sum's `PreT` is implications on them, and both `IterF` are proved unconditionally).
