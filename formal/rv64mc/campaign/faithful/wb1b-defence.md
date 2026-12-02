# Defence: wave B1b (track B, the rest of wave B1 and its review's fixes)

- **Worktree / branch:** `leanVM-t12`, `formal/rv64mc-faithful-wb1b`, created from `f22fe211e` (wave B1's head).
- **Head:** the commit that adds this file.
- **Brief:** the coordinator's items, in order: (1) split `Bus.Shifted.run` below 1M heartbeats; (2) `TryMapC`; (3) `ConstraintsC`; (4) `FormEvalC`'s `MulBlock` and the rest of `Form::evaluate`; (5) move the proposed helpers into `Shared/`; (6) check `MemcpyGH`'s index; then the B1 review's fixes (`review-wb1.md`), the merges of the faithful base, and the new rules of `WFcommon` (alignment, `OffFree`, bottom-tested loops, chainable posts).
- **Commits, oldest first:** `a3c2d25e0` helpers to `Shared/Lemmas/Store.lean`; `86dc49f2d` `Shifted.run` split; `75c307003` review nits R1-5, R1-11; `df2f7b666` fuzz fixes R1-3, R1-6 to R1-8; `6d0c877744` `Table::constraints`; `6010c2a6cc` review majors R1-1, R1-2 and the `FormEvalPre` alignment; `46f6ae77c0` `Form::evaluate`'s product block and term loop; `d4447b6f93` `try_map`; `aa82e33601` merge of the faithful base (T1, F1); the docs merge of `809c8ccdac`; `913d80bf79` `Form::evaluate` at the image; the head (this file, the status rows, the amendment of `wb1-defence.md`).
- **Workers.** The lead did items 1, 5, 6, the review fixes in Python and the docs, and the merges; forks did `TryMapC`, `ConstraintsC` and `Form::evaluate`, one at a time once the cap of one agent per track came in.

## 1. Results

| function | contract | state | theorem | open hypotheses |
| --- | --- | --- | --- | --- |
| closure 0 | `ClaimC` | closed | `Bus.Claim.total_image` | `hae` |
| `Vec<ColumnClaim>::from` | `ClaimsFromC` | closed | `Bus.ClaimsFrom.total_image` | `hae` |
| `from_iter` (closure 5) | `ShiftedC` | closed | `Bus.Shifted.total_image` | `hae` |
| `try_map` (closure 1) | `TryMapC` | closed | `Bus.TryMap.total_image` | `hae` |
| `Table::constraints` | `ConstraintsC` | closed | `Layout.TableConstraints.total_image` | `hae`, `hd` (the class mask in `env.data`) |
| `Form::evaluate` | `FormEvalC` | closed | `Layout.FormEval.total_image` | `hd` (the class mask in `env.data`) |

**Hypotheses that became imports at the merge (`aa82e33601`).** `MemcpyGH` is discharged by T's `Mem.Closure.memcpy_image` (closure 0, `from`, `try_map`); the `panic_bounds_check` stub's `AbortsH` by T's `Runtime.Panics.panicBoundsCheck_image` (`try_map`, `Table::constraints`, `Form::evaluate`); `ClmulC` by F's `Field.Clmul.total_image`, which needs the environment fact `(0xa0000348#64, 0x8888888888888888#64) ∈ env.data` (`Table::constraints`). The pending copies `Layout/Pending.lean` and `Layout/FieldPending.lean` are deleted; their users import F's `Shared/Contracts/Field.lean`, `Shared/Lemmas/FieldBlocks.lean` and `Exec.lean`, and `MemcpyGH` comes from T's `Shared/Contracts/Mem.lean`. Item 6: T proves `MemcpyGH` at exactly `GenF.Idx.Memcpy` for every need from 16, which is what the B1 image theorems took.

## 2. Decisions

### 2.1 Splitting a run at a cut that reaches the return (items 1, 3)

- **What.** `Shifted.run` became `run` (entry to the loop head), `step` (one iteration, `Total.loop`'s body, stopping at the back edge or at the exit pc 108) and `exitT` (pc 108 to the return). `exitT` takes the post continuation `hk` with its contract type, the register equalities as one conjunction (`rv_introT`), and the memory facts at the cut (allocator, frame, saves, `Static`, `WindowsH`, code, the elements); the caller stops its executor at the cut pc and closes that goal by `refine exitT … ?_ …`, the register equalities by `rw [Tactic.rf_get_xN]`. `Table::constraints`' `run` and `tail` (pc 305) and `try_map`'s `nz3` follow the same pattern.
- **Why.** WFcommon's 1M per declaration. The heavy part of `Shifted.run` was the executor's side-goal closers on the exit path; facts re-elaborated per goal under `all_goals` were the second cost (hoisted before the executor in `step`).
- **Claims.** Statements of `total`, `total_image` unchanged. **Evidence:** heartbeats in 2.5.

### 2.2 `Table::constraints`' column-13 reload (item 3)

The high limb of column 13 is loaded after a store to `sp + 8`. The cure: state both addresses' `toNat` as `have`s, then one explicit `MachineState.getMem_setMem_ne (Tactic.ne_of_toNat …)` step; the loaded registers are then renamed to their entry values by `total_upd` at the pc 61 cut, and the four results to Model limbs at pc 305 (`val24`, `val25`, `val13`, `val10`, each closed by `field_norm` and `ac_rfl`). A kernel deep-recursion came from stating a callee's frame at a memory differing by one `setMem` from the callee's own: stated instead for any register file with the two argument registers given.

### 2.3 `try_map` (item 2)

`run` (entry to labels 27 and 78, column 0's panic), `nz1` (27 to 51, the first copy), `nz2` (51 to 76: the second column's check, the second allocation with `allocate_first_fit`'s contract restarted at the first block's ghost heap, the second copy), `nz3` (76 to the return: the twelve stores proved equal to two `claimStores`), `z` (the empty `memory_low`, `rv_sym.heap false` for the restores and the `ret`). The exact stop: the first allocation failing gives `¬ Room τ (alignSize (16 n))`, hence `¬ Room τ (2 alignSize …)`; the second gives `¬ Room (τ + alignSize …) (alignSize …)` from the first block's top bound; the second column's panic, after the first allocation, is `Fail`.

### 2.4 `Form::evaluate` (item 4)

- `MulBlock` restated (review R1-1: `Rd env top` for both words of the column element) and proved: 13 executor stretches stopping at labels 222, 274, 312, 344, 441, 493, 560, 657, 708, 760, 762, 772, with 15 values named between stretches as Model terms (the operands' reversals by `reverse_net`, six `Model.clmulLow` by `ac_rfl`, three reversed low products), the result by `eMul_eq_halves` and four bit lemmas.
- `HX` restated (review R1-2) to the thirteen saves only; `Loop.lean`: `TermsAt`, `head_step`, `term_loop`.
- `Entry.lean`: `colAt_of` (`ColAt` and `cols.length < 2^28` from the column's `RdH`: its bytes end at the stack window's end, or at `alloc.top ≤ 0x78000000`; this is review R1-14's note, in `total`'s docstring, and it needs no `hae`), `termsAt_of` (`TermsAt` from `FormAtH`, every word read lying in an 8-aligned block of `bs`, hence the alignment change), `pro` (labels 0 to 60: the empty form to `HX`, else `HT 0`); `FormEval.lean`'s `total` composes `pro`, `term_loop`, `mulBlock`, `epi`. The bottom-tested term loop is entered only after the prologue's `len ≠ 0` test; its first iteration's reads are `TermsAt`/`ColAt`, hypotheses of `term_loop`.
- **Frozen statement changed (approved):** `FormEvalPre`'s blocks 8-aligned (before and after in `wb1-defence.md` section 6).

### 2.5 Heartbeats (measured with `set_option Elab.async false in #count_heartbeats in` on scratch copies)

| declaration | used | limit |
| --- | --- | --- |
| `Bus.Shifted.run` / `step` / `exitT` | 191,930 / 921,086 / 111,414 | 290,000 / 1,400,000 / default |
| `Bus.TryMap.run` / `nz1` / `nz2` / `nz3` / `z` | 161,518 / 357,300 / 465,974 / 231,568 / 139,144 | 250,000 / 540,000 / 700,000 / 350,000 / 210,000 |
| `Layout.TableConstraints.run` / `tail` / `val*` | 577,520 / 166,327 / under 7,000 | 870,000 / 250,000 / default |
| `Layout.FormEval.mulBlock` | 421,397 | 640,000 (`maxRecDepth` 16384) |
| `Layout.FormEval.epi` / `mono_step` / `tail_step` / `head_step`, `term_loop` | under 50,000 each | default |
| `Layout.FormEval.pro` / `total` | 124,657 / 1,330 | default |

### 2.6 Shared helpers (item 5)

`Shared/Lemmas/Store.lean` (`a3c2d25e0`): `shl4`, `disj_head`, `copy_elems`, `claimStores` (with `_keep`, `_frame`, `claimAt_claimStores`), `vecHdr` (with `_keep`, `vecAt_vecHdr`), `readAtH_keep`. `Shared/Lemmas/Move.lean` (B1's former `Copy.lean`, renamed at the merge because T's `Copy.lean` took the path): `getMem_copy`, `PVecAtH.move`, `EAtH.keep`, `EVecAtH.move`; `le_alignSize` is now `Repr/Vec.lean`'s. Not moved, for the lead: each proof's `mem0`/`affR` (different saves and sizes per function; a generic `saves`/`affArgs` is the proposal), `TryMap/Cut.lean`'s `two_claims`, `evec_facts`, `notHeapW_*`.

## 3. Fuzzing

`fuzz_b1.py` gained the reviewer's `try_map` mode and `check_new` (the heap post: `used` grown by exactly `P`, fresh blocks, drift at most `D`), in-`Pre` `claims_from` states and the mutations `frame-tight` and `prov-live`: seeds 9501/9511 (`try_map`, 5000 each) and 9601 (every mode, 3000), 0 failures; every mutation caught where it applies. `cut_form_eval.py` (new): every cut predicate of `Form::evaluate` at its pc, seed 9501, 2000 forms, 0 failures; the old `MulBlock` refuted by mutation.

## 4. Not done

Nothing of the brief. For the lead: the helpers of 2.6 not moved; L's `FormAtH` to carry the alignment; `verify_bus_balance` (the coordinator's next target) needs B2's and B3's contracts frozen first (its callees `from_elem<Form>`, `from_elem<Vec<Form>>`, `bus_layout`, closure 2, `from_iter` with closure 3, the three drops, `Bytecode::evaluate`, `table_sumcheck`), and T's `NextScalarC`, `GrindCheckC`, `NextScalarsC`, which the coordinator says to wait for.

## 5. Where to look hardest

- `exitT`/`tail`/`nz3`'s interfaces: each restates the cut's facts by hand (registers, memory); a missing conjunct shows as a failing closer, but an over-strong one would make the caller's `refine` fail, so both are checked by the build.
- `Mul.lean`'s 15 named values: each naming is a `total_upd` with an equation proved once; a wrong name would fail the final `eMul_eq_halves` step, not pass silently.
- The merge's discharged hypotheses: `Field.Clmul.total_image`'s data fact is an environment fact the end phase must supply (E3), as for F's `EMul`.
