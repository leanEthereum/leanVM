# Review: wave B2, `table_sumcheck` at the image (`ccc4b84d52`, defence `face29f4c9`)

Reviewer: adversarial proof review. Scope: `Rv64mcFaithful/ProofF/Bus/TableSumcheck.lean` and the 83 modules under `Bus/TableSumcheck/`, the defence's `TableSumcheckC` section in `wb2-defence.md`, `maps/table_sumcheck.md` and the status row.

**Verdict: merge after the non-blocking fixes below.** No blocking finding.

## Checks

1. **Statement drift: none.** `git diff 9935807e63 ccc4b84d52` leaves `Bus/TableSumcheck/Defs.lean` unchanged. Every change under `Shared/Contracts` comes from the three faithful merges (`8449e1c497`, `985b6eb824`, `5946cfdffe`), and `Shared/Contracts` at `ccc4b84d52` is byte-identical to faithful's tip `6c629f80c0`. The changes are the `SumcheckC` and Concat capacity pins, `TablesData`'s extension, `ErrWordOk` in Multilinear and RingSwitch, and the new `Whir.lean`. `total_image` concludes `TableSumcheckC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.TableSumcheck need` for every `need ≥ GenF.Needs.Verifier.Bus.TableSumcheck` (1952). That is the same form as `Sumcheck.total_image`.
2. **`total_image`'s hypotheses are env facts only.** They are `hae`, `KeccakFData`, `hsl`, and these words in the static data:
   - the clmul mask `0x8888888888888888` at `0xa0000348`;
   - the bound `0x0555555555555555` at `0xa0000388`;
   - `DataWords` at `0xa0001258` (`TABLE_WIDTHS`);
   - `DataWords` at `0xa0000a08` (`N_CONSTRAINTS`).

   Against the Link (`GenF/Link/Verifier/Bus.lean`), the addresses are `d_c8_d07a1b83.addr = 0xa0000348`, `d_c8_d6dfd6bc.addr = 0xa0000388`, `d_c48_a47cc263.addr = 0xa0001258` and `d_c48_401b839e.addr = 0xa0000a08`. Against `out/genF.elf`'s `.rodata` (file offset `0x2e000`), the words are `0x8888888888888888`, `0x0555555555555555`, `[13, 13, 7, 14, 14, 92]` and `[0, 0, 0, 0, 2, 0]`. These match `Model.tableWidthsRust`, `Model.nConstraintsRust`, the template's `_words` and `crates/verifier/src/layout.rs`. No `.rela.rodata` entry falls inside these words: the nearest is at `0xa0001288`, past the 48-byte table. `AllocAddrs` is closed by `rfl` from the Link. All ten callees come from their image theorems: allocator, `halt`, `Sumcheck`, `deallocate`, `memcpy`, `NextScalars`, `TableConstraints`, `Dot`, `FormEval`, `Clmul`. The template's other link targets (`capacityOverflow`, `growOne`, `sliceIndexFail`, `panicBoundsCheck`) are never named in the parts. Since the proof is total, those call sites are never reached.
3. **Internal premises are discharged inside.** The hypotheses of `total` are the callee contracts, `AllocAddrs` and `DataOk` and nothing else. The positive-size stop premises (`2bbe759086`) and the terminal's `ck = true` (`b00544d8e0`) are premises of the parts' own continuations, discharged on the way up: `ok_term` gets `hpos`/`h0` from `run_head`'s continuation, and `TmK`'s stops come from `tm_join`/`ok_stops`. None reaches `total` or `total_image`.
4. **Axioms.** A metaprogram over the environment of `Rv64mcFaithful.ProofF.Bus.TableSumcheck` checked all 4673 theorems and definitions declared in the 84 `Bus.TableSumcheck*` modules. Each uses at most `[propext, Classical.choice, Quot.sound]`. The only non-safe constants are three compiler-generated `._unsafe_rec` auxiliaries (`rowsFail`, `dAll`, `wOut`), which is benign. There is no `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `extern`, `axiom` or `unsafe` in the source.
5. **Heartbeats.** Every module was re-elaborated through `lean-slot.sh` with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`, on a scratch copy with `#count_heartbeats in` before each of the 441 declarations. All 84 runs ended with rc 0, no error and no warning. No declaration without a raise exceeds 200k; the largest is `mid_term` at 163,896. No raise exceeds 1M. Findings N1 and N2 below.
6. **Hygiene.** No em or en dashes. No measurement in a comment. Three overlong lines, six dead lemmas and one duplicate (N3 to N5). The history keeps every commit the defence, the map and the status cite (`2bbe759086`, `3c23e7f477`, `4cffacd71e`, `9935807e63`, `a2cba8cf63`, `b00544d8e0`, `b801333d08`, `ccc4b84d52`): all are ancestors of `face29f4c9`. Nothing was orphaned by the squash.
7. **Budget.** `run`'s `hstop` and `ok_term`'s `hstR`/`hstF` accept a stop only for `¬ Room env.alloc τ (tableSumcheckP …)` or `TableSumcheckFail`. Smaller requirements are lifted by `not_room_le` from `allocP (24 n) + sumcheckP 4 n ≤ tableSumcheckP`, and the later ones by `ok_stops`/`bud_le`. The kernel checks this, so the defence's claim holds.

Lake build: `lake build Rv64mcFaithful.ProofF.Bus.TableSumcheck` through `lean-slot.sh`, rc 0 (6450 jobs, up to date at `face29f4c9`).

## Blocking findings

None.

## Non-blocking findings

- **N1 (tight raise).** `OkMid.ok_pos`: raise 400000, measured 393,891 (1.02x). Raise it to about 600000. `OkMid.ok_zero`: raise 900000, measured 692,567 (1.30x, under the 1.5x rule). A 1.5x raise is about 1.04M, past the 1M cap, so split `ok_zero` or set 1000000 with a reason. `ErrOut.err_out` (320000 against 247,823, 1.29x) and `FmAlloc.fm_alloc` (170000 against 122,347, 1.39x) are slightly under 1.5x too.
- **N2 (stale raises).** Each of these builds at the default 200k in sync mode; checked by re-elaborating with the line removed, rc 0. Drop all three:
  - `MidJoin.mid_join`: 1000000, measured 49,723;
  - `RowJoin.rows_join`: 800000, measured 47,324;
  - `RowJoin.rwh_mk`: 400000, measured 53,389.

  Smaller over-raises: `ScTag.sc_tag` 40000 against 12,725 (it builds at 20000), and `Entry.mem1_read` 30000 against 12,892.
- **N3 (line length).** Three lines exceed 120 characters:
  - `TableSumcheck.lean:147` (155 characters, added in `ccc4b84d52`);
  - `TableSumcheck/ScErr.lean:169` (145);
  - `TableSumcheck/TmLoop.lean:4` (121).
- **N4 (dead lemmas).** These are reachable neither from `total_image` nor from any other declaration in the import closure, and are unused anywhere in `Rv64mcFaithful` by grep: `DropLoop.foldl_erase_sub`, `ModelL.foldl_take_succ`, `ModelR.nConstraints_le`, `ModelR.not_nsFail_of_rows`, `TailAll.mem_ers` and `TmCut.YT.mono`. Some are also listed in their module docstrings' main results. Delete them.
- **N5 (duplicate of Shared).** `RowPost.ofNat_add_ofNat'` has exactly the type of `Shared.addK_addK` (`Shared/Lemmas/Bytes.lean`), and also of `Layout.addN`. Use `addK_addK`.
- **N6 (defence drift).**
  - The defence says the parts are "listed in the map's file table". The table omits 26 modules: `Back`, `Basic`, `Defs`, `DvIn`, `ErrExit`, `ErrPath`, `Front`, `FrontCall`, `Mem`, `ModelL`, `ModelR`, `NsTail`, `OkEntry`, `RevFree`, `RowCut`, `RowLoop`, `RowPost`, `RunHead`, `ScTag`, `TailAll`, `TermAll`, `TmCut`, `TmFin`, `TmPre`, `TmVals`, `WtMid`.
  - The defence's heartbeat figures are stale for the two largest: `ok_zero` 499,974 against 692,567 measured, and `ok_pos` 257,438 against 393,891. The others agree: `zero_mid` 75,650, `run` 6,982, `total_image` 2,739, `total` 573, `err_out` 247,823, `mid_term` 163,896.
  - The status row for `Verifier.Bus.TableSumcheck` puts the image theorem, its hypotheses and the commit in the status column and leaves the last three columns empty, unlike the other closed rows.
