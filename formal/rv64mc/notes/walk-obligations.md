# What `walk` (42) owes its callees

`walk` is the last large function before `verify_execution` and `main`. Its functional proof (target `Execution.specAlC`, two-sided, `campaign/scope-completeness.md`) and its no-abort proof discharge these preconditions at its call sites. The no-abort side's obligations are also noted after the "No-abort contracts" table in `notes/total-status.md`; this file is the functional side's list and the index of both.

## Functional (`MainSpecW`)

* `build_layout` (45), step 79: use `Table/LayoutP8P5oE.buildLayoutW` (`BuildLayoutF.specWA`), never `Spec.Layout.BuildLayout.specR`: the trusted spec's `Pre` writes `Apart` resolving to `Spec.Layout.Apart`, which does not keep the result slot off the bytecode (`defences/runW8p5o.md`). Discharge `PreFA`'s separation (`x10 + 192 ≤ x11 ∨ x11 + 64 ≤ x10`; the slot is `sp + 0x2c0` in `walk`'s frame) and `rows ≠ []` (`x14 = 6`). Its post gives `LayoutOk`/`LayoutOkI` by `buildLayoutRust_ok`/`_okI`.

* `verify_bus_balance` (48): its corrected second contract (to come, track P6) adds `bc.len < 2^64`, which `Bytecode::evaluate` (161) needs (`EvalData.len`); `walk` owes it from `Model/Walk.lean:601`'s `hlen : words.length < 2^64` with `BytecodeOk` (`bc.len = words.length`). `VerifyBusBalance.specR` is false without it.

* `table_sumcheck` (54): use the corrected contract `TableSumcheckW.totalF : FDefs.FnTB` (`Table/BusP8P6f.tableSumcheckF`/`W`), never `TableSumcheck.specR`, which is false (a height or monomial index of `2^64` is stored as 0). `walk` owes `Bounds`: every height below `2^64` (each is `max(log2CeilRust ≤ 64, floor)`, so it holds with no hypothesis) and every forms' monomial index below `2^64` (from a Model lemma not yet written: `blockFormRust` and `addScaledRust` keep only the coordinates' monomials, with `LayoutOkI.idx`).
* `verify_bus_balance` (48): its corrected statement `BusBalW/Defs.FnTB` (`PreT ∧ PreR ∧ BcBound`) needs `bc.len < 2^64` and the block coordinates' indices below `2^64` (`sideStepRust` evaluates block forms on padding).

* `verify_keccak` (60), step 540: `Table/KeccakP8P2p.verifyKeccakF`/`W` (two-sided) owes `depth ≤ 12` (loaded from `sp + 0x2b8`, the layout's `KECCAK_DEPTH = 12`), `instance` and `output` allocated (`Live`) with their values, `output` of length 25, and both slots in `walk`'s frame.

## No abort (`MainSpecB`)

* `build_layout` (45), `Walk` 79: `BoolB1e19.buildLayoutW` (no abort) owes `RowsB` (`x14 = 6`), `ArgsPlaced` (the bytecode is `main`'s stack local, `guest/src/main.rs:128`; the rows are `&table_rows`, a heap `Vec`, `lib.rs:290`; needed only for `within`'s lowering) and `Fits blBudget` (`blBud 6 < 2^30`).
* `main` (7), its own aborts (`halt(ABORT)` at labels 14, 18, 52, 74, 75, 88, 92, 132, 169, 171, 175, 198, the leftover at 237, `Input::digest`'s at 50 and 222) and its reservations (`try_allocate_in` at 60, 103, 144, 182, 211, counts from the input): carry `MainDecode.Tracks words s (words.drop pos)` (`Model/Extra/MainDecode.lean`) at each cut, `s` the state of `main`'s reads, `pos` the reader's position; `Tracks.next` across each read, `Tracks.abort` at each abort (`decodeInput words = none`, `MainStopB`'s second conjunct), `Tracks.done_nil`/`done_cons` at the leftover check, `Tracks.code_le`, `stream_le`, `phase_le`, `path_le`, `leaf_le`, `sib_le` for the reservations' `Fits` on a decodable input (`c n ≤ words.length - pos < 2^16`), `Tracks.agrees` for the decoded components at the two `REJECT` exits (`St.pub` after `Bytecode::new`, `St.done` at `verify_execution`). `DecodeAt.getMem` relies on the input words being unchanged across `main`'s stores, which `main`'s proof must keep (its stores are to the stack and the heap, apart from the input below `heapStart`). For completeness, `Agrees` at `.pub` gives `v.1 = slice.map ofBitVec`; the form `slice = v.1.map toBitVec` that `newRust` wants is one line by `BF64.toBitVec_ofBitVec`.

* `Input::digest` (5), `Main` 50 and 222 (owed by `main`): use `BoolB3a.inputDigestBS` (`InputDigestB.shortStop`), whose precondition is `InputDigestBSpecT`'s (discharged by `MainT.s28`, `MainT.sSb`) and whose stop `DigestStop` (fewer than four words left) `main` maps to `MainStopB` by its decoder invariant; its post `PostW` gives `ReaderB`, `InputDigestPostS` and `NEXT` kept.

See also the notes after the no-abort table in `notes/total-status.md`: `verify_stacked_opening` (66), `table_sumcheck` (54), `build_layout`'s `RowsB` and `Fits blBudget`, `verify_keccak`'s `log_steps` bound.
