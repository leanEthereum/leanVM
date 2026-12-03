# Review: `TableSumcheckPre` keeps the inputs apart from the transcript (`9935807e63`)

Worktree `/home/devops/leanEthereum/leanVM-t12`, branch `formal/rv64mc-faithful-wb2`, read at head `9935807e63`. Nothing edited, nothing built (`Bus/TableSumcheck/Defs.olean` is newer than its source). Checked against the template listing of `Rv64mc/GenF/Tmpl/Verifier/Bus/TableSumcheck.lean` (1573 instructions).

## Verdict: accept

No BLOCKER, no MAJOR. Four MINORs, none needing a recheck.

## 1. The old statement was false

Confirmed on the listing. `n_rounds` is the maximum of the heights read at 28 and 74, before `sumcheck` (92). The row loop reloads the heights' pointer from `sp + 0x98` at 1083 and reads the height at 1101, after `sumcheck` has moved `stream_offset` (offset 336 of the 360-byte transcript, `GenF.Layouts.Transcript`). 1103 compares it with the point's length kept at `sp + 0x48` and branches to 1536, which calls `slice_index_fail` at 1542. With `heights = [1]` on `trAddr + 336`, one round at count 4 leaves 4 there, and `1 < 4`. The weights loop in between (303 to 325, 1053 to 1062) only compares an index with the re-read height and panics on nothing that depends on it, so the run does reach 1103. The Model keeps `heights = [1]` and has no `TableSumcheckFail`. Nothing in the old `Pre` excluded the placement: `KeptH` and `ReadAtH` allow the caller's stack, and `TranscSlotPre` keeps only the slot and the proof apart from the transcript. The mutation run (`b2-ts-apart`, 20 of 20 `stop halt2 room`) is the machine evidence; the label itself is from the listing, the log does not print it.

## 2. Coverage and strength of the new conjuncts

Every reload of a saved input pointer after a transcript-writing callee (`sumcheck` at 92, `next_scalars` at 1139), from the listing:

| input | saved at | read again at | conjunct |
| --- | --- | --- | --- |
| stack word 0 (`eqp`'s length) | `sp + 0x240` | 303 | the 32 stack bytes |
| stack word 3 (the transcript) | `sp + 0x258` | 1137, 1167 | the 32 stack bytes |
| heights | `sp + 0x98` | 265, 323 (1057), 1083 (1101), 1371 | heights |
| `eqp` | `sp + 0x90` | 308 to 315 | `eqp` |
| tables | `sp + 0x88` | 1094, 1238 | tables |
| `cps` | `sp + 0x68` | 1265 (into `constraints`) | `cps` |
| bus forms' headers | `sp + 0x60` | 1294 | headers |
| the forms' blocks | through the headers | `Form::evaluate` (1323) and its loop | every `FormsAtH` block |
| `fps` | `sp + 0x50` | 1331 (into `dot`) | `fps` |

The target (stack words 1 and 2) is read only at 86 and 87, before `sumcheck`; it sits inside the 32 bytes, which costs the caller nothing. The lengths in registers are saved in the frame. No input is missing.

Strength: none is more than `walk` has. Each slice's conjunct is `xs = [] ∨ ..`, so an empty slice's pointer is not constrained. The forms' conjunct quantifies over every `bk` with `FormsAtH`, but `VecAtH` with `BufH` determines `bk` from the memory (an empty buffer gives no block, a non-empty one the block at its pointer), so it says the same as the existing `∃ bk` with `b ∈ live`, and no zero-size or dangling block appears. `&mut Transcript` aliases nothing in Rust, and the capture's 21 real calls from `Verifier.Walk` all meet the new `Pre`.

## 3. The slot needs no `Apart` against the inputs

Confirmed. After the `Err` store at 124 to 127 the code frees one block from `x26` (1515) and returns. After 1378 to 1382 and 1439 to 1443 it reads only the frame (`sp + 0x30`, `0x1c8`, `0x1c0`, `0x40`, `0x38`, `0x18`, `0x20`), the allocator's statics after each `deallocate`, and the rows' new blocks (1457 to 1470), then the epilogue. The `Ok` store is 1416 to 1419; after it come frame reads and frees only. No input pointer is reloaded after any slot store.

## 4. Twins and evidence

`TableSumcheckC.pre` in `bus_b2.py` has a check for each Lean conjunct, with the empty case as `n == 0`. `fuzz_b2.py ts_alias` builds the state of section 1: the `Pre` twin refuses 20 of 20 on the heights' message, and with `b2-ts-apart` 20 of 20 runs are flagged. Capture seed 9752: 72 runs, 21 calls, `Pre` fails 0.

## Findings

- MINOR 1 (owed, crossing to `walk`'s track): `walk` must now supply eight more conjuncts at its `table_sumcheck` call. For the heap inputs this needs the transcript apart from every live block the layout owns, and for the stack inputs apart from `walk`'s frame and outgoing arguments. Add it to the walk-side list in `status.md`.
- MINOR 2: the three `E` slices share one twin message (`'E slice apart from the transcript'`), so a failure does not say which of `cps`, `fps`, `eqp`. One message each would match "one field per conjunct".
- MINOR 3: only the heights' conjunct has a mutation. The other seven are untested for being load-bearing; the listing shows they are (the table above), so this is thin evidence, not a hole. The 20 `ts_alias` runs also differ only in the stream's length and random values, one scenario in effect.
- MINOR 4: the counterexample is by hand and by machine run, not kernel-checked, and the log does not name label 1542. The defence says so; keep `status.md` to the same wording. An untracked `campaign/faithful/maps/table_sumcheck.md` is in the worktree (not mine); commit or drop it.
