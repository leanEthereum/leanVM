# Review: `verify_bus_balance`'s `Err` cuts carry `FrE` (`3687ffc487`)

Diff-only review of `3687ffc487` on `formal/rv64mc-faithful-wb2`, against the template listing of `Rv64mc/GenF/Tmpl/Verifier/Bus/VerifyBusBalance.lean`. Nothing built: the oleans of `Cut`, `Common`, `Bits`, `ErrOut`, `Front` and `Weights` are newer than their sources, so B's build and its axiom guards stand. No `sorry` in the changed modules.

## Verdict: accept

No blocking finding. Three non-blocking.

## 1. No `Err` path reads the proof pointer

Confirmed on the listing. I followed every path from the `Err` cuts and the labels between them (186 to 253; 2078 to 2090; 2355 to 2402; 2461 to 2662; 3506 to 3534) to the epilogue.

- Calls on those paths: `deallocate` only, plus `drop_in_place::<Vec<ColumnClaim>>` at 2364 and `panic_fmt` at 2539. No transcript method.
- Loads on those paths: the frame (`sp + ..`), the allocator's static (through `x26` or `x20`), and `Vec` headers inside the function's own blocks (through `x8` and `x18`, 2494 to 2496 and 2575 to 2577). The only loads at offset `0x148` of a non-`sp` base, which would be the transcript's `proof` field, are at 534 and 2139, both on `Ok` paths.
- `x9`: no read between 186 and 256, where the epilogue reloads it; none from 2078 or 2083 before that. At 2461 it is tested and shifted into the free's size (2462, call at 2468); on the 2482 path it is next written at 2511 or 2555; at 2603 it is next written at 2622. At 2357 to 2359 it is the `Err` payload's third word loaded from `sumcheck`'s result at 2331, not the transcript.
- Frame slot `sp + 0x148` is a frame word, never the transcript. See finding 1 on what it holds at 2482.
- `ErrOut`'s six frees (188 to 253) each read a header in the frame and the allocator's static.

## 2. `VerifyBusBalancePost`'s `none` arm

`live'.Perm live`, the `Err` tag and `ErrWordOk` only. `proofAddr` and `TranscriptAtH` are in the `some` arm. The transcript is in `VerifyBusBalanceOut`, so the `Err` arm needs nothing about it, and `FrE.frame` still bounds the writes.

## 3. Hand-overs can produce `FrE`

- `Fr.toFrE` covers every hand-over from a non-`Err` cut.
- `Vx.frE_call` is `fr_call` without the `hp` hypothesis and `Vx.frE_step` is `fr_step` without the pointer step; both take only the callee's frame condition, which `HoldsTH` gives on every return, `Err` included.
- `grind_call`, `bits_grind` (B3) and `lay_tail`, `front`, `front_grd` (B1) now have unconditional `ErrOut` continuations. `grind_call` uses `frE_call h.fr.toFrE` on `GrindCheckC`'s frame; `lay_tail` builds `FrE` from `h.fr.frame` and `h.fr.saved` with no callee in between.
- `ErrFree.free` uses `frE_step`; `ErrOut.toFree` drops the one pointer bullet.
- `Ret` (label 254) is shared with the `Ok` exit. It carries `post`, the contract's `Post` already holding, and the `Ok` arm's `proofAddr` and `TranscriptAtH` are inside that, so `Ret` loses nothing with `FrE`: the epilogue stores nothing.

## 4. The twin and the mutation

`fre_fields` is `fr_fields` without the fourth field (`proof`), used by `err_common` only. `cut-errfr` asks `sp` one word off: 19 failures over the seven `Err` patches, in all four `Err` structures (`ErrOut` 1, `ErrG` 5, `ErrG2` 6, `ErrL` 7), and every other cut held. The unmutated run is 28 patches, 0 failures. So the remaining `FrE` fields are checked at every `Err` cut reached. I read the logs and did not rerun them.

## 5. Nothing else weakened

The Lean diff is: `FrE` and `Fr.toFrE` added; `ErrCommon.fr`, `ErrFree.fr` and `Ret.fr` retyped; two new `Vx` lemmas; five theorem statements made stronger (the conditional continuation removed). Every non-`Err` cut keeps `Fr` with `proof` (all other `fr : Fr` fields in `Cut.lean`, `Bits.lean` and `Front.lean` are untouched), and the `Ok` paths still use `h.fr.proof` (`Bits.lean:177`, `Weights.lean:255`, `Front.lean:268`, `:403`, `:524`, `:584`). No contract, `Pre`, `Post` or `Fail` changed.

## Findings (all non-blocking)

1. The defence says frame slot `0x148` "is the `Err` payload's discriminant" at the `ErrL` labels. That holds at 2603 (stored at 2508 and 2564, read at 2616 and 2619). At 2482 it is still the pointer stored at 918 from `sp + 0x528`, the base of the loop that frees 24-byte headers at 2486 to 2506, and it becomes the discriminant only at 2508. Either way it is a frame word, so the conclusion stands; fix the sentence.
2. `cut-errfr` mutates a field that was kept (`sp`). It shows the `Err` twins still check `FrE`, not that dropping `proof` was needed. That need is a proof-side fact (no transcript callee's `Err` post gives `proofAddr`), which no run can show since real runs do keep the pointer. The defence should say the old field was unprovable, not false.
3. The parts not yet written (`NextScalarC`, `NextScalarsC`, `SumcheckC` and `EvaluateC` `Err` exits) should use `frE_call` or `toFrE` directly; no conditional continuation remains in the tree, keep it so.
