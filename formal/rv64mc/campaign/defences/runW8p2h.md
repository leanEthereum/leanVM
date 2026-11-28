# Defence: wave 8, track P2h (transcript: next_scalars and the sumchecks), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2h`. Base `c3380ab3a`. Head `3ba1ce1ff`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `9f04b3ea1` feat(formal): Vec<E>::reserve against ReserveSpecA, the grown block 8-aligned (Table/AllocP8P2h.reserveEA) (item 1)
* `75cd30634` feat(formal): next_scalars against NextScalars.spec at the image (Table/TranscriptP8P2h.nextScalars) (item 2)
* `3ba1ce1ff` style(formal): ReserveA.FinishGrow at the default heartbeats (item 1: a copied `maxHeartbeats 2000000` removed, see Claims)

Item 3 (`sumcheck_round_poly` 107, `sumcheck` 85) is not done (see Not done).

## Claims common to the batch

* **No existing Lean file changed.** `git diff c3380ab3a --name-status` prints `M README.md`, `M notes/status.md` and twelve added files: `Spec/Runtime/VecReserveAligned.lean`, `Proof/Runtime/ReserveA/{FinishGrow,GrowAmortized,DoReserve,Reserve}.lean`, `Table/AllocP8P2h.lean`, `Proof/Transcript/NextScalarsP.lean`, `Proof/Transcript/NextScalarsP/{Model,Defs,Loop,First}.lean`, `Table/TranscriptP8P2h.lean`.
* **New statements**: the second contracts of `Spec/Runtime/VecReserveAligned.lean` (D1), each implied-by direction stated: `FinishGrowSpecA.spec`, `GrowAmortizedSpecA.spec`, `DoReserveSpecA.spec`, `ReserveSpecA.spec` (each new contract implies the first). `next_scalars` is proved against the existing `Spec/Transcript/NextScalars.spec`, unchanged.
* **Windows-free.** Every callee contract used is a windows-free partial one: `AllocSpec`, `MemcpySpec`, `NoReturn`, `ScalarsIter.spec` (`Table/TranscriptP8P2g.scalarsIter`), the new `ReserveSpecA`. The hybrid route was not needed.
* **No forbidden constructs.** `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom"` over the twelve files prints nothing (exit 1).
* **Heartbeats.** None raised. `ReserveA/FinishGrow.ok` is `FinishGrow.ok`'s proof, which sets `maxHeartbeats 2000000`; the copy checks without it (`campaign/scripts/lean-check.sh Rv64mc/Proof/Runtime/ReserveA/FinishGrow.lean 900` with the line removed: no error, `time 9.88 s`), so `3ba1ce1ff` drops it.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms` on `Table/AllocP8P2h.{finishGrowA, growAmortizedA, doReserveA, reserveEA}`, `Table/TranscriptP8P2h.nextScalars`, `Proof/Runtime/ReserveA/{FinishGrow,GrowAmortized,DoReserve,Reserve}.ok`, `Proof/Transcript/NextScalarsP.ok`.
* **Style.** No line over 120 characters (a Python character count over the twelve files prints nothing), no U+2013 or U+2014, a module docstring on each new file.
* **Evidence, last build after the final edit**, from `formal/rv64mc`:

  ```
  timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Spec.Runtime.VecReserveAligned \
    Rv64mc.Proof.Runtime.ReserveA.FinishGrow Rv64mc.Proof.Runtime.ReserveA.GrowAmortized \
    Rv64mc.Proof.Runtime.ReserveA.DoReserve Rv64mc.Proof.Runtime.ReserveA.Reserve Rv64mc.Table.AllocP8P2h \
    Rv64mc.Proof.Transcript.NextScalarsP.Model Rv64mc.Proof.Transcript.NextScalarsP.Defs \
    Rv64mc.Proof.Transcript.NextScalarsP.Loop Rv64mc.Proof.Transcript.NextScalarsP.First \
    Rv64mc.Proof.Transcript.NextScalarsP Rv64mc.Table.TranscriptP8P2h
  ```

  gives `Build completed successfully (5368 jobs).`, exit 0, no warning (the lakefile makes warnings errors). After `3ba1ce1ff`: `lake build Rv64mc.Table.AllocP8P2h Rv64mc.Table.TranscriptP8P2h` gives the same.

## D1. `reserve`'s corrected contract, the grown block 8-aligned (item 1, row 38)

* **What.** `Spec/Runtime/VecReserveAligned.lean`: `FinishGrowSpecA` (`FinishGrowPost` and, on `Ok`, the new block's pointer `% 8 = 0`), `GrownA` (`Grown` and the new header pointer `% 8 = 0`), `GrowAmortizedPostA`/`GrowAmortizedSpecA`, `DoReserveSpecA`, `ReservePostA`/`ReserveSpecA` (`ReservePost` and, when it grew, `vecPtr m' a % 8 = 0`). Each has the first contract's `Pre` and `Out` unchanged.
* **Why.** `ReservePost`'s `Grown` gives the grown block's bytes but not where it starts, so a caller cannot read the old elements back as doublewords at the new pointer (`GrownWords.Grown.word` needs both pointers aligned). True of the binary: every growth ends in `finish_grow`, which allocates through `alloc`, whose `AllocPost` returns a multiple of 8; `grow_amortized` writes `finish_grow`'s pointer into the header; `do_reserve_and_handle` and `reserve` pass it through. The total side carries the same fact (`FinishGrowAT.FinishGrowAligned`).
* **Proofs** (`Proof/Runtime/ReserveA/`): each is the first proof's text with the conjunct carried. `FinishGrow.ok`: the alignment at the two `Ok` returns is `alloc`'s (`hret1_17`/`hret2_17`), the `Err` returns refuted by the tag, the no-block path by `new_cap * size > 0` (the block `all_goals try (show _ → _ % 8 = 0 ...)` is `FinishGrowAT`'s, with `exact absurd hT (by decide)` where the total version had `done`). `GrowAmortized.ok`: `hokA := hfg'.2 hc`, the pointer stored at the header is `finish_grow`'s result word (`m'.getMem (top - 40)`). `DoReserve.ok`: `GrownA`'s alignment is a word of the header, unchanged by `grown_of_store`. `Reserve.ok`: the grow branch takes `GrownA`'s alignment; the no-grow branch's new conjunct is refuted by the branch test (`all_goals` on the old bullet).
* **At the image** (`Table/AllocP8P2h`): `finishGrowA` (over `Table.Runtime.alloc` and `Table.Runtime.memcpy` with `RuntimeP8P1.builtinMemcpy`), `growAmortizedA`, `doReserveA` (with `Table.Runtime.handleError`), `reserveEA` (function 38, `ReserveA.Reserve.e_ok`). Hypotheses: `hnext`, `hend` (env).
* **Pre at the sites**: unchanged (`ReservePre`), so every site that discharges `ReserveSpec`'s precondition discharges `ReserveSpecA`'s; `python3 campaign/scripts/sites2.py reserve` lists the template sites of every `reserve` link field (all seven instances share the field name). The new contract's only user so far is `next_scalars` (step 65), whose precondition is discharged inside `Loop.res_ok` (the header `sp + 0x38` in the frame, `cap = 0 ∨ Live`, `16 cap < 2^63`, `len ≤ cap`, all from `Hdr`).
* **Post users**: `next_scalars`' `Loop.res_ok` reads `Grown` (capacity at least `len + 1`, `Fresh`, the old bytes) and the alignment (`elist_grown`: the old elements at the new pointer).
* **Only `Vec<E>` (38)** is instantiated; the other six instances follow by `ReserveA.Reserve.{form,optionE,busBlock,k,u8,usize}_ok` over `doReserveA` when a caller needs them.

## D2. `next_scalars` (44) against `NextScalars.spec` (item 2)

* **What.** `Proof/Transcript/NextScalarsP.ok (hp) (hL) (hnI hnA hnR hnH) (hhe : env.heapEnd.toNat < 2 ^ 63) (hit : ScalarsIter.spec) (hal : AllocSpec) (hR : ReserveSpecA env 8 16 ..) (hhr : NoReturn) : spec env p i need`; `Table/TranscriptP8P2h.nextScalars (hd) (hnext) (hend)`, `hhe` from `hend` (`0x78000000 < 2^63` by `decide`).
* **Why `hhe`.** After a growth the header's new capacity `c'` must satisfy `16 c' < 2^63` for the next `reserve`'s precondition (`GrowPre`) and `VecAt`'s `cap < 2^63`. `Grown` gives `ptr' + 16 c' ≤ NEXT ≤ heapEnd` only; `Env.layout` bounds `heapEnd` below `2^64`, not `2^63`. The binary does check `new_cap * size < 2^63` in `finish_grow`, but `FinishGrowPost` does not say it; adding it to the A-contracts would have been a fourth conjunct through the chain. An environment fact at the image instead.
* **Model** (`NextScalarsP/Model`): `ext xs r` (the run of the scalars left with `xs` prepended), `run_succ`, `ext_zero`, `ext_nil`, `ext_step` (a scalar read moves it from the run to `xs`), `ext_fail`; `Like t0 t` (`t` is `t0` but for the sponge and the stream offset; `like_step`: `Model.nextScalar_some` changes only those), `tr_frame` (a transcript in a caller's frame, through a frame writing at most the slot, the sponge and the stream offset, with the new sponge and stream offset: `TranscriptAt.through`'s proof, the proof's words kept from the entry by `HeapKept.of_frame` or above `top` apart from the slot).
* **Structure** (pcs are twice the template's label):
  * `Defs`: `Ctx` (the entry's facts), `BaseR`, `BaseM` (the frame from the entry writing at most `NextScalar.Out`, the static data, the seven saved slots), `TrM` (the sponge and the stream offset at a state `Like` the entry's; `TrM.at` rebuilds `TranscriptAt` by `tr_frame`), `VecOk`, `FinInv` (label 73) and `fin_ok`: the residual's word decides `Ok` (the header stored, `FreshVecE`, the transcript kept through the slot's stores) or `Err` (`-1` stored), each against the Model's run.
  * `Loop`: `Hdr` (header `sp + 0x38`, shunt `sp + 0x50`, residual `-1`, the buffer aligned, fresh, `16 cap < 2^63`), `LInv` (label 52), `SInv` (label 46), `RInv` (label 62); `store_ok` (the element at `ptr + 16 len` by `Walk.Main.EListAt.snoc`, the length stored); `elist_grown` (the old elements at the new aligned block, `Grown.word` twice per element); `res_ok` (`reserve(1)`: `GrownA` with the vector full, so `¬ 1 ≤ cap - len`); `pass_ok` (one iterator call: `None` to `fin_ok`, the range exhausted with the residual kept or the error with the residual not `-1`; `Some v` to `store_ok` or `res_ok` by the length against the capacity); `loop` (induction on `count - len`; at `0` the store's continuation is refuted by `LInv`'s `len ≤ count`).
  * `First`: `FInv` (label 24, after the first `Some v`) and `first_ok` (`alloc(64)`, null to `handle_error`, `v` at the block's start, the shunt copied, the header `(4, buf, 1)`, then `LInv` with `[v]`).
  * `NextScalarsP`: `pro` (the prologue's twelve stores) with `pro_keep`, `pro_T`, `pro_S`, `pro_E`, `pro_R`, `pro_res`, `pro_saved`, `pro_frame`; `ok`: the iterator's precondition at `pro` (`TranscriptAt.stack`, the proof's apartness from the frame's objects), then `None` at once (count `0`: `Ok` of the empty vector `(0, 8, 0)`, the Model `some ([], t0)`; else the error, the Model `none`) or `Some v` to `first_ok` and `loop`.
* **Loops (partial)**: `loop` is a plain induction on `count - len`; every pass that comes back to the head has pushed one scalar (`len + 1`), the other paths end at the exit.
* **Pre of the callees inside the proof**: iterator: `TranscriptAt` from `TrM.at` (or `TranscriptAt.stack` at the first call), the slot `sp + 0x70` (`sp + 0x50` first), the shunt `sp + 0x50` (`sp + 0x18` first) and the residual `sp + 8` in the frame, the proof safe (`Live` at entry, so at the call, or above `top`) and apart from all three. `alloc`: `64 < 2^63`. `reserve`: as D1. `handle_error`: `True`.
* **Pre at the sites / Post users**: unchanged statement (14 sites, P4's D4 table: row 44 `ok`).

## Not done

* **Item 3, `sumcheck_round_poly` (107) and `sumcheck` (85) against `SumcheckS`.** Not started. Obstacle: `sumcheck_round_poly` calls `<[&[E]] as Concat<E>>::concat` (function 87, row 87: class D, no contract at all) at its steps for `[constant, claim + sum] ++ tail` (link fields `concat`, sites `s4`, `s9`); a proof needs a concat contract (a fresh `Vec` of the slices' elements in order, through `alloc` and `memcpy` per slice) and its proof first. `sumcheck` calls `sumcheck_round_poly`, so it waits on it. The other callees have partial contracts at the image (`next_scalars` now, `next_scalar`, `E::sum` 35, `E::mul`, `grinding_bits`, `grind_check`, `Sponge::sample`, `poly_eval`, `grow_one`).
* **`ReserveSpecA`'s other six instances** (115, 117, 124, 169, 173, 178): not instantiated (no caller needs them yet).

## Where to look hardest

* `Model.tr_frame` and `Like`: that the transcript states the loop passes through differ from the entry's only in the sponge and the stream offset (`like_step` from `Model.nextScalar_some`), and that the proof's words are kept from the entry (the proof `Live` at entry, or above `top` and apart from the slot by `SlotArgs`), so `TrM` (sponge and stream offset only) rebuilds the full `TranscriptAt` at every cut.
* `FinInv`'s split on the residual word (`sp + 8`): `-1` with the Model's `some (xs, t)`, else the Model's `none`. At `pass_ok`'s `None`: the exhausted range keeps the residual (`hret1_17`) with `count - len = 0` (`ext_zero`); the error writes a word not `ResultUnit`'s `Ok` niche (`Step`'s `none`) with `count - len ≥ 1` (`ext_fail`).
* `Hdr`'s start word (`sp + 0x58`) equal to the length at the head and `len + 1` at the store: the iterator's `start' = start + 1` (`ofNat_succ`), so the iterator's `start < end` test is `len < count`.
* `Loop.res_ok`: the header's capacity and pointer words after `reserve` are taken as the new `cap'`, `ptr'` (`BitVec.ofNat_toNat`), `len < cap'` from `Grown`'s `len + 1 ≤ cap'`, `16 cap' < 2^63` from `Fresh` and `hhe`.
* `NextScalarsP.ok`'s first `None` with count `0`: the slot gets `(0, 8, 0)` (`x10` is the tag word `0`, `x11 = 8`, `x19 = 0`), `VecOk` with `cap = 0` (no freshness asked), `EListAt m1 8 []`.
* `ReserveA/FinishGrow.lean`'s alignment block: that each `Ok` return's alignment is `alloc`'s result and not a stale word.
