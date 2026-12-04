# Wave B2 defence (track B)

Wave B2 freezes and proves `verify_bus_balance`'s callee contracts, and freezes `verify_bus_balance`'s own contract and cut predicates. The statements went through their own review rounds (`review-wb2-statements.md`, `review-wb2-capacity.md`, `review-wb2-vbb.md`). This file is the defence for the proofs' review. Sections are added as functions close.

## Frozen statements changed

### `ClaimsFromPost` pins the claims' capacity (wave B1's contract, changed in wave B2)

`verify_bus_balance` grows `claims` with `push` after `From` (labels 2245 and 2246). Its allocation check `vbb_allocs.py` excludes the growth edge on the first push because the capacity is 2. Before this change, the capacity of 2 followed only from `BufH`'s buffer size together with `ClaimsFromC`'s drift `alignSize 96`, which is indirect. This was round 5's open item 1, and the coordinator asked for the conjunct to be stated.

Before:

```lean
  ∃ bf : Hole, live' = bf :: live ∧ bf ∉ live ∧ ColumnClaimsAtH m' (regs .x10) [c0, c1] (bf :: (b0 ++ b1))
```

After:

```lean
  ∃ bf : Hole, live' = bf :: live ∧ bf ∉ live ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64 ∧
    ColumnClaimsAtH m' (regs .x10) [c0, c1] (bf :: (b0 ++ b1))
```

The statement only gets stronger: the new conjunct is the header word the code stores at `a0` (`fin`'s second store). The proof (`Bus/ClaimsFrom.lean`) closes it from `fin`'s stores in five lines. No Lean module other than `ClaimsFrom` reads `ClaimsFromPost`.

The Python twins already compared the capacity with 2 inside one combined check. They now test it as a separate check with its own failure message:
- `contracts/bus_b1.py` returns `capacity`;
- `fuzz_b1.py` fails with `capacity`.

Each has a mutation that must be caught: `b1-claims-cap` in capture, and `cap-off` in the unit fuzzer.

`Claim` and `TryMap` are left unchanged. Their outputs are a claim's point vector and an array of claims. `verify_bus_balance` never grows either one. They are freed by `drop<Vec<ColumnClaim>>`, whose contract reads each buffer's size from memory. So no caller needs their capacities pinned.

### An `Err`'s payload names a `VerifierError` variant (`ErrWordOk`, faithful `514f87070c`)

Policy (coordinator, on W's shared conjunct): every `Result` contract's `Err` arm states that its payload's discriminant, the word at the slot's `Err.f0`, is below `errVariants = 31` (`ErrWordOk`, `Shared/Repr/Result.lean`); an exact code is optional. Wave B2 has three such contracts, and `verify_bus_balance`'s `Err` cuts must carry the word to the exit.

Contracts (each conjunct added to the `Err` arm, nothing removed):
- `VerifyBusBalancePost`, `none` arm: `ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)`.
- `TableSumcheckPost`, `none` arm: `ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.f0)`.
- `EvaluatePost`: `Model.evaluateRust bc pt = none → ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0)`, beside `ResultEAt`'s weaker `≠ ResultUnit.Ok.tag`. Its only `Err` is its own size check's `MultilinearSize` store.

Cuts (`VerifyBusBalance/Cut.lean`), one field `word` each, on the word the code later stores at `res + 8` (read off the template; the old `vbb_liveness.dead` entries for these words named the same stores):
- `ErrOut` (186): `(regs .x10).toNat < errVariants` (stored at 187).
- `ErrG` (2078): `(regs .x16).toNat < errVariants` (stored at 2080).
- `ErrG2` (2083): `ErrWordOk m (R0 .x10 + ofNat ResultBusResult.Err.f0)`, already in the slot.
- `ErrL`: at 2355 `x16` (the sumcheck's word, carried through `x9` from 2622 to 2078); at 2603 the word at `sp + 0x148` (loaded at 2616 or 2619). At 2461 the code writes the constant `GkrLayer` (10) after the cut (2469, 2512) and at 2482 `stream` already pins `x19` to `StreamExhausted`, so neither needs a new field.
The payload's second word (the variant's field: `x15` at 2078, `sp + 0x88` at 2355, `sp + 0x158` at 2461, `x9` at 2482 and 2603) stays unstated and dead: the post states the discriminant's bound only.

The callees whose words these are do not all carry `ErrWordOk` yet (`GrindCheckC`, `SumcheckC` and `NextScalarC` state the tag or `≠ Ok.tag` only; track T is adding the bound); the parts that forward one take that callee's bound as a named hypothesis until it does. `NextScalarsC` pins `StreamExhausted` exactly, which implies it.

Twins: `contracts/bus_b2_cuts.py`'s `VerifyBusBalanceC.post` checks word 1 `< 31` on `Err` (mutation `vbb-errword` asks the opposite); each `Err` cut's twin has the field `word` (`err_word`; mutation `cut-errword` asks the opposite); `contracts/bus_b2.py`'s `EvaluateC.post` and `TableSumcheckC.post` check `< 31` on `Err`.

Evidence, from `formal/rv64mc/campaign/faithful/contract-fuzz`:
- `lake build Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Cut Rv64mcFaithful.ProofF.Bus.Obligations.Defs Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs Rv64mcFaithful.ProofF.Bus.Selectors`: rc 0 (`Bus.TableSumcheck.Defs` rebuilt alone after the review found its product stale: rc 0).
- `fuzz_b2_cuts.py --jobs 6 fibonacci-rate4.words`: 28 patches, 0 failures (`run_fuzz_b2_cuts_fibonacci.log`); every `Err` cut held (`vbb-err-out` 1, `vbb-err-g` 9, `vbb-err-g2` 18, `vbb-err-l-a` 1, `-b` 2, `-c` 2, `-d` 6).
- `--mutate cut-errword` on the seven `Err` patches: 15 failures, the field `word` failing at `ErrOut`, `ErrG`, `ErrG2` and `ErrL` at 2355 and 2603 (`run_fuzz_b2_cuts_mutation_cut-errword.log`); `--mutate vbb-errword`: 7 of 7 (`run_fuzz_b2_cuts_mutation_vbb-errword.log`).
- Liveness (L's `liveness.py`, the same options file) with the four `Err` discriminant entries removed from `vbb_liveness.dead`: `gaps: 0` (`run_liveness_vbb.log`); on a copy of `Cut.lean` without `ErrG.word`: `gaps: 1`, `x16` at 2078 (`run_liveness_vbb_mutation_drop-errg-word.log`).
- `capture_b2.py --contracts evaluate,table_sumcheck --flips 1 --seed 9741 --jobs 8` over the 36 input files: 72 runs, 46 calls, 0 failures (`run_capture_b2_errword_9741.log`). The inputs reach neither callee's `Err` arm (a decodable bytecode passes `evaluate`'s size check, and every flipped run that reaches `table_sumcheck` returns `Ok` or panics), so these two twins are checked only for not breaking the `Ok` path; their `Err` words are their own constant (`MultilinearSize`) or forwarded callee words, which their proofs carry.

The review accepted this change (`review-wb2-r5-recheck.md`, addendum); its notes for the parts are in the map (`maps/verify_bus_balance.md`, "`Err` words, for the parts").

`NextScalarsC'`, `Bus/Pending.lean`'s copy of T's contract, is deleted: faithful now has `NextScalarsC` (`Shared/Contracts/Transcript.lean`, textually identical) at the image (`Transcript.NextScalars.total_image`), so the three exclusions of the allocation check that rested on the copy rest on a proved contract.

### `EvaluatePre` and `VerifyBusBalancePre` bound the bytecode's `len` (coordinator's decision (b))

The Evaluate worker found `EvaluateC` false as frozen. `BytecodeAtH` (P1's, `BytecodeNew/Cut.lean`) states only `M.getMem (res + 24) = BitVec.ofNat 64 bc.len`, and nothing bounds `bc.len`. `evaluate`'s size check (labels 16 to 19) compares that word with `1 << (n & 63)`. At `bc = ⟨2^64 + 1, [], []⟩` and the empty point, the word is `1 = 1 << 0`: the code takes the `Ok` path and stores tag `0`. Meanwhile `evaluateRust` is `none`, since `bc.len ≠ 2^0`, so `EvaluatePost` asks for the `Err` tag. `verify_bus_balance` passes its bytecode through the same `BytecodeAtH`, and `EvalCall.pre` carries `EvaluatePre`, so its `Pre` needed the bound too.

The change: `bc.len < 2 ^ 64` right after `BytecodeAtH` in both `EvaluatePre` and `VerifyBusBalancePre`, with each docstring updated. Not (a), a bound inside `BytecodeAtH`: that would reopen `Bytecode::new`'s closed P1 proof.

Evidence:
- `Bus/Obligations/NewLen.lean`, `newRust_len_lt`: `newRust words = some bc → bc.len < 2 ^ 64`. The proof uses `newRust`'s own shape check, `len = n <<< 4` with `n ≤ 2^30`. `walk` gets the conjunct from `Bytecode::new`'s `some` arm and this lemma, with no memory reasoning.
- The same file, `evaluate_len_cex`: a statement-level check at the counterexample's values, conditional on its hypothesis `hok` (a final state whose slot holds the `Ok` tag, which is what the code's `Ok` path stores; the run itself is not evaluated). It shows four things:
  - the header word equals `1#64 <<< (0 &&& 63)`, which label 19 compares;
  - `evaluateRust bc [] = none`;
  - `EvaluatePost bc []` refuses every final state whose slot holds the `Ok` tag;
  - `¬ bc.len < 2 ^ 64`.
  It is not a machine counterexample as `DeallocateCex` is: `evaluate`'s run calls `eq_kernel`, `clmul` and `deallocate`, so the claim that the code reaches the `Ok` store rests on reading labels 14 to 19, not on a kernel run.
- Both lemmas build with rc 0. Axioms: `[propext, Classical.choice, Quot.sound]`.
- Twins: `VerifyBusBalanceC`'s pre twin has the field `bytecode_len`, and `EvaluateC.pre` checks the length too. Both are vacuous by construction, because the twin's `len` is the 64-bit header word. The coordinator accepted `evaluate_len_cex` as the unit check in place of a mutation.

### `TableSumcheckPre` keeps the inputs apart from the transcript (coordinator's decision)

The TableSumcheckC worker found the contract false as frozen and stopped before writing any proof.

Why it was false:
- `TableSumcheckPre` kept the input slices only by `KeptH`. `KeptH` excludes the call's generic writes (its stack below `sp`, the free heap) but not its `Out` region, the transcript's 360 bytes.
- `TranscSlotPre` keeps apart from the transcript only the slot and the proof's blocks. So an input on the caller's stack could lie inside the transcript.
- `sumcheck` and `next_scalars` write the transcript (the sponge at offset 0, `stream_offset` at 336). The code reads its inputs again afterwards:
  - the heights at labels 1057 and 1101;
  - `equality_point` at 308 to 316;
  - the opcodes at 1124, 1129 and 1240;
  - the bus forms from 1292;
  - the powers inside `dot`;
  - stack word 0 at 303.

The counterexample, worked out by hand (not kernel-checked):
- The inputs: one table (opcode 0), the point of length 1, and `heights = [1]` with its pointer at `trAddr + 336`, where `t.streamOffset = 1`. The transcript is unchecked, the stream long enough, and the sponge holds no ground challenge.
- `sumcheck` (one round, count 4) reads three scalars, so the re-read height is 4.
- At label 1103 the point's length 1 is below it, so the code jumps to 1536 and calls `slice_index_fail` (1542).
- The run stops with `Room` and with `¬ TableSumcheckFail`, which `ContractXTH` forbids.

The emulated machine run of this state confirms it (`fuzz_b2.py ts_alias`, below); neither the hand derivation nor that run is kernel-checked. Under the mutation that drops the new conjunct, the emulated run halts in `slice_index_fail` at label 1542 with room, and the harness flags the stop.

The change: `TableSumcheckPre` gains one conjunct per input, in `BusR`'s form (`Apart`, `Spec/Transcript/Repr.lean`), apart from `trAddr`'s `Transcript.byteSize` bytes:
- the four stack words (`Apart (regs .x2) 32 ..`);
- `tables = [] ∨ ..` (the tables' `80 · |tables|` bytes);
- the heights;
- the bus forms' headers;
- every block of every bus form's `FormsAtH`;
- `cps`, `fps` and `eqp`, each `xs = [] ∨ ..`.

`walk` can supply them: Rust's `&mut Transcript` aliases nothing, and at `walk` the inputs are in the layout's heap blocks or `walk`'s frame, apart from `walk`'s transcript.

The slot needs no `Apart` against the inputs. Checked on the listing:
- The slot is written at the three `Err` stores (labels 124 to 127, 1378 to 1382, 1439 to 1443) and on the `Ok` path after the last input read.
- After each `Err` store the code only frees and returns. It reads the frame, the allocator's static (`s6`, `s3`, `s0` at 1390, 1430, 1492, 1505) and the rows' new blocks (1457 to 1470, through `sp + 0x1c8`), never an input.
- `TranscSlotPre`, `SlotH` and freshness keep the slot apart from all of those.

The cross-track audit (`scratchpad/review/audit-transcript-alias.md`) found no other contract with this gap.

Evidence (from `formal/rv64mc`):
- `lake build Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs Rv64mcFaithful.ProofF.Bus.Obligations.Defs`: rc 0.
- Twins: `contracts/bus_b2.py`'s `TableSumcheckC.pre` checks each new conjunct with its own message (`cps`, `fps`, `eqp` each named). The mutation `b2-ts-apart` drops the heights' check; it is the only one with a mutation, since an aliased `fps`, `eqp` or form block changes the values read rather than forcing a stop, and an alias state for them would need the Model's reference to tell, which the review left optional.
- `fuzz_b2.py ../../../out/genF.elf ts_alias 20 9751`: the `Pre` twin refuses all 20 constructed states (`run_fuzz_b2_ts_alias_9751.log`).
- With `b2-ts-apart`, all 20 runs halt with room where the Model fails nowhere: 20 failures, `stop halt2 room` (`run_fuzz_b2_ts_alias_mutation_b2-ts-apart_9751.log`).
- `capture_b2.py --contracts table_sumcheck --flips 1 --seed 9752 --jobs 8` over the 36 input files: 72 runs, 21 calls, 0 failures, `Pre` failures 0 (`run_capture_b2_ts_apart_9752.log`): every real call meets the new conjuncts.

### `verify_bus_balance`'s `Err` cuts drop the transcript's proof pointer (`FrE`, coordinator's decision)

Found by the lead while writing part B3's `Err` exit, before any later part wrote one.

Why the cuts were unusable: every `Err` cut (`ErrOut`, `ErrG`, `ErrG2`, `ErrL`) carried `ErrCommon.fr : Fr`, whose `proof` field says the transcript's proof pointer (`proofAddr m (R0 .x12)`) is the entry's. The transcript callees whose `Err` leads to these cuts (`GrindCheckC`, `NextScalarC`, `NextScalarsC`, `SumcheckC`) give `proofAddr` kept only on `Ok`. Their `Err` posts say nothing of the transcript, and their frames include it. So after a callee's `Err`, `Fr.proof` could not be derived. The field was unprovable, not false: the code does not move the pointer, and no run breaks it. Parts B1 and B3 had passed around the gap by giving their `Err` continuations a conditional form (the cut given the pointer fact).

The change is to the cuts only. No contract changes.
- `Cut.lean` gains `structure FrE` (`sp`, `frame`, `saved`: `Fr` without `proof`) and `Fr.toFrE`. `ErrCommon.fr` is now `FrE`.
- `ErrOut.lean`'s `ErrFree` and `Ret` (label 254, shared with `OkOut`'s part) also carry `FrE`. `ErrOut.toFree` no longer proves the pointer through the two slot stores.
- `Common.lean` gains `Vx.frE_call` and `Vx.frE_step`, which are `fr_call` and `fr_step` without the pointer.
- B3's `grind_call` and `bits_grind`, and B1's `lay_tail`, `front` and `front_grd`, now take plain `Err` continuations.

Why nothing is lost:
- No `Err` path reads the proof pointer. The `Err` cuts' live sets (`liveness.py --cuts`, rerun on the changed `Cut.lean`) hold the transcript's address at none of them: `x9`, the transcript's register, is dead at 186, 2078 and 2083, and at 2461, 2482 and 2603 it holds a size (`2^step`, the free size at 2468 and 2558, map section 6). Slot `0x148`, live at the `ErrL` labels, is never the transcript's address. At 2603 it is the `Err` payload's discriminant (`ErrL.word`). At 2482 it is still the pointer stored at 918, the base of the loop that frees the headers (2486 to 2506), and it becomes the discriminant only at 2508. At every `ErrL` label it is a frame word (review `review-wb2-fre.md`, finding 1).
- After the slot is written, the `Err` paths only free blocks: `ErrOut`'s six placement buffers (188 to 253), plus the GKR blocks on `ErrL`'s path. Then they run the epilogue. Each free reads only its own header in the frame and the allocator's static. `ErrOut.lean` builds with no use of the pointer: `ErrOut.toFree`'s pointer bullet was the only one, and it is deleted.
- `VerifyBusBalancePost`'s `none` arm says nothing about the transcript (`live'.Perm live`, the tag, `ErrWordOk`). Its `Out` already allows transcript writes, and `FrE.frame` still bounds the write set.

Evidence (from `formal/rv64mc`):
- `lake build Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Front Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrOut Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Weights` (which rebuilds `Cut`, `Common`, `Bits`): rc 0. The axiom guards of `bits_grind`, `front_grd` and `errOut` hold.
- Twin: `bus_b2_cuts.py`'s `err_common` uses `fre_fields` (`fr_fields` without `proof`). The mutation `cut-errfr` expects `FrE.sp` one word off. Over the seven `Err` patches it gives 19 failures, all `<Cut>: sp`, at all seven `Err` cuts (`vbb-err-out`, `-g`, `-g2`, `-l-a` to `-l-d`), and every non-`Err` cut holds (`run_fuzz_b2_cuts_mutation_cut-errfr.log`). This shows `FrE` is still checked at every `Err` cut. It does not show that dropping `proof` was needed: no run breaks the old field, which was dropped because it was unprovable from the callees' `Err` posts.
- `fuzz_b2_cuts.py --jobs 6 fibonacci-rate4.words`: 28 patches, 0 failures; every `Err` cut held as before (`run_fuzz_b2_cuts_fibonacci.log`).
- `liveness.py --cuts` on the changed `Cut.lean` (command in `run_liveness_vbb.log`): `gaps: 0`, rc 0.

What the statement reviews missed (all found while proving, each fixed by a coordinator decision above):
- `EvaluatePre` with no bound on the bytecode's `len`.
- `TableSumcheckPre` with no apartness of its inputs from the transcript.
- The `Err` cuts' payload words. `ErrWordOk` was added to the `Post`, but the cuts at first did not carry the word the parts need to reach it.
- `ErrCommon.fr`'s `proof` field, unreachable after a transcript callee's `Err` (this section).

### Cut amendment: the GKR point's capacity in `GInv` and `GkrOut`

The capacity class: `Mem` (2121) asks for `sp + 0x2d8 = |pt|`, which the code copies at 2106 from `sp + 0xc0`, the point's capacity word. `GInv` (686) and `GkrOut` (2071) bounded that word only through `BufLive`, so B23 could not give `Mem`. Both now carry `point_cap : m.getMem (spOf R0 + 0xc0#64) = BitVec.ofNat 64 pt.length`, approved by the coordinator. `LSlots` (the layer's interior cuts, Cut.lean:635) carries the same point but is not amended: no part from B10 to B21 reads the word, and no store in 686 to 1986 writes it.

Every hand-over into an amended cut, each from the template's listing (`Lgoto`/`Lcond` targets and fall-throughs):

| into | from | the fact that gives `point_cap` |
| --- | --- | --- |
| `GInv` at the first head | B9 (`Vx.ginv_of`, fall-through from 685) | the store of `0` to `sp + 0xc0` at 646, with `pt = []` (the empty `Vec`, pointer 8, no allocation): `ginv_of`'s existing `hc0` |
| `GInv (L - step)` | B22 (`Lgoto 686` at 2070) | the store at 1987 of the capacity of `point = [y, x].concat()` (1972), which `ConcatVecEC`'s post pins to the result's length (faithful `6c629f80c0`) |
| `GkrOut` | B22 (`Lcond ... 2071` at 2069, the layers done) | the same store and pin |

No other edge reaches 686 or 2071. The depth-0 path (645 to 2097) skips both and is dead under `VbbPreObligation`'s `0 < busDepth l`, which `ginv_of` already uses. There is no early exit into `GkrOut`.

Among the parts that start at `GInv` (B10 to B21), none produces `GInv` or `GkrOut`. They end at the layer's interior cuts or at `ErrL`, and they read `GInv` through its fields, so the new field breaks none of them. Each layer's `GInv` is built fresh by B22 from the concat.

Evidence:

- Rebuilt every module under `Bus/VerifyBusBalance/` through lean-slot. `lake build` rc 0, 5172 jobs. The only proof change is `ginv_of` passing `hc0`.
- Twin: `contracts/bus_b2_cuts.py`'s `GInv` and `GkrOut` twins check `point_cap`. The 36 fixtures with one flip each (`run_capture_b2_cuts_9911.log`, 72 runs, 23 calls): `GInv` held 165 times and `GkrOut` 21, with 0 cut failures. The 28 constructed patches (`run_fuzz_b2_cuts_fibonacci.log`) gave 0 failures.
- Mutation `cut-ptcap` (expect the capacity one more): flagged at every reach (`run_capture_b2_cuts_mutation_cut-ptcap.log`: `GInv` failed 7 times and `GkrOut` once, each on `point_cap`).
- The bound mode (`--bound`) covers only `table_sumcheck`, so it does not apply to these cuts.

## Proofs at the image

Every image theorem below carries the axiom pin `propext, Classical.choice, Quot.sound` (`#guard_msgs in #print axioms`), and its module built with rc 0 on the commit named. Heartbeats are measured with `set_option Elab.async false in #count_heartbeats in` on a scratch copy; every executor-run declaration is under 1M.

### The three drops (`58ae644e7a`, `9ba8413d6a`, `6bf4320e43`)

**What.** `DropBusLayoutC`, `DropVecColumnClaimC`, `DropSidesC` over any program holding the template (`Drop.Bus.total`, `Drop.ColumnClaims.total`, `Drop.Sides.total`) and at the image (`Drop.Bus.busLayout_image`, `columnClaims_image`, `sides_image`), in the `DropSpecT` shape of the finished drops. **Why.** `drop_glue::<BusLayout>` reuses `drop_glue::<keccak::Claim>`'s frame state, free step and header-keeping lemma rather than restating them; the two loops (`Vec<ColumnClaim>`'s points, the iterator's remaining tuples) are bottom-tested, and `Sides` takes the early return when `start = end` separately, which is the case `verify_bus_balance` reaches at 3400 (`SOut`'s `iter_end`, review R5-2). **Claims.** Hypotheses are only `env.alloc = AllocEnv.image` and the generated need; `deallocate` is `Deallocate.total_image`. **Evidence.** Heartbeats: `Drop.Bus.total` 110,396; `ColumnClaims.total` 149,192 (`cc_free` 23,041); `Sides.total` 59,284 (`sd_free` 19,592).

### `FromElemFormC` (`15800e6538`)

**What.** `Bus.FromElemForm.total`, `total_image`. The run splits at label 166: `total` runs the prologue, the inlined `allocate_first_fit` (`AffSpecT.site`; `halt` on `Err` refuted by `galloc_none_not_room`, so the stop is exactly `HeapStop`), `used` raised and the element's length test (the nonzero branch is dead by `FormAtH`); `tail` takes the facts at 166 (`AllocNew` of the block, the saves, the element's words, the frame) and runs the block stores, the header and the epilogue. **Why.** The single piece measured 1,033,479 heartbeats. **Claims.** The post's terms capacity (`0` in a clone, the element's own in the last row, review of the capacities R1) is the header the code stores. **Evidence.** `tail` 597,995, `total` 342,354; module build rc 0, 54 s. A kernel deep recursion from `omega` on `toNat` sums with constants near `2^64` in the prologue's frame was removed by routing those bounds through `toNat_neg`.

### `SelectorsC` (`a9dee01eba`)

**What.** `Bus.Selectors.total`, `total_image`: `from_iter` over the placements with closure 3 (`eq_above` on each). Split at the loop head (`Inv`, label 40) and after the call (`Mid`, label 45). **Claims.** `total_image` takes one hypothesis beyond the environment: F3's `EqAboveC`, closed since the merge of faithful `bed49be498` by F3's `Multilinear.EqAbove.total_image`, so `total_image` takes only `hae` and `eq_eval`'s class-mask word in `env.data`. The stop facts are named lemmas (`stop_alloc`, `stop_call`); the `Ok` path uses no `Room` (rule 18). **Evidence.** `run` 282,178, `step` 85,630, `after` 60,170, `exitT` 73,571.

### `FrameworkC` (`443c30225e`)

**What.** `Bus.Framework.total`, `total_image`: closure 2, split by its three `dot` calls (`run`: prologue, allocation, `weights[..3]`'s bound; `first`, `second`, `third`; `exitT`). **Claims.** No `Pending` hypothesis: `dot` is F's `Multilinear.Dot.total_image`; the hypotheses are `env.alloc = AllocEnv.image` and clmul's class-mask word in `env.data`. Stop lemmas: `stop_alloc` (`Err` only without `Room`), `fail_dot1/2/3` and `dot_short` (the slice bounds and `dot`'s own stop are exactly the Model's failure, `FrameworkFail`); `memory`'s bounds checks are refuted by `Pre`. The `Ok` paths use no `Room`. **Evidence.** `run` 328,545, `first` 183,276, `second` 627,479, `third` 251,077, `exitT` 321,457.

### `BusLayoutC` (`8794438c9d`)

**What.** `Bus.BusLayout.total` over any program holding the template, and `total_image` with hypotheses `hae` and the need only: `StackOffsetsC` is closed by F3's `Multilinear.StackOffsets.total_image`; memcpy, deallocate, the allocator, `halt`, `split_off`'s `assert_failed` and `capacity_overflow` by their image theorems. Parts, each a theorem from a record `Fx` of entry facts and a continuation: `Entry` (saves, the sizes' buffer), `Copy` (the framework's `memcpy`), `Loop1` (each block's `log_rows`), `Offs` (`stack_offsets`), `Place` (the placements' buffer), `Loop2`, `Free` (the offsets), `Tables` (`split_off`'s buffer, `T = 8` when there are no tables), `Exit` (the `memcpy` into `T`, the seven result stores, the free of the sizes) and `Ret` (restores, `BusLayoutPost`). **Claims.** The only stop is `HeapStop`: each failed allocation goes through `galloc_none_not_room`; `capacity_overflow` is dead since `16 n ≤ 2^63 - 1` gives `n < 2^59`, and `assert_failed` since `n ≥ k`. The live set changes by one block per allocation or free and ends at `bP ++ bT ++ live` (`AllocAt.perm`), the top at most `τ + busLayoutP` (`τ3_busLayoutP`). `framework` is the placements' first `k` with capacity `n`, owning `P`; `tables` the rest with capacity `n - k`, owning `T`; `depth ≤ 64` by `log2CeilRust = 64 - clz`. The cut at 136 carries `T % 8 = 0`, which `memcpy`'s contract needs even for an empty copy. `Exit`'s memory invariant `MmO` is `Mm` with the frame widened to `BusLayoutOut`. **Evidence.** `lake build Rv64mcFaithful.ProofF.Bus.BusLayout` rc 0, axiom pins pass. Heartbeats (thousands): entry 165, exit1 101, loop2 89, place 54, epilogue 51, tables 46, loop1 40, offs 35, copy 24, exit2 20, free 13.

### `FromElemFormsC` (`ec46b6c1a4`)

**What.** `Bus.FromElemForms.total` over any program holding the template, and `total_image` for every need at least 320 (240 bytes of frame and `deallocate`'s 80), with `hae` alone. Parts cut at labels 67, 101, 57, 166, 176, 174, 217, 242, 247, 256: `entry`; the row loop `outer`, `inner`, `rowEnd`, composed by `rows` (`Total.loop` on the rows left); `fill` (the last row, the element moved in); `tail` with the post (`Post.lean`); and for `n = 0` the element's drop (`d166`, `dstep`/`dnext` composed by `dloop`, `d217`, `dfin`). **Claims.** Only `HeapStop`; the clones allocate a buffer of `|fs|` forms each and nothing per form (the element's forms have no term, `FormsAtH`); for `n = 0` the element's blocks are freed and `live' = live.diff be`, otherwise all of them move into the last row (`FreshBufs`). **Evidence.** Module builds rc 0, axiom pins pass. Heartbeats: entry 367,897, tail 287,451, rowEnd 171,603, inner 145,155, dfin 116,637, outer 101,707; the rest under 80,000. 2,625 lines over 12 files.

### `EvaluateC` (`b801333d08`)

`Rv64mc.ProofF.Bytecode.Evaluate.total_image env hae hd hEK hn : EvaluateC env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.Evaluate need`. Beyond the environment facts (`hae`, `hd`: the class-mask word that `Clmul.total_image` asks), it takes one hypothesis, `hEK : EqKernelC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.EqKernel 752` (F4's contract, not yet proved), at need `0x1d0 + 752 = 1216`. Callees: `Clmul.total_image`, `Deallocate.total_image` (need 80), `panicBoundsCheck_image`. The generic `total` takes `L.WF p`, the allocator and data hypotheses, and `EqKernelC`, `AbortsH`, `ClmulC`, `DeallocSpecTC` at their needs.

Decisions:
- **Parts.** The cut plan follows `maps/bytecode_evaluate.md`:
  - `Entry`: entryA (labels 0 to 25, to 26 or the `Err` store at 671 to 673), entryB and entryC (the two `eq_kernel` calls), entryD (to `HO 0`, or to the exit when the zip is empty).
  - Then the outer loop (`Outer`, `Loop`), the member and weight loops (`Member`, `Weight`), the inlined products (`Prod`), and `Exit`'s exit1, exit2 and epilogue.
- **The size check.** Label 19 reads the word `bc.len % 2^64`. With `EvaluatePre`'s new `bc.len < 2 ^ 64` (this commit's statement change), `Nat.mod_eq_of_lt` turns the word equality into `bc.len = 2^n`, both for the `SizeOk` entryA hands to label 26 and for its negation on the `Err` path. The `Err` path stores tag 1 and the constant `MultilinearSize` (0), which gives `ErrWordOk`.
- **The panic.** `EvaluateFail` holds exactly where `panic_bounds_check` fires. On the empty-zip path, entryD shows `¬ EvaluateFail` from the zip's length being 0.

Invariants: from the end of the entry, `Fr` (memory outside `[stackLimit, top - 104)` kept, with the static data and the code), `Cst` (the frame's constants), and `ExD` (the allocator with the two tables' buffers `bH :: bL :: live`, each by its slot word).

Evidence (from `formal/rv64mc`, through `lean-slot.sh`): `lake build Rv64mcFaithful.ProofF.Bytecode.Evaluate` rc 0, no warning in `ProofF/Bytecode`; the axiom guards of `total` and `total_image` pass with `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by` or `axiom` in the Evaluate files. Heartbeats measured with `#count_heartbeats` and `Elab.async false` (with async on, the count misses most of the proof): `Prod` 283180 (limit 425000) and `Outer` 277612 (420000); `Weight` 112232 and `Member` 86259 run at the default.

### `TableSumcheckC` (`a2cba8cf63` to `ccc4b84d52`, five workers)

**What.** `TableSumcheck.total_image` (`Bus/TableSumcheck.lean`), `total`, and `run` over a fixed ghost allocator. They are composed from the 83 part modules under `Bus/TableSumcheck/`, all listed in the map's file table (`maps/table_sumcheck.md`):
- `run_head`: the entry through sumcheck's call; its `Err` goes to the `Post`.
- `ok_term`: sumcheck's `Ok` through the weights, the rows (`rows_join`), the terminal (`term_tail`), the drops and the epilogue.
- `zero_mid`: the zero-table path.
- The no-table path from 1370 (`zero_join`).

**Claims.**
- Every callee is discharged by its image theorem: `SumcheckC` by `Transcript.Sumcheck.total_image`, `NextScalarsC`, `DotC`, `ConstraintsC`, `FormEvalC`, `ClmulC`, the allocator, `deallocate`, `memcpy`, `halt`.
- The remaining hypotheses are environment facts: `hae`, `KeccakFData`, `hsl`, the clmul class mask, the `vec![None; n]` bound at `0xa0000388`, and the `TABLE_WIDTHS` and `N_CONSTRAINTS` data words.
- No frozen statement changed after `9935807e63`.

**Budget.** Every stop site is checked against `tableSumcheckP` from what the cut states, not from runs. Worker 3 found six part stops asking for room `P` does not charge, because `alignSize 0 = 16`:
- an allocation the code skips at size 0;
- `P = 0` with no table;
- `ttau` ending exactly at `τ + P`.

Each allocating part's stop now carries a positive-size premise, proved in the branch that allocates (`2bbe759086`), so every stop's top is a prefix of `P`'s sum. The terminal's stops carry `ck = true` (`b00544d8e0`), since `termsFail` counts only a checked transcript. Both are premises inside the parts' own continuations: no contract changed.

**Evidence.**
- `lake build Rv64mcFaithful.ProofF.Bus.TableSumcheck`: rc 0, rebuilt by the lead.
- Axiom guards on `run`, `total`, `total_image` and `zero_mid`.
- Heartbeats, measured with `#count_heartbeats`:
  - `zero_mid` 75,650, `run` 6,982, `total_image` 2,739, `total` 573, `mid_term` 163,896 (re-measured in the review of `face29f4c9`);
  - after the review's fixes: `ok_pos` 393,892 (raise 600000), `err_out` 247,822 (raise 370000), `fm_alloc` 122,347 (raise 185000);
  - `ok_zero` (692,567 at `face29f4c9`) split: its frame-words block is now `zero_frame` at 31,732 and `ok_zero` is 107,270, both at the default;
  - the raises of `mid_join`, `rows_join`, `rwh_mk`, `sc_tag` and `mem1_read` dropped (each builds at the default);
  - every declaration under 1M.

### `table_sumcheck`'s bound-carrying twin

`capture.py --bound` (wave B2's hook `contracts/bus_b2.TsBound`, set by `capture_b2.py`) follows the bound the parts carry from `table_sumcheck`'s entry. Each direct callee is charged what its Lean contract states (`TS_CHARGES`), never the run's spend:

- the allocator's `alignSize` of the request;
- `SumcheckC`'s `sumcheckP` and `allocP (16 |eqs|)`;
- `NextScalarsC`'s `collectP`;
- `ConstraintsC`'s `constraintsP`;
- none for `deallocate`, `memcpy`, `dot`, `Form::evaluate` and `clmul`.

The bound is checked where the parts state a stop. At each callee's entry, the charges so far plus its peak must be at most `tableSumcheckP`. At each return, a charge below the callee's observed drift (the top's rise, or the blocks it allocated and still holds) is an error, since its contract's drift would not cover what the call left. At `table_sumcheck`'s return, the charges must be at most `P`.

Two mutations are negative controls:

- `ts-bound-align0` also charges `alignSize 0 = 16` at each allocation the code skips for a zero size, as the parts' stops did before `2bbe759086`.
- `ts-bound-low` charges each callee a drift 16 less.

The fixtures never skip a zero-size allocation, so `ts-bound-align0` passes on all of them. The new `fuzz_b2.py` mode `ts_bound` runs `table_sumcheck` under `capture.Cap` from constructed states where the code does skip them: one table of opcode 0 with height 0 (so `n = 0`), or no table.

Fixing this also fixed a bug in `capture.py`'s return hook: under `--bound` it had skipped the dealloc shadow check.

Logs:

- `run_capture_b2_bound_9791.log`: the 36 fixtures with one flip each, 72 runs. 22 `table_sumcheck` calls (the rest stop before it), 88 to 107 callee charges each, no bound error, no shadow error.
- `run_fuzz_b2_ts_bound_9781.log`: 40 constructed states (15 with no table, 25 with one). The twin holds, and `TableSumcheckC`'s Pre and post pass.
- `run_fuzz_b2_ts_bound_mutation_ts-bound-align0_9782.log`: flagged on 20 of 20.
- `run_fuzz_b2_ts_bound_mutation_ts-bound-low_9783.log`: flagged on 20 of 20. Under this mutation the mode always builds one table, because with no table no charge is positive.

## `verify_bus_balance`'s parts (proved over any program holding the template; composed at the end)

### Parts B1 to B4 (`9f1201670c`, `10ab3f8951`) and B5 to B9 (`9e66431c43`)

**What.**
- B1 `front`, and B1 with B3 as `front_grd` (`Front.lean`, `Bits.lean`): entry to `Grd` or `ErrOut`.
- B2 `grd_alloc`, `smp_of` (`Weights.lean`).
- B4 `errOut` (`ErrOut.lean`): `ErrOut` to the return, the six frees and the epilogue.
- B5 to B7 `smp_b5_0`, `smp_b5_1`, `smp_b6`, `smp_b7` (`Samples.lean`): `Smp k` to `Wts`, given `DuplexC`.
- B8 `wts_gkr0` (`Wts.lean`): `Wts` to `Gkr0`, or `ErrG` at 2078. The duplex calls (561, 600), the bounds stubs (3564, 3585) and the tag panics (2533, 3497) are refuted: after `beta` no challenge waits and the queue is empty (`wts_ground`).
- B9 `gkr0_ginv` (`Gkr0.lean`): `Gkr0` to `GInv` at the first layer. The depth-0 exit 2097 is dead, by the `Pre`'s `0 < depth` and `busDepth < 64`.

**Claims.**
- Each part's theorem takes its callees' contracts as hypotheses at their needs, and one continuation per exit cut. The `Err` continuations are plain (`FrE`, above).
- B9 takes one environment fact `Vx` does not carry: `(L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data`, the constant loaded at 651. `Layout/Concat.lean` takes it the same way, and the image theorem supplies it.

**Budget at the stop and grow sites**, each derived from the cut's `HeapAt.budget`, not from fixtures:
- B9's allocator `Err` (631, halt 3562): `stop_room` needs `layoutsP + 256 + alignSize 48 ≤ vbbP`, which follows from `vbbPSplit`.
- B9's values block (628): `GInv`'s `τ + gkrP d 0 ≤ τ0 + gkrTop l`, from `gkrTop`'s definition.
- B8's `ErrG`: `τ ≤ τ0 + vbbP`.
- B1 to B4 were checked in the same way, and no gap was found. B5 to B8 neither allocate nor stop.

**Evidence.**
- `lake build` of `…VerifyBusBalance.Front`, `.ErrOut`, `.Weights`, `.Samples`, `.Wts` and `.Gkr0`: rc 0, rebuilt by the lead after each worker's commit.
- Every part theorem carries an axiom guard `[propext, Classical.choice, Quot.sound]`.
- The local cuts for loads after stores, which the executor does not resolve, are `C555`, `C580` (`Wts.lean`) and `Gv` (`Gkr0.lean`). Each fixes the memory with its facts proved first.

### Parts B10 to B13 (`9433247f1a`, `9f271dff60`, `af7a2c449a`, `42b6c783da`)

**What.**
- B10 `b10` (`ScCall.lean`): `GInv` to `Sc` (766), or `ErrL` at 2355.
- B11 `b11` (`Children.lean`): `Sc` to `Ch1` (851), or `ErrL` at 2603.
- B12 `b12` (`Pulls.lean`): `Ch1` to `Chk` (937), or `ErrL` at 2482.
- B13 `b13` (`Products.lean`): `Chk` to `Prod 0 0` (1013), or the replay at 1809 under `Chk` with `checked = false` (no named cut, by the coordinator's choice).

Each part takes its callees' contracts as hypotheses at their needs: `DuplexC`, `PolyEvalC`, `RustAllocSpecT`, `SumcheckC`, `NextScalarsC`.

Dead exits:
- B12: 883, 907, 923, 936, 926 from 865, and 2603.
- B13: 2095 (`x24 = -1`), 1788, and 986 (every child has `2^step > 0` scalars).

**Claims.**
- The `ErrL` exits are plain `FrE`.
- `b13` takes the env fact `(L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data`, which the image theorem supplies, as for B9's.
- `b10` takes one named premise, the point's capacity `m'.getMem (sp + 0x3c0) = |pt|`. The frozen cut `Sc` pins the capacity, while `SumcheckC`'s `Ok` post gives `EVecAtH` (capacity at least the length). By the coordinator's decision (a), T's `SumcheckC` gains the capacity pin. After faithful 6c629f80c0 (merged at `5946cfdffe`), `03016c4d07` discharges it: the post's pin with `sumcheck_length` gives `|pt|`, and `b10`'s continuation is plain. `table_sumcheck`'s `sc_call` drops the new conjunct into its `ScPost`.

**Budget**, derived from `layerParts` and `gkrP`:
- B10: the allocation at 722 and sumcheck's stop and growth, within `vbbP`.
- B11: `layerSpent 2 + collectP ≤ gkrP`.
- B12: at 854, `layerSpent 3 + 96 ≤ gkrP`; each pull, `layerSpent (3 + j) + collectP ≤ gkrP`.
- B13: at 974, `layerSpent 6 + alignSize 48 = layerSpent 7 ≤ gkrP`.

**Evidence.** `lake build` of `.ScCall`, `.Children`, `.Pulls` and `.Products`: rc 0, rebuilt by the lead. Each part carries axiom guards.

### Parts B14 to B19 (`117626c1bd`)

**What.**
- `Vx.prod_loop` (`ProdLoop.lean`): from `Prod j k` (1013) to `Prods` (1778), by induction on `(3 - j) * 2^step - k`.
- `prod_mul` (`ProdMul.lean`) runs the inlined `E` product, 1013 to 1777, with the executor. Its result is `Model.eMul a b`, and it writes only the spills. B15 to B18 are stretches inside it.
- `prod_step` and `prod_next` (988 to 1012, the next child) are proved with a local state `PNext j` at 988, since `Cut.lean` has no cut there.
- `pcore_keep` (`ProdKeep.lean`) keeps `Prod`'s core across the loop's write set `PW`.
- The exit to 986 (a child with no scalars) is dead.

**Claims.** No callee, allocation, stop or growth: the live set and `layerSpent L plen 7` are unchanged. No environment fact beyond `GkrConsts` and `ProdMasks`.

**Evidence.** `lake build …VerifyBusBalance.ProdLoop`: rc 0, rebuilt by the lead. `prod_mul` and `prod_loop` carry axiom guards.

## Review round 5 of `verify_bus_balance`'s statements (`review-wb2-vbb.md`)

### R5-1, R5-2: the layouts and the records iterator's end

**What.** `layouts : LayoutsAt l (spOf R0) m bL` in `Mem`, `Fin`, `Cl`, `Bs`, `Bp`, `Chkd`, `SOut`, `OkOut`; `iter_end : m.getMem (spOf R0 + 0x3c8#64) = 3#64` in `SOut`; the twins check both (`layouts_fields`' verdict is no longer dropped). **Claims.** Every cut from which a path reaches `dropGlueBusLayout` (3484 to 3490) or an `Err` exit states the layouts; `SOut` gives `DropSidesC`'s `Pre` its empty case. **Evidence.** `Cut` builds with rc 0. Mutations: `cut-layouts` fails the layouts at every cut that states them (`run_fuzz_b2_cuts_mutation_cut-layouts.log`, 742 failures), `cut-iter` fails `SOut: iter_end` (`run_fuzz_b2_cuts_mutation_cut-iter.log`).

### R5-3 and the re-check's findings: the liveness check

**What.** At the re-check's request, B's own `vbb_liveness.py` is retired. The check now runs L's consolidated `liveness.py` (at `2b1e526d1e`, which takes B's four requests: `structure` cuts, lowercase definitions, per-site arguments, `--span`, `--span-index`, `--ret`) in `--cuts` mode, with B's tables as options (`contract-fuzz/vbb_liveness.args`), a dead-on-purpose table with a reason per entry (`vbb_liveness.dead`) and the 51 cut labels (`vbb_liveness.cuts`). This checks the Lean text, not the twins: a live word must be mentioned by the cut's structure through the definitions it names. The re-check's MAJOR (the side records read through `sp + 0x3d0 + 80 side`) is now counted with `--index 0x3d0:0xf0`. Its minors: `bus_layout`'s argument is 24 bytes (1); the raise-only pins (2) and the `empty-ptr` rule (3) were rules of the retired tool, and the map now says the dangling pointers at `Smp` 269 and `ErrL` 2461 were checked by reading the Lean, while the new patches `trunc-gkr-children-l1`, `trunc-gkr-children-2-l1` reach `ErrL` 2482 and 2603 with the point nonempty; `MlCall`'s `x11`, `x13` are "unpinned on purpose" (4); the narrower rows are options in the args file and are described in the map (5); `fuzz_b2_cuts.py` prints every distinct failure reason per cut (6), so the `cut-layouts` log shows `<Cut>: layouts` at all 30 cuts that state them; `AsForm.pre`'s `own` has its note in the map (7).

**Claims.** At all 51 cuts every live register and slot is mentioned by the cut or is in the dead table with its reason. The dead table holds: the return address; the `Err` payload words; the auxiliary call-site cuts' words other than their arguments (no part reads them from such a cut); the side records at the six side-loop cuts, which `RecordsAt` states for the sides to come through a `let`-bound address the tool does not resolve (the re-check confirmed them by hand) and which are dead for earlier sides. Not mechanized: failure paths of fallible callees (their result slots are treated as written; B's earlier tool followed each and found no unstated word read outside the `Err` payload, at this template).

**Evidence.** `run_liveness_vbb.log`: `gaps: 0`, rc 0 (command in its header). `fuzz_b2_cuts.py` on `fibonacci-rate4`: 28 patches, 0 failures (`run_fuzz_b2_cuts_fibonacci.log`). `--mutate cut-layouts` over four patches: 927 failures, reasons `<Cut>: layouts` only, at every cut that states the layouts (`run_fuzz_b2_cuts_mutation_cut-layouts.log`). `cut-iter`: `SOut: iter_end`. Capture 9901: 72 runs, 24 calls, 0 failures, 0 cut failures.
