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

### No part proves itself (`goal-taut-probe.sh`, coordinator's check)

`campaign/scripts/goal-taut-probe.sh` checks, for each probed statement, whether `intros` and then one of its own hypotheses closes it, the hypothesis applied with its premises closed by other hypotheses, every unification at reducible transparency. Such a part proves nothing: its continuation is its own conclusion. The script is W's (`97098cc89a`) with two changes:

- `THEOREMS=1` probes every theorem the given modules declare, as stated. W's version probes `def <Name>Goal : Prop` only, but `verify_bus_balance`'s and `table_sumcheck`'s parts are inline theorems whose exits are continuation hypotheses.
- `oneStep` opens each hypothesis both unreduced and reduced. W's opened it reduced only, which unfolds a `Run` conclusion that the unreduced target then no longer matches. That made the GluedEval shape pass.

Controls, from a scratch file (`#taut_probe_thm`):

- `(h : P 3) (hk : ∀ n, P n → Q) : Q` is flagged.
- A vbb-shaped part `(h : Ys ..) (hk : ∀ .., Ys .. → Run .. 3686 ..) : Run .. 3686 ..` is flagged. W's `oneStep` passes it.
- The real `b20` and `b20u` are not flagged.

Results at `547a7982cf`: no hits in either set.

- Every module under `Bus/VerifyBusBalance/` except `Cut` and `Defs`: 24 modules, 777 theorems.
- `table_sumcheck`'s: 84 modules, 503 theorems.

### Cut amendment: `OkOut`'s claims capacity and `¬ Fail`

`VerifyBusBalancePost`'s `Ok` arm asks for two facts that no `Ok` cut carried, so B38 and B39 could not give it: the result's claims capacity (`m'.getMem (regs .x10 + BusResult.claims + Vec.cap) = 4#64`) and `¬ VerifyBusBalanceFail l bc t`. `OkOut` stated only `BusResultAtH`, whose `ColumnClaimsAtH` leaves the capacity free. `Fail` has Rust-only disjuncts that the Model's success does not exclude: the point's two slices, `memory.length < 2`, `Bytecode::evaluate`'s panic and `sideFail` per side. The parts check each on their non-panic path, but no `Ok` cut carried the result forward. Approved by the coordinator, in the per-cut prefix form.

**The lemma** (`Bus/VerifyBusBalance/FailSplit.lean`, new). Its definitions and statements are over the Model's values only: `Model`, `Defs.lean`'s `sideFail` and `VerifyBusBalanceFail`, and `Cut.lean`'s Model stages (`chkdRun`, `Bcv`, `sidesTo`, `sideArgs`). None names a machine state, a register, memory, a `Hole` or a cut predicate. To move it to `Spec`, those four stages move with it.

- `EarlyFail l bc pt mem slot checked := pt.length < l.logMemory ∨ pt.length < l.logBytecode ∨ mem.length < 2 ∨ (checked = true ∧ EvaluateFail bc (pt.take l.logBytecode ++ slot))`.
- `SideHeadFail point sl fps beta`: `sideFail`'s first three disjuncts (a selector's `eq_eval`, `known`'s `dot`).
- `BlockFail tables point forms side sw beta b`: `sideFail`'s per-block disjunction, in the code's order (2937, 2944, 2996, 3018, 3021, then `Form::evaluate`).
- `sideFail_iff : sideFail tables point tv forms side blocks sl fps sw beta ↔ SideHeadFail point sl fps beta ∨ (∃ b ∈ blocks.take sl.tables.length, BlockFail tables point forms side sw beta b) ∨ tv.length ≤ side`.
- `SideFailAt l pt tv w b fp0 fp1 k := ∃ fs ts, sidesTo l pt tv w b fp0 fp1 k = some (fs, ts) ∧ sideFail l.tables pt tv fs k (sideArgs l w b fp0 fp1 k).1 .. (sideArgs ..).2.2.2.2`.
- `vbbFail_split (hc : (chkdRun l bc).run t = some (V, tb)) (h0 : V.fp0 l = some fp0) (h1 : V.fp1 l = some fp1) : VerifyBusBalanceFail l bc t ↔ EarlyFail l bc V.mid.pt V.mid.mem V.slot tb.checked ∨ ∃ k ∈ List.range 3, SideFailAt l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 k`.
- `not_vbbFail`: the `→` direction negated, `OkOut.no_fail` from `SOut`'s `model`, `early` and `sides_ok`.

The proof needs no new Model fact. After `memRun`, `vbb_tail` (`TailModel.lean`) and its new converse `vbb_of_tail` make `Fail` the same as `vbbTail`. Every transcript disjunct of `vbbTail` is false because no ground challenge waits from `memRun` on (`mem_ground0`, `nextScalar_ground0`, `nextScalars_ground0`, `sumcheck_ground0`, and the `not_*Fail` lemmas of `Shared/Lemmas/TranscriptFail.lean`). Where checked, the bytecode checks' success gives `dot = some d` and `claim = d * bv` (`chk_dot`), so the `EvaluateFail` branch is `checked ∧ EvaluateFail`. `chkd_dec` takes `chkdRun` apart, and `sides_iff` matches `Fail`'s nested sides with `sidesTo`.

**The amended cuts and their new fields** (each its own field, appended after `model`; no other field changed). The cut fields state the lemma's pieces in the form the definitions unfold to (`Cut.lean` cannot import `FailSplit.lean`, which imports it). A scratch check confirmed this by definitional equality: `not_vbbFail h.model.1 h.model.2.1 h.model.2.2.1 h.early h.sides_ok` closes `¬ VerifyBusBalanceFail` from an `SOut`, `h.blocks_ok` is `BInv`'s `∀ b' ∈ take j, ¬ BlockFail ..`, and `Chkd`'s four fields give `¬ EarlyFail`.

| cut | new fields |
| --- | --- |
| `Fin` (2208) | `pt_mem : ¬ M.pt.length < l.logMemory`, `pt_bc : ¬ M.pt.length < l.logBytecode` |
| `Cl` (2293) | `pt_mem`, `pt_bc`, `mem_len : ¬ M.mem.length < 2` |
| `Bs` (2403), `Bp` (2415) | `pt_mem`, `pt_bc`, `mem_len` (over `V.mid`) |
| `Chkd` (2668) | those three and `eval : ¬ (tb.checked = true ∧ EvaluateFail bc (V.bpoint l))` |
| `SInv` (2797) | `early` (`¬ EarlyFail` unfolded), `sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts', sidesTo .. s = some (f, ts') ∧ sideFail .. f s (sideArgs .. s)..` |
| `BInv` (2930) | `early`, `sides_ok`, `blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (BlockFail l.tables V.mid.pt fs k sw sb b' unfolded)`, `fs` the side's forms at its start (as `sideFail` reads them), `sw`, `sb` the side's weights and `beta` |
| `AsForm` (3014) | `early`, `sides_ok`, `blocks_ok` (take `j`), and block `b`'s first three checks: `blk_owner : ¬ fs.length ≤ b.owner`, `blk_side : ¬ (fs.getD b.owner []).length ≤ k`, `blk_coords : ¬ sw.length < b.coordinates.length` |
| `Pw` (3156), `EvCall` (3253) | as `AsForm`, and `blk_table : ¬ l.tables.length ≤ b.owner`, `blk_rows : ¬ V.mid.pt.length < b.logRows` |
| `BOut` (3313) | `early`, `sides_ok`, `blocks_ok` (take `min |S.tsel| |sideBlocks l k|`, the loop's `n`) |
| `SOut` (3395) | `early`, `sides_ok` (range `3`) |
| `OkOut` (3448) | `claims_cap : m.getMem (R0 .x10 + BusResult.claims + Vec.cap) = 4#64`, `no_fail : ¬ VerifyBusBalanceFail l bc t` |

`Mem` is not amended: no early check runs before 2121, so B23 (`gkr_mem`, `GkrOut.lean`) and `GkrLoop.lean` are untouched. At that round no committed part produced an amended cut; the parts proved since (B24 to B32, B35, B37a) produce them. `SOutOk.lean`'s `sout_so1` consumes `SOut` and builds `So1` (3401) without the new fields. `So1` also lacked `model`, which `OkOut` needs: `So1` was amended with `model` only, and `sOutOk` takes `¬ Fail` from `not_vbbFail` (FailSplit).

**The hand-overs into each amended cut**, and the fact that gives each new field there:

| into | from | the new fields from |
| --- | --- | --- |
| `Fin` | `Mem`, B24 | `pt_mem`, `pt_bc`: the tests at 2123 (to the stub 3538) and 2128 (to 3544), not taken on the path to 2208 |
| `Cl` | `Fin`, B25 (with the growth at 2474 and its return to 2246) | `pt_mem`, `pt_bc`: `Fin`'s; `mem_len`: `TryMapPost`'s `(regs .x12).toNat < mem.length` at `TryMapCall`, where `x12 = 1` (`cols`) |
| `Bs` | `Cl`, B26 | `Cl`'s three |
| `Bp` | `Bs`, B27 | `Bs`'s three |
| `Chkd` | `Bp`, B28 | `Bp`'s three; `eval`: where checked, `EvaluatePost`'s `¬ EvaluateFail bc pt` at `EvalCall` (2452, `pt = V.bpoint l`); where unchecked (the byte `TranscriptAtH` exposes is `0`), `tb.checked = false` |
| `SInv 0` | `Chkd`, B31 | `early`: `Chkd`'s four, by propositional logic; `sides_ok`: `List.range 0 = []` |
| `BInv 0` | `SInv k` with `n > 0`, B32 and B33 (2870 to 2885) | `early`, `sides_ok`: `SInv`'s; `blocks_ok`: `take 0 = []` |
| `AsForm` | `BInv j`, B33 | `early`, `sides_ok`, `blocks_ok`: `BInv`'s; `blk_owner`: 2937 (owner against `sp + 0x160 = |tables|`, `LoopAt.words`, and `|fs| = |tables|`, which `forms0` has and `List.modify` keeps); `blk_side`: 2944 (`x24 = k` against the row's length, `3`); `blk_coords`: the coordinate loop's test at 2996 on every slot (`x19`, `|sw| + 1` at `sp + 0x110` less the slots done, is never `0`) |
| `Pw` | `AsForm`, B34 | `AsForm`'s six; `blk_table`: 3018 (owner `x13` against `|tables|`); `blk_rows`: 3021 (`|point|` against `log_rows`) |
| `EvCall` | `Pw`, B35 | `Pw`'s eight |
| `BInv (j + 1)` | `EvCall`, B36 (through 2886 to 2929) | `early`, `sides_ok`: `EvCall`'s; `blocks_ok`: `take (j + 1) = take j ++ [b]` (`List.take_succ`, `EvCall.block`), block `b`'s five checks from `EvCall`'s `blk_*`, `¬ FormFail` from `FormEvalPost` |
| `BOut` | `EvCall` at `j + 1 = n`, B36 (2929 to 3313) | as `BInv (j + 1)` |
| `SInv (k + 1)` | `BOut k`, B37 (3376, 3386 to 2794) | `early`: `BOut`'s; `sides_ok`: `List.range (k + 1) = List.range k ++ [k]` and side `k` by `sideFail_iff`: `sidesTo k = some (fs, ts)` (`BOut.model`), the head from `sideVals .. = some S` (`BOut.model`), the blocks from `BOut.blocks_ok` (`n = min |S.tsel| |sideBlocks l k|`, `|S.tsel| = |L.tables|` by `mapM`, `sideBlocks l k = (sideArgs ..).1`), `tree_values[side]` from 3340 (`sp + 0xf0 = 3`, `Rest.values_len`, and `k < 3`) |
| `SInv (k + 1)` | `SInv k` with `n = 0`, B32's exit 3320 into B37 | as above, the blocks vacuous (`take 0`) |
| `SOut` | `BOut 2` or `SInv 2` with `n = 0`, B37 | as `SInv (k + 1)` at `k = 2` |
| `OkOut` | `SOut`, B38 (through `So1`, 3401) | `claims_cap`: `SOut`'s `Rest.claims` (`ClaimsAt`: the word at `sp + 0x308` is `4`) and the 120-byte copy of the result into `res` (`BusResult.claims = 0`, `Vec.cap = 0`); `no_fail`: `not_vbbFail` with `SOut.model` (`chkdRun`, `fp0`, `fp1`), `SOut.early`, `SOut.sides_ok` |

**The capacity trace.** The capacity `4` enters at the first `push`'s growth, and every cut from there to `SOut` states it:

- 2232, `Vec::from([_; 2])`: `ClaimsFromPost` pins the capacity to `2` (and the length to `2`).
- 2241, the first `push`: length `2` equals capacity `2`, so the path goes to the growth at 2474 (the edge 2245 to 2246, no growth, is excluded by the capacity `2`). `GrowOneSpecT` gives `max (2 * 2) 4 = 4`, back to 2246.
- 2273, the second `push`: length `3` is below the capacity, at least `4` after the growth, so the growth at 2479 is excluded (the edge 2274 to 2477). The capacity stays `4`.
- The cuts from `Cl` (2293) to `SOut` (3395) each state `m.getMem (spOf R0 + 0x308#64) = 4#64`: `Cl`, `Bs`, `Bp`, `Chkd` in `claims : ClaimsAt ..`, and `SInv`, `BInv`, `AsForm`, `Pw`, `EvCall`, `BOut`, `SOut` in `rest : Rest ..` (`Rest.claims`). No new field was needed before `OkOut`.

**Twins and mutations** (`contracts/bus_b2_cuts.py`, beside each new field, in the same order): `early_fields`, `side_nf` (`early`, `sides_ok`, `blocks_ok`, `blk_*`), `ok_fail_fields` (`claims_cap`, `no_fail`), from `blk_fields`, `block_fail`, `side_fail` and `eval_fail` (`evaluate_ref`'s `'panic'` at `bytecode_point` where the transcript is checked). The `AsForm` twin now builds the block's form as `blockFormRust` does (`VM.block_form`, `getD` past the weights) instead of reading the port's record, which the port leaves unset after a Rust-only panic.

**Runs** (in `campaign/faithful/contract-fuzz`):

- `run_capture_b2_cuts_mutation_cut-claimscap.log`: `capture.py --contracts vbb --cut vbb-ok-out --mutate cut-claimscap` on fibonacci, the twin expecting capacity `3`. Caught: `OkOut: claims_cap`, 1 cut failure, rc 1.
- `run_fuzz_b2_cuts_mutation_skip-sw.log`: the no-fail mutation. `fuzz_b2_cuts.py --mutate skip-sw` on fibonacci with the patch `count-coords` (a block with more coordinates than the side has weights). The hook at 2996 sets `x19` to `1` where it is `0`, so the code reads past the weights where Rust panics at `side_weights[slot]`, the simplest faithful way to skip that one check. Caught: the next block cut's twin, `AsForm`, flags `blk_coords`, and the contract reports a return where the Model panics. The cuts after it fail in cascade (228 failures), rc 1.
- `run_capture_b2_cuts_9921.log`: the full cut fuzz, every `vbb-*` cut, `--flips 1`, seed 9921, the 36 fixtures: 72 runs, 24 calls checked, 0 failures, 0 cut failures, rc 0.
- `run_fuzz_b2_cuts_fibonacci.log`: 28 patches, 0 failures, rc 0.
- `run_liveness_vbb.log`: gaps 0.

The build of every committed module under `Bus/VerifyBusBalance/` and `FailSplit` through lean-slot gives rc 0, and `vbbFail_split`'s axioms are `[propext, Classical.choice, Quot.sound]`. `THEOREMS=1 goal-taut-probe.sh` on `Cut.lean` and `FailSplit.lean`: `goals: 2, ok: 670, tautologies: 0, inconclusive: 0`.

**Review and freeze.** A fresh statement review, which read only the diff and saw the defence last (`review-wb2-okout.md`), said merge with no blocking findings:

- It checked each new field's derivability edge by edge.
- It found the loop indices exact: `SInv`'s `k` is `x24` at 2797, and `BInv`'s `j` is `x23` at 2930, both on first entry and on the back-edges.
- It type-checked `no_fail` from `SOut` by `not_vbbFail h.model.1 h.model.2.1 h.model.2.2.1 h.early h.sides_ok`.

Its non-blocking findings:

- N1 and N2 go to B38 and to the part that takes over at 3320:
  - `So1` gains `no_fail`, derived in `sout_so1`.
  - The skip edge 2869 to 3320 carries `early`, `sides_ok` and `n = 0`.
- N3 goes to B33: `blocksTo` keeps the forms' shape.
- N4 is answered by two twin mutations that reach the new fields on their own:
  - `cut-nofail` (the twin takes `memory` shorter than two) flags `mem_len` at `Cl` to `Chkd`, `early` at every side and block cut, and `no_fail` at `OkOut`.
  - `cut-sidesok` (every block with more coordinates than side weights) flags `blk_coords`, `blocks_ok` after the first block, `sides_ok` after the first side, and `no_fail`.
  - Logs: `run_capture_b2_cuts_mutation_cut-nofail{,_loop}.log` and `run_capture_b2_cuts_mutation_cut-sidesok{,_loop}.log`.
- N5 fixes the docstring. N6 makes `then_iff` private.

The cuts are frozen from this commit.

- The goal-taut probe (`THEOREMS=1`), over the 11 vbb modules changed since `8aa60f3a6f` plus `Gkr0`, gives 285 ok and 0 tautologies.
- It first failed to import: `SideKeep` and `Samples` both declared `esAt_keep`, which would also have broken the final composition. `SideKeep`'s is now `esAt_keep'`.
- A scratch file importing every committed module under `Bus/VerifyBusBalance/` elaborates.
- All committed modules rebuild with rc 0.

### The selector capacities in `LoopAt`

**What.** `LoopAt` (carried by `BInv`, `AsForm`, `Pw`, `EvCall`, `BOut`) gains `fsel_cap : S.fsel.length ≤ (m.getMem (spOf R0 + 0x4d8#64)).toNat` and `tsel_cap : S.tsel.length ≤ (m.getMem (spOf R0 + 0x4f0#64)).toNat`.

**Why.** B37's call at 3339 hands `E::sum` the chain of both selectors' `IntoIter`s, built at 3319 to 3336: `buf = ptr` from `sp + 0xf8` (`sp + 0x178`), `cap` from `sp + 0x4d8` (`sp + 0x4f0`), `end = ptr + 16 len` from `sp + 0xe8` (`sp + 0xc8`). `ESumChainPre` asks `IntoIterEAtH`, which needs `ptr + 16 |es| ≤ buf + 16 cap`, so `|es| ≤ cap`. `LoopAt` gave the lengths and elements (`EsAt`) and `loopOwn` the buffers (`eBuf ptr cap`), but nothing bounds the length by the capacity word. This is the capacity class again (`point_cap`, `claims_cap`).

**The weakest form.** The inequality is what `IntoIterEAtH` reads. The rest of its conjuncts follow from what the cuts already carry: `BufH buf (16 cap)` is `eBuf`'s block in `loopOwn` (none where `cap = 0`); `buf + 16 cap < 2^64`, `buf ≠ 0` and `ptr % 8 = 0` where an element is left, from the block's place in the heap (`allocAt_block`, as `OptIntoIterEAtH.of_eVecAtH` uses it), and where `cap = 0` the inequality makes both lists empty. The equality `cap = |sel|` holds too but is not stated.

**Derivability.** B32 establishes `LoopAt` (into `BInv 0`, 2870 to 2885) after the two calls `from_iter` at 2829 (out pointer `sp + 0x4d8`) and 2840 (`sp + 0x4f0`). Each `SelectorsPost` gives `pls.mapM (·.eqAbove pt) = some vs`, `EVecAtH m' (regs .x10) (vs.map Model.limbs) bs` and `m'.getMem (regs .x10 + Vec.cap) = ofNat |pls|` (`Vec.cap = 0`). The `EVecAtH` alone gives the field: `VecAtH` states the capacity word at `regs .x10 + Vec.cap` and `|vs| ≤ cap`, and `S.fsel`, `S.tsel` are those `vs` (`sideVals`); with the pin, `cap = |pls| = |vs|`, the bound is an equality, which the field does not ask. The window from 2840 to 3339 is one side's iteration: the listing has no store to `sp + 0x4d8` or `sp + 0x4f0` (their only accesses are the out pointers at 2826, 2837 and the loads at 3321, 3324), and every callee in between writes its own stack below `sp` and the heap (`Fr`, `HeapAt`). Each part from B33 to B36 keeps the field by the frame, as it keeps `LoopAt`'s other words. B32's skip edge 2869 to 3320 (`n = 0`) has no `LoopAt`: whatever carries that path to 3339 takes the bound from the same two `SelectorsPost`s.

**The sweep** of every callee `Pre` in B24 to B42 that takes an `IntoIter`, a `Vec` or a slice with a capacity or bound condition found this the only gap:

- the forms (`FormsAt`) are `VecAtH`s, which carry `len ≤ cap`;
- the totals' capacity is pinned by `TotalsAt` (`sp + 0x390`);
- the claims' capacity by `ClaimsAt` and `Rest.claims`, and `OkOut.claims_cap`;
- the shifted fingerprints (`sp + 0xd0`, capacity `sp + 0x508`) are made in B32 and freed at 3371 in B37, carried across the loop by `loopOwn`'s `eBuf (sp + 0xd0) (sp + 0x508)`;
- the inlined frees of `Vec<E>`s (3375 to 3382, the records' buffers) read the capacity words that `loopOwn` and `RecordsAt` name, consistent by construction.

**Twins and mutation.** `contracts/bus_b2_cuts.py`'s `loop_fields` checks `fsel_cap` and `tsel_cap` after `tsel`, in the structure's order. `cut-selcap` asks one more than the length.

**Runs** (in `campaign/faithful/contract-fuzz`):

- `run_fuzz_b2_cuts_mutation_cut-selcap.log`: `fuzz_b2_cuts.py --mutate cut-selcap` over the four patches `none`, `trunc-gkr-children`, `trunc-gkr-children-l1`, `trunc-bytecode_value`: 591 failures, rc 1, the reasons `fsel_cap,tsel_cap` only, at all five cuts that carry `LoopAt` (`BInv`, `AsForm`, `Pw`, `EvCall`, `BOut`).
- `run_fuzz_b2_cuts_fibonacci.log`: 28 patches, 0 failures, rc 0.
- `run_capture_b2_cuts_9931.log`: `capture_b2_cuts.py --contracts vbb --cut vbb-all --flips 1 --seed 9931` on the 36 fixtures (the log's header shows `vbb-all` expanded to the cut list, under `capture.py`'s name): 72 runs, 24 calls, 0 failures, 0 cut failures, rc 0; `BInv` held 147 times, `BOut` 3. (The loop cuts need `vbb-all`: their twins take the side and block from the cuts before them, so a run over the loop cuts alone reports them reached outside a block.)
- `run_liveness_vbb.log`: gaps 0, rc 0.
- `Cut` builds with rc 0. No committed proof constructs or destructs `LoopAt`.

**Review** (`review-wb2-selcap.md`, a fresh reviewer, the diff only, the defence read last): merge, no blocking findings. Derivability from `SelectorsPost`, the absence of writes from 2840 to 3339, the weakest form and the sweep were each confirmed. Non-blocking: N1 and N2 corrected above. N3: no fixture or patch took B32's skip edge 2869 to 3320 (every side entered the block loop). Closed, as the coordinator asked under WFcommon's rule for unreached paths: three constructed patches `no-blocks-push`, `no-blocks-pull`, `no-blocks-count` (`fuzz_b2_cuts.py`) give side `k` no blocks (its `Vec`'s length `0`, the transcript unchecked so the changed bus layout's checks pass), so `n = 0` and the code takes the skip edge. A new twin `vbb-skip` at 3320 (`cut_skip`, checked where the Model's `n` is `0`, which only the skip edge reaches) checks what that path takes there: the frame, `Sd`, `side`, `n = 0` in `x22`, both selectors' `Vec`s holding the Model's within their capacities, `Rest`, the forms and totals as at `SInv k`, `early`, `sides_ok`. It held on all three (each Model Ok (no fail), the run to the `Ok` return). The patches clear the transcript's `checked` byte at the call's entry, so the machine and the Model both run unchecked; each Model outcome is Ok, matching the machine's `Ok` return and `VerifyBusBalanceC`'s post, which held; the `vbb-skip` twin checks only the conjuncts at 3320 against that Model. (In the logs, `Model [None]` is the Model's failure field: Model Ok (no fail).) `cut-skip` (expecting `n = 1`) fails `Skip: n` on all three (`run_fuzz_b2_cuts_mutation_cut-skip.log`, rc 1). `run_fuzz_b2_cuts_fibonacci.log` now has 31 patches, 0 failures. N4: capacity equals length on every run, so `cut-selcap` shows the fields are checked but cannot tell `≤` from `=`.

### The children's capacity in `ErrL` (same round)

**What.** `ErrL` gains `kids : (lbl = 2482 → (regs .x18).toNat + 1 ≤ (regs .x11).toNat) ∧ (lbl = 2461 → (regs .x22).toNat ≤ (m.getMem (spOf R0 + 0x70#64)).toNat)`.

**Why.** `layerErrRest` frees `childBufs M p n` with `p = m(sp + 0x148)`, `n = x18 + 1` at 2482 and `n = x22` at 2461, and the free loops at 2492 to 2506 and 2573 to 2587 load each record's capacity and pointer at `p + 24 k - 8 + 8`, `k < n`. Each load must be in the window. Without `n ≤ cap`, a capacity `0` leaves `vBuf Vec = []` and `p` unpinned (the dangling `8`), with every record word `0` so `childBufs = []` and `HeapAt` holds; the load at `8 + 24 k` then leaves the window and no proof exists. With the bound the records lie in the children's block, whose `AllocAt` gives the window and the alignment. The B24 to B30 worker found it at `e2461`, `e2482`.

**The producers**, each derived, no new premise on a cut:

| producer | label | the bound from |
| --- | --- | --- |
| `Vx.errp_mk` (`Pulls.lean`) | 2482 | `x11 = 4` (`r11`), `x18 = |chs| - 1` (`ChL.held`), `|chs| < 3` (`ChL.len`) |
| `Vx.errl_m` (`Back.lean`) | 2461 | `x22 = m(sp + 0xc8) = 3` and `3 ≤ cap` at `sp + 0x70`, both `Prods.children` (`ChildrenAt`), across `poly_eval`'s frame (`kf1 0x70`) |
| `Vx.errl_y` (`Back.lean`) | 2461 | a hypothesis `3 ≤ cap` of this proof-internal lemma, which its one caller `errl_m` discharges as above |
| `Vx.err_mk` (`ScCall.lean`), the 2603 producer (`Children.lean`) | 2355, 2603 | vacuous (`absurd`) |

**The widened sweep.** Every load and store after 2121, and in the Err ladders (2355 to 2662, 3492 to 3600), whose address is not on the frame or the allocator's static, was checked for a window or alignment that depends on a length-to-capacity or index-to-length relation (102 accesses; the loops' back-edges 2492, 2573, 2995, 3034, 3285, 3350):

- 2139 to 2205, 2252 to 2317, 2351 to 2359: fixed offsets into the memory `Vec`, the claims' buffer (capacity `4` by the trace above) and the result;
- 2444 to 2531 outside the loops, 2742, 2782, 3244, 3509, 3510: fixed offsets into the allocator's static, the transcript, the layout, the result;
- 2492, 2573: the children's records, the gap above;
- 2803 to 2831: side `k`'s records and layout at fixed offsets, `k < 3`;
- 2935 to 2987: block `j`'s fields, `j < n ≤ |blocks|` (`BInv.n`); the forms' row at `owner`, checked at 2937 against `|tables| = |fs|` (`FormsAt`); the row's entry `k`, checked at 2944 against `3`;
- 2967 to 2973: a block just allocated;
- 2997, 2998: the weights at `slot`, bounded by the countdown from `sw_end = |sw| + 1` (`LoopAt.sw_end`) and the check at 2996;
- 3034, 3035: the point's first `log_rows` entries, `log_rows ≤ |point|` by the check at 3021 (`blk_rows`);
- 3287, 3289: the block's form's terms below its length, each term's buffer (`FormAtH` at `sp + 0x520`);
- 3347, 3348: `tree_values[k]` in the three-entry buffer at `sp + 0x140`, `k` checked at 3341 against `sp + 0xf0 = 3` (`Rest.values_len`);
- 3362, 3363: the totals' push at index `len`, below the capacity by the check at 3349 or the growth, `len ≤ cap` from `TotalsAt`'s `EVecAtH`.

No other gap. The inlined frees (`deallocate` with a size from a capacity word) free blocks the cut's own list names with the same words.

**Twins and mutation.** `cut_err_l` checks `kids` after the heap, in the structure's order; `cut-kids` takes the count to be the capacity plus one.

**Runs** (in `campaign/faithful/contract-fuzz`)

- `run_fuzz_b2_cuts_mutation_cut-kids.log`: `fuzz_b2_cuts.py --mutate cut-kids` over the 28 patches: 4 failures, rc 1, the reason `ErrL: kids` only, at 2461 (`ground-small`, `small`) and 2482 (`trunc-gkr-children-2`, `trunc-gkr-children-2-l1`).
- `run_fuzz_b2_cuts_fibonacci.log`: 28 patches, 0 failures, rc 0 (31 with N3's patches, 0 failures).
- `run_capture_b2_cuts_9941.log`: `capture_b2_cuts.py --contracts vbb --cut vbb-all --flips 1 --seed 9941`, the 36 fixtures: 72 runs, 0 failures, 0 cut failures, rc 0 (`ErrL` 2461 and 2603 reached; 2482 only by the patches).
- `run_liveness_vbb.log`: gaps 0, rc 0.
- The 45 committed modules under `Bus/VerifyBusBalance/` rebuild with rc 0, `ErrTail` included.

**Round review** (`review-wb2-kids.md`, a fresh reviewer, the diff of 0b3278cfa8, 1d0e3df8b1, 7356e2c3a3, the defence read last): merge, no blocking findings. It confirmed the five producers (no other `ErrL` producer; only 1797, 1798 enter 2461 and only 922 enters 2482), the loops' sufficiency from `kids` (`Canon.block` gives alignment, containment and no wrap; both edges 2461 to 2565 keep `x22` and `sp + 0x70`), the weakest form, and the sweep (it found the `tsel[j]` load at 2949 covered by `BInv.n` with `tsel_cap`, and the `multilinear_eval` `Err` exits 2540, 2551, which would run the children's loop under no `ErrL`, dead by `Vals.lean`). Its non-blocking findings:

- N1: the first `vbb-skip` twin checked the selectors' `Vec` headers, not what 3319 to 3336 read (`x11`, the copies at `sp + 0xe8`, `sp + 0xf8`, `sp + 0x178`), and lacked `known`, `sp + 0x170`, record `k`'s buffer, the records from `k + 1`, the heap and the transcript. Fixed: `cut_skip` now states `BOut`'s fields but the total and the slots the block loop writes after 2869 (each of `known`, `sp + 0x170`, `sp + 0xd8`, `sp + 0xe0`, `sp + 0xd0` is stored in B32 before 2869), the tsel length from `x11`, each selector within its capacity, the heap at `loop_own` and the transcript.
- N2: the gate's pass-through on `BOut`'s fall-through counted as held. `fuzz_b2_cuts.py` now prints the real skip-edge checks per patch (`SKIP_HITS`).
- N3: `cut-skip` mutated only `n`. `cut-skipcap` now asks one more than each selector's length within its capacity at 3320.
- N4: `run_liveness_vbb.log` was rerun for 1d0e3df8b1 and gave identical output (`gaps: 0`), so the file did not change. 2482's `kids` has fuzz evidence from `trunc-gkr-children-2` and `-2-l1` only; no fixture reaches it.
- N5: `ErrL`'s docstring now says the count of child records the loops read is at most the capacity.

Runs after the fixes: `vbb-skip` held on the skip edge once on each of the three `no-blocks-*` patches and nowhere else (the full run, 31 patches, 0 failures, rc 0); `cut-skip` fails `Skip: n` and `cut-skipcap` fails `Skip: fsel_cap,tsel_cap` on all three (rc 1 each). `Cut` rebuilds with rc 0 after N5.

### The weights' location in `RecordAt` and `LoopAt` (a further round)

**What.** `RecordAt` gains `wloc : (k < 2 → m.getMem (r + 48#64) = m.getMem (spOf R0 + 0x2c8#64)) ∧ (k = 2 → ∀ M, env.Static M → EsAt M (m.getMem (r + 48#64)) sw)`; `LoopAt` gains `sw_loc`, the same for `m.getMem (spOf R0 + 0x118#64) - 8#64`, placed before `sw` (a field named `sw` shadows the parameter after it). Both now take `env`.

**Why.** `RecordAt`'s `EsAt m (m.getMem (r + 48)) sw` and `LoopAt.sw`'s `EsAt m (m.getMem (sp + 0x118) - 8) sw` said nothing of where the weights lie, so no callee frame (`MayWriteH`, `HeapW`, which may write heap words outside the live blocks) and no store could be shown to keep them, though they hold. The B32 worker found it and isolated it as an explicit premise `WtsKept` on `Vx.b32`; B33 to B37 (`add_scaled`, `evaluate`, `E::sum`, the frees at 3371 and 3382) were blocked. The code: records `0` and `1` store `m(sp + 0x2c8)`, the weights' buffer `WeightsAt` owns through `wb` (2748 on, at `sp + 0x400`, `sp + 0x450`); record `2` stores the static `d_c16_4cbbd8ca`, the count side's `[1]`.

**The preservation sweep** (the coordinator's condition 1): every content fact in the cuts after 955 (each `EsAt`, `EAtH`, `OptEAtH`, `VecAtH`'s contents, every `getMem a = ..` with `a` off the frame) was checked for an address tied to an owned block, the frame or static data:

- the values (987, 1036) and `SlotAt` (1011) lie in `BufLive` blocks; the point, memory, `bytecode_point`, the claims, the forms and the totals are `VecAtH`s, which own their buffers; `FormCapsAt`'s words (through the forms' row pointers) lie in the forms' owned blocks;
- the selectors (`LoopAt.fsel`, `tsel`) lie in `loopOwn`'s `eBuf` at `sp + 0xf8`, `sp + 0x178`, kept inside by `fsel_cap`, `tsel_cap`;
- `OkOut.claims_cap` is in the result's slot, the cut before the epilogue (proved by `OkTail`);
- the call-site cuts' words (`TryMapCall`'s captures at `sp + 0x520`, `AsCoord`, `AsForm`'s capacity words through `x10`, `EvCall.cols`, read from the caller's layout `bl`, the `OptEAtH` at `x15` in `ScCall.pre`, which is static data `d_c96` loaded at 2321, 2324) are consumed by the call itself, so they need no keeping across a callee or a store;
- the records' words at `r` to `r + 72` are frame slots.

The two weights facts were the only unpinned ones. The GKR region before 955 is covered by its proved parts.

**Producers:** `b31_sinv` (records `0`, `1` from the stores at 2748 on, record `2` from `hD` and `env.static_data`), B32 (`LoopAt.sw_loc` from record `k`'s `wloc` and the store at `sp + 0x118`), B37 (the records from `k + 1`, kept). `WtsKept` is removed from `Vx.b32` and derived by `wtsKept_of` from the new fields.

**Twins and mutations:** `wloc_ok` in `records_fields` and `loop_fields` (sides `0`, `1` at `sp + 0x2c8`; side `2` in static data, below the allocator's static). `cut-wloc` (a side `0`/`1` record 16 bytes off) fails `records` at every side cut and `sw_loc` at every loop cut; `cut-wloc2` (side `2`'s weights asked in the heap) fails `records` everywhere and `sw_loc` on the count side's loop cuts (`run_fuzz_b2_cuts_mutation_cut-wloc{,2}.log`, rc 1 each).

**Runs:** `run_fuzz_b2_cuts_fibonacci.log` 31 patches, 0 failures; `run_capture_b2_cuts_9951.log` 72 runs, 0 cut failures; `run_liveness_vbb.log` rerun, `gaps: 0`, identical output; `Cut` builds with rc 0. The repair (`B31Recs`, `BlkBase`, `SideSelR3`, `SideSelR5`): `b31_sinv` proves `wloc` (records `0`, `1` from the stores at `sp + 0x400`, `sp + 0x450`; record `2` from `d1w : ∀ M', env.Static M' → EsAt M' L.d_c16_4cbbd8ca.addr [1]`, from `hD` through `env.static_data`); `recs_keep` carries `wloc` across agreeing memories; `wtsKept_sinv` derives `WtsKept` from `SInv`'s records and `Rest`, so `Vx.kc_mk`, `sum_mk`, `binv_mk`, `b32_exit`, `b32` lose their `WtsKept` premise; `binv_mk` builds `sw_loc` from record `k`'s `wloc` and the store of `x8 + 8` at `sp + 0x118`; `Vx.b32_step` restates `Vx.b32` in `side_step`'s premise shape. `wtsKept_of` moved into `SideSelR5`, leaving `SideWts.lean` an empty module that points to `SideSelR5`. All 86 tracked modules build (rc 0), their joint import type-checks, the probe over the four changed modules gives 87 ok, 0 tautologies.

**Freeze.** That round was meant to be the last; the weights' location (the section above) reopened it. The cuts were frozen from `bc63c94845` until then. The goal-taut probe (`THEOREMS=1`) over `Cut`, `Back`, `Pulls`, `Children`, `ScCall`, `ErrTail` (their joint import included) gives 813 ok, 0 tautologies, 0 inconclusive, rc 0.

**Review and freeze of the weights' location.** `review-wb2-wloc.md`: merge, no blocking finding. It re-derives each producer from the listing (`b31_sinv` from 2758, 2770, 2786; `binv_mk` from 2806 and the only store to `sp + 0x118` at 2878, 2879; B37 keeps records `k + 1` on, since nothing from 3313 to 2797 writes `[sp + 0x3d0, sp + 0x4c0)` or `sp + 0x2c8`), checks sufficiency (`wb` is in no B33 to B37 callee's `own`; every callee's post returns `env.Static`), and repeats the sweep independently with the same result. Non-blocking: N1 (this section's sweep list, corrected above), N2 (`RecordAt`'s and `LoopAt.sw`'s `EsAt` are now derivable from `wloc`, `sw_loc` with `Rest` or `Static`; kept), N3 (`SideWts.lean` stays an empty module, as the coordinator decided), N4 (a docstring wording in `RecordAt`, for the final golf), N5 (`Vx.b32_step`, a wrapper), N6 (the twin's side `2` checks a range, not the `d_c16` address; the fuzz has no symbol table). The cuts are frozen from `c618a9d59c`. The goal-taut probe (`THEOREMS=1`) over `Cut`, `B31Recs`, `BlkBase`, `SideSelR3`, `SideSelR5`: 737 ok, 0 tautologies, 0 inconclusive.

### Side `2`'s weights are readable (`wloc`, `sw_loc`, amendment)

**What.** The `k = 2` conjuncts of `RecordAt.wloc` and `LoopAt.sw_loc` gain `inWindow ptr 16 = true ∧ ptr.toNat % 8 = 0`, before the `Static` clause, with `ptr` the weights' pointer (`m (r + 48)`, `m (sp + 0x118) - 8`). **Why.** The coordinate loop loads `[x10 - 8]` and `[x10]` at 2997, 2998 with `x10 = m (sp + 0x118)`, and each load needs a window and 8-alignment. Sides `0`, `1` have them from the heap block `Rest` owns. Side `2` had only `∀ M, env.Static M → EsAt M ptr sw`: `EnvH.Static` is abstract, `EsAt` a memory fact, `WindowsH.data_ok` constrains only `env.data`'s words and `EnvH.layout` allows the static range in the gap `[0x78000000, 0xa0000000)`. A static range in that gap with `Static M := M a = 1 ∧ M (a + 8) = 0`, `a` outside `env.data`, and `sp + 0x118` holding `a + 8` satisfies `BInv`, yet 2997 reads outside every window, so no `Run` follows from `BInv`. The B33 worker found it. **Weakest form.** The two loads' own requirement, memory-independent except through the pointer word, which the keep lemmas already keep. **Producers.** `b31_sinv` (record `2` is `L.d_c16_4cbbd8ca.addr`; `hD` puts its two words in `env.data`, `V.win.data_ok` gives each an 8-byte window and alignment, and the two windows join); `binv_mk` (the same word, through the store of `x8 + 8` at `sp + 0x118`); the keep lemmas. **Mini-sweep** (the coordinator's condition): every other read of static data in vbb's cuts and parts goes through `env.data` membership with `data_ok`: the masks `d_c8_d07a1b83`, `d_c8_d6dfd6bc` (`GkrLoop`, `Gkr0`, `Products`, `hdat`), `d_c16_4cbbd8ca` (`hD`), the zero block `d_c96_2ea9ab91` (`DataWords` and its end below the stack limit, `hNB`, B26), the allocator's static (`hD : L.d_ALLOCATOR.addr = 0xa0002008`, concrete). `ScCall.pre`'s pointer into static data (`x15`, `d_c96`) does not restate `SumcheckC`'s `InputOk` (its window); no proof uses `ScCall` as a boundary: B26 runs from `Ss` through the call and takes the window from `hD` with `data_ok` (`vbb_nones`), so a proof that starts at `ScCall` would need that window added first. The panic messages (`d_c24_*`, `d_c34_*`) are only passed to panic callees, never loaded. Cut.lean has no other `Static` clause (1212, 1300 only). No other gap. **Twin.** `wloc_ok` checks side `2`'s 16 bytes in a window and 8-aligned; `cut-wloc3` asks them outside every window, `cut-wloc4` misaligned. **Review and freeze.** `review-wb2-wloc3.md`: merge, no blocking finding; it confirms the gap (side `2` reaches 2997, 2998 with `sw = [1]`; a second coordinate panics at 3556 first, so 16 bytes is exactly what is read), the form's weakness (equivalent to each 8-byte load in a window and aligned), every producer and keep lemma, and the sweep. L1 (the `ScCall` sentence, corrected above), L2 (no mutation for the alignment, now `cut-wloc4`, failing `records` and `sw_loc` as `cut-wloc3` does, rc 1), N1 (line numbers, corrected), N2 (`recs_wloc` returns only the `Static` clause; a proof needing the window reads it from `RecordsAt` directly). The cuts are frozen from `ec5f2e2e06`. The probe (`THEOREMS=1`) over `Cut`, `B31Recs`, `SideSelR5`, `BlkKeep`, `BfPad`: 729 ok, 0 tautologies, 0 inconclusive.

### The two call boundaries before their `set x1` (`AsForm` at 3014, `EvCall` at 3253, amendment)

**What.** `AsForm` moves from label 3015 (pc 6030) to 3014 (pc 6028) and `EvCall` from 3254 (pc 6508) to 3253 (pc 6506); no field changes. `BlkLoop`'s premises `b33` to `b36`, `TotalOfParts`' goals `GoalB33` to `GoalB36` and `BfPad`'s `Vx.b35` follow the new pcs. **Why.** The template sets `x1 L.s108.hi` at 3014 and calls `(x1 + L.s108.lo) &&& ~1` after 3015 (`set x1 L.s119.hi` at 3253, the call after 3254). Neither cut states `x1`, so a state with `x1 = 0` satisfies `AsForm` and the indirect call goes `wrong`: `GoalB34` was false and `GoalB36` unprovable. The B34 worker found it (`rv_symTH`: the call's target not shown). **Why this form.** The only instruction between the old and the new label is the `set x1`, which neither structure mentions, so each field holds unchanged one label earlier; the next part runs the `set`. Adding `regs .x1 = L.s108.hi` instead would thread `Link` into Cut, which has none. **Sweep.** 154 labels of vbb sit between a `set x1` and an indirect call; sixteen carry cuts: 1857, 1903 (`MlCall`), 2228 (`TryMapCall`), 2241, 2273 (`ClaimCall`), 2328 (`ScCall`), 2452 (`EvalCall`), 2698, 2716 (`FwCall`), 2747 (`FormsCall`), 2829, 2840 (`SelCall`), 2851 (`ShCall`), 3003 (`AsCoord`), 3015, 3254. Only `AsForm` and `EvCall` were part boundaries (a theorem's entry or exit); the other fourteen are call cuts the proofs run through (no `Run`, `At` or `stop` pc in a tracked `ProofF/Bus` file is twice a gap label, `review-wb2-x1.md`). **Rule.** No part boundary (no theorem's entry or exit state) sits between a `set x1` and its indirect call. It is a gate: `campaign/scripts/boundary_check.py --tmpl <template> --proofs <proof dir> --dead <liveness map>` fails on any `Run .. m0 PC`, `At V (2 N)` or `stop [PC]` under the proof directory that is twice a gap label (right after `set x1`, right before an indirect call through `x1`) or twice a label the liveness map exempts as never a boundary; `--selftest` plants one violation of each kind. On vbb: 154 gap labels, 14 exempt labels, 0 violations; on the tree before `119a2e034c` it flags `BlkLoop`'s 6030 and 6508. **A liveness blind spot, kept.** `vbb_liveness.dead` exempts the records window (`0x3d0` to `0x4b8`) at ten cuts because `liveness.py` does not resolve `RecordAt`'s `let`; the words are stated by `RecordsAt`, and the records twin (`records_fields`) checks them on every fuzz run. **Twin.** `vbb-as-form` and `vbb-ev-call` are captured at 3014 and 3253; `cut-x1` asks `x1` to hold the call's return base (`L.s108.hi`, `L.s119.hi`) already, which fails at every hit, so the capture is before the `set`. Its positive control: the cuts `vbb-x1-as`, `vbb-x1-ev` check, in every run, that `x1` holds those constants at 3015 and 3254, after the `set` (991 hits each over the 31 patches, 0 failures), so a stale constant fails the plain fuzz. **Liveness.** `vbb_liveness.cuts` and `.dead` name 3014 and 3253; the blanket `x1` exemption ("a call writes it before any read") is split: it stays for the cuts outside the gap, and the fourteen call-site cuts in it are exempt only as call cuts inside a part's run, never boundaries, by the rule. The tool reports `x1` live at the old 3015 and 3254 (the exemption had hidden it) and dead at 3014 and 3253; rerun: `gaps: 0`. **Review and freeze.** `review-wb2-x1.md`: merge after fixes, all applied: F1 (the sweep's sixteen gap cuts, listed above), F2 (`BfPad`'s module docstring), F3 (the liveness exemption and the stale `.cuts`, map and table rows), F4 (the positive control). The cuts are frozen from `119a2e034c`.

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

### `EvaluateC` without `EqKernelC`

`eq_kernel` is now at the image (`Multilinear.EqKernel.total_image`, faithful). `Bytecode.Evaluate.total_image` therefore drops its `EqKernelC` hypothesis and calls `Multilinear.EqKernel.total_image env hae hd le_rfl`, with the same class mask `hd` it already took for `clmul`, as K's `VerifyKeccakImage` does. No other B image theorem took `EqKernelC`. `lake build Rv64mcFaithful.ProofF.Bytecode.Evaluate` gives rc 0, and the axiom guard is unchanged.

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

### Parts B20 to B23 and the GKR loop (`09393cd1a5`, `c2bd336c6b`, `7d7f5a2768`, `547a7982cf`, `10827f0cdc`)

**What.**
- B20 (`Back.lean`):
  - `b20` runs from `Prods` (1778) to `Ys` (1843), or to `ErrL` at 2461.
  - `b20u` runs from 1809 (`b13`'s unchecked exit) to `Ys`.
  - The sample loop is the local state `YL j`, built by induction on `step - j`.
  - `b13`'s exit now also gives `x8 = R0 .x12`.
- B21 (`Vals.lean`): from `Ys` to `Vals` (1946), through both `multilinear_eval` calls and the values' allocation. The growth at 1928 is proved never taken, and the exits 2540 and 2551 are refuted.
- B22 (`GkrTail.lean`, `GkrFree.lean`, `GkrNext.lean`): `Vx.b22` runs from `Vals` to `GInv (L - layerStep L)` at 686, or to `GkrOut` at 2071. It covers the concat (1972), the frees (1955 to 2058) and the children's free loop. It proves `point_cap` from `ConcatVecEC`'s capacity pin and the store at 1987.
- B23 (`GkrOut.lean`):
  - `Vx.b23` runs from `GkrOut` to `Mem` (2121), or to `ErrG2` (2083). `b23f` continues the `Err` path to `ErrFree 0`.
  - `e1` covers 2078 to 2082, and `e2` covers 2083 to 2094.
  - Label 2379 has no cut, so 2379 to 2402 runs under the private local state `EZ`.
  - The edge 2076 to 2078 is dead: `point_cap` gives `ofNat |pt|`, and `|pt| = busDepth l < 64`. The edge at 2085 is dead because `WeightsAt` gives capacity 16.
- The loop (`GkrLoop.lean`):
  - `Vx.gkr_loop` goes from `GInv` at any layer to `GkrOut` and the four `ErrL` exits (2355, 2461, 2482, 2603). It is proved by strong induction on `L`; `layerStep L` is positive and at most `L`.
  - `Vx.gkr_mem` continues through `b23f`.
  - `gkr0_mem` goes from `Gkr0` (619) through B9 to `Mem`, `ErrFree 0` and the `ErrL` exits.
  - Every part's exit matched the next part's entry with no adapter.

**Claims.**
- Callees, each a hypothesis with its `0x5d0 + n ≤ need`: `PolyEvalC`, `DeallocSpecTC`, `RustAllocSpecT`, `DuplexC`, `SumcheckC`, `NextScalarsC`, `MultilinearEvalEC`, `ConcatVecEC`, and for `gkr0_mem` also `AffSpecT` and `HaltH`.
- Environment facts: `L.d_c8_d07a1b83` (b13) and `L.d_c8_d6dfd6bc` (B9), as before.
- There are no named premises: `b10`'s capacity premise was discharged in `03016c4d07`.

**Stop and grow sites.** Each step below follows from what its cut states:
- `y`'s allocation (1817): `spent_eight` and `spent_le`, then `room_layer`.
- The concat (1972): `layerSpent 12 + allocP (16 (st + plen)) = layerSpent 13 ≤ gkrP L plen`.
- The frees keep the top (`free_hi`, `ts_free`).
- The next layer's budget: `gkrP_step` and `layerParts_sum`, with `|ys ++ xs| = plen + st` from `heads_inv`.
- `GkrOut`'s budget: `gkrP L plen ≥ layerP L plen`.
- The count-zero `Err`: from `gkrTop` to `vbbP` by `vbbPSplit`.

**Evidence.**
- `lake build …VerifyBusBalance.GkrLoop`: rc 0, 5180 jobs, rebuilt by the lead on `10827f0cdc`.
- Axiom guards on `b20`, `b20u`, `b21`, `b22`, `e1`, `e2`, `b23`, `b23f`, `gkr_loop`, `gkr_mem` and `gkr0_mem`.
- `goal-taut-probe.sh` with `THEOREMS=1` finds no hits on the new modules.
- Raised declarations: `g1` (500000), `e1` (400000), `f2a` (1000000), and B20's executor declarations (1000000, with `maxRecDepth 4000` on four of them).

### Parts B24 to B30, first worker (`f2c8feebcd` to `bef6c3e3af`, partial)

- `FinBase` to `FinNext`, `ErrMem` (`f2c8feebcd`): B24's pieces from `Mem` (2121) to `Fin`. `BpKeep`, `Bpoint` (`d40ed4aed3`): B27, `Bs` to `Bp`, the stop at 2414 from `spentTo_twelve` and `spentTo_le`.
- `ErrTail` (`657e91560f`): `e2355`, `e2603`, from `ErrL` to `ErrG` through the local cut `EL` (fields from `ErrL` or fixed by the covered code), the frees by `DeallocSpecTC.site`; frees need no budget (`HeapAt.free`).
- `ErrKids` (`c1321d7aff`), `ErrKids61` (`dee8ed2f53`): `e2482`, `e2461` against `ErrL.kids`.
- `ClFrom` (`2e8cc9aec5`, `b25b`, 2229 to 2232, `ClaimsFromC`; the stop from `spentTo_seven`), `ClClaim` (`5dbd3d0b08`, `b25c`, 2233 to 2241, `ClaimC`; `claimP = allocP (16 logMemory)`, part 8, so `spentTo 7 + claimP ≤ spentTo 9`).
- `ErrDrop` (`dc3441f59f`), `ErrDrop57` (`bef6c3e3af`): B27's claims-drop `Err` path 2357 to 2366 through local cuts `E57`, `E60`, `E62` (2362 is the join of 3527 and 3537), the claims owned as `claimsB m (sp + 0x308)`, `DropVecColumnClaimC`'s own function.
- Premises: `DeallocSpecTC`, `ClaimsFromC`, `ClaimC`, `DropVecColumnClaimC`, each with its stack bound; no environment fact beyond `Vx`. Gates: probe 0 tautologies on every module, joint import rc 0, axiom guards on each theorem.
- Remaining, with two new workers: B25 from `Tm3` (2242) to `Cl` with the growths; B26 (producing `E60`, `E57`, `E62`); B28; B30's 2561 to 2572 and 2663 to 2667.

### Part B25's tail (`c32d67e90f`)

`b25` (`ClTailR.lean`) composes B25 from `Fin` (2208) to `Cl` (2293): `b25a` to `b25c` (earlier), `b25d` (2242 to 2245 and the growth 2472 to 2476, `Tm3` to `G6` at 2246, `GrowOneSpecT` at element size 48), `b25e` (2246 to 2264, the first push), `b25f` (2265 to 2273, `ClaimC` for column 3), `b25g` (2274 to 2292, the second push), `Vx.cl_mk` (`Tm5` to `Cl`, every field read through `Gf`).

- Premises: `TryMapC`, `ClaimsFromC`, `ClaimC`, `GrowOneSpecT env 8 48`, each with its stack bound; no environment fact.
- The capacity trace in the proof: 2245's fall-through is dead (`Tm3`'s capacity `2` equals the length), the growth gives `4` (`G6.cap`), and 2274 to 2477 is dead (`x20 = 3`, `x19 = 4` decided by the executor).
- Stop and grow sites: the growth at 2474 (`spentTo_nine`: `spentTo 9 = spentTo 7 + allocP (E logMemory) + alignSize (4 ColumnClaim.byteSize)`, `spentTo_le 9`, `stop_room`); closure 0's stop at 2273 (`claimP = allocP (E logBytecode)` from `pt_bc`; `spentTo_ten`, `spentTo_le 10`).
- Gates: build rc 0; joint import of the committed modules (less `B31Recs`, `Blk*`, `Side*` while the `RecordAt` amendment is being repaired) rc 0; probe 74 ok, 0 tautologies; guards on the nine main theorems.

### Part B28 (`adc606a82d`, `2b32137d7f`, partial)

`Vx.b28` (`ChkdPartB28.lean`) runs `Bp` (2415) to `Chkd` (2668) through local states `K1` to `K4`, `KX` (`ChkdPartBase` and the later modules): `b28_skip`, `b28_ker` (`EqKernelC`), `b28_dot` (`DotC`, `EMulC`), `b28_free` (the kernel freed), `b28_eval` (`EvaluateC`), `b28_res` (2663 to 2667, the comparison modelled by `or_xor_zero` against `ResultEAt`'s limbs). The failure exits stop at `K2` (2516) and `KX` (2457, 3504), whose model fact (`verifyBusBalanceRust` none, `¬ VerifyBusBalanceFail`) comes from `chk_err` and the body lemmas, not assumed.

- Premises: `EqKernelC`, `DotC`, `EMulC`, `DeallocSpecTC`, `EvaluateC`, each with its stack bound; no environment fact.
- Stop and grow sites: `eqKernel` at 2422 (part 13, `stop_room`); `dot`'s stop at 2429 to `chk_fail`; the free at 2443 (no stop); `evaluate` at 2452 (`spentTo 12 + eqKernelD 4 + evaluateP bc |bpoint| ≤ vbbP` from `spentTo_fourteen`, `bpoint_length`, `spentTo_le 14`; `EvaluateFail` to `chk_fail`); `Chkd`'s budget `spentTo 12 + eqKernelD 4 ≤ spentTo 14`.
- B29 and B30's 2561 to 2572 are covered by `ErrKids`, `ErrKids61`; 2533 to 2559 are dead; 2663 to 2667 are in `b28_res`.
- Gates: build rc 0; joint import (less `B31Recs`, `Blk*`, `Side*` during the repair) rc 0; probe 48 ok, 0 tautologies; guards on the seven part theorems.
- Remaining: the tails from `K2`, `KX` to `E62` at 2362 (2457 to 2460, 3504 to 3537, 2516 to 2532), needing the claims' `claimsB` perm (worker A's) and result-slot keeping lemmas.

### Part B28's Err tails (`4357fd59a7`)

**What.** `Vx.b28_e62`: from `Bp`, with `b28`'s callee hypotheses, to `Chkd` (2668) or `E62` (2362) only. The three Err exits of B28 (3504 from `KX`, 2457 from `KX` with `evaluate`'s variant in `x11`, 2516 from `K2` with the share check failed) write the slot (`ec_val`, `ec_ev`, `ec_sh`) and join `ec_tail` (3511 to 3537: the frees of `bytecode_point`, skipped at capacity `0`, and of the slot point, whose capacity is `4` by `SlotAt`), which builds `E62` (`ek_e62`). **Why.** The shared state `EK` (`ErrChBase`) drops the transcript (`FrE`), keeps agreement with the entry off `KW` and on `clOwn`, and is stable under the slot store (`ek_res`) and each inlined free (`ek_free`); the claims stay `ClaimsAt` until the last memory and become `claimsB` there (`claims_claimsB`, 9e2f87844b), which is sound since the freed blocks lie outside `clOwn`. **Claims.** The Model's none-and-no-panic fact is derived in all three exits (`chk_err`, `body_share`, `not_chkFail_share`), not assumed. The variants are `12`, `13` by `decide`, or `x11`'s, bounded by `K4.err`; `b28_res`'s evaluate-Err continuation now receives `(regs' .x11).toNat < errVariants`, since 2458 stores `x11`, not the slot word (a part theorem's continuation, no cut changed). No new stop or grow site: `spentTo 12 + eqKernelD 4 ≤ vbbP` from `spentTo_le 14`, `spentTo_fourteen` and `eqKernelP 4 = eqKernelD 4`; each free through `HeapAt.free`, its high-water mark by `free_hi`. **Evidence.** The five modules build (rc 0); the joint import of every committed `VerifyBusBalance` module plus these type-checks; the probe gives 29 ok, 0 tautologies; guards on `ek_e62`, `ec_tail`, `ec_val`, `ec_ev`, `ec_sh`, `b28_e62`.

### Part B26 (`62b9b05cad`, `058629d6eb`)

**What.** `b26` (`BsPartH`): from `Cl` (4586) to `Bs` (4806), `E57`, `E60`, `E62`, over `IndexMleC`, `NextScalarC`, `SumcheckC`, `DeallocSpecTC` and the static block `d_c96_2ea9ab91` (its words, and its end below the stack limit); `b26c` in `GoalB26`'s shape with those two facts added, and `goalB26` (`BsGoal`) from `EnvData`'s new fields `d96`, `d96_nb`. **Why the two facts.** `InputOk`'s `ReadOk` needs the 96-byte block's end below `stackLimit`, which `EnvH` gives only for each word's start (`data_static`): Keccak's `hNB` again, discharged at the image by the static range (`stat_le_stack`), as `VerifyKeccakImage` does. `total_image` takes the block's words `hd96`. **How.** One run per callee instance and memory form, cut at local states (`I1`, `I2`, `Ss`, `Sv`, `Bn`, `Bf`); memory-only facts in `Clk`, carried by `clk_move` over an `Agr` off `ClW` and on `clOwn`; branch 3527 dead (`Bf.cap` pins the slot's capacity at `4`); every Model fact derived (`fin_dec`, `vbb_share`, `vbb_sc`, `vbb_bv`, `bv_run`). **Stop and grow sites.** `sumcheck` in `s2a1`: stop `¬Room τ (sumcheckP 3 4)` with `τ ≤ τ0 + spentTo 10`, `spentTo 10 + sumcheckP 3 4 = spentTo 11 ≤ vbbP` (`spentTo_eleven`, `spentTo_le`); drift `allocP 64 ≤` within `spentTo 11` (`alloc_le_sc`). The `nextScalar` stops are only `nextScalarFail`, excluded by `Ground0`. `Bs` is left at `spentTo 11`; the Err exits `E57`, `E60`, `E62` state their heap at `vbbP` (`ErrDrop`), which `spentTo 10`, `spentTo 11 ≤ vbbP` give. **Evidence.** Ten modules build (rc 0); joint import of all tracked modules plus these; probe 130 ok, 0 tautologies; after `058629d6eb`, the joint import of 108 modules and the probe over `TotalOfParts`, `TotalImage`, `BsGoal` (57 ok, 0 tautologies). The commit `62b9b05cad`'s message lacks the blank line after its subject; it is to be reworded at the merge.

### Parts B32, B35, B37a, B38, B39 and the shared modules

**What.** B32: `Vx.b32`, `Vx.b32_step` (`SideSel`, `SideSelBase`, `SideSelR1` to `SideSelR5`), from `SInv k` through the two selectors (2829, 2840), the shifted fingerprints (2851) and `dot` (2860) to `BInv 0` or, with no block, `Sum` (3320). B35: `Bf.Vx.b35` (`BfPad`), `Pw` to `EvCall`, five `clmul` calls. B37a: `Vx.b37a` (`SideAcc`), `BOut` to `Sum`, two frame stores. B38, B39: `sOutOk`, `okCopy`, `okOut` (`SOutOk`, `OkCopy`, `OkTail`), `SOut` to the return through the frees. Shared: `SideKeep`, `BlkKeep` (statements frozen at `27d28e5b5d`), `BlkModel`, `SideNext` (B37's Model step `side_next`, the state `Tl`), `BfShareM`, `BfShareV`, `BfShareK` (frozen at `1ef5b0e2b6`: the forms' monomials and capacities across `add_scaled`, `formVecs_modify`, the keep across a heap call `Vx.core_call`). **Stop and grow sites.** Each follows from the entry cut's `HeapAt.budget` with `stop_room` and lemmas that only unfold `spentTo` or `sideP`: the selectors `sel_peak1`, `sel_peak2` (`spentTo_side`, `spentTo_le (18 + k)`), the shifted fingerprints `sel_peak3` (`side_budget`), the exits' drift `exit_heap` with `side_budget`; `dot` stops only on the Model's failure (`dot_fail`); B35, B37a, B38, B39 have no heap stop (frees, frame stores, a stack-only copy). The full table is `review-wb2-merge-back.md`'s. **Model facts.** Derived: `dot_fail`, `not_vbbFail`, `okLens`, `side_next`. **Evidence.** The modules build (rc 0) and import jointly; guards `[propext, Classical.choice, Quot.sound]` on `b32_step`, `Bf.Vx.b35`, `sOut`, `side_next`, `tl_keep`, `core_call`; probes in the commits (`BfPad`/`BfGoals` 24 ok, `SideAcc`/`SideNext`/`BlkGoals` 24 ok, `BlkKeep` 16 ok, `BfShare*` 66 ok, all 0 tautologies).

### `total_of_parts` and `total_image` (`e86197dd00`, closed at the head)

**What.** `TotalOfParts.total_of_parts` concludes `VerifyBusBalanceC env p i need` over any program holding the template, from `hae`, `hD`, `Callees` (the 41 callees of the map's section 7 at their needs, with `AffSpecT`, `HaltH` and the three `AbortsH`), `EnvData` (the masks at `d_c8_d6dfd6bc`, `d_c8_d07a1b83`, `DataWords` of `d_c16_4cbbd8ca`) and seven goals (`GoalB26`, now `goalB26`, and `GoalB37a`, now `goalB37a`): `GoalB26` (`Cl` to `Bs`, `E57`, `E60`, `E62`) and `GoalB33` to `GoalB37b`, exactly `BlkLoop`'s premises. `TotalImage.total_image` discharges `Callees` by image theorems (`callees_image`) at `GenF.Needs.Verifier.Bus.VerifyBusBalance ≤ need`, leaving the goals and the environment facts (`hae`, `KeccakFData`, the stack limit's alignment, three mask words, `hd16`, and since `058629d6eb` `hd96`, the zero block's words, with `EnvData.d96_nb` discharged from `stat_le_stack`). `total_image` instantiates all seven goals with their proofs (`goalB26`, `BfIn.goalB33`, `Bf.goalB34`, `Bf.goalB35`, `goalB36`, `goalB37a`, `goalB37b`) and takes no goal: its premises are the environment facts alone. **Inventory.** B1 to B3 `front_grd`; B2 `grd_alloc`; B5 to B7 `smp_*`; B8 `wts_gkr0`; B9 to B23 `gkr0_mem`; the `ErrL` exits `e2355`, `e2603`, `e2482`, `e2461`; the `ErrG` chain to the epilogue (`Vx.e1`, `Vx.e2`, `free0` to `free5`); B24 `b24g`; B25 `b25`; E57, E60, E62 through `z57`, `z60`, `z62`, `z66`, `z78`; B27 `b27`; B28 with B40's tail `b28_e62`; B31 `b31`; B32 `b32_step`; the loops `side_loop`, `side_step`, `blk_loop`, `blk_body`; B38, B39 `sOut`. B41, B42 are reached only inside parts. No edge is uncovered. **Claims.** The composition adds no allocation, stop or growth site: every stop is inside a part, through `V.hstop`, and each cut carries its own budget. **Evidence.** Both modules build (rc 0); the joint import of every committed module plus these type-checks; the probe gives 54 ok, 0 tautologies, and over the seven goal `def`s 7 ok, 0 tautologies; guards on `vbb_run`, `total_of_parts`, `callees_image`, `total_image`.

### Part B31 (`0068624b20`)

`Vx.b31` (`B31Recs.lean`) runs `Chkd` (2668) to `SInv 0` (2797) in five runs over local states `S1` to `S4` (`B31Base.lean`): `pow` and closure 2 for the push side (`B31Push`), closure 2 for the pull side (`B31Pull`), `from_elem<Form>` (`B31Row`), `from_elem<Vec<Form>>` (`B31Forms`), and the 29 record stores (`B31Recs`).

- Premises: `EPowC`, `FrameworkC` (both closure-2 calls), `FromElemFormC`, `FromElemFormsC`, each with `0x5d0 + n ≤ need`. One environment fact `Vx` does not carry: `hD : DataWords env L.d_c16_4cbbd8ca.addr d_c16_4cbbd8ca_words`, the count side's weights `[1]` (words `[1, 0]`), read through `env.static_data` and `V.static`. Model facts from committed lemmas: `|tv| ≤ 3`, `|slot| ≤ 4` (`okLens`), the fingerprints' length `3` (`b31_fw_len`).
- `SInv 0`'s fields: `early` from `Chkd`'s `pt_mem`, `pt_bc`, `mem_len`, `eval`; `sides_ok` over `List.range 0`; the records `[b0, b1, []]` (record 2, the count side: no fingerprints, `|count|` blocks, weights `[1]`, `beta` `0`); the heap `sideOwn` at `spentTo 17`.
- Stop and grow sites, each from `HeapAt.budget` with `stop_room`: closure 2 at 2698 (`s14 + fwA ≤ s15 ≤ vbbP`, `b31_spent15`, `spentTo_le 15`) and 2716 (`s14 + 2 fwA ≤ s15`); `from_elem<Form>` at 2741 (`≤ s16`, `b31_spent16`); `from_elem<Vec<Form>>` at 2747 (`= s17`, `b31_spent17`). `FrameworkFail`'s stop maps to `VerifyBusBalanceFail` (`b31_fail`). `pow` does not allocate; B31 has no `Err` exit.
- Checks: the six modules build with rc 0; a scratch file importing all committed `Bus/VerifyBusBalance` modules with the six type-checks; probe `THEOREMS=1`: 6 goals, 91 ok, 0 tautologies; axiom guards on `b31_r1` to `b31_r5`, `b31_sinv`, `b31`.

### Part B34 (`fa2cf688fc`)

**What.** `GoalB34` (`BfAsGoal.goalB34`): from `AsForm` (3014, before the call's `set x1`) through `add_scaled` (3015) and the low-limb loop to `Pw` (3156). Parts: `Vx.as_call` (6028 to 6032, `BfAsCall`), `Vx.as_pre` (6032 to the loop head 6068 or the skip to 6312, the checks and panics, `BfAsPre`), `Vx.as_iter` (one iteration, five `clmul` calls, `BfAsIter`), `Vx.as_loop` (recursion on `logRows - n`, `BfAsGoal`). Local cuts `Ac`, `Bd`, `Bw`, `Lh` (`BfAsBase`, `BfAsLow`) are built from `AsForm` and never premises of the goal. Premises are exactly `Callees`' `addScaled`, `clmul`, `panicBoundsCheck`, `sliceIndexFail`. **Stop and grow sites.** `add_scaled`'s `HeapStop` at 3015: `τ + addScaledP (memNat m x10) ≤ τ0 + vbbP`, from `AsForm.budget`, `AsForm.self` with `caps_lt` (the entry equals the `capsTo` term), `asP_eq`, `asFormP_split`, `spentTo_le` (`k < 3` from `BlocksModel`); the growth after the call by `call_hi` into `Ac`'s budget. The loop allocates nothing (`core_keep`). The panics 3579 and 3492 are aborts through `blk_fail` (`vbbFail_split`, `sideFail_iff`, `stub3579`, `stub3492`). **Limits.** `as_iter` 490000, `as_call` 130000, `as_pre` 80000, each about 1.5 times its use with async elaboration off (324929, 84098, 47435). **Evidence.** Six modules build (rc 0); joint import of all tracked modules plus these; probe 62 ok, 0 tautologies; guards `[propext, Classical.choice, Quot.sound]` on the five theorems; `example : GoalB34 := Bf.goalB34` checks; `boundary_check` 0 violations. Review: `review-wb2-merge-b34.md` (merge after fixes, none blocking).

### Part B33 (`1f898bac51`)

**What.** `GoalB33` (`BfInGoal.goalB33`): side `k`'s block `j` from `BInv` (2930) through its form's allocation (2960), the inner loop's `add_scaled` calls (3003) and the exit (3007 to 3013) to `AsForm` (3014). Parts: `Vx.in_init` (to `Bk 0`, `BfInHead`), `Vx.in_head`, `Vx.in_iter` (one coordinate, `BfInLoop`), the loop induction, `Vx.in_exit` (`Fe` to `AsForm`, `BfInExit`); the Model's facts in `BfInModel`, the reads in `BfInRead`, the local states `Bk`, `Cd`, `Fe` in `BfInBk`, built from `BInv` and never premises of the goal. **Stop and grow sites.** All from `BInv.budget`, rewritten by `blocksP_split` to `τ + 40 + (restP b 0 + asX) ≤ τ0 + spentTo (18 + k)`, and `spentTo_le`. The allocation's failure at 2960 (halt 3562): `galloc_none_not_room`. Its success: the top becomes `τ + 40` (`AllocNew.keep`, `core_of_k`). `add_scaled`'s `HeapStop` at 3003: `memNat` of `x10` is `partialCap b n`, the charge matched to the Model's chain by `restP_succ` (`charge_succ`, `addScaledP_congr`, `mn_pf`); after it `call_hi`. The exit restates the budget as `AsForm.budget` (`restP_all`, `asX`). Panics 3574 and 3556 through `in_blk_fail` (`vbbFail_split`); 3569 dead (the row's length is 3, `k < 3`). **Limits.** `in_init` 470000, `in_head` 540000, `in_iter` 240000, each about 1.5 times its use with async off (311130, 358668, 159634). **Evidence.** Seven modules build (rc 0), `BfInLoop` with async off rc 0; joint import over 130 modules; probe 92 ok, 0 tautologies; guards on `goalB33`, `in_init`, `in_head`, `in_iter`, `in_exit`, `in_blk_fail`; `example : GoalB33 := BfIn.goalB33` checks; `boundary_check` 0 violations. Review: `review-wb2-merge-b33.md` (merge after fixes, none blocking; F4 fixed, F3 answered by the rule below, F5 left to the golf).

### Parts B36 and B37b (`9f7950f20a`, `bd6cc3715a`)

**What.** `GoalB36` (`BlkGoals3.goalB36`): `EvCall` (3253) through `Form::evaluate` and three `clmul` calls (`Vx.b36_eval`, `SideEv`), the products' reduction (`SideRed`), the form's drop (`Vx.b36_drop`, `SideBuf`, with the monomials' loop `Vx.b36_loop`, `SideDrop`) to `BInv (j + 1)` or `BOut`; the local states in `SideEt`. `GoalB37b` (`BlkGoals2.goalB37b`): `Sum` through `E::sum`, the totals' push (`SideGrow`, `SidePush`, `SideTot`) and the frees (`SideFree`) to `SInv (k + 1)` or `SOut`. Premises are `Callees`' only. **Stop and grow sites.** B36 allocates nothing: its one stop is `Form::evaluate`'s, through `V.hstop` with `.inr (ev_fail ..)` (`vbbFail_split`, `sideFail_iff`, `sideVals_lens`); the frees keep the budget (`Vx.core_free`, `free_hi`), and `binv_of_core`, `bout_of_core` restate `EvCall.budget` (at `BOut`, `blocksP _ [] = 0`). B37b's one grow site is the totals' `grow_one` at 3391 on side `0` (`Vx.b37_push0`): `Sum.heap` at `spentTo 18 - 64`, `spentTo_side` and `spentTo_twenty` give `≤ vbbP`, closed by `stop_room`, grown by `heapAt_grow0`; `E::sum` has drift 0 (`heapAt_diff`); the frees by `Vx.tl_free`; the exits at `spentTo (18 + k) = spentTo (17 + (k + 1))`, or `spentTo 20` at `k = 2`. **Model facts.** Derived: `ev_fail`, `model_next` (`blocksTo_succ`), `blocks_ok_next` (`FormEvalPost`), `side_next`. **Limits.** `b36_eval` 780000 (use 520667), `b36_loop` 215000 (141866), `b37_pushRun` 300000 (197682), `b37_push0` 250000 (165438). **Evidence.** The modules build (rc 0); joint import of 136 modules; probe 28 ok, 0 tautologies; guards on `goalB36`, `goalB37b`, `b37_sum`, `b37_push`, `b37_exit`, `b37_frc`, `b37_fsh`; `boundary_check` 0 violations. Review: `review-wb2-merge-b36-37b.md` (merge after fixes, none blocking; F4 fixed, F1 and F2 answered by the rule in the next section, F5 covered by `goalB36`'s guard).

### Heartbeat limits and the async sweep (`0e46caadf5`, `6228472b6f`)

Every changed module was checked with `Elab.async=false`; the one failure, `Pulls.c2` over its limit, now matches its branch hypotheses with reducible `assumption` (its use falls from 1033266 to 661786, its statement unchanged). Every `maxHeartbeats` raise was measured with `#count_heartbeats` under async off and set to about 1.5 times its use, or removed where 1.5 times its use is within the default (200000); a use below the default with 1.5 times it above keeps its raise, so that every declaration has the same headroom: 75 removed (among them the 2000000 raises of `BsPart*` and `Vx.cl_mk`'s 1600000), 28 kept with a reason line. The largest: `b31_r1` 1260000 (use 839526), `a3` 1100000 (733403), `q1` 1050000 (695302); no use is over 1000000, so nothing was split. Axiom guards were added to `Stubs`' 13 unguarded stubs, nine `TailModel` theorems and four `FailSplit` theorems.

## Review round 5 of `verify_bus_balance`'s statements (`review-wb2-vbb.md`)

### R5-1, R5-2: the layouts and the records iterator's end

**What.** `layouts : LayoutsAt l (spOf R0) m bL` in `Mem`, `Fin`, `Cl`, `Bs`, `Bp`, `Chkd`, `SOut`, `OkOut`; `iter_end : m.getMem (spOf R0 + 0x3c8#64) = 3#64` in `SOut`; the twins check both (`layouts_fields`' verdict is no longer dropped). **Claims.** Every cut from which a path reaches `dropGlueBusLayout` (3484 to 3490) or an `Err` exit states the layouts; `SOut` gives `DropSidesC`'s `Pre` its empty case. **Evidence.** `Cut` builds with rc 0. Mutations: `cut-layouts` fails the layouts at every cut that states them (`run_fuzz_b2_cuts_mutation_cut-layouts.log`, 742 failures), `cut-iter` fails `SOut: iter_end` (`run_fuzz_b2_cuts_mutation_cut-iter.log`).

### R5-3 and the re-check's findings: the liveness check

**What.** At the re-check's request, B's own `vbb_liveness.py` is retired. The check now runs L's consolidated `liveness.py` (at `2b1e526d1e`, which takes B's four requests: `structure` cuts, lowercase definitions, per-site arguments, `--span`, `--span-index`, `--ret`) in `--cuts` mode, with B's tables as options (`contract-fuzz/vbb_liveness.args`), a dead-on-purpose table with a reason per entry (`vbb_liveness.dead`) and the 51 cut labels (`vbb_liveness.cuts`). This checks the Lean text, not the twins: a live word must be mentioned by the cut's structure through the definitions it names. The re-check's MAJOR (the side records read through `sp + 0x3d0 + 80 side`) is now counted with `--index 0x3d0:0xf0`. Its minors: `bus_layout`'s argument is 24 bytes (1); the raise-only pins (2) and the `empty-ptr` rule (3) were rules of the retired tool, and the map now says the dangling pointers at `Smp` 269 and `ErrL` 2461 were checked by reading the Lean, while the new patches `trunc-gkr-children-l1`, `trunc-gkr-children-2-l1` reach `ErrL` 2482 and 2603 with the point nonempty; `MlCall`'s `x11`, `x13` are "unpinned on purpose" (4); the narrower rows are options in the args file and are described in the map (5); `fuzz_b2_cuts.py` prints every distinct failure reason per cut (6), so the `cut-layouts` log shows `<Cut>: layouts` at all 30 cuts that state them; `AsForm.pre`'s `own` has its note in the map (7).

**Claims.** At all 51 cuts every live register and slot is mentioned by the cut or is in the dead table with its reason. The dead table holds: the return address; the `Err` payload words; the auxiliary call-site cuts' words other than their arguments (no part reads them from such a cut); the side records at the six side-loop cuts, which `RecordsAt` states for the sides to come through a `let`-bound address the tool does not resolve (the re-check confirmed them by hand) and which are dead for earlier sides. Not mechanized: failure paths of fallible callees (their result slots are treated as written; B's earlier tool followed each and found no unstated word read outside the `Err` payload, at this template).

**Evidence.** `run_liveness_vbb.log`: `gaps: 0`, rc 0 (command in its header). `fuzz_b2_cuts.py` on `fibonacci-rate4`: 28 patches, 0 failures (`run_fuzz_b2_cuts_fibonacci.log`). `--mutate cut-layouts` over four patches: 927 failures, reasons `<Cut>: layouts` only, at every cut that states the layouts (`run_fuzz_b2_cuts_mutation_cut-layouts.log`). `cut-iter`: `SOut: iter_end`. Capture 9901: 72 runs, 24 calls, 0 failures, 0 cut failures.
