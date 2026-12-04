# Track W, wave 2: the statement freeze of `verify_stacked_opening` and its four new callees

This is the defence of W2's freeze. It covers four things. The first is `verify_stacked_opening`'s (VSO's) contract `VsoC`. The second is its cut predicates, C0 to C16 with C3a, C3b, C3c, C7a, C10a, the drops `D0` to `D3`, `M`, `X`, `XS` and `XC`. The third is its part goals, A1 to A22. The fourth is the final statements of the callees `ReadOodC`, `NovelEvalC`, `GluedEvalC` and `Closure1C`. Nothing here is proved but `Tails.lean`'s `rfl` lemmas: the freeze is statements only. The statements, verbatim, are in the appendix at the end, generated from the Lean files of the freeze commit.

## 1. Where everything is

| file | what |
| --- | --- |
| `Rv64mcFaithful/ProofF/Whir/StackedOpening/Contract.lean` | `VsoOut` (41), `VsoPre` (51), `vsoRun` (77), `vsoFail` (89, the panic, round 2), `VsoPost` (101), the peak `vsoP` (162) and its terms (112 to 151), `VsoC` (173) |
| `Rv64mcFaithful/ProofF/Whir/StackedOpening/Tails.lean` | the Model's rests the cuts name, from `residualRest` (37) to `roundsRest` (132); `whirLevels_cons` (139, `rfl`); their panics (round 2), `Then` (149) to `levelsFail` (276) |
| `Rv64mcFaithful/ProofF/Whir/StackedOpening/Cuts.lean` | `Ctx` (49), `Rest` (94), `PRest` (99, round 2), the components (`Fr` 159 to `LvlAt` 312), the cuts `C0At` (320) to `C16At` (877), the exits `Res` (888) to `XAt` (956) |
| `Rv64mcFaithful/ProofF/Whir/StackedOpening/Parts.lean` | no named hypothesis (round 2's `…EC` four removed: two at the merge of faithful `3a02cf9178`, two in round 3), `Fx` (140), `AtV` (190), `Stops` (197), `Rets` (203), `Entry` (211), `Hyp` (218), `A1Goal` (222) to `A22Goal` (390), `A19MleGoal` (368) |
| `Rv64mcFaithful/ProofF/Whir/StackedOpening/PA2.lean`, `Lemmas.lean` | `a2_proof : A2Goal` (the first part proved) and the lemmas the other parts will reuse (`lvParts_keep`, `hp_alloc`) |
| `Rv64mcFaithful/ProofF/Whir/StackedOpening/FailNone.lean` | round 3: each callee panic is its Model's `none` (`nextScalar_none_of_fail` to `glued_none_of_fail`), the step a part takes to keep `PRest` where a callee returns |
| `Rv64mcFaithful/ProofF/Whir/Contracts.lean`, `DeriveConfig/Entry.lean`, `SampleQueries/Entry.lean` | round 3: `ConfigPost`'s and `QueriesPost`'s `none` arms with `ErrWordOk`, proved at W1's `Err` exits |
| `Rv64mcFaithful/ProofF/Shared/Repr/Result.lean` | `errVariants` (33), `ErrWordOk` (36), `ErrWordOk.ne_ok` (39), round 2 |
| (`Pending.lean`, removed) | the verbatim copies of F's and T's statements (`KeptH`, `SlotH`, `SlotOut`, `StackWeightAtH`, `PowersC`, `MultilinearEvalEC` and the rest) were deleted when faithful `bed49be498` (F3) landed their owners' `def`s: each copy was checked identical to the landed one, normalising whitespace (`RingWeightOwnsH` differs only in naming T's `RingWeightAtH` as `Pending.RingWeightAtH`, F's copy of it). `Callees.lean`, `Contract.lean`, `Cuts.lean` and `Parts.lean` now name `Shared`'s and `Shared.Contracts`' `def`s directly |
| `Rv64mcFaithful/ProofF/Whir/Callees.lean` | `NovelEvalPre` (74), `NovelEvalC` (85), `GluedWeightAtH` (98), `GluedEvalPre` (133), `GluedEvalC` (151), `Closure1Pre` (202), `Closure1C` (223) |
| `Rv64mcFaithful/ProofF/Shared/Contracts/Whir.lean` | `readOodFail` (39), `readOodP` (44), `ReadOodPost` (48), `ReadOodC` (65) |
| `campaign/faithful/contract-fuzz/contracts/whir2.py` | the contracts' Python twins (`CONTRACTS['whir2']`) and the Model ports |
| `campaign/faithful/contract-fuzz/contracts/whir2_cuts.py` | the cuts' Python twins (`CUTS`), one function per Lean cut, conjunct by conjunct |
| `campaign/faithful/contract-fuzz/liveness_arity.py`, `whir2_live.py` | the rule 17 liveness pass and its check against the cuts |

Every module builds (`lake build Rv64mcFaithful`, rc 0, round 3). There is no `sorry`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`.

## 2. The contract `VsoC`

`VsoC env p i need` is `ScopedXTH` over the transcript `t` (owning `bs`), the root's bytes `d` and the claims `cs` (owning `cb`). `VsoPre` asks for the transcript (`TranscriptAtH`), the root's 32 bytes at `a1` apart from the transcript and the proof, the claims' slice (`StackClaimsSliceH`) with blocks in use apart from both, and `PlacedFits`. `VsoPost` is two-sided over `vsoRun`. Where the Model is `some ((), t')`, it gives `Ok` (tag) and the transcript at `t'`. Where it is `none`, it gives a word other than `Ok` and `¬ vsoFail`. The stop is exact: `a0 = 2` only without `Room` for `vsoP` or at the panic `vsoFail` (round 2, section 10: the callees' panic predicates composed along the Model's run, not the Model's `none`). `VsoOut` is the transcript and the root's 32 bytes.

Decisions:
- `VsoPost` states only the result's tag (`a0`, which on an `Err` is the error's discriminant, so not `Ok`'s niche), not the `VerifierError` payload in `a1`: the Model's `none` carries no error value. The liveness check lists the payload register (x8 or x25) at every exit as dead on purpose for this reason.
- The peak `vsoP` follows W1's convention: a sum of the terms along the run (`baseP`, then per level `nonFinalP` or `finalP`), each the peak of one stretch, so a cut's budget `δ` is a partial sum (`prefixP` plus the level's terms).

## 3. The cuts

Every cut is a predicate `CkAt X … r M` on the registers `r` and memory `M` at its label, over a `Ctx X` (the entry's registers and memory and the contract's ghosts). Each one names:
- the frame (`Fr`: `sp`, the thirteen saved registers, `FrameW`, the static data, the code);
- the arguments' slots, `values`, `scales` and the config (`VFr`);
- the level's locals (`LcAt`: `ℓ`, `alphas`, `glued`, the root);
- the ghost allocator with the function's blocks `own` fresh and the top at most `τ + δ` (`Hp`);
- the transcript at the cut's Model state `t'` (`Tr`);
- the rest of the Model's run from `t'` (`Rest`: `X.run = k.run t'`, the rests from `Tails.lean`).

The labels are listing indices, and the executor's pc is twice the label.

| cut | label | rest | what is new at it |
| --- | --- | --- | --- |
| C0 | 0 | the entry | `VsoPre`, the allocator at entry |
| C2 | 147 | `levelRest ℓ s` | level head, claim in x22/x20, `f`, `r`, `ℓ + 1`, `32 f`, `L`, `0x7ff..f8` |
| C3 | 304 | `roundsRestOf j` | round head, `rounds` of length `j`, `RF`, `x27 = f - j`, `RpAt` |
| C3a | 368 | next round | `RoundIn` (table, `alpha`, `beta`, claim and `u0` slots, `c1.hi` at 0x178, `f - j` at 0x1b8), the samples in registers |
| C3b | 525 | next round | `alpha` (x24/x27, limbs' sum at 0x170), `beta`, the inner sum in x19/x20, `beta * c0`'s Karatsuba pieces |
| C3c | 546 | next round | `|as|` in x8, `alpha * inner`'s Karatsuba pieces in registers, `beta * c0`'s pieces |
| C4 | 181 | `afterRoundsOf` | the rounds done, `|as|` at 0x170, `f` at 0x1d8 |
| C5 / C11 | 620 / 1466 | `nonFinalBody` / `finalBody` | `Sub`: `Subspace::new` at 0x220, `μ`, block length, leaf words, `JAt`, `LvlAt` |
| C6 | 734 | `afterReads` | `NF`: the reads (`ReadsAt`), `Cf1`, `RpAt`, `JAt`, `LvlAt` |
| C7 | 799 | `batchedRest k b` | `b` in x8/x27, the counters x23, x10, x12, the cursors x30, x29, x7 (`CursAt`) |
| C7a | 885 | `batchedRest (k+1)` | `what` (owned, at x18), `v = fold_row + correction` in x9/x24 tied by `batchedStep`, `b` in slots, the cursors in slots |
| C8 | 919 | `glueRest` | `batched` in x8/x27 |
| C9 / C10 | 976 / 1072 | next level | `Gl` (pushed claims, `next_root`'s words, `80 |glued|`), `lambda * ood`'s pieces (`LamOodAt`), at C10 `lambda^2 * batched`'s (`Lam2BAt`) |
| C10a | 1194 | next level | the level's blocks freed, the next root at `a1`, both Karatsuba groups |
| C12 | 1719 | `afterMerkleOf` | `FN`: `folded` (`FoAt`, at x24), the queries at x26, the words, `2^μ` |
| C13 | 1736 | the checks from `k` | the checks' counters and cursors, checked flag at 0x1b8 |
| C14 | 1804 | `afterChecks` | checked flag in x19, the words freed where checked |
| C15 / C16 | 1899 / 1929 | the glued loop / `residualRest` | `Term`: `tail` (capacity `μ`), the point at 0x2a8, queries pointer at 0x1d0, `w0` / `w` |
| `D0` to `D3`, `M` | 1556, 1561, 1569, 1571, 1326 | `Res` | `Dr`: the pilot's `Mid` with the blocks `rem` still to free, `GlOk` |
| `XC`, `XS`, `X` | 1427, 1446, 1449 | `Res` | `derive_config`'s `Err`; more than 512 claims (`AllocPend`); every block freed |

Decisions, and why:
- **C3b moved from 448 to 525, C7a from 871 to 885.** 448 is a call instruction with about 33 live temporaries; 525 is after the inner sum is formed, where the live set is the sum, `alpha`, `beta` and `beta * c0`'s three products. At 871 `fold_row`'s value and the correction are separate; at 885 their sum is formed, so C7a states one value `v`, tied to the Model by `batchedStep … b … = some (b + λ^k v)`, rather than two free ones.
- **Karatsuba pieces, not products.** At C3b, C3c, C9, C10 and C10a the code holds unreduced carry-less products (`clmul` of the low limbs, of the high limbs, of the limbs' sums), which the reduction after the cut combines. A cut that stated only the reduced product would leave live words unstated. `KaraAt` states each piece as `Model.clmul` of the right limbs, at given places (`Pl`: a slot or a register).
- **`NF` uses `Cf1`, not `RF`.** After the reads, 0xa8 holds `high`'s capacity and 0xc8 the OOD point's pointer, so `RF`'s `r` and `f` there would be false. The fuzz caught this.
- **ALLOC in x28 at C6, C7 and C8 only.** At C7a x28 is reused; the fuzz caught the earlier `NF`-wide statement.
- **`folded` lives at x24 with its capacity at 0x128** (`FoAt`), not as a slots `Vec` at 0x0 (the halves' slots, reused).
- **The words' rows are `(ptr, len)`** (`SliceE`: pointer at 0, length at 8).
- **Capacities stated exactly where a free uses them.** `JAt` states 0x40 = 8 × the inverses' capacity (the size their drop frees). `Term` states `tail`'s capacity as `μ` (freed with `16 μ`) and the queries' capacity as their count in x27. `FN` states the queries' capacity as their count. No free in the function has an immediate size: every `deallocate`'s size is computed from a capacity (the listing pass over the 42 sites found none constant), so rule 17's `cap = constant` case does not arise.
- **No top bound at the exits** (rule 18 decision, after the freeze). `Dr` and `XSAt` stated `h.list.hi ≤ τ + vsoP` (and `XSAt` `≤ τ + allocP (16 n)`). From every exit cut on, the code only frees (the listing from 1326 to 1465 and from 1556 to 1593 has no call but `deallocate`, 12 sites), so no stop follows, and `VsoC`'s post at drift 0 with `live' = live` needs no bound (`PostRel`'s second conjunct is vacuous). The bound was neither soundness nor `BoolVerdict` work, only a proof obligation each part reaching an exit would have had to carry, so it is dropped rather than split; `Dr`'s allocator is `Mid`'s `HeapSt`. Python: `dr` and `cut_xs` drop the check.
- **The halves and `high` in `Gl` are existential** (`∃ hv`, `∃ hi`): only their headers (freed later) are read after the glue, never their values.

### Rule 17: the liveness pass

The rule says a cut states every word the next part reads, checked mechanically. I ran F's liveness tool `campaign/faithful/contract-fuzz/liveness.py`, cherry-picked from `7773986349` (it touched only that file), with three fixes:
- **The `sp` delta along the CFG.** It now propagates the delta along the CFG from the entry, not in listing order, which went wrong after the epilogue at 1464.
- **The listing's last bracket.** The parse strips the trailing `]` of the last instruction.
- **Hooks.** `analyse` takes `arity` (the argument registers each callee reads), `callmem` (frame bytes a call kills or reads through a pointer) and `noreturn` (calls with no successor).

`liveness_arity.py` computes each callee's arity bottom-up over the call graph, from the callee's own template's entry liveness. It resolves a name through the caller's own `Link` block, because `fromElemGlobal` names different functions in different callers. A cycle or a missing template counts as all eight arguments. It models frame pointers passed to callees with the `SRET` and `PTRIN` tables, and reports any it does not model: there are none in VSO. Panics and `halt` are no-return, so their arguments are not live.

`whir2_live.py` takes the liveness at each cut label. It compares every live register and every frame slot loaded before its next store with the words the cut's Python twin read on some visit. A recording proxy in `whir2_cuts.wrap` dumps these reads to `$W2STATED.<pid>`. The result is in `run_ww2_live_2201.log`: every live word is stated or dead on purpose. The words dead on purpose:
- **x8 or x25 at the exits** (`D0` to `D3`, `M`, `XC`, `XS`, `X`): the error payload returned in `a1`, which `VsoPost` does not state (section 2).
- **0x308 and 0x310 at C11 to C14**: the payload of the `None` that `vec![None; μ]` (`fromElemGlobal`, 1809) copies whole; only the copies' tags are read back.
- **0x1c0 and 0x1e8 at C15 and C16**: the words' pointer and capacity, already freed at 1800 where checked. They are read only on the unchecked branch at 2026, which `0x1b8 = 1` (stated) excludes.

`D0` is not visited on the fixtures (section 6), so it has no recorded reads. Its liveness row lists what its predicate (`D0At`, the pilot's `Mid` with `rem`) must cover, and the pilot's drop proof reads exactly those words.

`A19MleGoal`'s point (1937) is a call site, not a cut. There the statement is the callee's `Pre`, not the live set.

## 4. The part goals

`Parts.lean` follows `Keccak/Open/Parts.lean`. Each part is a `def AkGoal : Prop` in continuation form: from the cut's state at its pc, given a continuation from each cut it may reach, the run is total (`AtV`, `rvIsa.Total`). `Hyp` bundles what every goal assumes:
- the context's environment;
- `Fx`, the template at `i`, its links, the image's allocator, every callee's contract from the map's section 7 at one need `n`, and room for the 0x380-byte frame plus `n`;
- the entry's facts (`Entry`, as `VsoC` gives them);
- the stop continuation (`Stops`, `VsoC`'s exact stop).

Loop indices are linked across a goal: `ℓ` to `ℓ + 1`, `j` to `j + 1`, `k` to `k + 1`, with the new claim, `alphas` and `rounds` given. Every other value is universally quantified in the continuation, since the cut's `Rest` pins it.

The pc table is in the module's header. Decisions:
- **A20 is no goal.** The map's A20 (R21, entered at 1311 and 1313; R19, entered at 1488 to 1508) and the joins into A19 (1485, 1944, 1961, 1964, 1996, 2039, 2049, 2050) are error or unchecked paths with no cut. Rule 17 would demand a stated cut at each. The part with the error path runs through the shared code to the next cut instead (section 7 lists, label by label, which part covers it and which code it runs; 1488 and R18's tail are reached from more than one part):
  - A3 to `M`;
  - A8 to `D0`, `D3`, `M`;
  - A15 to `D3`, `D1`, `D2`;
  - A16, A17 and A18 to `D1`, `D2`.

  Their proofs may share a proof-help lemma over the shared code.
- **A9 and A16 have two entries each:** C6 and C7 for A9, C12 and C13 for A16. They are stated as a conjunction.
- **`A19MleGoal`** states that from C16 the run reaches `multilinear_eval`'s call (label 1937) with F's `MultilinearEvalEPre` (`f671125ee2`), the result's slot apart from both slices. Its arguments are `folded[..2^μ]` and `tail`, with the blocks in use those of the allocator's live list. The fuzz checks this at 1937 with cut `w2-mle`.
- **One need `n` for every callee** keeps `Fx` short. The whole-function theorem takes the maximum, since each callee contract weakens to a larger need.
- **The epilogue** (from `X` at 1449 to the return) is in the whole-function theorem, as the map says.

## 5. The callees' statements

- **`ReadOodC`** is `ContractXTH`, owning nothing. `ReadOodPost` is two-sided over `Model.readOodRust vars 15`. On `some` it gives `Ok((z, v))` with `z`'s buffer fresh (capacity `vars`) and the transcript at the Model's state. On `none` it gives the `Err` niche, a variant's discriminant at `Err.f0` (`ErrWordOk`, round 2), the live set unchanged, and `¬ readOodFail`. It stops only without `Room` for `readOodP` or at `readOodFail` (the grind's, the samples' or the value's `next_scalar` panic). `bits = 15` is fixed, because both call sites constant-propagate it.
- **`NovelEvalC`** is `ScopedXTH`. Where `novelEvalRust` has a value, it is in `a0`, `a1`. It stops only without `Room` for `novelP` or where the Model is `none` (`novel_basis`'s assertion).
- **`GluedEvalC`** is `ScopedXTH` with an `sret` slot apart from the weight and from a nonempty point. It gives the Model's `Option E` in the slot, and `none` only without a panic and with a variant's discriminant at `Err.f0` (`ErrWordOk`, round 2). It stops only without `Room` for `gluedP` or at `gluedFail` (`eq_eval`'s assertion).
- **`Closure1C`** is `ScopedXTH` over the closure's environment (claims, count, `&scales`). Where `basisRust` has a value, it is in `a0`, `a1`. It stops only without `Room` for `closure1P` or where `basisRust` is `none`.

## 6. Python coverage and fuzz evidence

Each Lean cut has one Python function in `whir2_cuts.py`, checking its conjuncts in the Lean's order and naming the first that fails. The table pairs each Lean component with its Python twin:

| Lean | Python |
| --- | --- |
| `Fr` | `fr` |
| `ArgsE`, `Args` | `args_e`, `args` |
| `ValsAt` | `vals` |
| `ScAt` | `sc` |
| `CfAt` | `cf` |
| `Cf1` | `cf1` |
| `LcAt` | `lc` |
| `RdAt` | `rd` |
| `Hp` | `hp` |
| `Tr` | `tr` |
| `Kp` | `kp` |
| `RF` | `rf` |
| `RpAt` | `rp` |
| `JAt` | `jcopy` |
| `LvlAt` | `lvl` |
| `KaraAt` | `kara_sl` |
| `BetaC0At` | `bc0` |
| `LamOodAt` | `lam_ood` |
| `Lam2BAt` | `kara_ok` |
| `CursAt` | `curs` |
| `RoundIn` | `round_in` |
| `Sub` | `sub_common` |
| `ReadsAt` | `reads_at` |
| `NF` | `nf` |
| `Gl` | `gl` |
| `FN` and `FoAt` | `fn` |
| `Term` | `term` |
| `Dr` | `dr` |
| `GlOk` | `gl_ok` |
| `Res` (`ResOk`, `ResErr`) | `res` |
| each `CkAt` | `cut_ck` |

The Model values come from `whir2.py`'s `vso_ref`, a definition-by-definition port of `verifyStackedOpeningRust`. Three conjunct kinds are checked through the Model record rather than by a separate test:
- the `Rest` conjuncts, checked by the transcript and the values at the cut matching the port's state at that point;
- the `(k = 0 → b = 0)` of C7, through the port's `bsteps[0] = ZERO` and x8/x27 checked at every `k`;
- C7a's `batchedStep` equation, through the port's `fcs[k]`, computed by the same formula.

The counters x23 at C7, 0x1b8 at C7a and x21 at C13 define `k`, and every other `k`-dependent conjunct is checked against that `k`.

Commands, from `campaign/faithful/contract-fuzz`:

```
W2STATED=$S/stated timeout 10000 python3 -I capture.py --mode contracts --contracts whir2 $(cutargs) --flips 1 --seed 2201 --jobs 8 $W/*.words
python3 -I whir2_live.py $S/stated
```

Here `$W` is the 36 fixtures and `cutargs` is every name of `ALL_CUTS`.

The results:
- **`run_ww2_vso_2201.log`** (seed 2201, `--flips 1`, 36 fixtures, 72 runs). It checked 2622 calls with 0 failures, 0 shadow or ABI errors and 0 cut failures. By contract: `VsoC` 13 calls, `ReadOodC` 75, `NovelEvalC` 2472, `GluedEvalC` 50, `Closure1C` 12. Of the 13 VSO calls, 12 have the Model `some` and one `none` (a flipped proof). Per run, the cuts held: C3 to C3c 13 to 18 times, C7 and C7a 89 to 290, C13 22 to 42, the others once to four times, `w2-mle` once.
- **`run_ww2_live_2201.log`**: the rule 17 check over that run's recorded reads. Every live word is stated or dead on purpose (rc 0).

The mutations (`--mutate NAME --flips 1 --seed 2202`, five fixtures: `hint-rate4`, `heapbuf-dyn-rate2`, `match-arms-rate3`, `hint-rate4-flip`, `chain4-rate1-trunc`):

| mutation | touches | log | result |
| --- | --- | --- | --- |
| `w2-pre-claims-len` | a Pre (`VsoPre`'s claims slice one claim longer) | `run_ww2_vso_mut_w2-pre-claims-len_2202.log` | caught: 5 `Pre FAILED` (each call), 1276 cut failures |
| `w2-stop-room` | a stop (its `Room` term `vsoP` zero) | `run_ww2_vso_mut_w2-stop-room_2202.log` | caught: 4 `peak above P 0` |
| `w2-res-swap` | an error cut (`Res` at `M`, `D1` to `D3`, `XC`, `X`) | `run_ww2_vso_mut_w2-res-swap_2202.log` | caught: 29 cut failures (`Res: Ok where the Model is none`) |
| `w2-c4-alphas` | a cut (C4 one alpha short) | `run_ww2_vso_mut_w2-c4-alphas_2202.log` | caught: 10 cut failures |
| `w2-pre-root-apart`, `w2-stop-nofail`, `w2-xs-tag`, `w2-novel-p`, `w2-glued-fail` | a weakened Pre, a weakened stop, `XS`, two callee checks | their `run_ww2_vso_mut_*_2202.log` | not caught by the fixtures (all five are caught by the harness below), 0 failures: each weakens a check whose failing case the fixtures never produce (an overlapping root, a stop, more than 512 claims, a `novel_eval` near the heap's end, a glued length mismatch) |

The first five weakenings are kept as evidence of what the fixtures do not reach. The three strengthening controls that replace them (`w2-pre-claims-len`, `w2-stop-room`, `w2-res-swap`) show that the Pre, the stop and the error cuts' checks run.

### The random-state harness (`fuzz_vso.py`, after the freeze)

The fixtures left whole paths unvisited and five weakening mutations uncaught, so `fuzz_vso.py` runs a fixture to `verify_stacked_opening`'s entry under `capture.Cap` and perturbs the entry state there, image and shadow heap together, before the call runs under every whir2 contract and cut. The perturbations: `trunc` (the stream cut short, half the time within its last 96 words), `flip` (a bit of the stream or a proof block), `unchecked`, `ground` (the sponge's cached squeeze set), `noroom` (a filler leaving a small gap at the top), `full` (every hole taken but a gap below `16 n`), `xs` (513 to 699 claims), `xc` (another `log_n` or rate), `claimlen` (a claim's point one shorter or longer: a Model failure with room to spare), `frag` (small holes), and `root` (F3, WFcommon rule 16: the caller's 32-byte root on the stack touching the transcript on either side, in a block carved from a hole touching a proof block or the claims on either side, in a fresh block, or over the transcript or the `Proof`, which `VsoPre` must refuse). `VsoC`'s only written regions are the transcript, the heap and its result register, so the root is the one caller region placed. A case whose `Pre` is refused binds nothing and is tallied apart.

`run_ww2_fuzz_vso_3102.log` (600 cases, six fixtures) was the run at the pause: 0 failures, but 1964, 1996 and 1503 unvisited and `D0` without recorded reads. `run_ww2_fuzz_vso_3101.log` is the first run, before the statement changes below: its 171 failures are the three false statements and harness cases whose `Pre` was refused.

**The kind `badrow`** (after the pause) reaches 1964, a final-level check's mismatch. No edit of the entry state can: the final level is never level 0 (every `(log_n, rate)` `derive_config` accepts gives at least two levels), so its root is the previous level's `next_root`, absorbed in the transcript, and a wrong row would need a Merkle tree the harness cannot forge. A cheating prover can build one, so the path is live. The harness stands in for that prover by editing the shadow. The Model's port sees the final level's first opened row with one bit flipped, through a wrapper on `merkle_ref` (the port's final `merkle_ref` call, the config's level count less one). The emulator's memory gets the same flip right after the code's `merkle` returns (label 1714, after the capture's return processing). From there the code and the port agree, and every cut after C12 is checked against the port's record of the wrong row.

**The rerun** (the brief's order, item 1): `W2STATED=$S/stated/st timeout 7200 python3 -I fuzz_vso.py 720 3104 --jobs 24 <the six fixtures>` gives `run_ww2_fuzz_vso_3104.log`, last line `summary: 720 cases, 0 failures, mutations -`. Then `python3 -I whir2_live.py $S/stated/st` (on L's consolidated `liveness.py` from faithful `0a098b9bdd`, through `liveness_arity.opts_of`: the callee arities as counts, `SRET` and `PTRIN` as `--out` and `--arg` with `--frame`, `--obj 0x1f0:24` for `scales`' header, which closure 1 reads through its environment; this adds `0x200`, `scales`' length, to C2 to C14's live sets, and every cut states it) gives `run_ww2_live_3104.log`, last lines `result: every live word stated or dead on purpose` and `rc=0`. The rerun checked:
- every cut against its twin;
- every cut's live words against the twin's recorded reads, the three changed cuts (`XSAt`, `XAt`, `D3At`) included;
- `D0`'s 39 live words, now stated on 40 visits (`x25` dead on purpose).

Visits with `Pre` held:
- the stop at 2078 68 times, and in a callee 91;
- `XS` 73, `XC` 69, `D0` 40, C14 unchecked 62;
- the labels without a cut: 1311 35, 1313 84, 1488 7, 1490 5, 1494 5, 1508 30, 1485 5, 1944 2, 1961 61, **1964 52** (`badrow`: `Err 19`, `WhirFinalQuery`), 2039 227, 2049 227, 2050 232.

1503 and 1996 are not visited: both are dead by the Model's facts (map section 10, and section 7 below). `Pre` refused 24 cases, all `root` over the transcript or the `Proof`, some combined with another kind.

**Twins that checked a join** (found while adding `badrow`). Labels 1427 and 1446 are A22's entries from A1 (`XC`, `XS`), but they are also on the run from `M`: 1426 falls through to 1427, and 1446 is where the call at 1445 returns. So every exit visited them. `XCAt`'s `deriveConfigRust = none` and `XSAt`'s `512 < n` and `x9 = 29` hold only on the entry. The twins checked a mix at those visits, and `cut_xc` never checked the config conjunct. Now:
- each twin returns at once where its entry's condition fails (the Model's config is `some`, or `n ≤ 512`);
- `cut_xc` checks `deriveConfigRust = none`;
- `cut_xs` checks `512 < n` and `AllocPend`'s memory part (the free list and `used = h.used + 16 n` against the shadow), which it skipped before.

The Lean statements were right: the goals use `XCAt` and `XSAt` only as A22's entries (`A1Goal`'s continuations), and A22's run from `M` passes both labels without a cut. The visit counts `w2-xc` and `w2-xs` still count every pass. The entries are `XC entry` and `XS entry`.

### Statement changes from the harness

- **`XSAt`'s `Args` (false).** Before: `Fr X r M ∧ Args X M ∧ …`, `Args` stating `0x100 = a0` and `0x120` the allocator's static. Counterexample: any `n > 512` (`hint-rate4`, `n 689`): labels 53 to 61 jump to 1446 before labels 144, 145 store those slots (`0x100` held `0xa0002008`). After: `ArgsE` (`0xe0 = a1`, `0xf8 = a2`, `0x110 = a5`, `0xf0 = 16 n`, stored by label 23) and `Args := ArgsE X M ∧ 0x100 = a0 ∧ 0x120 = heap`; `XSAt` takes `ArgsE`. Python: `args_e`, `args`.
- **`XAt`'s `x22` (false).** Before: `∃ v8, Dr X [] v8 (r .x9) (r .x9) (r .x9) r M`. On the `XS` and `XC` paths `x22` is not the result. After: `∃ v8 v22, Dr X [] v8 (r .x9) v22 (r .x9) r M` (1449 reads `x9` only; `x22` is restored at 1458).
- **`D3At`'s `x9` (false).** Before: `∃ v8, Dr X (…) v8 (r .x22) (r .x22) (r .x22) r M`. Counterexample: `fibonacci-rate4` truncated (A15's read fails at 1477 with `x9 = -1`, then 1488, 1489 to 1571). After: `∃ v8 v9, Dr X (…) v8 v9 (r .x22) (r .x22) r M`.
- **`Res` split (WFcommon rule 18).** Before: `match X.run with | some ((), t') => w = Ok ∧ Tr X M t' | none => w ≠ Ok`. After: `Res := ResOk X w M ∧ ResErr X w`, `ResOk := w = Ok → ∃ t', X.run = some ((), t') ∧ Tr X M t'` (the soundness path), `ResErr := w ≠ Ok → X.run = none` (only `CompleteVerdict` needs it). Equivalent to the old form. `Stops`' doc now says its disjunct (`¬ Room` or `vsoFail`) is `BoolVerdict`-only, discharged per stop site by a named lemma.
- **`Dr` and `XSAt` without a top bound** (rule 18 decision, section 3): a strengthening of nothing a caller uses, dropped rather than split. `dr` and `cut_xs` drop the check.
- **`whir2.py`'s `w2-glued-fail`** was a strengthening (the snap's `fail` also under the mutation); it now drops the failure (`… and 'w2-glued-fail' not in MUT`), a weakening as listed.

### The five mutations

| mutation | log | result |
| --- | --- | --- |
| `w2-glued-fail` | `run_ww2_fuzz_glued_mut_w2-glued-fail_4101.log` (`fuzz_whir.py glued`, unmutated `run_ww2_fuzz_glued_4101.log` 0 failures) | caught: 897 stop failures |
| `w2-novel-p` | `run_ww2_fuzz_novel_mut_w2-novel-p_4102.log` (`fuzz_whir.py novel`, fragmented heaps; unmutated `run_ww2_fuzz_novel_4102.log` 0 failures) | caught: 390 failures (peak above P) |
| `w2-pre-root-apart` | `run_ww2_fuzz_vso_mut_w2-pre-root-apart_3105.log` (`VSO_ROOT='over transcript'`, `--kinds root`, four fixtures, seed 3105; the first run with 4 cases is `…_3103.log`) | caught: 82 failures in 100 cases (17 refused by the unmutated part of `VsoPre`, the root also meeting the `Proof` or a proof block; of the 83 bound, 82 caught: the root overwritten through the transcript, `VsoC` post `not Ok where the Model is some`, C2 `LcAt: the root at a1`) |
| `w2-stop-nofail` | `run_ww2_fuzz_vso_mut_w2-stop-nofail_3105.log` (`--kinds claimlen`, four fixtures, seed 3105; the first run with 4 cases is `…_3103.log`) | caught: 100 failures in 100 cases (`eq_eval`'s assertion halts with Room, `stops with Room ... and no Model failure`) |
| `w2-xs-tag` | `run_ww2_fuzz_vso_mut_w2-xs-tag_3105.log` (`--kinds xs`, four fixtures, seed 3105; the first run with 4 cases is `…_3103.log`) | caught: 100 failures in 100 cases (`XSAt: x9 = 29`) |

## 7. What to look at hardest

- **Statement faithfulness.** The rests in `Tails.lean` are copied from `whirLevelsRust` and checked by `rfl` composition (`whirLevels_cons`). A cut's `Rest` is only as good as the claim that its fragment is the right one: compare each cut's rest with the Model at its label.
- **`Gl`'s `glued`.** `Gl` takes `s.glued ++ pushed`, and C10 passes `glued' ⟨0, [], [], []⟩ …` for the two pushes. Check that this is the Model's order.
- **A20's labels and the joins into A19, part by part.** There is no A20 goal and A19's goal starts only at C16. Each label below is covered by the part whose run branches to it; that part's run goes on through the shared code to the cut named. The sources were read off the template's CFG (the conditional or jump at each source label); the targets by reachability to the first cut.

  | Label | Entered from | Covered by | Runs | Reaches |
  | --- | --- | --- | --- | --- |
  | 1311 | 312 (`next_scalars`' `Err`) | A3 | 1311, 1312, then 1325 | `M` |
  | 1313 | 341 (`grind_check`'s `Err`) | A3 | 1313 to 1325 | `M` |
  | 1488 | 628 (A8's first read) and 1477 (A15's first read) | A8 and A15 | 1488, 1489 | `D3` (1571) |
  | 1490 | 653 | A8 | 1490 to 1493 | `D0` |
  | 1494 | 665 | A8 | 1494 to 1497, then 1545 to 1555 | `D0` |
  | 1498 | 673 | A8 | 1498 to 1502, then 1534 to 1555 | `D0` |
  | 1503 | 692 | A8 | 1503 to 1507, then 1533 to 1555 | `D0` (dead by the Model: map section 10) |
  | 1508 | 729 | A8 | 1508 to 1555 | `D0` |
  | 1485 | 1484 (fall-through, A15's second read) | A15 | 1485 to 1487, then 2050 to 2053 | `D1`, `D2` |
  | 1944 | 1827 (`sumcheck`'s `Err`) | A17 | 1944 to 1960, then 2027 to 2053 | `D1`, `D2` |
  | 1961 | 1845 (unchecked) | A17 | 1961 to 1963, then 2015 to 2053 | `D1`, `D2` |
  | 1964 | 1764, 1765 (a check's mismatch) | A16 | 1964 to 1980, then 2027 to 2053 | `D1`, `D2` |
  | 1996 | 1919 (`evaluate`'s `Err`) | A18 | 1996 to 2053 | `D1`, `D2` (dead by the Model: map section 10) |
  | 2039 | 1786 (A15's stub), 1960 (A17's path from 1944), 2026, 2028, 2038 (R18 itself) | A15, and every part whose run passes 2026 to 2038 (A16, A17, A18, A19: C16's run is 1929 to 1943, 1981 to 1995, 1999 to 2053) | 2039 to 2053 | `D1`, `D2` |
  | 2049 | 1782 (A15's stub), 2039, 2048 | A15, and every part through 2039 | 2049 to 2053 | `D1`, `D2` |
  | 2050 | 1487 (A15), 2049 | A15, and every part through 2049 | 2050 to 2053 | `D1`, `D2` |

  So the labels are not each reached from one part. 1311 and 1313 are A3's alone, and 1490 to 1508 are A8's alone. 1488 is reached from A8 and from A15, but it is two instructions (a drop's test and a jump to 1571). R18's tail from 2039 to 2053 (15 instructions, and from 2027 for A16, A17's 1944 and A18, A19, the drops of `queries` and `folded`'s test, ending at 1561 or 1569) is run by A15, A16, A17, A18 and A19. These are not proved twice as goals: each part states only its own cuts, and the shared tail is one proof-help lemma (from 2039, 2049 or 2050 with the state the three entries share, to `D1` or `D2`), which each part's proof applies. If a reviewer prefers a goal there, a cut at 2039 needs a stated predicate, and rule 17 then applies to it. The harness (section 6) visits every row but 1503 and 1996, which are dead by the Model's facts (map section 10: 1503 needs `μ + r ≥ 64`, 1996 a glued point of the wrong length, both refuted by `deriveConfigRust`'s facts); A8 and A18 may refute those branches or run them. 1964 is live (a cheating prover's tree over a wrong row reaches it) and the harness's `badrow` kind visits it.
- **`Fx`'s single need `n`** (section 4).
- **The words dead on purpose** (section 3), especially 0x1c0/0x1e8 at C15/C16. That argument rests on the stated `0x1b8 = 1` and on 2026 being the only reader.

## 8. Open questions

- The `Err` payload: closed. `MerkleC` and `SumcheckC` carry `ErrWordOk` since faithful `3a02cf9178` (T4), merged here; `DeriveConfigC` and `SampleQueriesC` carry it since round 3 (section 11, Q4). `Fx` has no named hypothesis left. The census there lists every contract concerned.
- `vsoFail → vsoRun = none` (a panic predicate holds only where the Model fails) is not proved: every callee `Fail` implies its own Model `none`, so it holds by construction, but nothing in the contract needs it. The caller (`walk`) will need `¬ vsoFail` on decodable input (`BoolVerdict`, rule 18), proved from the callees' unreachability lemmas (`not_vkFail`'s pattern for the grinds).
- VSO's `total_image` discharges `Fx.hMk` by `Transcript.Merkle.total_image` (faithful `11f5f948cf`, merged here), at need `GenF.Needs.Verifier.Transcript.Transcript.Merkle` or more.
- After the merge of W2 and B: one shared `Then` for `Tails.lean`'s and `wb2`'s `VerifyBusBalance/Defs.lean`'s (the coordinator's dedup note).
- Whether the whole-function theorem wants `XS`'s `512 < n` as a cut conjunct (as now) or derived from the branch. The fixtures never reach `XS`.
- Whether A19's tail (2039 to 2053), proved inside A15 to A18's error runs, should become its own goal with a cut. This would mean adding predicates at the joins.

## 9. How the cuts meet T's and L's interfaces

- **T's `7bdf1dd6e7` (`Shared/Lemmas/TranscriptStep.lean`).** Its `next_scalar` and `sample` step lemmas take `TranscriptAtH env m tr t bs` at the inlined site. The inlined samples are `alpha` and `beta` in A3 (s12, s13 duplex) and `lambda` in A8 (s34). The cuts before them give `TranscriptAtH env M (X.regs .x10) t' X.bs` (`Tr`, with `proofAddr` kept) and the transcript pointer in x25 (`Kp`, `r .x25 = X.regs .x10`), at C3 for A3 and C5 for A8. So T's lemmas apply with `tr = r .x25` directly, and their result state is the `t'` of the next cut, C3a or C6.
- **L's `5fcfe2f88f` (`Auto/SiteGrow.lean`, `GrowSpecT.siteHdr`).** It wants the caller's header at `a` in one `GrowHdr`: `x10 = a`, capacity `hdrCap` at `a`, pointer `hdrPtr` at `a + 8`, element size `s`, new capacity `n`, the old buffer in `own`. Its write set is `GrowHdrW`, the header's two words. The grow sites map to headers as follows:

  | site | grows | header |
  | --- | --- | --- |
  | s27 | `alphas` (A5) | `sp + 0x260` |
  | s28 | `rounds` (A6) | `sp + 0x290` |
  | s62, s63 | `glued` (A11, A12) | `sp + 0x278` |

  The cuts give each header as a `Vec` at its slot:
  - `LcAt`'s `EVecAtH M (X.at_ 0x260)` and `VecAtH … (X.at_ 0x278)`;
  - `RdAt`'s `PVecAtH … (X.at_ 0x290)`.

  These state capacity, pointer and length at offsets 0, 8 and 16 (`VecAtH`'s layout), which are `hdrCap` and `hdrPtr`. The old buffer's blocks are in `own` through `Hp`'s `lv.Perm (own ++ X.live)`, as `siteHdr`'s `HdrOk` asks. `GrowHdrW` keeps every other word, so the next cut's frame (`FrameW` over the entry's write set) follows.

## 10. Round 2: the review's findings and the fixes

The review (`review-ww2-statements.md`'s findings, at `54b5289808`) asked for B1, B2, a decision on M1, M2's placement and mutation, and the minors. The coordinator decided each; this section says what changed and why. The parts that consume `D1` or `Res` stayed paused; A2 (from C2 to C3, neither) went on and is proved (`PA2.lean`, `a2_proof`, axioms `propext`, `Classical.choice`, `Quot.sound`; no heartbeat raise).

**B1, `D1At` false on the final level.** `D1` (1561) is entered from `D0` (1556 to 1560, `x11`, `x13` loaded from slots `0x0`, `0x128`) and from the final level at 2052, 2053, where `x11` is `folded`'s pointer (`x24`) while slot `0x0` still holds a freed level's halves. `D1At` is now stated over the registers, as the review proposed: `∃ v8 v22, Dr X (vecBlocks (r .x13) (r .x11) (r .x13 <<< 4) ++ (blkS … 0x220 0x228 3 ++ (blkJ … ++ blocks …))) v8 (r .x9) v22 (r .x9) r M ∧ GlOk X M ∧ r .x13 ≠ 0`. `cut_d1` already built the block from `(x11, x13)`; it now checks exactly these conjuncts (it never read the slots, which is why the old statement passed it). A21's `D0` branch reaches the new `D1` with the slots' values in `x11`, `x13`. Rule 17's method (m5) changed with it: see below.

**B2, the forwarded `Err` word.** On eleven paths VSO's result word is a callee's `Err.f0` payload. `Shared/Repr/Result.lean` now has `errVariants` (one past `VerifierError::BytecodeShape`'s index, from `GenF.Layouts`: 31) and `ErrWordOk m a := (m.getMem a).toNat < errVariants`, with `ErrWordOk.ne_ok` (such a word is not `Ok`'s niche `2^64 - 1`). `ReadOodPost`'s and `GluedEvalC`'s `none` arms gain `ErrWordOk` at the slot's `Err.f0`; their twins check it through the `ResultE`/`ResultVecEE` slot as before (the payloads seen are small discriminants). Until `MerkleC`, `SumcheckC` (T) and `DeriveConfigC`, `SampleQueriesC` (W1) carry it, `Parts.lean` defines `MerkleEC`, `SumcheckEC`, `DeriveConfigEC`, `SampleQueriesEC` (each the contract verbatim with `ErrWordOk` added to its `none` arm) and `Fx` takes them as the named fields `eMk`, `eSc`, `eCfg`, `eSq`. When an owner lands the conjunct, its field is discharged by its contract and removed: `eMk` and `eSc` were removed at the merge of faithful `3a02cf9178`, whose `MerkleC` and `SumcheckC` are the `…EC` copies verbatim. `NextScalarsC` pins `StreamExhausted` at `Err.f0` on `wt4`, which VSO will get at the next merge; `grind_check`'s word is its own `a0`.

The census (the payload stated as the bound `ErrWordOk`, an exact code optional, by the coordinator's policy; every contract in `Shared/Contracts`, plus W's own `Whir/Contracts.lean` and `Whir/Callees.lean`, on this branch and on faithful `0a098b9bdd`, `wt4`, `wb2`, `wk3`, `wl1b`, by `scratchpad/tools/census.py` and a read of each hit):

| contract | file:line | track | `Err` payload | where |
| --- | --- | --- | --- | --- |
| `NextScalarsC` (`ResultVecEAt … none`) | `Shared/Contracts/Transcript.lean:166`, `:154` | T | pinned (`StreamExhausted`) on `wt4`; tag only elsewhere | VSO s10, s29, s30, s75 |
| `NextScalarC` | `Shared/Contracts/Transcript.lean:86` | T | done: T's `Err`-word change (frozen, merged by the coordinator after faithful `3dde35d887`); tag only on the branches listed | none in VSO (VSO inlines `next_scalar`) |
| `MerkleC` | `Shared/Contracts/Merkle.lean:78` | T | done: T's change (frozen, merged by the coordinator); tag only on the branches listed | VSO 729, 1718; named hypothesis `eMk` until that reaches this branch, then discharged by `MerkleC` |
| `SumcheckC` | `Shared/Contracts/Sumcheck.lean:79` | T | done: T's change (frozen, merged by the coordinator); tag only on the branches listed | VSO 1827; `eSc` until that reaches this branch |
| `RingSwitchPost` | `Shared/Contracts/RingSwitch.lean:86` | T | tag only (`wt4` only) | not VSO |
| `ConfigPost` (`DeriveConfigC`) | `Whir/Contracts.lean:126` | W1 | tag only, every branch | VSO 97 to 102; `eCfg` |
| `QueriesPost` (`SampleQueriesC`) | `Whir/Contracts.lean:162` | W1 | tag only, every branch | VSO 692, 1704; `eSq` |
| `ReadOodPost` (`ReadOodC`) | `Shared/Contracts/Whir.lean:48` | W2 | pinned (this round) | VSO 665 |
| `GluedEvalC` | `Whir/Callees.lean:151` | W2 | pinned (this round) | VSO 1919 |
| `GrindCheckC` | `Shared/Contracts/Transcript.lean` | T | done: T's change (`2` or `3`, implying the bound); the word is `a0` itself | VSO 341, 673, 1484 |

Contracts whose `Fail` is a Model `none` rather than a named panic predicate (M1's question), on every branch above: `DotStop` (`dotRust`), `EqEvalStop` (`eqEvalRust`), `FoldFail` (`foldRowRust`), `NovelEvalC` (`novelEvalRust`), `Closure1C` (`basisRust`), `LtFail` (`linearTransposeRust`, K), `SumLocal`'s (`atLocalRust`, K), and on `wb2` `Framework`'s (`frameworkRust`) and `VerifyBusBalance`'s (a composite of `eqAbove`, `dotRust` nones, B). Each is the Model of a Rust function that returns no `Result`, so its `none` is a panic and the predicate is exact. The allocator's stops (`Alloc/Hyps.lean`) are allocator failures. The only `Fail` that was a `Result`-returning function's Model `none` was VSO's own (M1). `wb2`'s `VerifyBusBalance/Defs.lean` has a `Then` combinator of the same shape as `Tails.lean`'s, in its own namespace: a candidate for one shared definition later.

**M1, `vsoFail` is now the panic.** `Tails.lean` defines, beside each rest fragment, its panic: `Then m F k t := F t ∨ ∃ a t', m.run t = some (a, t') ∧ k a t'` (the step panics, or returns and the continuation panics), and `terminalFail`, `afterSumcheckFail`, `afterChecksFail`, `checksFail`, `afterMerkleFFail`, `finalBodyFail`, `glueFail`, `afterReadsFail`, `nonFinalBodyFail`, `afterRoundsFail`, `roundFail`, `roundsFail`, `levelsFail`, each following its fragment step by step. A step's panic is its callee's contract stop: `nextScalarsFail` (`next_scalars`, `commit`'s two halves), `grindFail`, `readOodFail`, `sumcheckFail`, `gluedFail`, and the Model `none` of `fold_row`, `novel_eval` and closure 1 (functions without a `Result`). An `Err` (`require`, `derive_config`, `sample_queries`, `merkle`, a check's mismatch, `multilinear_eval`, `WhirNoTerminalLevel`) has no panic; `sample` and `Subspace::new` never fail (round 3, m9). A non-final level's fragments take the next level's panic as `next`, so `levelsFail` is structural over the pairs. `vsoFail t d cs regs` is `cs.length ≤ 512 ∧ ∃ c t₁, sample … ∧ (dot's none ∨ levelsFail … 0 pairs ⟨target, [], [], d⟩ t₁)` (`dot` of equal lengths never fails, but it is the one panic site before the levels). `VsoPost`'s `none` arm is `a0 ≠ Ok ∧ ¬ vsoFail`, so `Post → ¬ Fail` (WFcommon section 3). `ResErr` was `w ≠ Ok → X.run = none ∧ ¬ vsoFail` (split in round 3, m11), and every cut with a `Rest X k t'` gains `PRest X P t' := vsoFail X.t X.d X.cs X.regs ↔ P t'`, `P` the panic of the same fragment from `t'` (wrappers `levelFail`, `nextOf`, `roundsFailOf`, `afterRoundsFailOf`, `batchedRestFail`, `afterMerkleFailOf`; C13's and C15's inline, C16's `False`). A part keeps `PRest` by unfolding one `Then` per step: where the step returns, the callee's Model lemma `Fail t → run t = none` (`FailNone.lean`, round 3; the review's m10: the contracts' `some` arms state no `¬ Fail`) drops the left disjunct. At a stop site, the callee's `Fail` and `PRest` give `vsoFail`; at an `Err` exit, the callee's `¬ Fail` and `PRest` give `¬ vsoFail`. These are `BoolVerdict`-only (rule 18): `PRest` is its own conjunct, and no `Ok`-path conclusion reads it. A2 shows the cost: `prest_round0` (three lines: `levelFail` at the head is `roundsFailOf` at round 0 by `drop_pairs`).

The twin: `vso_ref` raises `Panic` exactly at these sites (it raised `NoneM` at `dot`, the checks' `fold_row`/`novel_eval` nones, closure 1, a glued `Ood` length mismatch, and the batched queries' nones before), `VsoC`'s stop allows a halt only on `panic`, its post refuses a return on `panic`, and `res` checks `ResErr`'s `¬ vsoFail` (an `Err` word only on `err`). `PRest` has no separate twin check: the twin's run is one Model run, so at a reached cut the rest's panic is the run's.

**M2, the root over the claims and the proof's blocks.** `p_root` gains the placements `over claims slice`, `over claim block` (the start of a claim's block of at least 48 bytes, the reviewer's) and `over proof block`, which `VsoPre` must refuse, and three mutations drop the matching conjunct: `rv-pre-root-cb` (the reviewer's: the claims' blocks apart from the root), `rv-pre-root-slice` (the slice), `rv-pre-root-pb` (the proof blocks).

**Minors.** m1: `CfAt`'s `0x88` is now `min |log_inv_rates| |folds|`, what labels 116 to 122 store (the zip's length), in the Lean and the twin. m2: `status.md`'s W2 rows have their contracts, `Fail`s and states; section 8 lists the open questions. m3: the coverage table's `dr` row: `dr` compares the blocks to free by address and size (`cap.live[b][0] == z`), and the entry's blocks by address (`set(cap.live) - rem == live0`), the sizes there being the entry's own; `lv` does not check `LvOk`'s two length equations, which are `deriveConfigRust` facts (the three lists have one length for all 60 pairs it accepts, the review's focus point 3), not checked per visit. m4: `GluedEvalPre`'s slot need not be apart from the weight's blocks `gb`; harmless here (the slot is `sp + 0x2c0`, never in a heap block), and W3's proof of `GluedEvalC` will show whether its last read of `gb` precedes its first write of the slot. m5: rule 17 now asks the Lean.

**Rule 17, against the Lean.** `whir2_live.py` counts a live word as stated when the cut's Lean predicate states it: L's `liveness.mentions` (`r .xN`, `getMem (X.at_ 0xOFF)`, a structural predicate at a slot, with spans for `SubspaceAtH` 6, `VecAtH`, `PVecAtH`, `KVecAtH`, `U64VecAtH` 3), or the register (`r .xN`, `EReg r .xA .xB`, `.rg .xN`, `some .xN`, `r = X.regs`) or the slot's offset (`0xOFF`, `blkS M X.sp A B`) in the text of the predicate and of every definition it names, transitively, over `Cuts.lean` and the drop chain's `Chain.lean`, `Defs.lean`, `Region.lean`. A word dead on purpose is reported as such first, since an existential's binding (`Mid`'s `r .x8 = v8`) reads as a mention. The twin's recorded reads are the cross-check: a line per cut lists the words the Lean states and the twin never read there (B1's shape) and the words the twin read and the Lean does not state.

**Evidence.** From `contract-fuzz`, with the twin above (seed 3106 onwards, the six fixtures of 3104 unless said):
- `run_ww2_fuzz_vso_3106.log` (`W2STATED=$S/ww2r3/stated/st fuzz_vso.py 720 3106 --jobs 24`): `summary: 720 cases, 0 failures`. 78 halts at 2078 and 100 in a callee. The 78 are the inlined allocation failure's `halt` (from 34, 159, 203; the map's R25), reached by the `full` and `noroom` kinds, some with the Model `ok`: `¬ Room` stops, not panics (corrected in round 3, review m8). The 100 callee halts (closure 1's `eq_eval` on `claimlen`) are the panics of `vsoFail`; `D1` 248 visits, now against the register form; 1964 51 visits; 1503 and 1996 still unvisited (dead, section 7).
- `run_ww2_live_3106.log` (`whir2_live.py $S/ww2r3/stated/st`, rule 17 against the Lean): `result: every live word stated or dead on purpose`, `rc=0`, and no cross-check line (no word the Lean states that the twin never read, none the reverse).
- `run_ww2_fuzz_vso_root_3107.log` (`--kinds root`, 100 cases, four fixtures): 0 failures; `Pre` refused the new placements every time (`over claim block` 7, `over claims slice` 14, `over proof block` 10).
- The mutations, 100 cases each, `--kinds root` mixing every placement (`…_3108.log`): `rv-pre-root-cb` 8 failures, `w2-pre-root-apart` 9, `rv-pre-root-slice` 0, `rv-pre-root-pb` 0; `w2-stop-nofail` (`--kinds claimlen`) 100 of 100, `w2-xs-tag` (`--kinds xs`) 100 of 100.
- Targeted, `VSO_ROOT` fixed to the mutation's placement, 40 cases (`…_3109.log`): `rv-pre-root-cb` 40 of 40 caught (`C15At: w0 in x19, x20`: the next roots overwrite the claim's point before closure 1 reads it, as the review found); `rv-pre-root-slice` 0 of 9 bound (31 refused by `StackClaimsSliceH`, the root's words garbling a claim's header); `rv-pre-root-pb` 0 of 39 bound.

So no run shows the slice's or the proof blocks' apartness from the root needed: on these fixtures nothing the code read after writing `a1` (at C10a and at the end) lay under the root's 32 bytes; I have not traced which words those placements covered. Both stay in `VsoPre`: the frame argument of the parts after C10a needs every region read later apart from `a1`, and a proof may well read them; they are listed as untested by mutation.

## 11. Round 3: the round-2 review's findings and the fixes

The round-2 review (`review-ww2-statements.md`, "Round 2") found every round-1 item fixed and `vsoFail` exact, and two goals false for want of a ghost length the code bounds-checks (B3, B4). This round fixes them with M3 (closed by the merge `373fe0ce8f`), Q3, Q4 and the minors m8 to m11, in one commit.

**B3, `fold_start` bounded.** `Lv` gains `∀ g ∈ glued, g.foldStart ≤ alphas.length`, right after `LvOk`. Labels 1905 and 1906 compare `|point|` (`x18 = |al ++ tail|`, `Term`) with a claim's `fold_start` and branch to `sliceIndexFail` (2086) when it is larger; with the conjunct, `fold_start ≤ |al| ≤ |al ++ tail|` refutes the branch, so A18 holds on every state its cut admits. It is true at every cut: level 0's head has `glued = []`; C9 and C10 push claims with `fold_start = |al|` (`glued'`); `alphas` only grows. Twin: `lv` checks it at every cut (`Lv: a glued fold_start past |alphas|`). PA2 threads it through unchanged (`c3_of` takes it as `hG`: round 0 keeps `s.alphas` and `s.glued`).

**B4, `|folded|` and `|tail|` pinned.** `FN` gains `F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ`, which A15 has from `NextScalarsC` (the count `finalBody` reads); `Term` gains the same and `tail.length = X.logN - al.length`, which A17 has from `sumcheck` over `replicate μ none`. The review asked for the `folded` fact in `FN` only, but A19 starts at C16, whose predicate is `Term` (no `FN`), and its 1930 test reads `x8 = |folded|` (`FoAt`), so `Term` carries it as well, from C14's `FN` through A17 and A18, which do not touch `folded`. With both, `&folded[..1 << μ]` (1930 to 2110) is in bounds and `multilinear_eval (folded.take 2^μ) tail` is `some` (lengths `2^μ` and `μ`), so 1941 to 1943 (the forwarded tag-only `Err` word) is dead, as the review's alternative (an `ErrWordOk` in F's `MultilinearEvalEC`) would not have needed. Twins: `fn` and `term` check them (`FN: |folded| = 2^mu + f`, `Term: |folded| = 2^mu + f`, `Term: |tail| = mu`). The review's sweep of the other refuted panic stubs (2054 to 2072, 2080, 2092, 2098, 2104, 2117, 2123) needs no new conjunct.

**M3.** Closed by the merge of faithful `3a02cf9178` (`373fe0ce8f`): `NextScalarsC` pins `StreamExhausted` at `Err.f0`, and `MerkleC`, `SumcheckC` carry `ErrWordOk`, so `Fx`'s `eMk`, `eSc` went.

**Q4, `DeriveConfigC` and `SampleQueriesC` carry `ErrWordOk`.** `ConfigPost`'s and `QueriesPost`'s `none` arms gain `ErrWordOk` at `Err.f0` (offset 8), in the policy form (the bound only). W1's proofs discharge it at their one `Err` exit each: `DeriveConfig.err_fin` (`WhirShape`, 16) and `SampleQueries.err_post` (`NotPowerOfTwo`, 1), each two lines (`getMem_setMem_eq`, `decide`); the `some` exits are unchanged. `Fx`'s `eCfg`, `eSq` and the `…EC` definitions are gone: VSO takes the contracts directly, and `Parts.lean` has no named hypothesis left. Twins: `whir.py`'s `DeriveConfigC` and `SampleQueriesC` posts check the word on `Err`, and the mutation `config-err-word` (the bound taken 30 lower, so any word but 0 fails) is caught on every `Err` return.

**Q3, the root's apartness.** Both conjuncts stay (needed to frame `TranscriptAtH` and `StackClaimsSliceH` across the write at `a1` from C10a on; `walk` supplies them, its root a copy in its own frame).
- Proof blocks: `p_root` gains `over late stream`, the review's targeted state: unchecked (so level 0's `merkle` compares no root), the root over the stream's last two scalars, read in the final level after level 0's C10a. `VsoPre` must refuse it; the mutation `rv-pre-root-pb` admits it, and the run then reads the rewritten scalars.
- The claims' slice cannot show in a run. A root over the slice must still let `StackClaimsSliceH` hold at entry, so it may cover only bytes the slice states the root's value for: over a claim's header it would have to equal the bytes it covers (31 of the 40 targeted placements at 3109 broke a header and `StackClaimsSliceH` refused them), and what is left is a claim's value and padding at `+64`, read once at entry, before C10a's first write. The conjunct is needed by the proof, not by any run: closure 1's `Pre` at the terminal asks `StackClaimsSliceH` of the current memory, and the parts frame it across every write at `a1`.

**m8.** Section 10's evidence line is corrected: the 78 halts at 2078 are `¬ Room` stops (the inlined allocation failure's `halt`, reached by `full` and `noroom`, some with the Model `ok`), and only the 100 callee halts are `vsoFail` panics.

**m9.** `Tails.lean`'s header and `afterRoundsFail`'s doc say that `Subspace::new` never fails (`subspaceRootsLoop_isSome`), so the `none => False` arm is dead; section 10's list of `Err`s no longer names it.

**m10, a callee's panic is its Model's `none`.** `FailNone.lean` proves `nextScalar_none_of_fail`, `nextScalars_none_of_fail`, `grindCheck_none_of_fail`, `readOod_none_of_fail`, `roundPoly_none_of_fail`, `sumcheck_none_of_fail` and `glued_none_of_fail` (`F t → m.run t = none`; `gluedFail g x → g.evaluate x = none`), each from `absorb`'s assertion on a ground challenge (`TranscriptStep.run_grounded`, `absorb` with `ground = some _`) or `eqEvalRust`'s length test. A part that keeps `PRest` across a step that returned uses the contrapositive to drop `Then`'s left disjunct. Section 10's sentence that said the contracts gave `¬ Fail` on return is corrected.

**m11, rule 18.** `ResErr` is now `w ≠ Ok → X.run = none` (`CompleteVerdict`'s) and the new `ResNoFail` is `w ≠ Ok → ¬ vsoFail` (`BoolVerdict`'s); `Res := ResOk ∧ ResErr ∧ ResNoFail`. Each part's `PRest` step goes in a named `prest_*` lemma (A2's `prest_round0`), and each stop site's `vsoFail` in a named lemma from the callee's `Fail` and `PRest`; `status.md` row 75 says so. The twin's `res` reports the two halves under their names.

**Evidence.** From `contract-fuzz`, the six fixtures of 3104 unless said (four for the root runs):
- `run_ww2_fuzz_vso_3113.log` (`W2STATED=$S/ww3/stated/st fuzz_vso.py 720 3113 --jobs 16`): `summary: 720 cases, 0 failures`. The new conjuncts are checked at every visit: `Lv`'s `fold_start` bound at every cut (C2 1096, C3 4932, C10 621, C12 259, C13 5077, C14 199, C15 97, C16 97 visits, among others), `FN`'s `|folded|` at C12 to C14, `Term`'s `|folded|` and `|tail|` at C15 and C16. Halts: 73 at 2078 (`¬ Room` stops) and 82 in a callee (`vsoFail`).
- `run_ww2_live_3113.log` (`whir2_live.py $S/ww3/stated/st`): `result: every live word stated or dead on purpose`, `rc=0`, no cross-check line.
- `run_ww2_fuzz_vso_root_3114.log` (`--kinds root`, 100 cases, every placement): 0 failures; `VsoPre` refused every placement over a region (`over late stream` 6 of them).
- `run_ww2_fuzz_vso_late_3115.log` (`VSO_ROOT='over late stream'`, 40 cases): 0 failures; `VsoPre` refused all 40.
- `run_ww2_fuzz_vso_mut_rv-pre-root-pb_3115.log` (the same 40 states, `--mutate rv-pre-root-pb`): `40 failures` of 40. Each run returns `Ok`, and `Tr` fails at `D1` to `D3` and at `VsoC`'s post with `Tr: sponge`: the final level read the scalars that C10a's write at `a1` had replaced, so the transcript's sponge is not the Model's. The proof-block conjunct is now shown needed by mutation.
- W1's contracts with `ErrWordOk` (`fuzz_whir.py`): `run_ww2_fuzz_whir_config_3111.log` (`config 3000 3111`) 3000 cases, 0 failures, 2445 `Err` returns; `run_ww2_fuzz_whir_queries_3111.log` (`queries 3000 3111`) 3000 cases, 0 failures, 805 `Err` returns. With `--mutate config-err-word` (600 cases, seed 3112): `DeriveConfigC` 504 failures, `SampleQueriesC` 129 failures, every `Err` return caught.
- `lake build Rv64mcFaithful` rc 0 (W1's `DeriveConfig`, `SampleQueries` and their images, `FailNone`, `Parts`, `PA2`; `FailNone`'s and `a2_proof`'s axiom pins pass).

## 12. Round 4: two ghost relations the budget stops need (a cut change; `VsoC` unchanged)

The parts' first worker found that `A18Goal` cannot reach `Stops` at `GluedEvalC`'s stop on a `Queries` claim, and checking it showed a wider gap. Both are fixed in `Cuts.lean` only: `Contract.lean` (`VsoPre`, `vsoRun`, `vsoFail`, `VsoPost`, `vsoP`, `VsoC`) is unchanged, and so are `Parts.lean`'s goals but for the cut predicates they name.

**G1, `|alphas|` against the config.** Every cut budget after the rounds is written in `μ = X.logN - |al|` (`readsP`, `freadsP`, `c15P`, `Sub`'s `commonP`, the per-query terms), while `vsoP`'s level terms use `muOf X.logN cfg ℓ = logN - (aBefore cfg ℓ + foldOf cfg ℓ)`. No cut related the two, so at an allocation or callee stop from C5 or C11 on, `δ + request ≤ vsoP` (what turns the allocator's failure into `¬ Room X.τ vsoP`) did not follow from the cut. Now:
- `C2At`: `s.alphas.length = aBefore cfg ℓ`;
- `C3At` and `RoundIn` (so C3a to C3c): `al.length = aBefore cfg ℓ + j`;
- `C4At`, `Sub` (C5, C11), `NF` (C6 to C8), `Gl` (C9, C10), `C10aAt`, `FN` (C12 to C14), `Term` (C15, C16): `al.length = aBefore cfg ℓ + foldOf cfg ℓ`.
True by construction: level 0 starts with `[]` and `aBefore 0 = 0`; each round appends one alpha; C10a hands `al` on as the next level's `s.alphas`, and `aBefore (ℓ + 1) = aBefore ℓ + f`.

**G2, a `Queries` claim's evaluation against `vsoP`.** At C15, `GluedEvalC` may stop without room for `gluedP g x = subspaceP ml (min |qs| |qw|)` (where `ml = |x|`); `Stops` then needs `c15P + gluedP ≤ vsoP`, and `vsoP`'s `finalP` holds `Σ subspaceP` over `prevOf ℓ`, but no cut said that the claim's `(ml, |qs|)` is an earlier level's `(muOf k, q_k)`. `Lv`'s glued conjunct is now `∀ g ∈ glued, GluedFits X cfg ℓ alphas g`, with `GluedFits` the round-3 `fold_start ≤ |alphas|` and: a `Queries` weight has some `k < ℓ + 1` with `k + 1 < L`, `ml = muOf X.logN cfg k` and `|qs| = q_k`. The bound is `k < ℓ + 1` because `Gl` at C10 and `C10aAt` state `Lv` at level `ℓ` with level `ℓ`'s claim already pushed; `k + 1 < L` makes it `k < ℓ` at the final level, which is `prevOf ℓ` membership, and `subspaceP` grows with `q` (so `min |qs| |qw| ≤ q_k` suffices). True: `glued'` pushes `ml = μ = X.logN - |al|`, which is `muOf ℓ` by G1, and `R.queries`, of length `q_ℓ` by `sample_queries`. The worker's other point, that `vsoFail ↔ gluedSumFail` fails for a `Queries` weight, is not a gap: that stop is `¬ Room` only, which is `Stops`' other disjunct.

**Kept proofs.** `PA2.lean` threads C2's new conjunct into C3's (`c3_of` takes `hAl`; `hG`'s type is now `GluedFits`); `PA19.lean` (A19Mle) builds unchanged (`Term`'s new last conjunct is cleared by its pattern); A21 and A22 (`PDrops.lean`, finished meanwhile, committed after this change) build against the new cuts. A3 to A6 (in progress) take the new conjuncts; A18, the part that found the gap, and A1 were held until this round settles.

**Why rounds 1 to 3 and the fuzz missed it.** Both are ghost relations among the cut's own parameters (`al`, `glued`, `cfg`) that no instruction reads and no Model step needs: they matter only to the budget arithmetic at a stop site, where `Stops`' disjunct `¬ Room X.τ vsoP` must follow from the cut's facts. Rule 17's liveness asks only that every live machine word be stated; the twins check only that what is stated is true at every visit (truth, not sufficiency); and the fuzz's stop check tests the contract's `vsoP` against the image's real peak, which is right, never whether a cut's own `δ` relates to `vsoP` through stated facts. The reviews checked each goal's `Ok` path and refuted stubs against the listing, and the budgets at the cuts, but not the derivation from each cut to each stop site's disjunct.

**Proposed WFcommon addition** (one line, under the cut-review rules): "For every stop site a part can reach, check that the `Stops` disjunct (`¬ Room` at the contract's peak, or the panic) is derivable from the facts its cut states, not only true at the image: write the site's `δ + request ≤ P` (or `Fail`) chain in the defence."

**Twins and mutations.** `whir2_cuts.py`: `al_eq` checks G1 at C2, C3, `RoundIn`, C4, `Sub`, `NF`, `Gl`, C10a, `FN`, `Term` against the Model's record (`|alphas|` there, `aBefore` from the config); `glued_fits` checks G2 in `lv` at every cut. Mutations: `w2-c4-al-off` (C4 expects `aBefore + f + 1`) and `w2-glued-k-strict` (`k < ℓ`, refuted where level `ℓ`'s claim is in `glued`: C10, C10a).

**The budget mode.** `fuzz_vso.py --kinds stopsite` runs each case twice. A probe run takes every free hole at the entry but a large top gap and records the heap's top at every cut visit and its peak so far; the case then picks a C5, C11 or C15 visit and a top gap between the peak at that visit and the next higher peak, so the second run stops without room in the part after it. The summary names, for each halt, the last cut visited and the function in flight (`stop after <cut>, in <module>`). `VsoC`'s stop allows a halt only where `Room` fails for `vsoP`. A C15 target never has a window: after C15 the heap's top stays below its earlier peak (on `chain1000-rate3`, `hash-slices-rate1` and `fibonacci-rate4`, by 2 to 2.6 KB), because first fit reuses the blocks the sumcheck freed, so no entry layout of these fixtures stops at `GluedEvalC`. The proof must still cover that stop, so its arithmetic is checked as stated, by a new twin `stop_budget` at every C5, C11 and C15 visit, using only the cut's facts: `μ = logN - |al|` is the level's (G1), `readsP` (C5) and `freadsP` (C11) are at most `vsoP`, and for each `Queries` claim the `k` that `GluedFits` names is below `ℓ` (`prevOf`) and `c15P + subspaceP (muOf k) q_k ≤ vsoP` (G2). This is the chain A18 will write.

**Evidence.** All logs in `contract-fuzz/`.
- `run_ww2_fuzz_vso_4113.log`: the main fuzz, 720 cases over all kinds, 0 failures; the new twins (`al_eq`, `glued_fits`, `stop_budget`) held at every visit, `stop_budget` at 630 C5, 257 C11 and 162 (C15, `Queries` claim) visits.
- `run_ww2_fuzz_vso_stopsite_4114.log`: the budget mode, 96 cases over the 12 honest fixtures, 0 failures; all 96 halt without room in a callee, after C5 (52), C11 (7), within C11's final level after C14 (35) and after C7 (2), each allowed by `VsoC`'s stop.
- `run_ww2_fuzz_vso_mut_w2-c4-al-off_4115.log` and `run_ww2_fuzz_vso_mut_w2-glued-k-strict_4115.log`: 24 of 24 cases caught each, at C4 and at C10 and C10a.
- `run_ww2_capture_cuts_4116.log` and `run_ww2_live_4116.log`: every cut on 4 fixtures, 976 calls, 0 failures; rule 17 liveness rc 0 (G1 and G2 state no machine word, so the stated sets are unchanged).
- `lake build Rv64mcFaithful` rc 0, and `PA2`, `PA19`, `PDrops` rc 0 against the new `Cuts.lean`.

## 13. Round 5: R4-1 to R4-3, and every stop and growth site

Round 4 did not freeze (`review-ww2-statements.md`, "Round 4"). The sweep there found three more relations of G1's class; this round states them and, as asked, sweeps every stop, allocation and growth site of all 22 parts itself (the table below, which round 5 checks). `Contract.lean` is unchanged (`VsoPre`, `vsoRun`, `vsoFail`, `VsoPost`, `vsoP`, `VsoC`); `Cuts.lean` changes as follows.

**R4-1, R4-2 (`NF`, `FN`).** `NF` states `R.queries.length = cfg.queries.getD ℓ 0`, `R.high.length = foldOf cfg ℓ`, `R.words.length = R.queries.length` and `∀ w ∈ R.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)`. `FN` states the same three for `F.queries` and `F.words`. All are the callees' posts in A8 and A15: `sample_queries` returns `count` queries, `next_scalars(f)` returns `f` scalars, and `TM.merkle` returns one leaf per query (`paths.map leafIndex = queries`), each of `leafWords` words (its `leaf.length == leafWords` test). `|words| = |queries|` is one more than the review listed. The query loops read row `k` for every `k < |queries|`, so they need it.

**R4-3 (the growth).**
- `baseP n` drops the growth constants. `prefixP` uses `baseP cs.length`, and `grownP na ng := collectP na + growGluedP ng` is the growth spent so far.
- `Lv`'s `Hp` bound is `δ + grownP (|alphas| + ga) |glued|`, for the cut's own `alphas` and `glued`. So each cut's `δ` is its old `δ` less the growth constants, and every push charges exactly its buffer.
- `LcAt` states each capacity as a function of its length: `alphas`' is `collectCap (|alphas| + ga)` and `glued`'s is `collectCap |glued|`. Both start empty with capacity `0`, and `grow_one` goes `4`, then doubles, which is `collectCaps`.
- Every cut from C2 on states `s.glued.length = 2 * ℓ`, at the same places as G1's conjunct. `Gl` and `C10aAt` push one or two more onto `s.glued`.
- `vsoP` keeps its constants as the bound. In `PA2.lean`, `grownP_le` gives `grownP na ng ≤ collectP Σ folds + growGluedP (2 (L - 1))` from `na ≤ Σ folds` and `ng ≤ 2 (L - 1)`, through `collectP_mono`, `growGluedP_mono` (`collectCaps_sublist`) and `aBefore_le_sum`.

**A finding of this sweep: `alphas`' growth sits before C3c, not in A6.** At label 545 the code compares `|alphas|` with its capacity and, if they are equal, jumps to 586 to 589 (`grow_one`, s27), which return to 546 = C3c. Only from 546 on does it write the alpha and bump the length. So the grow is A5's, and at C3c `alphas` has its old length but its new capacity. The twin's capacity check failed there (capacity 16 at `|alphas|` 8, 8 at 4, 4 at 0) before this fix. The fix is an optional `ga : Nat := 0` on `LcAt`, `Lv` and `RoundIn`, and `C3cAt` passes `RoundIn … 1`. At C3c the capacity is `collectCap (|al| + 1)` and the growth charged is `grownP (|al| + 1) |glued|`. A6 then pushes into room that already exists. Every other cut keeps `ga = 0` by default, so no other statement's text changes.

**Re-proved.**
- `PA2.lean`: `a2_budget` and `a2_stop` take `na ≤ Σ folds` and `ng ≤ 2 (L - 1)` and charge `grownP`. `c3_of` threads `s.glued.length = 2 ℓ` and the `grownP` term. The build is rc 0, with the axiom pin unchanged.
- `PA19.lean` and `PDrops.lean`: build rc 0 unchanged.
- `Lemmas.lean`: the three `LcAt` destructurings take the two capacity words, carried by the frame (`(hd _ _ (by decide)).trans`). One is in `lvParts_keep`, committed; the other two are in W's uncommitted `mAt_of` and `lvParts_keepT`.
- `PA3.lean` (A3, finished by W against round 4, unbuilt): it destructures `C3At`, `Lv` and `LcAt`, so it needs the refit. W refits it when released. It is not in this commit.

**The table.** Notation:
- `G = grownP (|al| + ga) |glued|` is the cut's growth term and `V = vsoP`.
- "ok" is a call that cannot stop: `clmul`, `duplex`, `deallocate`, `mul`, `dot`. None of them allocates, and their contracts have no stop.
- A stop's disjunct is either `¬ Room τ V` or `vsoFail`. `¬ Room τ V` follows from the allocator's or callee's failure at `τ + δ + G` once `δ + G + request ≤ V`. `vsoFail` follows from the callee's `Fail` through the cut's `PRest` (rule 18; `FailNone.lean` for the steps before).
- A hand-over is the next cut's `Hp` (`hi' ≤ τ + δ' + G'`) and its new conjuncts.

| part | site (label: callee) | what the stop or the next cut needs | the stated facts that give it |
| --- | --- | --- | --- |
| A1 | 31: `alloc` (values, `16 n`) | `allocP (16 n) ≤ V`; the halt at 2078 is `¬ Room` | `V`'s first term; `16 n < 2^63` from `VsoPre` |
| A1 | 129, 134 to 1309: `rounds`' `with_capacity(f_0)` guards on `x27 = folds[0]` (loaded at 126): `f >> 59 = 0`, `0x7ff..f8 ≥ 32 f` | unreachable | `foldOf_mem` at level 0 (`1 ≤ f_0 ≤ 6`), after `derive_config`'s post at 96; the level-0 twin of 1286 to 1299 (round 6, N1) |
| A1 | 80: `powers n`; 96: `derive_config` | `allocP (16 n) + powersP n ≤ V`; `+ 256` (W1's `configP ≤ 256`); `Err` to `XC` | `baseP n`; `DeriveConfigC`'s post (`ErrWordOk`, round 3) |
| A1 | 59, 72, 89: ok; XS (n > 512) | `Res` via `TM.require` | `XSAt` (frozen) |
| A1 | hand-over to C2 at level 0 | `hi ≤ τ + baseP n + grownP 0 0`; `|alphas| = 0 = aBefore 0`, `|glued| = 0`, both capacities `0 = collectCap 0`; `GluedFits` vacuous | `Vec::new()` for both; the allocations so far are `baseP n` |
| A2 | 156: `alloc` (rounds, `32 f`) | `prefixP ℓ + G + allocP (32 f) ≤ V`; the halt is `¬ Room` | `a2_budget` with `|al| = aBefore ℓ ≤ Σ folds` (G1) and `|glued| = 2ℓ ≤ 2 (L - 1)` (`LvOk`'s `ℓ < L`) |
| A2 | hand-over to C3(0) | `roundP 0 = prefixP + allocP (32 f)`; `|al| = aBefore + 0`, `|glued| = 2ℓ`, capacities untouched | `c3_of` (built) |
| A3 | 308: `next_scalars(4)` | `roundP j + G + collectP 4 = roundP (j+1) + G ≤ V`; `Err` to `M` (1311, 1313) | `j < f` (C3), the growth bound as A2; `nextScalarsFail` to `vsoFail` |
| A3 | 340: `grind_check`; 354, 365: `duplex` | `grindCheck`'s `Fail` to `vsoFail`; no allocation | `PRest` (round 3's `grindCheck_none_of_fail`) |
| A3 | hand-over to C3a | `roundP (j+1) + G` (the table's buffer); `ga = 0` | as C3 |
| A4 | 372 to 461: `clmul` (9) | ok | none |
| A5 | 528 to 540: `clmul`; 588: `grow_one` (alphas), when `|al| = collectCap |al|` | request `alignSize (16 collectCap (|al|+1)) = collectP (|al|+1) - collectP |al|`; stop: `roundP (j+1) + grownP (|al|+1) (2ℓ) ≤ V`; hand-over to C3c: `hi' ≤ τ + roundP (j+1) + grownP (|al|+1) (2ℓ)`, capacity `collectCap (|al|+1)` | `LcAt`'s capacity `collectCap |al|`; `|al| + 1 = aBefore + j + 1 ≤ Σ folds` (`j < f`); `foldsSum_le` (`L ≤ Σ folds ≤ logN ≤ 30`) for `collectCap`'s side conditions and the word-to-`Nat` reading of the test at 545; `GrowSpecT`'s `PostRel`; when `|al| < collectCap |al|` no call and `collectCap |al| = collectCap (|al|+1)` |
| A6 | 552 to 555: the push; 592: `grow_one` (rounds) | unreachable: `|rs| = j < f` = capacity | `RdAt` (capacity `f` in `0x290`), `rs.length = j` |
| A6 | 581: `deallocate` (table) | ok | none |
| A6 | hand-over to C3(j+1) or C4 | `|al'| = |al| + 1 = aBefore + (j + 1)`; capacity `collectCap |al'|`; `hi ≤ τ + roundP (j+1) + grownP |al'| (2ℓ)` | C3c's `ga = 1` facts; the push writes in bounds (`|al| < collectCap (|al|+1)`) |
| A7 | 188: `Subspace::new` roots, 200: `alloc`, 213: `inv` | `roundP f + G + subspaceP μ 0 ≤ prefixP + commonP + G ≤ V`, `μ = logN - |al| = muOf ℓ` | G1 at C4 (`|al| = aBefore + f`); `commonP`'s terms; `Subspace::new` total (m9) |
| A7 | hand-over to C5 or C11 | `prefixP + commonP f (logN - |al|)` | as C4 |
| A8 | 624: `next_scalars(2)`; 647: `next_scalars(f)`; 659: `read_ood μ`; 672: `grind_check`; 687: `sample_queries q`; 705: `duplex`; 714: `powers q`; 723: `merkle (leafWords, q)` | each running sum `≤ readsP + G ≤ prefixP + levelP + G ≤ V`; each `Err` to `D0`, `D3` or `M` through R19; each `Fail` to `vsoFail` | `μ = muOf ℓ` (G1); `f` (RF), `q` (`cfg.queries`), `leafWords` (`x18`, Sub); the growth bound; `stop_budget` C5 |
| A8 | hand-over to C6 | R4-1, R4-2: `|queries| = q`, `|high| = f`, `|words| = |queries|`, rows of `leafWordsOf ℓ f` | `SampleQueriesC`, `NextScalarsC`, `MerkleC`'s posts |
| A9 | C6 to C7(0) or C8 | with no queries, straight to C8: `readsP = prefixP + levelP` when `q = 0` | `|queries| = q` (R4-1) |
| A9 | 818: `at`; 826: `novel_eval(&high, &what)`; 864: `lanes_of(row_k)`; 870: `fold_row`; clmuls | `readsP + (k+1) queryNFP + G ≤ readsP + q queryNFP + G ≤ V`; `novelP |high| |what| = novelP f (rootsLen μ)`; `lanesP row_k = lanesBP f`; `fold_row`'s `Fail` to `vsoFail` | `k < |queries| = q` (C7, R4-1); `|high| = f`, `|row_k| = leafWordsOf ℓ f` with `k < |words|` (R4-2); `|what| = rootsLen μ` (`sub.at`); `stop_budget` C7 |
| A10 | 912: `deallocate` (what); clmuls | ok; hand-over to C7(k+1) or, at `k + 1 = |queries| = q`, C8: `readsP + q queryNFP = prefixP + levelP` | R4-1 |
| A11 | 927: `deallocate` (words); clmuls; 1303: `grow_one` (glued), when `2ℓ = collectCap (2ℓ)` | stop: `prefixP + levelP + grownP |al| (2ℓ+1) ≤ V`; hand-over to C9: `hi' ≤ τ + prefixP + levelP + grownP |al| (2ℓ+1)`, capacity `collectCap (2ℓ+1)`, `GluedFits` of the OOD claim (`fold_start = |al|`) | `LcAt`'s capacity; `2ℓ + 1 ≤ 2 (L - 1)` from `ℓ ≠ L - 1`; `foldsSum_le` (`L ≤ Σ folds ≤ logN ≤ 30`) for `collectCap`'s side conditions and the word-to-`Nat` reading of the test at 956; `GrowSpecT`; `stop_budget` C8; hand-over: `Gl`'s `|R.queries| = q_ℓ` from `NF` (round 6, R5-1) |
| A12 | clmuls; 1307: `grow_one` (glued) | as A11 with `2ℓ + 2`; hand-over to C10: `GluedFits` of the queries claim: `k = ℓ`, `ℓ + 1 < L`, `ml = μ = muOf ℓ`, `|qs| = q_ℓ` | G1; `|R.queries| = q_ℓ` from C9's `Gl` (round 6, R5-1; `Gl` gets it from `NF` at A11); `foldsSum_le` for `collectCap`'s side conditions and the word-to-`Nat` reading of the test at 1047; `stop_budget` C9 |
| A13 | 1145 to 1190: `deallocate` (5) | ok; frees keep `hi`'s bound | none |
| A14 | 1299 to 1309: `capacity_overflow` | unreachable: `32 f_{ℓ+1} < 2^63` | `derive_config`'s fold bound (`LvOk`) |
| A14 | hand-over to C2(ℓ+1) | `prefixP (ℓ+1) = prefixP ℓ + levelP ℓ`; `|al| = aBefore (ℓ+1)`; `|glued'| = 2ℓ + 2`; capacities carried; `GluedFits` from `k < ℓ + 1` to `k < ℓ + 2` | `aBefore (ℓ+1) = aBefore ℓ + f` (`ℓ < L`); `GluedFits.mono` (W's, in `Lemmas.lean`) |
| A15 | 1472: `next_scalars(2^μ + f)`; 1483: `grind_check`; 1698: `sample_queries q`; 1713: `merkle` | each running sum `≤ freadsP + G ≤ V`; `Err` to `D3`, `D1`, `D2`; `Fail` to `vsoFail` | G1; `stop_budget` C11 |
| A15 | hand-over to C12 | `|folded| = 2^μ + f` (round 3), R4-1, R4-2 for `F` | the callees' posts |
| A16 | 1743: `lanes_of(row_k)`; 1749: `fold_row`; 1756: `at`; 1763: `novel_eval(&folded, &what)`; 1773, 1800: `deallocate` | `freadsP + (k+1) queryFP + G ≤ freadsP + q queryFP + G ≤ V`; `lanesP row_k = lanesBP f`; `novelP |folded| |what| = novelP (2^μ + f) (rootsLen μ)`; a failed check to `D1`, `D2` | `k < |queries| = q` (R4-1); rows (R4-2); `|folded| = 2^μ + f`; `stop_budget` C13 |
| A16 | hand-over to C13(k+1), C14; unchecked C12 to C14 | `freadsP + q queryFP` at `k + 1 = q` | R4-1 |
| A17 | 1809: `vec![None; μ]`; 1819: `sumcheck`; 1861, 1878: `concat`; 1884: closure 1; 1840, 1894: `deallocate` | the running sum `≤ c15P + G ≤ V`; `sumcheck`'s `Fail` to `vsoFail`, its `Err` and unchecked to `D1`, `D2` | `μ = logN - |al|`, `|al| + μ = a + μ` of `finalP` (G1) |
| A18 | 1915: `evaluate` per claim; 1924: `mul` | `Ood`: no allocation; `Queries`: `c15P + subspaceP ml (min |qs| |qw|) + G ≤ c15P + subspaceP (muOf k) q_k + G ≤ V` (one evaluation live at a time); `Err` to `vsoFail` (`gluedSumFail`) | `GluedFits` (`k + 1 < L = ℓ + 1`, so `k ∈ prevOf ℓ`); `subspaceP` grows with `q`; `stop_budget` C15 |
| A18 | hand-over to C16 | `c15P + Σ prevOf subspaceP` | the evaluations freed |
| A19 | 1937: `multilinear_eval`; 1953 to 2045: `deallocate`, `mul`; 2054 to 2126: bounds panics | `+ multilinearEvalEP (2^μ) μ ≤ V`; panics unreachable | `|folded| = 2^μ + f`, `|tail| = μ` (Term, round 3) |
| A21, A22 | 1321 to 1593: `deallocate` only | ok | none |
| A20 (R19, R21) | 1311 to 1325, 1488 to 1555: `deallocate` | ok | none |

`stop_budget` (the twin) checks each row marked with it at every visit, from these facts only: C3b (A5's grow), C5, C7 (per query), C8 and C9 (the glued grows), C11, C13 (per check) and C15.

**Twins and mutations.**
- `whir2_cuts.py` gains `lc`'s capacity checks (with `ga`), `lv`'s `Hp` with `grown`, `prefix` without the constants, `gl_len` at every G1 site, `reads_len` in `nf` and `fn`, and the extended `stop_budget`.
- There is one mutation per new conjunct: `w2-glued-len-off`, `w2-alphas-cap-off`, `w2-glued-cap-off`, `w2-nf-q-off`, `w2-nf-words-off`, `w2-nf-row-off`, `w2-nf-high-off`, `w2-fn-q-off`, `w2-fn-words-off` and `w2-fn-row-off`. `w2-hp-nogrow` drops `grownP` from `Hp`.

**WFcommon line, with the reviewer's second clause:** "For every stop site a part can reach, check that the `Stops` disjunct (`¬ Room` at the contract's peak, or the panic) is derivable from the facts its cut states, not only true at the image: write the site's `δ + request ≤ P` (or `Fail`) chain in the defence; and check that each new cut conjunct is provable at every hand-over into that cut from the facts the previous cut states (a ghost the next cut pins must be pinned upstream too)."

**Evidence.** All logs are in `contract-fuzz/`.
- `run_ww2_fuzz_vso_5113.log`, the main fuzz: 720 cases over all kinds, 0 failures. Every new twin held at every visit. `stop_budget` held at 4702 C3b, 688 C5, 46300 C7 (per query), 612 C8, 612 C9, 268 C11, 4713 C13 (per check) and 178 C15 visits with a `Queries` claim.
- `run_ww2_fuzz_vso_stopsite_5114.log`, the budget mode: 96 cases, 96 no-room halts, 0 failures.
- `run_ww2_fuzz_vso_mut_*_5115.log`, the mutations. Each was run on 16 cases (kinds `unchecked`, `ground`) over the multi-level fixtures.
  - `w2-glued-len-off`, `w2-alphas-cap-off` and `w2-glued-cap-off` were caught in 16 of 16 cases, at C2.
  - The four `w2-nf-*` and three `w2-fn-*` mutations were each caught in 7 of 16 cases, at C6 or C12. Those 7 are every case that reaches those cuts; the `ground` cases end with `Err 3` before them.
  - `w2-hp-nogrow` was caught in 0 of 16. Dropping `grownP` from `Hp` is never refuted on real runs, because the other budget terms charge every buffer without crediting frees, and that slack covers the growth at every cut. The term is there for the proof: without it, the hand-over after a grow (A5, A11, A12) and the stop at the grow cannot be derived, as the table shows. No run can tell the difference.
- `run_ww2_capture_cuts_5116.log` and `run_ww2_live_5116.log`: every cut on 4 fixtures, 976 calls, 0 failures. Rule 17 liveness rc 0; the capacity words were already stated inside `VecAtH`.
- `lake build Rv64mcFaithful`: every module built, except W's uncommitted `PA3.lean`, which awaits its refit and is not in this commit. `PA2`, `PA19` and `PDrops` are rc 0 (`PA2`'s axiom pin is unchanged).

## 14. Round 6: R5-1, the bound-carrying twin, N1, N2, N4

Round 5 did not freeze (`review-ww2-r5.md`): one blocking finding, R5-1, and four notes. `Contract.lean` is unchanged.

**R5-1 (`Gl`).** C10's `Lv` asks `GluedFits` of the queries claim, whose last clause is `R.queries.length = cfg.queries.getD ℓ 0`. Only `NF` (C6 to C8) stated it, so the hand-over from C9 (A12) could not derive it. `Gl` (C9 and C10) now ends with `∧ R.queries.length = cfg.queries.getD ℓ 0`. A11 gets it from `NF`, since `R` does not change from C8 to C9, and A12 carries it from C9's `Gl` to C10's `GluedFits`. The table's A11 and A12 rows say so. No proof destructures `Gl` yet. The twin checks the conjunct in `gl`, and its mutation is `w2-gl-q-off`.

**N3 (the bound-carrying twin).** `contracts/common.py`'s `bound_cut`, with `capture.py`'s `Cap.bound_charge`, is written for any track whose cuts state a heap budget. A cut's ordinary check holds the real top to the stated bound, so a budget too small to cover what the path spent still passes wherever the run had slack. That is how `w2-hp-nogrow` escaped. This mode follows the proof's bound instead:
- At a cut, the stated `top = τ + δ` is recorded for the cut's frame.
- Each call that returns to that frame adds a charge: the larger of its observed rise above the top at its entry and the blocks it allocated and still holds. So an allocation is charged its block, a `grow_one` its new buffer, and a callee its returned buffers.
- At the frame's next cut, the recorded `top` plus the charges must be at most that cut's stated `top`. The bound then restarts from there.

The proofs credit no reuse of freed memory, so the charges are what they spend. A track switches the mode on with `cap.bound = {}` and calls `bound_cut` from its `Hp` check. `whir2_cuts.hp` does so, and `fuzz_vso.py --bound` turns it on.

**N1.** The A1 row no longer credits the guards at 129 and 134 to `VsoPre`. They are `rounds`' `with_capacity(f_0)` guards on `x27 = folds[0]`, refuted by `foldOf_mem` at level 0. That is a row of its own now.

**N2.** `PA2.lean`'s `foldsSum_le (h : LvOk X cfg ℓ) : cfg.folds.length ≤ cfg.folds.sum ∧ cfg.folds.sum ≤ X.logN ∧ X.logN ≤ 30` comes from `Model.ladder_facts`. The A5, A11 and A12 rows cite it for `collectCap`'s side conditions and for the word-to-`Nat` readings of the tests at 545, 956 and 1047.

**N4.** Every `lake build` result in this document needs the generated, gitignored `Rv64mc/GenF/` (and `Rv64mc/Gen/`) sources. In a clean checkout, run `scripts/regen.sh` and `scripts/type-layouts.sh` (each also with `--legacy`) first, as the rv64mc `README.md` says.

**Evidence.** All logs are in `contract-fuzz/`.
- `run_ww2_fuzz_vso_6113.log`, the main fuzz with `--bound`: 720 cases over all kinds, 0 failures. Every cut's ordinary checks held, and so did every bound-carrying check, for every pair of consecutive `Hp` cuts the runs took (the log lists the counts, e.g. 4831 `C3b>C3c`, 626 `C8>C9`, 626 `C9>C10`, 47308 `C7>C7a`). `stop_budget` held at 4831 C3b, 701 C5, 47319 C7, 626 C8, 626 C9, 281 C11, 4707 C13 and 142 C15 visits with a `Queries` claim.
- `run_ww2_fuzz_vso_stopsite_6114.log`, the budget mode with `--bound`: 96 cases, 0 failures.
- `run_ww2_fuzz_vso_mut_*_6115.log`, the mutations with `--bound`, each on 16 cases (kinds `unchecked`, `ground`):
  - `w2-hp-nogrow` is now caught in 12 of 16 cases: at C3c after `alphas`' first grow (`C3b`'s bound plus 64 charged is 64 above `C3c`'s), and in 8 of them also at C9 after `glued`'s grow (320 above). The other 4 are `ground` cases that end with `Err 3` before any C3c. Without `--bound`, round 5's `run_ww2_fuzz_vso_mut_w2-hp-nogrow_5115.log` caught it in 0 of 16.
  - `w2-gl-q-off` was caught in 8 of 16, at C9 and C10. Those are the cases that reach C9.
  - `w2-glued-len-off`, `w2-alphas-cap-off` and `w2-glued-cap-off` were caught in 16 of 16. The `w2-nf-*` and `w2-fn-*` mutations were caught in 8 of 16, every case reaching C6 or C12.
- `run_ww2_capture_cuts_6116.log` and `run_ww2_live_6116.log`: every cut on 4 fixtures, 976 calls, 0 failures, and rule 17 liveness rc 0.
- `lake build` of `PA2`, `PA3`, `PA19` and `PDrops` is rc 0. `PA3.lean` (A3, N's refit to round 5) and N's `Lemmas.lean` additions go in the commit after this one. The full `lake build Rv64mcFaithful` fails only on `PA1.lean`, the A1 worker's untracked file in progress (it still has a `sorry`). That file is not committed.

## 15. After the freeze: N6-1, the twin charges what the proofs charge

Round 6 froze the statements (`review-ww2-r6.md`). Its note N6-1 asked the bound-carrying twin to charge what the proofs spend, not what the run spent. No statement changes.

**What the twin charges now.** `Cap.charge_at_entry` fixes the charge when a call into a followed frame starts, and `Cap.bound_charge` adds it on return:
- **A callee with a contract** (any in `capture.CONTRACTS`, checked in this run or not) is charged its `D`, from the first contract whose `Pre` holds at entry.
- **A callee whose Lean contract has no Python twin** is charged its stand-in from `common.CHARGES`:
  - the allocator: `alignSize` of the request;
  - `grow_one`: `alignSize (sz · max (2 cap) 4)`, from `GrowOneSpecT`, for each of the image's eight templates;
  - `powers`: `powersP count`;
  - `deallocate`, `clmul`, `K::inv` and `multilinear_eval::<E>`: none.
- **A callee with neither** falls back to its observed drift (the top's rise or the blocks it still holds, the larger). The log tallies, per callee, how it was charged.
- **A charge below the call's observed drift is an error**, so a wrong `D` or stand-in fails the run.

The in-place `grow_one` the review named is now charged its whole new buffer. In W2's runs no callee falls back.

**WFcommon.** Section 6 gains a pitfall line that points every track to the mode: call `bound_cut` from its `Hp` twin, add `CHARGES` stand-ins where needed, and keep a mutation that drops a charged term.

**Evidence** (`contract-fuzz/`, all with `--bound`):
- `run_ww2_fuzz_vso_7113.log`: 720 cases, 0 failures, 0 shadow or ABI errors. Every direct callee of `verify_stacked_opening` was charged by a contract's `D` (17 callees) or a stand-in (the other 8). None used the observed fallback.
- `run_ww2_fuzz_vso_stopsite_7114.log`: 96 cases, 0 failures.
- `run_ww2_fuzz_vso_mut_*_7115.log`, 16 cases each:
  - `w2-hp-nogrow` was caught in 7 of 16, at C3c (64 above) and C9 (320 above). Those 7 are every case that reaches C3c; the 9 `ground` cases end with `Err 3` before it.
  - `w2-gl-q-off` and the `w2-nf-*` and `w2-fn-*` mutations were caught in 7 of 16, the same cases.
  - `w2-glued-len-off`, `w2-alphas-cap-off` and `w2-glued-cap-off` were caught in 16 of 16.

## 16. After the freeze: the root at `a1`, and label 117 (the A1 worker's fragilities 1 and 2)

No statement changes.

**Fragility 1: where the root is read, and who states it.** The caller's 32-byte root buffer is at `a1`. Its pointer is saved at `sp + 0xe0` (label 17, A1). The slot is used three more times; I listed every access to it in the template:
- **Label 717 (A8):** loads it into `x12` for `merkle` at 723, which reads the root of each non-final level.
- **Label 1077 (A13):** loads it into `x14`, then writes `next_root`'s 32 bytes into the buffer (C10 to C10a).
- **Label 1707 (A15):** loads it into `x12` for the final level's `merkle` at 1713.

So the root is read outside A1, in A8 and A15. Every cut on the way already states it, so no amendment is needed:
- **The pointer:** `VFr` states `M.getMem (X.at_ 0xe0) = X.regs .x11`, through `Args` and `ArgsE`.
- **The bytes:** `LcAt`'s last conjunct is `DigestAtH M (X.regs .x11) root`, where `Lv` passes `root = s.currentRoot`. C10a's `Lv` passes `R.nextRoot`, which A13's write establishes.
- **Every cut from C2 on** reaches both `LcAt` and `VFr` through `Lv`. I checked this mechanically over `Cuts.lean`'s definitions for C2 to C16, `RoundIn`, `Sub`, `NF`, `Gl`, `FN` and `Term`.
- **Before C2:** the only cut is C0, A1's entry, where `VsoPre` gives the bytes. PA1's private `Dg` conjunct carries them inside A1 up to `c2_of`, which hands them to `LcAt`.
- **The twin:** `lc` checks the root's bytes at `a1` at every cut, so the 6113 and 7113 runs held this fact at every visit.
- **What A8, A13 and A15 must do:** they keep `LcAt`'s root across their callees. The callees' frames exclude `a1`'s 32 bytes because `VsoPre` states those bytes are apart from the transcript, the proof, the claims and the blocks in use. A13 replaces the root through its own store, framed by the same apartness.

**Fragility 2: label 117.** Label 117 compares `|logInvRates|` with `|folds|` to take their minimum. Its `<` branch is refuted from a stated fact, not from the twin. `DeriveConfigC`'s post at label 96 gives `Model.deriveConfigRust X.logN X.rate = some cfg`. PA1's `cfg_facts` then proves, in Lean, `cfg.logInvRates.length = cfg.folds.length` (and `|queries| = |folds|`, `folds[0] = 6`) from `Model.deriveConfigRust_eq`, `Model.configOf` (the three lists are maps of one ladder) and `Model.ladder_facts`. From C2 on, `LvOk` restates the equalities.

## 17. Round 7: four statement defects the proof workers found (a cut amendment)

The queue-N worker stopped on A10, A11 and A12, and partway through A9, on defects in the frozen cuts. I confirmed each one against the Lean, then swept `Cuts.lean` for the third one's class. The queue-G worker found the fourth on A13. `Contract.lean` and `Parts.lean` are unchanged.

**D7-1. False conjuncts in `ReadsAt` and `Gl`.**
- Both stated `DigestAt M (X.at_ 0x48) (R.nextRoot.take 8)` and three more 8-byte pieces. `Rv64mc.DigestAt` requires `d.length = 32`, so each conjunct was false.
- Consequence: `NF` (C6 to C8), C9 and C10 could never hold. A8 was unprovable, and A9 to A13 would have held only vacuously.
- Fix: a new `RootWordsAt X M root`: `|root| = 32`, then four 8-byte `BytesAt` at `0x48`, `0x50`, `0x58`, `0x30`.
- Why the twin passed it: it compared the four words but never checked `DigestAt`'s length conjunct, so it was not a faithful twin of the Lean. Its `root_words_at` now checks `|next_root| = 32`. Mutation: `w2-root-len-off`.

**D7-2. C9's `x11` could not be derived.**
- C9At states `r .x11 = logN - |al|` at label 976. The last write to `x11` is at 969, a load of `0x68`, which holds `|oodPoint|` (`ReadsAt`'s `SlotsVecH … (some 0x68) R.oodPoint`). No cut stated `|oodPoint| = logN - |al|`.
- Fix: `NF` states `R.oodPoint.length = X.logN - al.length`. A8 proves it from `readOodRust`, since `TM.samples μ` returns `μ` elements, and A11 carries it to C9.
- Mutation: `w2-nf-ood-off`.

**D7-3. Capacities stated equal to lengths that no callee post gives.**
- A callee's returned `Vec` is a `PVecAtH`/`VecAtH`, whose capacity is existential (`|xs| ≤ cap`). Several cuts stated such a capacity equal to the length. That is true at the image, which is why no twin could see it, but it cannot be derived.
- The sweep found every case:

  | where | the vector, its producer | the stated capacity |
  | --- | --- | --- |
  | `C7aAt` | `what`, `Subspace::at` (`AtPost`) | `0x300 = |what|` |
  | `FN`, `C12At`, `C13At`, `C14At`, `Term` | the final queries, `sample_queries` (`QueriesPost`) | `x27 = |queries|` (and `BodyAtH` at `|queries|`) |
  | `C12At`, `C14At` | the final words, `merkle` (`MerkleC`) | `x10 = |queries|`, `0x1e8 = |words|` |
  | `Term` | `tail`, `sumcheck` (`SumcheckC`) | `x22 = μ` (and `BodyAtH` at `μ`) |

- Fix: each gets an existential capacity tied to its register or slot:
  - C7a: `∃ cw, 0x300 = cw ∧ BodyAtH 8 KEl M cw (x18) what`.
  - `FN`: `∃ qc, x27 = qc ∧ BodyAtH 8 WEl M qc (x26) queries`.
  - `Term`'s existential gains `qc tc`, with `x27 = qc` and `x22 = tc` and their `BodyAtH`.
  - C12 states `x9 = |queries|`, `x22 = |words|` and `x10 = 0x1e8` (the words' capacity, which `FN` binds).
  - C13 and C14 drop the `x27` equality. C14 drops `0x1e8 = |words|`.
- The other capacity statements in `Cuts.lean` all come from inline allocations or exact grows. Those are `values` (`n`), `rounds` (`f`), the inverses' copy, `alphas` and `glued` (`collectCap`), and the config's fields; A1, A2, A3, A5 and A7 prove them.
- Mutations: `w2-c7a-cap-below`, `w2-qc-below` and `w2-tc-below` read each vector at its capacity less one.

**D7-4. `Gl` dropped two slots C10a reads.**
- C10aAt states `ESl X M 0x8 0x28 R.oodValue` and `ESl X M 0x10 0x18 R.lambda` (the OOD value and the combination's `λ`, written at 693 and 731 to 733). `NF` states them, but `Gl`, the shared part of C9 and C10, did not, so A13 (C10 to C10a) could not carry them across the root copy and the frees.
- Fix: `Gl` ends with the two `ESl` conjuncts. A11 and A12 take them from `NF`; A13 keeps them, since the root copy and the frees write no frame slot among `0x8` to `0x28`.
- Mutation: `w2-gl-lam-off` (the twin's `gl` reads `λ` one word off).

**The class, for WFcommon.** D7-2 and D7-3 are the second clause of the round-5 line, applied to callees: a cut conjunct about a value a callee produced (a length, a capacity, a register loaded from its result) must follow from that callee's post, not just hold at the image. A twin cannot see this, because the fact is true. The check is to trace each such conjunct to the post that gives it, as this sweep did for capacities.

**Re-proved.** `PA19`'s `a19Mle_proof` destructures `Term`; its pattern takes `qc tc` and the moved conjuncts, and it builds. `Cuts`, `Lemmas`, `LemmasF`, `Parts`, `PA1`, `PA2`, `PA3` and `PDrops` build unchanged. Of the workers' parts, PA4, PA5, PA6, PA7, PA13 and PA14 build; PA9 (A9's first conjunct) needs a refit to `NF`'s new conjunct.

**Evidence.**
- `run_ww2_fuzz_vso_8113.log` (`fuzz_vso.py 720 8113 --jobs 24 --bound`, the main corpus): `summary: 720 cases, 0 failures`, the bound-carrying checks passing at every cut pair (C14 to C15 at 99 visits).
- `run_ww2_capture_cuts_8116.log` (`W2STATED`, four runs): 976 calls checked, 0 failures, 0 cut failures. `run_ww2_live_8116.log`: every live word stated or dead on purpose, against the new C12 and C14 statements.
- The mutations, each on its own log: `w2-root-len-off`, `w2-nf-ood-off`, `w2-c7a-cap-below`, `w2-qc-below` and `w2-gl-lam-off` (`--kinds unchecked,ground`, four fixtures, 16 cases, seed 8115) are caught, 4 failures each. `w2-tc-below` reads only at C15 and C16, which those kinds never reach (the 8115 run gave 0 failures and no C14 to C15 pair, so it was removed). It ran on the main corpus over all kinds instead, `run_ww2_fuzz_vso_mut_w2-tc-below_8117.log` (96 cases, seed 8117): caught, 8 failures, all at `Term: tail (capacity x22)`.

**Review (`review-ww2-r7.md`): frozen, with one twin follow-up, T7-1.** Neither of the coordinator's two sweeps found a defect. The first checked every conjunct about a callee-produced value against that callee's frozen post. The second checked that every predicate's internal side conditions are satisfiable as instantiated. The one internal side condition the twin did not check was `KSliceAtH`'s third conjunct: a non-empty row's pointer starts a block in use whose size covers `8 |row|`. `words_at` now checks it for `ReadsAt`'s and `FN`'s words. Mutation `w2-row-ptr-off` looks each row up 8 bytes on. Evidence:
- `run_ww2_fuzz_vso_8118.log` (720 cases, `--bound`, the main corpus): 0 failures.
- `run_ww2_fuzz_vso_mut_w2-row-ptr-off_8119.log` (16 cases, `--kinds unchecked,ground`, four fixtures): caught, 9 failures, at `word row 0 not a block (KSliceAtH)`.

## 18. The assembly (`StackedOpening.lean`) and the uncovered epilogue

`total` derives `VsoC env p i need` from `A1Goal` to `A19Goal`, `A21Goal`, `A22Goal` and `Fx`'s facts (commit a33d7d8dea). Every goal's target cut is the next goal's source, at the same predicate and pc. The four loops go by strong induction on what is left: checks on `|F.queries| - k`, queries on `|R.queries| - k`, rounds on `foldOf cfg ℓ - j`, levels on `|folds| - ℓ`. `A19MleGoal` is not a hypothesis and has no proof: `A19Goal` runs from C16 to `D1` or `D2`, and its proof (`PA19b.lean`'s `a19_run`) runs labels 1929 to 1937 itself, through `Fx.hMle`. `A19MleGoal` stays in the frozen `Parts.lean` as an unused definition (proof review N1); its former proof `a19Mle_proof` was deleted.

**The epilogue is covered by no part goal.** `A22Goal` ends at `X` (label 1449), and the 17 straight-line instructions from 1449 to the return at 1465 belong to no goal. As the coordinator decided, they are proved inside the assembly as `epi`, not as a goal of their own. `epi` builds `HeapPost` from `Mid`'s `HeapSt` with nothing left to free. `VsoPost`'s two sides come from `Res`'s three conjuncts: `ResOk` gives the `Ok` side and the transcript, `ResErr` refutes `Ok` where the Model is none, and `ResNoFail` gives `¬ vsoFail`. The proof review should read `epi` as part of the contract's proof: it is the only place where `XAt`'s facts meet `VsoPost`.

## 19. The image (`Image.lean`): `total_image`

`total_image` (f58cd70b70, dcbd5e6a6e) instantiates `total` at the generated program and link (`liftProg GenF.fns`, `GenF.Idx.Verifier.VerifyStackedOpening`, `GenF.Verifier.VerifyStackedOpening.link`) and concludes `VsoC` at every `need ≥ GenF.Needs.Verifier.VerifyStackedOpening = 2432`.

- **`n = 1536`.** The frame is `0x380` bytes, so `total` needs `0x380 + n ≤ need`, and `n` is the stack left to the callees. `1536 = 2432 - 0x380` is the largest `n` the generated need allows, and every callee's need fits under it.
- **The four hypotheses.** `ReadOodC`, `NovelEvalC`, `Closure1C` and `GluedEvalC` are taken at their generated needs (`ReadOod` 1024, `NovelEval` 672, `Closure1` 656, `GluedWeight::evaluate` 1136), the only contracts not yet proved. Each is lowered to `n` by `HoldsTH.mono_need`: a contract proved with less stack holds with more, so `need ≤ 1536` is the sound direction. Each hypothesis is dropped when its function's `total_image` lands. A16 entered as a fifth hypothesis in f58cd70b70 and was replaced by `a16_proof` in dcbd5e6a6e.
- **Every other callee** comes from its own image theorem, `MerkleC` and `SumcheckC` included, at its own need, lowered the same way.
- **The env facts.** `hae` (the image's allocator), `hdata` (`keccak_f`'s tables, `KeccakFData`), `hsl` (an 8-aligned stack limit), the class mask at `0xa0000348`, the de Bruijn multiplier at `0xa00003d0`, the two 9-word tables at `0xa0000640` (`SampleQueries.tabW`) and `0xa0000600` (`Transcript.Merkle.tabW`), `DeriveConfig.data`, and the `Option` niche word at `0xa0000388`. Each is a fact about the ELF's static data, which the proof review checked against `out/genF.elf` word for word, with no relocation in those ranges. They are passed unchanged to the image theorems that need them.
- **Axioms.** `#guard_msgs` pins `total_image` to `[propext, Classical.choice, Quot.sound]`.

## Appendix: the statements, verbatim

Generated from the files of this commit: each file's body between its first `namespace` line and its last `end`, in file order.


### `Rv64mcFaithful/ProofF/Shared/Repr/Result.lean`

```lean
open RiscvZkvm.Rv64 LeanVM.Parameters

/-- **A `Result<E, VerifierError>` at `a`** (`GenF.Layouts.ResultE`) for the Model's `Option E`: `Ok` (tag `0`) with
the value's limbs, or the `Err` tag `1` (its payload unconstrained). -/
def ResultEAtH (m : MachineState) (a : Word) : Option E → Prop
  | some v => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.tag ∧
      m.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.f0) = (Model.limbs v).1 ∧
      m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.ResultE.Ok.f0 + 8)) = (Model.limbs v).2
  | none => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Err.tag

/-- **`VerifierError`'s variant count**: one past its last variant's index (`BytecodeShape`, `lib.rs`). -/
abbrev errVariants : Nat := GenF.Layouts.VerifierError.BytecodeShape.index + 1

/-- **A `VerifierError` discriminant at `a`** (a `Result`'s `Err.f0` word): it names a variant. A contract's `Err`
arm states this bound; an exact code (`StreamExhausted`, say) implies it and is optional, since the Model names no
error. -/
def ErrWordOk (m : MachineState) (a : Word) : Prop := (m.getMem a).toNat < errVariants

/-- A forwarded discriminant is not `Result<(), VerifierError>`'s `Ok` niche. -/
theorem ErrWordOk.ne_ok {m : MachineState} {a : Word} (h : ErrWordOk m a) :
    m.getMem a ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag := by
  intro e
  simp only [ErrWordOk, e] at h
  exact absurd h (by decide)
```

### `Rv64mcFaithful/ProofF/Whir/StackedOpening/Tails.lean`

```lean
open LeanVM.Parameters Rv64mc.Model
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail readOodFail sumcheckFail)
open LeanVM.Protocol.Verifier (FoldRound)

/-- The terminal check once the weight is `weight`: the residual, then `require`. -/
def residualRest (mu : Nat) (folded tail : List E) (claim weight : E) : TM Unit := do
  let residual ← TM.ofOption (multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail)
  TM.require (weight * residual = claim)

/-- The terminal branch once `checked()` held: the weight at `point = alphas ++ tail`, then `residualRest`. -/
def terminalRest (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (folded tail : List E) (claim : E) : TM Unit := do
  let point := alphas ++ tail
  let weight ← TM.ofOption (terminalWeightRust basis (config.folds.getD 0 0) glued point)
  residualRest mu folded tail claim weight

/-- After the final `sumcheck`: `checked()`, then the terminal branch. -/
def afterSumcheck (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (folded tail : List E) (claim : E) : TM Unit := do
  let checked ← TM.checked
  if !checked then Pure.pure () else terminalRest config basis glued alphas mu folded tail claim

/-- After the final checks: the `sumcheck`, then `afterSumcheck`. -/
def afterChecks (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (folded : List E) (claim : E) : TM Unit := do
  let (tail, claim) ← TM.sumcheck claim 3 (List.replicate mu none)
  afterSumcheck config basis glued alphas mu folded tail claim

/-- After the final level's `merkle`: the checks (where checked), then `afterChecks`. -/
def afterMerkleF (config : WhirConfigRust) (basis : List E → Option E) (level : Nat) (glued : List GluedClaimRust)
    (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (folded : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64))) : TM Unit := do
  TM.whenChecked (TM.ofOption (finalChecksRust subspace (lanesOfRust level) rounds folded queries words))
  afterChecks config basis glued alphas mu folded claim

/-- The final level's branch, from `folded`'s read. -/
def finalBody (config : WhirConfigRust) (basis : List E → Option E) (level foldCount : Nat) (s : WhirLocals)
    (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (blockLength : BitVec 64) (leafWords : Nat) : TM Unit := do
  let folded ← TM.nextScalars (2 ^ (mu % 64) + foldCount)
  TM.grindCheck 17
  let queries ← sampleQueriesRust blockLength (config.queries.getD level 0)
  let words ← TM.merkle s.currentRoot blockLength queries leafWords
  afterMerkleF config basis level s.glued claim alphas rounds mu subspace folded queries words

/-- A non-final level's glue once `batched` is known: the claim, `glued`, the next level. -/
def glueRest (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (mu : Nat) (nextRoot : List (BitVec 8))
    (oodPoint : List E) (oodValue : E) (queries : List (BitVec 64)) (lambda : E) (queryWeights : List E)
    (batched : E) : TM Unit :=
  let claim := claim + lambda * oodValue
  let glued := s.glued ++ [⟨lambda, alphas.length, .ood oodPoint⟩]
  let lambda2 := lambda * lambda
  let claim := claim + lambda2 * batched
  let glued := glued ++ [⟨lambda2, alphas.length, .queries mu queries queryWeights⟩]
  whirLevelsRust logN config basis (level + 1) rest ⟨claim, alphas, glued, nextRoot⟩

/-- A non-final level after its reads: `batched`, then `glueRest`. -/
def afterReads (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat)
    (subspace : SubspaceRust) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E)
    (queries : List (BitVec 64)) (lambda : E) (queryWeights : List E) (words : List (List (BitVec 64))) :
    TM Unit := do
  let batched ← TM.ofOption
    (batchedRust subspace mu (lanesOfRust level) rounds high queries words queryWeights)
  glueRest logN config basis level rest s claim alphas mu nextRoot oodPoint oodValue queries lambda queryWeights
    batched

/-- A non-final level's branch, from `commit`. -/
def nonFinalBody (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat)
    (subspace : SubspaceRust) (blockLength : BitVec 64) (leafWords : Nat) : TM Unit := do
  let nextFold := config.folds.getD (level + 1) 0
  let nextRate := config.logInvRates.getD (level + 1) 0
  let nextRoot ← TM.commit (mu - nextFold + nextRate) (2 * 2 ^ nextFold)
  let high ← TM.nextScalars foldCount
  let (oodPoint, oodValue) ← readOodRust mu 15
  TM.grindCheck 17
  let queries ← sampleQueriesRust blockLength (config.queries.getD level 0)
  let lambda ← TM.sample
  let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
  let words ← TM.merkle s.currentRoot blockLength queries leafWords
  afterReads logN config basis level rest s claim alphas rounds mu subspace nextRoot high oodPoint oodValue queries
    lambda queryWeights words

/-- A level after its fold rounds: `μ`, `Subspace::new`, the block length, the leaf words, then the branch. -/
def afterRounds (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) :
    TM Unit := do
  let mu := logN - alphas.length
  let subspace ← TM.ofOption (SubspaceRust.new mu)
  let blockLength := 1#64 <<< ((mu + levelRate) % 64)
  let lanes := 2 ^ (foldCount % 64)
  let leafWords := if level = 0 then lanes else 2 * lanes
  if level = config.folds.length - 1 then
    finalBody config basis level foldCount s claim alphas rounds mu subspace blockLength leafWords
  else nonFinalBody logN config basis level foldCount rest s claim alphas rounds mu subspace blockLength leafWords

/-- **A level, `j` of its rounds done**: the `f - j` rounds left from `(claim, alphas)`, the rounds done `rs` put
before theirs, then `afterRounds`. -/
def roundsRest (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (left : Nat) (claim : E) (alphas : List E) (rs : List FoldRound) :
    TM Unit := do
  let (claim, alphas, rounds) ← foldRoundsRust left claim alphas
  afterRounds logN config basis level foldCount levelRate rest s claim alphas (rs ++ rounds)

/-- **A level is its rounds, then `afterRounds`** (the Model's body, by definition). -/
theorem whirLevels_cons (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level f r : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) :
    whirLevelsRust logN config basis level ((f, r) :: rest) s =
      roundsRest logN config basis level f r rest s f s.claim s.alphas [] := by
  rw [whirLevelsRust]
  rfl

/-! ## The panics -/

/-- **A step `m` from `t`, then `k`**: `m` panics at `t` (`F`), or it returns and `k` holds after. -/
def Then {α : Type} (m : TM α) (F : TState → Prop) (k : α → TState → Prop) (t : TState) : Prop :=
  F t ∨ ∃ a t', m.run t = some (a, t') ∧ k a t'

/-- **The glued claims' panic** at `point`: `GluedWeight::evaluate`'s (`gluedFail`) at the first claim without a
value, every earlier one returning one (an `Err` ends the run). -/
def gluedSumFail (point : List E) : List GluedClaimRust → Prop
  | [] => False
  | g :: gs => gluedFail g.weight (point.drop g.foldStart) ∨
      (∃ v, g.weight.evaluate (point.drop g.foldStart) = some v) ∧ gluedSumFail point gs

/-- `terminalRest`'s panic: closure 1's (`basis` none), or a glued claim's; `residualRest` has none. -/
def terminalFail (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas tail : List E) : Prop :=
  let point := alphas ++ tail
  match basis (point.drop (config.folds.getD 0 0) ++ point.take (config.folds.getD 0 0)) with
  | none => True
  | some _ => gluedSumFail point glued

/-- `afterSumcheck`'s panic: checked, and `terminalRest`'s. -/
def afterSumcheckFail (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas tail : List E) (t : TState) : Prop :=
  t.checked = true ∧ terminalFail config basis glued alphas tail

/-- `afterChecks`' panic: `sumcheck`'s, or `afterSumcheck`'s. -/
def afterChecksFail (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (claim : E) : TState → Prop :=
  Then (TM.sumcheck claim 3 (List.replicate mu none)) (sumcheckFail 3 (List.replicate mu none) ([], claim))
    fun tc => afterSumcheckFail config basis glued alphas tc.1

/-- **The final checks' panic** (`finalChecksRust`'s rows): `fold_row`'s or `novel_eval`'s at the first check that
does not return, every earlier check passing (a mismatch is an `Err`). -/
def checksFail (subspace : SubspaceRust) (lanesOf : List (BitVec 64) → List E) (rounds : List FoldRound)
    (folded : List E) : List (BitVec 64 × List (BitVec 64)) → Prop
  | [] => False
  | qr :: rest =>
    match foldRowRust (lanesOf qr.2) (BF64.ofBitVec qr.1) rounds,
      novelEvalRust folded (subspace.at (BF64.ofBitVec qr.1)) with
    | some v, some e => v = e ∧ checksFail subspace lanesOf rounds folded rest
    | _, _ => True

/-- `afterMerkleF`'s panic: the checks' (where checked), or `afterChecks`'. -/
def afterMerkleFFail (config : WhirConfigRust) (basis : List E → Option E) (level : Nat)
    (glued : List GluedClaimRust) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat)
    (subspace : SubspaceRust) (folded : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64))) :
    TState → Prop :=
  Then (TM.whenChecked (TM.ofOption (finalChecksRust subspace (lanesOfRust level) rounds folded queries words)))
    (fun t => t.checked = true ∧ checksFail subspace (lanesOfRust level) rounds folded (queries.zip words))
    fun _ => afterChecksFail config basis glued alphas mu claim

/-- `finalBody`'s panic: `folded`'s `next_scalars`, the grind, then `afterMerkleF`'s. -/
def finalBodyFail (config : WhirConfigRust) (basis : List E → Option E) (level foldCount : Nat) (s : WhirLocals)
    (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (blockLength : BitVec 64) (leafWords : Nat) : TState → Prop :=
  Then (TM.nextScalars (2 ^ (mu % 64) + foldCount)) (nextScalarsFail (2 ^ (mu % 64) + foldCount)) fun folded =>
  Then (TM.grindCheck 17) (grindFail 17) fun _ =>
  Then (sampleQueriesRust blockLength (config.queries.getD level 0)) (fun _ => False) fun queries =>
  Then (TM.merkle s.currentRoot blockLength queries leafWords) (fun _ => False) fun words =>
  afterMerkleFFail config basis level s.glued claim alphas rounds mu subspace folded queries words

/-- `glueRest`'s panic: the next level's (`next`) at the glued locals. -/
def glueFail (next : WhirLocals → TState → Prop) (s : WhirLocals) (claim : E) (alphas : List E) (mu : Nat)
    (nextRoot : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (queries : List (BitVec 64)) (lambda : E)
    (queryWeights : List E) (batched : E) : TState → Prop :=
  let claim := claim + lambda * oodValue
  let glued := s.glued ++ [⟨lambda, alphas.length, .ood oodPoint⟩]
  let lambda2 := lambda * lambda
  let claim := claim + lambda2 * batched
  let glued := glued ++ [⟨lambda2, alphas.length, .queries mu queries queryWeights⟩]
  next ⟨claim, alphas, glued, nextRoot⟩

/-- `afterReads`' panic: the batched queries' (a `none` there is `novel_eval`'s or `fold_row`'s, each a panic), or
`glueRest`'s. -/
def afterReadsFail (next : WhirLocals → TState → Prop) (level : Nat) (s : WhirLocals) (claim : E)
    (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust) (nextRoot : List (BitVec 8))
    (high oodPoint : List E) (oodValue : E) (queries : List (BitVec 64)) (lambda : E) (queryWeights : List E)
    (words : List (List (BitVec 64))) : TState → Prop :=
  match batchedRust subspace mu (lanesOfRust level) rounds high queries words queryWeights with
  | none => fun _ => True
  | some batched =>
    glueFail next s claim alphas mu nextRoot oodPoint oodValue queries lambda queryWeights batched

/-- `nonFinalBody`'s panic: `commit`'s `next_scalars(2)`, `high`'s, `read_ood`'s, the grind, then `afterReads`'. -/
def nonFinalBodyFail (next : WhirLocals → TState → Prop) (config : WhirConfigRust) (level foldCount : Nat)
    (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (blockLength : BitVec 64) (leafWords : Nat) : TState → Prop :=
  let nextFold := config.folds.getD (level + 1) 0
  let nextRate := config.logInvRates.getD (level + 1) 0
  Then (TM.commit (mu - nextFold + nextRate) (2 * 2 ^ nextFold)) (nextScalarsFail 2) fun nextRoot =>
  Then (TM.nextScalars foldCount) (nextScalarsFail foldCount) fun high =>
  Then (readOodRust mu 15) (readOodFail mu) fun ood =>
  Then (TM.grindCheck 17) (grindFail 17) fun _ =>
  Then (sampleQueriesRust blockLength (config.queries.getD level 0)) (fun _ => False) fun queries =>
  Then TM.sample (fun _ => False) fun lambda =>
  let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
  Then (TM.merkle s.currentRoot blockLength queries leafWords) (fun _ => False) fun words =>
  afterReadsFail next level s claim alphas rounds mu subspace nextRoot high ood.1 ood.2 queries lambda queryWeights
    words

/-- `afterRounds`' panic: the branch's (`Subspace::new` never fails, so its `none` arm is dead). -/
def afterRoundsFail (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E)
    (level foldCount levelRate : Nat) (next : WhirLocals → TState → Prop) (s : WhirLocals) (claim : E)
    (alphas : List E) (rounds : List FoldRound) : TState → Prop :=
  let mu := logN - alphas.length
  match SubspaceRust.new mu with
  | none => fun _ => False
  | some subspace =>
    let blockLength := 1#64 <<< ((mu + levelRate) % 64)
    let lanes := 2 ^ (foldCount % 64)
    let leafWords := if level = 0 then lanes else 2 * lanes
    if level = config.folds.length - 1 then
      finalBodyFail config basis level foldCount s claim alphas rounds mu subspace blockLength leafWords
    else nonFinalBodyFail next config level foldCount s claim alphas rounds mu subspace blockLength leafWords

/-- **A fold round's panic** (`foldRoundRust`): `next_scalars(4)`'s, or `grind_check(7)`'s after it. -/
def roundFail : TState → Prop :=
  Then (TM.nextScalars 4) (nextScalarsFail 4) fun _ => grindFail 7

/-- **`roundsRest`'s panic**, `left` rounds left: round by round, then `afterRounds`'. -/
def roundsFail (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : Nat)
    (next : WhirLocals → TState → Prop) (s : WhirLocals) :
    Nat → E → List E → List FoldRound → TState → Prop
  | 0, claim, alphas, rs => afterRoundsFail logN config basis level foldCount levelRate next s claim alphas rs
  | left + 1, claim, alphas, rs => Then (foldRoundRust claim) roundFail fun cr =>
      roundsFail logN config basis level foldCount levelRate next s left cr.1 (alphas ++ [cr.2.alpha]) (rs ++ [cr.2])

/-- **`whirLevelsRust`'s panic** from `level`: none past the last level (`WhirNoTerminalLevel` is an `Err`); a
level's rounds' with the next level's as `next`. -/
def levelsFail (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) :
    Nat → List (Nat × Nat) → WhirLocals → TState → Prop
  | _, [], _ => fun _ => False
  | level, (f, r) :: rest, s =>
    roundsFail logN config basis level f r (levelsFail logN config basis (level + 1) rest) s f s.claim s.alphas []
```

### `Rv64mcFaithful/ProofF/Whir/StackedOpening/Contract.lean`

```lean
open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (powersP multilinearEvalEP)
open Rv64mc.Spec.Transcript (Apart)

/-- **What it writes besides its stack and the heap**: the transcript and the 32 bytes of `root` at `a1`. -/
def VsoOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Digest.byteSize)

/-- **Its arguments**, for the transcript `t` owning `bs`, the root's bytes `d`, the claims `cs` owning `cb`:
the transcript (`TranscPre`, its proof's blocks in use, the transcript and its `Proof` off the free heap); the root
at `a1` (8-aligned, readable, writable, off the free heap, apart from the transcript, its `Proof` and its blocks);
`a5` the claims' count and, where there are any, their 8-aligned slice readable, off the free heap and apart from
the transcript and the root, every claim's blocks in use in the heap and apart from both; every placed ring weight
fitting the stack (`PlacedFits`). -/
def VsoPre (env : EnvH) (t : Model.TState) (bs : List Hole) (d : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (cb : List Hole) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  TranscPre env (regs .x2) (regs .x10) t bs m ∧ (∀ b ∈ bs, b ∈ live) ∧
    OffFree env live (regs .x10) GenF.Layouts.Transcript.byteSize ∧
    OffFree env live (proofAddr m (regs .x10)) GenF.Layouts.Proof.byteSize ∧
    DigestAtH m (regs .x11) d ∧ (regs .x11).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x11) GenF.Layouts.Digest.byteSize ∧
    DstOk env (regs .x2) (regs .x11) GenF.Layouts.Digest.byteSize ∧
    OffFree env live (regs .x11) GenF.Layouts.Digest.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Digest.byteSize (regs .x10) GenF.Layouts.Transcript.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Digest.byteSize (proofAddr m (regs .x10)) GenF.Layouts.Proof.byteSize ∧
    (∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x11) GenF.Layouts.Digest.byteSize) ∧
    regs .x15 = BitVec.ofNat 64 cs.length ∧ StackClaimsSliceH m (regs .x14) cs cb ∧
    (cs = [] ∨ ((regs .x14).toNat % 8 = 0 ∧
      ReadOk env (regs .x2) (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      OffFree env live (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      Apart (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) (regs .x10)
        GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) (regs .x11) GenF.Layouts.Digest.byteSize)) ∧
    (∀ b ∈ cb, b ∈ live ∧ InHeapB env b ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.Transcript.byteSize ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x11) GenF.Layouts.Digest.byteSize) ∧
    PlacedFits (regs .x12).toNat cs

/-- **The Model's run** on the arguments. -/
def vsoRun (t : Model.TState) (d : List (BitVec 8)) (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) :
    Option (Unit × Model.TState) :=
  (Model.verifyStackedOpeningRust d (regs .x12).toNat (regs .x13).toNat cs).run t

/-! ## The panic

`Model.verifyStackedOpeningRust` is `none` both where the Rust returns an `Err` and where it panics. `vsoFail` is the
panic alone: the callees' own panic predicates (their contracts' stops) along the Model's run, at the first step that
does not return (`Tails.lean`'s `levelsFail` and its fragments). -/

/-- **Its panic** (WFcommon section 3; `BoolVerdict`'s obligation, rule 18): along `Model.verifyStackedOpeningRust`,
`dot`'s (`DotStop`) for the target, or the levels' (`levelsFail`) with closure 1 (`basisRust`) as the basis. -/
def vsoFail (t : Model.TState) (d : List (BitVec 8)) (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) :
    Prop :=
  cs.length ≤ 512 ∧ ∃ c t₁, Model.TM.sample.run t = some (c, t₁) ∧
    let scales := (Model.powersM (Model.limbs c) cs.length).map Model.ofLimbsW
    match Model.dotRust scales (cs.map (·.2)), Model.deriveConfigRust (regs .x12).toNat (regs .x13).toNat with
    | none, _ => True
    | some _, none => False
    | some target, some cfg => levelsFail (regs .x12).toNat cfg (basisRust cs scales) 0
        (cfg.folds.zip cfg.logInvRates) ⟨target, [], [], d⟩ t₁

/-- **Its result, two-sided**: `Ok` (the niche `2^64 - 1` in `a0`) and the transcript the Model's, its `proof`
reference kept, where the Model is `some`; another word in `a0` and no panic (`vsoFail`) where it is `none`. -/
def VsoPost (env : EnvH) (t : Model.TState) (bs : List Hole) (d : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  match vsoRun t d cs regs with
  | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
      TranscriptAtH env m' (regs .x10) t' bs ∧ proofAddr m' (regs .x10) = proofAddr m (regs .x10)
  | none => r' .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ ¬ vsoFail t d cs regs

/-! ## The peak -/

/-- **`glued`'s growth** to `k` claims: `grow_one`'s capacities `4`, `8`, ... (`collectCaps`), `80`-byte claims. -/
def growGluedP (k : Nat) : Nat := ((collectCaps k).map fun c => alignSize (GenF.Layouts.GluedClaim.byteSize * c)).sum

/-- **A level's common part** for `f` folds and `μ` variables left: `rounds`' buffer, the rounds' `next_scalars(4)`,
`Subspace::new(μ)` (roots and inverses). -/
def commonP (f mu : Nat) : Nat :=
  allocP (GenF.Layouts.FoldRound.byteSize * f) + f * collectP 4 + subspaceP mu 0

/-- **The lanes of one opened row** at a level of `f` folds: `lanes_of`'s `Vec<E>` of `2^f` lanes. -/
def lanesBP (f : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * 2 ^ (f % 64))

/-- **The leaf words of a level** (`whirLevelsRust`'s `leafWords`). -/
def leafWordsOf (level f : Nat) : Nat := if level = 0 then 2 ^ (f % 64) else 2 * 2 ^ (f % 64)

/-- **One query of a non-final level**: `Subspace::at`, `novel_eval(&high, &what)`, `lanes_of` (`fold_row` frees it). -/
def queryNFP (f mu : Nat) : Nat :=
  allocP (GenF.Layouts.K.byteSize * rootsLen mu) + novelP f (List.replicate (rootsLen mu) 0) + lanesBP f

/-- **A non-final level's peak**: the common part, `commit`'s `next_scalars(2)`, `high`, `read_ood`, the queries,
their weights (`powers`), `merkle`, and every query. -/
def nonFinalP (level f mu q : Nat) : Nat :=
  commonP f mu + collectP 2 + collectP f + readOodP mu + allocP (8 * q) + powersP q + merkleP (leafWordsOf level f) q +
    q * queryNFP f mu

/-- **One final check**: `lanes_of`, `Subspace::at`, `novel_eval(&folded, &what)`. -/
def queryFP (f mu : Nat) : Nat :=
  lanesBP f + allocP (GenF.Layouts.K.byteSize * rootsLen mu) +
    novelP (2 ^ (mu % 64) + f) (List.replicate (rootsLen mu) 0)

/-- **The final level's peak**, `a` the alphas after its rounds and `prev` the earlier levels' `(μ, q)`: the common
part, `folded`, the queries, `merkle`, the checks, `vec![None; μ]`, `sumcheck`, the point and its rotation
(`concat`s), closure 1, every glued claim's evaluation (an `Ood` none, a `Queries` `subspaceP`), and
`multilinear_eval`. -/
def finalP (cs : List (Model.StackWeightRust × E)) (level f mu q a : Nat) (prev : List (Nat × Nat)) : Nat :=
  commonP f mu + collectP (2 ^ (mu % 64) + f) + allocP (8 * q) + merkleP (leafWordsOf level f) q + q * queryFP f mu +
    allocP (GenF.Layouts.OptionE.byteSize * mu) + sumcheckP 3 mu + 2 * allocP (GenF.Layouts.E.byteSize * (a + mu)) +
    closure1P (a + mu) cs + (prev.map fun p => subspaceP p.1 p.2).sum + multilinearEvalEP (2 ^ (mu % 64)) mu

/-- **The levels' peaks** from `level` on, over the `(fold, rate)` pairs left, `a` the alphas before the level and
`prev` the earlier levels' `(μ, q)`: as `Model.whirLevelsRust` walks them, the final level the last. -/
def levelsP (logN : Nat) (cfg : Model.WhirConfigRust) (cs : List (Model.StackWeightRust × E)) :
    List (Nat × Nat) → Nat → Nat → List (Nat × Nat) → Nat
  | [], _, _, _ => 0
  | (f, _) :: rest, level, a, prev =>
    let mu := logN - (a + f)
    let q := cfg.queries.getD level 0
    if level = cfg.folds.length - 1 then finalP cs level f mu q (a + f) prev
    else nonFinalP level f mu q + levelsP logN cfg cs rest (level + 1) (a + f) (prev ++ [(mu, q)])

/-- **`verify_stacked_opening`'s peak**: `values`, `scales` (`powers`), `derive_config` (W1's `configP`), then from
the ladder `alphas`' growth to every fold's alpha, `glued`'s to two claims per non-final level, and the levels. -/
def vsoP (logN rate : Nat) (cs : List (Model.StackWeightRust × E)) : Nat :=
  allocP (GenF.Layouts.E.byteSize * cs.length) + powersP cs.length + 256 +
    match Model.deriveConfigRust logN rate with
    | none => 0
    | some cfg => collectP cfg.folds.sum + growGluedP (2 * (cfg.folds.length - 1)) +
        levelsP logN cfg cs (cfg.folds.zip cfg.logInvRates) 0 0 []

/-- **`verify_stacked_opening(transcript, root, stack_log, log_inv_rate, claims)`**, for every transcript `t` owning
`bs`, root `d` and claims `cs` owning `cb`: `VsoPost`, two-sided; it stops only without `Room` for `vsoP` or where
it panics (`vsoFail`). It writes its stack, the transcript, the root's 32 bytes, the allocator's static and the heap
outside the blocks in use. -/
def VsoC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (d : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (cb : List Hole), ScopedXTH env p i need (VsoPre env t bs d cs cb)
    (fun _ _ regs m r' m' => VsoPost env t bs d cs regs m r' m') VsoOut
    (fun regs _ => vsoP (regs .x12).toNat (regs .x13).toNat cs) (fun _ _ regs _ => vsoFail t d cs regs)
```

### `Rv64mcFaithful/ProofF/Shared/Contracts/Whir.lean`

```lean
open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff LeanVM.Parameters

/-- The grind bits the compiled `read_ood` fixes (`FOLD`'s OOD grind, `15` at both call sites). -/
abbrev readOodBits : Nat := 15

/-- **`read_ood`'s panic**: `absorb`'s assertion, in the grind, or in the value's `next_scalar` after the grind and
the samples succeed. -/
def readOodFail (vars : Nat) (t : Model.TState) : Prop :=
  grindFail readOodBits t ∨ ∃ t₁, (Model.TM.grindCheck readOodBits).run t = some ((), t₁) ∧
    ∃ z t₂, (Model.TM.samples vars).run t₁ = some (z, t₂) ∧ nextScalarFail t₂

/-- **`read_ood`'s peak and drift**: the samples' buffer. -/
def readOodP (vars : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * vars)

/-- **`read_ood`'s result, two-sided**: `Ok((z, v))` with `z`'s buffer new, capacity `vars`, and the transcript the
Model's; or the `Err` niche, its payload a variant (`ErrWordOk`), the live set as at entry, and no panic. -/
def ReadOodPost (env : EnvH) (t : Model.TState) (bs live : List Hole) (regs : Reg → Word) (m : MachineState)
    (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.readOodRust (regs .x12).toNat readOodBits).run t with
  | some ((z, v), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (z.map Model.limbs) bufs ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.VecEE.f0 + GenF.Layouts.Vec.cap)) = regs .x12 ∧
      EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs v) ∧
      TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => live'.Perm live ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
        BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧ ¬ readOodFail (regs .x12).toNat t

/-- **`read_ood(transcript, vars, 15) -> Result<(Vec<E>, E), VerifierError>`** (`sret` slot in `a0`, transcript in
`a1`, `vars` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), `ReadOodPost`; it stops
only without `Room` for `readOodP vars` or at the panic (`readOodFail`). It writes its stack, the slot, the
transcript and the heap outside the blocks in use. -/
def ReadOodC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m)
    (fun live _ _ regs m _ m' live' => ReadOodPost env t bs live regs m m' live')
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => readOodP (regs .x12).toNat) (fun regs _ => readOodP (regs .x12).toNat)
    (fun _ _ _ regs _ => readOodFail (regs .x12).toNat t)
```

### `Rv64mcFaithful/ProofF/Whir/Callees.lean`

```lean
open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.ProofF.Shared.Contracts (eqAboveP)

/-! ## `novel_eval` -/

/-- **The `K` words `ks` from `ptr`**, the end below `2^64`. -/
def KListAtH (m : MachineState) (ptr : Word) (ks : List Word) : Prop :=
  ptr.toNat + GenF.Layouts.K.byteSize * ks.length < 2 ^ 64 ∧
    ∀ k (h : k < ks.length), m.getMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k)) = ks[k]

/-- **A slice `&[K]` at `(ptr, len)`** for a callee whose stack pointer is `sp` (`ESliceH`'s shape): `len` the
length, the words from `ptr`, and a nonempty slice's pointer 8-aligned and its bytes in a window and outside the
callee's stack. -/
def KSliceH (env : EnvH) (sp ptr len : Word) (ks : List Word) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 ks.length ∧ KListAtH m ptr ks ∧
    (ks = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (GenF.Layouts.K.byteSize * ks.length) = true ∧
      (ptr.toNat + GenF.Layouts.K.byteSize * ks.length ≤ env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat)))

/-- **`novel_basis`'s growth** for `count` coefficients, over the `what` left, the basis of `len` elements in a
buffer of `cap`: per pass (while `len < count`), the products' `Vec` of `len` elements, then `extend`'s
`do_reserve_and_handle` where `cap < 2 len`, to `max (2 cap) (2 len) 4` elements (`RawVec`'s amortized growth, at
least `4` for an 8-byte element). -/
def novelGrowP (count : Nat) : List Word → Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: what, len, cap =>
    if count ≤ len then 0 else
      let cap' := if cap < 2 * len then max (max (2 * cap) (2 * len)) 4 else cap
      allocP (GenF.Layouts.K.byteSize * len) +
        (if cap < 2 * len then allocP (GenF.Layouts.K.byteSize * cap') else 0) + novelGrowP count what (2 * len) cap'

/-- **`novel_eval`'s peak**: `vec![K(1)]`, then `novel_basis`'s growth. -/
def novelP (count : Nat) (what : List Word) : Nat := allocP GenF.Layouts.K.byteSize + novelGrowP count what 1 1

/-- **`novel_eval`'s arguments**: both slices readable by it and kept. -/
def NovelEvalPre (env : EnvH) (cs : List E) (what : List Word) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  ESliceH env (regs .x2) (regs .x10) (regs .x11) cs m ∧
    KeptH env live [] (regs .x2) (regs .x10) (GenF.Layouts.E.byteSize * cs.length) ∧
    KSliceH env (regs .x2) (regs .x12) (regs .x13) what m ∧
    KeptH env live [] (regs .x2) (regs .x12) (GenF.Layouts.K.byteSize * what.length)

/-- **`novel_eval(coefficients, what) -> E`**, for every coefficients `cs` and `what`: where
`Model.novelEvalRust cs what` has a value, its limbs in `a0`, `a1`; it stops only without `Room` for
`novelP cs.length what` or where the Model is `none` (`novel_basis`'s `assert!`). It writes its stack, the allocator's
static and the heap outside the blocks in use. -/
def NovelEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (cs : List E) (what : List Word), ScopedXTH env p i need (NovelEvalPre env cs what)
    (fun _ _ _ _ r' _ => ∃ v, Model.novelEvalRust cs (what.map BF64.ofBitVec) = some v ∧
      r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => novelP cs.length what)
    (fun _ _ _ _ => Model.novelEvalRust cs (what.map BF64.ofBitVec) = none)

/-! ## `GluedWeight::evaluate` -/

/-- **A `GluedWeight` at `a` is `g`, owning `bs`** (`GenF.Layouts.GluedWeight`, niche-encoded): `Ood(point)` the
niche `2^64 - 1` in its first word and the point's `Vec<E>` at its field; `Queries` its `queries`' `Vec<u64>`, its
`query_weights`' `Vec<E>` (owning the blocks after the queries'), and `message_log` (below `2^64`). The `Queries`
first word, the queries' capacity, is below `2^61` (`VecAtH`), so never the niche. -/
def GluedWeightAtH (M : MachineState) (a : Word) : Model.GluedWeightRust → List Hole → Prop
  | .ood point, bs =>
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.GluedWeight.Ood.tag ∧
        EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Ood.f0) (point.map Model.limbs) bs
  | .queries ml qs qw, bs => ml < 2 ^ 64 ∧ ∃ bq bw, bs = bq ++ bw ∧
      U64VecAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Queries.queries) qs bq ∧
      EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Queries.query_weights) (qw.map Model.limbs) bw ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Queries.message_log) = BitVec.ofNat 64 ml

/-- **`GluedWeight::evaluate`'s panic**: `eq_eval`'s `assert_eq!` on an `Ood` point of another length. -/
def gluedFail (g : Model.GluedWeightRust) (x : List E) : Prop :=
  ∃ pt, g = .ood pt ∧ pt.length ≠ x.length

/-- **The number of `Subspace::new(mu)`'s roots** (`Model.subspaceRootsRust`'s length), so of its inverses and of
every `Subspace::at`'s values. -/
def rootsLen (mu : Nat) : Nat := ((Model.subspaceRootsRust mu).map List.length).getD 0

/-- **`Subspace::new(mu)` and `q` of its `at`s**: `subspace_roots`' peak (W1's `rootsP`), the inverses' buffer, one
`at` buffer per query. -/
def subspaceP (mu q : Nat) : Nat :=
  (48 * mu + 128) + allocP (GenF.Layouts.K.byteSize * rootsLen mu) +
    q * allocP (GenF.Layouts.K.byteSize * rootsLen mu)

/-- **`GluedWeight::evaluate`'s peak**: none for `Ood`; for `Queries` where `message_log` is `x`'s length,
`Subspace::new` and one `Subspace::at` per query weight zipped with a query (`subspaceP`); none where
`induced_weight` returns its `Err` first. -/
def gluedP (g : Model.GluedWeightRust) (x : List E) : Nat :=
  match g with
  | .ood _ => 0
  | .queries ml qs qw => if ml = x.length then subspaceP ml (min qs.length qw.length) else 0

/-- **`GluedWeight::evaluate`'s arguments**: the `sret` slot (F's `SlotH`) of a `Result<E, _>`; the weight `g` at
`a1`, 8-aligned, readable and kept, owning blocks in use in the heap; `x` at `(a2, a3)` readable and kept; the slot
apart from the weight and from a nonempty `x`. -/
def GluedEvalPre (env : EnvH) (g : Model.GluedWeightRust) (x : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    (regs .x11).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x11) GenF.Layouts.GluedWeight.byteSize ∧
    KeptH env live [] (regs .x2) (regs .x11) GenF.Layouts.GluedWeight.byteSize ∧
    (∃ gb, GluedWeightAtH m (regs .x11) g gb ∧ ∀ b ∈ gb, b ∈ live ∧ InHeapB env b) ∧
    ESliceH env (regs .x2) (regs .x12) (regs .x13) x m ∧
    KeptH env live [] (regs .x2) (regs .x12) (GenF.Layouts.E.byteSize * x.length) ∧
    Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11)
      GenF.Layouts.GluedWeight.byteSize ∧
    (x = [] ∨ Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x12)
      (GenF.Layouts.E.byteSize * x.length))

/-- **`GluedWeight::evaluate(&self, x) -> Result<E, VerifierError>`**, for every weight `g` and point `x`: the
Model's `Option E` in the slot (`ResultEAtH`), its `none` only without a panic and with a variant's discriminant at
`Err.f0` (`ErrWordOk`); it stops only without `Room` for
`gluedP g x` or at `eq_eval`'s assertion (`gluedFail`). It writes its stack, the slot, the allocator's static and
the heap outside the blocks in use. -/
def GluedEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (g : Model.GluedWeightRust) (x : List E), ScopedXTH env p i need (GluedEvalPre env g x)
    (fun _ _ regs _ _ m' => match g.evaluate x with
      | some v => ResultEAtH m' (regs .x10) (some v)
      | none => ResultEAtH m' (regs .x10) none ∧
          ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ gluedFail g x)
    (SlotOut GenF.Layouts.ResultE.byteSize) (fun _ _ => gluedP g x) (fun _ _ _ _ => gluedFail g x)

/-! ## `verify_stacked_opening`'s closure 1, `evaluate_basis` -/

/-- **The `n` claims `cs` from `ptr`** (`&[(StackWeight, E)]`), owning `bs`: claim `k`'s weight at `ptr + 80 k`
owning the `k`-th group of `bs` (`StackWeightAtH`, F's), its value at `+ 64`; the end below `2^64`. -/
def StackClaimsSliceH (M : MachineState) (ptr : Word) (cs : List (Model.StackWeightRust × E)) (bs : List Hole) :
    Prop :=
  ptr.toNat + GenF.Layouts.StackClaim.byteSize * cs.length < 2 ^ 64 ∧
    ∃ ebs : List (List Hole), ebs.length = cs.length ∧ bs = ebs.flatten ∧
      ∀ k (h : k < cs.length) (h' : k < ebs.length),
        StackWeightAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k + GenF.Layouts.StackClaim.f0))
          cs[k].1 ebs[k] ∧
        EAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k + GenF.Layouts.StackClaim.f1))
          (Model.limbs cs[k].2)

/-- **Every placed ring weight fits the point**: `variables` at most `n`, so `&x[..variables]` and `eq_above`'s
`len - variables` never panic. Where it fails the Rust panics and the Model (`take`, `drop`) does not. -/
def PlacedFits (n : Nat) (cs : List (Model.StackWeightRust × E)) : Prop :=
  ∀ c ∈ cs, ∀ pl w, c.1 = .placedRing pl w → pl.variableCount ≤ n

/-- **`evaluate_basis(point)`**, the Model's closure in `verifyStackedOpeningRust`, verbatim. -/
def basisRust (cs : List (Model.StackWeightRust × E)) (scales : List E) (point : List E) : Option E := do
  let weights ← cs.mapM fun c ↦ c.1.evaluate point
  Model.dotRust scales weights

/-- **`RingWeight::evaluate`'s peak** at a point it accepts: `ring_weight`'s copy of its point, after its
`assert_eq!` of the lengths. -/
def ringEvalP (w : Model.RingWeightRust) : Nat := allocP (GenF.Layouts.E.byteSize * w.point.length)

/-- **One weight's peak** at a point of `n` coordinates: `eq_eval` none; a ring weight's evaluation; a placed one's
`eq_above` (F's `eqAboveP`) and evaluation. -/
def stackWeightP (n : Nat) : Model.StackWeightRust → Nat
  | .eq _ => 0
  | .ring w => ringEvalP w
  | .placedRing pl w => eqAboveP (n - pl.variableCount) + ringEvalP w

/-- **The closure's peak**: the weights' buffer, then every weight's evaluation. -/
def closure1P (n : Nat) (cs : List (Model.StackWeightRust × E)) : Nat :=
  allocP (GenF.Layouts.E.byteSize * cs.length) + (cs.map fun c => stackWeightP n c.1).sum

/-- **The closure's arguments**: its environment at `a0` (8-aligned, readable, kept): the claims' pointer and their
count, then the address of `scales`' `Vec` header, whose pointer and length give `scales` (`ESliceH`, kept); the
claims (`StackClaimsSliceH`, readable and kept, their blocks in use in the heap); the point at `(a1, a2)`, readable
and kept; every placed ring weight fitting it. -/
def Closure1Pre (env : EnvH) (cs : List (Model.StackWeightRust × E)) (scales pt : List E) (live : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x10) 24 ∧ KeptH env live [] (regs .x2) (regs .x10) 24 ∧
    m.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 cs.length ∧
    (cs = [] ∨ ((m.getMem (regs .x10)).toNat % 8 = 0 ∧
      ReadOk env (regs .x2) (m.getMem (regs .x10)) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      KeptH env live [] (regs .x2) (m.getMem (regs .x10)) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      ∃ cb, StackClaimsSliceH m (m.getMem (regs .x10)) cs cb ∧ ∀ b ∈ cb, b ∈ live ∧ InHeapB env b)) ∧
    (m.getMem (regs .x10 + 16#64)).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (m.getMem (regs .x10 + 16#64)) 24 ∧
    KeptH env live [] (regs .x2) (m.getMem (regs .x10 + 16#64)) 24 ∧
    ESliceH env (regs .x2) (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64))
      (m.getMem (m.getMem (regs .x10 + 16#64) + 16#64)) scales m ∧
    KeptH env live [] (regs .x2) (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64))
      (GenF.Layouts.E.byteSize * scales.length) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * pt.length) ∧
    PlacedFits pt.length cs

/-- **`evaluate_basis(point) -> E`**, for every claims `cs`, scales and point: where `basisRust` has a value, its
limbs in `a0`, `a1`; it stops only without `Room` for `closure1P` or where `basisRust` is `none` (a weight's
assertion, or `dot`'s). It writes its stack, the allocator's static and the heap outside the blocks in use. -/
def Closure1C (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (cs : List (Model.StackWeightRust × E)) (scales pt : List E), ScopedXTH env p i need
    (Closure1Pre env cs scales pt)
    (fun _ _ _ _ r' _ => ∃ v, basisRust cs scales pt = some v ∧
      r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => closure1P pt.length cs) (fun _ _ _ _ => basisRust cs scales pt = none)
```

### `Rv64mcFaithful/ProofF/Whir/StackedOpening/Cuts.lean`

```lean
open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (powersP multilinearEvalEP)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open _root_.Rv64mc.ProofF.StackedOpening (Mid blkS blkJ blocks blkG vecBlocks)
open LeanVM.Protocol.Verifier (FoldRound)

/-- **One call of `verify_stacked_opening`**: the entry's registers and memory and the contract's ghosts (the
transcript's state and its proof's blocks, the root's bytes, the claims and their blocks, the blocks in use, the
top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  t : Model.TState
  bs : List Hole
  d : List (BitVec 8)
  cs : List (Model.StackWeightRust × E)
  cb : List Hole
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x380`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffc80#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The claims' count. -/
def n : Nat := X.cs.length

/-- `stack_log`. -/
def logN : Nat := (X.regs .x12).toNat

/-- `log_inv_rate`. -/
def rate : Nat := (X.regs .x13).toNat

/-- The entry's write set (`VsoC`'s). -/
def Wr : Word → Prop := HeapW X.env X.live [] VsoOut X.regs X.m

/-- The function's Model run from the entry's state. -/
def run : Option (Unit × Model.TState) := vsoRun X.t X.d X.cs X.regs

end Ctx

/-- The ladder's `(fold, rate)` pairs. -/
def pairsOf (cfg : Model.WhirConfigRust) : List (Nat × Nat) := cfg.folds.zip cfg.logInvRates

/-! ## The Model -/

/-- **The rest of the run from `t'` is `k`**: the function's Model run from the entry's state is `k`'s from `t'`. -/
def Rest (X : Ctx) (k : Model.TM Unit) (t' : Model.TState) : Prop := X.run = k.run t'

/-- **The panic from `t'` is `P`** (`BoolVerdict`'s side, WFcommon rule 18: a part keeps it apart from the `Ok`
path): the call panics (`vsoFail`) exactly where the rest does from `t'`, `P` the panic of the cut's `Rest`
(`Tails.lean`'s fragment of the same name with `Fail`). -/
def PRest (X : Ctx) (P : Model.TState → Prop) (t' : Model.TState) : Prop := vsoFail X.t X.d X.cs X.regs ↔ P t'

/-- **The level `ℓ`'s rest**: `Model.whirLevelsRust` from `ℓ` with the locals `s`. -/
def levelRest (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) :
    Model.TM Unit :=
  Model.whirLevelsRust X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop ℓ) s

/-- `levelRest`'s panic. -/
def levelFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) :
    Model.TState → Prop :=
  levelsFail X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop ℓ) s

/-- The next level's panic, as a non-final level's fragments take it. -/
def nextOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) : Model.WhirLocals → Model.TState → Prop :=
  levelFail X cfg sc (ℓ + 1)

/-- The folds of level `ℓ`. -/
def foldOf (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := cfg.folds.getD ℓ 0

/-- The rate of level `ℓ`. -/
def rateOf (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := cfg.logInvRates.getD ℓ 0

/-- **The config's shape**: `derive_config` gave `cfg`, its three lists of one length `L ≥ 1` (`DeriveConfigC`'s
post), and `ℓ` a level. -/
def LvOk (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) : Prop :=
  Model.deriveConfigRust X.logN X.rate = some cfg ∧ cfg.logInvRates.length = cfg.folds.length ∧
    cfg.queries.length = cfg.folds.length ∧ ℓ < cfg.folds.length

/-! ## The budget -/

/-- The alphas before level `ℓ`. Every cut states `|alphas|` through it: `aBefore ℓ` at C2, plus `j` in the rounds,
plus `f` after them, so a cut's budget in `X.logN - |al|` is `vsoP`'s in `muOf`. -/
def aBefore (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := (cfg.folds.take ℓ).sum

/-- `μ` at level `ℓ`: the variables left after its rounds. -/
def muOf (logN : Nat) (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := logN - (aBefore cfg ℓ + foldOf cfg ℓ)

/-- The earlier levels' `(μ, q)`. -/
def prevOf (logN : Nat) (cfg : Model.WhirConfigRust) (ℓ : Nat) : List (Nat × Nat) :=
  (List.range ℓ).map fun k => (muOf logN cfg k, cfg.queries.getD k 0)

/-- **Level `ℓ`'s term of `vsoP`** (`levelsP`'s summand). -/
def levelP (logN : Nat) (cfg : Model.WhirConfigRust) (cs : List (Model.StackWeightRust × E)) (ℓ : Nat) : Nat :=
  if ℓ = cfg.folds.length - 1 then
    finalP cs ℓ (foldOf cfg ℓ) (muOf logN cfg ℓ) (cfg.queries.getD ℓ 0) (aBefore cfg ℓ + foldOf cfg ℓ)
      (prevOf logN cfg ℓ)
  else nonFinalP ℓ (foldOf cfg ℓ) (muOf logN cfg ℓ) (cfg.queries.getD ℓ 0)

/-- **`vsoP`'s terms before the levels but the growth**: `values`, `scales`, `derive_config`. -/
def baseP (n : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * n) + powersP n + 256

/-- **The growth spent so far**: `alphas`' buffers to `na` alphas and `glued`'s to `ng` claims. `Lv` adds it to a
cut's `δ` for the cut's own `|alphas|` and `|glued|`, so each push charges exactly its buffer; `vsoP`'s growth
constants bound it (`|alphas| ≤ Σ folds`, `|glued| ≤ 2 (L - 1)`, both growths monotone). -/
def grownP (na ng : Nat) : Nat := collectP na + growGluedP ng

/-- **The budget at level `ℓ`'s head** but the growth: `baseP` and the earlier levels' terms. -/
def prefixP (logN : Nat) (cfg : Model.WhirConfigRust) (cs : List (Model.StackWeightRust × E)) (ℓ : Nat) : Nat :=
  baseP cs.length + ((List.range ℓ).map (levelP logN cfg cs)).sum

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x378) = X.regs .x1 ∧ M.getMem (X.at_ 0x370) = X.regs .x8 ∧
    M.getMem (X.at_ 0x368) = X.regs .x9 ∧ M.getMem (X.at_ 0x360) = X.regs .x18 ∧
    M.getMem (X.at_ 0x358) = X.regs .x19 ∧ M.getMem (X.at_ 0x350) = X.regs .x20 ∧
    M.getMem (X.at_ 0x348) = X.regs .x21 ∧ M.getMem (X.at_ 0x340) = X.regs .x22 ∧
    M.getMem (X.at_ 0x338) = X.regs .x23 ∧ M.getMem (X.at_ 0x330) = X.regs .x24 ∧
    M.getMem (X.at_ 0x328) = X.regs .x25 ∧ M.getMem (X.at_ 0x320) = X.regs .x26 ∧
    M.getMem (X.at_ 0x318) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The arguments' first slots** (labels 0 to 23): `a1`, `a2`, `a5`, `16 a5`. -/
def ArgsE (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0xe0) = X.regs .x11 ∧ M.getMem (X.at_ 0xf8) = X.regs .x12 ∧
    M.getMem (X.at_ 0x110) = X.regs .x15 ∧ M.getMem (X.at_ 0xf0) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.n)

/-- **The arguments' slots**: `ArgsE`, then (labels 144, 145) the allocator's static and `a0`. -/
def Args (X : Ctx) (M : MachineState) : Prop :=
  ArgsE X M ∧ M.getMem (X.at_ 0x100) = X.regs .x10 ∧ M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap

/-- **`values`** (labels 24 to 50): the buffer at the pointer in `0x108` (capacity `n` in `0x110`), owning `bV`
(`Chain.blkG`'s block), holding the claims' values. -/
def ValsAt (X : Ctx) (M : MachineState) (bV : List Hole) : Prop :=
  BufH (M.getMem (X.at_ 0x108)) (GenF.Layouts.E.byteSize * X.n) bV ∧
    (M.getMem (X.at_ 0x108)).toNat + GenF.Layouts.E.byteSize * X.n < 2 ^ 64 ∧
    EListAtH M (M.getMem (X.at_ 0x108)) (X.cs.map fun c => Model.limbs c.2)

/-- **`scales`** at `0x1f0` owning `bS`, and closure 1's environment `(claims, n, &scales)` at `0x208`. -/
def ScAt (X : Ctx) (M : MachineState) (sc : List E) (bS : List Hole) : Prop :=
  EVecAtH M (X.at_ 0x1f0) (sc.map Model.limbs) bS ∧ M.getMem (X.at_ 0x208) = X.regs .x14 ∧
    M.getMem (X.at_ 0x210) = X.regs .x15 ∧ M.getMem (X.at_ 0x218) = X.at_ 0x1f0

/-- **A buffer of `cap` elements of `sz` bytes at `ptr`** owning `bs`, holding `xs` by `ElemAt` (a `Vec` whose header
the frame keeps in slots of its own). -/
def BodyAtH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → Prop) (M : MachineState) (cap : Nat)
    (ptr : Word) (xs : List α) (bs : List Hole) : Prop :=
  xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧ BufH ptr (sz * cap) bs ∧
    ∀ k (h : k < xs.length), ElemAt M (ptr + BitVec.ofNat 64 (sz * k)) xs[k]

/-- **A `Vec` whose capacity, pointer and (optionally) length are the slots `c`, `p`, `l`**. -/
def SlotsVecH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → Prop) (X : Ctx) (M : MachineState)
    (c p : Nat) (l : Option Nat) (xs : List α) (bs : List Hole) : Prop :=
  ∃ cap, M.getMem (X.at_ c) = BitVec.ofNat 64 cap ∧
    (l.elim True fun l => M.getMem (X.at_ l) = BitVec.ofNat 64 xs.length) ∧
    BodyAtH sz ElemAt M cap (M.getMem (X.at_ p)) xs bs

/-- A `usize` element. -/
def UsizeAt (M : MachineState) (a : Word) (k : Nat) : Prop := k < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 k

/-- **The config** (labels 97 to 146), its fields copied to the frame: `log_inv_rates` (capacity `0xa0`, pointer
`0xd8`) owning `bR`, `folds` (`0xd0`, `0xb8`, length `0xb0`) owning `bF`, `queries`' pointer `0x98` (static data);
`min |log_inv_rates| |folds|` in `0x88` (the zip's length, labels 116 to 122), `|folds| - 1` in `0x60`, `|queries|`
in `0x258` and `|queries| + 1` in `0x90`. -/
def CfAt (X : Ctx) (M : MachineState) (cfg : Model.WhirConfigRust) (bR bF : List Hole) : Prop :=
  SlotsVecH 8 UsizeAt X M 0xa0 0xd8 none cfg.logInvRates bR ∧
    SlotsVecH 8 UsizeAt X M 0xd0 0xb8 (some 0xb0) cfg.folds bF ∧
    (∀ k (h : k < cfg.queries.length),
      (M.getMem (X.at_ 0x98) + BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 cfg.queries[k]) ∈ X.env.data) ∧
    M.getMem (X.at_ 0x88) = BitVec.ofNat 64 (min cfg.logInvRates.length cfg.folds.length) ∧
    M.getMem (X.at_ 0x60) = BitVec.ofNat 64 (cfg.folds.length - 1) ∧
    M.getMem (X.at_ 0x258) = BitVec.ofNat 64 cfg.queries.length ∧
    M.getMem (X.at_ 0x90) = BitVec.ofNat 64 (cfg.queries.length + 1)

/-- **The slots a level's set-up writes** (labels 171 to 177; at level 0's head not yet): `0x7ff..f8` in `0x78`,
`|queries|` in `0x80`, `ℓ + 1` in `0xc0` (`0xc0` holds `ℓ` at the head of `ℓ ≥ 1`, written by the level before). -/
def Cf1 (X : Ctx) (M : MachineState) (cfg : Model.WhirConfigRust) (c0 : Nat) : Prop :=
  M.getMem (X.at_ 0x78) = 0x7ffffffffffffff8#64 ∧ M.getMem (X.at_ 0x80) = BitVec.ofNat 64 cfg.queries.length ∧
    M.getMem (X.at_ 0xc0) = BitVec.ofNat 64 c0

/-- **A `GluedClaim`** at `a` owning `bs`: its weight (`GluedWeightAtH`), `scalar`, `fold_start`. -/
def GluedClaimAtH (M : MachineState) (a : Word) (g : Model.GluedClaimRust) (bs : List Hole) : Prop :=
  GluedWeightAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedClaim.weight) g.weight bs ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedClaim.scalar) (Model.limbs g.scalar) ∧ g.foldStart < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.GluedClaim.fold_start) = BitVec.ofNat 64 g.foldStart

/-- **The level's locals** but the claim: `ℓ` in `0xe8`, `alphas` at `0x260` owning `bA`, `glued` at `0x278` owning
`bG` (its buffer, then every claim's vectors), each capacity the one its pushes from empty reach (`collectCap`: `0`,
then `4`, doubling; `alphas`' that of `|alphas| + ga`, `ga = 1` between its `grow_one` and the push it makes room
for), the current root's 32 bytes at `a1`. -/
def LcAt (X : Ctx) (M : MachineState) (ℓ : Nat) (alphas : List E) (glued : List Model.GluedClaimRust)
    (root : List (BitVec 8)) (bA bG : List Hole) (ga : Nat := 0) : Prop :=
  M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧ EVecAtH M (X.at_ 0x260) (alphas.map Model.limbs) bA ∧
    M.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap (alphas.length + ga)) ∧
    VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M (X.at_ 0x278) glued bG ∧
    M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap glued.length) ∧
    DigestAtH M (X.regs .x11) root

/-- A `FoldRound`: `alpha`, `beta`. -/
def FoldRoundAtH (M : MachineState) (a : Word) (r : FoldRound) : Prop :=
  EAtH M (a + BitVec.ofNat 64 GenF.Layouts.FoldRound.alpha) (Model.limbs r.alpha) ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.FoldRound.beta) (Model.limbs r.beta)

/-- **`rounds`** at `0x290` (capacity `f`) owning `bRd`. -/
def RdAt (X : Ctx) (M : MachineState) (f : Nat) (rounds : List FoldRound) (bRd : List Hole) : Prop :=
  PVecAtH GenF.Layouts.FoldRound.byteSize FoldRoundAtH M (X.at_ 0x290) rounds bRd ∧
    M.getMem (X.at_ 0x290) = BitVec.ofNat 64 f

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The transcript at `t'`**, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (M : MachineState) (t' : Model.TState) : Prop :=
  TranscriptAtH X.env M (X.regs .x10) t' X.bs ∧ proofAddr M (X.regs .x10) = proofAddr X.m (X.regs .x10)

/-- **What every cut from C2 on keeps** (the map's `VFr`): the frame, the arguments, `values`, `scales`, the config,
the claims' header and buffers outside the write set (`FrameW`), and `x23`, `x24`, `x25` (the allocator's static,
`-1`, the transcript) where `regs` says so. -/
def VFr (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (r : Reg → Word) (M : MachineState)
    (bV bS bR bF : List Hole) : Prop :=
  Fr X r M ∧ Args X M ∧ ValsAt X M bV ∧ ScAt X M sc bS ∧ CfAt X M cfg bR bF

/-- `x23`, `x24`, `x25`: the allocator's static, `-1`, the transcript (labels 147 to 620). -/
def Kp (X : Ctx) (r : Reg → Word) : Prop :=
  r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x24 = 0xffffffffffffffff#64 ∧ r .x25 = X.regs .x10

/-- A claim in two registers. -/
def EReg (r : Reg → Word) (lo hi : Reg) (e : E) : Prop := r lo = (Model.limbs e).1 ∧ r hi = (Model.limbs e).2

/-- A claim in two slots. -/
def ESl (X : Ctx) (M : MachineState) (lo hi : Nat) (e : E) : Prop :=
  M.getMem (X.at_ lo) = (Model.limbs e).1 ∧ M.getMem (X.at_ hi) = (Model.limbs e).2

/-- **A word's place**: a frame slot or a register. -/
inductive Pl
  | sl (o : Nat)
  | rg (q : Reg)

/-- The word at a place. -/
def Pl.get (X : Ctx) (r : Reg → Word) (M : MachineState) : Pl → Word
  | .sl o => M.getMem (X.at_ o)
  | .rg q => r q

/-- **A carry-less product `v` at a pair of places**, low half first. -/
def ClAt (X : Ctx) (r : Reg → Word) (M : MachineState) (p : Pl × Pl) (v : BitVec 128) : Prop :=
  p.1.get X r M = v.setWidth 64 ∧ p.2.get X r M = (v >>> 64).setWidth 64

/-- **The Karatsuba pieces of `a * b`, unreduced**: `clmul` of the low limbs at `p0`, of the high limbs at `p1`, of
the limbs' sums at `p2`. -/
def KaraAt (X : Ctx) (r : Reg → Word) (M : MachineState) (a b : E) (p0 p1 p2 : Pl × Pl) : Prop :=
  ClAt X r M p0 (Model.clmul (Model.limbs a).1 (Model.limbs b).1) ∧
    ClAt X r M p1 (Model.clmul (Model.limbs a).2 (Model.limbs b).2) ∧
    ClAt X r M p2 (Model.clmul ((Model.limbs a).1 ^^^ (Model.limbs a).2) ((Model.limbs b).1 ^^^ (Model.limbs b).2))

/-- **`0x178` copies the rounds' pointer** (outside a round's body). -/
def RpAt (X : Ctx) (M : MachineState) : Prop := M.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x298)

/-- **The subspace's inverses' copy** (labels 620 on): their pointer and capacity in `0x130`, `0x138`, eight times the
capacity (the size their drop frees) in `0x40`. -/
def JAt (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x130) = M.getMem (X.at_ 0x240) ∧ M.getMem (X.at_ 0x138) = M.getMem (X.at_ 0x238) ∧
    M.getMem (X.at_ 0x40) = 8#64 * M.getMem (X.at_ 0x138)

/-- **The level's counts after its rounds**: `|al|` in `0x170`, `f` in `0x1d8` where given, `8 (μ + 1)` in `0x40`,
`μ` in `0x160`. -/
def LvlAt (X : Ctx) (M : MachineState) (al : List E) (f : Option Nat) (mu : Nat) : Prop :=
  M.getMem (X.at_ 0x170) = BitVec.ofNat 64 al.length ∧
    f.elim True (fun f => M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 f) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (mu + 1)) ∧ M.getMem (X.at_ 0x160) = BitVec.ofNat 64 mu

/-! ## C0 -/

/-- **C0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory. -/
def C0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-! ## A level's head and its rounds -/

/-- **A glued claim fits** at level `ℓ` with `alphas`: its `fold_start` at most `|alphas|` (so `&point[fold_start..]`
at labels 1905, 1906 is in bounds), and a `Queries` weight is an earlier non-final level `k`'s (`k ≤ ℓ`): its
`message_log` that level's `μ` (`muOf`) and its queries that level's count, so its evaluation's peak is a term of
`vsoP`'s `prevOf` sum. -/
def GluedFits (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (alphas : List E) (g : Model.GluedClaimRust) : Prop :=
  g.foldStart ≤ alphas.length ∧ ∀ ml qs qw, g.weight = .queries ml qs qw →
    ∃ k, k < ℓ + 1 ∧ k + 1 < cfg.folds.length ∧ ml = muOf X.logN cfg k ∧ qs.length = cfg.queries.getD k 0

/-- **What every cut of level `ℓ` keeps**: `VFr`, the config's shape, every glued claim fitting (`GluedFits`), the
level's locals, `Cf1` (unless at level
0's head), the blocks `own` (the function's: `values`, `scales`, the config's, `alphas`', `glued`'s and the level's
`more`) in use and the top at most `τ + δ + grownP (|alphas| + ga) |glued|`, the transcript at `t'`. `ga` is `1`
only at C3c, after `alphas`' `grow_one` (label 588, A5's) and before the push. -/
def Lv (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (alphas : List E)
    (glued : List Model.GluedClaimRust) (root : List (BitVec 8)) (more : List Hole) (δ : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) (ga : Nat := 0) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ glued, GluedFits X cfg ℓ alphas g) ∧
    ∃ bV bS bR bF bA bG, VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ alphas glued root bA bG ga ∧
    Hp X M (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more) (δ + grownP (alphas.length + ga) glued.length) ∧ Tr X M t'

/-- **C2, level `ℓ`'s head** (label 147): the locals `s`, the claim in `x22`, `x20`; `x27 = f`, `x16 = r`,
`x10 = ℓ + 1`, `x13 = 32 f`, `x14 = L`, `x9 = 0x7ff..f8`; the rest `levelRest ℓ s` from `t'`. -/
def C2At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Lv X cfg sc ℓ s.alphas s.glued s.currentRoot [] (prefixP X.logN cfg X.cs ℓ) t' r M ∧
    (ℓ = 0 ∨ Cf1 X M cfg ℓ) ∧ Kp X r ∧ EReg r .x22 .x20 s.claim ∧
    r .x27 = BitVec.ofNat 64 (foldOf cfg ℓ) ∧ r .x16 = BitVec.ofNat 64 (rateOf cfg ℓ) ∧
    r .x10 = BitVec.ofNat 64 (ℓ + 1) ∧ r .x13 = BitVec.ofNat 64 (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) ∧
    r .x14 = BitVec.ofNat 64 cfg.folds.length ∧ r .x9 = 0x7ffffffffffffff8#64 ∧ s.alphas.length = aBefore cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧
    Rest X (levelRest X cfg sc ℓ s) t' ∧ PRest X (levelFail X cfg sc ℓ s) t'

/-- The level's rest after its first `j` rounds, from `(c, al)` with the rounds `rs` done. -/
def roundsRestOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat)
    (c : E) (al : List E) (rs : List FoldRound) : Model.TM Unit :=
  roundsRest X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s
    (foldOf cfg ℓ - j) c al rs

/-- `roundsRestOf`'s panic. -/
def roundsFailOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat)
    (c : E) (al : List E) (rs : List FoldRound) : Model.TState → Prop :=
  roundsFail X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) (nextOf X cfg sc ℓ) s
    (foldOf cfg ℓ - j) c al rs

/-- **The rounds' frame** at level `ℓ` (labels 171 to 177): `Cf1`, `r` in `0xa8`, `f` in `0xc8`, the cached
`|alphas|` in `0x170`. -/
def RF (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (M : MachineState) : Prop :=
  Cf1 X M cfg (ℓ + 1) ∧ M.getMem (X.at_ 0xa8) = BitVec.ofNat 64 (rateOf cfg ℓ) ∧
    M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ)

/-- The budget of round `j`'s head: `prefixP`, `rounds`' buffer, `j` tables. -/
def roundP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ j : Nat) : Nat :=
  prefixP X.logN cfg X.cs ℓ + allocP (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) + j * collectP 4

/-- **C3 `FR j`, round `j`'s head** (label 304): `j < f` rounds done from the level's head `s`, giving
`(c, s.alphas ++ as_j, rs)` (`alphas` at `0x260`, `rounds` at `0x290` of length `j`), the claim in `x22`, `x20`,
`x27 = f - j`; the rest `roundsRestOf j`. -/
def C3At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  j < foldOf cfg ℓ ∧ (∃ bRd, Lv X cfg sc ℓ al s.glued s.currentRoot bRd (roundP X cfg ℓ j) t' r M ∧
    RdAt X M (foldOf cfg ℓ) rs bRd) ∧ rs.length = j ∧ RF X cfg ℓ M ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    r .x27 = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + j ∧
    s.glued.length = 2 * ℓ ∧ Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t' ∧
    PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t'

/-- **A round's values** (labels 304 to 367): `table = [u0, w, c0, c1]`, `alpha`, `beta`, and the claim folded. -/
def roundClaim (c : E) (table : List E) (alpha beta : E) : E :=
  table.getD 0 0 + beta * table.getD 2 0 +
    alpha * (table.getD 0 0 + c + alpha * table.getD 1 0 + beta * (table.getD 2 0 + table.getD 3 0))

/-- **What C3a, C3b and C3c keep**: round `j`'s table read (owning `bT`, at `0x118`), `alpha` and `beta` sampled,
the claim `c` in `0x1d0`, `0x1c8`, `u0` in `0x1e0`, `0x1e8`, `c1`'s high limb in `0x178`, `f - j` in `0x1b8`, the rest
the next round's with `alpha` pushed and the round done (the claim's formula is pure). -/
def RoundIn (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) (ga : Nat := 0) : Prop :=
  j < foldOf cfg ℓ ∧ table.length = 4 ∧
    (∃ bRd bT, Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) t' r M ga ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧
      SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT) ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ ESl X M 0x1d0 0x1c8 c ∧ ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧
    M.getMem (X.at_ 0x178) = (Model.limbs (table.getD 3 0)).2 ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧ al.length = aBefore cfg ℓ + j ∧
    s.glued.length = 2 * ℓ ∧
    Rest X (roundsRestOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t' ∧
    PRest X (roundsFailOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t'

/-- **C3a** (label 368): `RoundIn`, `alpha` in `x8`, `x27`, `beta` in `x23`, `x9`, the table's `w` in `x19`, `x21`
and `c0` in `x26`, `x18`, `c1`'s low limb in `0x190`. -/
def C3aAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M ∧ EReg r .x8 .x27 alpha ∧ EReg r .x23 .x9 beta ∧
    EReg r .x19 .x21 (table.getD 1 0) ∧ EReg r .x26 .x18 (table.getD 2 0) ∧
    M.getMem (X.at_ 0x190) = (Model.limbs (table.getD 3 0)).1 ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x25 = X.regs .x10

/-- The round's inner sum `u0 + c + alpha w + beta (c0 + c1)`, which `alpha` multiplies in `roundClaim`. -/
def innerOf (c : E) (table : List E) (alpha beta : E) : E :=
  table.getD 0 0 + c + alpha * table.getD 1 0 + beta * (table.getD 2 0 + table.getD 3 0)

/-- **`beta * c0`'s Karatsuba pieces** (labels 386 to 302 of the next round's reduction): `0x188`, `0x1b0`; `0x1a0`,
`0x1a8`; `0x198`, `0x180`. -/
def BetaC0At (X : Ctx) (r : Reg → Word) (M : MachineState) (table : List E) (beta : E) : Prop :=
  KaraAt X r M beta (table.getD 2 0) (.sl 0x188, .sl 0x1b0) (.sl 0x1a0, .sl 0x1a8) (.sl 0x198, .sl 0x180)

/-- **C3b** (label 525): `RoundIn`, `alpha` in `x24`, `x27` (its limbs' sum in `0x170`), `beta`'s high limb in `x23`
(low in `0x190`), the inner sum in `x19`, `x20`, `beta * c0`'s pieces. -/
def C3bAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M ∧ EReg r .x24 .x27 alpha ∧
    M.getMem (X.at_ 0x170) = (Model.limbs alpha).1 ^^^ (Model.limbs alpha).2 ∧ r .x23 = (Model.limbs beta).2 ∧
    M.getMem (X.at_ 0x190) = (Model.limbs beta).1 ∧ EReg r .x19 .x20 (innerOf c table alpha beta) ∧
    BetaC0At X r M table beta

/-- **C3c** (label 546): `RoundIn` with room made for the push (`ga = 1`: reached from 545 directly or through
`grow_one` at 588), `alpha` in `x24`, `x27`, `beta`'s high limb in `x23` (low in `0x190`), `|al|` in
`x8` (`alphas`' length before the push), `alpha` times the inner sum's pieces in `x9`, `x18`; `x21`, `x26`; `x20`,
`x19`, `beta * c0`'s pieces. -/
def C3cAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M 1 ∧ EReg r .x24 .x27 alpha ∧
    r .x23 = (Model.limbs beta).2 ∧ M.getMem (X.at_ 0x190) = (Model.limbs beta).1 ∧
    r .x8 = BitVec.ofNat 64 al.length ∧
    KaraAt X r M alpha (innerOf c table alpha beta) (.rg .x9, .rg .x18) (.rg .x21, .rg .x26) (.rg .x20, .rg .x19) ∧
    BetaC0At X r M table beta

/-! ## After the rounds -/

/-- The level's rest after its rounds, from `(c, al, rs)`. -/
def afterRoundsOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) : Model.TM Unit :=
  afterRounds X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s c al rs

/-- `afterRoundsOf`'s panic. -/
def afterRoundsFailOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) : Model.TState → Prop :=
  afterRoundsFail X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) (nextOf X cfg sc ℓ) s c al rs

/-- **C4, the rounds' exit** (label 181): `f` rounds done, `(c, al, rs)`, the claim in `x22`, `x20` and `0x1d0`,
`0x1c8`, `|al|` in `0x170`, `f` in `0x1d8`, `x27 = 0`, `RpAt`; the rest `afterRoundsOf`. -/
def C4At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bRd, Lv X cfg sc ℓ al s.glued s.currentRoot bRd (roundP X cfg ℓ (foldOf cfg ℓ)) t' r M ∧
    RdAt X M (foldOf cfg ℓ) rs bRd) ∧ rs.length = foldOf cfg ℓ ∧ RF X cfg ℓ M ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    M.getMem (X.at_ 0x170) = BitVec.ofNat 64 al.length ∧ M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (foldOf cfg ℓ) ∧
    r .x27 = 0#64 ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    Rest X (afterRoundsOf X cfg sc ℓ s c al rs) t' ∧
    PRest X (afterRoundsFailOf X cfg sc ℓ s c al rs) t'

/-- `μ`, `block_length` and `leaf_words` of a level after its rounds. -/
def blOf (logN rate : Nat) (al : List E) : Word := 1#64 <<< ((logN - al.length + rate) % 64)

/-- **What C5 and C11 keep**: the level after its rounds, `Subspace::new(μ) = some sub` at `0x220` owning `bSub`;
`μ` in `x9` and `0x160`, `8 (μ + 1)` in `0x40`, `block_length` in `x20`, `leaf_words` in `x18`, the rounds' pointer
in `x21`, the claim in `0x1d0`, `0x1c8` and its low limb in `x22`; `RpAt`, `JAt`, `LvlAt`. -/
def Sub (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧
    (∃ bRd bSub, Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub)
      (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub) ∧
    rs.length = foldOf cfg ℓ ∧ RF X cfg ℓ M ∧ Kp X r ∧ ESl X M 0x1d0 0x1c8 c ∧ r .x22 = (Model.limbs c).1 ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (X.logN - al.length + 1)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x21 = M.getMem (X.at_ 0x298) ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ

/-- **C5, a non-final level after `Subspace::new`** (label 620): `Sub`, `ℓ ≠ L - 1`; the rest `nonFinalBody`. -/
def C5At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Sub X cfg sc ℓ s c al rs sub t' r M ∧ ℓ ≠ cfg.folds.length - 1 ∧
    Rest X (nonFinalBody X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s c al rs
      (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t' ∧
    PRest X (nonFinalBodyFail (nextOf X cfg sc ℓ) cfg ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
      (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t'

/-- **C11, the final level after `Subspace::new`** (label 1466): `Sub`, `ℓ = L - 1`, `f` in `x12`; the rest
`finalBody`. -/
def C11At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Sub X cfg sc ℓ s c al rs sub t' r M ∧ ℓ = cfg.folds.length - 1 ∧ r .x12 = BitVec.ofNat 64 (foldOf cfg ℓ) ∧
    Rest X (finalBody cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
      (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t' ∧
    PRest X (finalBodyFail cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
      (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t'

/-! ## A non-final level's reads and its batched queries -/

/-- **A non-final level's reads** (`nonFinalBody` from `commit` to `merkle`). -/
structure Reads where
  nextRoot : List (BitVec 8)
  high : List E
  oodPoint : List E
  oodValue : E
  queries : List (BitVec 64)
  lambda : E
  words : List (List (BitVec 64))

/-- The query weights: `powers(lambda, |queries|)`. -/
def Reads.qw (R : Reads) : List E := (Model.powersM (Model.limbs R.lambda) R.queries.length).map Model.ofLimbsW

/-- `E` as a `Vec` element. -/
def EEl (M : MachineState) (a : Word) (e : E) : Prop := EAtH M a (Model.limbs e)

/-- A `u64` element. -/
def WEl (M : MachineState) (a : Word) (w : Word) : Prop := M.getMem a = w

/-- **`next_root`'s 32 bytes as four words in the frame**, `0x48`, `0x50`, `0x58`, `0x30`, 8 bytes each. -/
def RootWordsAt (X : Ctx) (M : MachineState) (root : List (BitVec 8)) : Prop :=
  root.length = GenF.Layouts.Digest.byteSize ∧ BytesAt M (X.at_ 0x48) (root.take 8) ∧
    BytesAt M (X.at_ 0x50) ((root.drop 8).take 8) ∧ BytesAt M (X.at_ 0x58) ((root.drop 16).take 8) ∧
    BytesAt M (X.at_ 0x30) (root.drop 24)

/-- **The reads in the frame** (labels 620 to 733), owning `bH` (halves), `bHi` (high), `bO` (the OOD point), `bQ`
(queries), `bW` (weights), `bWd` (words): the halves' `Vec` (capacity `0x128`, pointer `0x0`), `next_root`'s words in
`0x48`, `0x50`, `0x58`, `0x30`, `high` (`0xa8`, `0x158`, `0x150`), the OOD point (`0x70`, `0xc8`, `0x68`) and value
(`0x8`, `0x28`), `lambda` (`0x10`, `0x18`), the queries (`0x38`, `0x148`, `0x140`), the weights at `0x2e8`, the words
(`0x20`, `0x118`, each a slice into a proof block). -/
def ReadsAt (X : Ctx) (M : MachineState) (R : Reads) (bH bHi bO bQ bW bWd : List Hole) : Prop :=
  (∃ hv, hv.length = 2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) ∧
    RootWordsAt X M R.nextRoot ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) R.high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) R.oodPoint bO ∧
    ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) R.queries bQ ∧
    EVecAtH M (X.at_ 0x2e8) (R.qw.map Model.limbs) bW ∧
    SlotsVecH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) X M 0x20 0x118 none R.words bWd

/-- The budget after a non-final level's reads (C6). -/
def readsP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2 + collectP (foldOf cfg ℓ) +
    readOodP (X.logN - al.length) + allocP (8 * cfg.queries.getD ℓ 0) + powersP (cfg.queries.getD ℓ 0) +
    merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0)

/-- **What C6 to C8 keep**: the level after its rounds and `Subspace::new`, the reads, the blocks `ex` (C7a's `what`);
the claim in `0x1d0`, `0x1c8`, `Cf1`, `RpAt`, `JAt`, `LvlAt`. -/
def NF (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (ex : List Hole) (δ : Nat)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ ≠ cfg.folds.length - 1 ∧
    (∃ bRd bSub bH bHi bO bQ bW bWd, Lv X cfg sc ℓ al s.glued s.currentRoot
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) δ t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
      ReadsAt X M R bH bHi bO bQ bW bWd) ∧
    rs.length = foldOf cfg ℓ ∧ Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧ R.queries.length = cfg.queries.getD ℓ 0 ∧ R.high.length = foldOf cfg ℓ ∧
    R.oodPoint.length = X.logN - al.length ∧ R.words.length = R.queries.length ∧
    ∀ w ∈ R.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)

/-- The rest of a non-final level once `batched`'s prefix `b` is known after `k` queries. -/
def batchedRest (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E) : Model.TM Unit := do
  let batched ← Model.TM.ofOption ((((R.queries.zip R.words).zip R.qw).drop k).foldlM
    (Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high) b)
  glueRest X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al (X.logN - al.length) R.nextRoot
    R.oodPoint R.oodValue R.queries R.lambda R.qw batched

/-- `batchedRest`'s panic: the queries' from `k` (a `none` is a panic), or `glueRest`'s. -/
def batchedRestFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E) :
    Model.TState → Prop :=
  match (((R.queries.zip R.words).zip R.qw).drop k).foldlM
      (Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high) b with
  | none => fun _ => True
  | some batched => glueFail (nextOf X cfg sc ℓ) s c al (X.logN - al.length) R.nextRoot R.oodPoint R.oodValue
      R.queries R.lambda R.qw batched

/-- **C6, after the reads** (label 734): `NF`, `ALLOC` in `x23`, `x28`, `-1` in `x24`, `|queries|` in `x19`,
`|words|` in `x25`, `μ` in `x9`; the rest `batchedRest 0 0`
(`afterReads`). -/
def C6At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  NF X cfg sc ℓ s c al rs sub R [] (readsP X cfg ℓ al) t' r M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x24 = 0xffffffffffffffff#64 ∧ r .x28 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x19 = BitVec.ofNat 64 R.queries.length ∧ r .x25 = BitVec.ofNat 64 R.words.length ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧
    Rest X (afterReads X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al rs
      (X.logN - al.length) sub R.nextRoot R.high R.oodPoint R.oodValue R.queries R.lambda R.qw R.words) t' ∧
    PRest X (afterReadsFail (nextOf X cfg sc ℓ) ℓ s c al rs (X.logN - al.length) sub R.nextRoot R.high R.oodPoint
      R.oodValue R.queries R.lambda R.qw R.words) t'

/-- **The query loop's cursors at query `k`** at the places `pq`, `pw`, `pqw`: into the queries (from `0x148`), the
opened rows (from `0x118`), the weights (from `0x2f0`). -/
def CursAt (X : Ctx) (r : Reg → Word) (M : MachineState) (k : Nat) (pq pw pqw : Pl) : Prop :=
  pq.get X r M = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (8 * k) ∧
    pw.get X r M = M.getMem (X.at_ 0x118) + BitVec.ofNat 64 (16 * k) ∧
    pqw.get X r M = M.getMem (X.at_ 0x2f0) + BitVec.ofNat 64 (16 * k)

/-- **C7 `BInv k`, the batched loop's head** (label 799): `k < |queries|` queries batched to `b` in `x8`, `x27`
(`0` at `k = 0`), `μ` in `x9`, `-1` in `x24`, `ALLOC` in `x28`, `8 (|queries| - k)` in `x23`, `16 (|queries| - k)` in
`x10`, `x12`, the cursors in `x30`, `x29`, `x7`; the rest `batchedRest k b`. -/
def C7At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  NF X cfg sc ℓ s c al rs sub R [] (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    k < R.queries.length ∧ EReg r .x8 .x27 b ∧ (k = 0 → b = 0) ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x28 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x23 = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    r .x10 = BitVec.ofNat 64 (16 * (R.queries.length - k)) ∧ r .x12 = r .x10 ∧
    CursAt X r M k (.rg .x30) (.rg .x29) (.rg .x7) ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R k b) t' ∧ PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R k b) t'

/-- A `K` element as a word. -/
def KEl (M : MachineState) (a : Word) (x : BF64) : Prop := M.getMem a = x.toBitVec

/-- **C7a, a query's middle** (label 885): query `k`'s `subspace.at(x)` (`what`, its capacity in `0x300`) at
`x18` owning `bWh`; its `fold_row` value plus correction `v` in `x9`, `x24`, which `batchedStep` adds to `b` (in
`0x1e0`, `0x1e8`) with `lambda^k` (in `x20`, `x21`); `16 (|queries| - k)` in `0x1a8`, `0x1b0`, `8 (|queries| - k)` in
`0x1b8`, the cursors in `0x198`, `0x1a0`, `0x1c0`; the rest `batchedRest (k + 1)` from `b + lambda^k v`. -/
def C7aAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b v : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  k < R.queries.length ∧
    (∃ bWh, NF X cfg sc ℓ s c al rs sub R bWh
        (readsP X cfg ℓ al + (k + 1) * queryNFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
      let what := sub.at (BF64.ofBitVec (R.queries.getD k 0))
      ∃ cw, M.getMem (X.at_ 0x300) = BitVec.ofNat 64 cw ∧ BodyAtH 8 KEl M cw (r .x18) what bWh) ∧
    Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high b
      ((R.queries.getD k 0, R.words.getD k []), R.qw.getD k 0) = some (b + R.qw.getD k 0 * v) ∧
    EReg r .x9 .x24 v ∧ EReg r .x20 .x21 (R.qw.getD k 0) ∧ ESl X M 0x1e0 0x1e8 b ∧
    M.getMem (X.at_ 0x1a8) = BitVec.ofNat 64 (16 * (R.queries.length - k)) ∧
    M.getMem (X.at_ 0x1b0) = M.getMem (X.at_ 0x1a8) ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    CursAt X r M k (.sl 0x198) (.sl 0x1a0) (.sl 0x1c0) ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t' ∧
    PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t'

/-- **C8, the batched loop's exit** (label 919): `batched` in `x8`, `x27`, `μ` in `x9`, `-1` in `x24`, `ALLOC` in
`x28`; the rest `glueRest`. -/
def C8At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  NF X cfg sc ℓ s c al rs sub R [] (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧
    EReg r .x8 .x27 b ∧ r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x28 = BitVec.ofNat 64 X.env.alloc.heap ∧
    Rest X (glueRest X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al (X.logN - al.length)
      R.nextRoot R.oodPoint R.oodValue R.queries R.lambda R.qw b) t' ∧
    PRest X (glueFail (nextOf X cfg sc ℓ) s c al (X.logN - al.length) R.nextRoot R.oodPoint R.oodValue R.queries
      R.lambda R.qw b) t'

/-- **The next level's locals** after the glue: `glueRest`'s `⟨claim, alphas, glued, nextRoot⟩`. -/
def glued' (s : Model.WhirLocals) (al : List E) (mu : Nat) (R : Reads) : List Model.GluedClaimRust :=
  s.glued ++ [⟨R.lambda, al.length, .ood R.oodPoint⟩] ++ [⟨R.lambda * R.lambda, al.length, .queries mu R.queries R.qw⟩]

/-- The claim after the glue. -/
def claim' (c : E) (R : Reads) (b : E) : E := c + R.lambda * R.oodValue + R.lambda * R.lambda * b

/-- **`lambda * ood_value`'s Karatsuba pieces** (labels 976 to 1194): `0x1c0`, `0x1e8`; `x18`, `0x1e0`; `0x1d8`,
`0x1b8`. -/
def LamOodAt (X : Ctx) (r : Reg → Word) (M : MachineState) (R : Reads) : Prop :=
  KaraAt X r M R.lambda R.oodValue (.sl 0x1c0, .sl 0x1e8) (.rg .x18, .sl 0x1e0) (.sl 0x1d8, .sl 0x1b8)

/-- **`lambda^2 * batched`'s Karatsuba pieces** (labels 1072 to 1194): `0x1a8`, `0x1b0`; `x20`, `x24`; `x8`, `x27`. -/
def Lam2BAt (X : Ctx) (r : Reg → Word) (M : MachineState) (R : Reads) (b : E) : Prop :=
  KaraAt X r M (R.lambda * R.lambda) b (.sl 0x1a8, .sl 0x1b0) (.rg .x20, .rg .x24) (.rg .x8, .rg .x27)

/-- **The glue's frame** (C9, C10): `glued` is `s.glued ++ pushed`; the level's blocks less the words' (freed) and
the OOD point's (moved into `glued`), the queries' and weights' still owned where `keepQW` (C9; at C10 moved into
`glued`), the halves', `high`'s and the subspace's still in use; `Cf1`, the claim in `0x1d0`, `0x1c8`, `next_root`'s
words in `0x48`, `0x50`, `0x58`, `0x30`, `RpAt`, `JAt`, `LvlAt` (without `f`), `80 |s.glued|` in `0x1a0`, and
`|R.queries|`, which C10's `GluedFits` reads, and the OOD value in `0x8`, `0x28` and `lambda` in `0x10`, `0x18`,
which C10a reads. -/
def Gl (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E) (al : List E)
    (pushed : List Model.GluedClaimRust) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (keepQW : Bool)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bRd bSub bH bHi bQ bW, Lv X cfg sc ℓ al (s.glued ++ pushed) s.currentRoot
      (bRd ++ bSub ++ bH ++ bHi ++ (if keepQW then bQ ++ bW else []))
      (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    (∃ hv, hv.length = 2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) ∧
    (∃ hi, SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) hi bHi) ∧
    (keepQW = false ∨ SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) R.queries bQ ∧
      EVecAtH M (X.at_ 0x2e8) (R.qw.map Model.limbs) bW) ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧
    RootWordsAt X M R.nextRoot ∧
    RpAt X M ∧ JAt X M ∧ LvlAt X M al none (X.logN - al.length) ∧
    M.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 (GenF.Layouts.GluedClaim.byteSize * s.glued.length) ∧
    al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧ R.queries.length = cfg.queries.getD ℓ 0 ∧
    ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda

/-- **C9, after the OOD claim's push** (label 976): `Gl` with the OOD claim pushed, the queries and weights kept;
`lambda` in `x19`, `x21` (its limbs' sum in `x9`), the OOD value in `x20`, `x22`, `batched` in `x8`, `x27`, `|s.glued|`
in `x23` (and plus one in `x26`), `|alphas|` in `x25`, `μ` in `x11`, `LamOodAt`; the rest the next level's. -/
def C9At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Gl X cfg sc ℓ s c al [⟨R.lambda, al.length, .ood R.oodPoint⟩] rs sub R true t' r M ∧
    ℓ ≠ cfg.folds.length - 1 ∧ EReg r .x19 .x21 R.lambda ∧ EReg r .x20 .x22 R.oodValue ∧ EReg r .x8 .x27 b ∧
    r .x23 = BitVec.ofNat 64 s.glued.length ∧ r .x26 = BitVec.ofNat 64 (s.glued.length + 1) ∧
    r .x25 = BitVec.ofNat 64 al.length ∧ r .x11 = BitVec.ofNat 64 (X.logN - al.length) ∧
    r .x9 = (Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2 ∧ LamOodAt X r M R ∧
    Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t' ∧
    PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t'

/-- **C10, after the queries' claim's push** (label 1072): `Gl` with both claims pushed; the queries' count in
`x13`, `x14`, `μ` in `x11`, `|alphas|` in `x25`, `lambda^2` in `x22`, `x21`, `glued`'s pointer in `x9`,
`|s.glued| + 2` in `x19`, `Lam2BAt`, `LamOodAt`; the rest the next level's. -/
def C10At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Gl X cfg sc ℓ s c al (glued' ⟨0, [], [], []⟩ al (X.logN - al.length) R) rs sub R false t' r M ∧
    ℓ ≠ cfg.folds.length - 1 ∧ r .x13 = BitVec.ofNat 64 R.queries.length ∧ r .x14 = r .x13 ∧
    r .x11 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x25 = BitVec.ofNat 64 al.length ∧
    EReg r .x22 .x21 (R.lambda * R.lambda) ∧ r .x9 = M.getMem (X.at_ 0x280) ∧
    r .x19 = BitVec.ofNat 64 (s.glued.length + 2) ∧ Lam2BAt X r M R b ∧ LamOodAt X r M R ∧
    Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t' ∧
    PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t'

/-- **C10a, the next level's set-up** (label 1194): the halves, `high`, the rounds and the subspace freed, the root's
32 bytes `next_root`; `Cf1`, the claim in `0x1d0`, `0x1c8`, the OOD value in `0x8`, `0x28`, `lambda` in `0x10`,
`0x18`; `32 f` in `x11`, `μ + 1` in `x21`, `|alphas|` in `x25`, `glued`'s pointer in `x9`, `|s.glued| + 2` in `x19`,
`ALLOC` in `x23`, `80 |s.glued|` in `0x1a0`, `Lam2BAt`, `LamOodAt`; the rest the next level's. -/
def C10aAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (R : Reads) (b : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Lv X cfg sc ℓ al (glued' s al (X.logN - al.length) R) R.nextRoot []
      (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧ ℓ ≠ cfg.folds.length - 1 ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda ∧
    r .x11 = BitVec.ofNat 64 (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) ∧
    r .x21 = BitVec.ofNat 64 (X.logN - al.length + 1) ∧ r .x25 = BitVec.ofNat 64 al.length ∧
    r .x9 = M.getMem (X.at_ 0x280) ∧ r .x19 = BitVec.ofNat 64 (s.glued.length + 2) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    M.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 (GenF.Layouts.GluedClaim.byteSize * s.glued.length) ∧
    Lam2BAt X r M R b ∧ LamOodAt X r M R ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t' ∧
    PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t'

/-! ## The final level -/

/-- **The final level's reads** (`finalBody` from `folded` to `merkle`). -/
structure FReads where
  folded : List E
  queries : List (BitVec 64)
  words : List (List (BitVec 64))

/-- The budget after the final level's reads (C12). -/
def freadsP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
    collectP (2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ) + allocP (8 * cfg.queries.getD ℓ 0) +
    merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0)

/-- **`folded`**: its buffer at `x24`, capacity in `0x128`, owning `bFo`; its length in `x8`. -/
def FoAt (X : Ctx) (r : Reg → Word) (M : MachineState) (folded : List E) (bFo : List Hole) : Prop :=
  BodyAtH GenF.Layouts.E.byteSize EEl M (M.getMem (X.at_ 0x128)).toNat (r .x24) folded bFo ∧
    r .x8 = BitVec.ofNat 64 folded.length

/-- **What C12 to C14 keep**: the final level after its rounds and `Subspace::new`; `folded` (`FoAt`), the queries
at `x26` (their capacity in `x27`), the words (capacity in `0x1e8`, pointer in `0x1c0` or at C12 and C14 in `x20`, each
a slice into a proof block) where owned, owning `bFo`, `bQ`, `bWd`; `|folded| = 2^μ + f` (`next_scalars`' count);
`RF`, the claim in `0x1d0`, `0x1c8`, `2^μ` in `0x1e0`, `RpAt`, `JAt`, `LvlAt`. -/
def FN (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (wordsOwned : Bool)
    (wp : Option Reg) (δ : Nat) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    (∃ bRd bSub bFo bQ bWd, Lv X cfg sc ℓ al s.glued s.currentRoot
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wordsOwned then bWd else [])) δ t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
      (∃ qc, r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (r .x26) F.queries bQ) ∧
      (wordsOwned = false ∨ ∃ cap, M.getMem (X.at_ 0x1e8) = BitVec.ofNat 64 cap ∧
        BodyAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) M cap
          (wp.elim (M.getMem (X.at_ 0x1c0)) r) F.words bWd)) ∧
    rs.length = foldOf cfg ℓ ∧ F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧ RF X cfg ℓ M ∧
    ESl X M 0x1d0 0x1c8 c ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧ F.queries.length = cfg.queries.getD ℓ 0 ∧ F.words.length = F.queries.length ∧
    ∀ w ∈ F.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)

/-- The rest of the final level after its reads. -/
def afterMerkleOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) : Model.TM Unit :=
  afterMerkleF cfg (basisRust X.cs sc) ℓ s.glued c al rs (X.logN - al.length) sub F.folded F.queries F.words

/-- `afterMerkleOf`'s panic. -/
def afterMerkleFailOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) : Model.TState → Prop :=
  afterMerkleFFail cfg (basisRust X.cs sc) ℓ s.glued c al rs (X.logN - al.length) sub F.folded F.queries F.words

/-- **C12, after the final level's reads** (label 1719): `FN` (the words' pointer in `x20`), `|queries|` in `x9`,
`|words|` in `x22`, the words' capacity (also in `0x1e8`) in `x10`, the claim's low limb in `x21`, `ALLOC` in
`x23`, the transcript in `x25`; the rest `afterMerkleF`. -/
def C12At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F true (some .x20) (freadsP X cfg ℓ al) t' r M ∧
    r .x9 = BitVec.ofNat 64 F.queries.length ∧ r .x22 = BitVec.ofNat 64 F.words.length ∧
    r .x10 = M.getMem (X.at_ 0x1e8) ∧
    r .x21 = (Model.limbs c).1 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    Rest X (afterMerkleOf X cfg sc ℓ s c al rs sub F) t' ∧ PRest X (afterMerkleFailOf X cfg sc ℓ s c al rs sub F) t'

/-- **C13 `FC k`, the checks' head** (label 1736): checked (`1` in `0x1b8`), `k < |queries|` checks passed,
`16 (|queries| - k)` in `x22`, `8 (|queries| - k)` in `x21`, `ALLOC + 8` in `x9`, the cursors
into the words and the queries in `x23`, `x25`; the rest the checks from `k`, then `afterChecks`. -/
def C13At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F true none
      (freadsP X cfg ℓ al + k * queryFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    t'.checked = true ∧ k < F.queries.length ∧
    r .x22 = BitVec.ofNat 64 (16 * (F.queries.length - k)) ∧ r .x21 = BitVec.ofNat 64 (8 * (F.queries.length - k)) ∧
    r .x9 = BitVec.ofNat 64 (X.env.alloc.heap + 8) ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    r .x23 = M.getMem (X.at_ 0x1c0) + BitVec.ofNat 64 (16 * k) ∧ r .x25 = r .x26 + BitVec.ofNat 64 (8 * k) ∧
    Rest X (do
      Model.TM.ofOption (((F.queries.zip F.words).drop k).forM fun qr => do
        let value ← Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs
        let expected ← Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1))
        if value = expected then pure () else none)
      afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' ∧
    PRest X (Then (Model.TM.ofOption (((F.queries.zip F.words).drop k).forM fun qr => do
        let value ← Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs
        let expected ← Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1))
        if value = expected then pure () else none))
      (fun _ => checksFail sub (Model.lanesOfRust ℓ) rs F.folded ((F.queries.zip F.words).drop k))
      fun _ => afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t'

/-- **C14, the checks' exit** (label 1804): checked or not (the flag in `x19`), the words freed where checked (their
pointer in `x20` either way), the claim's low limb in `x21`, `ALLOC` in
`x23`, the transcript in `x25`; the rest `afterChecks`. -/
def C14At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F (!t'.checked) (some .x20)
      (freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    r .x19 = (if t'.checked then 1#64 else 0#64) ∧ (t'.checked = false ∨ r .x20 = M.getMem (X.at_ 0x1c0)) ∧
    r .x21 = (Model.limbs c).1 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' ∧
    PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t'

/-- The budget after closure 1 (C15). -/
def c15P (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length) +
    allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) + sumcheckP 3 (X.logN - al.length) +
    2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))) +
    closure1P (al.length + (X.logN - al.length)) X.cs

/-- **What C15 and C16 keep**: after `sumcheck` (`tail`, the claim `c'` in `0x1c8`, `0x1d8`), checked (`1` in
`0x1b8`); the level's locals with the rounds, the subspace, `folded` (`FoAt`), the queries (pointer in `0x1d0`,
their capacity in `x27`), the point `alphas ++ tail` at `0x2a8` (its pointer also in `x9`, its length in `x18`)
and `tail` (pointer in `0xc8`, length in `0x68`, capacity in `x22`) owned; `|folded| = 2^μ + f` and `|tail| = μ` (so
`&folded[..1 << μ]` at 1930 is in bounds and `multilinear_eval` at 1937 returns `Ok`); `2^μ` in `0x1e0`, `8 (μ + 1)`
in `0x40`, `RpAt`, `JAt`. -/
def Term (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (δ : Nat)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  t'.checked = true ∧ Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    (∃ bRd bSub bFo bQ bPt bTl qc tc,
      Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl) δ t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
      r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (M.getMem (X.at_ 0x1d0)) F.queries bQ ∧
      EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt ∧
      r .x22 = BitVec.ofNat 64 tc ∧ BodyAtH GenF.Layouts.E.byteSize EEl M tc (M.getMem (X.at_ 0xc8)) tail bTl) ∧
    r .x9 = M.getMem (X.at_ 0x2b0) ∧
    r .x18 = BitVec.ofNat 64 (al ++ tail).length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧
    F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧ tail.length = X.logN - al.length ∧
    ESl X M 0x1c8 0x1d8 c' ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (X.logN - al.length + 1)) ∧
    RpAt X M ∧ JAt X M ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ

/-- **C15, after closure 1** (label 1899): `Term`, closure 1's value `w0` in `x19`, `x20`; the rest the glued claims'
sum from `w0`, then the residual. -/
def C15At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' w0 : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Term X cfg sc ℓ s al rs sub F tail c' (c15P X cfg ℓ al) t' r M ∧ EReg r .x19 .x20 w0 ∧
    Rest X (do
      let weight ← Model.TM.ofOption (s.glued.foldlM (fun weight g => do
        let value ← g.weight.evaluate ((al ++ tail).drop g.foldStart)
        pure (weight + g.scalar * value)) w0)
      residualRest (X.logN - al.length) F.folded tail c' weight) t' ∧
    PRest X (fun _ => gluedSumFail (al ++ tail) s.glued) t'

/-- **C16, the terminal weight** (label 1929): `w` in `x19`, `x20`; the rest `residualRest`. -/
def C16At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' w : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Term X cfg sc ℓ s al rs sub F tail c'
      (c15P X cfg ℓ al + ((prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2).sum) t' r M ∧
    EReg r .x19 .x20 w ∧ Rest X (residualRest (X.logN - al.length) F.folded tail c' w) t' ∧ PRest X (fun _ => False) t'

/-! ## The exits -/

/-- **The result word's `Ok` side** (the soundness path): an `Ok` word only where the Model is `some`, with the
transcript at its final state. -/
def ResOk (X : Ctx) (w : Word) (M : MachineState) : Prop :=
  w = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag → ∃ t', X.run = some ((), t') ∧ Tr X M t'

/-- **The result word's `Err` side, the Model** (WFcommon rule 18: only `CompleteVerdict` needs it): another word
only where the Model is `none`. -/
def ResErr (X : Ctx) (w : Word) : Prop :=
  w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag → X.run = none

/-- **The result word's `Err` side, the panic** (WFcommon rule 18: only `BoolVerdict` needs it): another word only
where the run does not panic. -/
def ResNoFail (X : Ctx) (w : Word) : Prop :=
  w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag → ¬ vsoFail X.t X.d X.cs X.regs

/-- **The result word `w`, two-sided**: `ResOk`, `ResErr` and `ResNoFail`, kept apart so that a proof of the `Ok`
side never uses the `Err` side's Model facts, nor `CompleteVerdict`'s the panic's. Equivalent to `Ok` and the
transcript where the Model is `some`, another word where it is `none` and the run does not panic. -/
def Res (X : Ctx) (w : Word) (M : MachineState) : Prop := ResOk X w M ∧ ResErr X w ∧ ResNoFail X w

/-- **What the drops keep** (the pilot's `Mid` with the frame's memory as its `M0`): the saved registers, the
frame outside the write set, the blocks `rem` still to free, `x8`, `x9`, `x22` as given, `glued`'s pointer in `0x280`
and its length at most its capacity (`Chain.drop_ok`'s hypotheses), the result `w` (`Res`). No bound on the top:
from the drops on the code only frees, so no stop follows, and `VsoC`'s post (`live' = live`) needs none. -/
def Dr (X : Ctx) (rem : List Hole) (v8 v9 v22 w : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Mid X.env X.sp M X.live v8 v9 v22 rem r M ∧ Res X w M

/-- The glued drop's hypotheses (`Chain.drop_ok`): `glued`'s length at most its capacity, its size in range. -/
def GlOk (X : Ctx) (M : MachineState) : Prop :=
  (M.getMem (X.at_ 0x288)).toNat ≤ (M.getMem (X.at_ 0x278)).toNat ∧ 80 * (M.getMem (X.at_ 0x278)).toNat < 2 ^ 64

/-- **`M`** (label 1326): the result in `x22`, the rounds' pointer in `x21`; to free `Chain.blocks`. -/
def MAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 w9, Dr X (blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))) v8 w9 (r .x22) (r .x22) r M ∧ GlOk X M

/-- **`D3`** (label 1571): the result in `x22`, the inverses' size in `x18`; to free the subspace's roots, `blkJ`,
`Chain.blocks`. -/
def D3At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v9, Dr X (blkS M X.sp 0x220 0x228 3 ++ (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))
    v8 v9 (r .x22) (r .x22) r M ∧ GlOk X M

/-- **`D0`** (label 1556): the result in `x9`; to free the halves' (or `folded`'s) `Vec` at `0x128`, `0x0`, then as
`D3`. -/
def D0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (blkS M X.sp 0x128 0 4 ++ (blkS M X.sp 0x220 0x228 3 ++
    (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))) v8 (r .x9) v22 (r .x9) r M ∧ GlOk X M

/-- **`D1`** (label 1561): as `D0`, the first `Vec` given by its capacity (nonzero) in `x13` and pointer in `x11`
rather than by the slots: from `D0` they are loaded from `0x128`, `0x0`, from the final level (2052) `x11` is
`folded`'s pointer while `0x0` still holds a freed level's halves. -/
def D1At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (vecBlocks (r .x13) (r .x11) (r .x13 <<< 4) ++ (blkS M X.sp 0x220 0x228 3 ++
    (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))) v8 (r .x9) v22 (r .x9) r M ∧
    GlOk X M ∧ r .x13 ≠ 0#64

/-- **`D2`** (label 1569): the halves freed, the result in `x9`; to free as `D3`. -/
def D2At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (blkS M X.sp 0x220 0x228 3 ++
      (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))
    v8 (r .x9) v22 (r .x9) r M ∧ GlOk X M

/-- **`XC`** (label 1427, `derive_config`'s `Err`): the result in `x9`; to free `scales` and `values`. -/
def XCAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (blkS M X.sp 0x1f0 0x1f8 4 ++ blkG M X.sp) v8 (r .x9) v22 (r .x9) r M ∧
    Model.deriveConfigRust X.logN X.rate = none

/-- **`XS`** (label 1446, more than 512 claims): `values` freed but `used` not yet lowered (`AllocPend` by `16 n`,
in `x11`), the result `29` in `x9`. -/
def XSAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ ArgsE X M ∧ r .x9 = 29#64 ∧ Res X (r .x9) M ∧ 512 < X.n ∧
    r .x11 = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.n) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    ∃ h, Rv64mc.ProofF.StackedOpening.AllocPend X.env.alloc M h X.live (GenF.Layouts.E.byteSize * X.n)

/-- **`X`** (label 1449): every block freed, the result in `x9` (`x22` holds it on every path but `XS`'s). -/
def XAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X [] v8 (r .x9) v22 (r .x9) r M
```

### `Rv64mcFaithful/ProofF/Whir/StackedOpening/Parts.lean`

```lean
open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0x380` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined allocations and frees load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hD : DeallocSpecTC env p L.deallocate.idx n
  hGE : GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx n
  hGF : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx n
  hGG : GrowOneSpecT env 8 80 p L.rawVecGluedClaim_GrowOne.idx n
  hDx : DuplexC env p L.duplex.idx n
  hPw : PowersC env p L.powers.idx n
  hDot : DotC env p L.dot.idx n
  hCfg : DeriveConfigC env p L.deriveConfig.idx n
  hRoots : SubspaceRootsC env p L.subspaceRoots.idx n
  hInv : KInvC env p L.inv.idx n
  hNs : NextScalarsC env p L.nextScalars.idx n
  hGr : GrindCheckC env p L.grindCheck.idx n
  hCl : ClmulC env p L.clmul.idx n
  hOod : ReadOodC env p L.readOod.idx n
  hSq : SampleQueriesC env p L.sampleQueries.idx n
  hMk : MerkleC env p L.merkle.idx n
  hAt : SubspaceAtC env p L.«at».idx n
  hNv : NovelEvalC env p L.novelEval.idx n
  hLn : LanesOfC env p L.closure0.idx n
  hFr : FoldRowC env p L.foldRow.idx n
  hFe : FromElemOptEC env p L.fromElemGlobal.idx n
  hSc : SumcheckC env p L.sumcheck.idx n
  hCc : ConcatSliceEC env p L.concat.idx n
  hC1 : Closure1C env p L.closure1.idx n
  hGl : GluedEvalC env p L.evaluate.idx n
  hMul : EMulC env p L.mul.idx n
  hMle : MultilinearEvalEC env p L.multilinearEvalE.idx n
  hCO : AbortsH env p L.capacityOverflow.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hSI : AbortsH env p L.sliceIndexFail.idx 0
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x380 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `VsoC` gives, its exact stop: `a0 = 2`, without `Room` at `vsoP` or at the panic
(`vsoFail`). Its disjunct is `BoolVerdict`-only work (WFcommon rule 18): a part discharges it at each stop
site by a named lemma (a callee's stop condition to `¬ Room` at `vsoP` or `vsoFail`), never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) ∨ vsoFail X.t X.d X.cs X.regs) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `VsoC` gives: `VsoPost` with the blocks in use the entry's, under `HeapPost` at no
debt, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ VsoPost X.env X.t X.bs X.d X.cs regs m r' m') m')
      (HeapW X.env X.live [] VsoOut) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `VsoC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **A1** (labels 0 to 146): `values`, `scales`, the claims' check, `derive_config`, the level loop's set-up. -/
def A1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ cfg sc s t' r M, C2At X cfg sc 0 s t' r M → AtV p i Q ret top rest 294 r M) →
    (∀ r M, XSAt X r M → AtV p i Q ret top rest 2892 r M) →
    (∀ r M, XCAt X r M → AtV p i Q ret top rest 2854 r M) →
    ∀ r M, C0At X r M → AtV p i Q ret top rest 0 r M

/-- **A2** (147 to 177): a level's `rounds` allocated, to its first round. -/
def A2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3At X cfg sc ℓ s 0 s.claim s.alphas [] t' r M → AtV p i Q ret top rest 608 r M) →
    ∀ t' r M, C2At X cfg sc ℓ s t' r M → AtV p i Q ret top rest 294 r M

/-- **A3** (304 to 367): round `j`'s table read, `alpha` and `beta` sampled; on `next_scalars`' `Err` through 1311
or 1313 and R21 to `M`. -/
def A3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs, Hyp env p i L n need X Q ret top →
    (∀ table alpha beta t' r M, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M →
      AtV p i Q ret top rest 736 r M) →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) →
    ∀ t' r M, C3At X cfg sc ℓ s j c al rs t' r M → AtV p i Q ret top rest 608 r M

/-- **A4** (368 to 524): the round's inner sum. -/
def A4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1050 r M) →
    ∀ t' r M, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 736 r M

/-- **A5** (525 to 545): `alpha` times the inner sum's pieces, `alpha` pushed. -/
def A5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1092 r M) →
    ∀ t' r M, C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1050 r M

/-- **A6** (546 to 593, 220 to 303): the round pushed and the claim reduced, to the next round or the rounds'
exit. -/
def A6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3At X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩])
      t' r M → AtV p i Q ret top rest 608 r M) →
    (∀ t' r M, C4At X cfg sc ℓ s (roundClaim c table alpha beta) (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩]) t' r M →
      AtV p i Q ret top rest 362 r M) →
    ∀ t' r M, C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1092 r M

/-- **A7** (178 to 219, 594 to 619): `μ`, `Subspace::new`, the branch on the final level. -/
def A7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs, Hyp env p i L n need X Q ret top →
    (∀ sub t' r M, C5At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 1240 r M) →
    (∀ sub t' r M, C11At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 2932 r M) →
    ∀ t' r M, C4At X cfg sc ℓ s c al rs t' r M → AtV p i Q ret top rest 362 r M

/-- **A8** (620 to 733): a non-final level's reads; on a read's `Err` through R19 to `D0`, `D3` or `M`. -/
def A8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub, Hyp env p i L n need X Q ret top →
    (∀ R t' r M, C6At X cfg sc ℓ s c al rs sub R t' r M → AtV p i Q ret top rest 1468 r M) →
    (∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) →
    (∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) →
    ∀ t' r M, C5At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 1240 r M

/-- **A9** (734 to 744, 799 to 884): from C6 to the batched loop's head (or, without queries, its exit); from the
head at query `k` to its middle. -/
def A9Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R, Hyp env p i L n need X Q ret top →
    ((∀ t' r M, C7At X cfg sc ℓ s c al rs sub R 0 0 t' r M → AtV p i Q ret top rest 1598 r M) →
      (∀ t' r M, C8At X cfg sc ℓ s c al rs sub R 0 t' r M → AtV p i Q ret top rest 1838 r M) →
      ∀ t' r M, C6At X cfg sc ℓ s c al rs sub R t' r M → AtV p i Q ret top rest 1468 r M) ∧
    ∀ k b, (∀ v t' r M, C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1770 r M) →
      ∀ t' r M, C7At X cfg sc ℓ s c al rs sub R k b t' r M → AtV p i Q ret top rest 1598 r M

/-- **A10** (885 to 916, 745 to 798): query `k` added to `batched`, to the next query or the loop's exit. -/
def A10Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b v, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C7At X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v) t' r M →
      AtV p i Q ret top rest 1598 r M) →
    (∀ t' r M, C8At X cfg sc ℓ s c al rs sub R (b + R.qw.getD k 0 * v) t' r M → AtV p i Q ret top rest 1838 r M) →
    ∀ t' r M, C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1770 r M

/-- **A11** (919 to 975, 1301 to 1304): the words freed, the OOD claim pushed. -/
def A11Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C9At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1952 r M) →
    ∀ t' r M, C8At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1838 r M

/-- **A12** (976 to 1071, 1305 to 1308): the queries' claim pushed. -/
def A12Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C10At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2144 r M) →
    ∀ t' r M, C9At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1952 r M

/-- **A13** (1072 to 1193): the halves, `high`, the rounds and the subspace freed, the next root copied. -/
def A13Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C10aAt X cfg sc ℓ s c al R b t' r M → AtV p i Q ret top rest 2388 r M) →
    ∀ t' r M, C10At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2144 r M

/-- **A14** (1194 to 1300): the claim's reduction, the next level's head. -/
def A14Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C2At X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩ t' r M →
      AtV p i Q ret top rest 294 r M) →
    ∀ t' r M, C10aAt X cfg sc ℓ s c al R b t' r M → AtV p i Q ret top rest 2388 r M

/-- **A15** (1466 to 1487, 1686 to 1718): the final level's reads; on an `Err` to `D3` (through R19) or to `D1`,
`D2` (through R17, R18). -/
def A15Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub, Hyp env p i L n need X Q ret top →
    (∀ F t' r M, C12At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3438 r M) →
    (∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C11At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 2932 r M

/-- **A16** (1719 to 1803): from C12 to the checks' head (checked, with queries) or their exit; from check `k` to
check `k + 1`, the exit, or on a mismatch through R17, R18 to `D1`, `D2`. -/
def A16Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub F, Hyp env p i L n need X Q ret top →
    ((∀ t' r M, C13At X cfg sc ℓ s c al rs sub F 0 t' r M → AtV p i Q ret top rest 3472 r M) →
      (∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M) →
      ∀ t' r M, C12At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3438 r M) ∧
    ∀ k, (∀ t' r M, C13At X cfg sc ℓ s c al rs sub F (k + 1) t' r M → AtV p i Q ret top rest 3472 r M) →
      (∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M) →
      (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
      (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
      ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3472 r M

/-- **A17** (1804 to 1898): `vec![None; μ]`, `sumcheck`, the point, closure 1; on `sumcheck`'s `Err` or unchecked
through R17, R18 to `D1`, `D2`. -/
def A17Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub F, Hyp env p i L n need X Q ret top →
    (∀ tail c' w0 t' r M, C15At X cfg sc ℓ s al rs sub F tail c' w0 t' r M → AtV p i Q ret top rest 3798 r M) →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M

/-- **A18** (1899 to 1928): the glued claims' terminal weight; on `evaluate`'s `Err` through R17, R18 to `D1`,
`D2`. -/
def A18Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s al rs sub F tail c' w0, Hyp env p i L n need X Q ret top →
    (∀ w t' r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M) →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C15At X cfg sc ℓ s al rs sub F tail c' w0 t' r M → AtV p i Q ret top rest 3798 r M

/-- **A19's call of `multilinear_eval`** (1929 to 1937): its arguments `folded[..2^μ]` and `tail` meet F's
`MultilinearEvalEPre`, the result's slot apart from both slices, with the blocks in use the allocator's. -/
def A19MleGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s al rs sub F tail c' w, Hyp env p i L n need X Q ret top →
    (∀ r M, (∃ h lv, AllocAt X.env.alloc M h lv ∧ MultilinearEvalEPre X.env
        (F.folded.take (2 ^ ((X.logN - al.length) % 64))) tail lv X.τ r M) →
      AtV p i Q ret top rest 3874 r M) →
    ∀ t' r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M

/-- **A19** (1929 to 2053): the residual, the verdict, the final level's drops, to `D1` or `D2`. -/
def A19Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s al rs sub F tail c' w, Hyp env p i L n need X Q ret top →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M

/-- **A21** (1556 to 1593, the pilot's `drop_full_ok` with its new entries): from each drop to `M`. -/
def A21Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) →
    (∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) ∧ (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) ∧
      (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) ∧ (∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M)

/-- **A22** (1326 to 1448, the pilot's `drop_ok` with its new entries): from `M`, `XC` or `XS` to `X`. -/
def A22Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, XAt X r M → AtV p i Q ret top rest 2898 r M) →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) ∧ (∀ r M, XCAt X r M → AtV p i Q ret top rest 2854 r M) ∧
      (∀ r M, XSAt X r M → AtV p i Q ret top rest 2892 r M)
```
