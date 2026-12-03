# Re-check of round 5: `verify_bus_balance`'s contract and cuts (track B, wave B2)

Reviewed `/home/devops/leanEthereum/leanVM-t12` at `191c1b0e82` (branch `formal/rv64mc-faithful-wb2`), the head the coordinator's correction names. `59e59b4a33` is not an object in this repository, so the diff read is `a9d80a24a6~1..191c1b0e82 -- formal/rv64mc`, without the merges and the callee proofs. Nothing in the worktree was edited. All scratch files are under `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/r5`.

## Verdict

**Freeze the statements.** R5-1 and R5-2 are fixed in `Cut.lean` and in the twins. R5-3 is fixed for callee reads, and no rule B added hides a read that a cut fails to state. No BLOCKER.

One MAJOR finding remains against the tool, not the statements: `vbb_liveness.py` still does not count reads through an indexed frame pointer in `verify_bus_balance`'s own body (the sides' records), so the committed "51 cuts, 0 not ok" does not cover 30 frame words at six cuts. I checked those words by two other routes and the Lean states them all, so this needs a tool fix and a regenerated log, not a statement change and not another statement review.

## What was run

| check | result |
| --- | --- |
| `lake build --no-build Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Cut` | rc 0, all targets up to date |
| `fuzz_b2_cuts.py --jobs 4 fibonacci-rate4.words` | 26 patches, 0 failures; identical to `run_fuzz_b2_cuts_fibonacci.log` apart from wall times |
| `--mutate cut-iter --only none` | 1 failure, `SOut: iter_end` |
| `--mutate cut-layouts --only none,trunc-bytecode_value,trunc-gkr-children` | 897 failures, every printed reason `<Cut>: layouts` |
| L's `liveness.py` (faithful `0a098b9bdd`) on vbb's template, `--frame`, B's `ARG`, `OBJ`, `OUT`, `OK_OUT`, per-site arguments, `--cuts Cut.lean` at the 51 labels | no register or slot missing from the Lean, once the records' spelling is read by hand (below) |
| My perturbation run over all 26 patches (both xor masks on every live word, verdict recorded per mask) | 2205 (cut, word) pairs; see findings |
| capture, seed 9901, `--jobs 4`, 36 fixtures | 72 runs, 24 calls checked, 0 failures, 0 cut failures; every per-cut line identical to `run_capture_b2_cuts_9901.log` |

L's tool needed three changes in a scratch copy to read this file: `lean_defs` skips `structure`, `mentions` follows only capitalised names (so `layerErrRest`, `lOwn`, `sideOwn` were not followed), and arity is per callee where B's table is per site. With those, and `--base 'spOf R0',sp --reg regs --state m,M`, it runs.

## R5-1: fixed

`layouts : LayoutsAt l (spOf R0) m bL` is in `Mem` (`Cut.lean:1016`), `Fin` (`:1035`), `Cl` (`:1062`), `Bs` (`:1087`), `Bp` (`:1117`), `Chkd` (`:1138`), `SOut` (`:1332`) and `OkOut` (`:1348`). Each twin appends `layouts_fields(cap, s)[0]`, so the verdict is no longer dropped.

Evidence it is checked for the right reason: in my perturbation run the push layout's depth word (`sp + 0x248`), which is in no owned-block list, fails exactly `<Cut>: layouts` at each of the eight cuts under both masks. L's tool finds every word of `sp + 0x218 .. 0x2b8` mentioned at every cut where it is live.

## R5-2: fixed

`iter_end : m.getMem (spOf R0 + 0x3c8#64) = 3#64` is in `SOut` (`Cut.lean:1333`), with the twin check. Changing `sp + 0x3c8` at `SOut` fails `SOut: iter_end` alone. It matches the consumer: `DropSidesPre` (`Drop/DropGlueBusDefs.lean:107`) reads `alive.start` and `alive.end` and owns nothing when they are equal, and 3396 stores 3 to `alive.start`.

## R5-3 and the lead's four questions

### 1. The four liveness rules

**`try_map` never loads its captures' word 0 (`sp + 0x567`): correct.** `TryMapNeverShortCircuitCH2be087e3.lean` loads `a3 + 0x18` (instruction 14), `a3 + 0x10` (22) and `a3 + 0x08` (28), and never `a3 + 0`. Nothing dereferences the pointer stored at `sp + 0x520`. The tool still counts `sp + 0x520` itself as read (`ARG` gives 32 bytes), which is an over-count in the safe direction.

**The drop at 3400 reads only start and end: correct.** `DropGlueEnumerateIntoIteHf1b15719.lean` loads `a0 + 0` and `a0 + 8`, and returns at once when they are equal (instructions 0 to 2, then 43). 3396 stores 3 to `sp + 0x3c0` and `SOut.iter_end` gives 3 at `sp + 0x3c8`. The store kills the first word, and the second is live at `SOut` and pinned.

**Empty buffers' dangling pointers: no read is hidden, but the rule is a statement about the fixtures, not a proof.** The rule is "the word was 8 at every visit where it was perturbed". These buffers are not empty in general: every real layout has tables, and the layer's point is nonempty after the first layer. So for these pairs the mechanical check says nothing about the nonempty case. The log has 15 such (cut, word) pairs over 7 distinct words (the brief says 12):

| cut | words | what they are | where the Lean states them |
| --- | --- | --- | --- |
| `Smp` at 269 | `0x238`, `0x270`, `0x2a8`, `0x290` | the three layouts' tables pointers and the count layout's framework pointer | `Smp.layouts` (`Cut.lean:592`), through `BusLayoutAtH`'s two `PVecAtH` |
| `ErrL` at 2461 | the same four, and `0x40`, `0xe0`, `0x120` | the equalities', `x`'s and the point's buffer pointers | `ErrCommon.layouts` (`:862`); `layerErrRest` (`:894` to `:904`) names all three with their capacity words `0x80`, `0xa8`, `0xc0` |
| `ErrL` at 2482, 2603 | `0x40`, `0x120` | as above | as above |

Label 269 is reached once, in the `small` patch (no tables), and the `ErrL` labels only where the point is still empty. I read each predicate: in the nonempty case the owned-block list pins the pointer to a live block. The value 8 is stated nowhere, as WFcommon line 54 requires, and it is irrelevant: the drops skip a capacity of 0, and `SelectorsPre` (`Bus/Selectors/Defs.lean:67`) keeps its alignment and window conditions inside `pls = [] ∨ …`. I did not check every other callee's `Pre` for an unconditional alignment on a possibly empty slice.

**`MlCall`'s `x11`, `x13`: not dead, but no part reads them from this cut.** The callee dereferences both (`MultilinearEvalE.lean`, instructions 47 and 111), so "dead on purpose" is the wrong name. They are unpinned on purpose. `MlCall` (`Cut.lean:926`) states `x10`, the lengths in `x12` and `x14`, `|mle| = 2 ^ |pt|`, and that the result slot is apart from the slices at `x11` and `x13`. A perturbed pointer names another slice and the cut still holds.

The cut is consumed by no part. B21 runs 1843 to 1945 through both calls (map section 5), and no part starts at 1857, 1858, 1903 or 1904. Its loop 1895 to 1921 is bounded by `Ys.n : regs .x22 = 3`, so it unrolls to two iterations and needs no loop cut. B21 gets the slices from `Ys.children` (`ChildrenAt`: pointer, length and contents of each child) and `Ys.y` (`x9`, `sp + 0x1f8`), which is what 1850 to 1855 and 1897 to 1901 load. So `MlCall` only records the slot conditions of the coming `MultilinearEvalEPre`, as its docstring says.

### 2. The coverage criterion

It is sound in one direction only, and I closed the other direction by hand.

- **A word the Lean states but the twin does not check** is reported missing. That errs on the safe side and cannot slip through.
- **A word the twin checks but the Lean does not state** does slip through. The twins compute owned-block lists from memory where the Lean takes them as parameters, which is how R5-1 passed before. Only a check of the Lean text catches this. I ran L's `--cuts` mode for that: at all 51 labels every live register and slot is mentioned by the cut's structure through its definitions, apart from the records below, which I read by hand.
- **Noticed is not determined.** The tool tries mask 1 first and stops at the first notice, so a field that states only alignment would count. I ran both masks on every word: no word is noticed under mask 1 and missed under mask 8, so there is no alignment-only pin at this head.
- **A raise counts as noticed.** 27 (cut, word) pairs are never noticed by a field, only by the new `hdr` guard raising `ValueError('vec length …')`: the claims' pointer and length (`0x310`, `0x318`) from `Cl` to `SOut`, the forms' pointer and length (`0x3b0`, `0x3b8`) in the side-loop cuts, `x10` at `AsCoord` and `x11` at `AsForm`. Each is stated in the Lean (`ClaimsAt`, `FormsAt`, `AsCoord`, `AsForm.other`), so nothing is hidden, but the tool gives no evidence for them.

**B's live sets against L's.** With B's tables, B's live set contains L's at every label, and is larger at four (`0x300` at `Cl`; `0x300`, `0x320`, `0x328`, `0x340`, `0x348` at `Bs`, `Bp`, `Chkd`), except for the records window.

### 3. The mutations

- `cut-iter` is caught for the right reason: `SOut: iter_end`, one failure, in the committed log and in my rerun.
- `cut-layouts` is caught for the right reason, but the committed log does not show it for the eight new cuts. The fuzzer prints 20 reasons per patch, and in `run_fuzz_b2_cuts_mutation_cut-layouts.log` those end at `Prod: layouts`. The eight cuts appear only as counts. The mutation changes only `layouts_fields`' verdict, so no other field can fail, and my perturbation run shows the `layouts` field failing alone at each of them.

### 4. Capture 9901 and the fuzz

The fuzz rerun matches the committed log. The capture rerun on seed 9901 gives 72 runs, 24 calls, 0 failures and 0 cut failures, with the same per-cut hold counts as the committed log.

## Findings

### MAJOR (tool; no statement change): indexed frame reads in vbb's own body are not counted

`vbb_liveness.py:54` to `:58`: `step` records a frame slot only for a load whose base is `x2`. At 2797 to 2817 the side loop computes `x10 = sp + 0x3d0 + 80 * side` and loads ten words of the side's record through it (`+0x00` to `+0x48`), then loads the layout's framework pointer and length through `x18`, itself loaded from the record (2810, 2812). None of this is live for B's tool. L's tool refuses the template until the window is declared (`--index 0x3d0:0xf0`), and then reports `sp + 0x3d0 .. 0x4b8` live at `SInv`, `BInv`, `AsForm`, `Pw`, `EvCall` and `BOut`, absent from B's sets.

So "at all 51 cuts every live register and slot is pinned" (`wb2-defence.md`, R5-3) does not cover these 30 words at six cuts. This is the same class as R5-3.

The statements are right:
- `RecordAt` (`Cut.lean:1157`) states all ten words of a record, and `RecordsAt` (`:1169`) the records from `k0` on. `SInv` carries `RecordsAt … k` (`:1219`); `BInv`, `BOut`, `AsForm`, `Pw` and `EvCall` carry `k + 1` (`:1287`, `:1312`, `:1518`, `:1555`, `:1594`). L's `--cuts` mode flags them only because `RecordAt` spells the address `spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)`.
- With the window added to the live sets, every record word is noticed by the twin's `records` field at `SInv`, and the words of the sides still to come at the other five cuts. The unpinned ones are words 2 to 9 of the side already loaded (dead) and `sp + 0x478`, the count side's empty fingerprint vector's pointer (8).
- The layouts read through `x18` are in `layouts` at all six cuts.

Fix: give `step` and `frames` L's rule (a load through a register holding `sp + c`, and an indexed one through a declared window), or run L's tool with `--index 0x3d0:0xf0` beside B's. Regenerate `run_vbb_liveness_fibonacci.log` and correct the defence's claim.

### MINOR 1: `ARG[('busLayout', 1)]` is 8, the callee reads 24

`vbb_liveness.py:243`. At 30 and 39 `a1 = sp + 0x200` and `a2 = 3`: the framework rows `[0, log_memory, log_bytecode]` stored at 21 to 23. No cut lies between the stores and the calls (the first is `Grd` at 71), so no result changes. Fix the row.

### MINOR 2: a raise counts as a pin and is not printed

`vbb_liveness.py:571` to `:579`. The 27 raise-only pairs above get no field verdict. Fix: have the guarded readers return a failing verdict, or print raise-only pins under their own rule as `empty-ptr` is.

### MINOR 3: `empty-ptr` shows a fixture gap, not an empty buffer

`vbb_liveness.py:481` to `:485`, and the map's line 356. Add a constructed `Err` state past the first layer (a truncation in the second layer's children would do) and reach 269 in a patch with tables, so the 15 rows are pinned instead of excused. Until then the map should say these were checked by reading the Lean.

### MINOR 4: `MlCall`'s `x11`, `x13` are labelled dead

`vbb_liveness.py:444` to `:453` and the log. They are read by the callee and left unpinned on purpose. Reword the reason to "unpinned: no part starts at this cut; B21 takes the slices from `Ys`". No Lean change is needed for the freeze. `MultilinearEvalEC` is still not on this branch, so whether `MlCall`'s conjuncts match its `Pre` stays owed, as in round 5.

### MINOR 5: the defence says each narrowing rule is printed in the log

`wb2-defence.md`, R5-3: "each printed under its rule in the log". The log prints `empty-ptr` and the dead-on-purpose reasons. The `sp + 0x567` row and the `SITE` row for 3400 appear only in the source and the map (no line of the log mentions `0x567`, `SITE` or 3400). Print them, or correct the sentence.

### MINOR 6: `cut-layouts`' log does not show the reason at the new cuts

`fuzz_b2_cuts.py:259` prints 20 reasons per patch. Print the distinct reasons per cut, so that `Mem: layouts` to `OkOut: layouts` are in the committed log.

### MINOR 7 (carried from round 5): `AsForm.pre`'s `own`

`Cut.lean:1506`: `pre : ∃ own τ, AddScaledPre …`. This is provable as it stands, because `AddScaledPre` ties `own` by `FormAtH m (regs .x10) f own` and `FormsAt` gives the same form at the same address. The part after the call needs the lemma that `FormAtH`'s blocks are determined by memory. Round 5 asked for a note; there is none in the cut or the map.

## Not checked

- Callee contracts other than `SelectorsPre` for an unconditional condition on an empty slice's pointer.
- The front and GKR cuts beyond what L's tool and the perturbation run cover mechanically. Rounds 2 to 4 reviewed them.
- `MlCall` against `MultilinearEvalEC`, which is not on this branch.

## Worktree state

The worktree has uncommitted edits to `status.md` and `wb2-defence.md` (the `BusLayoutC` row and section). Three untracked files under `Rv64mcFaithful/ProofF/Bus/FromElemForms/` appeared while I worked. None are mine. Nothing of mine is left running.

---

# Addendum: the `Err`-word policy (`4a03285028`)

Reviewed `4a03285028` in the same worktree (head at the time of reading). The template is unchanged from `191c1b0e82`. Nothing edited; I built one stale module (`Bus.TableSumcheck.Defs`, 2 s, rc 0) to confirm it compiles.

## Verdict

**Accept.** The payload locations are right at every `Err` label, both exemptions are right, no honest path stores anything but a discriminant below 31 at `Err.f0`, and the twins and mutations check the new fields. One owed item crosses to track T and is not a defect of this commit.

## What was run

| check | result |
| --- | --- |
| `lake build --no-build` of `Cut`, `VerifyBusBalance.Defs`, `Evaluate.Defs` | up to date |
| `Bus.TableSumcheck.Defs` | was out of date; `lake build` of it alone: rc 0 |
| `fuzz_b2_cuts.py --jobs 4` | 28 patches, 0 failures; `Err` cuts held 1, 9, 18, 1, 2, 2, 6, as the defence says |
| `--mutate cut-errword` on the seven `Err` patches | 15 failures, all `<Cut>: word`: `ErrOut` 1, `ErrG` 4, `ErrG2` 6, `ErrL` at 2355 1, at 2603 3 |
| `--mutate vbb-errword` | 7 of 7 |

## 1. The payload locations

Each was traced on the listing from every predecessor of the label to the store at `res + 8`.

| cut | field | where the word comes from | where it is stored |
| --- | --- | --- | --- |
| `ErrOut`, 186 | `x10` | from 64: the constant 15 set at 62; from 70: `grind_check`'s `a0`, not the `Ok` niche | 187 |
| `ErrG`, 2078 | `x16` | from 539 and 582: the constant 2 set at 537; from 2662: `x9` copied back at 2657 | 2080 |
| `ErrG2`, 2083 | the slot word | already written at 2080, or by the post-GKR exits (2118, 2194, 2198, 2316, 2352, 2358, 2458, 2521, 3509) | in place |
| `ErrL`, 2355 | `x16` | the sumcheck's result word 1, loaded at 760 | through `x9` (2622, 2657) to 2080 |
| `ErrL`, 2603 | `sp + 0x148` | from 830: the first child's `next_scalars` word 1 (778, 793, 805); from 2589: `x19` stored at 2508 or 2564, or 10 at 2513 | loaded at 2616 or 2619, then as 2355 |

**The 2461 exemption is right.** No register or slot holds the discriminant at the cut. The code sets it to 10 (`GkrLayer`) afterwards on both arms: `x19` at 2469, stored at 2564, or `sp + 0x148` at 2512 to 2513.

**The 2482 exemption is right.** The only entry is 922, with `x19` the later child's error word, which `stream` pins to `StreamExhausted`. Nothing writes `x19` between 2482 and the store at 2508.

Two entries are dead and the parts must refute them rather than establish the cut: 2077 into 2078 (from `GkrOut`, where `sp + 0xc0` would have to be `2^64 - 1`) and 936 into 2603 (where the children vector's capacity would have to be `2^64 - 1`). On the second, `sp + 0x148` holds a pointer, so `ErrL.word` would be false there. That is fine as long as the part from `Ch1` proves the capacity is 4 or a grown one, which it has from 857 and the reserve's post.

## 2. Could an honest run store a word of 31 or more?

No.
- `VerifierError` is 16 bytes with its tag word at offset 0 and tags equal to indices 0 to 30. `GkrLayer`'s field is at offset 8.
- `Err.f0` is 8 in `ResultBusResult`, `ResultE` and `ResultTableEvaluations`. So the word at `Err.f0` is always the discriminant, and `GkrLayer`'s `usize` lands at `res + 16` (2081, 2359, 2195, 2199, 2317, 2353, 3509 through `x11 = 0x10`).
- Every constant the three templates store at `Err.f0` is in range: 15, 2, 10, 11, 12, 13 in `verify_bus_balance`; 0 in `evaluate`; 14 in `table_sumcheck`.
- Every other store forwards a callee's discriminant with full-word loads and stores: `grind_check`'s `a0`, word 1 of `sumcheck`, `next_scalar`, `next_scalars` and `evaluate`.

## 3. `evaluate` and `table_sumcheck`: is reading enough?

Yes, for the truth of the two new conjuncts.
- **`evaluate`** has one `Err` exit, 671 to 673, reached from the two size tests at 15 and 19. It stores tag 1 and the constant 0 (`MultilinearSize`). The slot is written nowhere else on a failing path.
- **`table_sumcheck`** has three `Err` stores: 124 to 127 (the sumcheck's words, loaded at 93 to 95), 1378 to 1382 (`next_scalars`' words, loaded at 1140 to 1142) and 1439 to 1443 (the constant 14).

A unit run would test only the twins' plumbing. The vbb fuzz already reaches `evaluate`'s `Err` through the `bytecode-len` patch (payload 0 at vbb's slot), though without the `EvaluateC` twin attached. Not needed to accept.

## 4. Twins and mutations

- The twins mirror the Lean: `err_word` on `x10`, `x16`, the slot word, and at `ErrL` only for 2355 and 2603. `EvaluateC.post` and `TableSumcheckC.post` check word 1 below 31 on `Err`.
- Both mutations negate the check, and each reached cut fails on `word` alone. `ErrL` at 2461 and 2482 do not fail, as they should not.
- The liveness check moved to L's tool with `vbb_liveness.dead`. The four discriminant entries are gone and the five that remain are the payload's field word, which the post leaves unstated. `gaps: 0`, and `gaps: 1` (`x16` at 2078) with `ErrG.word` dropped.

## Findings

- **Owed, crosses to track T (not a defect here).** At this head `GrindCheckC`, `SumcheckC` and `NextScalarC` do not state the bound: their `Err` arms give `≠ Ok.tag` or the tag only (`Shared/Contracts/Transcript.lean:117`, `:96`; `Shared/Contracts/Sumcheck.lean:94`). So `ErrOut.word` from 70, `ErrL.word` at 2355, `ErrG2.word` on the `next_scalar` and sumcheck exits, and `TableSumcheckPost`'s arm from 124 are provable only under a named hypothesis until T adds `ErrWordOk` there. The defence says so. Track it so the three contracts land before B's parts close.
- **MINOR.** `Shared/Repr/Result.lean`'s header still says the `Err` arm "pins the tag only, not the `VerifierError` payload" and lists only `ResultEAtH`. That file is from faithful `514f87070c`, not B's commit.
- **MINOR.** The defence's build line reports rc 0 for `Bus.TableSumcheck.Defs`, but its build product was stale when I looked (a dependency was rebuilt since). It builds clean.

The worktree has untracked files under `Rv64mcFaithful/ProofF/Bytecode/Evaluate/` and `campaign/faithful/maps/bytecode_evaluate.md`; none are mine. Nothing of mine is running.
