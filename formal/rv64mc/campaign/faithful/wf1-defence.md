# Wave F1 defence: `clmul`, `E::mul`, `E::pow`, `poly_eval`, `dot`, `eq_eval`, `index_mle`

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf1`, base `51668e0ce` (`formal/rv64mc-faithful`), with `formal/rv64mc-faithful-base1` merged at `3b546d673` and its capture fix `ade1f7dcf` at `f93496115`. Brief: wave F1 of `waves.md` 3.2, freezing and proving F's shared contracts `ClmulC`, `EMulC`, `EPowC`, `PolyEvalC`, `DotC`, `EqEvalC`, `IndexMleC` (2.3), `clmul` first as the probe of section 9.

## 1. The `clmul` probe (written as it closed)

**Outcome: it closes by the legacy route, `simp only` with the Model's unfoldings and `ac_rfl`, with no `BitVec` block lemma, once the executor is stopped three times to name registers by their Model values.**

- **First try, one executor run, then the legacy closers on the final goals.** `rv_autoTH` runs all 273 instructions in about 5 s; the low word closes by `simp only [Model.clmulLow, classMask_*]; ac_rfl` (about 0.5M heartbeats with the executor). The high word does not: its goal prints as 261,379 lines, because O3 reuses each operand's bit reversal 16 times and the reversed product's reversal network uses it 2^6 times, so the goal's tree is exponentially larger than its graph; `simp only [swapBits, bswap]` alone timed out at 4M heartbeats.
- **What closed it.** `rv_autoTH hp stop [50]`, `rv_symTH hp stop [314]`, `rv_symTH hp stop [418]`, `rv_symTH hp`: at each stop a register is replaced by its Model value through `total_upd` (`Shared/Lemmas/Exec.lean`): at pc 50 the class-mask load (`env.data`, `getMem_data`); at pc 314 the two operands' reversals (`reverse_net`, closed by `simp only [swapBits, bswap]` alone); at pc 418 the reversed operands' product (`Model.clmulLow`, `ac_rfl`). The final goals are then small: the low word by `ac_rfl`, the high word by `reverse_net` and `simp only`. Program counters are template positions (two per instruction: a label, then the operation).
- **Cost.** 139,742 heartbeats for the whole theorem (under the default 200,000: no raise); `lake build` of the module about 9 s wall.
- **The method for the other field kernels.** (1) Stop where a reused value is complete and name it by its Model form. (2) Where the compiler drops a term it knows is zero (here none; in `E::mul` the product's high word's top bit), a Model-level fact and a normalizing `simp only` set (`field_norm`, `Shared/Lemmas/FieldBlocks.lean`) before `ac_rfl`. No bit-level case split was needed for `clmul` or `E::mul`.

## 2. The frozen contracts (`Rv64mcFaithful/ProofF/Shared/Contracts/Field.lean`, `Multilinear.lean`)

All seven are plain `HoldsTH` (no allocator is reachable), write set `fun regs _ a => StackW env (regs .x2) (fun _ => False) a` (the amended `WFcommon.md`'s form with `Out := fun _ _ _ => False`), precondition only the arguments' representation.

| contract | Pre | Post | stop |
| --- | --- | --- | --- |
| `ClmulC` | `True` | `Spec.Field.Clmul.Post` (reused): `a0 = lo128 (Model.clmul a0 a1)`, `a1 = hi128 …` | none |
| `EMulC` | `True` | `Spec.Field.EMul.Post` (reused): `Model.eMul (a0, a1) (a2, a3)`'s limbs | none |
| `EPowC` | `True` | `EPowPost`: `Model.ePow (a0, a1) a2`'s limbs | none |
| `PolyEvalC` | `ESliceH` of `(a0, a1)`, point limbs in `a2`, `a3` | `Spec.Multilinear.PolyEval.Post` (reused) | none |
| `DotC` | `ESliceH` of `(a0, a1)` and `(a2, a3)` | `DotPost`: `∃ v, Model.dotRust xs ys = some v ∧ a0, a1 = limbs v` | `DotStop`: `a0 = 2 ∧ Model.dotRust xs ys = none` |
| `EqEvalC` | as `DotC` | `EqEvalPost`, the same over `Model.eqEvalRust` | `EqEvalStop`, likewise |
| `IndexMleC` | `ESliceH` of `(a0, a1)` | `Spec.Multilinear.IndexMle.Post` (reused) | none |

`ESliceH env sp ptr len xs m`: `SliceArgs EListAt m ptr len (xs.map limbs)`, `ptr % 8 = 0`, and `xs = [] ∨ (inWindow ptr (16 |xs|) ∧ (ptr + 16 |xs| ≤ stackLimit ∨ sp ≤ ptr))`.

**Changes after the freeze, and why.**
- **`EPowC` is not the legacy `GEN.pow`.** The faithful image's `E::pow` takes `self` in `a0`, `a1` and the exponent in `a2` (the disassembly; the legacy image had `self` fixed to `GEN`), so the post is `Model.ePow` of `self`, not of `Model.eGen`. Fuzzed with random `self`.
- **`DotC`, `EqEvalC` made two-sided** (commit `2768d7a34`), per the amended `WFcommon.md` section 3 (review of batch I, R1-1): the legacy one-sided `∀ v, Model = some v → result = v` replaced by `∃ v, Model = some v ∧ result = v`. `Fail` is the Model's failure (`Model.dotRust xs ys = none`, `Model.eqEvalRust xs ys = none`, that is unequal lengths) and is listed in `status.md`. The other five have `Option`-free Models and no stop.
- **`ESliceH` is my own** (`Shared/Contracts/Multilinear.lean`): T's `Shared/Repr/Vec.lean` (`VecAtH`) arrived with the base merge; a slice `&[E]` is not a `Vec` header, so I kept `ESliceH` and flag it for reconciliation with T's `EVecAtH`/slice forms (it is `ReadOk` for an 8-aligned pointer plus `EListAt`).

**Which call-site fact discharges each `Pre` conjunct.** The capture fuzzer checked `ESliceH` at every dynamic call on the 72 fixture runs (below): every caller passes heap or caller-stack slices, 8-aligned, in a window, outside the callee's stack; `PolyEvalC`'s callers `verify_bus_balance` and `keccak::verify_layer` (sites `8001ae30`, `80021990`); the full site tables are in `run_capture_f1_9203.log`. No caller passes unequal lengths to `dot` or `eq_eval`, so callers that know the lengths agree never see the stop.

**Which caller uses each `Post` conjunct.** Every caller (B, E, K, W, T per `waves.md` 2.3) reads the result limbs in `a0`, `a1`; nothing else is returned. `keepAbove` (below) gives callers the words above the callee's `sp` kept.

## 3. Fuzzing

- **Unit, random state** (`contract-fuzz/field.py`, a port of the Model on limbs; commit `ed4b1d0c9`): `python3 -I field.py $PWD ../../../out/genF.elf <mode> 3000 9101` for each of the seven modes: all `ok` (`run_<mode>_9101.log`); `dot`, `eq_eval`: 476 Model-`none` cases each, every one stopping with `a0 = 2` and a stack-only frame. Frames checked against the stack, ABI registers restored. Mutation (`reduce` without its `>>> 60` term): `emul` 175 of 200 caught, `poly_eval` 84 of 200.
- **Capture over the fixtures** (`capture_f1.py`, batch I's `capture.py` with `contracts/field_f1.py`): after the fix of `ade1f7dcf` (stops, `StackW` frames, windows and `sp` enforced), seed 9203, 72 runs: `2,919,770 calls checked, 0 failures (Pre 0, other 0)` (`run_capture_f1_9203.log`). Before the fix, seed 9201: 3,304,926 calls, 0 failures (Pre and post only). Mutation `f1-reduce` (seed 9202): `DotC` 1,270 of 1,308 and `PolyEvalC` 1,035 of 1,244 caught; `EPowC` 0 of 1,376 (the image's exponents never reach the dropped term). No fixture call reaches `dot`'s or `eq_eval`'s stop, so the stop evidence is the unit fuzzer and the proofs.

## 4. Proofs, per function

| function | module | theorem at the image | heartbeats (measured, `#count_heartbeats`) | build |
| --- | --- | --- | --- | --- |
| `clmul` | `Field/Clmul.lean` | `Field.Clmul.total_image env hd (hn : 160 ≤ need)` | `total` 139,742 | 9 s |
| `E::mul` | `Field/EMul.lean` | `Field.EMul.total_image env hd (hn : 240 ≤ need)` | `total` 83,460 | 17 s |
| `E::pow` | `Field/EPow.lean`, `EPowBlocks.lean` | `Field.EPow.total_image env hd hd' (hn : 288 ≤ need)` | `loop` 107,060; `total` 384,343 (raised to 600,000); block lemmas ≤ 9,887 | 18 s |
| `poly_eval` | `Multilinear/PolyEval.lean`, `Slice.lean` | `Multilinear.PolyEval.total_image env hd (hn : 272 ≤ need)` | `body` 134,070; `total` 103,326 | 12 s |
| `dot` | `Multilinear/Dot.lean` | `Multilinear.Dot.total_image env hd hA (hn : 288 ≤ need)` | `body` 152,653; `total` 134,288 | about 25 s |
| `index_mle` | `Multilinear/IndexMle.lean`, `IndexMleBlocks.lean` | `Multilinear.IndexMle.total_image env hd (hn : 304 ≤ need)` | `body` 200,457 (raised to 300,000); `total` 116,339 | 21 s |
| `eq_eval` | `Multilinear/EqEval.lean` | `Multilinear.EqEval.total_image env hd hA (hn : 272 ≤ need)` | `body` 144,719; `total` 120,067 | about 25 s |

`hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data` (clmul's class mask), `hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data` (pow's mask), `hA : AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.AssertFailedUsizeUsize 0` (T's panic stub, `CoreH`'s `AbortsH`). Each image theorem carries `#guard_msgs` with `[propext, Classical.choice, Quot.sound]`; every module built rc 0 with no warning from it (`lake build Rv64mcFaithful.ProofF.Multilinear.EqEval Rv64mcFaithful.ProofF.Multilinear.Dot Rv64mcFaithful.ProofF.Field.EPow Rv64mcFaithful.ProofF.Multilinear.PolyEval`: `Build completed successfully`). Two heartbeat raises: `EPow.total` to 600,000 (384,343 measured: one executor run covers the entry, three calls and the invariant on two paths; splitting the two first-bit loop entries into lemmas would remove it) and `IndexMle.body` to 300,000 (200,457 measured: one executor run, five calls, three stops). Wall times were measured on a host shared with other tracks; `lean-slot.sh` waits are excluded.

**The loops.** `poly_eval` (backwards), `dot`, `eq_eval` (forwards) are `Total.loop` from the loop head with an invariant naming: the pointers as `ptr + ofNat (16 j) + 8`, the accumulator's limbs as the Model's prefix fold (the legacy `hor`; `dotPre`, `eqPre`), the callee-saved registers not spilled, `FrameW (StackW env top …) m M`, `env.Static M`, the code map, and the stack's saved words from `top - frame` up as the prologue's store chain (so the executor reads the epilogue's loads through it). Each pass: element loads through the frame (`ESliceH.load`), three `clmul` calls through `keepAbove hC`, the inlined `reduce` closed by `eMul_eq_halves` (or `eMul_eq_halves'`), `field_norm`, `ac_rfl`.

## 5. Helpers put in `Shared/` (lead to deduplicate)

- `Shared/Lemmas/Exec.lean`: `getMem_data`, `total_upd`, `keepAbove`, `frameW_of`, `stackW_mono`, `stackW_sub`.
- `Shared/Lemmas/FieldBlocks.lean`: `reduce64`, `reduce_eq_reduce64`, `hi128_clmul_shr63`, `shr_shr_zero`, `eMul_eq_halves`, `eMul_eq_halves'`, the `field_norm` macro.
- `Shared/Contracts/Field.lean`, `Multilinear.lean`: the frozen contracts and `ESliceH`.
- Proposed, left local: `Multilinear/Slice.lean` (`ESliceH.load`, `win`, `al`, `toNat_elem`); `Dot.lean`'s `fwd_ptr`, `fwd_exit`, `end_ptr` (forward slice walks); `Field/EPowBlocks.lean`'s spread and square lemmas (`sprU`, `lo_spread`, `hi_spread`, `eSquare_fst`, `eSquare_snd`, `or_even`, `shl1_m5`, `spill_odd`, `and_xor_and`).

## 6. Pitfalls found (for `PROVING.md`)

- `exact h` or `assumption` at default transparency against a large goal inside `first | …` or `try` can reach the maximum recursion depth, which neither catches; use `with_reducible assumption` or a targeted lemma.
- `simp [BitVec.toNat_ofNat]` on `-k` literals reached the maximum recursion depth (the known pitfall); `stackW_sub k rfl (by omega)` avoids it.
- `ac_rfl` compares atoms by unification: with `Model.clmul` applications as atoms it can unfold them and reach the maximum recursion depth (`eq_eval`'s second limb); `generalize` the products to variables first.
- `ac_rfl` does not reorder under a non-AC operator (`<<<`, a `clmul` argument): distribute the shifts first (`field_norm`) and state the Karatsuba lemma in the code's operand order (`eMul_eq_halves'`).
- The executor reads static-data loads over `EnvH` only as `M.getMem a`: name the register by `total_upd` with `getMem_data`.
- A plain `StackW` callee's frame comes back unfolded (`∀ a, ¬ W a → …`): `frameW_of` folds it for `rv_frameTH`, and `keepAbove` gives the form loads are read through.

## 7. Notes on tooling

- `lean-slot.sh` without systemd (`LEAN_SLOT_NOSCOPE=1`), per the coordinator; slots were often all busy, so builds waited minutes.
- Commit `2768d7a34` (the `DotC`/`EqEvalC` fix) also carries batch I's `capture.py`, `census_map.py`, `model_route.py` and `contracts/*.py`, staged by a `git checkout 7ba00352a -- …` before that commit; their content is identical to `formal/rv64mc-faithful-base1`'s, so the merge that followed was clean.

**`index_mle`.** The image knows `g` stays in `K` (`GEN = (2, 0)`, and `eSquare (a, 0)` keeps the second limb `0`): it keeps only `g.0`, multiplies `c * (1 + g)` with two `clmul` calls (the product with `0` dropped, `clmul_zero_right`), then `acc * factor` with three, then squares `g.0` inline with a spread schedule different from `E::pow`'s. The invariant carries `(limbs g).2 = 0` (`st_snd`). Three executor stops per pass name the factor's limbs and the spread halves; without them one `ac_rfl` on the square's tree cost 3.4M heartbeats.

**`E::pow`.** Self and exponent as arguments; the loop's head at pc 94 with the legacy measure; the inlined square (spread, then `reduce` with `|||` where the compiler knows bits are disjoint and masks by `0x5555…`) named at two stops by bit-level block lemmas (`EPowBlocks.lean`: `or_even`, `shl1_m5`, `spill_odd`, `eSquare_fst`, `eSquare_snd`), the product by `eMul_eq_halves'`.

## 8. Not done

- Nothing of wave F1's proofs: all seven functions are at `image` in `status.md`, open only `env.data` words and (for `dot`, `eq_eval`) T's `AbortsH` for `assert_failed`.
- Golf: `IndexMleBlocks.eSquare_fst_zero` is unused; `EPow.total`'s raise could go by splitting.
- Deduplication left to the lead: `ESliceH` against T's `Vec.lean`; the local helpers of section 5 proposed for `Shared/`.

## 9. Where to look hardest

- `ESliceH`'s readability disjunct (`ptr + 16 |xs| ≤ stackLimit ∨ sp ≤ ptr`) is what makes `ESliceH.load` read through a stack-only frame: check it matches what callers can show (capture: every one of about 11,000 multilinear calls did).
- `DotPost`/`EqEvalPost` and the stops: the only two-sided change from the legacy posts; `total` proves the abort branch's `Model.… = none` from the `bne` on the two lengths as words (both lengths below `2^60` by `EListAt`).
- `keepAbove` and `frameW_of` (`Shared/Lemmas/Exec.lean`): every loop's saved-word chain rests on them.
- `field_norm`'s `hi128_clmul_shr63` and `shr_shr_zero`: the only places the proof uses what the compiler knew (a product's high word's top bit is clear).
- The E::pow and index_mle bit lemmas (`EPowBlocks.lean`, `IndexMleBlocks.lean`), written by sub-agents and checked here only by the build and the axiom pins.

## 10. Amendment: the F1 review (`review-wf1.md`)

- **R1-1 (major), the lead's option (a).** `ESliceH`'s `ptr % 8 = 0` moved inside the nonempty disjunct: an empty slice asks nothing of its pointer, so an empty capacity-0 `Vec<E>` (pointer `8` or anything) meets it. `ESliceH.al` and `load` read alignment through `ESliceH.ne` (nonempty only); every proof rebuilt unchanged in substance (only the entries' hypothesis numbering moved). `field_f1.eslice` checks alignment only for a nonempty slice; `field.py`'s `place` now also gives empty slices unaligned and odd pointers. Re-runs: unit `dot`, `eq_eval`, `poly_eval`, `index_mle` (seed 9401, 2000 each, all ok); capture (seed 9403, 72 runs, all seven F1 contracts with `EMulC`): `2,792,326 calls checked, 0 failures`.
- **R1-8.** `ESliceH` restated over `GenF.Layouts` and T's `EAtH` (`EListAtH`, `Shared/Contracts/Multilinear.lean`). The bridge `ESliceH.of_eVecAtH` (`Shared/Lemmas/Slice.lean`, moved from `Multilinear/Slice.lean`): from `EVecAtH M a (es.map limbs) bs`, its blocks 8-aligned inside the heap, and the heap inside the input window, `ESliceH env sp (ptr word) (len word) es M` for any `sp`.
- **R1-2.** `field.py`'s mutation for `clmul` (the reference multiplies by `b` with its low bit flipped): 183 of 200 caught; mutation logs committed for `clmul`, `eq_eval`, `index_mle`, `epow` (`run_<fn>_mutate_9402.log`: 183, 64, 89, 138 of 200 caught).
- **R1-3.** `emul` in `field_f1.ALL` (capture's `EMulC`): 1,073 calls on the 72 runs, 0 failures (`run_capture_f1_9403.log`).
- **R1-4.** `PolyEvalC`'s five call sites (capture, seed 9403): `Transcript::sumcheck` `80013230` (4,962 calls), `ring_switch` `800174b0` (96), `verify_bus_balance` `80019d34` and `8001ae30` (178 each), `keccak::verify_layer` `80021990` (194); every one with `Pre` held, every slice nonempty.
- **R1-5.** Axiom pins added on the seven `total` theorems and on the shared helpers (`getMem_data`: none; `stackW_sub`, `ESliceH.load`: `propext`, `Quot.sound`; the others the usual three).
- **R1-6.** `status.md`: `clmul`, `E::mul`, `E::pow`, `poly_eval`, `index_mle` are `closed` (only `env.data` words open); `dot`, `eq_eval` stay `image` (T's `AbortsH` open).
- **R1-7.** The pure Model lemmas copied from `Proof.Field.U128`, `Reverse`, `ClmulLow`, `EPow` and `Proof.Multilinear.PolyEval` into `Shared/Lemmas/FieldModel.lean` (legacy files unchanged); no F1 module imports `Rv64mc.Proof.*` any more. What remains of the legacy tree in the cone is infrastructure: the executor (`TacticH.SymTH` imports `Tactic.Sym`) and `Core.Repr` (`Gen.Layouts`) through the reused `Spec` posts.
- **R1-9.** `frameW_of` deleted (`have f : FrameW _ _ _ := h`); `keepAbove` generalised as `keepAboveOut` (any `Out` below `sp` where `Pre` holds), `keepAbove` its `False` case; `eSquare_fst_zero` deleted.
- **R1-10.** `field_f1.elems` raises above `2^16` elements. Overlapping `dot`/`eq_eval` slices are now generated by `field.py` (198 of 2000 cases each, seed 9401, all ok): both slices are only read, so overlap is harmless and covered.
- Rebuild: `lake build` of every F1 module and `Shared/Lemmas/Slice`: `Build completed successfully`, no warning from these files.
