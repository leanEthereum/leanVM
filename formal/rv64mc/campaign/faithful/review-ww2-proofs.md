# Review: track W's `verify_stacked_opening` proofs (after the round-7 freeze)

Scope: `Rv64mcFaithful/ProofF/Whir/StackedOpening/` at f489735eb9 (dcbd5e6a6e plus 429bab13f0, 3a64c428af, 97098cc89a, f489735eb9), against the freeze at eab99291f2 and twin follow-up fddd32d2d6, and `ww2-freeze-defence.md` sections 13 to 18.

## Verdict

**Merge after one fix** (B1). Once B1 is fixed, merge with the four callee hypotheses (`ReadOodC`, `NovelEvalC`, `Closure1C`, `GluedEvalC`). The statement, the assembly, `epi`, the loops, the axioms and the env data all hold. The rest are non-blocking.

## Blocking

**B1. `PA18.lean`'s `a18_body` (line 850) uses more than 200000 heartbeats and has no raise.** `PA18.lean` has no `maxHeartbeats` option at all. Compiled with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`, it fails with a deterministic timeout at lines 858 (`whnf`) and 1031 (tactic execution), both inside `a18_body`. `#count_heartbeats` puts it a little over the limit. This is the class that built only in async mode in F4. `lake build` passes today because async elaboration does not enforce the limit the same way. Fix: add `set_option maxHeartbeats <about 1.5x> in` with a reason comment and no number, or split the declaration. With a raise in place, the rest of `PA18.lean` compiles synchronously.

## Checks that pass

1. **Statement drift: none.** `git diff eab99291f2 f489735eb9` is empty for `Contract.lean`, `Cuts.lean` and `Parts.lean`. `Whir/Callees.lean`, which defines `NovelEvalC`, `GluedEvalC` and `Closure1C`, is unchanged too, and so is `ReadOodC` in `Shared/Contracts/Whir.lean`. Three shared contracts changed in merges since the freeze: `SumcheckC` now pins the point's capacity, `ConcatSliceEC`/`ConcatVecEC` pin the result's capacity, and `MultilinearEvalEPost` gains `ErrWordOk`. All three only strengthen posts, and each comes from its image theorem. `total` takes exactly `A1Goal` to `A19Goal`, `A21Goal`, `A22Goal`, the 36 `Fx` facts field for field, and `0x380 + n ≤ need`. `total_image` passes `a1_proof` to `a22_proof`, with no extra arguments. The tautology probe (`goal-taut-probe.sh Parts.lean`) reports 22 goals, 22 ok, 0 tautologies.
2. **`total_image`'s hypotheses.**
   - Callee hypotheses: only the four allowed contracts, each at its generated need: `ReadOod` 1024, `NovelEval` 672, `Closure1` 656, `Evaluate` 1136. Each is lowered to `n = 1536` by `HoldsTH.mono_need (hn : need ≤ need')`. That direction is sound: a contract proved with less stack holds with more.
   - The frame need: `2432 = 0x380 + 1536`.
   - Every other callee comes from its `*_image` theorem, `MerkleC` and `SumcheckC` included.
   - Env data against `out/genF.elf`, in `.rodata` at file offset `0x2e000`:
     - `0xa0000348 = 0x8888888888888888`, `0xa00003d0 = 0x0218a392cd3d5dbf`, `0xa0000388 = 0x0555555555555555`.
     - The 9 words of `SampleQueries.tabW` at `0xa0000640` and of `Merkle.tabW` at `0xa0000600` match the ELF word for word.
     - None of the 63 `.rela.rodata` entries falls in these ranges.
     - `hDA` (`0xa0002008`) is `.sdata`'s start, through `wf.d_ALLOCATOR`.
   - `DeriveConfig.data` and `KeccakFData` are passed through to their own image theorems unchanged.
3. **`epi`.** It destructures `XAt` = `Dr X [] … (r .x9)`, runs the epilogue to the return with `rv_symT`, and rebuilds `AbiRegs` and `HeapPost`: `diff_nil` with `rem = []` gives `live' = X.live`, under `PostRel.refl`. `VsoPost` is split by `vsoRun`:
   - On `some`, `ResOk` gives `Ok` and `Tr`. The `≠ Ok` case is refuted by `ResErr` against `some`.
   - On `none`, `Ok` is refuted by `ResOk`, and `ResNoFail` gives `¬ vsoFail`.
   - `x10` is read as `r .x9` after the epilogue. This matches section 18.
4. **The loops.** Each is a strong induction on a `Nat` measure, so the kernel checks the decrease (`ih _ (by omega)`). Each loop's bound comes from its source cut's conjunct (`h.2.2.1`, `h.2.1`, `h.1`, `h.1.1.2.2.2`):
   - checks: `|F.queries| - k`;
   - queries: `|R.queries| - k`;
   - rounds: `foldOf cfg ℓ - j`;
   - levels: `|folds| - ℓ`.

   Every step goes from one goal to the next, with the cut predicates and pcs as section 18 states.
5. **Axioms.** A metaprogram over every theorem in the 53 `StackedOpening` modules at f489735eb9 checked 7734 theorems: 0 have an axiom outside `[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide`, `admit`, `unsafe`, `axiom` or `implemented_by`. The `#guard_msgs` pins on `total` and `total_image` pass. The image module builds rc 0 through lean-slot.
6. **Heartbeats.** Every module compiled with `Elab.async=false`, and every existing raise was measured with `#count_heartbeats`. All are about 1.5x, except:
   - `PA3.lean:692` (`next_scalars`' run) is raised to 1000000 against about 886k measured, about 1.13x. Under 1M, but with little margin. Consider splitting it.
   - `PA1.lean:2047` is raised to 260000 but measures under 200000, so the raise is not needed.
   - The only unraised declaration over 200k is B1.
7. **Hygiene.** No em or en dashes. No line over 120 characters (counted in codepoints). Every StackedOpening module is reachable from `Image.lean`. f489735eb9's dedup is correct: `FailNone` now uses `nextScalarFail_none`, `nextScalarsFail_none`, `grindFail_none` and `sumcheckFail_none`, and `Chain` uses `Shared.le_alignSize`.
8. **Budget.** Section 13's rows agree with the code at four sites:
   - A2, 156: `a2_budget`, `a2_stop` (`prefixP + grownP + allocP (32 f) ≤ vsoP`);
   - A5, `alphas`' grow: `a5_room` (`roundP (j+1) + grownP (|al|+1) ng` via `caps_grow`, `a3_budget`);
   - A9, per query: `a9_room` (`readsP + (k+1) queryNFP ≤ readsP + q queryNFP`, `k < q`);
   - A12, `glued`'s grow: `a12_room` (`prefixP + levelP + grownP |al| (2ℓ+2)` via `growGluedP_grow`).

   A16's `a16_room` charges through `d16 ≤ c15P` and `a17_budget`, which is the row's `freadsP + q queryFP ≤ V` in another form.

## Non-blocking

- **N1. Drift: `A19MleGoal` and `a19Mle_proof` are dead.** Section 18 and `StackedOpening.lean`'s header say that `A19Goal`'s proof consumes `A19MleGoal`. It does not: `PA19b.lean`'s `a19_run` runs labels 1929 to 1937 itself, using `Fx.hMle`. `a19Mle_proof` (`PA19.lean`) is used by nothing. Either use it in `a19_proof`, or delete it and correct the two texts. `Parts.lean` is frozen, so `A19MleGoal` may stay there as an unused definition.
- **N2. Dead declarations** (a metaprogram over the image's constants; nothing refers to them): `A1.pro_slot` and `A1.inw_sub` (`PA1.lean`), `A15.b15_perm` and the defs `A15.N1699` and `A15.N1714` (`PA15I.lean`, also listed in its header), `q8Slots` (`PA8c.lean`). `forM_cons'` (`PA16b.lean:281`) appears in four `simp only` lists but in no proof term, so it is an unused simp argument.
- **N3. Measurements in comments:** `PA17a.lean:128` ("fails at 400000, passes at 550000"), `PA16b.lean:93` ("fails at 450000, passes at 700000") and `PA8a.lean:708` ("measured 300k"). Keep the reason and drop the numbers.
- **N4. A local duplicate of a Shared lemma:** `PA13.lean:282` `pvec_buf` restates `Shared/Lemmas/BufAt.lean`'s `pvec_buf`, with the pointer existential inlined. `PA1`'s `run_none`, `sample_run`, `shl4` and `x15_eq` share names with Shared lemmas but state different, `Ctx`-specific facts. That is fine.
- **N5. Defence gap:** no section covers `Image.lean` (f58cd70b70, dcbd5e6a6e): the four hypotheses, `mono_need`, `n = 1536` and the env facts. One paragraph in section 18 would do.
