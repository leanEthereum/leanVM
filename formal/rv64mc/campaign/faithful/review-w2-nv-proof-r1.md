# Review: `novel_eval`'s proofs (track W), round 1

Scope: commits 4eefeb1b8b (NovelEval's parts, `total`, `total_image`) and ba18d820a1 (VSO's `Image.lean` takes `NovelEval.total_image` in place of `hNv`), on 80bc9e8c24. The committed files match the working tree I compiled.

## Verdict

No blocking finding. The proofs are sound and the frozen surface is untouched. One medium finding: P2's heartbeat raise is undersized, and the measured figure contradicts the worker's report. The rest are low: dead code, duplicates within NovelEval/, naming, and docstrings.

## Checks run

1. **Frozen statements.** `git diff 80bc9e8c24..ba18d820a1` touches neither `NovelEval/Cuts.lean`, `NovelEval/Parts.lean` nor `Whir/Callees.lean`. `total_image` takes only `hae`, `hdat` and `hn : 0x1c0 + 224 ≤ need`. `0x1c0 + 224 = 672 = GenF.Needs.Verifier.Whir.NovelEval`, and `224` is `DoReserveAndHandleGlobal`'s need, the largest callee need (`Deallocate` 80, `Clmul` 160, `Memcpy` 16, the rest 0). VSO's `total_image` drops `hNv` and passes its existing `hd`, so nothing is newly assumed.
   - The loops are `Nat.strong_induction_on`, which the kernel checks. The measures are `X.count - j`, `2 ^ k - t` and `X.what.length - k`. Their decrease comes from the cuts' index conjuncts: `N6At`'s `i < X.count` (`h6.2.1`), `N2At`'s `t < 2 ^ k` (`h2.2.2.1`) and `LF`'s `k < X.what.length` (`h1.1.2.2.2.2.2.1`).
2. **Synchronous compile.** Each file was compiled once with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false` under `lean-slot.sh`. All 14 NovelEval files and `StackedOpening/Image.lean` pass with rc 0. `lake build --no-build` of VSO's Image reports every target up to date.
3. **Heartbeats.** Every declaration was measured with `#count_heartbeats in` on scratch copies. Only `p2_proof` is over 200000 (finding M1). The next highest are `p4_proof` 137105, `P1.s1` 134227, `p8_proof` 97090 and `P1.sv_stk` 89967. None lies between 140000 and 200000.
4. **Bans.** None of `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or `admit` appears, and there is no em or en dash. No line is over 120 characters. Every `pN_proof` and `total_image` carries a `#guard_msgs` axiom pin of `[propext, Classical.choice, Quot.sound]`.
5. **Tautology probe.** `goal-taut-probe.sh --selftest` passes all 8 controls. On `NovelEval/Parts.lean`: 8 goals, 8 ok, 0 tautologies, 0 inconclusive.

## Findings

### M1 (medium): P2's raise is about 1.38x the measured value, not 1.5x, and the worker's threshold is wrong

`NovelEval/P2.lean:86`, `set_option maxHeartbeats 750000 in`.

`#count_heartbeats in` measures `p2_proof` at 544030. On scratch copies under `-DElab.async=false`, the proof fails at 500000 as well as at 450000: a `whnf` timeout at line 88, through the PS block's `simp` at line 254. So the worker's "passes at 500000" does not reproduce. 750000 / 544030 is about 1.38.

Fix, preferred: make the proof cheaper instead of raising the limit. The cost is in the `case PS` `all_goals simp (disch := omega) only [sm_off, hAk, hm1s, …]` at lines 252 to 255, which runs over 13 slot goals, each through about 9 stores. State the final memory's slot reads once as a lemma, the way P5Lemmas' `Keeps` and `ps_keep` or `lf_keep2` do, then close each slot with one rewrite. Otherwise, raise to about 800000 (1.5 × 544030 is about 816000) and keep the comment's reason.

### L1 (low): dead declaration `hp_keep`

`NovelEval/Lemmas.lean:165`. It has no use in NovelEval/ or VSO. Fix: delete it and remove it from the header's Main results (line 12).

### L2 (low): `disj_symm` duplicates `Rv64mc.Heap.Disj.symm`

`NovelEval/Store.lean:164`. `Disj.symm` (`Rv64mc/Heap/Canon.lean:64`) has the same statement and is already in scope (`open Rv64mc.Heap`). Fix: delete `disj_symm` and use `.symm` or `Disj.symm` at its uses (`Store.lean:171`, `P4.lean:258`).

### L3 (low): duplicates within NovelEval/

- `kbuf_setMem` (`Lemmas.lean:210`) is `kbuf_out` (`Store.lean:230`) with its right disjunct. Fix: move `kbuf_out` to Lemmas and replace `kbuf_setMem h ha` with `kbuf_out h (.inr ha)` (in `P1.lean:387` and `P6.lean:48`), or define one through the other.
- `at_toNat` (`Lemmas.lean:65`) is `fr_toNat` (line 60), since `X.at_ o` unfolds to `X.sp + BitVec.ofNat 64 o`. Fix: keep one.
- `basW_length` and `dblW_length` (`P5Lemmas.lean:97`, `:100`) restate what `by simp only [dblW, List.length_map, basK_length]` (or its `basW` form) proves inline in `Store.lean:288`, `:298`, `P4.lean:181`, `:268` and `P7.lean:266`. Fix: move the two lemmas to `Lemmas.lean` and use them.
- Each part repeats the same setup of about 12 lines: `hp`, `hL`, `hx2`, `hwin`, `hwin2`, `htop`, `hroom`, `hal`, `hsl` and `hwf` with `unfold WinFacts`. It appears in `P1.lean` s1 to s4 and in P2 to P8, eleven copies. Each part also projects `hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1` / `.2` (15 deep) for the static data and the code. Fix: one `Hyp` facts lemma in `Lemmas.lean` that returns `htop ∧ hsl ∧ hwin2 ∧ …`, plus `Fr.static` and `Fr.code` projections. This is optional, but it shortens every part and makes the parts robust to a change in `Fr`'s arity.

### L4 (low): `stk_at` names two different lemmas

`P1.lean:107` (`P1.stk_at`: a slot is in `Stk X`) and `P7.lean:145` (`stk_at`: a slot is outside a `clmul`'s `StackW`). Both are visible in `NovelEvalImage.lean`, and inside `open P1 in`. Fix: rename P7's to `not_stackW_at`.

### L5 (low): names that do not match what the declarations do

- `P5.lean:29`: `p5_copy` proves labels 403 to 422, the free that follows the copy. `P5.lean:139`: `p5_tail` proves the copy (`memcpy`, labels 394 to 402). Fix: rename them `p5_free` and `p5_copy`, and update the header (line 12).
- `P1.lean:183` and `:191`: `m43` and `C43` describe label 42 (pc 84). Their neighbours use either the label (`R21`) or the pc (`K58`), and 43 is neither. Fix: rename them `m42` and `C42`, and update the header (line 12).

### L6 (low): inaccurate or incomplete docstrings

- `Lemmas.lean:6` names `pow_lt`, which does not exist. Its Main results (lines 10 to 12) list `hp_keep` (dead, L1) but leave out most of the file's lemmas: `add_toNat`, `kb8`, `eb16`, `at_toNat`, `ofNat_ne`, `sm_off`, `wr_at`, `fr_setMem`, `ar_setMem`, `kbuf_setMem`, `block_heap`, `bas_heap`, `Hp.own`, `not_step_at`, `callee_at`, `step_wr`, `allocAt_perm`, `shl3`, `dotK_zero`, and the macro `fr_side`. Fix: drop `pow_lt` and list what the parts use.
- `Slots.lean:10` and `:14` leave out `tw_range`, `tw_wr`, `tw_low` and the macro `tw_frame`. `Store.lean:151` and `:152` leave out `kbuf_out`. `P5Lemmas.lean:9` and `:13` leave out `Keeps`, `Cp` and most results (`kbuf_copy`, `mid_geo`, `cp_post`, `fin_post`, `mid_keep`, `mid_grow`, `grow_room`). Fix: list at least the lemmas other files use.
- `P5Lemmas.lean:363`: "(label 393 to 394)" should read "(labels 393 to 394)".

### L7 (low): costly small proofs

- `P1.sv_stk` (`P1.lean:111`) takes about 90000 heartbeats for 13 `FrameW.setMem` steps, through `repeat (first …)` with `omega`. Fix: build the 13 steps explicitly, as `c43_of` does at lines 258 and 259, or prove the `o < 0x1c0` side goals with `by decide`.
- `p4_proof` (137105) and `P1.s1` (134227) are within budget but use about 68% of the default. No change is needed; note the small margin if the executor changes.

## Deferred (dedup pass 2, moves to Shared)

These are not recommended now: `add_toNat`, `ofNat_ne`, `shl3`, `Stash` and `allocAt_perm` (equivalents exist in `StackedOpening`, `Closure1`, `RingWeight` and others); `cls_0` to `cls_3`, `clmulLow_cls` and `baseMul_code` (shared with GluedEval's vocabulary); and `kb8` and `eb16`.

## Comments

There is no measurement and no history in any comment. P2's raise comment gives a reason and no number. The other docstrings match their declarations, apart from L5 and L6.
