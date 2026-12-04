# Review: `EvaluateC` at the image and the `bc.len` bound (`b801333d08`, docs `1c3336fb19`)

Worktree `/home/devops/leanEthereum/leanVM-t12`, branch `formal/rv64mc-faithful-wb2`, read at head `a306d70c34`. Nothing edited, nothing built: every Evaluate olean and `Bus/Obligations/NewLen.olean` is newer than its source, so the axiom guards (which are `#guard_msgs` in those modules) passed in B's own build.

## Verdict: accept

No BLOCKER, no MAJOR. Three MINORs, none needing a recheck.

## 1. The statement change (`bc.len < 2 ^ 64` in `EvaluatePre` and `VerifyBusBalancePre`)

- **A correct strengthening, not a hole.** `Model.newRust` is the only constructor of a bytecode on the run: `some ⟨words.length, ...⟩` under `validEncodingRust`, which asks `words.length == n <<< 4` and `n ≤ 2^30`. `newRust_len_lt` (`Bus/Obligations/NewLen.lean`) derives the bound from exactly that, with the standard three axioms. `Bytecode::new`'s post (`BytecodeNew/Cut.lean:382`) puts `newRust ws`'s value at the result, so the caller holds `newRust words = some bc` wherever it holds `BytecodeAtH`. `VbbNoFailObligation` and the `¬ EvaluateFail` obligation (`Bus/Obligations/Defs.lean:48`, `:85`) already take the same `newRust words = some bc`, so the new conjunct asks nothing the callers' other obligations do not. `verify_bus_balance` passes its `bc` through to `evaluate` unchanged, so its `Pre` conjunct discharges `EvalCall.pre`'s.
- **The old statement was false.** The size check reads the header word (labels 15 and 19 of the template: `n < 64`, then the word against `1 << (n & 63)`). At `⟨2^64 + 1, [], []⟩` and the empty point the word is `1`, the code takes `Ok`, and `evaluateRust` is `none`. `evaluate_len_cex` proves the four statement-level facts; that the code takes the `Ok` arm is its hypothesis `hok`, argued from the template, not executed. I read the template and agree. The defence says this plainly ("a statement-level check, not a machine run").
- **Twins.** Both new fields (`bus_b2.py` `'bytecode len'`, `bus_b2_cuts.py` `bytecode_len`) compare a 64-bit header word with `2^64` and cannot fail. Acceptable: the conjunct separates Model values that no machine state distinguishes, so no capture or mutation can exercise it, and the Lean lemma is the check. The defence states the vacuity.

## 2. `Bytecode.Evaluate.total_image`

- Hypotheses: `env.alloc = AllocEnv.image`; the class-mask word `(0xa0000348, 0x8888888888888888) ∈ env.data` (the same hypothesis every `clmul` client's `total_image` takes: `PolyEval`, `IndexMle`, `Selectors`, `RingSwitch2`); `EqKernelC` at `GenF.Idx.Verifier.Multilinear.EqKernel` and need 752, which is `GenF.Needs.Verifier.Multilinear.EqKernel`; `GenF.Needs.Verifier.Bytecode.Bytecode.Evaluate` (1216 = `0x1d0` + 752) `≤ need`. None is over-strong: `EqKernelC` is the frozen shared contract (`Shared/Contracts/Multilinear.lean:232`) at its generated need, the form `Keccak/VerifyLayerImage.lean` also assumes. The other callees are closed at the image (`Clmul.total_image`, `Deallocate.total_image` at 80, `panicBoundsCheck_image`).
- Axiom guards on `total` and `total_image`: `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` in `Bytecode/Evaluate.lean`, `Bytecode/Evaluate/*.lean` or `NewLen.lean`.
- Heartbeats: two raises only, each per declaration with a reason and no number in the comment. `Prod` 425000 against 283180 measured and `Outer` 420000 against 277612 are both 1.5 times the use, under 1M, as WFcommon section 6 asks.

## 3. `Fail` and the `Err` arm

- `EvaluateFail` is `SizeOk ∧ ∃` a position `≥ 2^lowLog n` in a member of the first `2^(n - lowLog n)` blocks: the bounds panic of `low_weights[i]` over the zipped blocks. It is not the Model's `none` (the Model reads with `getD` and returns `some` there), and `EvaluatePost` carries `¬ EvaluateFail`. The proof reaches the fail arm only through `AbortsH` at `panic_bounds_check` (`Member.lean:75`, stop `.inr`), with `hF` turning the failing position into `EvaluateFail`; the empty-zip and good paths prove `¬ EvaluateFail` (`Model.lean:135`).
- `Err` arm: `Model.evaluateRust bc pt = none → ErrWordOk m' (x10 + ResultE.Err.f0)`, proved in `Entry.lean:715` from the stored constant `MultilinearSize`. Matches the policy accepted at `4a03285028`.

## Findings

- MINOR 1 (owed, crossing to the track that proves `walk`): no caller of `VerifyBusBalanceC` is proved in this tree, so "true at every caller up to main" rests on `newRust_len_lt` plus `Bytecode::new`'s post, not on a closed caller. `walk`'s proof must discharge the conjunct with that lemma; list it with the walk-side obligations.
- MINOR 2: `evaluate_len_cex` is conditional on `hok`. Fine as the unit check, but the status line should not call it a machine counterexample (the defence does not; keep it so in `status.md`).
- MINOR 3: `total_image`'s `hEK` leaves `EvaluateC` conditional on F4. The status entry should say "closed given `EqKernelC`", and the hypothesis should be dropped in the same commit that lands F4's `total_image`.
