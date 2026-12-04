# Review W3: `vsoPLe : VsoPLe'`, round 1

Scope: HEAD `44e5616625`, `Rv64mcFaithful/ProofF/Whir/StackedOpening/Obligations/VsoPLe.lean` (one file, 391 lines), against E's `Rv64mcFaithful/ProofF/Walk/Budget.lean` at `8e2f74b4c3` (t14, branch `formal/rv64mc-faithful-we0`; t14's HEAD `a93027e978` has the same `Budget.lean`).

Verdict: **no blocking or medium findings.** The obligation is E's exact proposition, the hypotheses are satisfiable, the bound is a lemma over variables, and the module is light and off every other path. Five low findings follow.

## 1. Faithful copy

- `vsoAllow'`, `StackFits'` and `VsoPLe'` match E's `vsoAllow`, `StackFits` and `VsoPLe` word for word apart from the primes (only the docstrings differ).
- Elaborated check: `#print` of the three definitions under `pp.fullNames`, `pp.explicit` and `pp.universes`, in t14 against E's built `Budget.olean` and in t10 against W's file, gives the same terms once the namespace prefixes and primes are stripped. The only difference is a line wrap. `E` is `LeanVM.Parameters.E` and `Model` is `Rv64mc.Model` in both, and `vsoP` is `Rv64mc.ProofF.Whir.StackedOpening.vsoP` in both.
- `vsoP` is the same definition in both trees, including everything it unfolds to. Of the 150 local modules in `StackedOpening/Contract`'s import closure, none differs between `8e2f74b4c3` and HEAD. Nothing outside `formal/rv64mc/` differs either. The ten defining files (`Contract`, `Callees`, `Shared/Contracts/{Runtime,Sumcheck,Merkle,Transcript,Multilinear,Field,Whir}`, `Heap/Llff`) are byte-identical.
- The statement is not vacuous. A scratch `example` gives a witness: `logN = 16`, `rate = 1` and `cs = [(.eq (replicate 16 0), 0)]` satisfy every hypothesis, with `cs ≠ []`. `vsoP 16 1 [] > 0`, and `#eval` gives positive values at `(16,1)`, `(30,1)` and `(30,4)`.
- `vsoPLe` is stated as `VsoPLe'` itself, not as a weakened variant. Because the elaborated terms are identical, `vsoPLe` typechecks as E's `VsoPLe` by delta, and `walkP_le`'s `hvso` can take it directly.

## 2. `waves.md` section 6

- The bound is a lemma over variables. Each level (`nonFinalP_le`, `finalP_le`), the head and the closure are bounded by linear expressions in `q` and the claim count. `levelsP_le` is an induction over the ladder, and the final `omega` combines these symbolic bounds. No `decide` evaluates a budget sum.
- `decide +kernel` at line 79 (`collectP 64 ≤ 1984`) and line 83 (`growGluedP 10 ≤ 2240`) evaluate one callee's growth constant: five and three `alignSize` terms, both tight. These are the kind E itself uses (`collectP_eight : collectP 8 ≤ smallAllow := by decide`), not a closed budget sum.
- `cfgOk_window` (line 301) checks only the ladder's shape over the 15 × 4 window: list lengths, folds ≤ 6, queries ≤ 230 and the fold sum within `[logN - 5, logN]`. No cost term enters it. The window covers `16 ≤ logN ≤ 30` and `1 ≤ rate ≤ 4` exactly.
- Kernel cost is negligible. Under the profiler, every type-checking step is at most 76 ms, and the synchronous compile of the whole module takes under 5 s wall, imports included.
- `alignSize` charging: the proof cannot change what `vsoP` charges, and every `allocP`, `alignSize`, `powersP`, `eqAboveP` and `multilinearEvalEP` in `vsoP` is bounded through `allocP_le` or `alignSize_le` (`≤ x + 24`, true for llff's `alignUp (max x 16) 8`). `key` (line 377) equates `vsoP` with its unfolded sum by `simp only [vsoP, hc]`, and `levelsP_le` and `finalP_le` unfold `levelsP` and `finalP` completely, so no term is omitted. `vsoP`'s raw constants (`256` for `configP`, `48 μ + 128` for `rootsP`) belong to W1's frozen contract in `Contract.lean` and `Callees.lean`, not to this diff.

## 3. Per-term bounds

- Every per-term hypothesis follows from `cfg_facts` and the statement's hypotheses, and Lean checks each instantiation:
  - `fold ≤ 6` comes from `hf` through `List.of_mem_zip`.
  - `μ ≤ 30` comes from `logN ≤ 30`.
  - At the final level, `μ ≤ 5` comes from `logN ≤ folds.sum + 5` with `a + f = folds.sum`.
  - `a + μ ≤ 30` comes from `folds.sum ≤ logN ≤ 30`.
  - `q ≤ 230` comes from `getD_le`.
  - `prev.length ≤ 5` follows from `prev.length + ps.length ≤ 6`, which the induction preserves.
  - Every `prev` entry is `(μ ≤ 30, q ≤ 230)` by the inductive step.
  - `2 (len - 1) ≤ 10` and `folds.sum ≤ 64` follow from `len ≤ 6` and `sum ≤ 30`.
- `rootsLen_le` (`≤ μ + 1`) is proved by induction over `Model.subspaceRootsLoop`, and the `none` case gives 0.
- `novelGrowP_le` carries the invariant `cap ≤ max 4 (2 len)`, and its geometric telescoping `80 count - 40 len + 112 |what|` is sound under Nat subtraction, because `len < count` in every charged pass.
- The private `collectCaps_sublist`, `collectP_mono` and `growGluedP_mono` are character-for-character restatements of `StackedOpening/PA2.lean` lines 119 to 131 (statement and proof), minus PA2's docstring.
- The probe (`THEOREMS=1 goal-taut-probe.sh`) reports `goals: 1, ok: 12, tautologies: 0, inconclusive: 0`.

## 4. Hygiene

- The axiom pin `#guard_msgs` passes with `[propext, Classical.choice, Quot.sound]`.
- There is no `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, em dash, en dash or `maxHeartbeats` option.
- The longest line is 119 characters.
- The synchronous compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`) succeeds with no warnings.
- `#count_heartbeats` per declaration: `novelGrowP_le` 6517, `finalP_le` 5178, `levelsP_le` 3835, `vsoPLe` 2268, `nonFinalP_le` 1592, `cfg_facts` 1489, `cfgOk_window` 959. Everything else is below 900.
- Nothing imports `Obligations.VsoPLe`. The module imports only `StackedOpening.Contract`, and the `Rv64mcFaithful.+` glob builds it.

## Findings

1. **Low**, `VsoPLe.lean:8-9`, `:38`, `:42`, `:48-49`: the docstrings point to E's branch (`formal/rv64mc-faithful-we0`, "on track E's branch"). That pointer goes stale when the tracks merge, and it is history in reference text. Fix: at the merge, delete `vsoAllow'`, `StackFits'` and `VsoPLe'`, and state `theorem vsoPLe : Rv64mc.ProofF.Walk.VsoPLe` (the terms are identical, so the proof is unchanged). Until then, cite the constant `Rv64mc.ProofF.Walk.VsoPLe` rather than the branch.
2. **Low**, `VsoPLe.lean:5-6`: "A `BoolVerdict` fact only". E's `walkP_le`, which consumes `VsoPLe`, is a `BoolVerdict` and `CompleteVerdict` fact (`Budget.lean` header). Fix: say "a `BoolVerdict` and `CompleteVerdict` fact, off the `Ok` and safety path". Apply the same fix to the commit message's "BoolVerdict-only" at the merge squash.
3. **Low**, `VsoPLe.lean:63-75`: the private copies of PA2's `collectCaps_sublist`, `collectP_mono` and `growGluedP_mono` duplicate PA2. This keeps the module off PA2's heavy import (`StackedOpening.Lemmas`), which is a reasonable trade. Fix, optional: move the three lemmas into `StackedOpening/Contract.lean`, next to `growGluedP`, or into a small module both files import, and delete both copies.
4. **Low**, `VsoPLe.lean:291-301`: `cfgOk`/`cfgOk_window` re-evaluates `deriveConfigRust` on the window, which `DeriveConfig/Table.lean`'s `configOk_all` already evaluates to closed forms (`foldsL n = 6 :: replicate (n-1) 4`, `n = (logN - 12)/4 + 2`). The uncommitted `Obligations/NotVsoFail.lean` repeats the same pattern with another private `cfgOk_window`. The kernel cost is small, so this finding is about duplication only. Fix, optional: derive the fold facts symbolically from `configOk_all`, which keeps the kernel check only for `q ≤ 230` over `whirQueriesRust`, or share one `cfgOk` lemma between the two obligation modules.
5. **Low (nit)**, `VsoPLe.lean:322-323`: `levelsP_le`'s docstring says "per level" and "for the final one", but the bound charges `ps.length` non-final levels plus one final level, so the final level is counted twice. This is sound slack, but the docstring reads as exact. Fix: say "`ps.length` times a non-final level's bound plus the final level's".
