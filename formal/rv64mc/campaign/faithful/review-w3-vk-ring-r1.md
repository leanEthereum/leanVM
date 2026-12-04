# Review W3: `vkPLe : VkPLe'` and `ringPLe : RingPLe'`, round 1

Scope: HEAD `5ff1bffbef`, which adds two files: `Rv64mcFaithful/ProofF/Keccak/VerifyKeccak/Obligations/VkPLe.lean` (204 lines) and `Rv64mcFaithful/ProofF/Shared/Contracts/Obligations/RingPLe.lean` (105 lines). They are checked against E's `Walk/Budget.lean` (`vkAllow`, `ringAllow`, `VkPLe`, `RingPLe`) and `Walk/Stages.lean` (`BuiltFor`) at `8e2f74b4c3` (t14, branch `formal/rv64mc-faithful-we0`). t14's HEAD `a93027e978` changes no file in either module's import closure. The model is `Obligations/VsoPLe.lean` and `review-w3-vsople-r1.md`.

Verdict: **no blocking or medium findings.** Both obligations are E's exact propositions. Their hypotheses are jointly satisfiable, and the bounds are lemmas over variables. Both modules are light and nothing imports them. Five low findings follow.

## 1. Faithful copy

- `vkAllow'`, `ringAllow'`, both copies of `BuiltFor'`, `VkPLe'` and `RingPLe'` match E's definitions word for word apart from the primes. Only the docstrings differ.
- Elaborated check: I printed the five E definitions in t14 with `#print` under `pp.fullNames`, `pp.explicit`, `pp.universes` and `pp.funBinderTypes`, using E's built `Budget.olean`. I printed W's six definitions in t10 the same way, appended to copies of the two modules. Once the namespace prefixes and primes are stripped and whitespace is collapsed, a script finds all five pairs identical. The constants resolve to the same names in both trees: `Rv64mc.ProofF.Keccak.VerifyKeccak.vkP`, `Rv64mc.ProofF.Shared.ringSwitchP`, `Rv64mc.Model.keccakPhaseRust`, `Rv64mc.Model.buildLayoutRust`, `Rv64mc.Model.LayoutRust`, `Rv64mc.Model.TState`, `Rv64mc.Model.KeccakOpenings` and `LeanVM.Parameters.E`. `vkPLe` and `ringPLe` therefore typecheck as E's `VkPLe` and `RingPLe` by delta.
- The definitions are the same in both trees. The two modules' local import closure has 171 files. Between `8e2f74b4c3` and HEAD, `git diff` shows changes only to the two new files, and nothing outside `formal/rv64mc/` changed. Each closure file in t14's working tree is byte-identical to t10's. The generated `Rv64mc/GenF/` (gitignored, imported for `GenF.Layouts.E.byteSize` and the templates) is identical between the trees (`diff -rq`).

## 2. Not vacuous, not weakened

- `BuiltFor'` is satisfiable. A scratch `example : ∃ n l, BuiltFor' n l` closes with `n = 16`, `lm = 1#64` and six zero rows. `#eval` gives `keccak.logSteps = 9` there, because the `KECCAK` table's floor is 9. At `n = 2^34`, `lm = 30` and six rows of `2^30`, it gives `logSteps = 30` and `depth = 12`, so the bound 30 is reached.
- `RingPLe'`'s run hypothesis is satisfiable together with `BuiltFor'`. On that built layout, with `evs` six zero pairs (9 and 400 long) and `TState.new ⟨replicate 4000 0, []⟩ 0 0 false` (unchecked), `#eval` of `(keccakPhaseRust lay evs).run t` gives `some (ko, t')` with `ko.1.inputs.2.length = 64` after 1250 scalars. A checked witness would need a valid proof, which this check does not require.
- Both theorems are stated as the primed propositions themselves (`vkPLe : VkPLe'`, `ringPLe : RingPLe'`), not as variants. `ringPLe` ignores `BuiltFor'` (`intro _ ...`). That is allowed, because the conclusion holds for every layout, and the statement keeps E's hypothesis.
- The probe (`THEOREMS=1 goal-taut-probe.sh`) reports `goals: 1, ok: 4, tautologies: 0, inconclusive: 0` on each file. It probes the four public theorems of each module.

## 3. `waves.md` section 6

- The bounds are lemmas over variables. `vkP_le` is `vkP L ≤ 778000 + 528 L` for every `L`, and `ringSwitchP_le` is `ringSwitchP n ≤ 1504 + 16 n` for every `n`. Each is a sum of per-term bounds closed by `omega` over opaque atoms (`ekP 5`, `vlP L (L - 3)` and so on). No `decide` evaluates a budget sum.
- The only kernel evaluation is `nsP_le`'s `decide +kernel` (`collectP 64 ≤ 1984`, five `alignSize` terms). It is one callee's growth constant, the same kind `VsoPLe`'s `collectP_le` uses, which round 1 accepted. `norm_num at h4 h6 h7` only evaluates `16 * 2^k + 24` at k ≤ 6.
- Every term is bounded:
  - `vkP` has fifteen summands, with `vkOpenP` twice. `vkP_le` bounds each one: h1 to h14, with h9 used twice. `unfold vkP; omega` sees the whole sum.
  - `vlP` has eleven summands. `vlP_le` bounds each one: h1 to h11, with `nwP 0 1600` and `ltP` unfolded to their `alignSize`.
  - `vkOpenP` has four summands, and `vkOpenP_le` bounds all four.
  - `ringSwitchP` has four summands: three `alignSize` and one `allocP`. `ringSwitchP_le` bounds all four.
  - Every `allocP` and `alignSize` is charged `≤ x + 24`, which is true for llff's `alignUp (max x 16) 8`. The definitions belong to the frozen contracts, which this diff does not change, and every summand in them is `alignSize`-charged (`allocP` is `alignSize` or `0`).
- The constants are near tight. Summing the per-term bounds by hand gives `777864 + 528 L` once the `L - 3` truncations are dropped. `#eval` gives `vkP 30 = 712992` against the bound's 793840, and `ringSwitchP 64 = 2432` against 2528. The allowances (12,000,000 and `2^20`) leave wide margins.

## 4. The key facts

- **`builtFor_logSteps_le`.** It is sound and uses the build's real checks. `buildLayoutRust` has three facts the proof relies on:
  - it fails unless every row is at most `1 <<< 30`;
  - it sets `keccak := keccakShapeOf heights`, which is `heights.getD 5 0` (`Layout.buildLayoutRust_keccak`);
  - the heights are `max (log2Ceil rows) floor`, with floors at most 9, so each height is at most 30 (`Model.tableLogHeights_le`).

  The proof picks out the rows conjunct of `hc` by position (`⟨-, -, h3, -, -⟩`), which is fragile but checked.
- **`vkP_le` with no hypothesis is plausible.** Only `L`-linear allocations (the points' `concat`s and the layers' `equalities`) depend on `L`. Every `eq_kernel` in `vkP` has a fixed size:
  - `ekP 5`, `1` and `4` in `vkP`;
  - `ekP 1` and `6` in `vkOpenP`;
  - `ekP 6` and `5` in `vlP`;
  - the segments' kernel, on `npt - (L - 4)` coordinates, which is at most 1 for `npt = L - 3` at every `L`, including `L < 4` under truncation.

  This matches the Rust at `crates/verifier/src/keccak.rs`. `segment_bits = log2_ceil(24 / 12) = 1`, `LANE_BITS = 5`, `PACK_BITS = 4`, `slot_bits = log2_ceil(50) = 6`, `local[..6]` and `local[6..11]`, and `claim.point[pack_bits..]` has `(L - 4 + 1) - (L - 4) = 1` coordinate. The depth is always `keccakDepthRust = 12` (`keccakShapeOf`), so `12 * vlP` is the exact layer count.
- **No `Scaled` table.** In `crates/verifier/src/multilinear.rs`, `Scaler::new` builds a table only at `uses >= 256`. In `eq_kernel`, `uses = 2^k` for `k < n`, so a table needs `n ≥ 9`, matching `eqKernelP`'s `if 9 ≤ n`. In `multilinear_eval`, `uses = cur.len() / 2`, at most 8 for `mu`'s 16 entries, matching `multilinearEvalEP`'s `if 256 ≤ t / 2`. `ekP_le` (`n ≤ 8`) and `mleP_le` (`t ≤ 2^8`) discharge both `if`s with `omega`. The largest kernel actually used has 6 coordinates.
- **`verifyKeccak_slices` and `keccakPhase_slices`.** These are proved through `Model.Returns`, which is `∀ t a t', m.run t = some (a, t') → R a`. `Returns.bindAll` steps over every bind, `split` takes both arms of the `1 < segments` `if`s, and at `TM.nextScalars 64` the proof uses `Returns.nextScalars 64` (`xs.length = n`) and passes it through the remaining binds to the final `pure ⟨outputs, (_, slices)⟩`. No shape hypothesis is used, so the length is 64 at every shape. `ringPLe` instantiates `Returns` at E's run hypothesis.
- **`ringSwitchP_le`.** `16·16 + 16·64 + 16·8 + 16 n` plus four times 24 gives `1504 + 16 n`. The Rust `ring_switch` makes the same allocations: `samples(16)`, `Vec::with_capacity(64)`, `g.to_vec()` (8 elements) and `images` (`|s|` elements).

## 5. Hygiene

- The axiom pins pass for both `vkPLe` and `ringPLe`, with `[propext, Classical.choice, Quot.sound]`.
- There is no `sorry`, `axiom` (outside the pins), `native_decide`, `bv_decide`, `implemented_by`, em dash, en dash or `maxHeartbeats` option.
- No line in either file exceeds 118 characters, counted in characters.
- The synchronous compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`) succeeds with no warnings. Each module takes about 3 s wall with imports, at about 3.2 GB RSS.
- `#count_heartbeats` per declaration:
  - `verifyKeccak_slices` 10542, the heaviest;
  - `vkP_le` 2500;
  - `vlP_le` 1245;
  - `builtFor_logSteps_le` 744;
  - `scP_le` 740;
  - every other declaration is below 520.
- Nothing imports either module. VkPLe imports only `VerifyKeccak.Defs` and `Shared.Lemmas.LayoutBuild`. RingPLe imports only `Shared.Contracts.RingSwitch` and `Model.Walk`. The `Rv64mcFaithful.+` glob builds both. The probe needed oleans, so I ran `lake build` on the two modules (gitignored `.lake`). No source file was touched.
- The docstrings are accurate. They cite E's constants rather than its branch, which is the fix from round 1 of the VsoPLe review, and they say "a `BoolVerdict` and `CompleteVerdict` fact".

## Findings

1. **Low**, `RingPLe.lean` (the path itself, and the module name on line 2). `Shared/Contracts/` holds the frozen cross-track contracts (`Shared/Contracts/RingSwitch.lean` is T5's `RingSwitchC`), and an `Obligations/` directory there is the first obligation proof under `Shared`. The other three `Obligations/` directories sit next to the function that owes them: `Bus/`, `Whir/StackedOpening/` and `Keccak/VerifyKeccak/`. The substantive fact here is K's (`verify_keccak` returns 64 slices). The `ringSwitchP` bound is four `alignSize` lines. Fix: move the file to `Keccak/VerifyKeccak/Obligations/RingPLe.lean`, beside `VkPLe.lean`, or to `RingSwitch2/Obligations/RingPLe.lean` (T5's track directory) if T's ownership should win. The imports stay as they are. Do it before anything cites the module.

2. **Low**, `VkPLe.lean:44-47` and `RingPLe.lean:42-45`. `BuiltFor'` is defined twice, in two namespaces. This is harmless while both are scratch copies, because E's `BuiltFor` replaces both at the merge. Until then, a consumer that imports both modules sees two unrelated constants. Fix: if finding 1 moves `RingPLe.lean` next to `VkPLe.lean`, define `BuiltFor'` once (`RingPLe` importing `VkPLe`, or a shared `Obligations/Defs.lean` in that directory). Otherwise leave it until the merge deletes the primed copies.

3. **Low (dedup, defer to pass 2)**, `VkPLe.lean:55-59, 87-99` and `RingPLe.lean:76-80`. This diff brings the private helper copies to the following counts:
   - `allocP_le`: four, with a public one in `Multilinear/ExtendClaimsBudget.lean:32`;
   - `alignSize_le`: four, with a public one in `Whir/SubspaceRoots/Grow.lean:23`;
   - `collectCaps_sublist`: three, with a public one in `Whir/StackedOpening/PA2.lean:119`;
   - `getD_le` on `List Nat`: five, with a public one in `Layout/BuildLayout/LCW0.lean:219` and a private one in `Model/Layout.lean:1657`.

   Importing the public ones would pull in heavy modules, and each copy is two to five lines, so a shared helper is not needed now. Fix for dedup pass 2: add a small `Shared/Lemmas/Budget.lean` that imports only `Shared.Contracts.Runtime` and `Shared.Contracts.Transcript` and holds `alignSize_le`, `allocP_le`, `collectCaps_sublist`, `collectP_mono` and `getD_le`. Then delete the copies in the four obligation and budget modules. Do not add them to the frozen `Runtime.lean` or `Llff.lean`, which every module imports.

4. **Low**, `VkPLe.lean:74`. `obtain ⟨-, -, h3, -, -⟩ := hc` selects the rows check by its position in `buildLayoutRust`'s five-way `if`. A reordering of that `if` breaks the proof with an unrelated-looking type error. Fix, optional: take the conjunct by its type, for example `have h3 : rows.all (· ≤ 1#64 <<< 30) := hc.2.2.1`, so a change fails at a line that names it.

5. **Low (nit)**, `VkPLe.lean:13-14`. The header says "`eq_kernel` runs on at most six coordinates and builds no `Scaled` table", but `ekP_le` (line 105) is stated and used for up to eight coordinates. Both claims are true. A reader looking for the six-coordinate lemma will not find one. Fix: say "`eq_kernel` runs on at most six coordinates, below the nine from which it builds a `Scaled` table (`ekP_le`, for up to eight)".
