# Review W3: `vbbPLe : VbbPLe'` and `tsPLe : TsPLe'`, round 1

Scope: commit `67143a5639`, which adds three files: `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/Obligations/Built.lean` (184 lines), `.../VerifyBusBalance/Obligations/VbbPLe.lean` (469) and `.../TableSumcheck/Obligations/TsPLe.lean` (181). They are checked against E's `Walk/Budget.lean` (`vbbAllow`, `tsAllow`, `VbbPLe`, `TsPLe`) and `Walk/Stages.lean` (`BuiltFor`) in t14 (branch `formal/rv64mc-faithful-we0`, HEAD `e50c32ead9`). Neither file changed between `8e2f74b4c3` and that HEAD, and t14's oleans for both are newer than their sources. The models are `VsoPLe.lean`, `VkPLe.lean`, `RingPLe.lean`, `review-w3-vsople-r1.md` and `review-w3-vk-ring-r1.md`.

Verdict: **no blocking or medium findings.** Both theorems are proved over E's exact propositions, which are not vacuous. The bounds are lemmas over variables, the kernel decisions are shape counts on `tables()`, and the import closure contains no completeness module. Six low findings follow.

## 1. Faithful copy

- Source text: `vbbAllow'`, `tsAllow'`, `BuiltFor'`, `VbbPLe'` and `TsPLe'` match E's definitions word for word apart from the primes. Only the docstrings differ.
- Elaborated check: in t14 I printed E's five definitions with `#print`, together with `vbbP`, `tableSumcheckP`, `Model.verifyBusBalanceRust`, `Model.buildLayoutRust` and `Model.newRust`. The options were `pp.fullNames`, `pp.explicit`, `pp.universes`, `pp.funBinderTypes`, `pp.proofs` and `pp.deepTerms`, and the build was E's own `Budget.olean`. In t10 I printed W's five primed definitions and the same five model definitions in the same way. I then stripped the namespace prefixes and primes and collapsed whitespace. The two outputs (about 66 KB each) are byte-identical, so `vbbPLe` and `tsPLe` typecheck as E's `VbbPLe` and `TsPLe` by delta.
- Same definitions in both trees: the three modules' local import closure has 158 files. Apart from the three new files, every one is byte-identical between t10 and t14. `Rv64mc/GenF/` (`diff -rq`) and `formal/Statement` are also identical.

## 2. Not vacuous, not weakened

- `VbbPLe'`'s hypotheses are jointly satisfiable. In a scratch file, an `example` proves `∃ words bc l, words.length < 2^24 ∧ newRust words = some bc ∧ BuiltFor' bc.len l`. It uses 16 words, all zero except `words[3] = 1` (one instruction with opcode bit 0), `lm = 1#64` and six zero rows.
- `TsPLe'`'s run hypothesis is satisfiable together with `BuiltFor'`. On that layout, with an unchecked `TState.new ⟨replicate 20000 0, []⟩ 0 0 false`, `#eval` of `(verifyBusBalanceRust l bc).run t` gives `some`, with forms `[3,3,3,3,3,3]` and `tableSumcheckP = 7528`. At the worst shape (`2^23` words, `lm = 30`, six rows of `2^30`) it gives `11440`, against the lemma's 31,000.
- `vbbP` is 246,584 at the small witness and 589,400 at the worst shape (push depth 36, heights all 30, `logBytecode = 19`), against the lemma's 8,300,000. Both theorems are stated as the primed propositions themselves. `tsPLe` uses both hypotheses (`builtFor_heights_le hb`, `vbb_forms ... hrun`), and `vbbP_le` holds for every `n`, which is stronger than E's `bc.len`.
- Probe (`THEOREMS=1 goal-taut-probe.sh`):
  - `Built.lean`: ok 11, tautologies 0;
  - `VbbPLe.lean`: ok 23, tautologies 0;
  - `TsPLe.lean`: ok 4, tautologies 0;
  - no file is inconclusive.

## 3. `waves.md` section 6

- **Lemmas over variables.** `layerP_le` (`56 p + 1120`), `gkrP_le` (`L (56 (p + L) + 1120)`), `eqKernelP_le`, `evaluateP_le`, `busLayoutP_le` (`48 n + 96`), `sideP_le`, `buildFold_le`, `blockBuild_le`, `blocksP_le` and `maxHeight_le`/`tableSumcheckP_le` are all over variables. Each closes by `omega` over opaque atoms. No `decide` evaluates a budget sum.
- **Every term is charged.** `vbbP_le` and `tableSumcheckP_le` end in `unfold vbbP` (and `unfold tableSumcheckP`) followed by `omega`, with a hypothesis for each summand, so an omitted term would make `omega` fail.
  - `vbbP`'s 27 summands: the three `busLayoutP` (b1 to b3), `gkrP` (hg, hg'), `collectP 2` (a3), the `allocP`/`alignSize` terms (a1, a2, a4 to a7, a9, a11), `sumcheckP 3 4` (a8), `eqKernelP 4` (a10), `evaluateP` (he), `fromElemFormsP` (a12) and the three `sideP` (hs1 to hs3 with hb1 to hb3).
  - `tableSumcheckP`'s seven summands: h1 to h7.
  - `allocP x ≤ x + 24` and `alignSize x ≤ x + 24` hold for llff's `alignUp (max x 16) 8`. The definitions belong to B's and L's contracts, unchanged here, and every allocation in them is `alignSize`-charged.
- **Kernel decisions.**
  - `collectP_le` (`collectP 128 ≤ 4032`) and `collectP_le_four` (`collectP 4 ≤ 64`) are growth constants, six and one `alignSize` terms. They are tight, and they are the kind round 1 of `VsoPLe` accepted. `ha : alignSize 40 = 40 := by decide` is one atom.
  - `width_le`, `shape_pushPull` and `shape_count` are shape checks on `tables()`: at most 128 columns, at most 16 coordinates of at most 16 terms, monomials at most 2 long.
  - `shape_counts` gives 51, 51 and 45 blocks and 421, 421 and 376 same-owner pairs. I judge these permitted shape counts, not budget sums. They count the fixed tables' flushes and owners, and no cost atom enters them; the costs enter only in the final symbolic `omega`.
  - The counts come from the tables alone. `pushShape`, `pullShape` and `countShape` read only `Model.tablesRust`, and `busBlocks_proj` proves that the layout's blocks project onto them for any six heights and six rows. That proof is `blocks_proj`, an induction that the kernel unifies with `busBlocksRust`'s body. `#eval` confirms the pair counts are exact: the push owners are `[5,5,3,5,5,28]` blocks per table, so `10+10+3+10+10+378 = 421`.
  - Kernel cost is small. With the profiler on and `Elab.async=false`, the three largest "type checking" entries in `VbbPLe.lean` are 453, 345 and 265 ms, and the whole file's type checking is 2.0 s.

## 4. The bound's soundness

- **Block loop.** `blocksP` charges each block `blockBuildP b` plus one `addScaledP slot form cap`. `blocksP_le` keeps the invariant that each slot holds at most `O · count(owner, earlier blocks)` terms. It bounds each call by L's `addScaledP_le_of` (`160 (F + O) + 160 + O (8 D + 16)`, D = 2), which ignores `cap`. The sum is therefore `|bs| (B + 192 O + 160) + 160 O · pairs`, quadratic in an owner's block count.
  - The quadratic comes from the proof, not from the Model. The worker says the Model regrows a slot's capacity on every call, and that is not what `vbbP` does. `blockStep` threads the slot's capacity (`capTo k |f'|`), and `addScaledP` charges `growsP 40 cap (|f| + |g|)` from that capacity, so the charged regrowths telescope geometrically.
  - The Rust agrees with the Model. `Form::add_scaled` (`crates/verifier/src/layout.rs:27`) does `Vec::insert` into a `terms` vector that persists across calls, with amortized doubling, and clones one monomial per inserted term (`monoCost`).
  - The quadratic bound is still sound, because `addScaledP_le_of` holds at every capacity, and it fits: 3,697,976 per push or pull side and 169,640 for count.
- **Constants.** `B = 46632 = 40 + 16 (160 · 17 + 160) + 32 · 16` and `O = 17` for push and pull blocks. `B = 552` and `O = 2` for count blocks.
- **GKR.** `depth_le` holds: the depth is `log2_ceil` of a 64-bit word, so it is at most 64; the worst built shape gives 36. `layerP_le` sums to `24p + 16p + 16p = 56p` plus constants at most 1120. In `gkrP_le` the layer and point length trade off (`p + L` stays fixed), so 64 layers give at most `64 · (56 · 64 + 1120) = 301,056`.
- **Evaluate.** `evaluateP` is nonzero only if `bc.len = 2^n`. `newRust` keeps `len = words.length < 2^24`, so `n ≤ 23`. The kernels have `lowLog n ≤ 14` and `n - lowLog n ≤ 9` coordinates, giving `2 · (16 · 2^14 + 22576) ≤ 315,488`.
- **TsPLe.** `tableSumcheckP`'s per-table sum is `allocP (16 · height) + collectP width`, at most `504 + 4032 = 4536` (heights at most 30 by `builtFor_heights_le`, widths at most 128 by `width_le`). The six tables give 27,216. The terminal sum is at most `alignSize 32 + allocP 48 ≤ 128` per table (three forms per row by `vbb_forms`). The heads are `allocP (24 h)`, `sumcheckP 4 h`, `allocP (16 h)`, `allocP 96` and `allocP 288`. This is exactly what `tableSumcheckP` charges.

## 5. Separability

- The local import closure of the three modules (158 files) contains no module under `Rv64mc/Model/Complete/`.
- The private restatements in `TsPLe.lean` are faithful copies of `Model/Complete/A3.lean`, with `↦` written `=>`, `ℕ` written `Nat` and names qualified by `Model.`:
  - `FormsShaped` (A3:128) is the same definition.
  - `FormsShaped.modify` (A3:131), `sideFold_shaped` (A3:141) and `sideRust_shaped` (A3:148) have the same statement and the same proof.
  - `returns_ofOption` is A3's `Returns.ofOption` (A3:77), renamed.
- `vbb_forms` follows A3's `busReturns_goal` (A3:161) without its `BuiltFor`-based shape facts. It keeps only `∀ f ∈ forms, f.length = 3`, at every layout.

## 6. Hygiene

- Axiom pins pass for `vbbPLe` and `tsPLe` with `[propext, Classical.choice, Quot.sound]`.
- None of these appear: `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `axiom` (outside the pins), `set_option`, an em dash or an en dash.
- Longest lines, counted in characters: `Built.lean` 120, `VbbPLe.lean` 120, `TsPLe.lean` 118.
- The synchronous compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`) succeeds with no warnings. Each module takes 5 to 11 s wall including imports, at about 3.3 GB RSS.
- The three heaviest declarations by `#count_heartbeats` in each file:
  - `Built.lean`: `builtFor_eq` 1101, `blocks_proj` 1048, `alignSize_le` 422;
  - `VbbPLe.lean`: `vbbP_le` 8684, `sideP_le` 3150, `shape_pushPull` 2991;
  - `TsPLe.lean`: `tableSumcheckP_le` 2211, `vbb_forms` 316, `sideRust_shaped` 294.
- Nothing imports `VbbPLe` or `TsPLe`, and only these two import `Built`.
- No measurement appears in a comment. The numbers in the docstrings (8,300,000, 31000, 14,000,000) are the theorems' own bounds. The docstrings are otherwise accurate, apart from the nits in findings 4 and 5.

## Findings

1. **Low (defence, no code change)**, `VbbPLe.lean:195-229` (`blocksP_le`). The worker's account says the block-loop bound is quadratic because the Model regrows a slot's capacity on every call. It does not. `blockStep` (`VerifyBusBalance/Defs.lean:192`) threads `capTo`, and `addScaledP` charges growth from that capacity, as the Rust's persistent `Vec` does. The quadratic term comes from `addScaledP_le_of`, which drops `cap`. The bound is sound and fits about 14 times over the worst-shape `vbbP`. Fix: correct the account in the next defence or commit message. A linear bound (a slot's charged growth telescopes to `4 · 40 ·` its final length) is possible but not worth the proof now.

2. **Low (dedup, defer to pass 2)**, `Built.lean:37` and `Keccak/VerifyKeccak/Obligations/VkPLe.lean:47`. There are two copies of `BuiltFor'` in unrelated namespaces. The header (lines 7-9) explains why: importing `VkPLe` would pull `verify_keccak`'s contract into the bus obligations. That is fine until E's `BuiltFor` replaces both. Fix: defer. If a shared obligations module is added in pass 2, move the single `BuiltFor'` there and import it from both.

3. **Low (dedup, defer to pass 2)**, `Built.lean:148-171`, `TsPLe.lean:49-94`.
   - `alignSize_le`, `allocP_le`, `collectCaps_sublist` and `collectP_mono` now have copies in four obligation modules (`VsoPLe`, `VkPLe`, `RingPLe`, `Built`), besides the public ones in `ExtendClaimsBudget`, `Grow`, `PA2` and `NextScalars/Caps`. Here they are public, in namespace `...VerifyBusBalance.Obligations`. E's `Budget.lean` already opens `ExtendClaimsBudget (allocP_le)`, so a consumer that opens both namespaces gets an ambiguous `allocP_le`.
   - The five A3 restatements duplicate `Model/Complete/A3.lean`.

   Fix for pass 2:
   - Put the four allocation helpers in one light `Shared/Lemmas/Budget.lean`, importing only `Shared.Contracts.Runtime` and `Shared.Contracts.Transcript`, as round 1 of the VkPLe review proposed.
   - Move `Returns.ofOption` next to `Returns` in `Model/Transcript.lean`, and move `FormsShaped`, `FormsShaped.modify`, `sideFold_shaped` and `sideRust_shaped` to a non-completeness Model module that A3 also imports. This touches track A's file, so coordinate it rather than doing it in this PR.

4. **Low (nit)**, `Built.lean:148, 151`. `alignSize_le` and `allocP_le` are public theorems without docstrings, while every other public declaration in the three files has one. Fix: add one-line docstrings ("`alignSize` is at most `x + 24`: llff's `alignUp (max x 16) 8`"), or make them private once finding 3's shared module exists.

5. **Low (nit)**, `Built.lean:17` and `:95`. The header's "Main definitions" omits `heightsOf` (line 43). The two-letter public name `oc` is opaque at its use sites (`VbbPLe.lean:361-372`). Fix: list `heightsOf`, and rename `oc` to `ownerCoords`, or keep the name and say "owner and coordinates" where it is used.

6. **Low (placement)**, `TsPLe.lean:28`. The table sumcheck's obligation imports `Bus/VerifyBusBalance/Obligations/Built.lean` for `BuiltFor'`, the heights lemmas and the allocation helpers. The dependency is real, because `TsPLe` quantifies over `verifyBusBalanceRust`'s run, but the shared file sits under one consumer's directory. Fix, optional: move `Built.lean` to `Bus/Obligations/Built.lean`. `Bus/Obligations/` (`Defs.lean`, `NewLen.lean`) already exists in both trees as the bus's shared obligations directory. Do it before anything else imports it.
