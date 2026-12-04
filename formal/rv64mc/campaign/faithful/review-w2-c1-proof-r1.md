# Review: closure 1's proofs (track W), round 1

Scope: commit aab6bd3c77 (`Rv64mcFaithful/ProofF/Whir/Closure1/`: Lemmas, P1, P2k, P2e, P2r, P2pv, P2pa, P2pb, P2p, P2, P3, Closure1, Image) and commit c0a433cd82 (`Whir/StackedOpening/Image.lean`).

Verdict: no blocking finding. The commits can merge once the author decides on the medium finding and the low ones below.

## Checks

1. **Frozen statements and contracts.** Neither commit touches `Closure1/Cuts.lean`, `Closure1/Parts.lean` or `Whir/Callees.lean`. Their last commits are 9b7cd3f7ce and 81aa3584d8, and `git diff aab6bd3c77^ HEAD` on them is empty. `total_image` (Image.lean:35) takes only `hae : env.alloc = AllocEnv.image`, `hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data`, `hRW : RingEvalC … GenF.Needs.Verifier.RingSwitch.RingWeight.Evaluate` (464, the generated need) and `hn : GenF.Needs.Verifier.VerifyStackedOpening.Closure1 ≤ need` (656 = 0xc0 + 464). `b1_proof`, `b2_proof` and `b3_proof` take no hypotheses. Every file's `variable` line binds data only, no hypotheses. `total` takes the three goals, the template, its Link facts and the callee contracts, and never `Closure1C`. In VSO's image, c0a433cd82 replaces the hypothesis `hC1 : Closure1C …` with `hRW : RingEvalC …` and passes `Closure1.total_image hae hd hRW (by decide)`. Nothing assumes what it should prove.
2. **Heartbeats.** Each of the 13 files compiled once, synchronously (`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`, plus `trace.profiler` at 2 s), under the default `maxHeartbeats` of 200000. All passed with rc 0 and no warnings. No file raises `maxHeartbeats`, `maxRecDepth` or `synthInstance`. Because the default limit was in force and nothing failed, every declaration stays under 200000. The slowest command is `B1.s1` (P1.lean:481) at 73299 heartbeats (`#count_heartbeats` on a scratch copy). The P2pb three-clmul run, P2r and P3 are well below it: the slowest P3 declaration, `b3_epi`, elaborates in about 2 s.
3. **Bans and pins.** None of these appear: `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `em`, em dashes or en dashes. No Lean line is over 120 characters, counted in characters (awk's byte count flags lines that hold `τ`, `≤` and `→`, but none exceeds 120 characters). The pins `b1_proof`, `b2_of`, `b2_proof`, `b2_pr_proof`, `pv_value_of`, `b3_proof`, `total` and `total_image` each give `[propext, Classical.choice, Quot.sound]` under `#guard_msgs`. VSO's pin is unchanged.
4. **Tautology probe.** `goal-taut-probe.sh --selftest` gives all 8 controls as expected. On `Closure1/Parts.lean` and `Closure1/P2k.lean` it reports `B1Goal`, `B2Goal`, `B3Goal` and `B2PRGoal` ok: 4 goals, 0 tautologies, 0 inconclusive. **`B2PRGoal` is a faithful decomposition.** It is `B2Goal` word for word with one more premise, `X.cs[k]?.map Prod.fst = some (.placedRing pl w)` (P2k.lean:712). `b2_of` (P2.lean:28) proves the frozen `B2Goal` from it by case analysis on `X.cs[k].1`: `Eq` goes through `b2_eq_run` and `Ring` through `b2_ring_run`, both proved, and `PlacedRing` goes to `hPR`. `b2_proof := b2_of b2_pr_proof` closes `B2Goal` with no hypothesis. `B2PRGoal` is internal: it never weakens what is delivered, and the premise is satisfiable. `b2_pr_of` (P2k.lean:724) takes the arm's run from CL at label 74 to `S53`. `b2_dec` supplies that run and `b2_tail` consumes it, so the hypothesis is no stronger than the arm, and `b2_pr_proof` discharges it.
5. **Dead code and duplicates.** See the findings. The coordinator's scope note applies: moving declarations into Shared belongs to dedup pass 2.
6. **Comments.** No comment holds a measurement or history. Image.lean's module docstring and `total_image`'s docstring are accurate (n = 464 is RingWeight::evaluate's need, the deepest callee's, and 656 is the generated need). Small inaccuracies are listed below.

## Findings

### M1 (medium): `bottom_le_hi` duplicates the shared `GhostOk.bottom_le_hi`, and carries `hi_scoped`'s docstring

- File: `Closure1/Lemmas.lean:103-123`.
- The docstring at line 103 ("A scoped callee entered at `hi ≤ τc` returns at `hi' ≤ τc` …") describes `hi_scoped` but sits on `bottom_le_hi` (line 105). `hi_scoped` (line 114) has no docstring. `bottom_le_hi` copies `StackedOpening/PA3.lean:275` and `PA1.lean:765`. Its only use is inside `hi_scoped`, and the existing `GhostOk.bottom_le_hi` (`Rv64mc/CoreH/Contract.lean:202`, already in the import cone, used the same way in PA6, PA10 and PA17e) does the same job.
- Fix: delete `bottom_le_hi`, move the docstring onto `hi_scoped`, and in `hi_scoped` write `have := GhostOk.bottom_le_hi hg hbt` followed by the existing `rw [hg.1] at this; omega`. A scratch copy with this change compiles.

### L1 (low): `wsOf_zero` is dead

- File: `Closure1/Lemmas.lean:24`. Nothing in `Rv64mcFaithful/` or `Rv64mc/` uses it (it is `rfl`).
- Fix: delete it, along with its entry in the module docstring (line 10).

### L2 (low): module docstrings do not match their declarations

- `Closure1/Lemmas.lean:10-12`: the list omits `wsOf_length`, which P2e, P2pb and others use. Fix: add it.
- `Closure1/P2pv.lean:7`: the docstring says "The lemmas here state the two result words", but the file has one lemma, `pv_value_of`. Fix: "The lemma here states".
- `Closure1/P2pb.lean:8-11`: the definition `B2.St` (line 28) is missing. Fix: add a "Main definitions" entry for `B2.St`.
- `Whir/StackedOpening/Image.lean:6` and `:61`: "Four callees of track W" and "the four callee contracts" now count `RingWeight::evaluate`, which VSO does not call: it is closure 1's callee, and VSO takes its contract only because `Closure1.total_image` does. Fix: line 6 could read "Four functions of track W, three callees and closure 1's `RingWeight::evaluate`, are not closed yet", with the same wording at line 61.

### L3 (low): duplicated keep lemmas within Closure1; dedup can be done now or later

- `P1.lean:154` `B1.elist_keep` and `P1.lean:167` `B1.claims_keep` repeat the general `B2.elist_keep` and `B2.claims_keep` (`P2k.lean:73`, `:87`), specialised to `KeptH` and `FrameW`. The general forms could move to `Closure1/Lemmas.lean`, which both files import. P1's forms then reduce to them with `hk := fun x h1 h2 => hf x (hK x h1 h2)` and `nb` for the blocks. Within Closure1 this is cheap. It is optional before merge.
- `P1.lean:266` `B1.fr_keep`, `P3.lean:45` `b3_fr_keep` and the `Fr` part of `P2k.lean:140` `B2.cl_keep` each prove `Fr` kept from the 13 saved slots. `P1.lean:217` `B1.kp_of` and the `Kp` part of `cl_keep` each prove `Kp` kept. The hypotheses differ: P1's `fr_keep` takes slot equalities over `frSlots` and derives `Static`, while `b3_fr_keep` takes every `o` in `[0x58, 0xc0)` and is given `Static`, and `kp_of` works from `KeptH` and `FrameW` where `cl_keep` works from memory agreement. A merge needs one restated lemma and three proofs rewritten. Defer to dedup pass 2.
- `P1.lean:203` `rd24`, `P3.lean:73` `b3_win` and `P2k.lean:116` `B2.readOk_end` are similar window facts about a readable 24 bytes. Defer to pass 2.

### L4 (low): duplicates queued for dedup pass 2 (not blocking)

- `Stash` (`P2k.lean:365`, `B2.Stash`) and `B3Stash` (`P3.lean:86`) are the same `@[irreducible]` wrapper, as are `NovelEval/Slots.lean:27`, `RingWeight/Lemmas.lean:31`, `StackedOpening/PA18.lean:826` and `Stash9`, `Stash10` and `Stash11` in VSO. Defer to pass 2. Moving them into `Closure1/Lemmas.lean` now would only churn a move that pass 2 redoes.
- `eslice_take` (`P2pa.lean:32`) copies `Bus/Framework/Basic.lean:194` word for word. A third copy is in `Keccak/VerifyKeccak/PFirstHead.lean:182`. Importing `Bus.Framework.Basic` into Whir would pull in Bus's templates, so reusing it is not cheap. Defer to pass 2.
- `hi_scoped` (`Lemmas.lean:114`) is `hi_post` at `own = []`, `D = 0` (`StackedOpening/PA3.lean:285`, `Bus/TableSumcheck/OkStops.lean:55`, `StackedOpening/PA1.lean:775` `hi_post1`). Closure1 sits below VSO in the import graph, so importing PA3 would invert the layering. Defer to pass 2. The cheap part, `bottom_le_hi`, is M1.

### L5 (low): stray double blank lines

- `P2k.lean:329`, `:466` and `:594` each have two blank lines between declarations. Fix: drop one.

## Not findings

- `B2PRGoal` is stated in P2k, not in Parts. That is acceptable: it is an intermediate, `b2_of` proves the frozen `B2Goal` from it, and the probe clears it.
- P1's `len_lt` and P2k's `B2.len_lt` share a name but state different facts (`80 * |cs| < 2^64` and `|cs| < 2^64`). They are not duplicates.
- The `(as Bus.Framework.eslice_take)` note at `P2pa.lean:31` points at the original. It is not history.
