# W2 GluedEval (`GluedWeight::evaluate`) cut review, round 1

Reviewed, uncommitted in leanVM-t10:
- `Rv64mcFaithful/ProofF/Whir/GluedEval/Cuts.lean` and `Parts.lean`;
- `campaign/faithful/maps/glued_evaluate.md`;
- `campaign/faithful/w2-gluedeval-defence.md`;
- the twin, `contract-fuzz/contracts/gluedeval_cuts.py` and `fuzz_ge.py`, including the per-case `cap.bound = {}` reset;
- the logs. For the bound-carrying mode I used `run_ww2_ge_fuzz_bound_5211.log` and `5212.log` instead of 5201 and 5202, as asked.

I checked against:
- the frozen `GluedEvalC` (`Whir/Callees.lean`);
- the callees' posts: `RootsPost`, `AtPost`, `AffSpecT`, `KInvC`, `EqEvalC` and `DeallocSpecTC`;
- the listing of `GenF/Tmpl/Verifier/Whir/GluedWeight/Evaluate.lean`.

## Verdict

**Not frozen.** There is one blocking finding: B2's goal is a tautology. Everything else holds.

## Blocking

**GE1-1 (blocking): `B2Goal` proves nothing.** `Parts.lean:109-113`.
- **The defect.** The continuation hypothesis is `∀ i' r M, G2At … i' … → AtV … 118 r M`. The conclusion is the same formula, `∀ i' r M, G2At … i' … → AtV … 118 r M`. So the goal is closed by its own hypothesis, with no execution of labels 59 to 67.
- **Confirmed in Lean.** I built `Parts` in a clean scratch worktree (lean-slot, `--timeout`, rc 0). On top of it I checked a probe, `theorem b2_trivial : B2Goal env p i L n need := fun _ _ _ _ _ _ _ _ _ _ _ _ k _ => k`, through lean-slot. It is accepted, with axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Failure scenario.** A worker "proves" B2 this way. The composition then rests on a loop step that was never checked: the inverses' loop (`K::inv`, the store at 63, the cursors at 62 and 64, the exit at 65) is unverified. Any false `InvAt` or cursor conjunct at G2 would go unnoticed. The circular hypothesis also makes any induction on `n - i` impossible.
- **Fix.** Quantify the root index outside, and pass a continuation for `i' + 1` only, as `I10Goal`, `B6Goal` and VSO's `A3Goal` do. One possible form:

  ```lean
  def B2Goal : Prop :=
    ∀ (X : Ctx) Q ret top rest ml qs qw roots bR bI i', Hyp env p i L n need X Q ret top →
      (∀ r M, G2At X ml qs qw roots (i' + 1) bR bI r M → AtV p i Q ret top rest 118 r M) →
      (∀ r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M) →
      ∀ r M, G2At X ml qs qw roots i' bR bI r M → AtV p i Q ret top rest 118 r M
  ```

- **Same class elsewhere (out of scope, flagged for its owner).** `Closure1/Parts.lean:102-106` has the identical shape. Its `B2Goal` hypothesis `∀ k ws r M, CLAt X k … → AtV … 118` equals its conclusion.
- **WFcommon line suggested.** "A loop part's continuation names the next index only (`i + 1`), never the loop head at every index; check each part goal for a hypothesis that equals its conclusion."

## Checked and holding

1. **Cuts are true and provable.**
   - The listing confirms the map's slots and branches:
     - The variant test at 17. `ml` against `|x|` at 19. `subspace_roots(|x|)` at 32 (`x11 = x13 = |x| = ml`). The allocation at 47, with `0x118 = 0` going to `halt`.
     - The inverses' loop at 59 to 65. The subspace stores at 86 to 92, with the inverses' capacity `[0x20] = n`. `0x8` at 96, and `q = 0` going to 1448 at 97 and 98.
     - The masks at 136 to 146, the latch at 148 to 157, and `at` at 175 with `sret = sp + 0x140`, `&s = sp + 0x110`.
     - `zl = min(x27, [0x150])` at 176 to 183.
   - `QF0`'s conjuncts are all stored before 98, so GE's `QF0` on the `q = 0` path is right. B7 reads only `QF0`/`Sl` slots (liveness at 1450: `0x8 0x10 0x18 0x20 0x38 0x110 0x118` and the saves). The QF0/QF split is correct.
   - G7's `x13 = [0x140] ≠ 0` is the branch fact.
   - The dead arms in the goals are harmless:
     - G3's `roots = [] → x13 = 8` is an implication.
     - The capacity-0 arm of B4 and I10 is an extra continuation, which the composition supplies.
   - The capacity-0 arm is not dead from the post's point of view, since `AtPost` does not pin the capacity. Keeping it is correct.
2. **Callee-output conjuncts follow from the frozen posts.**
   - roots: `RootsPost`'s `KVecAtH`, with an existential capacity.
   - `what`: `AtPost`'s `KVecAtH`.
   - The inverses' buffer: `AffSpecT`'s block of `alignSize (8 n)`.
   - The inverses' words: `KInvC`.
   - `Ood`'s value: `EqEvalC`.
   - Nothing pins a callee's capacity. The inverses' capacity is the code's own `n`. The liveness log reports "capacity not pinned: none" and "free pins missing: 0".
3. **Predicate side conditions are satisfiable as instantiated.**
   - Checked: `BufH`, `KVecAtH` (roots, inverses, `what`), `EListAtH`, `GluedWeightAtH` (`ml < 2^64`), `ResultEAtH` and `ErrWordOk`, and the bounds `i < n`, `k < q`, `j < zl`, each guarded by its branch.
4. **No dropped slots.**
   - B4 and the inner parts read `0x30`, `0x48`, `0x40`, the mask slots, `0x60`, `0x88`, `0xc8`, `0xa8`, `0xb0` and `0xc0`. Every one is in `QF`/`Mks`, `IF` or `IC`, or written in the part.
   - B6 reads `0x68`, `0x70`, `0x78`, `0x48` and `0x40`, all in G8.
   - B7 reads `QF0` and `Sl`.
5. **Budgets are derivable at every stop site.** `abuf = allocP` (`Repr.lean:35`, `Runtime.lean:39`).
   - **s0:** G0's `hi ≤ τ` and `rootsP(ml) ≤ gluedP` on the only path that calls it (`ml = |x|`).
   - **s1:** `qδ 0 = rootsP + allocP (8 n) ≤ gluedP`, with `n = rootsLen ml` from `subspaceRootsRust ml = some roots`.
   - **s4:** `qδ k + abuf (8 n) = qδ (k + 1) ≤ qδ q = gluedP` from `k < q`.
   - **s3:** `gluedFail` only.
   - `GX`'s `Hp [] gluedP` is more than `Rets` needs: `HeapPost` at drift 0 with `live' = live`.
6. **The twin is acceptable.**
   - **Worker's point 1 (ghost indices).** I accept it. Each index the twin reads from its pinned word is cross-checked by an independent conjunct:
     - `i` by `x18 = [0x148] + 8 i`;
     - `k` by `tot k` (G4, G7, G8) and `qTerm k`;
     - `j` by the point cursor (`x12` or `0xa8`) and `prodJ k j`.
   - **Worker's point 2 (frame checks).** Accepted; capture covers `FrameW`, `Static`, `Pre` and the code.
   - **Worker's point 4 (`ml ≤ 10`).** Accepted; capture has the real weights.
   - The twin checks `BufH`, `ptr + size < 2^64`, `|xs| ≤ cap`, `Hp`'s ownership and `hi`, and `ErrWordOk`.
   - **The bound reset is correct.** The state keyed by `id(frame)` is cleared per case (`fuzz_ge.py:108-109`).
   - Results:
     - 5211 and 5212: 1,000 cases, 0 failures.
     - `ge-delta-q_r`: 46 failures at `ge-g5`, so it is still caught.
     - Main fuzz, 5101 to 5104: 2,400 cases, 0 failures.
     - Capture 5401: 0 failures.
     - The 14 mutations are all caught.
7. **Build.** `lake build Rv64mcFaithful.ProofF.Whir.GluedEval.Parts` passes, rc 0, in a clean scratch worktree at 429bab13f0 with the untracked `GluedEval/` copied in (lean-slot, `--timeout 3600`). The scratch worktree is removed.

## Non-blocking

- **GE1-2 (minor, twin).** No `stop_budget` analogue checks the three stop-site inequalities (s0, s1, s4) from the cut's stated facts at each visit; capture checks only the truth of the stop. The inequalities are short and the defence's section 4 derives them, so this is evidence hygiene: add a per-visit check at G0, after s0, and at G4.
- **GE1-3 (minor, twin).** An independent visit counter for `k` and `j` would make the ghost checks independent of `tot`/`prodJ` coincidences, for example zero weights giving equal sums.
- **GE1-4 (doc).** Defence section 1, item 1, says no merge is possible for B2 "without a loop inside one part". That is right, but GE1-1 shows the B2 goal's text was not checked against the `I10Goal`/`B6Goal` pattern. After the fix, re-run the probe: `b2_trivial` must fail.
