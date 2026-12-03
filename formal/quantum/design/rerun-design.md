# Re-run charges of the randomizer search: design (RerunDesign)

Paths are relative to `formal/quantum/` unless they start with `Statement/` (then `formal/`). Read-only study; no `.lean` file was edited.

## 0. Verdict

**Recommend neither (A) nor (B) as the fix for `decHitB`. Recommend (C): no leaf reuse, by normalizing the adversary at G0.** Then RecHitB is empty on every run, and DecHitB, RecHitB and the debt `decHitB` are deleted. If Main must pick one of (A) and (B): (A) is the sound one, but on its own it does not remove `decHitB` (§2.4). (B) is either false (in the linear form) or too weak (in the √ form) (§3).

The reason: `RecHitB` (and its decompressed form `HitBEv`/`decHitBW`) is a hit on the selected digest of a key **by a label other than the one that selected it**. With `NoLeafReuse`, every key has at most one label: bottom key `e` = leaf `e`, and top key `b` always signs `(b, bottomRoot b)`. The real game already loses every run that reuses a leaf (`Statement/LeanXmss.lean:460-462, 482-484`: `winningCondition` requires `NoLeafIndexReused`). The design doc's G1(c) planned to refuse reuse and G1(b) planned to cache the top signature (xmss-qrpm-design §2). The implementation did neither: `signT` answers reused leaves (`RecHitB.lean:15-18`), and every request re-signs the top label (`Template.lean:1312-1322`).

## 1. Where the signer and the re-runs are

* G0: `Game.lean:175-205`. `signTree` runs `(sufCmaScheme.sign sk r).toQuantumAt (permImpl e _)`. `challenge` is a stateless `CommandSubstitution` (183-190). `permImpl` makes classical `callBasis` calls (165-171). The signer is stateless (`Statement/LeanXmss.lean:430-433`), and the statement allows reused leaves but makes them lose (497-498).
* Per fixed φ, `permutationRuntime φ` has `D = Unit` and its steps are `oracleQuery φ` (`Model.lean:52-57`). `qrpmEvalDistMap` averages over φ (73-76). So at G0 the signer's answer is a deterministic function of `(φ, sk, r)` and leaves the adversary's registers alone. At G0, "cached = real" holds exactly and trivially.
* The template:
  * `signLayerT` (`Template.lean:1286-1296`) reveals `{.inr lab}`, runs `grindR` (1272-1280) through read ports, then reveals and programs.
  * `signT` (1312-1322) signs `botLabel r` and then `topLabel r (f (botRootPos r))`.
  * `challengeT` (1338-1348) is again a stateless per-command substitution.
  * `f (botRootPos r) = L.bottomRoot` (`PrefixFacts.lean:412, 772`), so the top label of key `b` is fixed by `v`.
* There is a history channel without new ports: a reveal port returns the memory before the reveal (`Template.lean:185-201`, `Result T := RevealVals D T × (Finset S × M)`). That memory is the revealed set `T` plus `Selections` (`Events.lean:666`). `cwUpd` is idempotent once a key is selected (`EncCost.lean:712-723`).
* Which terms re-runs feed:
  * `recBadW`/`RecBad`, through `pRW` (`CostRefined.lean:374-376`) and `readCost_trial_le` (419-424, linear `(1+1/s)·pRW`).
  * The split `recBadPre ≤ 2 decHitAPre + recConv + recHitBPre + recOffPre` (`RecBadMass.lean:659-662`; `RegrindSel`/`RecHitA`/`RecHitB` at 338-351).
  * `hbPre ≤ clsCap · (initial weight + increments)` (`DecHitB.lean:23-27`). The `clsCap` factor is exactly the re-run multiplicity.
  * The repeated reveals `reRevW`/`CwReView`, charged `4·2^32` (`CwRev.lean:1200-1227, 1250-1254`).
  * Security's only remaining debt is `decHitB` (`Security.lean:80, 304-318, 383`).

## 2. (A) Signer-cache hop

### 2.1 Exactness
* **At G0, per φ: exact and trivial.** φ is a fixed classical permutation, and the signer's `callBasis` calls are classical and deterministic. But the cache then has to be carried through every later hop (GameReads, TableLaw/TableComp, GameT, RecordDrop, Runtime1, FullTable, GameCongr, ReparamR0 `hgame`) and through every per-component family below. This is the most expensive place to insert it.
* **After G2 (the signer reads the compressed database it shares with the adversary): exact only on good tables.**
  * Read ports are projective in the decompressed basis and commute with sponge ports (`Sponge/Oracle/Hardwired/Persistence.lean` header; DecUniform). So a re-run reads the first run's values and leaves the branch state unchanged.
  * VCVio has the general fact: `ClassicalRepeatability.lean:48` `repeat_branch`, `:518` `replay_after_ordinary`, `:530` `commute_run`.
  * But VCVio states it for `EmulatedOracle` runtimes (unitary ordinary queries, pure projectors). `runtimeR` also has program ports, record and reveal ports, and reads that update memory, so it would have to be re-proved over `runtimeR` (with Persistence's `runtimeR_commute_hwDecProj` and PrefixRun's `Det`/`det_grindR`, `PrefixRun.lean:553, 839`).
  * A program at a trial cell between two runs breaks exactness. That is excluded only on `TrialsOff`/`TrialHidGood` tables.
  * `Simulation.lean:415` `run_branch_apply_eq_of_forallQueries` is the right shape but compares runtimes, not programs; a program-congruence analogue is needed.

### 2.2 Cheapest insertion point
At `runtimeR`, on the event-bound side (prefix `prefixR`), after the hybrids, so GameTCalls, MassesR0, GradedMasked and Template's `disc`/`viewBy` stay on the real game. The cache needs no new state: in `signLayerTC`, branch on the reveal result `r₀.2`:
* if `.inr lab ∉ r₀.2.1`, run the real search;
* else if `r₀.2.2 lab.layer lab.key = some (x, y)` and `x = cwBlk P lab base j` for some `j < 2^32`, answer `(base + j, decode y)` without reading;
* else answer `none`.

This memory cache is exact only when the selection belongs to `lab`. Under leaf reuse, label `m₂` of a key selected by `m₁` cannot be answered from `Selections` (cwUpd keeps `m₁`'s selection), so it falls back to grinding, and its re-runs are charged as today. A fully per-label cache would need a stateful challenger (a `StateT` recursion replacing `IFreeM.substitute`), which changes every `*_substitute` lemma.

### 2.3 Files and lemmas that change (runtimeR insertion)
* New: `signLayerTC`/`signTC`/`challengeTC`/`prefixTC`, the equality `prefixR = prefixRC` on good tables (replay over runtimeR, history-indexed invariant via PrefixRun's `ht₂_prefixT`, `PrefixRun.lean:927`), and a program-congruence lemma.
* Per-component families to redo for the new branch, all on the prefix:
  * CostRun `chgB_*` (821-906)
  * CwReFail `progsC_*`, `sRest_*`, `st*` modes
  * CwRec `cIdle_*`, `calls_prefixT`, `modedP_grindR`
  * CwRev `progsK_*` (1476-1504)
  * EncPorts `progsIn_prefixT`
  * EncRefined `tFreeH_*`, `modedEH_grindR`
  * HwHeads `hh_*`
  * KeyLazy `krel_*`
  * ProgSafe `hb_*`
  * ProgView `progsIn_*`
  * RecOffDecHit `dIdle_*`, `dwModedP_*`
  * RestMass `chg_prefixT_of_gameT`, `hN_readRec_prefixT`, `hR_prefixT`
  * TrialSource `tFree_*`, `modedE_grindR`
  * PrefixRun/PrefixFacts `ht₂_signT`/`ht₂_signLayerT`

  That is about 14 families of 5-8 lemmas each.
* Insertion at G0 instead would add GameT, RecordDrop, GameTCalls (`hp_*`, `keepsLab_*`, `chg_*`), MassesR0 `hR_gameT`, GradedMasked `hp_prefixT`, Template `disc_*`/`viewBy_*`, and the chain hops: all 22 `*_signT` families (grep list in §6).
* Effort: about 2500-3500 lines (replay/equality 800-1500, families 1200-1600, wiring 300). The risk is high: program congruence and replay over a non-emulated runtime.

### 2.4 What (A) deletes
* With a cache that answers every re-run (needs (C), or a stateful cache):
  * `RecHitA` becomes empty. It occurs only at re-runs, because before the selecting read of a first run the key is unselected and the msg target is `none` (`Classify.lean:332-337`). So `decHitAPre` and its `recConv ≤ 2^-60` go.
  * `reRevW`/`CwReView` go as well. The reveal still happens, but CwRec's moded reduction can give the mode after a re-reveal no TD charge. This needs `cwRecT_le_charge` (CwRec) re-proved with the branch.
* **(A) with the memory cache does not delete RecHitB under leaf reuse.** With a stateful cache it removes the multiplicity, but an other-label hit created at the first run of `m₂` still needs DecHitB's `IncAvg` view lemma (`DecHitB.lean:35-42`).

## 3. (B) One-directional read cost

### 3.1 What the charge is
`re_trace_flipOp_le` (`ReadCost.lean:447-458`) bounds the flip by `A + 2√(E·p)`.
* The diagonal `A = Σ fd σ_ss`. On recorded cells, `fd = gw(some y) − 1_S` (202-203). The decompress/compress round trip of a recorded cell (`sum_cr_some_some`, 97-101) moves only `O(1/|Y|)` out and back. On an already-bad recorded state without a memory move, `fd ≤ 0` (`gw_some_le_one`, 573; `fd_some_le`, 743).
* So re-runs are **not** charged through a two-way diagonal flow. They are charged through the cross term: `xm` maps the empty cell to recorded cells with amplitude `(g y − κ)/√|Y|` (205-217). Cauchy-Schwarz splits it into `E` (empty side, `ew`, 380) and `p` = recorded mass on flip values (`pd`, 375; `Flip`, 534). That `p` is the mass already in `BadR` because of the recorded value.
* The √ form already absorbs `p`: `potential_cellRead_le_sqrt` (936-990) uses `p ≤ w + m` (`pd_flip_le`, 624; `costP_le`) to get `(√w + √E)² + A + 2√(E m)`. This is the sound one-directional version.
* CostRefined does not use it for trial reads. It uses the linear `readCost_trial_le` (`CostRefined.lean:419-424`), whose `(1+1/s)·pRW` pays `p` (`recBadW` ⊇ RecHitB) again at every read.

### 3.2 Soundness of a one-directional linear charge
* **"Charge only the mass outside `BadR` before the read" is false in the linear form.** Take a rest with empty amplitude α (outside B) and recorded amplitudes β_y, `Σβ_y = 0` (CellNoBot), with bad and good values mixed. The cross term is `2Re(ᾱ·Σβ_y xv y)`, which is first order in |α|, while a linear charge on the outside mass is `c|α|²`. Subtracting a constant from `xv` using `Σβ_y = 0` only moves the bound onto the recorded-good mass with an `O(1)` coefficient on the empty mass. Summed over `clsCap ≈ 2^67` trial reads, that is useless.
* **The sound one-directional form is the √ form.** It makes each classical read a √-call, which costs `(Σ_i √E_i)² ≈ (2^55·2^-64)² = 2^-18` for trial reads at `E ≈ 2^-128`.
* What would make a re-read free is idempotence of the decompressed pinching on the branch (Φσ = σ when the branch is supported on decompressed value y at the cell). That is a property of the branch history, not of the register (RecHitB.lean:16-18: the register does not tell a first run from a repeated one). So it is the persistence/replay route of (A), not a ReadCost change.

### 3.3 What (B) deletes
Nothing: neither `CwReView` nor the RecHitA/RecHitB re-grind charges.

## 4. Recommended fix (C): no leaf reuse

### 4.1 G0 normalization
New file `Quantum/Xmss/NoReuse.lean`, importing `Game`; generic in `S`, so no Keccak kernel traps.

```lean
/-- Charge of the requests of leaf `ℓ`. -/
def leafCharge (ℓ : LeafIndex) : AdvPort → ℕ
  | .perm _ => 0
  | .sign r => if r.leafIndex = ℓ then 1 else 0

/-- On every path, no leaf index is requested twice. -/
def NoLeafReuse (A : Adversary S) : Prop :=
  ∀ pk ℓ, IPFunctor.IFreeM.IsChargeBound (A pk) (cmdCharge (leafCharge ℓ)) 1

/-- Answer a request of an already requested leaf locally with `none` (the register relabel of
`signTree`, no call); otherwise forward it and record the leaf. IFreeM recursion as `logSigns`. -/
noncomputable def refuseFrom : Finset LeafIndex → QComp (advSpec S) A B α → QComp (advSpec S) A B α
noncomputable def refuse (A : Adversary S) : Adversary S := fun pk ↦ refuseFrom ∅ (A pk)

theorem noLeafReuse_refuse (A : Adversary S) : NoLeafReuse (refuse A)
theorem isChargeBound_refuse {c : AdvPort → ℕ} {n : ℕ} {A : Adversary S} {pk}
    (h : IPFunctor.IFreeM.IsChargeBound (A pk) (cmdCharge c) n) :
    IPFunctor.IFreeM.IsChargeBound (refuse A pk) (cmdCharge c) n
/-- Runs that reuse a leaf lose (`NoLeafIndexReused`); the others are the same runs. -/
theorem winProb_le_winProb_refuse (A : Adversary S) : winProb e A ≤ winProb e (refuse A)
```

Proof of the last theorem:
* Per φ, by induction over the adversary tree with a no-reuse log `ℓog`, using `run_primBind`/`run_queryBind` (VCVio `Comp/Runtime.lean:208-237`). Shape as `run_branch_apply_eq_of_forallQueries` (`Simulation.lean:415`), with `≤` and `tsum_le_tsum`.
* At a reused `.sign r` the left-hand side's final log extends `ℓog ++ [r]` (a lemma `logSigns` output = input log ++ …, from `Game.lean:122-127`), so `winningCondition` is false and the `{true}` weight is 0.
* Otherwise both sides make the same `signTree` call.
* `sampledEvalDistMap` is monotone in the per-φ weights.

### 4.2 RecHitB is empty
New file `Assembly/NoReuse.lean`, importing `RecBadMass` and `RecOffDecHit` for CwMode/`dw*` modes.

```lean
def KeyUniq (T : Finset HPos) : Prop :=
  ∀ lab lab' : RLabel, (.inr lab : HPos) ∈ T → (.inr lab' : HPos) ∈ T →
    lab.layer = lab'.layer → lab.key = lab'.key → lab = lab'
/-- Every selection is a trial block of a revealed label of its key, at the label's base. -/
def SelLab (P : PublicParameter) (v : HPos → Digest) (s : HwReg X Z Mem) : Prop :=
  ∀ l e sel, s.2.2.2 l e = some sel → ∃ lab : RLabel, (.inr lab : HPos) ∈ s.2.2.1 ∧
    lab.layer = l ∧ lab.key = e ∧ ∃ j, sel.1 = cwBlk P lab (v (.inr lab)) j
/-- Per CwMode: `KeyUniq ∧ SelLab`, and in a search of `lab` from `base`:
`.inr lab ∈ T ∧ base = v (.inr lab)` (DecHitB's `RevI` plus the base). -/
def NRInv (P v) : CwMode → Set (HwReg X Z Mem)

/-- Bottom-label reveals of key `ℓ` (record ports after `realizeT`). -/
noncomputable def botRevCharge (ℓ : KeyIndex) : (recHwSpec X Z HPos Selections).Port → ℕ
theorem chgLeaf_prefixR (hleaf : NoLeafReuse A) (ℓ) (pub v) :
    IFreeM.IsChargeBound (realizeT v (prefixT Selections cwUpd pub A)) (portCharge (botRevCharge ℓ)) 1
/-- CostRun's `forallQueries_of_charge_step` (CostRun.lean:116) with the remaining budget:
at a port of charge `κ i` the counter is at most `t + n − κ i`. -/
theorem forallQueries_of_charge_budget …
theorem forallQueries_nrInv (hleaf : NoLeafReuse A) (pub v) :
    (runtimeR m0R).ForallQueries .instruments (fun i E σ ↦ ∃ μ, ok μ i ∧
      QuerySupportedOn (fun m ↦ m.1.2) (NRInv pub.param v μ) σ)
      (realizeT v (prefixT Selections cwUpd pub A)) initR
theorem not_recHitB_of_nrInv … : ¬ RecHitB L z (trialOf trialUpd c).2 s
theorem recHitBPre_eq_zero (hleaf : NoLeafReuse A) (L : HonestTable) : recHitBPre A L = 0
theorem recHitBAvg_zero (hleaf : NoLeafReuse A) (good) [DecidablePred good] : RecHitBAvg A good 0
```

Argument:
* At a trial `h`-read of `lab` (mode `afK' lab base j xi z`, update `cwUpd lab.layer lab.key (cwBlk P lab base j) xi`), RecHit needs the key selected (the msg target is `none` otherwise, `Classify.lean:332-337`).
* `SelLab` gives a revealed `lab'` of the same key, so `lab' = lab` by `KeyUniq`, so `SameGrind` holds, so `RegrindSel` holds (`RecBadMass.lean:338-343`), so the state is not `RecHitB`.

Steps of the invariant:
* Sponge and program ports keep the memory.
* `k`/`k'`-reads keep the memory.
* `h`-reads select only the current key with the current block.
* Records grow `T`. `KeyUniq` at a record of `{.inr lab}`:
  * bottom labels: `botRevCharge` gives budget 0 once a label of the key is in `T`;
  * top labels: `lab = .inr (b, v (.inl (tpos bottomLayer layerHeight b)))` by a moded `ok` on record ports, as CwReFail's `stOkZ`/`stNxZ` (`CwReFail.lean:114-122`) and RecOffDecHit's `dwNxZ` (224), with `botRootPos_mem_layerNeed` (PrefixFacts:412).

The charge transport goes `isChargeBound_withSignLog` (`Game.lean:153`), then `IsChargeBound.substitute` (as `chgB_prefixT`, `CostRun.lean:899-906`), then `chgB_realizeT`-style (CostRun 746).

### 4.3 Wiring and clean cutover
* `RecBadMass.recBadAvg_of_parts` with `hB := recHitBAvg_zero hleaf`.
* Security:
  * `recBadCap` drops `(2 * decHitBTau + recConv)`.
  * `decHitBTau` goes.
  * The debt structure `XmssQrpmDebts` becomes empty (its only field is `decHitB`, line 383), so it is deleted and `winProb_le_qrpmBound` takes `hleaf`.
  * The unconditional `leanXmss_qrpm_security := fun q A hq hs ↦ (winProb_le_winProb_refuse A).trans (… (refuse A) (isChargeBound_refuse hq) (isChargeBound_refuse hs) (noLeafReuse_refuse A))`, with the `q ≤ 2^64` split as at 849-856.
  * The debts table and docstring are updated.
* Delete `Assembly/DecHitB.lean` and `Assembly/RecHitB.lean` (their only consumer is Security's `decHitB`; `recHitBAvg_of_dec` goes with them). Update `Quantum.lean` (imports 84, 87) and `check-all.sh`. Add a §9 entry in xmss-qrpm-design.
* Stays as is:
  * Top-label re-runs are same-label: RecHitA via RecOffDecHit's persistence (`decHitAvg_goodL`, 2^-74, plus `recConv`).
  * Failed top searches go through CwReFail's static failed-search fraction (`CwReView`).
  * (C) shrinks both to top labels but does not delete them; that would need (A) on top (§2.4).

### 4.4 Effort and slices
* `Quantum/Xmss/NoReuse.lean`: 450-800 lines (normalization, charges, `winProb` inequality).
* `Assembly/NoReuse.lean`: 550-750 lines (charge transport, budget lemma, `NRInv` steps, `recHitBPre_eq_zero`).
* Wiring and deletions: 100-200 lines.
* Total about 1100-1700 lines. The first two files are independent and can run in parallel; the wiring comes after.

Compared with (A): about 2500-3500 lines, and (A) still leaves RecHitB without (C) or IncAvg.

### 4.5 Risks
1. The G0 inequality needs a `≤` version of run induction with branch sums. There is no existing helper, only the shape of `run_branch_apply_eq_of_forallQueries`. The refused command must reproduce the query's register typing (relabel `ℓ` to `Out × E`, as `signTree` does at `Game.lean:178`, with the response `⟨ULift.up none, l.1.symm⟩` as `challenge` builds at 190).
2. Top-label determinism holds only after `realizeT` (fixed `v`). The template-level reveal results are arbitrary, so it needs a moded `ok`, not a syntactic charge.
3. Kernel traps:
   * `botRevCharge`'s `∃ m, … ∈ T` and any `∃ lab : RLabel` test must use `@ite _ _ (Classical.propDecidable _)` or the `classical` tactic (plan trap at line 45).
   * Count labels by filtering the `Finset T`, never `univ`.
   * Wrap set membership in named predicates (plan trap at line 44).
4. Coordination: peers DecHitRun and RecHitB are working on DecHitB and RecHitB, which (C) deletes. Main should stop or redirect them. CwReFail is unaffected.
5. `trialOf trialUpd c` gives the trial only up to its rate's digest (`trialUpd_inj`). `not_recHitB_of_nrInv` only needs `t.l`, `t.e`, `t.x`, which `trialUpd` fixes.

## 5. Answers in brief
* **Is "cached = real" exact?**
  * At G0 per φ: yes, trivially (φ is a fixed classical permutation, the signer's calls are classical `callBasis`, the runtime state is `Unit`).
  * After lazy sampling: yes by replay or persistence, on `TrialsOff` tables only.
  * The cheapest insertion is at `runtimeR`, with the reveal port's returned memory as the cache. But the `Selections` cache is exact only with one label per key, i.e. under (C).
* **Is the current charge two-directional?** No. Re-runs pay the cross term's recorded-flip mass `p` through the linear `(1+1/s)·pRW`. The sound one-directional bound (√ form, `p ≤ w + m`) exists but is √-type per classical read and too expensive. A linear charge on the outside-BadR mass only is false.
* **Does either fix delete `CwReView` / RecHitA re-grind charges?**
  * (A), with one label per key: yes, both.
  * (B): neither.
  * (C): deletes RecHitB and DecHitB (the `decHitB` debt) and shrinks `CwReView`/RecHitA to top labels, which the committed CwReFail and RecOffDecHit bounds already cover.

## 6. Grep list of per-component lemmas (for (A))
| File | Families |
|---|---|
| Template | `disc_signLayerT`/`signT`/`challengeT`/`prefixT`/`gameT`, `viewBy(On)_gameT` |
| GameTCalls | `hp_*`, `keepsLab_*`, `chg_*`, `forallQueries_gameT`, `hinv_gameT` |
| CostRun | `chgB_*` |
| CwReFail | `progsC_*`, `sRest_*` |
| CwRec | `cIdle_*`, `calls_prefixT`, `modedP_grindR` |
| CwRev | `progsK_*` |
| EncPorts | `progsIn_prefixT` |
| EncRefined | `tFreeH_*`, `modedEH_grindR` |
| GameT | `readsTo_grindR` |
| HwHeads | `hh_*` |
| KeyLazy | `krel_*` |
| MassesR0 | `hR_gameT` |
| PrefixRun | `det_grindR`, `ht₂_prefixT` |
| ProgSafe | `hb_*` |
| ProgView | `progsIn_*` |
| RecOffDecHit | `dIdle_*`, `dwModedP_grindR` |
| RecordDrop | `dropRec_*`, `readsRel_grindR` |
| RestMass | `chg_prefixT_of_gameT`, `hN_readRec_prefixT`, `hR_prefixT` |
| TrialSource | `tFree_*`, `modedE_grindR` |
| GradedMasked | `hp_prefixT` |
