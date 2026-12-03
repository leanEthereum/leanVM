# Randomizer bases R0 across the leanXMSS QRPM chain: decision

Scope: how `R0(l, e, M) = trunc128 (rate + h cap)` of the one-block input `P ‖ A_rnd(l,e) ‖ S ‖ M` (`HonestTable.randomizerBase`, HonestTable.lean:471-473) is handled from G0 to the event bound. Design only; nothing in Lean was edited or built. Code was read at HEAD `b446c84e8` plus the working tree (Security.lean is modified there and is cited at its working-tree lines). Claims marked [INFERENCE] are arithmetic or design claims that no Lean check backs.

## 0. Decision

**Route A (lazy reveal), with eager hardwiring in runtime 1 and a partial h-exchange:**

1. Runtime 1 hardwires the R0 paths (k at the S-keyed first block, k' at its rate, h at its capacity) of **every** label, so `Lt L` is the read table of a full honest computation. This is eager.
2. Runtime 2 never programs or reads an R0 path cell. The template has no `rbase`. R0 is a **hidden value**: a coordinate `.inr lab` of the hidden index `HPos := ValPos ⊕ RLabel`. A signing request reveals it through the template's existing reveal port, and grinding starts from the revealed value.
3. Reparametrization: SchemeSplit, then the R0 stages, then Reparam.
   - R0 stages: k-stage over all labels; k'-stage over all labels, guarded by global rate injectivity (static, bounded by averaging over π); a **partial** h-stage that exchanges only at *first* labels (labels whose capacity no smaller label shares).
   - The k- and k'-slots and the scheme seed `S` are hidden and never revealed. The R0 coordinate of a label is `trunc128` of its h-slot.
4. The collision term over all messages is not static. It becomes the adaptive event "a revealed label is not first", of probability at most `2^33 · |J|/|Z| = 2^-191`. A **mismatch lemma** pays for it: two realizations of the template that agree off a set of coordinates.

Rejected, in brief:
- **(B)**, the template reading R0 from runtime 2's database: an R0 cell is hidden and never hardwired, so Graded's read mass charges the full trace per read (`hiddenMass` at read ports, Kraus.lean:326-330; Graded.lean:28-31). That makes `ν ≥ 2^33`. The read positions also depend on `S`, which would have to become public.
- **(C)**, runtime 2 starting with the R0 paths hardwired: its initial table depends on `S`, both through the positions and through the values. That breaks the S-averaging of the S-keyed keygen cells (param, chain starts), which are hidden in runtime 2.
- **Coins and CoinStage with public R0**: CoinStage's terms `|J|²G/|Z|` and `|A⊕J|²(G+1)/|Z|` (CoinStage.lean:1043-1066) are about `2^68` at `|J| = 2^288`, so the bound is vacuous.
  - CoinPath's public-coin multiplicity is `|J|·κ` seeds per cell (CoinPath.lean:20-23), giving a mass of `2^288·9/2^256 ≈ 2^35`, also vacuous.
  - No static reparametrization can make **all-label** R0 values independent uniform. The real table has about `2^63` pairs with a shared final capacity, and each such pair satisfies `R0(M) ⊕ R0(M') = trunc128(p1(M) ⊕ p1(M'))`, which depends on S. So problem 2 is intrinsic to `rbase` in `Pub`.

## 1. Answers to the questions posed

- **Are R0 values reparametrizable as V coordinates without the all-messages collision term?** Yes, through the partial h-stage, which exchanges `h` only at first labels; it is injective by construction, so the bijection has no collision guard. Non-first labels get a pad coordinate. The `|J|²` term turns into a per-reveal probability `|J|/|Z| = 2^-224`, paid adaptively (§6).
- **Can V be indexed by cells?** No. R0 cells depend on `S`, `κ` and `κ'`, which are hidden, and a reveal's set `T` must be computed by the template from public data and revealed values (Template's `revealThen`, `Disc`). Capacities also collide, so a cell would not name a label's value.
- **Can the good set be adaptive?** It stays static: a `Prop` on the padded table, as in Masses' `uavg_le_of_injOn`, Masses.lean:378-386. The adaptive part is the set `B` of non-first labels. That set is a function of the table, and the probability of revealing a label in `B` is averaged in the template world, whose run does not depend on `κ'` (§6).
- **Problem 4 (Coins):** confirmed, the coins are dropped. R0 path cells are ordinary hidden cells of `Lt`. CoinsEvent's decision stands, except that R0 now comes from a reveal port instead of from `pub`.
- **Problem 5 (Disclose):** R0 values are hidden *values* with `D (.inr lab) = Digest`. `ViewByOn`, `Disc` and `viewByOn_gameT` are generic in `S` and `D` (Template.lean:1304-1322), so they carry over unchanged.

## 2. Template change (Template.lean)

```lean
/-- A randomizer-base label: a bottom key with a request message, or a top key with a bottom root. -/
abbrev RLabel : Type := (KeyIndex × Message) ⊕ (KeyIndex × Digest)
def RLabel.layer : RLabel → Layer | .inl _ => bottomLayer | .inr _ => topLayer
def RLabel.key : RLabel → KeyIndex | .inl (e, _) => e | .inr (e, _) => e
def RLabel.msg : RLabel → HashInput
  | .inl (_, m) => littleEndianBytes 32 m | .inr (_, d) => littleEndianBytes 16 d
/-- Hidden coordinates: honest 128-bit values and randomizer bases. -/
abbrev HPos : Type := ValPos ⊕ RLabel
abbrev XD : HPos → Type := fun _ ↦ Digest
structure Pub where  -- `rbase` removed
  param : PublicParameter
  perm : Equiv.Perm (X × Z)
  keys : SpongeKeys X Z
def pubOf (L : HonestTable) : Pub := ⟨L.param, L.perm, L.keys⟩
def valueAt (L : HonestTable) : HPos → Digest :=
  Sum.elim (valuePos L) fun lab ↦ L.randomizerBase lab.layer lab.key lab.msg
```

Here `valuePos` is the current `valueAt`, renamed. `|RLabel| = 2^288 + 2^160 ≈ 2^288`.

- `signLayerT pub B (lab : RLabel)` replaces its `(l, e, message)` arguments with `lab`:

  ```lean
  revealThen goodAll {.inr lab} fun r ↦
    (readLiftQ goodAll (grindR M upd pub B lab.layer lab.key lab.msg (extendVals r.1 (.inr lab))
       randomizerAttemptLimit 0)).bind fun g ↦ …   -- then as now
  ```

  "As now" means the reveal of `layerNeed …` and the programs. `layerNeed`, `slotNeed` and `rootPos` are mapped into `HPos` by `.inl`.
- `signT` (Template.lean:1183-1196) passes `.inl (keyIndexOnLayer r.leafIndex bottomLayer, r.message)` for the bottom layer and `.inr (keyIndexOnLayer r.leafIndex topLayer, f (.inl (tpos bottomLayer layerHeight …)))` for the top layer.
- Ports are unchanged: `tmplSpec X Z HPos XD M goodAll`.
- `disc_signLayerT`: the new reveal is one more `disc_revealThen`. `viewByOn_gameT` is unchanged.
- The memory becomes `Finset HPos × Selections`. This affects Security's `Mem`, `memDecEq` and `m0R`; GameT's `DropRec HPos`; RecordDrop; EndReads; and Masses (`ValPos → Digest` becomes `HPos → Digest`).
- GameT: `signLayerD` and `signLayerR` (GameT.lean:656-675) take the base from `v (.inr lab)` instead of `pub.rbase`. `gameReadsT` (GameT.lean:778-780) then reads `pub` only through `pub.perm` and `pub.param` (`noKey`, `pkOf`, `grindR`).
- Reparam: `pubOf_eq : pubOf L = xPub (wOf L) L.keys.1` (it was Reparam.lean:1371-1373, with `rbase`).

## 3. Runtime 1's table and `readsT`

**`full`** is a new module, `Assembly/FullTable.lean`:

```lean
noncomputable def tabulate {ι β} [Fintype ι] (f : ι → OracleComp HashSpec β) : OracleComp HashSpec (ι → β)
  -- over (Finset.univ : Finset ι).toList; honestEval of it: values pointwise, reads concatenated
noncomputable def fullComp (S0 : MasterSeed) : OracleComp HashSpec (PublicParameter × (HPos → Digest)) := do
  let S ← hash (seedTag ++ littleEndianBytes 32 S0)
  let P ← digest (thInput 0 (keygenDomainFields .parameter) (littleEndianBytes 32 S))
  let v ← tabulate fun p : HPos ↦ match p with
    | .inl q => honestValue P S q      -- chain value by walking from the chain start; tree value by recursion
    | .inr lab => digest (rbInput lab P S)
  pure (P, v)
def fullHw (L : HonestTable) : Hw X Z := readsHw (honestEval L.keys L.perm (fullComp L.masterSeed)).2
```

**Facts:**
- `(honestEval L.keys L.perm (fullComp L.masterSeed)).1 = (L.param, valueAt L)`, by `honestEval_congr` and HonestTable's definitions.
- `tableLe : HwLe (tableHw L) (fullHw L)`. `tableHw` (GameT.lean:589-592) holds the path cells of every slot in `progSet`, and `fullComp` hashes every slot's honest input `slotInput (pubOf L) s (valuePos L)`.
- `fullHw L` also contains the S0 path, the param path, every chain-start path (`csInput`), and the R0 path of every label.

**`readsT`** is restated as an equality, with `Lt := fullHw` and memory `Unit`:

```lean
readsT : winProb keccakStateEquiv A = uavg (fun L ↦ (spongeHardwiredReadRuntime X Z (fullHw L) ()).evalDistMap
  .instruments (gameReadsT Unit (pubOf L) (valueAt L) A) (SubState.basis ()) winObs {true})
```

Proof:
1. `qrpm_game_eq_reads` (GameReads.lean:1052), with `M := Unit`.
2. For each `(S0, π, t)`, `evalDistMap_gameReads_eq_gameReadsT` (GameT.lean:1242-1248), restated for the `HPos` values, at `L = ⟨t, π, S0⟩`. Against honest functions both programs return `L.signature`.
3. `gameReadsT Unit (pubOf L) v A = yT π (honestEval t π (fullComp S0))`, where `yT π b := gameReadsT Unit ⟨b.1.1, π, k₀⟩ b.1.2 A`. This needs a lemma `gameReadsT_keys` (`pub.keys` is unused) and the fact above about the result of `fullComp`.
4. `spongeEvalDistMap_eq_avg_runtime1` (TableLaw.lean:609-619) with `x := fullComp S0`.
5. Reindex with `tableSplit`, with named summands as in TableComp to avoid the kernel traps.

`p1S5` and `winProb_eq_uavg` become unnecessary for this step.

- `dropsTo` / `p1T_eq_p1K`: unchanged, through `ProgsOf.mono tableLe` (Security.lean:529-536).
- `recordDrop` / `p1K_eq_p1R`: unchanged, with `HPos`.

## 4. The reparametrization

Composition: `schemeSplit`, then the R0 stages, then Reparam. The R0 stages rework CoinStage into `Hybrid/R0Stage.lean`, with `J := RLabel` and `cell := rbCell lab` (CoinStage.lean:706-714).

- **k-stage** (CoinStage's `stageK`, all labels). It needs `hcell`: the map `(S, lab) ↦ rbCell` is injective, since the inputs are one block (32- or 16-byte messages, under the 72-byte bound) and the tweak fields differ by layer. The k-slots `κ : RLabel → Z` take `k(rbCell lab P S)`.
- **k'-stage** (`stageK'`, all labels, guarded by `RateInj`). It holds on the static good set. The bound is `|J|²/|X|` by **averaging over π**.
  - Do not use `card_mul_sum_not_injective_rateOf_le` (CoinStage.lean:207): it uses `rateCount ≤ G` and gives `|J|²G/|Z| ≈ 2^68`.
  - New lemma: for `a ≠ b` in `X × Z`, `|X| · #{π | (π a).1 = (π b).1} ≤ |Perm|`, from PermTail's `card_filter_mem_mul_le` (PermTail.lean:40).
  - The k'-slots `κ'` take `k'(rate)`.
- **h-stage, partial** (new `stageNOn`, generalizing SchemeSplit's `stageN`):
  - The first labels are `First w a := ∀ b, ord b < ord a → posH w b ≠ posH w a`, with `ord := Fintype.equivFin RLabel`. The set `First w` depends only on preserved data (π, P, S, κ, κ'), so `fiberEquiv` applies.
  - `xchOn`: for `a` in `First w`, the cell `posH w a` takes the slot value and the slot takes `shH w a + h (posH w a)`. Other slots stay. There is no injectivity guard.
  - **R0 coordinate:** `r0Coord a := trunc128 (h-slot a)`. The remaining 960 bits of the slot are hidden pad.
- **Coordinates after composition.** Public `P` holds the parameter slot, `π`, the keys `(h'', k, k')` with junk at the R0 cells, and Reparam's `w`. The revealed part is `V = HPos → Digest`: Reparam's outputs on `xI`, chain starts from SchemeSplit's stage-B pads, and `r0Coord` on `.inr`. In Reparam's terms `.inr` positions are pad positions ("elsewhere read from the pad", Reparam.lean:13-16). The never-revealed part is `K = MasterSeed × (RLabel → Z) × (RLabel → Z) × pads`.
- **On the static good set `G`**, the realized games differ only at non-first labels:
  - `valueAt L (.inr lab) = (e L).2 (.inr lab)` for every first label `lab`;
  - `e` is injective on `G`;
  - the template run is `realizeT v (gameT … p A)`, which ignores `K`.
- **The static good set `G`** is Reparam's `XGood` together with the following:
  - SchemeSplit's good set;
  - `RateInj` over `RLabel`;
  - R0 capacities avoid SchemeSplit's capacities `posOf` (A × J);
  - R0 capacities avoid Reparam's output capacities `xI` and the leaves' intermediate h-cells;
  - R0 rates avoid the other paths' k'-cells.
- **Non-first labels:** `B L := {lab | ∃ lab', ord lab' < ord lab ∧ r0Cap L lab' = r0Cap L lab}`, with `r0Cap L lab := capOf L.keys.2.1 L.keys.2.2 L.perm (rbCell lab L.param L.seed)`. It is defined on the table and equals the stage's non-first set on `G`.
- **Optional, recommended (observed gap):** run the k- and k'-stages over `A ⊕ RLabel`, where `A` is the param and chain-start blocks. SchemeSplit bounds only the `seedKeyCells` k-mass (SchemeSplit.lean:961-986). Disclose's k'/h bounds need a hidden k-value (Disclose.lean:30-36), and the S-keyed keygen paths' k-values are public. With hidden slots their k'/h masses become `|A|·G/|Z| ≈ 2^-470` per call.

## 5. Hidden sets and `covers`

```lean
def r0K  (L) : Set X := Set.range fun lab ↦ rbCell lab L.param L.seed              -- ⊆ seedKeyCells L.seed (View.lean:468)
def r0K' (L) : Set X := Set.range fun lab ↦ rateOf L.keys.2.1 L.perm (rbCell lab L.param L.seed)
def r0H  (L) : Set Z := Set.range fun lab ↦ r0Cap L lab
-- seedK/seedK'/seedH: the S0, param and chain-start paths (blocks ⊆ seedCells S0 ∪ seedKeyCells S)
covers : ∀ L, Covers (fullHw L) (pathH L ∪ seedH L ∪ r0H L) (pathK L ∪ seedK L ∪ r0K L) (pathK' L ∪ seedK' L ∪ r0K' L)
```

Proof: every read of `fullComp` is a cell of a slot path, a seed or param or chain-start path, or an R0 path. This is `covers_of_progs` (Masses.lean:458-463), widened from "a path cell" to "a path cell or a cell in E".

**Challenger reads never hit `r0K` or `seedK`** (domain separation):
- trial blocks are message-domain;
- verification blocks are message, chain, leaf or node domain;
- `Lt` holds no message-domain cell.

## 6. The mismatch (adaptive non-first labels)

**Lemma (new, Hybrid/Mismatch.lean, generic).** Take hidden values `v, v'` that agree off the coordinates `.inr '' B`, a port mass `w` (`spongeMass` or `readMass`) with at most `N` calls of its ports, and the realized template run in `runtimeR`. Then

```
totalWeight w (realizeT v (gameT p A)) ρ ≤ totalWeight w (realizeT v' (gameT p A)) ρ + N · revW B (realizeT v' (gameT p A)) ρ
```

where `revW B y` is the total trace of the record calls of `y` whose set meets `.inr '' B`. The proof has two parts:
- On register states whose label avoids `B`, the call inputs agree. This is `ViewBy` (`queryWeight_eq_of_lazy`) with `T := univ \ .inr '' B`.
- Labels grow only at record calls and trace does not increase, so the trace of label-meets-`B` states at any call is at most `revW`.

**Averaging `revW`.** The template run at `(p, v)` ignores `κ'`, and `B` depends on `κ'` through `r0Cap = p2 + κ'`. So for each record of `.inr lab`, `Pr_κ'[lab ∈ B] ≤ |J|/|Z|`. There are at most `2·lifetime` R0 reveals, two per request. Hence `uavg revW ≤ 2^33 · 2^288/2^512 = 2^-191`. [INFERENCE: the count of R0 records is bounded by the sign charge.]

Consumers:
- Masses' `hgame` (Masses.lean:488-489 and its siblings) is an equality. It becomes `f t ≤ g (e t) + N·revW`, so `hfg` of `uavg_le_of_injOn` is used as an inequality with `V' := V × K`, and the R0 and seed sources sum over `K`.
- `clsTotal` absorbs `4·clsCap·2^-191 ≈ 2^-122.3`.

Rejected alternative: halting the game at a non-first reveal. `IFreeM.substitute` cannot abort, and a challenger that depends on `B` makes the run depend on `κ'`.

## 7. Masses at Keccak sizes

Sizes: `|X| = 2^1088`, `|Z| = 2^512`, `|S| = 2^256`, `|J| ≈ 2^288`, `G = 18` (`PermGood π 18`), `|A| ≈ 2^37.9`, `|xI| ≈ 2^39.5`, `clsCap ≈ 2^66.66`. There are 6q sponge calls.

| Family | Per adversary sponge call | Per challenger read | Source |
|---|---|---|---|
| S-keyed k-cells (`r0K`, param, chain starts) | `2^-256` | `0` (domain separation) | `S ∈ K` never revealed; `sum_indicator_seedKeyCells` (View.lean:388) |
| R0 rates `r0K'` | `|J|·G/|Z| = 2^-219.8` | `2^-219.8` | hidden `κ_lab`; `PermGood.rate` (Database.lean:90) |
| R0 capacities `r0H` | `|J|/|Z| = 2^-224` | `2^-224` | hidden `κ'_lab` |
| Mismatch (§6) | `2^-191` | `2^-191` | `revW` |
| R0 static bad fraction | `≈ 2^-184` | `≈ 2^-184` | see the breakdown below |
| Per-call total for R0 | `≈ 2^-183.9` | `≈ 2^-183.9` | |

The static bad fraction is charged once per call by Masses' `N·bad`. It breaks down as:
- `xI × J` capacities: `2^-184.5`;
- `A × J` capacities: `2^-186.1`;
- leaf intermediate h-cells: `2^-189.2`;
- rates: `2^-512`.

**Security constants (working tree, Security.lean:400-412).**
- **`kappaS`.** It is currently `2^-128 + 2^-200`, which is too small: the mismatch alone is `2^-191`. Set it to `2^-128 + 2^-180`.
- **`kappaR`.** It is currently `2^-300`, which this route cannot meet: R0 alone costs `2^-184` per read.
  - Set it to `2^-180`. Then `√(clsCap·κR) ≈ 2^-56.7`, so `hybTerm ≈ 12q·2^-64 + 2^-56.7`.
  - Separate observation, not R0: verification reads hitting undisclosed 128-bit values cost about `2^-128` per read, so `hybRead`'s per-read `κ` must be split by read class in any case.
- **Optional refinement.** Pay the static bad fraction once, in `P`, rather than per call. Use a variant of `uavg_win_runtime1R_le_graded_total` that masks the masses by `G` (`c := 0` off `G` in `uavg_le_of_injOn`) and adds `[θ ∉ G]`.
  - The slack then drops to `2^-190` and the read part to `√(clsCap·2^-190) ≈ 2^-61.7`.
  - `P` gains `2^-184`.

## 8. Per-debt statements (Security.lean working tree, lines 428-489)

- **`Lt := fullHw`.** `tableLe` becomes a theorem (§3).
- **`readsT`.** The equality in §3; it becomes a theorem.
- **`covers`.** §5, with `Hh := pathH ∪ seedH ∪ r0H` and likewise for `Hk` and `Hk'`.
- **`hybSponge`.** `uavg (totalWeight (spongeMass …) (gameR A L)) ≤ 6q · kappaS`, with `kappaS = 2^-128 + 2^-180`. It is assembled as follows:
  - Masses (§7);
  - Disclose `2^-128` for the 128-bit k-cells;
  - the mismatch lemma;
  - the R0 and seed sources over `K`.
- **`hybRead`.** `≤ clsCap · kappaR`. The R0 share is `2^-183.9` per read; set `kappaR` with the class split noted in §7.
- **`endReads`, `advCalls`, `progCalls`.** Unchanged; the event bound runs on the real `gameR`.
- **`clsCalls`.** Unchanged in statement. The R0 reveals add `2·lifetime` record calls, well within `2·progCap`.
- **`clsTotal`.** EncCost's recorded-cell mass `P ≤ T·2^-96` needs `v (.inr lab)` unrevealed before the request. `ViewBy` gives this, because the R0 reveal precedes grinding. Add the mismatch, at most `2^-122`.
- **Removed from the design:** `Pub.rbase`; CoinStage's public `pubR0`.

## 9. Modules that become unused

- **Unused:** `Hybrid/Coins.lean`, `Hybrid/CoinsHiding.lean` (also drop Security's import of it), `Hybrid/CoinPath.lean`, `Assembly/CoinsEvent.lean`.
- **RecordPorts' coin declarations:** `krausWeight_le_coinMass_extend` (RecordPorts.lean:194), `sqrt_win_runtime1_extend_le_coins` (238), `uavg_win_runtime1_extend_le_coins` (266), `runtime2CoinsR` (328), `sqrt_win_runtime1R_le_coins` (344), `uavg_win_runtime1R_le_coins` (357). After removing them, RecordPorts no longer imports Coins; its non-coin declarations (`runtime1R`, `sqrt_win_runtime1R_le`, the event bound) stay.
- **CoinStage.** It is superseded by `R0Stage`. Kept: `stageN_spec`, the generic counts, the `shuf*` maps, `posK`, `posK'`, `posH`, `shH`, `stageK`, `stageK'`, `rbInput`, `rbCell`. Replaced: `stageH`, `CPub`, `CollGood`, `coinGood`, `coinGood_frac_le`, `pubR0`, `randomizerBase_eq_pubR0`, `coinSplit`.
- **Also replaced:** Template's `rbase`; Reparam's `pubOf_eq`; GameT's use of `pub.rbase`.

## 10. Order of slices

1. **R0a (types).** Template (`RLabel`, `HPos`, `Pub`, `signLayerT`, `signT`, `valueAt`); GameT (`signLayerD`, `signLayerR`, `gameReadsT`, `evalDistMap_*`, `DropRec HPos`); RecordDrop; EndReads; Reparam's `pubOf_eq`; Security's `Mem`. Everything else rebuilds on it.
2. **R0b (FullTable).** `tabulate`, `fullComp`, its result lemma, `tableLe`, and `readsT` as an equality. Depends on R0a.
3. **R0c (R0Stage)**, over abstract types first, following the kernel traps in the qrpm plan. `stageNOn` and `xchOn`; the k, k' and partial h stages over `RLabel` (optionally over `A ⊕ RLabel`); the π-averaged rate lemma; the static bad fraction; the coordinate facts on `G`. Can run in parallel with R0a.
4. **R0d (Mismatch).** The generic lemma and the `revW` average. Depends on R0a.
5. **R0e (Masses).** `covers` with the R0 and seed families; sources over `K`; `hgame` turned into an inequality; composition with Reparam (`.inr` as pad positions). Depends on R0c and R0d.
6. **R0f (Security).** Constants (`kappaS`, `kappaR`), debts restated, coin imports dropped. Optionally the masked graded lemma.
7. **Cleanup.** Delete the modules in §9 and update `Quantum.lean`, check-all and CI.

## 11. Risks

- Masses' specialization to `ValPos → Digest` must be generalized to `HPos` and `K`.
- `Finset HPos` memory may raise the instance-search size; keep it as `memDecEq` does.
- `tabulate` over `RLabel` (`2^288` elements) is a term only. Never let `Finset.univ.toList` or `mem_univ` reduce (qrpm plan, traps).
- `revW`'s bound needs the count of `.inr` record calls (sign charges) as an `IsChargeBound` on record ports with `.inr` sets.
