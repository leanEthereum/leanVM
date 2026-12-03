# leanSPHINCS in the QRPM on the leanXMSS machinery: slice plan v2

Project `formal/quantum/`. Read-only study (five scout passes over all 102 modules of `Quantum/Xmss/**`, `Quantum/Sponge/Oracle/Hardwired/**`, `Quantum/Sponge/Target.lean`; scout transcripts: internal working notes, not included). No `.lean` file was edited. Line numbers are `formal/quantum/`-relative at HEAD. Sizes are estimates [INFERENCE]; numbers marked "computed" were evaluated in Python, not proved.

This supersedes [sphincs-qrpm-design.md](sphincs-qrpm-design.md) §4 (slices SP1-SP7, P0) and fixes its §0/§3 bound shape. Its §2 (coverage predicate, Half event, route A/B) stays valid; SP2 (`Quantum/Sphincs/Keccak.lean`) and SP4a (`Quantum/Sphincs/Coverage.lean`) are committed and reused as is.

## 0. Decisions

1. **Parallel SPHINCS modules that instantiate the generic lemmas; no scheme interface over the XMSS template/runtimeR/assembly.** The generic layer already exists and is parametric in the right things (`S`, `D`, memory `M`, event/Bad set, `X`, `Z`): `Template.lean:1-985`, `ViewBy`, `Kraus`, `Graded`, `Mismatch`, `RecordPorts`, `Runtime1`, `Hardwired/*`, `EndReads.lean:410-1312`, `WinDecomp` engine, `CostJoint`, `ReadCost`. What is XMSS-specific is the per-component invariants proved by induction over the concrete template program (`signT`/`signLayerT`/`grindR`, `Template.lean:1272-1382`): the 22 `*_signT` lemma families ([rerun-design.md](rerun-design.md) §2.3, §6). A scheme interface would export exactly those families as obligations, so SPHINCS would prove the same amount of Lean, while the pinned 88k-line XMSS proof would have to be re-proved against the interface. SPHINCS's signer is also structurally different (no labels/R0, PRF_msg + programmed H_msg, FORS opening, three layers, digest policy for the stream), so the interface would be wide and leaky. Kernel traps at Keccak sizes (qrpm-plan "Kernel traps") also favour concrete instances.
2. **Two targeted generalizations with XMSS migration (clean cutover), in P0:** (a) the quantum SUF-CMA game and statement over `Common.SufCma.Scheme` (both statements are instances: `Statement/LeanXmss.lean:472-481`, `Statement/LeanSphincs.lean:846-854`), so both theorems are instances of one `QuantumStronglyUnforgeable`; (b) extraction of the generic islands that sit inside XMSS-instantiated files into `Quantum/Sig/*` (namespace `Quantum.Sig`), plus small in-place parameter generalizations (R0Stage's Pub type and 128/960 split, CostJoint's `ρ_c` constants, `CostRun.totalWeight_calls_le`, GameCongr's combinators, CostLift's selection keys). Reason for (b): otherwise every SPHINCS module imports the XMSS chain to reach a generic lemma (CwRec's generic half lives in a file that imports the XMSS template and Bad), and the generic theory stays under misleading `Quantum.Xmss` names.
3. **No signer cache, no NoReuse transformation.** Repeated messages re-run the deterministic template signer (re-reveal is idempotent, re-programming is free by ProgSafe, re-grinds are XMSS's top-layer re-grinds). RecHitB vanishes by a provenance invariant (each WOTS key has one fixed message), not by refusing requests (§3.1).
4. **R0's role moves to `R(M) = PRF_msg`.** XMSS's per-label hidden PRF value R0 (R0Stage + Mismatch, labels `(key, message)`) becomes SPHINCS's per-message randomizer `R(M)` (labels `Message`). WOTS+C trials become keyed by the hidden message `M_K` (a FORS key or tree root, an ordinary hidden value position) instead of a hidden base (§3.2).
5. **H_msg is programmed, not read**: its two outputs are hidden coordinates (a second stage keyed by the hidden `R(M)`, "DigestStage"), which makes the stream re-indexing a statement about template coordinates (§3.4).
6. **FORS coverage enters the event bound as a static set from a presampled stream (route A).** One template parametrized by a *digest policy* `pol`: `msgPol` (digest coordinate per message; used on the hybrid side, where values come from the table) and `strPol` (the `j`-th distinct message uses stream coordinate `j`; used on the event side). A generic lazy-sampling theorem for template programs proves equal win laws. Consequence: **the SPHINCS event side is stated over template data `(p : Pub) (v : HPos → XD)`, not over an honest table `L`** (XMSS states it over `L`: `BadR L progCap`, `GoodL L`).
7. **`Bad = HwTargetBad (Struct ∪ Enc) ∪ CovBad`**: Struct and Enc reuse XMSS's singleton-target API unchanged (`Events.lean:295-644`); coverage is a separate up-closed component with its own counts (no `TargetSetBad` migration of XMSS, whose Bad-membership proofs are kernel-fragile).

## 1. Module classification

Class: **a** reuse as is (move to `Quantum/Sig` in P0 where marked "x"); **b** generic after a parameter change (parameter named); **c** XMSS-specific, SPHINCS counterpart (slice id, §5). Splits give the generic line ranges.

### 1.1 `Quantum/Sponge/Oracle/Hardwired/*`, `Quantum/Sponge/Target.lean`

| module | class | evidence | SPHINCS action |
|---|---|---|---|
| Average | a | `:39` overwrite, `:227` `evalDistMap_hwBlock`, `:246` lifting; finite `X Z M`, `W` | reuse |
| Classical | a | `:42` `clsMap`, `:381,394` read Kraus, `:473,501`; arbitrary `HwRead X Z M` incl. `upd` | reuse |
| DecUniform | a | `:57` generic, `:122` `hwDecProj`, `:430,451` commutation, `:608` uniformity | reuse (SP-PF2, SP-RO) |
| Event | a | `:260` arbitrary event projector, `:521,614` runtime bounds | reuse |
| Mixed | a | `:105-107` arbitrary runtime/projector/grade, `:119,256` | reuse |
| Persistence | a | `:135` `OnCell`, `:154` `NotProgAt`, `:237,272`, `:1158-1235` | reuse for re-grinds (needs "no program at a trial cell": SP-PF2) |
| Potential | a | `:98` `OneCellLipschitz`, `:294,341` | reuse |
| Read | a | `:218` `flipCost`, `:269,281` | reuse |
| ReadCost | a, import-tainted | imports XMSS `:3-4` for `FlipCost.lean:96` `CellRead`, `:629-654`; `CostLift.lean:505,565-595,776-799`; `EndReads.lean:669,755` `NoBotDb/NoBot` | x: move those deps to `Quantum/Sig` (P0-M1/M3), then reuse |
| Reads | a | `:202` `withReads_hardwired_le` | reuse |
| Runtime | a | `:284` `HwReg`, `:388-406` read updates `M → Option X → M`; `M` any `Fintype` | reuse; SPHINCS `Selections` fits (finite) |
| Sponge/Target | a (singleton targets) | `:24-30` `tgt : List X → Option Y`, `:67` one target per tail | reuse for Struct/Enc; coverage via new `CovBad` (SP-COV), not a set-valued migration |

### 1.2 `Quantum/Xmss/*.lean`

| module | class | evidence | SPHINCS action |
|---|---|---|---|
| Game | b: scheme | hard-coded `sufCmaScheme` `:179,202-205`; `AdvPort :61` with `sign (r : SigningRequest)` `:65`; `QuantumStronglyUnforgeable :217` (lifetime `:219`); `winProb :209` | P0-G: `Quantum/SufCma/Game.lean` over `Scheme Seed PK SK Req Resp Forgery`, request limit, uniform `Seed`; XMSS migrated (256 `Adversary` uses in 45 files) |
| Classical | b: scheme | `:25` opens XMSS, `:122,189,232` | P0-G: `Quantum/SufCma/Classical.lean` |
| Classify | c (islands a `:64-88`, `:238-310`) | `xmssBad :345`, two layers `:356`, `layer_meet :813`, `win_imp_bad :905` assumes `NoLeafIndexReused :909` | SP-CL (classification incl. FORS/Cov, 3 layers, no reuse hypothesis) |
| EncCost | a/b/c | generic `:54-114`, `:224`, `:265-674`, `:887-939`; codeword `:116-220`; selections `:676-885` (`cwUpd :720`); `rhoCw` `:952,977` | x generic; SP-CW0 (codeword count) + SP-FC (selection flips) |
| Events | a `:1-644`; c `:646-1076` | `HwTargetBad :295`, `TgtAnti :299`, flips `:591,622`; `Selections :666` = `Layer → KeyIndex → Option (X × Digest)`; `exOf :704`; `Bad :877`; `SelectRead :1013` | x generic; SP-EV |
| FlipCost | a to `:1148`; b tail `:1149-1314` | `CellRead :86-104`, `flipCost_readH_le :784`, `flipCost_prog_le :1026` | x generic; tail in SP-FC |
| GameReads | a `:59-735`; b `:737-1068` | `readsImpl :751` (`LeanXmss.HashSpec` = `HashInput →ₒ HashOutput`, same as `Common/WithHash.lean:134`), `gameReads :879`, `qrpm_game_eq_reads :1052` | P0-G generalizes `:737-1068` over the scheme |
| HonestTable | a `:54-174`; b `:180-359`; c `:375-` | traces `:58-172`; bridge `:312-359`; table `:405`; `randomizerBase :471`; search `:483-494` | P0-G: trace + bridge to `Quantum/SufCma`; SP-HT |
| Keccak | a (concrete Keccak, shared) + c islands | `X Z :40,43`, `spongeView :180`, `out256 :261`, `trunc128 :355`; XMSS `Slot :591`, `slotOf :668`, address lemmas `:521`, `:966-1006` | already reused by `Sphincs/Keccak.lean:3,38-42`; x shared part to `Quantum/Sponge/KeccakView.lean` (P0-M1) |
| NoReuse | c | `NoLeafReuse :57`, `refuseFrom :68`, `winProb_le_winProb_refuse :380`; justified by XMSS's winning condition (`Statement/LeanXmss.lean:461,483`) | **no counterpart** (§3.1) |
| TableLaw | a `:48-410`; b `:412-635` | `tableLaw :300`; five `LeanXmss.HashSpec` adapters `:565-623` | P0-G |

### 1.3 `Quantum/Xmss/Hybrid/*`

| module | class | evidence | SPHINCS action |
|---|---|---|---|
| CoinPath | a to `:300`; size tail `:301-343` | not imported by the Security chain | leave (unused by both) |
| CoinStage | a `:50-258`; c `:262-1125` | `CoinSlots`, `CTab`, `CPub :267-286`, `coinSplit :486`; R0Stage relies on `CPub`, `RateInj` | x generic part; SP-RS consumes `CPub`-style public parts |
| Coins | a | `runtime2Coins :112`; imported by `GameR.lean:12` (via CoinsHiding) and `RecordPorts.lean:4` | x |
| CoinsHiding | a to `:997`; c `:1001-1059` | `forallQueries_suppOn` used by `EventSqrt.lean:508,523` | x generic part |
| Disclose | a `:64-695`; c `:699-868` | `Agree :70`; `ValPos :749`, `cellSrc :769`, `valuePos :787` | x; SP-SV (tail) |
| Graded | a | `:341` graded hybrid, `:1071` `portMass` | x |
| GradedMasked | a `:55-450`, `:659-700`, `:1234`; c `:456-655`, `:704-1226`, `:1241-1277` | `uavg_mask_le_of_injOn :663`; `_xmssR0 :991,1081,1139` | x generic; SP-HY |
| Kraus | a | `diagMass :43`, `:476-518` | x |
| Mismatch | a | contract `:9-38`, `:306-766`, `:770-862` | x; used by SP-RS, SP-DS |
| R0Stage | a `:53-355`; b `:359-912`; c `:916-1153` | partial exchange `:59,88`; middle abstracts `J, cell, ord` but fixes `HonestTable, CPub, MasterSeed, Digest`, 128/960 split `:470-482`; non-first `:487` | P0-M2 generalizes `:359-912` over the public type and the output split (`Digest × pad` vs `HashOutput × pad`); SP-RS, SP-DS instantiate |
| SchemeSeed | a `:33-333`; c `:337-514` | `CsIdx :343` | x; SP-SS |
| SchemeSplit | a `:38-228`; c `:232-1010` | `SeedSlots :232`, bound `:948-1010` | x; SP-SS |
| Seed | a `:50-306`; b/c `:310-1053` | `uavg :55`; `LeanXmss.HashSpec :378`; `seedZ :556` | x; SP-SV |
| SeedStage | a `:55-97`; c `:101-994` | `SeedIdx :107`, `seedKSplit :253` | x; SP-SK |
| View | a `:58-361`; c `:365-684` | `slotCells :281` | x; SP-SV |
| ViewBy | a | `Lazy :75`, `ReadMono :421`, `lazySpec :437` | x |

### 1.4 `Quantum/Xmss/Assembly/*`

| module | class | evidence | SPHINCS action |
|---|---|---|---|
| BoundValue | c (helpers `:41-51`) | `qrpmBound_le :442` | SP-BV |
| CoinsEvent | a to `:170`; c `:174-` | imports Security; not in the chain | leave |
| CostJoint | a, b: `ρ_c` constants | `2^22` at `:29,398-463` from `ρ_c ≥ 2^-21` | P0-M3 parameterizes the codeword rate; SPHINCS `2^15` |
| CostLift | b `:54-497,950-1004`; a `:501-946,1008-1105` | `liftUpd :59` fixes `Selections`; `unselL :85` | x a; P0-M3 parameterizes selection keys; SP-CR |
| CostRefined | a `:49-300`; c `:302-` | `recFlip_trial :381`, `twPR_le :764` | x; SP-CRF |
| CostRun | a `:52-71,107-150,183-421`; b `:85`; c `:425-` | `totalWeight_calls_le :85` fixes `HPos/Selections`; signer `:741-912` | x + P0-M3 generalizes `:85`; SP-CR |
| Costs | a `:430-633,936-1004`; c rest | `progCap :913` | x; SP-CO |
| CoversFull | c (b helpers `:51-93`) | `coverH/K/K' :37-43` | SP-MS2 |
| CwReFail | c with a islands `:1167-1188,1359-1604,1712-2005` | `pow_mul_card_allFail_le :1810`; modes `:57-97` | x islands; SP-CF |
| CwRec | a `:51-630,1164-1271,1854-2007`; c rest | RLabel modes `:634,801`; `cwRecView_of_revView :2265` | x; SP-CW1 |
| CwRev | a `:51-265`; b `:344-567`; c rest | `blkCnt/revPot :350-357` use RLabel; `CwReView :1634` | x; SP-CW2 |
| EncPorts | a `:61-765,974-1342`; c rest | `get : M → Selections :838` | x; SP-EP |
| EncPotential | a `:47-376,1018-1089`; c rest | `MsgAt :385`, `encPot :423` | x; SP-EP |
| EncRefined | a `:1573-1806`; b/c rest | coefficients `:1531-1545` (`β, γ ∝ 2^22`), `encE_le :2724` | x; SP-ERF |
| EndReads | a `:410-1312`; c `:53-399,1317-1337` | two-layer `selSignature :67`; `WinDecomp :1209` (arbitrary Bad) | x; SP-ER |
| EventSqrt | a `:62-625`; c `:629-994` | `verTerm :762` | x; SP-ER |
| FullTable | b `:45-91`; c `:97-` | `FullPos :103`, `fullComp :142` | SP-FT |
| GameCongr | b `:46-117`; c rest; a `:392` | `hgame_xmssR0 :426` | P0-M3 generalizes the 8 combinators; SP-RR |
| GameR | a `:55-67`; c `:75-` | `gameR :89`, `prefixR :95`, `clsCap :210`, `advEps :214` | SP-GT |
| GameT | a `:76-431`; c `:433-` | signer `:895`, honest law `:984`, `:1250` | x; SP-GT |
| GameTCalls | c (a `:1078-1113`) | `IsInput :58`, `SlotInv :68`, `chg_gameT_of_signT :1385` | SP-GTC |
| GoodTables | c | `GoodL :22` | SP-SEC |
| HTrial | a `:53-778,1097-1163`; c rest | `htrialTau :1197` | x; SP-TR |
| HwHeads | c (a `:67-119`) | `HonAt :47` | SP-CRF |
| KeyLazy | a `:55-244,1143-1197`; c rest | `HPos` from `:255`, `KRel :377` | x; SP-PS2 |
| KeysReparam | c (`:49` opening theorem parameterizable) | `r0Rate :99`, `keySplit :184` | SP-RR |
| MassSources | c | `dsrc :60`, bad fractions `:1482` | SP-MS1 |
| Masses | a `:1-428`; c `:432-` | `Sources :133`, `pathProgs :439` | x; SP-MS2 |
| MassesR0 | a `:54-135,570-637`; c rest | `RK :647` | x; SP-MS2 |
| NoReuse | a `:51-160`; c `:275-` | `not_recHitB_of_nrInv :958`, `recHitBAvg_zero :1026`, needs `NoLeafReuse` | x; SP-RB (provenance invariant only) |
| PathBad | a `:1-829`; c `:833-` | `xBlk :840` | x; SP-PB |
| PathsDisjoint | c | `PathMeet :55`, `:135` | SP-PB |
| PrefixFacts | c (helpers `:813`, `:1068-1101`) | `SignRel :729`, bottom uniqueness `:819-836`, `prefixWinFactsOff :1297` | SP-PF1 |
| PrefixRun | a `:40-63`, Hoare `:70-`; c `:422-` | `PReg :68` fixes `HPos/Selections` | P0-M4 parameterizes `PReg`; SP-PF1 |
| ProgSafe | a `:55-130`; c `:134-` | `inTable_of_layerSlots :137` | x; SP-PS1 |
| ProgView | a `:82-113,530-581`; b `:122,128`; c `:155-` | | x; SP-PS1 |
| RecBadMass | a `:64-280`; c `:291-` | `RecHit :312`, `SameGrind :338`, `RegrindSel :342`, `RecHitA :346`, `RecHitB :350` | x; SP-RB |
| RecJ | a `:1-417`; c `:418-` | | x; SP-RB |
| RecOffDecHit | c (a `:608-790`) | `TrialsOffAll :1517`, `labBlocks :1521`, `decHitAvg_goodL :1739` | x; SP-RO |
| RecordDrop | a `:41-169,303-922`; b `:173-225`; c `:229-299` | | x; SP-GT |
| RecordPorts | a | arbitrary B `:664` | x |
| Reparam | a `:1-717`; c `:721-` | `DigestFix :86`, `Outputs :121`, `xmssFix :766` | x; SP-RP |
| ReparamR0 | c | composed `e`, `hgame :750`, bad `:889` | SP-RR |
| RestMass | c | `realizeT_prefixT_congr :45` on RLabel | SP-RO |
| Runtime1 | a | `:198`, `:643` | x |
| Security | a `:91-188`; b `:235-269`; c rest | `uavg_sq_add_sqrt_le`, `uavg_ite_cost_le_add`; chain `:794`, theorem `:829` | x; SP-SEC |
| SrcBad | a `:44-370`; c `:374-` | `sBlk :383` | x; SP-PB |
| TableComp | a `:39`; c `:50-` | `winProb_eq_runtime1 :119` | P0-G generalizes; SP-GT instance |
| Template | a `:1-985`; c `:992-` | `RLabel :999`, `HPos :1017`, `Pub :1074`, `grindR :1272`, `signLayerT :1286`, `signT :1312`, `gameT :1363` | x; SP-T |
| TrialHit | a `:44-127,351-511`; b `:131-246`; c rest | `cutStep :135`, `trialBlocks :534` | x; SP-PF2 |
| TrialHitUniform | b `:29`; c rest | `decUniformHyp :47` | SP-PF2 |
| TrialSource | a `:281-417,789-1116`; c rest | `TrialBlock :436` | x; SP-TR |
| TrialsOff | a `:48-220`; c `:224-` | `TopTrialBlock :231` | x; SP-PF2 |
| WinDecomp | a `:51-483,523-560,582-1084`; b `:487-519,562-580`; c `:1089-` | Bad arbitrary `:988` | x; SP-ER |

Totals: about 25k of the 88k lines are generic islands to extract; the rest has SPHINCS counterparts estimated at 43k-65k lines (§5).

## 2. Why parallel modules (and what P0 does)

* The template's scheme part is only `Template.lean:992-1485`, but every chain module from GameTCalls to RecOffDecHit carries per-component families over that concrete program (`hp_*`, `chg_*`, `progsIn_*`, `tFree_*`, `modedE_grindR`, `cIdle_*`, `dIdle_*`, `krel_*`, `hh_*`, `hb_*`, `ht₂_signT`). They are induction proofs over `signT`; an interface cannot prove them for SPHINCS.
* The differences in §3 change the *content* of those families (labels disappear, R0 moves to H_msg's randomizer, FORS reveals, policy for digests, three layers), not only types.
* The XMSS chain is finished and pinned; P0 only moves text and adds parameters where a lemma is already generic in substance (§1 "b").
* P0 must finish before SPHINCS slices import moved names. Slices that start before (wave A) refer to generic names unqualified through `open` and the integrator re-points import/open lines after P0.

## 3. SPHINCS-specific differences and their effect on the proof

### 3.1 Stateless deterministic signer
* No counterpart of `Xmss/NoReuse.lean`: SPHINCS's winning condition (`Statement/LeanSphincs.lean:852-854`) does not reject repeated requests, and nothing needs it.
* No signature cache: the template re-runs the signer for a repeated message. Reveals are idempotent on the memory label, re-programming writes the same values (ProgSafe: free), re-grinds are XMSS's top-layer re-grinds (RecHitA/decHitA, persistence via `Persistence`/`DecUniform`). RerunDesign's cache (A) is rejected for the same reason as in XMSS (2.5-3.5k lines, removes only RecHitA/reRevW).
* **RecHitB is empty, by an invariant, not by definition.** Each WOTS key `K = (l, τ, e)` signs one fixed value `M_K = v (msgPos K)`: the FORS key of instance `τ·2^8 + e` at the bottom, the root of tree `(l-1, τ·2^8 + e)` above (`signLayer`, `signWithExpandedKey`, `Statement/LeanSphincs.lean:776-809`). So SPHINCS has no `RLabel`; the search of `K` always runs on the revealed `v (msgPos K)`. With the invariant `SelKey` ("every stored selection of `K` is a trial block of `K`'s search on `v (msgPos K)`"), `RegrindSel` (`RecBadMass.lean:342`) holds whenever `K` is selected, so `RecHitB` (`:350`) is empty and `recBadPre ≤ 2 decHitAPre + recConv + recOffPre`. This is XMSS NoReuse's `SelLab`/`TopCanon` part for all three layers, without `botRevCharge`, `botGuard` and `NoLeafReuse` (`NoReuse.lean:15-38`).
* Reveal timing: `M_K` is revealed only inside a signature that then grinds `K` (FORS key: the FORS opening of `idx`, followed by the bottom key of `idx`; tree root: the layer below's path, followed by the key above). The signer is atomic for the adversary, so between the reveal of `M_K` and the first grind of `K` there are no adversary calls.

### 3.2 WOTS+C public counter (no hidden R0)
Trial input `PK.seed ‖ ADRS_enc(K) ‖ M_K ‖ BE32(c)`, 68 bytes, one block (`Statement/LeanSphincs.lean:45-47,486-490`); codeword rate `ρ_c = 6.816·10^-5 = 2^-13.84` (computed: 64 digits in `{0..3}`, sum 128; XMSS `2^-20.0`).
* **CwRec** (unselected-key codeword-recorded mass): same reduction (recorded trial reads → blocks recorded before the disclosure + fresh leakage); the disclosure is the reveal of the value position `msgPos K`, not a `.inr lab` coordinate.
* **CwRev** (first disclosure): a block determines `(K, M, c)`, so an adversary entry matches key `K` iff `M_K = M`: mass `≤ 4 · 6q · 2^-128`, **without XMSS's `N = 2^32` factor** (XMSS `24q·2^-96`, the `R0 + c` offset). This is XMSS's dominant `√q` term (`flipMassCap ≤ 6q 2^-94 + 2^-60`, `BoundValue`), so SPHINCS's `√q` coefficient drops by about `2^16` [INFERENCE].
* **CwReFail**: a repeated disclosure of an unselected key still implies an earlier failed search; failure `(1 - ρ_c)^(2^32) = e^{-2^18.2}`; collision part with `|J| = 2^26.006` keys. Smaller than XMSS's `2^-110`.
* **RecOffDecHit**: trial family = `{blk(K, M_K, c) | c < 2^32}`, keyed by key not label; `TrialsOff` by enc-ADRS domain separation (type 7) plus path counting. Same structure, re-derived constants.
* **EncRefined/CostJoint**: the `2^22` multiplier (`ρ_c ≥ 2^-21`) becomes `2^15` (`ρ_c ≥ 2^-14`).
* **HTrial/TrialSource**: trial cells are hidden until `M_K` is revealed (2^-128 per adversary call), public after; `htrialTau` shape unchanged, `clsCap` recomputed.

### 3.3 Hidden per-message values: R(M) and the digests
* `R(M) = Trunc_16(H(SK.prf ‖ PK.seed ‖ M'))`, 93 bytes, one block, keyed by the hidden 256-bit `SK.prf` (`Statement/LeanSphincs.lean:648-651`): XMSS's R0 pattern exactly (R0Stage: k, k' over all labels, h at First labels; Mismatch for non-first labels), labels `Message` (2^256, fewer than XMSS's 2^288). Hidden coordinate `.rnd M`. Runtime 2 never touches PRF_msg cells; runtime 1 hardwires them (FullTable).
* H_msg: two one-block calls on `R ‖ PK.seed ‖ PK.root ‖ M ‖ BE32(i)` (84 bytes, `:550-557`). **Programmed at signing** (like a structural slot whose payload is `R(M)`), outputs hidden coordinates `.dig M i : HashOutput` (256 bits, `embed256` correction at the last round). 2^257 honest paths collide at capacities (2^514/2^512), so PathBad-style bijectivity fails: a second staged exchange (DigestStage), First labels by capacity, Mismatch for non-first labels (`N · 2^257/2^512` scale, negligible). New compared with R0Stage: cells keyed by a previously staged hidden coordinate (`.rnd M`) and 256-bit outputs.
* Reading H_msg like XMSS's trials (no DigestStage) was considered and rejected: the read values are database values, so the static coverage set would need a re-indexing of decompressed-table values, with no template machinery behind it.

### 3.4 FORS coverage: static target via the digest stream (route A, 2^16 loss)
* Coordinates: `HPos := ValPos ⊕ Message (.rnd) ⊕ (Message × DigestCall) (.dig) ⊕ (Fin N × DigestCall) (.str) ⊕ (Message × Fin N) (.asg, D = Unit)`, `N = signatureLimit`.
* Policies: `msgPol` reveals/programs `.dig M i`; `strPol` reads the memory label (a reveal returns the memory, `Template.lean:185-201`), takes `j` with `.asg M j` revealed or `j = #{.asg}` for a new message, reveals `{.asg M j, .str j 0, .str j 1}` and programs the digest cells with `.str j i`. Unused coordinates are pad coordinates of the reparametrization.
* **Relabel theorem** (generic, SP-SAM): for a template program, the average over uniform hidden values of the realized run equals the run against a *sampled* template runtime (a reveal samples fresh uniform values on unrevealed coordinates and stores them). SPHINCS instance (SP-ST): the two policies are related by a renaming simulation of sampled memories, so `uavg_v p2R(gameR msgPol p v) = uavg_v p2R(gameR strPol p v)` for every `p`.
* Static set `S★(v) := revealed (fun j ↦ view (v (.str j 0), v (.str j 1)))` (`Coverage.lean:180`); real disclosures `⊆ S★(v)` at every time. `E_v price(S★(v)) = expectedPrice signatureLimit ≤ rhoCov/2^128`, `rhoCov = 1.4726` (`Coverage.lean:490,507`) via fibers `2^6`, `2^240` (`Sphincs/Keccak.lean` `card_fiber_hiLeaves`, `card_fiber_loOf`).
* `CovBad p v := {D | ∃ call-0 tail t of a pair (R, M) not hardwired honest, Reaches D t y, HalfCov S★(v) (hiOf y, leavesOf y)}`. Fresh `h` fraction `≤ 2^16 · price S★(v)` (`halfCov_frac_hashOutput_le`, `Coverage.lean:171`); `k`, `k'` at capacity scale; programs add no member (honest call-0 tails become hardwired and are excluded); reads touch only `enc` slots, except the verification's two H_msg reads (priced in `verTerm`). Call 1 carries no target (the pair event is vacuous, design §2.4).
* Averaging: per `(p, v)` the event bound has `advEps(v)`; `uavg_sq_add_sqrt_le` (`Security.lean`, Jensen for `(a + √f)²`) moves the average inside.

### 3.5 Three hypertree layers, FORS, sizes
`Layer = Fin 3`, heights 8, 8, 10 (`Statement/LeanSphincs.lean:74-93`); keys `(l, τ, e)`, `2^26.006` of them. `Selections := (l : Layer) → TreeIndex → TreeLeafIndex → Option (X × Digest)` (finite; fits `Runtime.lean:378-406`). FORS: `2^26 × 24 × (1024 secrets, 1024 leaves, 1023 nodes)` + one 4-block roots compression per instance; WOTS leaf 8 blocks. Per request about 512 programmed blocks (24 FORS leaves, 240 FORS path nodes, 4 roots blocks, 3 × (64 chain steps, 8 leaf blocks, 8/8/10 nodes), 2 H_msg): `progCap ≈ 1536 · N ≈ 2^40.7` (XMSS `2^42.2`). `clsCap ≈ 3 · 3 · 2^32 · N ≈ 2^65.3` (XMSS `≤ 102·2^60 = 2^66.7`). Seed-keyed PRF paths: WOTS chain starts `≈ 2^32` and FORS secrets `2^40.6` (XMSS `≈ 2^37`): capacity collisions `2^81/2^512`, negligible.

### 3.6 Two-call H_msg
Two programmed slots `hmsg R M 0/1`; Cov on call 0 only (`hiOf`, `leavesOf`); the low 16 index bits come from call 1 through `S★` (route A, the `2^16` loss). Classification: a non-signed pair `(R*, M*)` whose forged digest is covered by the real disclosures has its call-0 entry recorded (verification reads, `noBot`) and `HalfCov S★` via `lo = loOf y₁`.

## 4. The SPHINCS chain (mirrors `Security.lean`'s docstring)

0. No transformation of the adversary (§3.1).
1. G0 → runtime 1 with the full table (SP-FT `winProb_eq_uavg_full`), program ports, record ports (SP-GT, reusing RecordDrop's engine).
2. Masked graded hybrid, `msgPol`, averaged over the good set of the composed reparametrization (SchemeSplit → SeedStage → RStage → DigestStage → Reparam, keys exposed), bad fraction paid once (SP-RR, SP-MS1/2, SP-HY, SP-TR).
3. **Relabel**: `msgPol → strPol` per `p` (SP-ST). From here every statement is over `(p, v)`.
4. End: win `≤ eventWeight(Bad p v) + readTerm + trialHitMass` on good `(p, v)` (SP-ER, SP-PF1/2).
5. Event bound per `(p, v)`: `(advTerm(v) + verTerm(v) + √(twPR + verLin))²` (SP-ER via `ewR_le_sqrt`), `advEps(v) ≤ kappa + 2^16 price S★(v)`.
6. Prefix classical costs `twPR ≤ (√E + √m)² + progPreR` (SP-CR, SP-CRF, SP-EP, SP-ERF, SP-CW1/2, SP-CF, SP-RB, SP-RO, SP-PS1/2).
7. Averages: Jensen over `v` (price), good `(p, v)` fractions (PermGood, PathsDisjoint, TrialsOff) (SP-SEC).

## 5. Slices

Conventions for every slice: qrpm-plan "Conventions" and "Kernel traps"; never edit `Quantum.lean`, `check-all.sh`, CI, `Sphincs/Keccak.lean`, `Sphincs/Coverage.lean` or any file outside the slice (ask the integrator); no build/test runs beyond the slice's own modules. New SPHINCS files live under `Quantum/Sphincs/` mirroring XMSS's layout (`Hybrid/`, `Assembly/`), namespace `Quantum.Sphincs[.Hybrid|.Assembly]`. Files are owned by exactly one slice; no two concurrent slices share a file.

### Contracts fixed before wave C (owned by SP-HT and SP-T, written into their files' docstrings)
* **C1 positions** (SP-HT): `ValPos` (chain value `(l, τ, e, i, j)` with `j = 0` the start, WOTS leaf, tree node `(l, τ, level, index)`, FORS secret/leaf `(idx, κ, s)`, FORS node `(idx, κ, h, j)`, FORS key `idx`, `PK.root`), `valuePos`, `msgPos : Key → ValPos`.
* **C2 template data** (SP-T): `HPos`, `XD` (§3.4), `Pub` (PK.seed, `π`, keys `(h, k, k')`), `pol : DigestPolicy` with `msgPol`, `strPol`; `gameT pol pub A`, `prefixT`, `verifyT`, `gameT_eq_prefixT_bind`.
* **C3 memory and Bad** (SP-EV): `Mem := Finset HPos × Selections`; `Bad p v n := HwTargetBad … (sphTgt p v) ∪ CovBad p v` at grade `≤ n`; Struct/Enc targets are functions of `(p, v)` (`v (slotOutPos s)`), not of a table.
* **C4 event side over `(p, v)`** with `strPol`; hybrid side over `L` with `msgPol`; bridge = reparam `e` + SP-ST.

### Slice table

Lines are new SPHINCS lines (P0: moved lines in parentheses). "Main lemma" is the acceptance statement (Lean-like; exact binders are the slice's choice).

| id | files (owned) | depends on | main lemma | lines |
|---|---|---|---|---|
| **P0-G** | new `Quantum/SufCma/{Game,Classical}.lean`; generalizes `Xmss/GameReads.lean:737-1068`, `Xmss/TableLaw.lean:412-635`, `Xmss/HonestTable.lean:54-359` (to `Quantum/SufCma/Trace.lean`), `Assembly/TableComp.lean`; migrates every XMSS use of `Adversary`, `game`, `winProb`, `QuantumStronglyUnforgeable` (45 files, 256 sites); deletes `Xmss/Game.lean`, `Xmss/Classical.lean` | none | `QuantumStronglyUnforgeable (sch : Scheme Seed PK SK Req Resp Forgery) (e) (limit) (bound)`; `leanXmss_qrpm_security : QuantumStronglyUnforgeable LeanXmss…sufCmaScheme keccakStateEquiv lifetime qrpmBound` with its proof unchanged; `winProb_classicalAdversary` generic | 500-900 (+1.5k moved) |
| **P0-M1** | extract generic parts of `Xmss/{Keccak,Events,FlipCost,EncCost,Classify}` into `Quantum/Sponge/KeccakView.lean`, `Quantum/Sig/{Events,FlipCost,EncCost}.lean`; ReadCost's deps; add `open Quantum.Sig` to its source files | P0-G | XMSS builds, axioms unchanged | 50-150 (+4k) |
| **P0-M2** | `Xmss/Hybrid/*` generic parts → `Quantum/Sig/Hybrid/*`; generalize `R0Stage.lean:359-912` over the public type and output split | P0-G | `r0Split`-style stage for arbitrary `(Pub, J, cell, ord, out width)`; XMSS instance unchanged in statement | 150-300 (+9k) |
| **P0-M3** | `Assembly/` B…H generic parts → `Quantum/Sig/Assembly/*`; parameterize CostJoint `ρ_c`, `CostRun.totalWeight_calls_le`, GameCongr `:46-117`, CostLift selection keys | P0-G | same | 100-250 (+6k) |
| **P0-M4** | `Assembly/` K…W generic parts (incl. Template `:1-985`, EndReads `:410-1312`, WinDecomp engine, Security `:91-188,235-269`, PrefixRun `PReg`) → `Quantum/Sig/Assembly/*` | P0-G | same | 100-250 (+7k) |
| **SP-HT** | `Sphincs/HonestTable.lean` (may split `HonestTable/{Values,Disclosure}.lean`) | none | C1; `honestEval_congr`; `slotOutPos`, `slotNeed`, `honestInput s = slotInput (pub L) s (valuePos L)` for every slot kind; `msgPos_eq` (each key's fixed message); `disclosedBy` per signature (FORS leaves/paths/roots, 3 layers) | 1100-1600 |
| **SP-CW0** | `Sphincs/Codeword.lean` | none | `cwCount = poly 64 4 128`, `rhoCw ≥ 2^-14` (and `≤ 2^-13.8`), codeword incomparability (two distinct codewords: some digit smaller) | 250-400 |
| **SP-COV** | `Sphincs/CovBad.lean` | Xmss/Events generic (unqualified; re-pointed after P0) | `upClosed_covBad`, `not_mem_covBad_empty`, `card_covBad_updateH_le : fresh h fraction ≤ 2^16 · price S`, `…UpdateK(')_le` capacity scale, `covBad_progUpdate` (hardwiring an excluded honest tail adds no member) | 350-500 |
| **SP-CS** | `Sphincs/CoverStream.lean` | Coverage | `uavg_price_stream_le : uavg (fun d : Fin N → DigestCall → HashOutput ↦ price (streamCover d)) ≤ rhoCov / 2^128`; `real ⊆ streamCover` monotonicity | 200-350 |
| **SP-SAM** (spike, start first) | `Quantum/Sig/Sampled.lean` (generic) | Template `:1-985` (unqualified) | `sampledRuntime` (reveal samples uniformly on unrevealed coordinates and stores them); `uavg_realizeT_outcome_eq_sampled : uavg (fun v ↦ outcome (runtimeR m₀) (realizeT v y)) = outcome (sampledRuntime m₀) y` for every template `y` | 1000-1600 |
| **SP-EV** | `Sphincs/Events.lean` | SP-HT, SP-COV, SP-CW0, P0-M1 | C3; `Selections`, `cwUpd` (selection on codeword reads), `exOf`, `sphTgt`, `Bad`, `upClosed_bad`, fresh-flip bound `≤ kappa + 2^16 price S★`, `select_mono` | 700-1000 |
| **SP-CL** | `Sphincs/Classify.lean` | SP-HT, SP-EV | `win_imp_bad_sel`: valid transcript (selection-generic signatures), accepted forgery not returned, verification values = union view, union good ⇒ `(D, W, mem) ∈ Bad p v n`; cases: Cov via `revealed ⊆ S★`, FORS Struct (unrevealed secret/leaf/node/roots), Enc/Struct per layer (codeword incomparability), honest pair with different signature | 1000-1400 |
| **SP-FC** | `Sphincs/EncCost.lean` | SP-EV, P0-M1 | `flipCost_selectReadCw_le` and `encCost_key_le` at `ρ_c ≥ 2^-14` | 500-750 |
| **SP-T** | `Sphincs/Assembly/Template.lean` | SP-HT, SP-EV, P0-M4 | C2; `slotPorts` for all slot kinds (`embed128`, `embed256` for H_msg), `grindK` (public counter reads, `cwUpd`), `forsOpenT`, `signLayerT K`, `signT pol M`, `challengeT`, `gameT pol`, `gameT_eq_prefixT_bind`, `disc_gameT pol` (reveals before programs), `viewBy_gameT` | 1300-1800 |
| **SP-FT** | `Sphincs/Assembly/FullTable.lean` | SP-HT, SP-T | `fullComp`, `readsT_full`, `winProb_eq_uavg_full` (G0 = uavg over L of runtime 1 with `fullHw L`), incl. PRF_msg paths for all messages | 700-1000 |
| **SP-GT** | `Sphincs/Assembly/{GameT,RecordDrop,GameR,TableComp}.lean` | SP-T, SP-FT, P0-G | `p1T_eq_p1K`, `p1K_eq_p1R`, `gameR pol A p v := realizeT v (gameT Selections cwUpd pol p A)`, `gameR_eq` (prefix then verify), `clsCap`, `advEps` | 1300-1900 |
| **SP-GTC** | `Sphincs/Assembly/GameTCalls.lean` | SP-T | `SlotInv`, `hinv_gameT`, `hN_sponge/cls/readRec/prog`, `chg_gameT_of_signT` for every `pol` | 1400-1900 |
| **SP-CO** | `Sphincs/Assembly/Costs.lean`, `Sphincs/Game.lean` | SP-T, SP-GT, P0-G | `kc`, `sc ≤ 2^33.6`-scale, `vc` (879 permutation calls, re-derive), `progCap`, `isTotalQueryBound_game_concrete`, `dbGrade_le_progCap` | 700-1000 |
| **SP-SS** | `Sphincs/Hybrid/{SchemeSplit,SchemeSeed}.lean` | SP-HT, P0-M2 | `schemeSplit : Tab ≃ Pub₀ × SecretSeed` (SK.seed → PK.seed, SK.prf), `schemeGood`, `schemeGood_frac_le` | 1000-1500 |
| **SP-SK** | `Sphincs/Hybrid/SeedStage.lean` | SP-SS | `seedKSplit` over WOTS chain starts and FORS secrets (`2^40.6` paths), `seedKGood_frac_le_keccak` | 800-1200 |
| **SP-SV** | `Sphincs/Hybrid/{Seed,View,Disclose}.lean` | SP-SS, SP-HT | `ValPos`-level `cellSrc`, `valuePos` facts, hidden-mass bounds for chain/leaf/node/FORS/R/digest cells under disclosure | 1100-1800 |
| **SP-RS** | `Sphincs/Hybrid/RStage.lean` | SP-SS, P0-M2 | `rSplit` (PRF_msg, labels `Message`), `randomizer_eq_rCoord`, `rGood_frac_le_keccak`, Mismatch hypotheses (`KeepsLab`, `candCharge`) | 650-1100 |
| **SP-DS** | `Sphincs/Hybrid/DigestStage.lean` | SP-RS | `dSplit` (H_msg calls, labels `Message × DigestCall`, cells keyed by `.rnd M`, `HashOutput × pad` split), `digest_eq_dCoord` on First labels, `dGood_frac_le_keccak`, non-first mismatch charge | 900-1400 |
| **SP-RP** | `Sphincs/Assembly/Reparam.lean` | SP-T, P0-M4 | `sphFix`, `back_fwd`/`fwd_back`, `rounds_fwd` (template cells at reparametrized pub = table's on `XGood`), `xGood_bad_frac_le` | 1000-1500 |
| **SP-PB** | `Sphincs/Assembly/{PathBad,SrcBad,PathsDisjoint}.lean` | SP-HT, P0-M4 | `pathBad_frac_le_keccak`, `srcBad_frac_le`, `uavg_not_pathsDisjoint_le` (FORS + 3 layers, shared nodes once) | 1000-1650 |
| **SP-RR** | `Sphincs/Assembly/{ReparamFull,GameCongr,KeysReparam}.lean` | SP-SS, SP-SK, SP-RS, SP-DS, SP-RP, SP-PB, SP-GT | composed `e : Tab ≃ P × V` (`msgPol`), `hgame` (`realizeT (valueAt L) (gameT msgPol (pubOf L)) = runtime-2 game of L` on good tables), `fullG_frac_le_keccak`, `keyE` | 1500-2400 |
| **SP-MS1** | `Sphincs/Assembly/MassSources.lean` | SP-RR, SP-GTC | `sourcesSlotInv`, `goodT_posM_bad_frac_le`, `uavg_totalWeight_portMass_le_sph` | 1700-2600 |
| **SP-MS2** | `Sphincs/Assembly/{Masses,MassesMsg,CoversFull}.lean` | SP-MS1, SP-FT | `covers_fullHw`, `uavg_spongeMass_le_sph`, `uavg_readMass_le_sph` (incl. Mismatch for R/digest non-first labels) | 1200-1900 |
| **SP-TR** | `Sphincs/Assembly/{HTrial,TrialSource}.lean` | SP-T, SP-GTC, SP-RR | `sum_trialMass_le` (trial cells hidden through `M_K`), `uavg_mask_readMass_le_sph_good` | 1500-2100 |
| **SP-HY** | `Sphincs/Hybrid/Masked.lean` | SP-MS2, SP-TR, SP-SV | `uavg_p1R_le`: `uavg_L p1R ≤ (uavg_L p2R(msgPol)^½ + hybTerm)² + stageTerm`, `kappaS = 2^-128 + 2^-189`-scale | 600-1000 |
| **SP-ST** | `Sphincs/Assembly/Stream.lean` | SP-SAM, SP-T, SP-GT | `uavg_v p2R(gameR msgPol A p) = uavg_v p2R(gameR strPol A p)` for every `p` (renaming simulation of sampled memories; `.asg` assignment invariant; at most `N` distinct messages from the sign charge) | 700-1100 |
| **SP-PF1** | `Sphincs/Assembly/{PrefixRun,PrefixFacts}.lean` | SP-T, SP-CL, SP-EV | `ht₂_signT`, `SignRel`, `prefixWinFactsOff` (strPol, selection-generic signatures, FORS reveals, fixed messages) | 2000-3200 |
| **SP-PF2** | `Sphincs/Assembly/{TrialHit,TrialHitUniform,TrialsOff}.lean` | SP-PF1 | `trialsOff_frac_le_keccak`, `uavg_trialHitMass_le_of_good` (`decUniformHyp`) | 700-1050 |
| **SP-ER** | `Sphincs/Assembly/{EndReads,WinDecomp,EventSqrt}.lean` | SP-CL, SP-PF1, SP-GTC | `endReads_wGame_trialHit` over `(p, v)`; `ewR_le_sqrt_sph : ewR ≤ (advTerm(v) + verTerm(v) + √(twPR + verLin))²`, H_msg verification reads at `2^16 price` | 1150-1800 |
| **SP-CR** | `Sphincs/Assembly/{CostRun,CostLift}.lean` | SP-T, SP-EV, SP-GTC, SP-CO, P0-M3 | `callTot_le_clsCap`, `epsW_readK(')_le`, `chgB_prefixR`, `clsTotal_of` | 1150-1400 |
| **SP-EP** | `Sphincs/Assembly/{EncPorts,EncPotential}.lean` | SP-EV, SP-FC, SP-T | `encPot` over keys `(l, τ, e)`, `cntGP` bound, prefix port certificates | 1750-2250 |
| **SP-CRF** | `Sphincs/Assembly/{CostRefined,HwHeads}.lean` | SP-CR, SP-EV, SP-T | `twPR_le : twPR ≤ (√E + √m)² + progPreR`, `hwHeadPre_eq_zero_all` | 1050-1500 |
| **SP-ERF** | `Sphincs/Assembly/EncRefined.lean` | SP-EP, SP-CRF | `encE_le : E ≤ encEC q + 2β m + 2γ (kfPre + recJPre)` with `β, γ ∝ 2^15` | 2100-2800 |
| **SP-CW1** | `Sphincs/Assembly/CwRec.lean` | SP-CRF, SP-T | `cwRecView_of_revView` keyed by keys, disclosure = reveal of `msgPos K` | 1100-1600 |
| **SP-CW2** | `Sphincs/Assembly/CwRev.lean` | SP-CW1 | first-disclosure recorded blocks `≤ 4 · 6q · 2^-128` (no `2^32` factor), `CwReView` | 700-1100 |
| **SP-CF** | `Sphincs/Assembly/CwReFail.lean` | SP-CW2 | `uavg_cwRecPre_all_le` with failed searches `≤ 2^-110`-scale | 900-1500 |
| **SP-RB** | `Sphincs/Assembly/{RecBadMass,KeyMsg,RecJ}.lean` | SP-CRF, SP-T | `recBadPre ≤ 2 decHitAPre + recConv + recOffPre` (no RecHitB), `SelKey` invariant `forallQueries_selKey`, `uavg_recJPre_le` | 1100-1700 |
| **SP-RO** | `Sphincs/Assembly/{RecOffDecHit,RestMass}.lean` | SP-RB, SP-PF2, SP-CF | `decHitAvg_good`, `recOffAvg`, `flipMassCap` | 1500-2200 |
| **SP-PS1** | `Sphincs/Assembly/{ProgView,ProgSafe}.lean` | SP-T, SP-EV, SP-CR | `forallQueries_hFreeSupp_gameR`, `uavg_progTot_le_kTot` (Cov static: honest H_msg tails flip nothing) | 1400-2000 |
| **SP-PS2** | `Sphincs/Assembly/KeyLazy.lean` | SP-PS1, SP-RR | `uavg_kTot_le` on `keyE` | 700-1100 |
| **SP-SEC** | `Sphincs/Assembly/{GoodTables,Security}.lean` | all above | `winProb_le_sphincsQrpmBound` (q ≤ 2^64), `leanSphincs_qrpm_security : QuantumStronglyUnforgeable Sphincs.RandomPermutationModel.sufCmaScheme keccakStateEquiv signatureLimit sphincsQrpmBound` | 800-1100 |
| **SP-BV** | `Sphincs/Assembly/BoundValue.lean` | SP-SEC | `sphincsQrpmBound_le` closed form (§7), corollaries at `q = 2^30, 2^40, 2^50` | 400-550 |
| **INT** | `Quantum.lean`, `check-all.sh`, CI, axiom pin | each wave | builds, `#print axioms` pin | - |

Total SPHINCS: 47 slices including P0, **43k-65k new lines** (P0 moves about 25k).

### Dependency DAG and waves

```
Wave A (now):     P0-G   SP-HT   SP-CW0   SP-COV   SP-CS   SP-SAM(spike)
Wave B (P0-G):    P0-M1  P0-M2  P0-M3  P0-M4          (SPHINCS wave-A slices continue)
INT:              re-point wave-A imports/opens; delete Xmss/Game, Xmss/Classical; pin XMSS axioms
Wave C:           SP-EV → {SP-CL, SP-FC}   SP-SS → {SP-SK, SP-SV, SP-RS → SP-DS}   SP-PB
Wave D (SP-EV):   SP-T → {SP-FT → SP-GT → SP-CO, SP-GTC, SP-RP, SP-PF1 → SP-PF2, SP-ST (needs SP-SAM, SP-GT)}
Wave E:           SP-RR (SS, SK, RS, DS, RP, PB, GT) → SP-MS1 → SP-MS2 ; SP-TR (T, GTC, RR) ; SP-HY (MS2, TR, SV)
                  SP-ER (CL, PF1, GTC) ; SP-CR (T, EV, GTC, CO) → {SP-CRF, SP-PS1 → SP-PS2 (RR)}
                  SP-EP (EV, FC, T) ; SP-CRF → {SP-ERF (EP), SP-CW1 → SP-CW2 → SP-CF, SP-RB}
                  SP-RO (RB, PF2, CF)
Wave F:           SP-SEC → SP-BV → INT
```
Critical paths: SP-HT → SP-EV → SP-T → SP-GT → SP-RR → SP-MS1 → SP-MS2 → SP-HY → SP-SEC (hybrid side) and SP-T → SP-CR → SP-CRF → SP-CW1 → SP-CW2 → SP-CF → SP-RO → SP-SEC (event side). Peak parallelism about 10 agents in wave E. File independence: every slice owns only its listed files, all new except P0's; P0-M1..M4 partition the XMSS files (each XMSS file edited by exactly one mover; P0-G runs alone before them because it touches all 45 `Adversary` users).

## 6. Expected final bound

Shape as leanXMSS (`Security.lean`, `qrpmBound = (√eventTerm + hybTerm)² + stageTerm`), with the coverage term averaged by Jensen over the stream:
```
eventTerm = (advTerm + verTerm + √(clsBound + verLin))² + readTerm + trialCap + goodTerm
advTerm  = 6q·√6·(√kappa + 2^8·√(rhoCov·2^-128)),   rhoCov = 1.4726 (Coverage.lean:490)
hybTerm  = √(4·6q·6q·kappaS) + √(htrialTau(2 clsCap) + 2^-117)
```
Closed form target for `q ≤ 2^64` [INFERENCE, constants fixed by SP-BV]:
```
√Pr ≤ (c₁·q + c₂·√q + c₃) / 2^64,   c₁ ≈ 4566 (Cov) + 15 (Struct/Enc) + 13 (hybrid) ≈ 4.6·10^3,
c₂ ≲ 2^13 (Enc term at ρ_c = 2^-13.84; XMSS's 2^18.4 came from CwRev's 2^32 factor, absent here),
c₃ ≈ 2^35.5 (hybrid read part with clsCap ≈ 2^65.3; XMSS 75·2^30)
```
So `Pr ≈ q²/2^103.7` for large `q`, `Pr ≤ 1/2` at `q ≈ 2^51.3` (computed), `Pr ≈ 2^-23.7` at `q = 2^40`, small-`q` floor about `2^-57`. Route B (joint digest oracle, open) would give `c₁ ≈ 45`, `q ≈ 2^57.0`. Compared with v1 ([sphincs-qrpm-design.md](sphincs-qrpm-design.md) §0): the `2√(N·T)·2^-64` disclosure term disappears (programs cost 0 in the graded hybrid, `krausWeight_program_eq_zero`), `ρ` is the exact `1.4726`, and the XMSS-chain constants (`kappaS` slack, read part, verification, good tables) are added.

## 7. Top risks

1. **Stream relabel (SP-SAM, SP-ST)**: no lazy-*sampling* theorem exists for templates (ViewBy gives agreement at hidden values, not averaged laws; `CoinsEvent.lean:15-28` notes averaging is not lazy sampling). Spike first. Fallback: memory-weighted event bound (Cauchy-Schwarz over classical memory branches in EventSqrt, `advEps` averaged over the memory) plus an adaptive-price lemma (each new disclosure is a fresh uniform digest); also new generic theory.
2. **DigestStage (SP-DS)**: R0Stage hard-codes 128/960 (`R0Stage.lean:470-482`) and seed-keyed cells; H_msg needs 256/832 and cells keyed by a staged hidden coordinate. P0-M2 must land the generalization; check Mismatch's `KeepsLab` for the policy reveals.
3. **Event side over `(p, v)` (contract C4)**: every event-side counterpart must avoid `L`; good-table predicates (PermGood, PathsDisjoint, TrialsOff) restated on template data, averaged via the reparam. Fix C1-C4 in SP-HT/SP-T before wave D.
4. **P0 on the pinned proof**: 45 files, 256 `Adversary` sites, about 25k moved lines. Mechanical only; full XMSS build and axiom pin after P0; `d.diff()` on the root; agents never edit `Quantum.lean`.
5. **Kernel and elaboration at SPHINCS sizes**: `HPos` with `Message × DigestCall`, `Fin N × DigestCall`, `Message × Fin N`; FORS index products; about 512 programmed blocks per request in `slotPorts` lists. Declare named Fintype/DecidableEq instances (`hposDecEq` pattern, `Template.lean` `synthInstance.maxSize`), never unfold `slotOfOneBlock` (corrections in the v1 doc), use abstract sum lemmas.
6. **Re-run multiplicities**: the top WOTS key is re-ground on every request (N times), middle keys about `2^12` times on average; RecHitA/decHitA and persistence need "no program at a trial cell between runs" (TrialsOff) for all three layers; constants re-derived in SP-RO.
7. **Coverage glue**: `expectedPrice` is over `Fin signatureLimit → View`; the policy must consume at most `N` stream entries (distinct messages bounded by the sign charge) and repeated messages none.
8. **Route B** stays open: on the direct route leanSPHINCS is about 8 bits weaker than leanXMSS (`2^51.3` vs `2^59.7`).

## 8. Integrator decisions after wave A

* P0-G landed (9f59233b6): `Quantum/SufCma/{Game,Classical,Trace}.lean`; XMSS keeps abbreviations `Xmss.Adversary`, `Xmss.advSpec`, `Xmss.SignLog`; `winProb_classicalAdversary` is `Quantum.SufCma.winProb_classicalAdversary`. SPHINCS uses `Quantum.SufCma.*` directly.
* **P0-M1..M4 (the 25k-line moves) are dropped.** SPHINCS slices import the generic parts of XMSS modules where they are (as Codeword, CoverStream, CovBad already do). A parameter generalization that a SPHINCS slice needs (R0Stage's public type and output split, CostJoint's codeword rate, `CostRun.totalWeight_calls_le`, GameCongr combinators, CostLift selection keys) is done by that slice in the XMSS file, minimally, keeping every XMSS statement (XMSS is pinned; the slice must build `Quantum` and keep the pins), and that slice owns the XMSS file while it runs.
* Wave-A status: SP-CW0, SP-CS, SP-COV committed (Codeword, CoverStream, CovBad: exemption set a parameter `ex` with `ExMono`; coverage as one-bit target `covOut`); SP-HT and SP-SAM running.
* SP-PB committed (cc97d2da1): stated over raw data `(w : XW, h, v : ValPos → Digest)` with cells `sCellK/R/Z`, `sOutCap`; fractions 2^-400 (PathBad, PathsDisjoint), 2^-277 (SrcBad, padding `W`). Obligations for later slices: SP-RR/SP-SEC move the fraction to tables (`pathMeet_fwd`-style on the good set); SP-RP shows template output/round cells equal `sOutCap`/`sCellZ`; SP-MS1 shows template cells at `pub` equal `sCellK/R/Z (w, h)`.
* SP-EV committed (e99a21146): `Mem S := Finset S × Selections`, `Selections := Key → Option (X × Digest)`, `EvData` (seed, perm, keys, value, cover), `Bad d N := TgtBad d N ∪ CovBadOf d N`; exemptions `exS W` (held in-table slots, `HeldIn`) and `covEx W` (call-0 path in W, label-free). Obligations for SP-T: (1) after a structural slot's final h program, `s ∈ d.exS (W')` with `h' = update keys.1 zfin wcorr` (needs zfin ≠ intermediate capacities on good data); (2) `IsHeadTail d.perm W.toDbs (d.honTail (.hmsg R M 0)) z xi` before call-0 H_msg h programs. For SP-CL: covEx pairs are signed pairs and exS slots are disclosed (role of XMSS's `Ex ⊆ Public`).
* SP-FC committed: `encCost_key_le_pow` (key factor 2^-114), read update interface `hupd`; program-port flip costs. SP-SK committed: `seedKSplit` (k at SK.seed first blocks and k' at their rates moved to slots; label family `cell` for RStage with `hcell`, `hsep`, `SeedRateInj`), `seedKGood_subsets` + `sum_indicator_seed{H,K'}Slots_le` (MassesR0 hA/hA'/hseed analogues, seedEps ≤ 2^-463). Obligations: SP-RR shows RStage after seedKStages keeps k at seed first blocks (hsep) and k' at seed rates (SeedRateInj); SP-MS1/MS2 define never-revealed part K with sOf = SK.seed.
* SP-SV committed (View/Seed/Disclose: `cellSrc`, `sum_queryWeight_cellSrc_le`, `sum_queryWeight_hmsg_le`; note `prfMsgCell` = RStage's `rCell` definitionally). SP-CL committed: `WinFacts` (fields grade, sigs, records, exempt, cover, covEx, digests, fresh) → `win_imp_bad_sel`, `mem_bad_of_agrees`; template slices supply `exempt`, `covEx` (only signatures program H_msg), `digests`, `cover` (signed views in the stream), `sigs`, `records`; definitions `EvData.selSig`, `selDisclosures`, `RecordsSel`, `encInput`, `hmsgInput`, `HashHeld` must be matched. SP-T committed (Template + Template/Exempt): argument order `M upd pol pub`; `HPos = val | rnd | dig | str | asg`; `strPol` via `streamIdx`; `disc_gameT`, `keepsLab_gameT`, `viewBy_gameT`; obligations: SP-GTC/SP-PS1 `RoundHeld` of earlier rounds at a round's port (from `realize_slotPorts`/`realize_hmsgPorts`); SP-RR/SP-PB `PathsAvoid pub.xw pub.keys.1 (valsOf v)` on the good set.
* SP-RS committed (6ce66407e): generic `PSt`/`pStages` layer, `rSplit`, `rGood_frac_le_keccak` (2^-207 + reads), `card_mul_sum_pBInd_rSplit_le`; KeepsLab/candCharge for Mismatch left to SP-T/SP-MS2. SP-RP committed (8c0242753): `sphFix`, `sVal`, `XGood`/`XGoodPV` (PathsAvoid), `back_fwd`/`fwd_back`, `rounds_fwd`, `pathsAvoid_of_xGoodPV`, fractions 2^-400, `uavg_le_sph`; note for SP-RR: `sVal_tabW` needs the pad to agree with `valuePos L` on `SecretPos` (chain starts, FORS secrets).
* SP-PF1 design: `HConflict` (two distinct held H_msg inputs share their h-cell) is a separate named term of `prefixWinFactsOff`; its bound comes from the compressed hidden-R argument at R(M)'s first reveal (CwRev-style view lemma), NOT DecUniform; static hypotheses PathsDisjoint at valsOf v, HmsgSep, in-table vs H_msg-round cell separation, each a named def for SP-RR/SP-PB.
* SP-FT committed: `winProb_eq_uavg_full (h : FullReads A gT)`; SP-GT must prove `FullReads A gT` (fields keys, full, reads) for its grind-only read game; `fullPos_*` lemmas serve `full`; `queriesSatisfy_fullComp` for SP-MS2.
* SP-DS committed: labels `DLab = Digest × Message × DigestCall` (root, M, i); SP-RR reads `.dig M i` from slot `(L.root, M, i)`, other roots' slots are pad; charged labels `dBX` (capacity meets lower digest, randomizer-stage or SK.seed capacity) ≤ 2^-126 each; caller supplies read hypotheses `hq`, `hqr`, `hqd` (reads at `IsDCell dLabCell P`); `digest_eq_dCoord` needs `M ∉ rB` (RStage non-first charge).
* SP-GT committed (52b6b89fc): GameT/RecordDrop/GameR/Costs/Game; `winProb_eq_uavg_p1R`; RecordDrop at msgPol only; kc/sc crude (defs), vc = 903, progCap = 2700 N.
* Ownership: SP-CR owns the CostLift port defs (TrialPt, IsTrial, trialOf, cellEmpty, trialSR*, PRof, massW, encWt, encW); SP-EP imports SP-CR's CostLift.
* SP-RR design (accepted): exact XMSS-shape hgame is false with the committed stages (d-stage k/k' swaps at H_msg first blocks; full-width r/d h-exchanges vs cor256). Fix inside SP-RR: re-apply pStageK' then pStageK (involutions) after dSplit, and swap back the high bits at first labels' caps of r (128/960) and d (256/832) stages; extra charge H_msg caps on SK.seed-keyed caps (~2^-211); seed stage runs last; `hgame` delivered as ∃ v agreeing off (non-first r labels ∪ charged d labels of the actual root); `StaticGood` slot for SPPF1's static defs.
* SP-PF1 committed: `prefixWinFactsOff` (strPol) with good-data defs `PathsDisjoint pub.xw pub.keys.1 (valsOf v)`, `HmsgSep pub v` (~2^-668 est.), `HmsgHSep pub v` (~2^-220 est.); exception events `TrialHit pub v` (trial reads a `ProgCell`) and `HConflict pub v` (two held H_msg calls share an h cell); `winFacts_of_preFacts` needs `dbGrade W ≤ N` (SP-ER/SP-CO). Obligations: SP-PF2 TrialHit mass; HConflict mass by compressed hidden-R argument (new slice SP-HC); SP-RR/SP-PB the static fractions; SP-ER splits the decompressed exception into two summands. XMSS PrefixRun generalized (Det/DetS take allowed programs).
* SP-EP done (uncommitted until SP-CR's CostLift lands; commit together): EncPotential/EncPorts stated for any runtimeR run x with call-count hypotheses hn/hK/hP/hok and a general memory accessor `get`; count factor 2^15; `totalWeight_cntGW_le_calls`, `totalWeight_encW_le`, `totalWeight_kJumpW_le` (kfW + recJW). Left: the prefixR instance (charge bounds from GameR/CostRun, hu via `cwTrialUpd_cwUpd`, Wt-support), kfW averages (SP-PS2), recJW bound (as XMSS RecJ).
* SP-CR + SP-EP committed (a207cf238). SP-PS1 committed: `uavg_progW_le_kW_gameT/_prefixT` (progW ≤ kW along runs from KeyHeld starts) needs static `NoHmsgHead pub v` (fraction obligation for SP-RR/SP-SEC); per-state fresh k/k' flip average 2^-301; SP-PS2 bounds averaged kW on keyE; linking progW/kW to GameR/CostRun's progTot is left.
* Ownership: SP-CRF owns RecBad/recBadW/recBadPre/RecBadAvg (CostRefined); SP-RB imports them.
* SP-HC route (accepted): HConflict depends only on hw cells and static (pub, v); bound via Sig/Sampled lazy sampling over v, store event growing at `.rnd M` reveals, static `HZLoad pub` (~2^-385): ~6N²·2^-128 ≈ 2^-65 additive, constant `hConflictCap`.
* Static good-data obligations so far (for SP-RR/SP-SEC): PathsDisjoint at valsOf v, HmsgSep, HmsgHSep (SP-PF1), NoHmsgHead (SP-PS1), HZLoad (SP-HC), PathsAvoid/XGood (SP-RP, done 2^-400), sVal pads on SecretPos.
* SP-PF2 committed: `trialHitMassP`, `trialHitMassAt_le_keccak` (2^-189 on TrialsOff ∧ PermGood), `uavg_trialHitMass_le_of_good`, `trialsOff_frac_le_keccak` (2^-400 raw data); GameTCalls `hmsg` narrowed to v (.rnd msg). Static obligation added: TrialsOff at valsOf v on the good set.
* SP-CRF committed (f1f27ceb0): `twPR_le`, `hwHeadPre_eq_zero_all`; event-bound glue `ewR_le_sqrt_ref`-type left for a module importing SPER's EventSqrt and CostRefined (SP-SEC or a glue slice).
* SP-RB committed: `forallQueries_selKey`, `trialUpd_inj` (reuse), `recBadPre_le_parts`, `RecBadAvg`/`DecHitAvg`/`RecOffAvg` over families (P, V, good), `recJPre`, `kfPre`, `StaysInR`, `uavg_recJPre_le` (needs kfPre average κ from SP-PS2 and StaysInR from ProgView). SP-RO: DecHitAvg, RecOffAvg.
* SP-ER committed: `endReads_wGame_trialHit` (needs hprog charge, PathsDisjoint/HmsgSep/HmsgHSep, AsgFree start) with summands `trialHitMass` (= SPPF2's trialHitMassP by rfl) and `hConflictMass`; `ewR_le_sqrt_sph` with generic prefix cost T (`hpreT` = ewPrefix_le_ref-style bound at SPHINCS from `eventWeight_runtimeR_le`, advEps, T = twPR: glue slice); `verEps_le`; numbers for verEps/capRate at Keccak sizes left to SP-SEC/SP-BV.
* SP-ERF committed: `encE_le p v hperm hsign hq pol hπ hW` (needs `StaysInR pol A p v Wt`, as RecJ's `recJPre_le`; SP-SEC supplies it), constants encE0/encBeta/encGamma/encDelta/encEC with 2^15. Note: several SPHINCS Assembly files use a file-level `set_option synthInstance.maxSize 2000` (CostRun, CostRefined, HwHeads, KeyMsg, PrefixFacts, CwRec, EncRefined); not enforced by escape-scan (lean_vm also does it); accepted.
* SP-ST relaunched as SPST2 from an internal working note, not included (instance mismatch on sampledRuntime's register).
* SP-RR committed: `fullE`, `FullGCore`, `FullG S` (static slot S for SPPF1/PS1/HC/PF2 conditions, moved by `frac_fwd_le`), `hgame_fullE` (∃ v agreeing off `chgB t`), `fullG_frac_le_keccak` (2^-77 + 2^-400 + static), `keyE` (not exact: SP-PS2 via Mismatch). Concerns: (a) 2^-77 is dominated by DigestStage's read term over all 2^385 labels; if a mass slice multiplies the bad fraction by 6q, sharpen by restricting DigestStage's read condition to true-root labels (≈2^-206); (b) `chgB` depends on table keys, so Mismatch averaging (SP-MS1/MS2) uses per-label fractions (RStage `card_mul_sum_pBInd_rSplit_le`, DigestStage `dBXInd_frac_le_keccak`, 2^-126 each).
* SP-RO committed: `recOffAvg` (≤ 2^-443), `decHitAvg` (2^-121 on TrialsOff ∧ PermGood), `decHitAvg_of_frac`.
* SP-HC committed: `uavg_hConflictMassP_le (hload : HZLoad pub)`: ≤ hConflictCap N (≤ 2^-64) + uavg over v of ¬(HmsgSep ∧ HSelfSep); HZLoad/HSelfSep key fractions in card form (`hZLoad_frac_le` ~2^-639, `hSelfSep_frac_le` ~2^-128: numeric normalization left to SP-SEC); starts from empty label (∅, m). `hConflictMassP` = SPER's `hConflictMass` by rfl (unchecked).
* SPMS1 report: reparam bad fraction multiplied by N in mass averages (fatal at 2^-77); d-label charge not averageable per (p, v). SPDFix: option (b) restricting digest-label collision targets to true-root labels (+R/SK caps): read term ~2^-206, ≤2 bad randomizers per label (3-wise union ~2^-126), per-reveal ≤ 2·2^-128. SPMS1/SPTR state bounds with the bad fraction as a named parameter and the d-label charge as a named term.
* SP-CW1/CW2 committed (CwRec, CwRev: `uavg_cwRecPre_le_rev` given `CwReView`, cwRevTau with revFirstC = 2^-126); SP-CF launched for CwReView (~2^-180).
* SP-TR committed: `uavg_mask_readMass_le_sph_good` (instantiated at fullE/FullG S/chgB) with hypotheses src, hsub, hcH/K/K', hrev (μ = chgB record-mass average), hTG, htrial; `sum_trialMass_le_sph` (trialTau(2 clsCap) = clsCap 2^-248 + 16 clsCap 2^-128); `trialHidGood_of_trialsOff`. Note the trial floor 16·clsCap·2^-128 ≈ 2^-58.7 under a square root in hybTerm (as XMSS's crude R).
* SP-PS2 committed: `uavg_kfPre_le`, `uavg_kW_le` (κ = 2^-301 progCap on coordinates); table forms `uavg_kfPre_table_le`, `uavg_kW_table_le` via abstract reparam e with hypotheses hgame, hπ, hBJ, hεB (per-label fraction of the charged set over K, the substantive open one), hR (Mismatch candCharge).
* SPDFix approved: restructure ReparamFull (digest stage after fwd, root kept), names kept; owns ReparamFull/*, KeysReparam, DigestStage, TrialSource, HTrial for repairs; messages SPMS1/SPPS2.
* Open items for SP-SEC (collected): static fractions (PathsDisjoint, HmsgSep, HmsgHSep, NoHmsgHead, HZLoad, HSelfSep, TrialsOff) moved through `frac_fwd_le`; μ (chgB record mass) via per-label fractions after SPDFix; Mismatch candCharge R; StaysInR; ewPrefix glue (hpreT); numeric normalization (HConflict card fractions, verEps); SP-ST stream equality; SP-CF; SP-MS1/MS2; SP-HY.
* SP-ST committed (Stream: `p2R`, `uavg_p2R_msgPol_eq_strPol`). SP-EW committed (EventRef). SP-ES committed (EventSide: `uavg_p2R_le_es` over θ = (keys, v) with fixed par, perm, hk, PermGood; `eventTermS q ε`; `GoodES` fields load/disj/sep/hsep/self/off/head/stays; hypothesis CwReView). Python: eventTermS ≈ 2^-43.7 (q=2^30), 2^-23.7 (2^40), 2^-3.7 (2^50); coverage dominates (q²/2^103.7).
* Remaining for SPHINCS: SP-CF (CwReView), SPDFix (ReparamFull restructure, chgRevAvg), SP-MS2 (Masses/CoversFull), SP-HY (hybrid: runtime 1 vs runtime 2 over tables via fullE, uavg over (p,v) = uavg over (par, perm, hk, keys, v)), static fractions of GoodES (incl. StaysInR), SP-SEC, SP-BV.
* SP-GF committed (52625576b): StaysInR weakened to k/k' half, `staysInR_keyHw` for every A; `uavg_not_goodES_le ≤ goodESCap ≤ 2^-80` (seed-vs-address 2^-81 dominant).
* RULE for SP-MS2 / SP-HY / SP-SEC: the hybrid's mask set and FullG's static slot S get multiplied by N (clsCap ≈ 2^65.3) in the mass averages, so only conditions with fraction ≲ 2^-125 may go there (TrialsOff, PathsDisjoint, SPDFix's ~2^-200 terms, PermGood). GoodES's 2^-80 (seed-vs-address, HSelfSep) is paid once, additively, on the event side only.
* SP-CC committed (17d761b48): `isChargeBound_gameR_rndDig` (R = 3 signatureLimit, J = rndDigJ), `chgB_subset_rndDigJ`; randomizer-only J: R = signatureLimit.
* Gap found by SPMS2: fullHw hardwires both H_msg calls of every message at L.randomizer M; covers need them hidden via Sources at `.rnd M`: (1) invariant ".rnd M revealed => digest ports hardwired", (2) static (p, root) conditions (rate injectivity ~2^-318, cap max-load <= 5 ~2^-250), (3) rB non-first messages (prob ~1/2 that rB is nonempty) are not template cells at (pubP, v): K-sets from the R-stage's first-label structure. SPMS2 phase 1 states them as hypotheses, phase 2 discharges in `Assembly/HmsgCovers*.lean`. SPMS2 now owns TrialSource/HTrial.
* SP-HY committed (4d251b0ca, `Hybrid/Masked.lean`): `winProb_le_masked hq S Hh Hk Hk' hcov κ ν hS hRd : winProb ≤ ((eventTermS q cfEps + 2 goodESCap + 2^-777 + winChgAvg A S + stageFrac S)^½ + hybTermS q κ ν)² + stageFrac S`; bridge via win-level mismatch `evalDistMap_winBit_le_mismatch` (first meeting paid once: `winChgAvg`, factor 1). Open: hS, hRd, hcov (SPMS2), `winChgAvg` bound (SPDFix3, ≈2^-94.7), S's fraction in stageFrac_le_keccak.
* Option (a) (SPDFix3): MassSources' N·chgRevAvg term removed by stating table rnd/dig values as a function U(p, kR, root, nonval v') on the good set; new static ≲2^-128 conditions in MassG.
* Remaining after these: SP-SEC (instantiate, define sphincsQrpmBound, `leanSphincs_qrpm_security`), SP-BV.
* SP-SEC committed (9261bd431): `leanSphincs_qrpm_security_of (h : SphOpen) : LeanSphincsQrpmSecurity sphincsQrpmBound`; SphOpen = hChg (chgRevAvg ≤ 2^-200, SPDFix3), hWin (winChgAvg ≤ 2^-90, SPDFix3), hFrac (staticFrac ≤ 2^-127, SPHS). BoundValue: `sphincsQrpmBound_le` ((4611q + 2^11√q + 2^36)/2^64)², ≤ 2^-43 at q ≤ 2^30, ≤ 2^-23 at q ≤ 2^40. Final: discharge SphOpen into `leanSphincs_qrpm_security`, pin in Quantum.lean/check-all/lean.yml, PR body.
* DONE (3bfc4efff): `leanSphincs_qrpm_security : LeanSphincsQrpmSecurity sphincsQrpmBound` unconditional, pinned (Quantum.lean, check-all, lean.yml) with sphincsQrpmBound_le / _two_pow_30_le / _two_pow_40_le. PR body updated. Next goal: indifferentiability route (an internal working note, not included) and QROM comparison.
