# Multi-user SUF-CMA for leanSPHINCS in the QROM: slice design (S-mu)

Owner: MuCosts. Author: MuCosts.MuSDesign. Repo HEAD 4b1be22ab, Lean project `formal/quantum/`. Design only, no Lean edited. All new files under `Quantum/Qrom/Sphincs/Multi/`, namespace `Quantum.Qrom.Sphincs.Multi` (nested in `Quantum.Qrom.Sphincs`, so every single-user SPHINCS name resolves unqualified: give new declarations names that do not exist in `Quantum/Qrom/Sphincs/*.lean`; suffix `N`/`SN` where a single-user name exists, check with `grep -rn "def <name>\|theorem <name>" Quantum/Qrom/Sphincs`). Conventions, build and kernel traps: section 9 and [qrpm-plan.md](qrpm-plan.md). [INFERENCE] marks claims not checked against Lean.

## 0. Result and the decisions this design takes

Target (Security, BoundValue):

```lean
theorem leanSphincs_qrom_mu_security (n total : ℕ) :
    SufCma.Multi.MuQuantumStronglyUnforgeable sphincsRom sphincsValid n signatureLimit total
      (sphincsQromMuBound n total)
theorem sphincsQromMuBound_le {n total q : ℕ} {ρ : ℝ} (hn : n ≤ 2 ^ 64) (ht : total ≤ 2 ^ 64)
    (hq : q ≤ 2 ^ 64) (hρ0 : 0 ≤ ρ) (hρ : rhoMaxQ n ≤ ENNReal.ofReal (ρ / 2 ^ 128)) :
    sphincsQromMuBound n total q ≤ ENNReal.ofReal (0.51 * (n : ℝ) ^ 2 / 2 ^ 128 +
      (((√6 * √(1 + ρ) + 2) * q + 257.3 * √(q : ℝ) + 909 * √(1 + ρ) + 30) / 2 ^ 64) ^ 2)
```

In the requested shape `((√6·√(1+ρ) + 2)·q + C₁·√q + C₀)/2^64` the constants are `C₁ = 257.3`, `C₀ = C₀(ρ) = 909·√(1+ρ) + 30` (the verification's `879·√(1+ρ)` and its linear term `29.77·√(1+ρ)` scale with the worst user's price; nothing else depends on `ρ`), `c = 0.51`. Numerics in section 8.

Decisions (beyond MuCosts' four):

* **D1 validity.** `sphincsValid : SufCma.SignLog Message (Option Signature) → Bool := fun _ ↦ true` (leanSPHINCS is stateless; the M1 game's `allValid` is then `true`). `n = 1` corollary through M3's `muQuantumStronglyUnforgeable_one_iff` with `hvalid := fun _ _ _ ↦ rfl`.
* **D2 per-user budget.** The chain uses all three charge hypotheses of `MuQuantumStronglyUnforgeable`: `hhash` (`q`), `hsign` (`total`) and `hsignAt : ∀ pks i, IsChargeBound (A pks) (cmdCharge (signChargeAt i)) signatureLimit`. `hsignAt` is needed by the stream bookkeeping (no fallback digest while a user has at most `signatureLimit` messages, single-user `preFactsS_of (hlen)`), hence by the Cov hit of the classification. XMSS did not need it.
* **D3 R1 memo, all three layers.** Verified in `Quantum/Qrom/Sphincs/Scheme.lean` (`signWithExpandedKey`, `signLayer`, `otsSign = otsSignFrom … encodingAttemptLimit 0`) and `Quantum/Sphincs/HonestTable/Disclosure.lean` (`msgPos_eq`): every request recomputes `otsSign` for the three keys `K_l(idx) = keyOf l idx` from counter `0`; layer 0 signs `forsKey idx` (a function of `idx` only: the FORS roots do not depend on the leaves), layer 1 the root of tree `(0, treeOfIndex 0 idx)`, layer 2 the root of `(1, treeOfIndex 1 idx)`; `msgPos_eq`: each key signs one fixed value. `idx` has `2^26` values and a user signs up to `1.18·10^9 ≈ 2^30.1` messages, so every layer's keys are re-signed (layer 0 about `17.6` times per index, layers 1 and 2 `2^8`, `2^16` indices per key). The memo is per `(user, Key)` for all three layers, on the adversary's side (`memoFromS`, as XMSS's `memoFrom`): a signing request carries the user's whole key memo `Key → Option SelS`, the answer carries the index and the three selections. After the memo every key's counter search runs at most once per run, so no trial read meets a selected key: `Sl = R = 0` in the pinned `twBoundQ` (the single-user `selPre_le_small`, `recSPre_le` and the modules `Costs/Regrind*` are not needed).
* **D4 R2.** A read whose cell is an encoding cell (`isEncCell`, slot `.enc`) carries no hidden mass: no table position has slot `.enc` (`posSlot_ne_enc`, Classify.lean:310; `slotF_cellOf`). The single-user lemma charging all reads is `Hybrid.lean`'s `uavg_readMass_le` (through `readMass_le_readPortQ` and `readCalls_gameQ`, i.e. `readRec_gameT`, `clsCapQ · 2^-128`); the multi-user `readMass_le_readQSN` charges only non-encoding reads, at most `verifyCalls = 879` (the verification's), as XMSS's `readMass_le_readQN`.
* **D5 mask in the program.** The masked hybrid (XMSS's `uavg_mask_win_runtime1R_le_graded`) needs the mask `GoodSN θ := PDistinct (tabOfN θ)` (distinct `PK.seed`s). The stream reindexing (lazy sampling plus renaming) only equates laws of programs, so the mask is computed by the program: the template's final result is `pdOK pks && win`, `pdOK pks := decide (Injective fun i ↦ (pks i).publicSeed)` (classical decidability) on the revealed public keys. Off `GoodSN` runtime 2 never wins; on good tables runtime 1 is the real game.
* **D6 sources of the key expansion.** Only `SK.prf = H(leanSPHINCS ‖ SK.seed ‖ 1)` and `PK.seed = H(… ‖ 0)` (positions `.prfKey`, `.publicSeed`, slot `.expand`, 44-byte inputs) are not prefixed by `PK.seed`. Their source is the master-seed coordinate `(j, .val none)` of every user `j` (no mask excludes another user setting its own master seed to the cell's): per cell `n · 2^256 / 2^512 = n·2^-256`. All other cells: one owner by `PK.seed` on `GoodSN`, `2^-128`. So `kappaQN n := 2^-128 + n·2^-256` (no `HiDistinct` trick as in XMSS: SPHINCS's master seed is one 256-bit coordinate of the pinned `TPos`).
* **D7 classical calls.** No `min total (n·…)` term: with `Sl = R = 0` the classical count `K` only enters through `4(q + K)τ`, `(2/|Y×Y|)K`, `(q + K)K·2^-510` and the failure term `K·2^-1000`, all negligible for `K ≤ 2^98`. So each request is charged three full searches: `clsCapSN total = 1 + (3·2^32 + 884)·total + 879 ≤ 2^98` for `total ≤ 2^64`, independent of `n`.
* **D8 failure constant.** The multi-user RecUFail copy proves `K · 2^-1000` (as XMSS) instead of the single-user `K · 2^-200`: `n · |Key| · 2^32 · 2^-2048 ≤ 2^-1000` for `n ≤ 2^128`, which holds on `PDistinct` tables (`le_of_pDistinctS`). With `2^-200` the term `√(K·2^-200)` would be a floor of `7130·2^-64` at `total = 2^64`.
* **D9 one stream per user.** The hidden values are `TValsN n := (a : Fin n × TPos) → TVal a.2` (the pinned single-user `TPos`, `TVal` per user); user `i`'s fresh messages take user `i`'s stream entries `(i, .str j)`; the static covers are `starQN θ i := starCover (streamOf (userOf θ i))`. A global stream would make the per-user cover run-dependent.

## 1. The multi-user game instance

M1 (`Quantum/Qrom/SufCma/MultiGame.lean`, committed) takes `valid` (an internal working note, not included): a win needs every user's transcript valid. XMSS set `valid := xmssValid = decide (NoLeafIndexReused log)` and refused reuse (`refuseMu`). SPHINCS: `sphincsValid := fun _ ↦ true`, no refusal step. Instance: `sch := sphincsRom : SchemeOver RomOracles MasterSeed PublicKey SecretKey Message (Option Signature) Forgery` (`SecretKey = MasterSeed`), `MuAdversary n := SufCma.Multi.MuAdversary n PublicKey Message (Option Signature) Forgery`, `muWinProb sphincsRom sphincsValid n A`, seeds `S0 : Fin n → MasterSeed` uniform (`muWinProb_eq_uniform` with GameT's `prEvent_sampleSeed_rom`).

## 2. Slice table

Lines are estimates. "Copy" = n-user copy of the named single-user file with a user index; "reuse" = imported and applied per user.

| Slice | File(s) | Main statements (section) | Imports / depends on | Reuse vs copy | Lines |
|---|---|---|---|---|---|
| S1 Table | `Multi/Table.lean` | `prefixS`, `IsExpandPos`, `PosN`, `QTableN`, `PDistinct`, `cellOfN`, `cellN_injective_of`, `ownerOf_cellOfN`, `goodN`, `tableN`, `consistent_fillN`, `simulateQ_generateAll` (3.1) | M4 `TableLawOn`, M5 `MultiUser.Owner`, `Sphincs.Hybrid` (`slotF`, `pos_eq_of_cellOf_eq`), `SufCma.MultiGame` | reuse `HonestTable`, `Slots` | 600 |
| S2 Memo | `Multi/Memo.lean` | `SelS`, `KeyMemo`, `SelMemoS`, `MemoAns`, `memoSpecS`, `memoFromS`, charge transfer, `sphincsValid`, `sphincs_muQuantumStronglyUnforgeable_one_iff` (3.2) | `SufCma.MultiOne`, `Sphincs.Template` (types only) | pattern of XMSS `Multi/GameReads` (memo part), `Multi/GameTCalls` (memo charges) | 450 |
| S3 Events | `Multi/Events.lean` | `SelMemN`, `cwUpdN`, `tgtDigestN`, `covTgtN`, `sphTgtQN`, `BadQN`, `epsQN`, graded hypotheses, exempt cells, read flips per owner (3.3) | S1, `Sphincs.Events`, `Sphincs.Cov` | copy of `Sphincs/Events` at the owner | 750 |
| S4 StreamN | `Multi/StreamN.lean` | `labU`, `atU`, `msgLabN`, `msgStoreN`, `StreamInvN`, per-user entry/fall/val renaming lemmas, `streamsOf`, `uavg_streamsOf` (3.4) | `Sphincs.Stream` | copy of `Sphincs/Stream` sections `sim`, `star` with `atU i` | 1000 |
| CovMax (MuCov, running) | `Multi/CovMax*.lean` | `rhoMaxQ`, `rhoMaxQ_one`, `uavg_sq_add_sqrt_starCoverN_table_le`, `rhoMaxR` | `Sphincs.Cov` | | (MuCov) |
| S5 GameReads + Runtime1 | `Multi/GameReads.lean`, `Multi/Runtime1.lean` | read signers with the memo, `SignsSN`, `intertwines_muChallenged_memoFromS`, `evalDistMap_muGame_eq_readsSN`, `qromEvalDistMap_muGame_le_runtime1SN` (4.1) | S1, S2, `Sphincs.GameT` | copy of XMSS `Multi/GameReads`, `Multi/Runtime1` with SPHINCS `GameReads`, regrouping | 900 |
| S6 Classify | `Multi/Classify.lean` | `covTgtP`, `BadQP`, `HwDigestsP`, `win_imp_badQP`, `projU`, `mem_badQN_of_badQP`, `win_imp_badQN` (4.2) | S3, `Sphincs.Classify` | reuse all meet lemmas at `S = ⊥`; copy `win_imp_badQ` body | 400 |
| S7 Template | `Multi/Template.lean` | `TPosN`, `TValsN`, `userOf`, `tabOfN`, `seedsOf`, `thetaOfN`, `tvalsEquivN`, `progTN`, `digPortN`, `selectTN`, `signTN` (memo), `challengeTN`, `pdOK`, `verifyTN`, `muGameT`, `prefixTN`, disc, keepsLab, viewBy (4.3) | S1, S2, S4, `Sphincs.StreamGame` | copy of `Sphincs/Template` plus XMSS `Multi/Template` structure | 1100 |
| S8 GameT | `Multi/GameT.lean` | runtime 1 = realized template at `msgPolN`: `dropRec_muGameT`, `dropsTo_muGameD`, `readsTo_signRN`, `signsSN_signRN`, `runtime1R_muGameT_eqS`, `muWinProb_le_uavg_goodSN` (5.1) | S5, S7 | copy of `Sphincs/GameT` | 800 |
| S9 StreamGameN | `Multi/StreamGame.lean` | `renSim_muGameT`, `uavg_muGameT_msgPolN_eq_strPolN` (5.2) | S4, S7 | copy of `Sphincs/StreamGame` | 500 |
| S10 GameTSel | `Multi/GameTSel.lean` | `memAtS`, `trialReadSN`, `NoSelQS`, `SelPS`, `forallQueries_noSelReadS` (5.3) | S3, S7 | copy of XMSS `Multi/GameTSel`, no leaf-reuse hypothesis | 800 |
| S11 GameTCalls | `Multi/GameTCalls.lean` | `SrcInvN`, pending invariant, `forallQueries_muGameQSN`, `isEncCell`, charges `tChargeSN`/`rChargeSN`, `clsCapSN`, counts, keepsLab (5.4) | S7, `Sphincs.GameTCalls` | copy of XMSS `Multi/GameTCalls` with SPHINCS pieces | 1100 |
| S12 GameTFacts(+Pre) | `Multi/GameTFactsPre.lean`, `Multi/GameTFacts.lean` | `RRegSN`, `muGameQSN`, `prefixQSN`, `m0SN`, HTQ machinery, signer steps with memo, `InvQSN`, `PreFactsQSN`, `prefixFactsQSN` (6.1) | S6, S8, S11, `Sphincs.GameTFacts(Pre)` | copy | 3200 |
| S13 Hybrid | `Multi/Hybrid.lean` | `hidCellsN`, `hwTN`, `GoodSN`, `collTermSN`, `kappaQN`, sources, masses (R2), `p1SN`, `p2SN`, `muWinProb_le_hybridSN` (6.2) | S8, S9, S11 | copy of XMSS `Multi/Hybrid` with SPHINCS `Hybrid` sources | 900 |
| S14 Costs | `Multi/Costs/{Defs,Ports,Bound,PrefixInv,EncRead,Enc,RecUModes,RecUMove,RecUFirst,RecUFail,RecU,Total}.lean` | `BadRQN`, `twPQSN`, `twMaskSN`, `ewPrefixQSN_le`, `tauUN`, `clsBoundSN`, `uavg_twMaskSN_le`, `clsBoundSN_le` (7.1) | S10, S12, S11, S3, `Sphincs.Costs.*` | copy of `Sphincs/Costs/*` at the owner, as XMSS `Multi/Costs/*`; no `Regrind*` | 5000 |
| S15 End | `Multi/End.lean` | `wReadsQSN` (macro), `RunFactsSN`, `winDecompQSN`, `p2SN_le`, `epsBarN`, `uavg_epsQN_le`, `uavg_p2SN_le` (7.2) | S12, S6, S13, S14 (Defs, Bound), CovMax | copy of `Sphincs/End` | 900 |
| S16 Security + BoundValue | `Multi/Security.lean`, `Multi/BoundValue.lean` | `eventTermSN`, `sphincsQromMuBound`, `leanSphincs_qrom_mu_security`, `leanSphincs_qrom_security_one`, `sphincsQromMuBound_le`, corollaries (7.3) | all | pattern of XMSS `Multi/{Security,BoundValue}` | 450 |

Total about 19k lines (single-user SPHINCS QROM chain about 27k).

Waves (a slice may start as soon as the exact contracts it imports are fixed here; it builds once they build):

1. **Wave 1**: S1 Table, S2 Memo, S3 Events, S4 StreamN (and CovMax, running). S3 imports S1's `prefixS`/`PDistinct` (fixed in 3.1, small: S1 publishes them first).
2. **Wave 2**: S5 GameReads+Runtime1 (S1, S2), S6 Classify (S3), S7 Template (S1, S2, S4).
3. **Wave 3**: S8 GameT, S9 StreamGameN, S10 GameTSel, S11 GameTCalls (all on S7).
4. **Wave 4**: S12 GameTFacts(+Pre) (S6, S8, S11), S13 Hybrid (S8, S9, S11).
5. **Wave 5**: S14 Costs (S10, S11, S12, S3), S15 End (S12, S13, S14's `Defs`+`Bound`, which land first).
6. **Wave 6**: S16 Security, BoundValue.

## 3. Wave-1 contracts

Common: `variable {n : ℕ}`; `PairOut := HashOutput × HashOutput` (GameReads); `Qrom.HashDomain` written `HashDomain`; `open Quantum.Qrom.SufCma.Multi (MuPort muAdvSpec MuAdversary cmdCharge hashCharge signCharge signChargeAt MuSignLog withMuSignLog generateAll muGame muWinProb)`; `open Quantum.Sphincs (Key keyOf msgPos Disclosures Covered price)`; `attribute [local irreducible] sphincsRom` in every file that mentions it.

### 3.1 S1 Table (`Multi/Table.lean`)

Imports `Quantum.Qrom.TableLawOn`, `Quantum.Qrom.MultiUser.Owner`, `Quantum.Qrom.Sphincs.Hybrid`, `Quantum.Qrom.SufCma.MultiGame`.

```lean
/-- The `PK.seed` field of an input, by kind: bytes 16..31 of an `H_msg` call (84 bytes), bytes
32..47 of `PRF_msg` (93 bytes), none for the key expansion (44 bytes), else bytes 0..15. -/
def prefixS (x : HashDomain) : Option PublicParameter :=
  if (decodeInput x).length = 84 then some (leAt (decodeInput x) 16 16)
  else if (decodeInput x).length = 93 then some (leAt (decodeInput x) 32 16)
  else if (decodeInput x).length = 44 then none
  else some (leAt (decodeInput x) 0 16)
/-- The key-expansion positions (inputs `leanSPHINCS ‖ SK.seed ‖ 0/1`, no `PK.seed`). -/
def IsExpandPos (p : Pos) : Prop := p.1 = .prfKey ∨ p.1 = .publicSeed     -- + Decidable instance
/-- Slots whose inputs carry `PK.seed` where `slotOfInput pk` checks it. -/
def PrefixedSlot : Slot → Prop | .prfMsg _ => False | .expand _ => False | _ => True
theorem prefixS_cellOf (S0 : MasterSeed) (v : QTable) {p : Pos} (hp : ¬IsExpandPos p) :
    prefixS (cellOf S0 p v) = some v.publicSeed
theorem prefixS_cellOf_expand (S0 : MasterSeed) (v : QTable) {p : Pos} (hp : IsExpandPos p) :
    prefixS (cellOf S0 p v) = none
theorem prefixS_of_slotOf {pk : PublicKey} {x : HashDomain} {s : Slot}
    (h : slotOf pk x = some s) (hs : PrefixedSlot s) : prefixS x = some pk.publicSeed
theorem prefixedSlot_enc (l τ e) : PrefixedSlot (.enc l τ e)        -- and every Struct slot, `.hmsg`
theorem cellOf_expand_eq {S0 S0' : MasterSeed} {v v' : QTable} {p : Pos} (hp : IsExpandPos p)
    (h : cellOf S0 p v = cellOf S0' p v') : S0 = S0'                 -- keyDerivationInput_injective

abbrev PosN (n : ℕ) : Type := Fin n × Pos
abbrev QTableN (n : ℕ) : Type := PosN n → PairOut
def QTableN.user (w : QTableN n) (i : Fin n) : QTable := fun p ↦ w (i, p)
def QTableN.pks (w : QTableN n) : Fin n → PublicKey := fun i ↦ (w.user i).publicKey
/-- Distinct `PK.seed`s. -/
def PDistinct (w : QTableN n) : Prop := Function.Injective fun i ↦ (w.user i).publicSeed
theorem le_of_pDistinctS (h : PDistinct w) : n ≤ 2 ^ 128
def cellOfN (S0 : Fin n → MasterSeed) (a : PosN n) (w : QTableN n) : HashDomain :=
  cellOf (S0 a.1) a.2 (w.user a.1)
theorem cellN_injective_of (hS0 : Function.Injective S0) (hP : PDistinct w) :
    Function.Injective fun a : PosN n ↦ cellOfN S0 a w
theorem ownerOf_cellOfN (hP : PDistinct w) (S0 : Fin n → MasterSeed) (i : Fin n) {p : Pos}
    (hp : ¬IsExpandPos p) :
    MultiUser.ownerOf (fun j ↦ (w.user j).publicSeed) prefixS (cellOfN S0 (i, p) w) = some i
def goodN (S0 : Fin n → MasterSeed) (w : QTableN n) : Prop :=
  (Function.Injective fun a : PosN n ↦ cellOfN S0 a w) ∧ PDistinct w
theorem goodN_of (hS0 : Function.Injective S0) (hP : PDistinct w) : goodN S0 w
def tableN (S0 : Fin n → MasterSeed) : LazyTableOn (PosN n) HashDomain PairOut
  -- cell := cellOfN S0, pre a b := a.2.1.rank < b.2.1.rank, wf by measure, dep from cellOf_congr,
  -- good := goodN S0, inj _ h := h.1
noncomputable instance instDecidablePredGoodTableN (S0) : DecidablePred (tableN S0).good
theorem user_tab_tableN (S0) (F : HashDomain → PairOut) (i : Fin n) :
    ((tableN S0).tab F).user i = (table (S0 i)).tab F
theorem tab_tableN_eq_iff : (tableN S0).tab F = w ↔ ∀ i, Consistent (S0 i) (w.user i) F
theorem consistent_fillN (hw : (tableN S0).good w) (F) (i : Fin n) :
    Consistent (S0 i) (w.user i) ((tableN S0).fill w w F)
theorem simulateQ_generateAll {r : Type → Type} [Monad r] [LawfulMonad r]
    {impl : QueryImpl RomOracles r} {H : HashDomain → HashOutput}
    (himpl : ∀ x, impl (.inr x) = pure (H x)) :
    ∀ (n : ℕ) (S0 : Fin n → MasterSeed) (w : QTableN n), (∀ i, Agrees (S0 i) (w.user i) H) →
      simulateQ impl (generateAll sphincsRom n S0) = pure fun i ↦ ((w.user i).publicKey, S0 i)
```

Proof notes: `cellN_injective_of`: `pos_eq_of_cellOf_eq` gives the same position; `IsExpandPos` case by `cellOf_expand_eq` and `hS0`; else `prefixS_cellOf` on both sides and `hP`. `prefixS_*` only through `slotOfInput_*`, `leAt_of_prefix` (Slots.lean) and length lemmas, never by evaluating `decodeInput`.

### 3.2 S2 Memo (`Multi/Memo.lean`)

Imports `Quantum.Qrom.SufCma.MultiOne`, `Quantum.Qrom.Sphincs.Template` (for `Key`, types).

```lean
/-- A key's counter-search result (single-user `QTable.select`'s type). -/
abbrev SelS : Type := Option (EncodingCounter × Encoding)
/-- One user's memo: per WOTS+C key, its search result once computed. -/
abbrev KeyMemo : Type := Key → Option SelS
abbrev SelMemoS (n : ℕ) : Type := Fin n → KeyMemo
/-- The memo part of an answer: the request's index and the three layers' selections. -/
abbrev MemoAns : Type := Index × (Layer → SelS)
/-- Signing port `.sign i (M, h)`: message `M` of user `i` with user `i`'s memo `h`; answer the
signature and `MemoAns`. -/
abbrev memoSpecS (n : ℕ) : QuantumOracleSpec.{0, 0} :=
  muAdvSpec n (Message × KeyMemo) (Option Signature × MemoAns)
-- local notations: MuPS n := QuantumComp.toIPFunctor LocalSig.instruments.{0}
--   (muAdvSpec n Message (Option Signature)); MemoPS n := … (memoSpecS n)
def SelMemoS.put (T : SelMemoS n) (i : Fin n) (a : MemoAns) : SelMemoS n :=
  Function.update T i fun K ↦ if K = keyOf K.1 a.1 then some (a.2 K.1) else T i K
theorem SelMemoS.put_self (T) (i) (a : MemoAns) (l : Layer) : T.put i a i (keyOf l a.1) = some (a.2 l)
theorem SelMemoS.put_of_ne (T) {i j : Fin n} {a : MemoAns} {K : Key}
    (h : ¬(j = i ∧ K = keyOf K.1 a.1)) : T.put i a j K = T j K
/-- Layer selections from three values. -/
def layerSels (g₀ g₁ g₂ : SelS) : Layer → SelS := fun l ↦ if l.val = 0 then g₀ else if l.val = 1 then g₁ else g₂
def memoFromS {Y : QReg → Type} : {A : QReg} → SelMemoS n → IFreeM (MuPS n) Y A →
    IFreeM (MemoPS n) Y A
  -- .pure, .prim, .hash unchanged; `.sign i M` ↦ `.sign i (M, T i)`, continuation
  -- `memoFromS (T.put i b.down.2) (next (ULift.up b.down.1))`
theorem isChargeBound_memoFromS_of_le {Y} {c : MuPort n Message → ℕ}
    {c' : MuPort n (Message × KeyMemo) → ℕ} (hh : c' .hash ≤ c .hash)
    (hs : ∀ i r h, c' (.sign i (r, h)) ≤ c (.sign i r)) {A} (x : IFreeM (MuPS n) Y A)
    (T : SelMemoS n) {m : ℕ} (hx : IFreeM.IsChargeBound x (cmdCharge c) m) :
    IFreeM.IsChargeBound (memoFromS T x) (cmdCharge c') m
-- instances used: hashCharge, signCharge, signChargeAt i (each `le_rfl`)
def sphincsValid : SufCma.SignLog Message (Option Signature) → Bool := fun _ ↦ true
theorem allValid_sphincsValid (log : MuSignLog n Message (Option Signature)) :
    log.allValid sphincsValid = true
abbrev MuAdversaryS (n : ℕ) : Type 1 :=
  SufCma.Multi.MuAdversary n PublicKey Message (Option Signature) Forgery
theorem sphincs_muQuantumStronglyUnforgeable_one_iff {limit : ℕ} {bound : ℕ → ℝ≥0∞} :
    SufCma.Multi.MuQuantumStronglyUnforgeable sphincsRom sphincsValid 1 limit limit bound ↔
      SufCma.QuantumStronglyUnforgeable sphincsRom limit bound
```

### 3.3 S3 Events (`Multi/Events.lean`)

Imports S1, `Quantum.Qrom.Sphincs.Events`. Register `RomReg HashDomain PairOut (SelMemN n)`.

```lean
abbrev SelMemN (n : ℕ) : Type := Fin n → SelMem          -- single-user SelMem per user
-- named instances (instFintypeSelMemN, instDecidableEqSelMemN)
def ownerS (pk : Fin n → PublicKey) (x : HashDomain) : Option (Fin n) :=
  MultiUser.ownerOf (fun i ↦ (pk i).publicSeed) prefixS x
def tgtDigestN (pk : Fin n → PublicKey) (hon : Fin n → HonestCells)
    (W : Database HashDomain PairOut) (m : SelMemN n) (x : HashDomain) : Option Digest :=
  (ownerS pk x).bind fun i ↦ tgtDigest (pk i) (hon i) W (m i) x
def covTgtN (pk : Fin n → PublicKey) (S : Fin n → Disclosures) (W : Hw PairOut HashDomain)
    (_m : SelMemN n) (x : HashDomain) : Set PairOut :=
  {ω | hmsgCall x = some 0 ∧ W.1 x = none ∧ ∃ i, ownerS pk x = some i ∧ Covered (S i) (pairView ω)}
def sphTgtQN (pk) (hon) (S) (W : Hw PairOut HashDomain) (m : SelMemN n) (x) : Set PairOut :=
  {ω | tgtDigestN pk hon W.1 m x = some (pairDigest ω) ∨ ω ∈ covTgtN pk S W m x}
abbrev BadQN (pk : Fin n → PublicKey) (hon : Fin n → HonestCells) (S : Fin n → Disclosures) :
    Set (RomReg HashDomain PairOut (SelMemN n)) := CellTargetBad (sphTgtQN pk hon S)
/-- The fresh fraction: `2^-128` plus the worst user's price. -/
noncomputable def epsQN (S : Fin n → Disclosures) : ℝ≥0∞ :=
  (2 ^ 128 : ℝ≥0∞)⁻¹ + ⨆ i, ENNReal.ofReal (price (S i))
theorem mem_badQN_iff, upClosed_slice_badQN (W m), not_mem_badQN_start (W₀ m₀),
  empty_not_mem_badQN (m₀)
theorem freshBound_slice_badQN (W : Hw PairOut HashDomain) (m : SelMemN n) (t : ℕ) :
    FreshBound (slice (BadQN pk hon S) W m) t (epsQN S)
def ExemptCellN (pk) (hon) (z : HashDomain) : Prop := ∀ i, ownerS pk z = some i → ExemptCell (pk i) (hon i) z
theorem flipCost_programH_badQN_eq_zero {z} (hz : ExemptCellN pk hon z) (a : PairOut) (hσ : σ.PosSemidef) :
    flipCost (BadQN pk hon S) (hwProgKraus (.programH z a)) 0 σ = 0
def cwUpdN (i : Fin n) (K : Key) (z : HashDomain) : SelMemN n → Option PairOut → SelMemN n :=
  fun m o ↦ Function.update m i (cwUpd K z (m i) o)
theorem cwUpdN_some, cwUpdN_some_of_none, cwUpdN_none, cwUpdN_apply_of_ne
def unselMemN (i : Fin n) (K : Key) : Set (SelMemN n) := {m | m i K = none}
theorem not_mem_badQN_read_keep, card_flip_readCwN_le, flipCost_selectReadCwN_le,
  selectReadCwNE_le, survive_selectReadN_le   -- single-user statements at the owner `i` of `z`
```

Proof notes: fresh fraction: a cell has at most one owner; Struct/Enc part `pairFiber_div_card` (`2^-128`), Cov part `card_covTgt_div_le` at `S i ≤ ⨆` (`le_iSup`). A target needs `slotOf (pk i) x = some s` with `PrefixedSlot s` (Struct slots, `.enc`, `.hmsg`), so `prefixS x = some (pk i).publicSeed` (`prefixS_of_slotOf`): the owner of a target cell is the key's user when the `PK.seed`s are distinct.

### 3.4 S4 StreamN (`Multi/StreamN.lean`)

Imports `Quantum.Qrom.Sphincs.Stream`. Generic over `{P J : Type} {N : ℕ} [DecidableEq P] [DecidableEq J]`, the coordinate type `Fin n × SPos P J N`, values `fun a ↦ SVal Ω a.2`. One renaming for all users at once (user `i`'s part of the label is renamed by the single-user `msgLab`, others kept):

```lean
def atU (i : Fin n) (T : Finset (SPos P J N)) : Finset (Fin n × SPos P J N) := {i} ×ˢ T
theorem mem_atU : (j, s) ∈ atU i T ↔ j = i ∧ s ∈ T
def labU (L : Finset (Fin n × SPos P J N)) (i : Fin n) : Finset (SPos P J N) :=
  (L.filter fun a ↦ a.1 = i).image Prod.snd
theorem labU_union_atU_self, labU_union_atU_of_ne, labU_empty
@[irreducible] noncomputable def msgLabN (L : Finset (Fin n × SPos P J N)) : Finset (Fin n × SPos P J N) :=
  Finset.univ.biUnion fun i ↦ atU i (msgLab (labU L i))           -- `mem_msgLabN`
noncomputable def msgStoreN (L) (σ : Store (S := Fin n × SPos P J N) fun a ↦ SVal Ω a.2) : Store …
  -- user i's part is `msgStore (labU L i) (σ restricted to user i)`
structure StreamInvN (L) (σ) : Prop where user : ∀ i, StreamInv (labU L i) (storeU σ i)  -- storeU σ i := fun s ↦ σ (i, s); built API: an internal working note (not included)
theorem streamInvN_empty, msgLabN_empty, msgStoreN_empty
theorem renSim_revealThen_valN   -- ValOnly reveals of any user (single-user renSim_revealThen_val)
theorem renSim_revealEntryN (i) …, renSim_revealFallN (i) …   -- reveals at user i, stream index of
  -- labU L i (single-user renSim_revealEntry/renSim_revealFall at user i)
theorem portSim_selfN, fill_msgStoreN_dig_entry, fill_msgStoreN_dig_fall
def streamsOf {Ω} (v : (a : Fin n × SPos P J N) → SVal Ω a.2) : Fin n → Fin N → Ω :=
  fun i j ↦ v (i, .str j)
theorem uavg_streamsOf {Ω} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype P] [Fintype J]
    (g : (Fin n → Fin N → Ω) → ℝ≥0∞) :
    uavg (fun v : (a : Fin n × SPos P J N) → SVal Ω a.2 ↦ g (streamsOf v)) = uavg g
```

The exact `RenSim` hypotheses are those of `Quantum/Sphincs/Assembly/Stream.lean` (`RenSim rl rs G P x y`, `evalDistMap_sampled_eq_of_renSim`) at `rl := msgLabN`, `rs := msgStoreN`, `G := StreamInvN`; statements are the single-user ones of `Quantum/Qrom/Sphincs/Stream.lean` lines 1028-1120 with the reveal sets wrapped in `atU i` and the label read through `labU · i`. `uavg_streamsOf` from a split `streamSplitN` as `streamSplit` (Stream.lean:1186).

Also in S4: `noncomputable def extWN {T : Finset (Fin n × SPos P J N)} (w : RevealVals (fun a ↦ SVal Ω a.2) T) : (a : Fin n × SPos P J N) → SVal Ω a.2` (single-user `extW`, Stream.lean:503) with `extWN_of_mem`, and `def SValsN.user (v) (i : Fin n) : (s : SPos P J N) → SVal Ω s := fun s ↦ v (i, s)`.

## 4. Wave-2 contracts

### 4.1 S5 GameReads + Runtime1 (`Multi/GameReads.lean`, `Multi/Runtime1.lean`)

Imports S1, S2, `Quantum.Qrom.Sphincs.GameT` (single-user `GameReads`: `romReadImpl`, `readsProgram`, `intertwines_liftH`, `intertwines_of_classicalOn_readsTo`, `readsTo_readsProgram`; HonestTable: `Agrees`, `agrees_regroup`, `signReads_sign`, `eval_sign`; GameT: `readsTo_grindT`, `regroup_encCell`). Mirror XMSS `Multi/GameReads.lean` (memo moved to the adversary side; the memo's exactness is reproven at the read level, no game-level memo hop). The oracle of runtime 1 is `regroup hmsgRoute F`, `F : HashDomain → PairOut`.

```lean
/-- The selection of key `K` of table `v` against `H` (`QTable.select` on the value `K` signs). -/
def keySel (v : QTable) (H : HashDomain → HashOutput) (K : Key) : SelS :=
  v.select H K.1 K.2.1 K.2.2 (v.valuePos (msgPos K))
theorem keySel_keyOf (v H l idx) : keySel v H (keyOf l idx) = v.layerSelect H idx l  -- layerSelect_eq
/-- The memo answer of the honest signer of `v` on `M`. -/
def memoAnsOf (v : QTable) (H) (M : Message) : MemoAns :=
  (v.index M, fun l ↦ v.layerSelect H (v.index M) l)
/-- A read signer: user, message, user's memo, register. -/
abbrev SignerSN (M : Type) [Fintype M] [DecidableEq M] (n : ℕ) : Type 1 :=
  Fin n → Message → KeyMemo → (B : QReg) →
    QComp (hwReadSpec PairOut HashDomain M) B B (Option Signature × MemoAns)
noncomputable def signAtSN (i : Fin n) (q : Message × KeyMemo) (E : QReg) {A : QReg}
    (ℓ : A ≃ (memoSpecS n).In (.sign i q) × E) {spec} (sgn : (B : QReg) → QComp spec B B (Option Signature × MemoAns)) :
    QComp spec A (QReg.of ((memoSpecS n).Out (.sign i q) × E)) (Option Signature × MemoAns)
def noKeysS : Fin n → SecretKey := fun _ ↦ 0
noncomputable def challengeWithSN (sgn : SignerSN M n) : CommandSubstitution (MemoPS n) (… (hwReadSpec PairOut HashDomain M))
  -- prim, hash: (liftH (regroupCalls hmsgRoute (muChallenge sphincsRom noKeysS A c))).liftOrdinary
  -- `.sign i q`: signAtSN i q E ℓ (sgn i q.1 q.2), answer ⟨ULift.up l.2, l.1.symm⟩
def pdOK (pks : Fin n → PublicKey) : Bool :=
  @decide (Function.Injective fun i ↦ (pks i).publicSeed) (Classical.propDecidable _)
theorem pdOK_eq_true (h : Function.Injective fun i ↦ (pks i).publicSeed) : pdOK pks = true
noncomputable def gameReadsWithSN (sgn : SignerSN M n) (pks : Fin n → PublicKey)
    (valid : SufCma.SignLog Message (Option Signature) → Bool) (A : MuAdversaryS n) :
    QComp (hwReadSpec PairOut HashDomain M) (QReg.of Unit) (QReg.of Unit) Bool :=
  QuantumComp₂.bind (IFreeM.substitute (challengeWithSN M sgn)
    (memoFromS (fun _ _ ↦ none) (withMuSignLog (A pks)))) fun run ↦
    ((readsProgram M _ (sphincsRom.verify (pks run.1.1) run.1.2)).map Prod.fst).bind fun b ↦
      QuantumComp₂.pure (pdOK pks && sphincsRom.winningCondition (run.2.user run.1.1) run.1.2 &&
        run.2.allValid valid && b)
-- variables (t W m) as single-user GameReads
def SelMemoSOK (w : QTableN n) (H : HashDomain → HashOutput) (T : SelMemoS n) : Prop :=
  ∀ i K o, T i K = some o → o = keySel (w.user i) H K
def SignsSN (w : QTableN n) (sgn : SignerSN M n) : Prop :=
  ∀ i M h B, (∀ K o, h K = some o → o = keySel (w.user i) (regroup hmsgRoute (overwrite W t).1) K) →
    ReadsTo t W m (sgn i M h B)
      ((w.user i).signature (regroup hmsgRoute (overwrite W t).1) M,
        memoAnsOf (w.user i) (regroup hmsgRoute (overwrite W t).1) M)
theorem intertwines_muChallenged_memoFromS {S0 : Fin n → MasterSeed} {w : QTableN n}
    (hv : ∀ i, Consistent (S0 i) (w.user i) (overwrite W t).1) {sgn : SignerSN M n}
    (hsgn : SignsSN t W m w sgn) {C : QReg} {α : Type} {A : QReg}
    (x : IFreeM (MuPS n) (QuantumComp₂.Leaf C α) A) (T : SelMemoS n)
    (hT : SelMemoSOK w (regroup hmsgRoute (overwrite W t).1) T) :
    DSubInstrument.Intertwines ((hwAt W m).amplifyLeft A) (fun _ ↦ (hwAt W m).amplifyLeft C)
      ((additiveOracleRuntime (regroup hmsgRoute (overwrite W t).1)).run₂ .instruments
        (muChallenged sphincsRom S0 x))
      ((spongeFnReadRuntime PairOut HashDomain t W m).run₂ .instruments
        ((memoFromS T x).substitute (challengeWithSN M sgn)))
theorem evalDistMap_muGame_eq_readsSN {S0 : Fin n → MasterSeed} {w : QTableN n}
    (hv : ∀ i, Consistent (S0 i) (w.user i) (overwrite W t).1) (hP : PDistinct w)
    {sgn : SignerSN M n} (hsgn : SignsSN t W m w sgn) (valid) (A : MuAdversaryS n)
    (ρ : SubState (QReg.of Unit)) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, QuantumComp₂.Leaf (QReg.of Unit) Bool u) → γ) :
    (additiveOracleRuntime (regroup hmsgRoute (overwrite W t).1)).evalDistMap .instruments
        (muGame sphincsRom valid S0 A) ρ f =
      (spongeFnReadRuntime PairOut HashDomain t W m).evalDistMap .instruments
        (gameReadsWithSN M sgn (fun i ↦ (w.user i).publicKey) valid A) ρ f
```

The memo exactness: a key signs one fixed value (`msgPos_eq`) and the selection is a function of `H` (`QTable.select`), so a memoized `keySel` equals the recomputed one; `SelMemoSOK` is kept by `T.put i (memoAnsOf …)` (`keySel_keyOf`). Runtime1 (`Multi/Runtime1.lean`), as XMSS `Multi/Runtime1` with single-user `Runtime1`'s regrouping:

```lean
theorem runtime1_muGame_eq_readsSN (S0) (hw : (tableN S0).good w) (m₀ : M)
    (hsgn : ∀ t, SignsSN t ((tableN S0).hwOf w) m₀ w sgn) (valid) (A) (ρ) (f) :
    (spongeHardwiredReadRuntime PairOut HashDomain ((tableN S0).hwOf w) m₀).evalDistMap .instruments
        (gameReadsWithSN M sgn (fun i ↦ (w.user i).publicKey) valid A) ρ f =
      (spongeHardwiredReadRuntime PairOut HashDomain ((tableN S0).hwOf w) m₀).evalDistMap .instruments
        (liftH (regroupCalls hmsgRoute (muGame sphincsRom valid S0 A))).liftOrdinary ρ f
theorem qromEvalDistMap_muGame_le_tableS (S0) (m₀ : M) (valid) (A)
    (y : QTableN n → QComp (hwReadSpec PairOut HashDomain M) (QReg.of Unit) (QReg.of Unit) Bool)
    (ρ) (f) (hy : ∀ w, (tableN S0).good w → runtime1 [y w] = runtime1 [liftH (regroupCalls … muGame)])
    (s : Set γ) :
    qromEvalDistMap .instruments (muGame sphincsRom valid S0 A) ρ (fun _ ↦ f) s ≤
      (Fintype.card (QTableN n) : ℝ≥0∞)⁻¹ * #{w | ¬(tableN S0).good w} +
        ∑ w, (Fintype.card (QTableN n) : ℝ≥0∞)⁻¹ * (if (tableN S0).good w then
          (spongeHardwiredReadRuntime PairOut HashDomain ((tableN S0).hwOf w) m₀).evalDistMap
            .instruments (y w) ρ f s else 0)
```
(`qromEvalDistMap_regroup hmsgRoute`, then M4's `qromEvalDistMap_apply_le_tableAvg_good` at `Y := PairOut`.)

### 4.2 S6 Classify (`Multi/Classify.lean`)

Imports S3, `Quantum.Qrom.Sphincs.Classify`. The single-user `win_imp_badQ` (Classify.lean:810) is restated with a prefixed Cov target and prefixed `HwDigests` (other users' digest cells are hardwired too); its meet lemmas (`payload_meet`, `chain_meet`, `tree_meet`, `leaf_meet`, `forsTree_meet`, `forsRoots_meet`, `layer_meet`) are reused unchanged at `S := ⊥` (no Cov target), since `BadQ pk hon ⊥ ⊆ BadQP pk hon S`.

```lean
def covTgtP (pk : PublicKey) (S : Disclosures) (W : Hw PairOut HashDomain) (m : SelMem)
    (x : HashDomain) : Set PairOut := {ω | ω ∈ covTgt S W m x ∧ prefixS x = some pk.publicSeed}
def sphTgtQP (pk hon S) (W) (m : SelMem) (x) : Set PairOut :=
  {ω | ω ∈ structTgtQ pk hon W m x ∨ ω ∈ covTgtP pk S W m x}
abbrev BadQP (pk : PublicKey) (hon : HonestCells) (S : Disclosures) :
    Set (RomReg HashDomain PairOut SelMem) := CellTargetBad (sphTgtQP pk hon S)
theorem badQ_bot_subset_badQP : BadQ pk hon ⊥ ⊆ BadQP pk hon S
def HwDigestsP (S0 : MasterSeed) (v : QTable) (s : RomReg HashDomain PairOut SelMem)
    (msgs : List Message) : Prop :=
  ∀ x ω, hmsgCall x = some 0 → prefixS x = some v.publicSeed → s.2.1.1 x = some ω →
    ∃ M ∈ msgs, x = cellOf S0 (digPos M) v ∧ ω = v (digPos M)
theorem win_imp_badQP (S0 : MasterSeed) (v : QTable) (H : HashDomain → HashOutput)
    (S : Disclosures) (s : RomReg HashDomain PairOut SelMem) (log : QueryLog SigningOracleSpec)
    (forgery : Forgery) (hlog : ∀ r ∈ log, r.2 = v.signature H r.1)
    (hM : ∀ r ∈ log, Records v H s.2.2 r.1) (hEx : HwKnown S0 v H s (log.map Sigma.fst))
    (hD : HwDigestsP S0 v s (log.map Sigma.fst))
    (hcov : ∀ r ∈ log, Covered S (pairView (v (digPos r.1))))
    (hfresh : ¬SignerReturnedForgery id log forgery.message forgery.signature)
    (hverify : (honestEval (regroup hmsgRoute (viewP (unionH s)))
      (sphincsRom.verify v.publicKey forgery)).1 = true)
    (hreads : ∀ c ∈ (honestEval (regroup hmsgRoute (viewP (unionH s)))
      (sphincsRom.verify v.publicKey forgery)).2, (unionH s (hmsgRoute (c, false)).1).isSome) :
    s ∈ BadQP v.publicKey (QTable.honCell S0 v) S
def projU (i : Fin n) (s : RomReg HashDomain PairOut (SelMemN n)) : RomReg HashDomain PairOut SelMem :=
  (s.1, s.2.1, s.2.2 i)
theorem unionH_projU (i s) : unionH (projU i s) = unionH s
theorem mem_badQN_of_badQP {pk : Fin n → PublicKey} {hon} {S}
    (hP : Function.Injective fun j ↦ (pk j).publicSeed)
    (hhon : ∀ j sl, (hon j sl).isSome → PrefixedSlot sl) {s} {i : Fin n}
    (h : projU i s ∈ BadQP (pk i) (hon i) (S i)) : s ∈ BadQN pk hon S
def honCellN (S0 : Fin n → MasterSeed) (w : QTableN n) : Fin n → HonestCells :=
  fun i ↦ QTable.honCell (S0 i) (w.user i)
theorem prefixedSlot_of_honCell (S0 v) : ∀ sl, (QTable.honCell S0 v sl).isSome → PrefixedSlot sl
theorem win_imp_badQN (S0 : Fin n → MasterSeed) (w : QTableN n) (hP : PDistinct w) (H) (S)
    (s : RomReg HashDomain PairOut (SelMemN n)) (i : Fin n) (log) (forgery)
    -- hypotheses of win_imp_badQP at (S0 i, w.user i, S i, projU i s); hverify/hreads at unionH s
    : s ∈ BadQN w.pks (honCellN S0 w) S
```
`win_imp_badQN` (the `n`-user form) is in S6 (full statement: an internal working note, not included). Proof of `mem_badQN_of_badQP`: a Struct/Enc target needs `slotOf (pk i) x = some s` with `PrefixedSlot s` (`prefixS_of_slotOf`; `hhon` excludes Struct targets at the `.prfMsg`/`.expand` slots, which have no owner), a `covTgtP` target `prefixS x = some (pk i).publicSeed`; with `hP` the owner is `i` (M5 `ownerOf_eq_some`).

### 4.3 S7 Template (`Multi/Template.lean`)

Imports S1, S2, S4, `Quantum.Qrom.Sphincs.GameT` (`TPads`, `tvalsEquiv`), `Quantum.Qrom.Sphincs.StreamGame`. Mirror single-user `Template` (signer, digest port, policies) with XMSS `Multi/Template`'s structure (user index, `atU`, `memoSpec` challenger). **As built** (BUILT, API in an internal working note, not included): S7 also owns `noKeysS`, `pdOK`, `pdOK_eq_true`, `signAtSN` (S5's statements; S5 imports Template, decided by MuCosts); extra `thetaOfPadsN`, `need_progTN`, `need_digPortN`, `realize_digPortN`, `atU_digNeed_subset`, `disc_mapTN`, `keepsLab_mapTN`, `disc/keepsLab_selOrMemoTN`, `disc/keepsLab_publishAllTN`; `tabRN_restrictTo_congr (hU : ∀ s ∈ U, (i, s) ∈ T) θ : ∀ s ∈ U, pairAt (SValsN.user (extWN (restrictTo T θ)) i) s = pairAt (userOf θ i) s`.

```lean
abbrev TPosN (n : ℕ) : Type := Fin n × TPos
abbrev TValN (n : ℕ) : TPosN n → Type := fun a ↦ TVal a.2
abbrev TValsN (n : ℕ) : Type := (a : TPosN n) → TValN n a
def userOf (θ : TValsN n) (i : Fin n) : TVals := fun s ↦ θ (i, s)
def tabOfN (θ : TValsN n) : QTableN n := fun a ↦ tabOf (userOf θ a.1) a.2
def seedsOf (θ : TValsN n) : Fin n → MasterSeed := fun i ↦ seedOf (userOf θ i)
def thetaOfN (S0 : Fin n → MasterSeed) (w : QTableN n) : TValsN n :=
  fun a ↦ thetaOf (S0 a.1) (w.user a.1) a.2
theorem userOf_thetaOfN, (QTableN.user (tabOfN θ) i = tabOf (userOf θ i)) user_tabOfN (rfl),
  tabOfN_thetaOfN, seedsOf_thetaOfN, userOf_update_self, userOf_update_of_ne
def tvalsEquivN : TValsN n ≃ ((Fin n → MasterSeed) × QTableN n) × (Fin n → TPads)
theorem uavg_seedsOf_tabOfN (F : (Fin n → MasterSeed) → QTableN n → ℝ≥0∞) :
    uavg (fun θ ↦ F (seedsOf θ) (tabOfN θ)) = uavg (fun x : (Fin n → MasterSeed) × QTableN n ↦ F x.1 x.2)
-- instances, named: instDecidableEqHwRegTPosN, instFintypeHwRegTPosN
--   (HwReg PairOut HashDomain (Finset (TPosN n) × M), `set_option synthInstance.maxSize 2000 in`)
noncomputable def tabRN {T : Finset (TPosN n)} (w : RevealVals (TValN n) T) (i : Fin n) : QTable :=
  tabOf (SValsN.user (extWN w) i)
noncomputable def pairRN {T} (w : RevealVals (TValN n) T) (i : Fin n) (s : TPos) : PairOut :=
  pairAt (SValsN.user (extWN w) i) s
theorem tabRN_restrictTo_congr, pairRN_restrictTo (h : (i, s) ∈ T) θ : pairRN (restrictTo T θ) i s = pairAt (userOf θ i) s
def goodQN : LazyProg PairOut HashDomain (TPosN n) (TValN n) → Prop := fun _ ↦ True
noncomputable def progTN (i : Fin n) (p : Pos) : LazyProg PairOut HashDomain (TPosN n) (TValN n) :=
  .programH (atU i (progNeed p)) fun w ↦ (cellOf 0 p (tabRN w i), tabRN w i p)
theorem realize_progTN (hp : p.1.IsStruct) (i) (θ) : (progTN i p).realize θ =
  .programH (cellOf (seedsOf θ i) p (tabOf (userOf θ i))) (tabOf (userOf θ i) p)
noncomputable def digPortN (pol : DigestPolicy) (i : Fin n) (L : Finset (TPosN n)) (msg : Message) :
    LazyProg PairOut HashDomain (TPosN n) (TValN n) :=
  .programH (atU i (digNeed pol (labU L i) msg)) fun w ↦
    (digestCell (tabRN w i).publicSeed (tabRN w i).root ((tabRN w i).randomizer msg) msg 0,
      pairRN w i (pol.out (labU L i) msg))
theorem realize_digPortN_msgPol (i L msg θ) : (digPortN msgPol i L msg).realize θ =
  .programH (cellOf (seedsOf θ i) (digPos msg) (tabOf (userOf θ i))) (tabOf (userOf θ i) (digPos msg))
noncomputable def digestTN (pol) (i) (L) (msg) {T} (w : RevealVals (TValN n) T) : MessageDigest :=
  digestOfPair (pairRN w i (pol.out (labU L i) msg))
abbrev XSpecSN (M : Type) [Fintype M] [DecidableEq M] (n : ℕ) : QuantumOracleSpec.{0, 0} :=
  tmplSpec PairOut HashDomain (TPosN n) (TValN n) M goodQN
-- variable (M) [Fintype M] [DecidableEq M] (upd : Fin n → TrialUpd M)   -- canonical: cwUpdN
noncomputable def progPosN (i) (B) : List Pos → QComp (XSpecSN M n) B B Unit
noncomputable def selectTN (i : Fin n) (seed : PublicParameter) (B : QReg) (K : Key) : QComp (XSpecSN M n) B B SelS :=
  revealThen goodQN (atU i {vcoord (msgPos K)}) fun r₀ ↦
    readLiftQ goodQN (grindT M (upd i) seed B K ((tabRN r₀.1 i).valuePos (msgPos K)) encodingAttemptLimit 0)
noncomputable def selOrMemoTN (i seed B K) : Option SelS → QComp (XSpecSN M n) B B SelS
  | some o => QuantumComp₂.pure o            -- memo hit: no reveal, no read
  | none => selectTN M upd i seed B K
noncomputable def forsOpenTN (i B idx lv), publishTN (i B K c x)            -- reveal atU i (…), progPosN i
noncomputable def publishAllTN (i B idx lv R) : SelS → SelS → SelS → QComp (XSpecSN M n) B B (Option Signature)
noncomputable def signTN (pols : Fin n → DigestPolicy) (i : Fin n) (B : QReg) (msg : Message)
    (h : KeyMemo) : QComp (XSpecSN M n) B B (Option Signature × MemoAns) :=
  revealThen goodQN (atU i {seedC, rootC, rndC msg}) fun r₁ ↦
  revealThen goodQN (atU i ((pols i).need (labU r₁.2.1 i) msg)) fun r₂ ↦
  progThen (digPortN (pols i) i r₁.2.1 msg) trivial <|
  (selOrMemoTN M upd i (tabRN r₁.1 i).publicSeed B (keyOf 0 (digestIndex (digestTN (pols i) i r₁.2.1 msg r₂.1)))
      (h (keyOf 0 (digestIndex (digestTN …))))).bind fun g₀ ↦
  (… layer 1 …).bind fun g₁ ↦ (… layer 2 …).bind fun g₂ ↦
  (publishAllTN M i B (digestIndex d) (digestForsLeaves d) ((tabRN r₁.1 i).randomizer msg) g₀ g₁ g₂).map
    fun s ↦ (s, (digestIndex d, layerSels g₀ g₁ g₂))          -- d := digestTN (pols i) i r₁.2.1 msg r₂.1
noncomputable def challengeTN (pols : Fin n → DigestPolicy) : CommandSubstitution (MemoPS n) (… (XSpecSN M n))
  -- prim/hash: readLift goodQN ((liftH (regroupCalls hmsgRoute (muChallenge sphincsRom noKeysS A c))).liftOrdinary
  --   (t := hwReadCmdSpec PairOut HashDomain M));
  -- `.sign i q`: signAtSN i q E ℓ (fun B ↦ signTN M upd pols i B q.1 q.2), answer ⟨ULift.up l.2, l.1.symm⟩
noncomputable def challengedTN (pols) (x : QComp (memoSpecS n) A B α) : QComp (XSpecSN M n) A B α
def pkRevealN : Finset (TPosN n) := Finset.univ ×ˢ pkReveal
noncomputable def pksT {T} (w : RevealVals (TValN n) T) : Fin n → PublicKey := fun i ↦ (tabRN w i).publicKey
abbrev MuRunS (n : ℕ) : Type := (Fin n × Forgery) × MuSignLog n Message (Option Signature)
@[irreducible] noncomputable def readsThenTN {α β} (oa : OracleComp RomOracles α) (f : α → β) :
    QComp (XSpecSN M n) (QReg.of Unit) (QReg.of Unit) β :=
  (readLiftQ goodQN ((readsProgram M _ oa).map Prod.fst)).bind fun a ↦ QuantumComp₂.pure (f a)
theorem readsThenTN_eq                                              -- the only way to unfold it
noncomputable def verifyTN (valid) (x : (Fin n → PublicKey) × MuRunS n) : QComp (XSpecSN M n) 1 1 Bool :=
  readsThenTN M (sphincsRom.verify (x.1 x.2.1.1) x.2.1.2) fun b ↦
    pdOK x.1 && sphincsRom.winningCondition (x.2.2.user x.2.1.1) x.2.1.2 && x.2.2.allValid valid && b
noncomputable def muGameT (pols) (valid) (A : MuAdversaryS n) : QComp (XSpecSN M n) (QReg.of Unit) (QReg.of Unit) Bool :=
  revealThen goodQN pkRevealN fun r₀ ↦
    (challengedTN M upd pols (memoFromS (fun _ _ ↦ none) (withMuSignLog (A (pksT r₀.1))))).bind fun run ↦
      verifyTN M valid (pksT r₀.1, run)
noncomputable def prefixTN (pols) (A) : QComp (XSpecSN M n) (QReg.of Unit) (QReg.of Unit) ((Fin n → PublicKey) × MuRunS n)
theorem muGameT_eq_prefixTN_bind : muGameT M upd pols valid A = (prefixTN M upd pols A).bind (verifyTN M valid)
def msgPolN (n : ℕ) : Fin n → DigestPolicy := fun _ ↦ msgPol
noncomputable def strPolN (n : ℕ) : Fin n → DigestPolicy := fun _ ↦ strPol
theorem disc_selectTN, disc_signTN, disc_challengeTN, disc_prefixTN, disc_verifyTN,
  disc_muGameT (pols valid A T) : Disc (muGameT M upd pols valid A) T
theorem keepsLab_* (same list), keepsLab_muGameT
theorem viewBy_muGameT (pols valid A m₀ ρ j), viewByOn_muGameT (pols valid A m₀ ρ j)
```
Reveal discipline (for S11's sources): `pkRevealN` (all users' `PK.seed`, `PK.root`); per request of user `i`: `atU i {seedC, rootC, rndC M}`, `atU i (pol.need …)`, per memo miss `atU i {vcoord (msgPos K)}`; when all three selections are `some`, `atU i (forsReveal idx lv)` and `atU i (layerReveal (keyOf l idx) x_l)`. Programs: user `i`'s digest cell and `forsPos`, `layerPos` positions exactly when revealed. Trial reads read encoding cells only.

## 5. Wave-3 contracts

### 5.1 S8 GameT (`Multi/GameT.lean`): runtime 1 is the realized template at `msgPolN`

Copy of single-user `GameT` (`readsThenR`, `selectR`, `signR`, `gameD`, `gameReadsT`, `dropRec_*`, `ProgsOfQ`, `dropsTo_*`, `readsTo_signR`) with a user index and the memo: `selectRN … h` reads nothing on a memo hit.

```lean
noncomputable def hwTN (θ : TValsN n) : Hw PairOut HashDomain := (tableN (seedsOf θ)).hwOf (tabOfN θ)
theorem hwTN_thetaOfN : hwTN (thetaOfN S0 w) = (tableN S0).hwOf w        -- (pads ignored: via tvalsEquivN)
noncomputable def signRN (M) [Fintype M] [DecidableEq M] (θ : TValsN n) : SignerSN M n
-- AS BUILT: no `hw`, any `W` (the signer reads only trials; no table goodness needed)
theorem signsSN_signRN (M) [Fintype M] [DecidableEq M] (θ : TValsN n) (t) (W) (m : M) :
    SignsSN t W m (tabOfN θ) (signRN M θ)
-- AS BUILT: at `msgPolN n` (muGameDN realizes the `msgPol` digest port), no `pols` argument
theorem dropRec_muGameT (θ) (upd) (valid) (A) :
    DropRec (TPosN n) (realizeT θ (muGameT M upd (msgPolN n) valid A)) (muGameDN θ valid A)
theorem runtime1R_muGameT_eqS {M} [Fintype M] [DecidableEq M] (upd : Fin n → TrialUpd M) (θ : TValsN n)
    (hw : (tableN (seedsOf θ)).good (tabOfN θ)) (valid) (A : MuAdversaryS n) (m₀ : Finset (TPosN n) × M) (ρ) (f) :
    (runtime1R PairOut HashDomain (hwTN θ) m₀).evalDistMap .instruments
        (realizeT θ (muGameT M upd (msgPolN n) valid A)) ρ f =
      (spongeHardwiredReadRuntime PairOut HashDomain (hwTN θ) ()).evalDistMap .instruments
        (liftH (regroupCalls hmsgRoute (muGame sphincsRom valid (seedsOf θ) A))).liftOrdinary ρ f
theorem muWinProb_le_uavg_goodSN {M} … (upd) (valid) (A) (m₀) :
    muWinProb sphincsRom valid n A ≤ uavg (fun θ : TValsN n ↦
      (if (tableN (seedsOf θ)).good (tabOfN θ) then 0 else 1) +
        if (tableN (seedsOf θ)).good (tabOfN θ) then (runtime1R PairOut HashDomain (hwTN θ) m₀).evalDistMap
          .instruments (realizeT θ (muGameT M upd (msgPolN n) valid A)) (SubState.basis ()) winObsQ {true} else 0)
```
(`muWinProb_eq_uniform` with `prEvent_sampleSeed_rom`, `qromEvalDistMap_muGame_le_tableS`, `uavg_seedsOf_tabOfN`; `hP` of `evalDistMap_muGame_eq_readsSN` from `hw.2`.)

### 5.2 S9 StreamGameN (`Multi/StreamGame.lean`)

Copy of single-user `StreamGame` over S4's per-user renaming.

```lean
theorem renSim_signTN (i B msg h) : Sim (fun _ ↦ True) (signTN M upd (strPolN n) i B msg h) (signTN M upd (msgPolN n) i B msg h)
theorem renSim_challengeTN, renSim_readsThenTN
theorem renSim_muGameT (valid A) : Sim (fun _ ↦ True) (muGameT M upd (strPolN n) valid A) (muGameT M upd (msgPolN n) valid A)
theorem uavg_muGameT_msgPolN_eq_strPolN (upd) (valid) (A) (m₀ : M) (ρ) {γ} [MeasurableSpace γ] (f) {s} (hs : MeasurableSet s) :
    uavg (fun θ : TValsN n ↦ (runtimeR ((∅ : Finset (TPosN n)), m₀)).evalDistMap .instruments
        (realizeT θ (muGameT M upd (msgPolN n) valid A)) ρ f s) =
      uavg (fun θ : TValsN n ↦ (runtimeR ((∅ : Finset (TPosN n)), m₀)).evalDistMap .instruments
        (realizeT θ (muGameT M upd (strPolN n) valid A)) ρ f s)
```
(`uavg_realizeT_outcome_eq_sampled` with `disc_muGameT`, `keepsLab_muGameT`; `evalDistMap_sampled_eq_of_renSim` with `streamInvN_empty`, `msgLabN_empty`, `msgStoreN_empty`.) The `pdOK` mask reads `pkRevealN`, which is `ValOnly` at every user, so the renaming keeps it.

### 5.3 S10 GameTSel (`Multi/GameTSel.lean`): no counter search re-reads a selected key

Copy of XMSS `Multi/GameTSel` (section GameTSel of an internal working note, not included) with `UKeyS n := Fin n × Key`. The searched keys are the memoized ones, so no hypothesis on the adversary is needed (XMSS needed `NoLeafReuseMu` for its bottom keys).

```lean
abbrev UKeyS (n : ℕ) : Type := Fin n × Key
abbrev SRegSN (n : ℕ) : Type := HwReg PairOut HashDomain (Finset (TPosN n) × SelMemN n)
def memAtS (s : SRegSN n) (κ : UKeyS n) : Option (HashDomain × Digest) := s.2.2.2 κ.1 κ.2
def trialUpdSN (z : HashDomain) (κ : UKeyS n) : Finset (TPosN n) × SelMemN n → Option PairOut → Finset (TPosN n) × SelMemN n :=
  fun m o ↦ (m.1, cwUpdN κ.1 κ.2 z m.2 o)
def trialReadSN (z) (κ) : HwRead PairOut HashDomain (Finset (TPosN n) × SelMemN n) := .readH z (trialUpdSN z κ)
theorem liftRead_cwUpdN (z i K) : liftRead (S := TPosN n) (.readH z (cwUpdN i K z)) = trialReadSN z (i, K)   -- rfl
theorem trialUpdSN_inj : trialUpdSN z κ = trialUpdSN z κ' → κ = κ'
def selOkS : (recHwSpec PairOut HashDomain (TPosN n) (SelMemN n)).Port → SRegSN n → Prop
  -- at `.inl (.inl (.inr (.readH z u)))`: ∀ κ, u = trialUpdSN z κ → memAtS s κ = none
def NoSelQS i E σ := QuerySupportedOn (fun m ↦ m.1.2) {s | selOkS i s} σ
def KofT (T : SelMemoS n) : Set (UKeyS n) := {κ | T κ.1 κ.2 ≠ none}
theorem selP_signTN (pols i B msg) (h : KeyMemo) (K : Set (UKeyS n)) (hK : ∀ K', h K' = none → (i, K') ∉ K) : SelP₂S (signTN …) K (fun a ↦ K ∪ {(i, keyOf l a.2.1) | l})
theorem selP_memoFromS (pols) (y) (T) : SelPS ((memoFromS T y).substitute (challengeTN (SelMemN n) cwUpdN pols)) (KofT T) fun _ ↦ Set.univ
theorem forallQueries_noSelReadS (pols) (A : MuAdversaryS n) (θ : TValsN n) (m₀ : Finset (TPosN n) × SelMemN n)
    (hm₀ : m₀.2 = fun _ _ ↦ none) (σ : Matrix (QReg.of Unit) (QReg.of Unit) ℂ) :
    (runtimeR m₀).ForallQueries .instruments NoSelQS (realizeT θ (prefixTN (SelMemN n) cwUpdN pols A))
      (σ ⊗ₖ (runtimeR m₀).init.matrix)
theorem noSelQS_trialRead (h : NoSelQS (.inl (.inl (.inr (trialReadSN z κ)))) E σ) :
    QuerySupportedOn (fun m ↦ memAtS m.1.2 κ) {none} σ
```
Invariant: `∀ i K, T i K = none → memory i K = none` (a key's memory is set only by its search, and its search memoizes it); the three keys of one request differ (layers); a search stops at the read that records a codeword.

### 5.4 S11 GameTCalls (`Multi/GameTCalls.lean`)

Copy of XMSS `Multi/GameTCalls` (API in an internal working note, not included: pending invariant `HPendN`, steps, charges, counts, keepsLab, same argument order), with the SPHINCS sources (`srcOf`, `inPos`, `revealSet_*`, `DigestPolicy.NoVal` from single-user `GameTFacts`) and these changes:

```lean
def SrcInvN (θ : TValsN n) (r : HwReg PairOut HashDomain (Finset (TPosN n) × M)) : Prop :=
  ∀ i p, (i, srcOf p) ∈ r.2.2.1 → r.2.1.1 (cellOf (seedsOf θ i) p (tabOf (userOf θ i))) ≠ none
theorem forallQueries_muGameQSN (upd : Fin n → TrialUpd M) {Q} (hQ : ∀ c, ¬Q (.inl (.inr c)))
    (hQ' : ∀ T, ¬Q (.inr T)) {pols} (hpols : ∀ i, (pols i).NoVal) (m₀) (valid) (A) (θ) (ρ) (hρ : label empty) :
    (runtimeR m₀).ForallQueries .instruments (Quantum.Xmss.Assembly.invSupp (runtimeR m₀) Q (SrcInvN θ))
      (realizeT θ (muGameT M upd pols valid A)) ρ
/-- An encoding cell (slot `.enc`, read under the key its bytes name). -/
def isEncCell (z : HashDomain) : Bool := match slotF z with | some (.enc ..) => true | _ => false
theorem isEncCell_trialCell (seed K m c) : isEncCell (trialCell seed K m c) = true
theorem isEncCell_cellOf (S0 v p) : isEncCell (cellOf S0 p v) = false      -- slotF_cellOf, posSlot_ne_enc
def encRead : HwRead PairOut HashDomain M → Bool | .readH z _ => isEncCell z
def tChargeSN (M) (a b b' c d : ℕ) : (XSpecSN M n).Port → ℕ    -- sponge a; read r: if encRead r then b' else b;
def rChargeSN (M) (a b b' c d : ℕ) : (recHwSpec PairOut HashDomain (TPosN n) M).Port → ℕ   -- program c; record d
def readQSN (M) : (recHwSpec …).Port → Bool    -- `.inl (.inl (.inr r))` => !encRead r | _ => false
def signCallsSN (b' c d : ℕ) : ℕ := 2 * d + c + 3 * (d + encodingAttemptLimit * b') + pubCallsQ c d
theorem chg_signTN (a b b' c d upd pols i B msg h) : IsChargeBound (signTN …) (portCharge (tChargeSN M a b b' c d)) (signCallsSN b' c d)
def gameCallsSN (a b b' c d q total : ℕ) : ℕ := d + (a * q + signCallsSN b' c d * total) + max b b' * verifyCalls
def clsCapSN (total : ℕ) : ℕ := gameCallsSN 0 1 1 1 1 0 total
theorem clsCapSN_eq : clsCapSN total = 1 + (3 * 2 ^ 32 + 884) * total + 879
theorem clsCapSN_le (ht : total ≤ 2 ^ 64) : clsCapSN total ≤ 2 ^ 98
theorem gameCallsSN_adv : gameCallsSN 1 0 0 0 0 q total = q
theorem gameCallsSN_readQ : gameCallsSN 0 1 0 0 0 q total = verifyCalls
-- variables (upd) (pols) (valid) (A : MuAdversaryS n) {q total} (hhash : ∀ pks, … hashCharge q) (hsign : ∀ pks, … signCharge total)
theorem advCalls_muGameQS θ, clsCalls_muGameQS θ (clsCapSN total), progCalls_muGameQS θ,
  readQCalls_muGameQS θ (verifyCalls); prefix versions `advCalls_prefixQS upd pols A hhash hsign θ` …
-- keepsLab: Template's `keepsLab_muGameT M upd pols valid A`, `keepsLab_prefixTN M upd pols A` (not redefined)
```
(`pubCallsQ 1 1 = 878`, `pubCallsQ 1 0 = 874` from single-user GameTCalls; the memo charge is bounded by three misses per request, decision D7, via `isChargeBound_memoFromS_of_le` at `signCharge`.) **As built** (BUILT, API in an internal working note, not included): as above, plus `forallQueries_prefixQSN`, `querySupportedOn_initQSN`, `rdChargeSN` (runtime 1's charge), `progCapSN total := signCallsSN 0 1 0 * total` (`progCapSN_eq : = 875 * total`, used by `progCalls_*QS`), `gameCallsSN_cls`, `gameCallsSN_prog`; `keepsLab_muGameQS`, `keepsLab_prefixQS` are not defined (Template already has them as `keepsLab_muGameT`, `keepsLab_prefixTN`). Record ports may be called with cells pending (single-user `portPre`), hence `hQ'`.

## 6. Wave-4 contracts

### 6.1 S12 GameTFacts(+Pre) (`Multi/GameTFactsPre.lean`, `Multi/GameTFacts.lean`)

Copy of single-user `GameTFacts` (support semantics in the decompressed basis, counter search as a function of the view, the signer in the decompressed basis, the stream bookkeeping) and `GameTFactsPre` (run's table `runTab`, prefix invariant, `PreFactsS`) per user, with XMSS `Multi/GameTFacts`' memo invariant (`MemoOKN`: memoized selections equal the view's and come from requested keys; Records at a memo hit from the earlier request with the same key). Split suggestion: `GameTFactsPre.lean` = canonical game, HTQ machinery, view, search, signer steps (about 1700 lines); `GameTFacts.lean` = stream bookkeeping, invariant, prefix facts (about 1500).

```lean
abbrev RRegSN (n : ℕ) (M : Type) : Type := HwReg PairOut HashDomain (Finset (TPosN n) × M)
noncomputable def muGameQSN (pols) (valid) (A : MuAdversaryS n) (θ : TValsN n) :
    QComp (recHwSpec PairOut HashDomain (TPosN n) (SelMemN n)) (QReg.of Unit) (QReg.of Unit) Bool :=
  realizeT θ (muGameT (SelMemN n) (fun i K z ↦ cwUpdN i K z) pols valid A)
noncomputable def prefixQSN (pols) (A) (θ) := realizeT θ (prefixTN (SelMemN n) (fun i K z ↦ cwUpdN i K z) pols A)
def m0SN : Finset (TPosN n) × SelMemN n := (∅, fun _ _ ↦ none)
def hvwSN (s : RRegSN n M) (z : HashDomain) : PairOut := ((hwView s.2.1 s.1).1 z).getD 0
def hHSN (s : RRegSN n M) (z : HashDomain) : HashOutput := (hvwSN s z).1   -- BUILT: single-user hHS
-- HTQSN, HTQ₂SN, DetQSN and their rules: XMSS Multi/GameTFacts' HTQN family at PairOut
def PreFactsQSN (θ : TValsN n) (pre : (Fin n → PublicKey) × MuRunS n) (s : RRegSN n (SelMemN n)) : Prop :=
  (∀ i, pre.1 i = (tabOf (userOf θ i)).publicKey) ∧ NoBot s ∧ ∀ i,
    (∀ q ∈ pre.2.2.user i, q.2 = (runTab (userOf θ i) (labU s.2.2.1 i)).signature (hHSN s) q.1) ∧
    (∀ q ∈ pre.2.2.user i, Records (runTab (userOf θ i) (labU s.2.2.1 i)) (hHSN s) (s.2.2.2 i) q.1) ∧
    (PDistinct (tabOfN θ) →          -- BUILT DEVIATION: false without distinct PK.seeds
      HwKnown (seedsOf θ i) (runTab (userOf θ i) (labU s.2.2.1 i)) (hHSN s)
        (projU i (s.1, s.2.1, s.2.2.2)) ((pre.2.2.user i).map Sigma.fst) ∧
      HwDigestsP (seedsOf θ i) (runTab (userOf θ i) (labU s.2.2.1 i))
        (projU i (s.1, s.2.1, s.2.2.2)) ((pre.2.2.user i).map Sigma.fst)) ∧
    ∀ q ∈ pre.2.2.user i, Covered (starCover (streamOf (userOf θ i)))
      (pairView (runTab (userOf θ i) (labU s.2.2.1 i) (digPos q.1)))
-- runTab facts: reuse single-user runTab_publicKey (userOf θ i) L, honCell_runTab (userOf θ i) L S0
theorem prefixFactsQSN (A : MuAdversaryS n)
    (hsignAt : ∀ pks i, IFreeM.IsChargeBound (A pks) (cmdCharge (signChargeAt i)) signatureLimit)
    (m₀ : Finset (TPosN n) × SelMemN n) (hm₀ : m₀ = m0SN) (θ : TValsN n) (pre : (Fin n → PublicKey) × MuRunS n) :
    QuerySupportedOn (fun p : Unit × RRegSN n (SelMemN n) ↦ p.2) {s | PreFactsQSN θ pre s}
      (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg PairOut HashDomain (Finset (TPosN n) × SelMemN n))
        (((runtimeR m₀).run₂ .instruments (prefixQSN (strPolN n) A θ)).branch pre (initU m₀)))
```
Per-user budgets: the logging induction (`htQ_logSignsN`-style) carries `k : Fin n → ℕ` with `IsChargeBound x (cmdCharge (signChargeAt i)) (k i)` and `(log.user i).length + k i ≤ signatureLimit`, through `memoFromS` (`isChargeBound_memoFromS_of_le`) and `withMuSignLog`. `HwDigestsP` replaces `HwDigests`: a hardwired call-0 cell with user `i`'s `PK.seed` is user `i`'s digest cell (other users' digest cells carry their own `PK.seed`).

### 6.2 S13 Hybrid (`Multi/Hybrid.lean`)

Copy of XMSS `Multi/Hybrid` (an internal working note, not included; generic `uavg_mask_win_runtime1R_le_graded` is reused from it by import, it is stated for any `X Z S M'`) with single-user SPHINCS `Hybrid`'s sources (`cellSrc`, `srcVals`, `srcVals_update`, `self_mem_srcVals`, `card_srcVals_val_le`, `pos_eq_of_cellOf_eq`). Imports S8, S9, S11, S12 (for `muGameQSN`, `m0SN`), `Quantum.Qrom.Xmss.Multi.Hybrid`.

```lean
def hidCellsN (θ : TValsN n) : Set HashDomain := {z | ∃ i p, cellOf (seedsOf θ i) p (tabOf (userOf θ i)) = z}
theorem covers_hwTN (θ) : Covers (hwTN θ) (hidCellsN θ) ∅ ∅
theorem isEncCell_of_mem_hidCellsN (hz : z ∈ hidCellsN θ) : isEncCell z = false
def GoodSN (θ : TValsN n) : Prop := PDistinct (tabOfN θ);  noncomputable instance (Classical.decPred)
noncomputable def collTermSN (n : ℕ) : ℝ≥0∞ := n.choose 2 * ((2 ^ 128 : ℝ≥0∞)⁻¹ + (2 ^ 256 : ℝ≥0∞)⁻¹)
theorem uavg_not_goodTabN_le :
    uavg (fun θ : TValsN n ↦ if (tableN (seedsOf θ)).good (tabOfN θ) then (0 : ℝ≥0∞) else 1) ≤ collTermSN n
  -- ¬good → ¬Injective seedsOf (fiber of Prod.fst: 2^256 of 2^512) ∨ ¬PDistinct (fiber of pairDigest:
  -- 2^384 of 2^512); M5 `uavg_not_injective_le`, `uavg_restrict_injective` at coordinates (i, .val none),
  -- (i, seedC); `goodN_of`
noncomputable def kappaQN (n : ℕ) : ℝ≥0∞ := (2 ^ 128 : ℝ≥0∞)⁻¹ + n * (2 ^ 256 : ℝ≥0∞)⁻¹
def IsExpandCell (z : HashDomain) : Prop := (decodeInput z).length = 44     -- + Decidable
theorem card_srcVals_expand_le (hz : IsExpandCell z) (θ : TVals) : (srcVals z (.val none) θ).card ≤ 2 ^ 256
def cellSrcN (z : HashDomain) : Finset (TPosN n) := Finset.univ ×ˢ cellSrc z
open Classical in
noncomputable def srcValsN (z : HashDomain) (i : Fin n) (t : TPos) (θ : TValsN n) : Finset (TVal t) :=
  if IsExpandCell z then srcVals z t (userOf θ i)
  else if ∀ j, j ≠ i → srcVals z t (userOf θ j) = ∅ then srcVals z t (userOf θ i) else ∅
theorem srcValsN_update, srcValsN_eq_empty (non-expand), srcVals_eq_empty_of_goodSN (hG : GoodSN θ) (i j) (hji : j ≠ i) {p} (hp : ¬IsExpandPos p)
theorem sum_cellSrcN_le (z θ) : ∑ a ∈ cellSrcN z, (srcValsN z a.1 a.2 θ).card * (Fintype.card (TVal a.2))⁻¹ ≤ kappaQN n
def maskHidN (θ) : Set HashDomain := {z | GoodSN θ ∧ z ∈ hidCellsN θ}
noncomputable def sourcesQSN : Sources PairOut HashDomain (TPosN n) (SelMemN n) (TPosN n) (TValN n)
    (fun r ↦ r.2.2.1) (fun θ ↦ SrcInvN θ) maskHidN (fun _ ↦ ∅) (fun _ ↦ ∅) (kappaQN n)
noncomputable def initSN := (SubState.basis ()).matrix ⊗ₖ (runtimeR (X := PairOut) (Z := HashDomain) m0SN).init.matrix
theorem readMass_le_readQSN {H : Set HashDomain} (hH : ∀ z ∈ H, isEncCell z = false) (i σ) :
    readMass H ∅ ∅ i σ ≤ portMass (fun i ↦ readQSN (SelMemN n) i = true) H ∅ ∅ i σ     -- R2
-- variables (valid) (A : MuAdversaryS n) {q total} (hhash) (hsign)
theorem uavg_mask_spongeMass_leSN : uavg (fun θ ↦ if GoodSN θ then (runtimeR m0SN).totalWeight .instruments
    (spongeMass (hidCellsN θ) ∅ ∅) (muGameQSN (msgPolN n) valid A θ) initSN else 0) ≤ q * kappaQN n
theorem uavg_mask_readMass_leSN : … (readMass (hidCellsN θ) ∅ ∅) … ≤ verifyCalls * kappaQN n
noncomputable def hybTermSN (n q : ℕ) : ℝ≥0∞ :=
  (4 * (q * (q * kappaQN n))) ^ (2⁻¹ : ℝ) + (verifyCalls * kappaQN n) ^ (2⁻¹ : ℝ)
noncomputable def p1SN (valid) (A) (θ : TValsN n) : ℝ≥0∞ :=
  (runtime1R PairOut HashDomain (hwTN θ) m0SN).evalDistMap .instruments (muGameQSN (msgPolN n) valid A θ) (SubState.basis ()) winObsQ {true}
noncomputable def p2SN (pols) (valid) (A) (θ : TValsN n) : ℝ≥0∞ :=
  (runtimeR m0SN).evalDistMap .instruments (muGameQSN pols valid A θ) (SubState.basis ()) winObsQ {true}
theorem p2SN_eq_zero_of_not (h : ¬GoodSN θ) : p2SN pols valid A θ = 0      -- pdOK false
theorem uavg_p2SN_msgPol_eq (valid A) : uavg (p2SN (msgPolN n) valid A) = uavg (p2SN (strPolN n) valid A)
theorem muWinProb_le_hybridSN (valid) (A) (hhash) (hsign) :
    muWinProb sphincsRom valid n A ≤ collTermSN n + (uavg (p2SN (strPolN n) valid A) ^ (2⁻¹ : ℝ) + hybTermSN n q) ^ 2
```
Chain: `muWinProb_le_uavg_goodSN`; `good → GoodSN` and `p1` at good tables; masked graded hybrid with mask `GoodSN`, `μ = q·kappaQN n`, `ν = verifyCalls·kappaQN n`; `uavg (if GoodSN then p2 else 0) = uavg p2` (`p2SN_eq_zero_of_not`); `uavg_p2SN_msgPol_eq`.

## 7. Wave-5/6 contracts

### 7.1 S14 Costs (`Multi/Costs/*.lean`)

Copy of single-user `Sphincs/Costs/{Defs, Ports, Bound, PrefixInv, EncRead, Enc, RecUModes, RecUMove, RecUFirst, RecUFail, RecU, Total}` at the owner, in the shape of XMSS `Multi/Costs/*` (an internal working note (not included) and its sub-APIs: `trialKeyN` names `(z, i, K)` by the owner of the encoding cell, per-owner `encCwCount`, `isBlkQ_unique` with the owner, `NoSelQS` added to the prefix invariant by `forallQueries_and`). The `Regrind*` modules are not copied (`selPre = recSPre = 0`).

```lean
abbrev QMemSN (n) := Finset (TPosN n) × SelMemN n;  noncomputable def initQSN := initU (X := PairOut) (Z := HashDomain) (m0SN (n := n))
def tgtRSN pk hon S : Hw PairOut HashDomain → QMemSN n → HashDomain → Set PairOut := fun W mm ↦ sphTgtQN pk hon S W mm.2
abbrev BadRQN (pk : Fin n → PublicKey) (hon : Fin n → HonestCells) (S : Fin n → Disclosures) : Set (RRegSN n (SelMemN n)) :=
  CellTargetBad (tgtRSN pk hon S)
theorem mem_badRQN_iff : s ∈ BadRQN pk hon S ↔ (s.1, s.2.1, s.2.2.2) ∈ BadQN pk hon S   -- Iff.rfl
theorem freshBound_slice_badRQN (W m t) : FreshBound (slice (BadRQN pk hon S) W m) t (epsQN S)
def pkQN (θ : TValsN n) (i : Fin n) : PublicKey := (tabOf (userOf θ i)).publicKey
def honQN (θ : TValsN n) (i : Fin n) : HonestCells := QTable.honCell (seedsOf θ i) (tabOf (userOf θ i))
noncomputable def starQN (θ : TValsN n) (i : Fin n) : Disclosures := starCover (streamOf (userOf θ i))
noncomputable def twPQSN (pk hon S) (A : MuAdversaryS n) (θ : TValsN n) : ℝ≥0∞ :=
  (runtimeR m0SN).totalWeight .instruments (extWeight (hwCost (fun c σ ↦ readCostT (BadRQN pk hon S) c σ)
    fun c σ ↦ flipCost (BadRQN pk hon S) (hwProgKraus c) 0 σ)) (prefixQSN (strPolN n) A θ) initQSN
open scoped Classical in
noncomputable def twMaskSN (A) (θ) : ℝ≥0∞ := if GoodSN θ then twPQSN (pkQN θ) (honQN θ) (starQN θ) A θ else 0
encPreSN, recUPreSN, recUMaskSN (as XMSS)
theorem twPQSN_le (hinv : PrefixInvQSN …) (hK : cls ≤ K) : twPQSN pk hon S A θ ≤
  (((2 ^ 127)⁻¹ * encPreSN A θ + ENNReal.ofReal (2 / Fintype.card PairOut) * K) ^ (2⁻¹ : ℝ) + recUPreSN A θ ^ (2⁻¹ : ℝ)) ^ 2
noncomputable def advTermQN (q : ℕ) (S : Fin n → Disclosures) : ℝ≥0∞ := ∑ _k ∈ Finset.range q, (6 * epsQN S) ^ (2⁻¹ : ℝ)
theorem ewPrefixQSN_le (pk hon S) (A) (θ) {q K} (hq : adv charge of prefixQSN ≤ q) (hK : cls ≤ K) :
    (runtimeR m0SN).eventWeight .instruments (hwProjector (BadRQN pk hon S)) (prefixQSN (strPolN n) A θ) initQSN ≤
      (advTermQN q S + twPQSN pk hon S A θ ^ (2⁻¹ : ℝ)) ^ 2
noncomputable def tauUN (q K : ℕ) : ℝ≥0∞ := q * (2 ^ 128 : ℝ≥0∞)⁻¹ + K * (2 ^ 1000 : ℝ≥0∞)⁻¹
noncomputable def clsBoundSN (total q : ℕ) : ℝ≥0∞ :=
  twBoundQ encC encEps q (clsCapSN total) (tauUN q (clsCapSN total)) 0 0        -- pinned Costs/Bound twBoundQ
-- Total; variables (A) {q total} (hhash) (hsign)
theorem uavg_twMaskSN_le : uavg (twMaskSN A) ≤ clsBoundSN total q
theorem clsBoundSN_le (ht : total ≤ 2 ^ 64) (hq : q ≤ 2 ^ 64) :
    clsBoundSN total q ≤ ENNReal.ofReal (((257.1 * √(q : ℝ) + 0.1) / 2 ^ 64) ^ 2)
```
Per-θ slices: `prefixInvQSN` (PrefixInv), `encPreSN_le … ≤ encCap encC encEps q K (recUPreSN A θ)` (Enc, single-user constants per owner), `uavg_recUMaskSN_le ≤ tauUN q K` (RecU: `q·2^-128` per owner as single-user `RecUFirst`; `K·2^-1000` from RecUFail with `n·|Key|·2^32·2^-2048 ≤ 2^-1000` on `PDistinct`, `le_of_pDistinctS`). **Already built (MuCosts, `Multi/Costs/Numeric.lean`, imports single-user `Costs.Total`):** `tauUN q K` (definition above), `twBoundQ_tauUN_le (hq : q ≤ 2^64) (hK : K ≤ 2^98) : twBoundQ encC encEps q K (tauUN q K) 0 0 ≤ ENNReal.ofReal (((257.1 * √(q : ℝ) + 0.1) / 2 ^ 64) ^ 2)`. S14 imports it and does not redefine `tauUN`; `clsBoundSN_le` is `twBoundQ_tauUN_le hq (clsCapSN_le ht)` (constant 257.1).

### 7.2 S15 End (`Multi/End.lean`)

Copy of single-user `End` (logging reads `romReadImplV`, `readsProgramV` are reused by import; `wReadsQSN` is a `local macro`, `SLogQS` a `local notation`), with XMSS `Multi/End`'s `RunFactsN`/`winDecompQN` shape and `uavg_ite_le_of_forall`. Imports S12, S6, S13, S14 (`Defs`, `Bound`), CovMax.

```lean
noncomputable def verTermQN (S : Fin n → Disclosures) : ℝ≥0∞ := (verifyCalls : ℝ≥0∞) * epsQN S ^ (2⁻¹ : ℝ)
noncomputable def verLinQN (S : Fin n → Disclosures) : ℝ≥0∞ := (verifyCalls : ℝ≥0∞) * keepCost PairOut HashDomain (epsQN S)
def RunFactsSN (θ) (valid) (i : RunQSN n) (b : Hw PairOut HashDomain × (Finset (TPosN n) × SelMemN n)) : Prop
theorem mem_badRQN_of_runFactsSN (hf : RunFactsSN θ valid i s.2) (ha : DbReg.Agrees (wLogQ i.2.2) (hwView s.2.1 s.1)) :
    s ∈ BadRQN (pkQN θ) (honQN θ) (starQN θ)          -- win_imp_badQP at user i★, mem_badQN_of_badQP
noncomputable def winDecompQSN (A) (hsignAt) (θ) : WinDecomp m0SN (muGameQSN (strPolN n) valid A θ) (muGameQSN (strPolN n) valid A θ)
    (BadRQN (pkQN θ) (honQN θ) (starQN θ)) verifyCalls 0 0
-- variables (valid) (A) {q total} (hhash) (hsign) (hsignAt)
theorem p2SN_le (θ : TValsN n) :
    p2SN (strPolN n) valid A θ ≤ (advTermQN q (starQN θ) + verTermQN (starQN θ) +
      (twMaskSN A θ + verLinQN (starQN θ)) ^ (2⁻¹ : ℝ)) ^ 2 + readErrQ
  -- off GoodSN: p2SN = 0; on GoodSN: winDecomp, event bound with ewPrefixQSN_le and the reads graded
noncomputable def epsBarN (n : ℕ) : ℝ≥0∞ := (2 ^ 128 : ℝ≥0∞)⁻¹ + rhoMaxQ n
theorem uavg_epsQN_le : uavg (fun θ : TValsN n ↦ epsQN (starQN θ)) ≤ epsBarN n
noncomputable def advBarN (n q : ℕ) : ℝ≥0∞ := ((q : ℝ≥0∞) ^ 2 * (6 * epsBarN n)) ^ (2⁻¹ : ℝ)
noncomputable def verBarN (n : ℕ) : ℝ≥0∞ := ((verifyCalls : ℝ≥0∞) ^ 2 * epsBarN n) ^ (2⁻¹ : ℝ)
noncomputable def verLinBarN (n : ℕ) : ℝ≥0∞ := (verifyCalls : ℝ≥0∞) * keepCost PairOut HashDomain (epsBarN n)
theorem uavg_p2SN_le {T : ℝ≥0∞} (hcost : uavg (twMaskSN A) ≤ T) :
    uavg (p2SN (strPolN n) valid A) ≤ (advBarN n q + verBarN n + (T + verLinBarN n) ^ (2⁻¹ : ℝ)) ^ 2 + readErrQ
```
The Cov term: `uavg_epsQN_le` from S4's `uavg_streamsOf` (the stream part of `θ` is uniform on `Fin n → Fin signatureLimit → PairOut`, and `starQN θ i = starCover (streamsOf θ i)`) and CovMax's `uavg_sq_add_sqrt_starCoverN_table_le` at `P := Fin n × Fin signatureLimit`, `pos := id`, `a := 0`, `c := 1` (after `uncurry`; `(0 + √(1·x))² = x` by `rpow_inv_two_sq`), or directly from the definition of `rhoMaxQ` (it is the `uavg` over `d : Fin n → Fin signatureLimit → PairOut`). Then Minkowski over three square roots (single-user `uavg_sq_rpow_add3_le`, reused) as in single-user `uavg_p2Q_le`. MuCov's `(a + √(c ε))²` form cannot absorb the run-dependent `√(twMaskSN + verLin)` summand directly, hence the mean form.

### 7.3 S16 Security, BoundValue (`Multi/Security.lean`, `Multi/BoundValue.lean`)

```lean
noncomputable def eventTermSN (n total q : ℕ) : ℝ≥0∞ :=
  (advBarN n q + verBarN n + (clsBoundSN total q + verLinBarN n) ^ (2⁻¹ : ℝ)) ^ 2 + readErrQ
noncomputable def sphincsQromMuBound (n total q : ℕ) : ℝ≥0∞ :=
  collTermSN n + (eventTermSN n total q ^ (2⁻¹ : ℝ) + hybTermSN n q) ^ 2
theorem muWinProb_le_sphincsQromMuBound (A : MuAdversaryS n) {q total : ℕ}
    (hhash : ∀ pks, IFreeM.IsChargeBound (A pks) (cmdCharge hashCharge) q)
    (hsignAt : ∀ pks i, IFreeM.IsChargeBound (A pks) (cmdCharge (signChargeAt i)) signatureLimit)
    (hsign : ∀ pks, IFreeM.IsChargeBound (A pks) (cmdCharge signCharge) total) :
    muWinProb sphincsRom sphincsValid n A ≤ sphincsQromMuBound n total q
theorem leanSphincs_qrom_mu_security (n total : ℕ) :
    SufCma.Multi.MuQuantumStronglyUnforgeable sphincsRom sphincsValid n signatureLimit total
      (sphincsQromMuBound n total) := fun _ A hq hu hs ↦ muWinProb_le_sphincsQromMuBound A hq hu hs
theorem leanSphincs_qrom_security_one :
    SufCma.QuantumStronglyUnforgeable sphincsRom signatureLimit (sphincsQromMuBound 1 signatureLimit)
-- BoundValue (set_option exponentiation.threshold 1100 where numerals need it)
theorem collTermSN_le (n) : collTermSN n ≤ ENNReal.ofReal (0.51 * (n : ℝ) ^ 2 / 2 ^ 128)
theorem hybTermSN_le (hn : n ≤ 2 ^ 64) (q) :
    hybTermSN n q ≤ ENNReal.ofReal ((2 * q + q / 2 ^ 64 + 29.66) / 2 ^ 64)   -- √(1 + n 2^-128) ≤ 1 + 2^-65
theorem advBarN_le (hρ0) (hρ) (q) : advBarN n q ≤ ENNReal.ofReal (√6 * √(1 + ρ) * q / 2 ^ 64)
theorem verBarN_le (hρ0) (hρ) : verBarN n ≤ ENNReal.ofReal (879 * √(1 + ρ) / 2 ^ 64)
theorem verLinBarN_le (hρ0) (hρ) : verLinBarN n ≤ ENNReal.ofReal (886.25 * (1 + ρ) / 2 ^ 128)   -- √ ≤ 29.77·√(1+ρ)
theorem eventTermSN_rpow_le (ht hq hρ0 hρ) : eventTermSN n total q ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal (
    √6 * √(1 + ρ) * q / 2 ^ 64 + 879 * √(1 + ρ) / 2 ^ 64 + ((257.3 * √q + 0.1) / 2 ^ 64 + 29.77 * √(1 + ρ) / 2 ^ 64) + 1 / 2 ^ 120)
theorem sphincsQromMuBound_le … (section 0)
theorem sphincsQromMuBound_one_le (hq : q ≤ 2 ^ 64) : sphincsQromMuBound 1 signatureLimit q ≤
    ENNReal.ofReal (((5.86 * q + 257.3 * √(q : ℝ) + 1460) / 2 ^ 64) ^ 2)        -- rhoMaxQ_one, ρ = rhoCov
```
Corollaries at fixed `(n, q)` use MuCov's certified `rhoMaxR` (pattern of XMSS `xmssQromMuBound_le_of_le`). Arithmetic of the closed form: the `q·2^-64/2^64` excess of `hybTermSN_le` is absorbed by the slack `257.3 − 257.0` of the `√q` coefficient (`q·2^-64 ≤ 2^-32·√q` for `q ≤ 2^64`); `879 + 29.77 ≤ 909`; `29.66 + 0.1 + 2^-56 ≤ 30`. The exact `√clsBound` floor (`q = 0`) is below `10^-40·2^-64`, so `+0.1` in `clsBoundSN_le` is ample.

## 8. Numerics (local Python `decimal`, 150 digits; no files)

Exact formula: `K = clsCapSN total = 1 + (3·2^32 + 884)·total + 879`, `τ = q·2^-128 + K·2^-1000`, `encCap = 2^15(q + 4(q+K)τ + (q+K)K·2^-510)`, `aCap = 2^-127·encCap + (2/2^512)K`, `pCap = τ`, `clsBound = (√aCap + √pCap)²`, `ε̄ = (1+ρ)2^-128`, `advBar = q√(6ε̄)`, `verBar = 879√ε̄`, `verLinBar = 879(ε̄ + 2^-511 + 2^-135)`, `readErr ≤ 2^-240`, `κ_N = 2^-128 + n·2^-256`, `hyb = √(4q²κ_N) + √(879κ_N)`, `coll = C(n,2)(2^-128 + 2^-256)`, `bound = coll + (√((advBar + verBar + √(clsBound + verLinBar))² + readErr) + hyb)²`.

* Closed form check: `max exact / closed = 0.99999999999982 ≤ 1` over `n ∈ {1, 2, 2^10, 2^20, 2^32, 2^48, 2^64}`, `total ∈ {1, 2^30, 2^52, 2^64}`, `q ∈ {0, 1, 2^10, …, 2^60, 2^63, 2^64}`, `ρ ∈ {0, 1.4726, 2.263, 10.67, 115.3, 486.1, 1779.6, 10^5}` (maximum at `q = 2^64`, `ρ = 10^5`, where the `q` terms dominate and are exact).
* Pieces at `n = total = 2^64`, `ρ = 1.4726`, in units of `2^-64`: `√clsBound = 1.1·10^-43` (`q = 0`), `8.42·10^6 = 257.0·2^15` (`q = 2^30`), `257.0·2^32` (`q = 2^64`); `verBar = 1382.2`, `√verLinBar = 46.69`, `√(879κ_N) = 29.648`; `K = 2^97.585`.
* `log2` of the exact bound, `total = 2^64` (`n = 1`: `total = signatureLimit`), `ρ = ` design §6.3's certified values:

| n | ρ | q = 0 | 2^30 | 2^40 | 2^50 | 2^60 | a_n = √6√(1+ρ)+2 | q at Pr = 1/2 |
|---|---|---|---|---|---|---|---|---|
| 1 | 1.4726 | -107.0 | -62.9 | -42.9 | -22.9 | -2.9 | 5.852 | 2^60.95 |
| 2^10 | 2.263 | -106.3 | -62.6 | -42.6 | -22.6 | -2.6 | 6.425 | 2^60.82 |
| 2^20 | 10.67 | -89.0 | -61.2 | -41.3 | -21.3 | -1.3 | 10.37 | 2^60.13 |
| 2^32 | 115.3 | -65.0 | -58.3 | -38.3 | -18.3 | ≥ 1 | 28.42 | 2^58.67 |
| 2^40 | 486.1 | -49.0 | -49.0 | -36.4 | -16.4 | ≥ 1 | 56.06 | 2^57.69 |
| 2^48 | 1779.6 | -33.0 | -33.0 | -32.6 | -14.6 | ≥ 1 | 105.4 | 2^56.78 |

  The `q = 0` column is `((879 + 29.65)·√(1+ρ) + 29.65)²·2^-128` (`2^-107` at `ρ = 1.4726`) or the collision term `C(n,2)·2^-128` when larger. Single user: the pinned `((5.86q + 257.3√q + 1.818·2^32)/2^64)²` (`2^-60.6` at `q = 2^30`) becomes `((5.86q + 257.3√q + 1460)/2^64)²` (`2^-62.9`): R1 and R2 remove the `0.909·2^32` re-grind and `0.9087·2^32` read floors.

## 9. Kernel and elaborator traps (single-user SPHINCS chain; all slices)

* `attribute [local irreducible] sphincsRom` in every file mentioning it: whnf of a concrete `sphincsRom.verify`/`sign` (in unification, `Disc`, linters on statements) evaluates `hashQ`'s `encodeInput` on byte lists (200k-heartbeat timeouts).
* `readsThenTN` (and S8's `readsThenRN`) are `@[irreducible]` with `_eq` lemmas, exactly as `readsThenT`/`readsThenR`; unfold only through them.
* Never `change`/`show` a goal by writing a `match` over a concrete counter search (`selectFrom … 2^32 0`, `grindT … encodingAttemptLimit 0`): new matchers force evaluation; generalize or `rcases` the discriminant first.
* `forsNeed`/`forsSlots`: `attribute [local irreducible] forsNeed forsSlots` in modules binding `x ∈ forsNeed …`; state hypotheses as `∀ q ∈ forsNeed idx lv, P q`, never as a named membership hypothesis (max recursion and a `constructorNameAsVariable` failure).
* Never unify `(a, cwSel …).2` (or `cwUpd`) with `cwSel …`: lazy delta evaluates `TargetSum.base2bDigits`; rewrite with `snd_pair` or use `congrArg (Prod.mk a)`. Same for `cwUpdN`.
* No definition whose body is `(honestEval …).2` (no `signReads`-style defs for SPHINCS: the kernel runs the signer); state congruences on the `.2` form.
* The realized verification read program inside a `def` gives kernel deep recursion: write it inline as a `local macro` (single-user End's `wReadsQ`); log types as `local notation`, not `abbrev` (`SLogQ`).
* `if h : ∃ p : Pos, …` or `Finset.filter (∃ p, …)` under `open Classical` inside a structure (`Sources`) hangs the kernel: write `@dite _ _ (Classical.propDecidable _)` and `@Finset.filter _ _ (fun _ ↦ Classical.propDecidable _)`; `srcVals` is `@[irreducible]` with `mem_srcVals` (reuse; never unfold).
* `attribute [local irreducible] Fin.fintype` where sums or `univ` over the large `Fin` types (`Index`, `TreeIndex`, `Message`) elaborate (Cov, Events, Hybrid sources, StreamN).
* A `Fintype.card α ^ N` lemma at a concrete type with concrete `N = encodingAttemptLimit` times out in the kernel: state for variable `N`, instantiate afterwards (single-user `pow_not_codeword_div_le_expF`).
* Instances of `HwReg PairOut HashDomain (Finset (TPosN n) × M)` exceed the default size: named instances in Template (`instDecidableEqHwRegTPosN`, `instFintypeHwRegTPosN`), `set_option synthInstance.maxSize 2000` per file as single-user End/GameTFacts.
* At `Message` (a `BitVec`), `∀`/`∃` over labels are decided by BitVec instances: state stage lemmas over an abstract label type and instantiate; `open scoped Classical in` per declaration, never at section level. `pdOK` uses `Classical.propDecidable` explicitly.
* Unification across `muAdvSpec`/`memoSpecS` registers (`.Out (.sign ..)`) is by defeq, but `rw`/`simp` of `bind_assoc` fail when a middle register differs syntactically: state helpers in a uniform shape, give `(R₁ := …) (R₂ := …) (V := …)` explicitly (single-user GameReads style).
* `n` stays a variable inside sums (`Fin n → MasterSeed`, `TValsN n`); never instantiate `n` concretely inside a sum; `ring`/`^ 2` on concrete `Fintype.card` terms make the kernel evaluate the card: use `card_pairOut` (BoundValue) and abstract helpers.
* `slotF`, `prefixS`, `isEncCell` facts only through `slotOfInput_*`, `leAt_of_prefix`, `length_*` lemmas and `encodeInput_*`/`decodeInput_codeOf`, never by evaluating `decodeInput` on a concrete input.
* `msgLab` is `@[irreducible]` (use `mem_msgLab`); keep `msgLabN` irreducible with `mem_msgLabN`.
* Dependent values: `Function.update θ (i, s) d` on `TValsN n`; go through `userOf_update_self`/`userOf_update_of_ne` and the single-user `Function.update` lemmas at `TVals`, never `simp` the dependent update open.
* `set B := Bad …` duplicates the `DecidablePred` instance: `set` the projector instead; prove membership in events through named predicates (`mem_badQN_iff`).
* Build every module with `lake build`, never trust `lake env lean` after HEAD changes; do not run an edit and a build in the same parallel batch.

## 10. Risks

* **StreamN all-at-once renaming (S4, S9).** The single-user renaming lemmas assume one stream; the per-user label `labU L i` under unions with `atU j T` for `j ≠ i` must be inert. If the generic `RenSim` shape resists a product renaming, fall back to `n` successive single-user renamings with interpolating policies `fun i ↦ if i < k then strPol else msgPol` (same statements, an induction on `k`).
* **Per-user budgets (S12).** The prefix induction must carry `n` charge bounds at once; if awkward, derive `(log.user i).length ≤ signatureLimit` on the support from `hsignAt` by a separate support lemma (as `withMuSignLog`'s log length) and keep the single-budget induction.
* **Expand-cell sources (S13).** `card_srcVals_expand_le` needs the positions of an expand cell to be `.prfKey`/`.publicSeed` with `d.1 = S0`; the single-user `srcVals` is irreducible but `mem_srcVals` suffices.
* **Memo answer type (S2, S7).** A function-valued request (`KeyMemo`) inside `MuPort` needs no decidability; if a `DecidableEq` of the port type is ever demanded, pass the three looked-up values instead (the template computes the keys) and keep `KeyMemo` on the adversary side only.
* **R1 completeness.** No search repeats inside a run after the memo (three distinct keys per request; a search stops at its first codeword). Verification reads are graded at `verifyCalls·2^-128` regardless.
