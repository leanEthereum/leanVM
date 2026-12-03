# SPD plan (leanSPHINCS QRPM depth security), integration owner: SphincsQrpmDepth

Project formal/quantum. Template: the committed XPD files `Quantum/Xmss/Assembly/Depth/*.lean` (leanXMSS QRPM depth, commit 880f8891b) and their API notes (internal working notes, not included). Design: [depth-design.md](depth-design.md) §4.4, §4.5, §5.4. Kernel traps: last section of [qrpm-plan.md](qrpm-plan.md) (READ before writing proofs; SPHINCS adds the `forsNeed`/`cwSel`/`Message` traps listed there).

Rules: no sorry/axiom/native_decide; warningAsError; lines ≤ 100; no em/en dashes; module system as neighbours (`module`, `public import`, `@[expose] public section`, closing `end`); concise docstrings; never edit committed files (everything under `Quantum/` at HEAD), `Quantum.lean`, CI or `check-all.sh`; only your own files; new names must not clash (grep; SPHINCS names live in `namespace Quantum.Sphincs.Assembly`, same short names as XMSS's are fine, but never `open Quantum.Xmss.Assembly` wholesale); do not commit; delete scratch files.

## Architecture
Sequential chain (`Quantum/Sphincs/Assembly/Security.lean`, `Hybrid/Masked.lean`'s `winProb_le_masked`): `winProb A = uavg (p1R A fullHw)` → masked graded hybrid (runtime 1 vs runtime 2 on `gameR msgPol A (pubOf L) (valueAt L)`, masses `hS_sph'`, `hRd_sph'`, bad fraction `stageFrac`) → table average to template data (`uavg_p2R_tab_le`, `winChgAvg`, no `q`) → event side (EventSide's `uavg_p2R_le_es` at `strPol` via Stream's `uavg_p2R_msgPol_eq_strPol`; event bound `ewR_le_sqrt_ref_sph`; classical costs `uavg_twPR_le_es`, the only place with `q ≤ 2^64`).

Depth version, for `A := serialize Ap` (no refuse needed: SPHINCS is stateless): every sequential lemma is reused on `A` with `q` = total width; only (1) the event bound and (2) the hybrid are redone on a parallel program `gameRPar Ap pol p v` over `ParR := parSpec (recHwSpec X Z HPos Selections) (portR X Z HPos Selections)` (lockstep `lockRoundR` rounds, as XPD's Sim), and (3) the classical caps are re-derived for all `q`.

## Slices and contracts (namespace `Quantum.Sphincs.Assembly`, dir `Quantum/Sphincs/Assembly/Depth/`)

### SpdSim: `Depth/Sim.lean`, `Depth/MassGame.lean`
Port of `Xmss/Assembly/Depth/{Sim,MassGame}.lean` to SPHINCS's `challengeT Selections cwUpd pol p` (Template.lean, same prim/perm/sign shape) and `realizeT v`. Exact statements (adapt only implicit-argument plumbing):
```lean
abbrev SAdversaryPar : Type 1 := AdversaryPar PublicKey Message (Option Signature) Forgery (X × Z)
noncomputable def prefixRPar (Ap : SAdversaryPar) (pol : DigestPolicy) (p : Pub) (v : (s : HPos) → XD s) :
  QComp ParR (QReg.of Unit) (QReg.of Unit) (PublicKey × (Forgery × SignLog Message (Option Signature)))
noncomputable def gameRPar (Ap) (pol) (p) (v) : QComp ParR (QReg.of Unit) (QReg.of Unit) Bool
theorem p2R_eq_par Ap pol p v : p2R pol (serialize Ap) p v =
  ((runtimeR m0R).par (portR X Z HPos Selections)).evalDistMap .instruments (gameRPar Ap pol p v) (SubState.basis ()) winObs {true}
theorem p1R_eq_par Ap (Lt : HonestTable → Hw X Z) L : p1R (serialize Ap) Lt L =
  ((runtime1R X Z (Lt L) m0R).par (portR ..)).evalDistMap .instruments (gameRPar Ap msgPol (pubOf L) (valueAt L)) (SubState.basis ()) winObs {true}
theorem eventWeight_prefixRPar_eq Ap pol p v (P) (ρ) : (runtimeR m0R).eventWeight .instruments P (prefixR pol (serialize Ap) p v) ρ =
  ((runtimeR m0R).par (portR ..)).eventWeight .instruments P (prefixRPar Ap pol p v) ρ
theorem twPR_eq_par Ap pol p v : twPR pol (serialize Ap) p v = ((runtimeR m0R).par (portR ..)).totalWeight .instruments
  (parWeight (portR ..) (extWeight (hwCost (dRref p v) (dPof p v)))) (prefixRPar Ap pol p v) initR
theorem readMass_gameRPar_eq Ap pol p v Hh Hk Hk' : (runtimeR m0R).totalWeight .instruments (readMass Hh Hk Hk') (gameR pol (serialize Ap) p v) initR =
  ((runtimeR m0R).par (portR ..)).totalWeight .instruments (parWeight (portR ..) (readMass Hh Hk Hk')) (gameRPar Ap pol p v) initR
theorem totalWeight_parSpongeMassR_gameRPar_eq Hh Hk Hk' Ap pol p v :
  ((runtimeR m0R).par (portR ..)).totalWeight .instruments (parSpongeMassR Hh Hk Hk') (gameRPar Ap pol p v) initR =
    (runtimeR m0R).totalWeight .instruments (spongeMass Hh Hk Hk') (gameR pol (serialize Ap) p v) initR
-- budgets of Ap: hq : ∀ pk, IsChargeBound (Ap pk) (cmdChargePar widthCharge) q; hd : … roundCharge d; hs : … signChargePar signatureLimit
theorem prefixRPar_hWidth Ap hq pol p v : IsChargeBound (prefixRPar Ap pol p v) (portCharge (portWidth (portR ..) .h)) (2 * q)
theorem prefixRPar_hDepth Ap hq hd pol p v : … (portCharge (portDepth (portR ..) .h)) (2 * min d q)
theorem prefixRPar_capWidth Ap hq pol p v : … (portCharge (capWidth (portR ..))) (4 * q)
theorem prefixRPar_cls Ap hs pol p v : … (portCharge (clsCount (portR ..) (hwExtCls X Z (Mem HPos) (recSpec HPos Selections)))) clsCap
theorem prefixRPar_mixed Ap pol p v : … (portCharge (mixedRounds (portR ..))) 0
theorem spongeRounds_gameRPar Ap hq hd pol p v : IsChargeBound (gameRPar Ap pol p v)
  (portCharge (spongeRounds (portR ..) (extCls X Z (Mem HPos) (recSpec HPos Selections)))) (10 * min d q)
```

### SpdEvent: `Depth/Event.lean`, `Depth/EventGame.lean`
SPHINCS's `Bad (evData p v) N = TgtBad ∪ CovBadOf` (Sphincs/Events.lean), both `HwTargetBad` (out `trunc128` resp. `covOut (coverOf v)`). Cells `Sc z` = union of the two `HwTargetBadAt z` (Xmss Depth/Event.lean); `covOut` has a small fiber only at the target `true`, so add the `_of_tgt` variant of `card_targetBadAt_updateH_le`/`freshAt_slice_hwTargetBadAt` (as CovBad.lean's `card_targetBad_updateH_le_of_tgt`); per-port union lemmas for `FreshAt`/`UpClosedAt`. Then EventSplit's `rpow_inv_two_eventWeight_extend_split_le` for `BadR p v progCap` and a copy of EventSqrt's `ewR_le_sqrt_of_fresh` with the prefix amplitude a free `T₀`. Exact statements:
```lean
noncomputable def epsHS (v : (s : HPos) → XD s) : ℝ≥0∞ :=
  ((2 ^ 960 : ℕ) : ℝ≥0∞) / Fintype.card X + ((2 ^ 838 * coverMass (coverOf v) : ℕ) : ℝ≥0∞) / Fintype.card X
noncomputable def capTermSD (q : ℕ) : ℝ≥0∞ :=
  ((4 * q : ℕ) : ℝ≥0∞) * (6 * (2 * capRateBound Z (progCap + (2 * q + 4 * q + clsCap + 1)) 18)) ^ (2⁻¹ : ℝ)
noncomputable def advTermSD (v) (q d : ℕ) : ℝ≥0∞ :=
  (6 * epsHS v * ((2 * min d q : ℕ) : ℝ≥0∞) * ((2 * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) + capTermSD q
theorem ewR_le_depth_of_par {q d : ℕ} {A : SAdversary} (hperm : ∀ pk, IsChargeBound (A pk) (cmdCharge permCharge) q)
    (hsign : ∀ pk, IsChargeBound (A pk) (cmdCharge signCharge) signatureLimit) (pol p v) (hπ : PermGood p.perm 18)
    {α : Type} (xP : QComp ParR (QReg.of Unit) (QReg.of Unit) α)
    (hev : (runtimeR m0R).eventWeight .instruments (hwProjector (BadR p v progCap)) (prefixR pol A p v) initR ≤
      ((runtimeR m0R).par (portR ..)).eventWeight .instruments (hwProjector (BadR p v progCap)) xP initR)
    (htw : ((runtimeR m0R).par (portR ..)).totalWeight .instruments (parWeight (portR ..) (extWeight (hwCost (dRref p v) (dPof p v)))) xP initR ≤ twPR pol A p v)
    (hxq : … portWidth .h … (2 * q)) (hxd : … portDepth .h … (2 * min d q)) (hxk : … capWidth … (4 * q))
    (hxK : … clsCount … clsCap) (hxm : … mixedRounds … 0) :
    ewR p v (gameR pol A p v) ≤ (advTermSD v q d + verTerm v q + (twPR pol A p v + verLin v q) ^ (2⁻¹ : ℝ)) ^ 2
```

### SpdCaps: `Depth/Caps.lean` (+ `Depth/CapsValue.lean` for numerics)
The sequential event side's only `q ≤ 2^64` uses are the classical caps behind EventSide's `uavg_twPR_le_es` (CostRefined `twPR_le`/`dRref_le_prefix`, EncRefined `cntEP_le`/`encRPre_le_lin`/`encE_le`, RecJ `recJPre_le`/`uavg_recJPre_le`, KeyLazy `uavg_kW_le` via `progCap_add_le`, CostRun `epsTot_le_add`/`epsW_prefixR_le`, and whatever they call). Re-derive them at an arbitrary grade `T` (as XPD's `Xmss/Assembly/Depth/Caps.lean` did for leanXMSS; read an internal working note, not included). Exact statements:
```lean
noncomputable def clsBoundSD (q : ℕ) : ℝ≥0∞
theorem uavg_twPR_le_esD {q : ℕ} {A : SAdversary} (hperm) (hsign) (par : PublicParameter) (perm : Equiv.Perm (X × Z)) (hk : Z → X)
    (hπ : PermGood perm 18) :
    uavg (fun θ : ((X → Z) × (X → Z)) × ((s : HPos) → XD s) ↦ if GoodES par perm hk θ then
      twPR strPol A (pubES par perm hk θ.1) θ.2 else 0) ≤ clsBoundSD q        -- NO range condition
theorem clsBoundSD_rpow_le {q : ℕ} (hq : q ≤ 2 ^ R) : clsBoundSD q ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal ((b₁ * √q + e₁ * q + c₁) / 2 ^ 64)
```
with `R` as large as possible (target ≥ 2^78.7; report the limiting term). Also the capacity numerics the closed form needs (any `q ≤ 2^R`): bounds on `capRateBound Z (progCap + (2q + 4q + clsCap + 1)) 18` and on `capRate (progCap + (6q + clsCap + 3 verifyBlocks + 1)) 18` (Sphincs/Events.lean), e.g. `≤ 37 (6q + 2^67)³ / 2^512`.

### Integration (SphincsQrpmDepth): `Depth/EventSide.lean`, `Depth/Security.lean`, `Depth/BoundValue.lean`
EventSide depth copy (`uavg_p2R_le_esD`, linearized in `covRate`, generic in the classical cap), depth masked hybrid (XPD `Depth/Hybrid.lean`'s `uavg_win_runtime1R_portR_le_masked` at `Θ = FT`, `x t = gameRPar Ap msgPol (pubOf (tabOf t)) (valueAt (tabOf t))`, `d = 10 min d q`, μ from `hS_sph'` via `totalWeight_parSpongeMassR_gameRPar_eq`, ν from `hRd_sph'` via `readMass_gameRPar_eq`), the bound `sphincsQrpmDepthBound q d = (√(eventTermSD q d (clsBoundSD q) + 2 goodESCap + 2^-777 + winChgCap + stageCap) + √(4·10 min d q·6q·kappaSph) + √readCapS)² + stageCap`, `leanSphincs_qrpm_depth_security`, closed form, corollary at `q ≤ 2^64`, `d ≤ 2^40`.

## DONE (SphincsQrpmDepth)
All 13 files under `Quantum/Sphincs/Assembly/Depth/` build together (`-- Quantum.Sphincs.Assembly.Depth.BoundValue`). `leanSphincs_qrpm_depth_security` (Security.lean), `sphincsQrpmDepthBound_le` (q ≤ 2^88: ((1566 √(q d') + q/2^25 + 641 √q + 57·2^30)/2^64)²), `sphincsQrpmDepthBound_two_pow_64_40_le` (≤ 1/6), `winProbPar_le_closedForm`. Axioms: propext, Classical.choice, Quot.sound.
