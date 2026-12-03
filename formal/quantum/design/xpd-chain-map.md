**Artifact limitation:** I could not write [xpd-chain-map.md](xpd-chain-map.md): this assignment is explicitly read-only, and the available tools have no write operation. The report below is ready for the main agent to save there. No files changed; no builds or tests run.

# XPD sequential-chain map

Paths below are relative to `formal/quantum/`. `Assembly/…` abbreviates `Quantum/Xmss/Assembly/…`.

## Summary

1. **All game-identification equalities are polymorphic in an arbitrary sequential adversary.** Instantiate them with the serialized parallel adversary unchanged.
2. **Depth-sensitive intervention points are precisely the prefix event bound and the masked hybrid inequality.** Preserve sequential `gameR`/`prefixR` for classical-cost, disclosure, trial, and reparametrization proofs; transport runs and accumulated weights through the lockstep equivalence.
3. **An operator/run equality alone does not automatically transfer intermediate `totalWeight` quantities.** The new bridge must support the particular event, hidden-mass, and classical-cost observables used at each intervention.
4. **The large-query extension is substantive.** The published theorem accepts every `q`, but above `2^64` it uses probability ≤ 1. The useful classical-cost proof itself relies on `q ≤ 2^64`, not just its final numerical simplification.
5. **Do not confuse `kappaS` with `kapS`:** `kappaS` is the constant hidden-mass bound; `kapS q` is a capacity-dependent classical potential charge.

## 1. Original game, simulation, canonical runtime

### Original QRPM game

`Quantum/SufCma/Game.lean:190-219`:

```lean
noncomputable def challenge (sk : SK) :
    CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (advSpec Req Resp S))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (qrpmSpec S))
  | _, .prim o =>
      QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.perm p) E ℓ =>
      QuantumComp.queryBind (spec := qrpmSpec S) p E ℓ
        fun r ↦ QuantumComp.pure ⟨ULift.up r, rfl⟩
  | _, .query (.sign r) E ℓ =>
      QuantumComp.bind (signTree sch e sk r E ℓ) fun _ l ↦
        QuantumComp.pure ⟨ULift.up l.2, l.1.symm⟩

noncomputable def challenged (sk : SK) {A B : QReg} {α : Type}
    (x : QComp (advSpec Req Resp S) A B α) : QComp (qrpmSpec S) A B α :=
  IFreeM.substitute (challenge sch e sk) x

noncomputable def game (S0 : Seed) (A : Adversary PK Req Resp F S) :
    QComp (qrpmSpec S) (QReg.of Unit) (QReg.of Unit) Bool :=
  ((sch.generateKeys S0).toQuantumAt (permImpl e _)).bind fun keys ↦
    (challenged sch e keys.2 (withSignLog (A keys.1))).bind fun run ↦
      ((sch.verify keys.1 run.1).toQuantumAt (permImpl e _)).bind fun verified ↦
        QuantumComp₂.pure (sch.winningCondition run.2 run.1 && verified)

noncomputable def winProb [Fintype Seed] (A : Adversary PK Req Resp F S) : ℝ≥0∞ :=
  ∑ S0 : Seed, Pr{let s ← sch.sampleSeed}[s = S0] *
    qrpmEvalDistMap .instruments (game sch e S0 A)
      (SubState.basis ()) (fun _ p ↦ p.2.2) {true}
```

No adversary-shape or budget hypotheses.

### Simulation enters the challenger

`Assembly/GameT.lean:715-726`:

```lean
noncomputable def challengeD (pub : Pub) (v : HPos → Digest) :
    IPFunctor.CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (advSpec (X × Z)))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwSpec X Z M))
  | A, .prim o => liftReadProg
      ((simulate LocalSig.Interp.instruments pub.perm
        (challenge sufCmaScheme keccakStateEquiv (noKey pub) A (.prim o))).liftOrdinary
          (t := hwReadCmdSpec X Z M))
  | A, .query (.perm p) E ℓ => liftReadProg
      ((simulate LocalSig.Interp.instruments pub.perm
        (challenge sufCmaScheme keccakStateEquiv (noKey pub) A
          (.query (.perm p) E ℓ))).liftOrdinary
            (t := hwReadCmdSpec X Z M))
  | _, .query (.sign r) E ℓ =>
      QuantumComp.bind (signAtD M pub v r E ℓ)
        fun _ l ↦ QuantumComp.pure ⟨ULift.up l.2, l.1.symm⟩
```

`Assembly/GameT.lean:751-757`:

```lean
noncomputable def gameD (pub : Pub) (v : HPos → Digest)
    (A : Adversary (X × Z)) :
    QComp (hwSpec X Z M) (QReg.of Unit) (QReg.of Unit) Bool :=
  QuantumComp₂.bind
    (IPFunctor.IFreeM.substitute (challengeD M pub v)
      (withSignLog (A (pkOf pub v))))
    fun run ↦
      (liftReadQ M ((readsProgram M pub.perm _
        (schemeWithHashFromSeed.verify (pkOf pub v) run.1)).map Prod.fst)).bind
        fun verified ↦
          QuantumComp₂.pure (sufCmaScheme.winningCondition run.2 run.1 && verified)
```

This is the concrete substitution boundary relevant to serialization versus lockstep simulation.

### Template program and realization

`Assembly/Template.lean:1340-1355`: `challengeT` has the same local/permutation simulation branches as `challengeD`, but uses `readLift goodAll`; signing uses `signAt M upd pub`.

```lean
noncomputable def challengedT (pub : Pub) {A B : QReg} {α : Type}
    (x : QComp (advSpec (X × Z)) A B α) : QComp (XSpec M) A B α :=
  IPFunctor.IFreeM.substitute (challengeT M upd pub) x
```

`Assembly/Template.lean:1365-1389`:

```lean
noncomputable def gameT (pub : Pub) (A : Adversary (X × Z)) :
    QComp (XSpec M) (QReg.of Unit) (QReg.of Unit) Bool :=
  revealThen goodAll {.inl rootPos} fun r₀ ↦
    (challengedT M upd pub
      (withSignLog (A ⟨extendVals r₀.1 rootPos, pub.param⟩))).bind fun run ↦
      (readLiftQ goodAll ((readsProgram M pub.perm _
        (schemeWithHashFromSeed.verify
          ⟨extendVals r₀.1 rootPos, pub.param⟩ run.1)).map Prod.fst)).bind
        fun verified ↦
          QuantumComp₂.pure (sufCmaScheme.winningCondition run.2 run.1 && verified)

noncomputable def prefixT (pub : Pub) (A : Adversary (X × Z)) :
    QComp (XSpec M) (QReg.of Unit) (QReg.of Unit)
      (PublicKey × (Forgery × SignLog)) :=
  revealThen goodAll {.inl rootPos} fun r₀ ↦
    (challengedT M upd pub
      (withSignLog (A ⟨extendVals r₀.1 rootPos, pub.param⟩))).bind fun run ↦
      QuantumComp₂.pure (⟨extendVals r₀.1 rootPos, pub.param⟩, run)
```

`Assembly/Template.lean:393-395`:

```lean
def realizeT {L : LocalSig.{u, v}} {Ω : QReg → Type w} {A : QReg}
    (v : (s : S) → D s)
    (y : QuantumComp L (tmplSpec X Z S D M good) Ω A) :
    QuantumComp L (recHwSpec X Z S M) Ω A :=
  IPFunctor.IFreeM.mapLens (tmplLens v) y
```

Realization replaces lazy programs by actual program ports; reveals become record ports while returning the prescribed hidden values.

### Runtimes

`Assembly/Template.lean:323-324`:

```lean
noncomputable def runtimeR (m₀ : Finset S × M) :
    QuantumRuntime (recHwSpec X Z S M) :=
  (runtime2 X Z m₀).extend (t := recSpec S M) recStep
```

`Assembly/RecordPorts.lean:321-324`:

```lean
noncomputable def runtime1R (L : Hw X Z) (m₀ : Finset S × M') :
    QuantumRuntime (recHwSpec X Z S M') :=
  (runtime1 X Z L m₀).extend (t := recSpec S M') recStep
```

### Canonical game

`Assembly/GameR.lean:74-79,90-107`:

```lean
def m0 : Selections := fun _ _ ↦ none
def m0R : Mem := (∅, m0)

noncomputable def gameR (A : Adversary (X × Z)) (L : HonestTable) :
    QComp (recHwSpec X Z HPos Selections) (QReg.of Unit) (QReg.of Unit) Bool :=
  realizeT (valueAt L) (gameT Selections cwUpd (pubOf L) A)

noncomputable def prefixR (A : Adversary (X × Z)) (L : HonestTable) :
    QComp (recHwSpec X Z HPos Selections) (QReg.of Unit) (QReg.of Unit)
      (PublicKey × (Forgery × SignLog)) :=
  realizeT (valueAt L) (prefixT Selections cwUpd (pubOf L) A)

theorem gameR_eq (A : Adversary (X × Z)) (L : HonestTable) :
    gameR A L =
      (prefixR A L).bind fun x ↦
        realizeT (valueAt L) (verifyT Selections (pubOf L) x)
```

These hold for arbitrary `A`.

### Exact equality chain

`Assembly/FullTable.lean:624-628`:

```lean
theorem winProb_eq_uavg_full (A : Adversary (X × Z)) :
    winProb sufCmaScheme keccakStateEquiv A = uavg (fun L ↦
      (spongeHardwiredReadRuntime X Z (fullHw L) ()).evalDistMap .instruments
        (gameReadsT Unit (pubOf L) (valueAt L) A)
        (SubState.basis ()) (fun p ↦ p.2.2) {true})
```

`Assembly/Security.lean:400-411`:

```lean
theorem p1T_eq_p1K (A : Adversary (X × Z)) {Lt : HonestTable → Hw X Z}
    (hLt : ∀ L, HwLe (tableHw L) (Lt L)) (L : HonestTable) :
    p1T A Lt L = p1K A Lt L

theorem p1K_eq_p1R (A : Adversary (X × Z))
    (Lt : HonestTable → Hw X Z) (L : HonestTable) :
    p1K A Lt L = p1R A Lt L
```

The meanings, `Security.lean:203-235`:

- `p1T`: `spongeHardwiredReadRuntime`, `gameReadsT Unit … A`.
- `p1K`: `runtime1 X Z (Lt L) ()`, `gameD Unit … A`.
- `p1R`: `runtime1R X Z (Lt L) m0R`, `gameR A L`.
- `p2R x2 L`: `runtimeR m0R`, `x2 L`.

All use `.evalDistMap .instruments … (SubState.basis ()) winObs {true}`.

**Classification:** all equalities accept arbitrary `A`. `p1T_eq_p1K` requires table inclusion, not an adversary fact. Its implementation uses program-specific `dropsTo_gameD`; that proof is already universal in `A`.

`Assembly/GameT.lean:843-858`:

```lean
theorem dropsTo_challengeD {pub : Pub} {v : HPos → Digest}
    (h : ProgsOf W pub v) (A : QReg)
    (c : (QuantumComp.toIPFunctor LocalSig.instruments.{0}
      (advSpec (X × Z))).A A) :
    DropsTo W (challengeD M pub v A c)
      (challengeWith M pub.perm (noKey pub) (signAtR M pub v) A c)

theorem dropsTo_gameD {pub : Pub} {v : HPos → Digest}
    (h : ProgsOf W pub v) (A : Adversary (X × Z)) :
    DropsTo W (gameD M pub v A) (gameReadsT M pub v A)
```

`p1K_eq_p1R` uses `dropRec_gameT cwUpd … A` and `evalDistMap_runtime1R_eq`.

**Important:** runtime 1 → runtime 2 is an inequality, not another game equality.

## 2. Event-bound intervention

Common implicit hypotheses in `CostRefined`, `GameR` and Security proofs:

```lean
variable {q : ℕ} {A : Adversary (X × Z)}
  (hperm : ∀ pk, IPFunctor.IFreeM.IsChargeBound
    (A pk) (cmdCharge permCharge) q)
  (hsign : ∀ pk, IPFunctor.IFreeM.IsChargeBound
    (A pk) (cmdCharge signCharge) lifetime)
```

### Prefix, then verification

`Assembly/CostRefined.lean:634-647`:

```lean
theorem ewPrefix_le_ref (L : HonestTable) (hπ : PermGood L.perm 18) :
    (runtimeR m0R).eventWeight .instruments
      (hwProjector (BadR L progCap)) (prefixR A L) initR ≤
      (advTerm q + twPR A L ^ (2⁻¹ : ℝ)) ^ 2
```

Its exact instantiation of the generic theorem is:

```lean
eventWeight_runtimeR_le (q := 6 * q) (K := clsCap)
  (BadR L progCap) (labelFree_badR L progCap)
  (fun W m ↦ upClosed_slice_bad W m.2) m0R (empty_not_mem_bad m0)
  advEps
  (fun n _ ↦ advEps_ne_top n)
  (fun n _ W m ↦ freshBound_slice_badR L hπ (n + clsCap + 1) W m)
  (dRref L) (dPof L)
  (fun c σ hσ ↦
    potential_hwReadKraus_le_refinedT (BadR L progCap) c σ hσ)
  (fun c σ hσ ↦
    potential_hwProgKraus_le (BadR L progCap) (fun _ ↦ 0)
      (fun _ ↦ conjTranspose_zero) (fun _ ↦ mul_zero 0) c σ hσ)
  .instruments (prefixR A L)
  (advCalls_prefixR hperm hsign L)
  (clsCalls_prefixR hperm hsign L)
  (SubState.basis ())
```

`Assembly/CostRefined.lean:652-657`:

```lean
theorem ewR_le_sqrt_of_prefix (L : HonestTable) (hπ : PermGood L.perm 18)
    {T : ℝ≥0∞}
    (hpreT : (runtimeR m0R).eventWeight .instruments
      (hwProjector (BadR L progCap)) (prefixR A L) initR ≤
        (advTerm q + T ^ (2⁻¹ : ℝ)) ^ 2) :
    ewR (gameR A) L ≤
      (advTerm q + verTerm q + (T + verLin q) ^ (2⁻¹ : ℝ)) ^ 2
```

`Assembly/CostRefined.lean:728-730`:

```lean
theorem ewR_le_sqrt_ref (L : HonestTable) (hπ : PermGood L.perm 18) :
    ewR (gameR A) L ≤
      (advTerm q + verTerm q + (twPR A L + verLin q) ^ (2⁻¹ : ℝ)) ^ 2
```

**Depth seam:** `ewR_le_sqrt_of_prefix` hard-codes `advTerm q`; a depth assembly needs an amplitude-parametric counterpart, even if its verification proof is reused unchanged.

### Generic runtime theorem

`Assembly/RecordPorts.lean:909-936`, exact statement:

```lean
theorem eventWeight_runtimeR_le
    (B : Set (HwReg X Z (Finset S × M'))) [DecidablePred (· ∈ B)]
    (hB : LabelFree X Z S M' B)
    (hup : ∀ W m, UpClosed (slice B W m)) (m₀ : Finset S × M')
    (hempty :
      ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) ∉ B)
    {q K : ℕ} (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < q, ε n ≠ ⊤)
    (hε : ∀ n < q, ∀ W m, FreshBound (slice B W m) (n + K + 1) (ε n))
    (dR : HwRead X Z (Finset S × M') →
      Matrix (Unit × HwReg X Z (Finset S × M'))
        (Unit × HwReg X Z (Finset S × M')) ℂ → ℝ≥0∞)
    (dP : HwProg X Z →
      Matrix (Unit × HwReg X Z (Finset S × M'))
        (Unit × HwReg X Z (Finset S × M')) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector B)
      (MatrixMap.conj (hwReadKraus c r) σ) ≤
        potential (hwProjector B) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector B)
      (MatrixMap.conj (hwProgKraus c r) σ) ≤
        potential (hwProjector B) σ + dP c σ)
    (I : L.Interp) (x : QuantumComp L (recHwSpec X Z S M') Wf A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦
        if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) q)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦
        if extCls X Z (Finset S × M') (recSpec S M') i then 1 else 0) K)
    (ρ : SubState A) :
    (runtimeR m₀).eventWeight I (hwProjector B) x
        (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) ≤
      (∑ n ∈ Finset.range q, (6 * ε n) ^ (2⁻¹ : ℝ) +
        (runtimeR m₀).totalWeight I (extWeight (hwCost dR dP)) x
          (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)
            ^ (2⁻¹ : ℝ)) ^ 2
```

The more general `eventWeight_extend_le`, `RecordPorts.lean:862-900`, has the same `hup`, `hempty`, `ε`, fresh-bound and read/program-cost hypotheses, with:

- `B : Set (HwReg X Z M)`, initial hardwiring `W₀`, memory `m₀`;
- explicit `σ₀`, `s₀`, and equalities identifying them with `spongeHardwiredRuntime X Z W₀ m₀`;
- an arbitrary extra oracle `t`, its `step'`, costs `dT`;
- `hgT`: every extra branch grows database grade from at most `n` to at most `n+1`;
- `hdT`: its summed potential is bounded by starting potential plus `dT`;
- arbitrary `x : QuantumComp L ((hwSpec X Z M).sum t) Wf A`;
- two charges using `extCls X Z M t`.

Its exact conclusion is:

```lean
((QuantumRuntime.mk _ σ₀ s₀).extend step').eventWeight I
    (hwProjector B) x (ρ.matrix ⊗ₖ σ₀.matrix) ≤
  (∑ n ∈ Finset.range q, (6 * ε n) ^ (2⁻¹ : ℝ) +
    ((QuantumRuntime.mk _ σ₀ s₀).extend step').totalWeight I
      (sumWeight (hwCost dR dP) dT) x
        (ρ.matrix ⊗ₖ σ₀.matrix) ^ (2⁻¹ : ℝ)) ^ 2
```

`eventWeight_runtimeR_le` specializes extra ports to `recStep`, sets their cost to zero, and uses `LabelFree` to justify that zero cost.

### Event and fresh rates

`Assembly/GameR.lean:125-139`:

```lean
def BadR (L : HonestTable) (N : ℕ) : Set (HwReg X Z Mem) :=
  {r | (r.1, r.2.1, r.2.2.2) ∈ Bad L N}

noncomputable def ewR {α : Type}
    (x2 : HonestTable →
      QComp (recHwSpec X Z HPos Selections)
        (QReg.of Unit) (QReg.of Unit) α)
    (L : HonestTable) : ℝ≥0∞ :=
  (runtimeR m0R).eventWeight .instruments
    (hwProjector (BadR L progCap)) (x2 L) initR
```

`Quantum/Xmss/Events.lean:877-884`:

```lean
abbrev Bad (L : HonestTable) (N : ℕ) : Set (HwReg X Z Selections) :=
  HwTargetBad L.perm trunc128 (xmssTgtHw L) N

theorem mem_bad_iff {D : DbReg X Z} {W : Hw X Z} {m : Selections} :
    (D, W, m) ∈ Bad L N ↔
      dbGrade W ≤ N ∧ union W D ∈ xmssBad L (exOf L W) m.toMemory
```

`Quantum/Xmss/Classify.lean:347-348`:

```lean
abbrev xmssBad (L : HonestTable) (Ex : Set Slot) (M : Memory) :
    Set (Dbs X Z) :=
  TargetBad L.perm trunc128 (xmssTgt L Ex M)
```

`Quantum/Sponge/Target.lean:28-30`:

```lean
def TargetBad (π : Equiv.Perm (X × Z)) (out : X → Y)
    (tgt : List X → Option Y) : Set (Dbs X Z) :=
  {D | ¬ Good π D ∨ ∃ t y, tgt t = some y ∧ Reaches π D out t y}
```

`Assembly/GameR.lean:254-258`:

```lean
theorem freshBound_slice_badR (L : HonestTable)
    (hπ : PermGood L.perm 18) (T : ℕ) (W : Hw X Z) (m : Mem) :
    FreshBound (slice (BadR L progCap) W m) T
      (preimageRateBound (X := X) (Z := Z)
        (progCap + T) 18 (2 ^ 960))
```

`Quantum/Sponge/Bound.lean:132-135`:

```lean
noncomputable def preimageRateBound (T G F : ℕ) : ℝ≥0∞ :=
  max ((F : ℕ) / Fintype.card X : ℝ≥0∞)
    (max
      (((T + 1) * ((T + 1) * T + 2 * T) * G : ℕ) /
        Fintype.card Z : ℝ≥0∞)
      (((T + 1) + T * ((T + 1) * T + T + 1) * G +
          T * T * G + T : ℕ) / Fintype.card Z : ℝ≥0∞))
```

Thus the existing event theorem charges **all six sponge calls** at the maximum of the `h` rate `2^-128` and two capacity rates. XPD must split these rates rather than replace `6q` by depth inside `advEps`.

## 3. Hybrid intervention

`Quantum/Xmss/Hybrid/GradedMasked.lean:165-183`, exact statement:

```lean
theorem uavg_win_runtime1R_le_graded_total_masked_pad
    {E' : Type*} [Fintype E'] [Nonempty E']
    (L : Θ → Hw X Z) (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X)
    (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M')
    (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ)
    {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) q)
    (G : Θ × E' → Prop) [DecidablePred G] (μ ν : ℝ≥0∞)
    (hμ : uavg (fun t : Θ × E' ↦ if G t then
      (runtimeR m₀).totalWeight I
        (spongeMass (Hhθ t.1) (Hkθ t.1) (Hk'θ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ
          (runtimeR (X := X) (Z := Z) m₀).init.matrix)
      else 0) ≤ μ)
    (hν : uavg (fun t : Θ × E' ↦ if G t then
      (runtimeR m₀).totalWeight I
        (readMass (Hhθ t.1) (Hkθ t.1) (Hk'θ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ
          (runtimeR (X := X) (Z := Z) m₀).init.matrix)
      else 0) ≤ ν) :
    uavg (fun θ ↦
      (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦
        (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        (4 * (q * μ)) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)) ^ 2 +
        (Fintype.card (Θ × E') : ℝ≥0∞)⁻¹ *
          (Finset.univ.filter fun t ↦ ¬G t).card
```

`Assembly/Security.lean:453-455`:

```lean
def maskG (t : HonestTable × RE) : Prop :=
  r0G treeQ 18 t ∧ TrialHidGood (pubR (r0E t).1) (r0E t).2.1
```

`Security.lean:561-575,581-602` supplies:

```lean
uavg (fun t : HonestTable × RE ↦ if maskG t then
  (runtimeR m0R).totalWeight .instruments
    (spongeMass (coverH t.1) (coverK t.1) (coverK' t.1))
    (gameR A t.1) initR else 0)
  ≤ ((6 * q : ℕ) : ℝ≥0∞) * kappaS
```

and the corresponding `readMass` bound `≤ readCap`.

`Security.lean:606-614`:

```lean
theorem uavg_p1R_le :
    uavg (p1R A fullHw) ≤
      (uavg (p2R (gameR A)) ^ (2⁻¹ : ℝ) + hybTerm q) ^ 2 + r0Term
```

Instantiation:

- `Θ = HonestTable`, padding `RE`.
- hardwiring `fullHw`, covers `covers_fullHw`.
- `x = gameR A`, memory `m0R`, initial state basis `()`.
- event `{true}`, observation `winObs`.
- generic theorem’s `q := 6*q`.
- `μ := 6*q*kappaS`, `ν := readCap`.
- bad fraction bounded by `r0Term`.

Therefore `sqrt (4 * 6q * 6q * kappaS)` has **two distinct sources**: the Cauchy-Schwarz count of calls, and total hidden mass. A depth proof replaces the former accounting, not the latter indiscriminately.

## 4. Exact bound definitions and dependencies

The following are exact definition bodies; all bound-valued definitions are `noncomputable` unless indicated otherwise.

### Counts and fresh event amplitude

`Assembly/GameR.lean:212-222`:

```lean
def clsCap : ℕ :=
  3 * (signBlocks * lifetime + verifyBlocks) + 2 * progCap

def advEps (n : ℕ) : ℝ≥0∞ :=
  preimageRateBound (X := X) (Z := Z)
    (progCap + (n + clsCap + 1)) 18 (2 ^ 960)

def advTerm (q : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (6 * q), (6 * advEps n) ^ (2⁻¹ : ℝ)
```

`Assembly/Costs.lean:915`: `def progCap : ℕ := reqCells * lifetime`.

`Assembly/EventSqrt.lean:758-770`:

```lean
def verEps (q : ℕ) : ℝ≥0∞ :=
  preimageRateBound (X := X) (Z := Z)
    (progCap + (6 * q + clsCap + 3 * verifyBlocks + 1)) 18 (2 ^ 960)

def verTerm (q : ℕ) : ℝ≥0∞ :=
  ((3 * verifyBlocks : ℕ) : ℝ≥0∞) * verEps q ^ (2⁻¹ : ℝ)

def verLin (q : ℕ) : ℝ≥0∞ :=
  ((3 * verifyBlocks : ℕ) : ℝ≥0∞) * keepCost X Z (verEps q)
```

### Capacity-dependent encoding costs

`Assembly/EncPorts.lean:776-779,1369,1536-1548`:

```lean
def capKJ (T G : ℕ) : ℕ :=
  (T + 1) * ((T + 1) * T + 2 * T) * G

def capKJ' (T G : ℕ) : ℕ :=
  (T + 1) + T * ((T + 1) * T + T + 1) * G + T * T * G + T

def epsLev (T G : ℕ) : ℝ :=
  ((capKJ T G + capKJ' T G : ℕ) : ℝ) / Fintype.card Z

def nD (q : ℕ) : ℕ := 6 * q + clsCap
def nW : ℕ := progCap + 1
def potCap (q : ℕ) : ℕ := nW + nD q + 1

def epsQ (q : ℕ) : ℝ := epsLev (nW + nD q) 18

def kapS (q : ℕ) : ℝ :=
  potCap q * (2 * √(6 * epsQ q) + 6 * epsQ q)
```

`Assembly/EncRefined.lean:1068-1070,1533-1548,2718-2720`:

```lean
def kapR6 (q : ℕ) : ℝ :=
  potCap q *
    (epsQ q + (2 / Fintype.card X + 2 / Fintype.card Z) + 2 * √(epsQ q)) +
    6 / (Fintype.card X : ℝ)

def encE0 (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ 128 : ℝ)⁻¹ *
    (2 ^ 22 * ((6 * q + progCap : ℕ) : ℝ≥0∞) +
      2 ^ 22 * (ENNReal.ofReal (kapS q) * ((6 * q : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (kapR6 q) * (clsCap : ℝ≥0∞)) +
      (clsCap : ℝ≥0∞))

def encBeta (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ 128 : ℝ)⁻¹ *
    (2 ^ 22 * ENNReal.ofReal (3 * ((nW + nD q : ℕ) : ℝ)))

def encGamma (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ 128 : ℝ)⁻¹ *
    (2 ^ 22 * (potCap q : ℝ≥0∞))

def encDelta : ℝ≥0∞ :=
  1 + ENNReal.ofReal (2 ^ 128 : ℝ)⁻¹ * (2 ^ 22 * 3)

def encEC (q : ℕ) : ℝ≥0∞ :=
  2 * encE0 q +
    (2 * encDelta + 1) *
      (ENNReal.ofReal (2 / Fintype.card Z) * (clsCap : ℝ≥0∞)) +
    ENNReal.ofReal kapRR * (clsCap : ℝ≥0∞)
```

`Assembly/CostRefined.lean:357-358`:

```lean
def kapRR : ℝ :=
  (2 ^ 301 : ℝ)⁻¹ + (2 / Fintype.card X + 2 / Fintype.card Z) +
    2 * √((2 ^ 301 : ℝ)⁻¹)
```

### Recorded program jumps

`Assembly/RecJ.lean:422-429,773-775`:

```lean
def recN : ℕ := 2 * progCap + 1

def recS (q : ℕ) : ℝ :=
  recN * (2 * √(6 * epsQ q) + 6 * epsQ q)

def recR (q : ℕ) : ℝ :=
  recN *
    (epsQ q + (2 / Fintype.card X + 2 / Fintype.card Z) + 2 * √(epsQ q))

def recCap (q : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (recS q) * ((6 * q : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (recR q) * (clsCap : ℝ≥0∞)) +
    (recN : ℝ≥0∞) *
      ((2 ^ 301)⁻¹ * progCap + progCap * (2 ^ 170 : ℝ≥0∞)⁻¹)
```

`recCap q` is the underlying varying cap. `recJCap` below is its fixed-range replacement.

### Final composition

`Assembly/Security.lean:283-367`:

```lean
def keyBadCap : ℝ≥0∞ := (2 ^ 170 : ℝ≥0∞)⁻¹

def progBound : ℝ≥0∞ :=
  (2 ^ 301 : ℝ≥0∞)⁻¹ * progCap + progCap * keyBadCap

def recJCap : ℝ≥0∞ := (2 ^ 35 : ℝ≥0∞)⁻¹

def cwRecCap (q : ℕ) : ℝ≥0∞ :=
  cwRevTau q cwReEpsC + cwJunk + clsCap * ENNReal.ofReal (1 / 2 ^ 400)

def decHitTau : ℝ≥0∞ := ENNReal.ofReal (1 / 2 ^ 74)

def recOffTau : ℝ≥0∞ :=
  ENNReal.ofReal (2 / Fintype.card Z) * (clsCap : ℝ≥0∞)

def recBadCap : ℝ≥0∞ :=
  2 * decHitTau + recConv + 0 + recOffTau

def flipMassCap (q : ℕ) : ℝ≥0∞ := cwRecCap q + recBadCap

def clsBound (q : ℕ) : ℝ≥0∞ :=
  ((encEC q + 2 * encBeta q * flipMassCap q +
      2 * encGamma q * (progBound + recJCap)) ^ (2⁻¹ : ℝ) +
    flipMassCap q ^ (2⁻¹ : ℝ)) ^ 2 + progBound

def readTerm : ℝ≥0∞ :=
  ENNReal.ofReal (readError X Z verifyBlocks verifyBlocks verifyBlocks)

def permTerm : ℝ≥0∞ := ENNReal.ofReal (1 / 2 ^ 777)
def disjCap : ℝ≥0∞ := (2 ^ 170 : ℝ≥0∞)⁻¹

def goodTerm : ℝ≥0∞ :=
  permTerm + disjCap + ENNReal.ofReal (1 / 2 ^ 173)

def trialCap : ℝ≥0∞ := ENNReal.ofReal (1 / 2 ^ 399)

def eventTerm (q : ℕ) : ℝ≥0∞ :=
  (advTerm q + verTerm q + (clsBound q + verLin q) ^ (2⁻¹ : ℝ)) ^ 2 +
    readTerm + trialCap + goodTerm

def kappaS : ℝ≥0∞ :=
  (2 ^ 128 : ℝ≥0∞)⁻¹ + (2 ^ 189 : ℝ≥0∞)⁻¹

def readCap : ℝ≥0∞ :=
  htrialTau (2 * clsCap) + ENNReal.ofReal (1 / 2 ^ 117)

def hybTerm (q : ℕ) : ℝ≥0∞ :=
  (4 * (((6 * q : ℕ) : ℝ≥0∞) *
    (((6 * q : ℕ) : ℝ≥0∞) * kappaS))) ^ (2⁻¹ : ℝ) +
    readCap ^ (2⁻¹ : ℝ)

def r0Term : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2 ^ 174) + ENNReal.ofReal (1 / 2 ^ 400)

def qrpmBound (q : ℕ) : ℝ≥0∞ :=
  (eventTerm q ^ (2⁻¹ : ℝ) + hybTerm q) ^ 2 + r0Term
```

### Closed form and range hypotheses

`Assembly/BoundValue.lean:442-445`:

```lean
theorem qrpmBound_le {q : ℕ} (hq : q ≤ 2 ^ 64) :
    qrpmBound q ≤
      ENNReal.ofReal
        (((28 * q + 21 * 2 ^ 14 * √(q : ℝ) + 75 * 2 ^ 30) / 2 ^ 64) ^ 2)
```

Complete list of range-dependent declarations in `BoundValue.lean`:

| Line | Declaration | Use of range |
|---:|---|---|
| 61 | `nWD_le` | `nW+nD q ≤ 2^68+1` via `progCap_add_le`. |
| 66 | `potCap_le_real` | `potCap q ≤ 2^68+2`. |
| 80 | `advEntries_le` | Also `n < 6*q`; entries ≤ `2^68`. |
| 87 | `advEps_le` | Capacity cubics fit below `2^-128`. |
| 103 | `advTerm_le` | `≤ ofReal (15*q/2^64)`. |
| 122 | `verTerm_le_ofReal` | Calls `verTerm_le hq`. |
| 141 | `progVer_le` | Uses `verLin_le hq`. |
| 156 | `cwFreshEps_le_of` | Separate `G ≤ 2^68`; bounds fresh rate by `2^-370`. |
| 169 | `flipMassCap_le` | Uses `6*q+clsCap ≤ 2^68`; result `6*q/2^94+2^-60`. |
| 193 | `kapS_le` | `epsQ_le hq`, potential cap; result `2^-78`. |
| 210 | `kapR6_le` | Same inputs; result `2^-79`. |
| 265 | `encE0_le` | Bounded `kapS`, `kapR6`, plus explicit real cast of `q≤2^64`. |
| 284 | `encEC_le` | Uses `encE0_le hq`. |
| 300 | `encBeta_le` | Bounded `nW+nD q`; result `2^-36`. |
| 311 | `encGamma_le` | Bounded `potCap`; result `2^-37`. |
| 323 | `encIn_le` | Combines preceding caps and flip mass. |
| 338 | `clsVer_rpow_le` | Uses `encIn_le`, `flipMassCap_le`, `progVer_le`. |
| 384 | `eventTerm_rpow_le` | Uses bounded adversary, verification, classical terms. |
| 442 | `qrpmBound_le` | Uses `eventTerm_rpow_le hq`. |
| 456 | `qrpmBound_two_pow_30_le` | `q≤2^30`; derives `q≤2^64`, bounds `√q≤2^15`; result `2^-54`. |
| 471 | `qrpmBound_two_pow_50_le` | `q≤2^50`; derives `q≤2^64`, bounds `√q≤2^25`; result `2^-18`. |

The line anchors for declarations around 141 to 384 refer to the declaration region; the exact source statements and proof bodies were inspected.

**No `q≤2^64` needed:** `progBound_le`, `kapRR_le`, `restTerms_le`, `readCap_le`, `hybTerm_le`, `root_sq_le`, `r0Term_le`.

Range restrictions already present upstream:

- `CostRun.lean:940`:
  ```lean
  theorem progCap_add_le {q : ℕ} (hq : q ≤ 2 ^ 64) :
      progCap + (6 * q + clsCap) ≤ 2 ^ 68
  ```
- `CostRefined.lean:735-770`: `dRref_le_prefix`, `twPR_le` use this capacity cutoff.
- `EncRefined.lean:1553`, `:2726`: `encRPre_le_lin`, `encE_le` require the range.
- `RecJ.lean:779`, `:804`, `:826`, `:843`, `:869`: underlying average bound, `epsQ_le`, `recS_le`, `recR_le`, `recCap_le` require it.
- `Security.lean:618`, `:713`, `:724`, `:751`, `:784`: program-cost average, encoding average, classical-cost average, event average, final nontrivial bound require it.

**What grows for larger `q`:**

- `nD`, `potCap`, `encBeta`, `encGamma`: linear in `q`.
- `epsQ`: cubic capacity polynomial divided by `|Z|`.
- `kapS`, `kapR6`: include both potential-times-square-root-rate and potential-times-rate terms.
- `recCap`: variable `recS*q + recR*clsCap`; **cannot retain `recJCap=2^-35` without a new proof**.
- `advEps`, `verEps`: capacity components eventually exceed the fixed `h` rate.
- `cwRecCap`/`flipMassCap`: first-reveal contribution grows with `q`; fresh-cell contribution also depends on `6q+clsCap`.
- `encBeta*flipMassCap`: includes a quadratic contribution.
- Fixed `kapRR` and the fixed `2^-301` rate inside `progBound` are used through grade-restricted proofs; extending the domain requires revisiting those certificates, not merely leaving the definitions unchanged.

[INFERENCE] In the square-root-dominated capacity regime, `kapS*q` has a `q^(7/2)` contribution and `recS*q` a `q^(5/2)` contribution; their formulas also contain higher-degree rate terms. These are not uniform asymptotic replacements for the exact definitions.

## 5. Charge-only versus structural dependencies

### Charge-only generic machinery

- `RecordPorts.lean:862-936`: arbitrary program, two `IsChargeBound`s, event freshness and per-port cost certificates.
- `Hybrid/GradedMasked.lean:165-183`: arbitrary program family, sponge charge, coverage and masked mass bounds.
- `Security.lean:528-555`, `sum_trialRecW_le`: converts a pointwise mass ≤ twice trace and a read/record charge into `2*clsCap`.
- Verification propagation in `CostRefined.lean:652-725`: prefix grade follows from total call charge; verification program has its own read charges.

These generic theorems do not inspect adversary syntax.

### Structure used to establish reusable facts

`GameTCalls.lean:1365-1403` proves the actual simulation/signing substitution costs:

```lean
theorem chg_challengeT (pub : Pub) {S : ℕ}
    (hS : ∀ B r, IFreeM.IsChargeBound (signT M upd pub B r)
      (portCharge (tCharge M a b c d)) S)
    (A : QReg)
    (cmd : QuantumComp.Cmd LocalSig.instruments.{0} (advSpec (X × Z)) A) :
    IFreeM.IsChargeBound (challengeT M upd pub A cmd)
      (portCharge (tCharge M a b c d))
      (advCharge (6 * a) S A cmd)
```

It cases on local operation/permutation/signing. `chg_gameT_of_signT` then uses `IsChargeBound.substitute`, signing-log charge preservation, root reveal, and verification cost.

`GameTCalls.lean:1438-1504` gives:

- `hN_sponge`: `6*q`;
- `hN_cls`: `3*(signBlocks*lifetime+verifyBlocks)+2*progCap`;
- `hN_readRec`: the same classical cap;
- `hN_prog`: `progCap`.

`GameR.lean:271-303` packages these as `advCalls_gameR`, `clsCalls_gameR`, `progCalls_gameR`, `advCalls_prefixR`, `clsCalls_prefixR`. Prefix charges come from `gameR_eq` and `isChargeBound_of_bind₂`.

Other genuine structural facts:

- `GameT.lean:843-858`: per-command program-drop proof, lifted through arbitrary substitution.
- `GameTCalls.lean:631,652`: induction over arbitrary free programs for invariant/composition infrastructure.
- `GameTCalls.lean:756,926`: `hp_challengeT`, `keepsLab_challengeT`.
- `Security.lean:561-602`: hidden/read mass estimates use template disclosure, honest paths, seed families, and trial invariants, not just a scalar call bound.
- `Security.lean:713-737`: classical averages rely on prefix-specific recording, program safety, key laziness and reparametrization.
- `Security.lean:696-707`: recorded bad mass uses `NoLeafReuse A`.

**These facts already quantify over arbitrary sequential `A`.** Serialization does not require reproving their inductions. A new lockstep program is not syntactically `gameR A L`, however, so direct application requires a bridge back to the existing program or separate structural lemmas.

### Final assembly and no-reuse caveat

`Assembly/Security.lean:784-794`:

```lean
theorem winProb_le_qrpmBound (hleaf : NoLeafReuse A) (hq : q ≤ 2 ^ 64) :
    winProb sufCmaScheme keccakStateEquiv A ≤ qrpmBound q
```

Its chain is:

```text
winProb
  = uavg (p1T A fullHw)
  = uavg (p1R A fullHw)
  ≤ (sqrt (uavg (p2R (gameR A))) + hybTerm q)^2 + r0Term
  ≤ qrpmBound q
```

`Assembly/Security.lean:831-838`:

```lean
theorem leanXmss_qrpm_security :
    QuantumStronglyUnforgeable sufCmaScheme keccakStateEquiv lifetime qrpmBound :=
  fun q A hq hs ↦
    if hle : q ≤ 2 ^ 64 then
      (winProb_le_winProb_refuse keccakStateEquiv A).trans
        (winProb_le_qrpmBound
          (fun pk ↦ isChargeBound_refuse (hq pk))
          (fun pk ↦ isChargeBound_refuse (hs pk))
          (noLeafReuse_refuse A) hle)
    else
      (winProb_le_one A).trans
        (one_le_qrpmBound (not_le.mp hle))
```

[INFERENCE] A depth theorem must additionally preserve the round budget through no-reuse refusal, or prove a compatible parallel refusal/serialization relation. The existing assembly demonstrates preservation of sequential permutation/signing charges, not a depth certificate.

## Architecture / recommended proof boundary

```text
parallel adversary
  → serialization
  → existing FullTable / program-drop / record-drop equalities
  → canonical sequential gameR and prefixR
      ├─ existing classical-cost and masked-mass estimates
      ├─ new lockstep transport → h-round event bound + k/k' residual
      └─ new lockstep transport → depth-aware masked hybrid
  → amplitude-parametric verification propagation
  → existing averaging/end-game decomposition
  → new range-aware classical caps and depth closed form
```

Preserve the pinned sequential definitions. The minimal depth assembly needs new event/hybrid amplitudes, transport lemmas strong enough for their weight observables, a generalized verification-combination lemma, and revised capacity estimates for the intended query range.