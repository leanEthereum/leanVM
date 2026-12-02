module

public import X86Bridge.PinKeccakStuck
public import X86Bridge.PinKeccakTools
public import X86Bridge.PinProve
public import X86Bridge.PinChildBus
public import X86Bridge.PinOod
public import X86.Model.KeccakGkr.Reduction

/-!
# P11: the Keccak reduction's head, and the relation `kR`

`ProvePhases.keccak` relates `Callees.keccak` (`Witness::prove`, `KecDeps.prove`) with `keccakPhase` beside
`keccakPhaseProve`. This file proves it up to the cut after the head (P11a): `keccak_match` (the phase on one run)
and `keccak_field` (the field's statement, given its premises for every run) from

* `KecIs`: `Callees.keccak` is `Witness::prove` on `KecDeps`' parts (the model, `Reduction.lean`);
* `KecFacts`: the shape (`n_log = τ`, `12` rounds a segment, two segments), the instance point (`formal/`'s
  `KECCAK` point), the committed block (`q_keccak`'s column, `2^(τ + 6)` words): P3, P4 and P9 facts;
* `CommittedPin`: the head's arithmetic, `output_words`' value is the honest script's `committed`;
* `KecRest` (P11b to P11d): the layers and the two openings, from the head's state on.

At the cut, both sides have sent the committed outputs' value (the grind before the segment has zero bits on every
side, `grindingBits 6 = 0`). `kR := kRel`: the third result is the second (`alongside`), and `KOut`: the ring
switch's point is `open_inputs`', the slices are `q_keccak`'s bit slices there, the column claims are the outputs'
opening (on `q_keccak`, at `open_outputs`' point, valued `q_keccak`'s extension there): what ring switching (P12)
and the opening (P13, P14) read.

**`KecRest` cannot hold as `Match` stands** (`kecRest_stuck`): every layer's `s` is `grind_sample`, a move `Mv` lacks
(`PinKeccakStuck`). The field needs that move, `Mv.grindS`, with its `Match` case (`PinKeccakGrindS` proves the
transcript step it rests on).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover.KeccakGkr (layersProve keccakProve keccakPhaseProve slotWords openRound openFold inputProve
  OpenState)
open X86.Model (V)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.Prove2Model (Openings)
open X86.Pilot.WitPModel (Shape proveM fromFirst fromHead)
open X86.Pilot.WitPHead (firstM wordWeightsM outputWordsM tablesM)
open X86.Model.KeccakGkr.Reduction (KecDeps KecIs)
open X86.Model.LeanVmCore.Prover (Deps)
open X86.Pilot.NodeAggModel (Guest)
open X86Bridge.BatchAD (vE)

/-! ## `formal/`'s phase, split after the committed outputs' value -/

/-- The `KECCAK` table's log-height. -/
abbrev tauK (L : LeanVM.Protocol.Verifier.Layout) : ℕ := L.tableLogHeights.getD opKeccak 0

/-- `q_keccak`'s column. -/
def colK (cols : Array (Array K)) (n : ℕ) : K := (cols.getD qkeccak #[]).getD n 0

/-- The table's output lanes the reduction is claimed on. -/
def lanesK (ev : List (List E × List E)) : List E :=
  (List.range 25).map fun lane ↦ (ev.getD opKeccak ([], [])).2.getD (keccakOut + lane) 0

theorem keccakPhase_eq (L : LeanVM.Protocol.Verifier.Layout) (ev : List (List E × List E)) :
    keccakPhase L ev = verifyKeccak (tauK L) (ev.getD opKeccak ([], [])).1 (lanesK ev) := rfl

theorem keccakPhaseProve_eq (τ : ℕ) (cols : Array (Array K)) (ev : List (List E × List E)) :
    keccakPhaseProve τ cols ev = keccakProve (colK cols) (τ - 4) (ev.getD opKeccak ([], [])).1 (lanesK ev) := rfl

/-- `verifyKeccak` after the committed outputs' value. -/
def restV (ls : ℕ) (inst output segment lanePoint : List E) (committed : E) :
    VerifierProgram (List ColumnClaim × List E × List E) := do
  let packBits := ls - 4
  let rLow := inst.take 4
  let first := keccakFirstClaim inst segment lanePoint output committed
  let claim ← keccakLayers ls (List.range keccakDepth) first
  let outputs ← if 1 < keccakSegments then do
      let (slot, weights, value) ← keccakOpen ls first 1 (keccakSegments - 1) committed
      let word ← VerifierProgram.readScalar
      VerifierProgram.require (weights.headD 0 * word = value)
      pure [(⟨qkeccak, rLow ++ inst.drop 4 ++ slot, word⟩ : ColumnClaim)]
    else pure []
  let (low, value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot, weights, value) ← keccakOpen ls claim 0 keccakSegments value
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require (multilinearEval claim.mu low * dot weights slices = value)
  return (outputs, low ++ claim.point.take packBits ++ slot, slices)

theorem gb6 : grindingBits (keccakSegmentBits + keccakLaneBits) = 0 := gb_small _ (by decide)

theorem verifyKeccak_eq (ls : ℕ) (inst output : List E) : verifyKeccak ls inst output =
    (VerifierProgram.sampleChallenges keccakSegmentBits).bind fun segment =>
      (VerifierProgram.sampleChallenges keccakLaneBits).bind fun lanePoint =>
        VerifierProgram.readScalar.bind fun committed => restV ls inst output segment lanePoint committed := by
  unfold verifyKeccak
  simp only [gb6, VerifierProgram.grindProofOfWork, show (1 < keccakSegments) = True from eq_true (by decide),
    ↓reduceIte]
  rfl

/-- The committed outputs' value the honest prover sends. -/
def committedS (col : ℕ → K) (P : ℕ) (inst segment lanesPt : List E) : E :=
  (eqKernel segment).getD 0 0 *
    sumRange 25 fun l ↦ (eqKernel lanesPt).getD l 0 * (slotWords col (P + 4) inst).getD (25 + l) 0

/-- `keccakProve` after the committed outputs' value. -/
def restS (col : ℕ → K) (P : ℕ) (inst output segment lanesPt : List E) : Script Unit :=
  let V := slotWords col (P + 4) inst
  let eS := eqKernel segment
  let eL := eqKernel lanesPt
  (layersProve col P (List.range' 0 12)
      (keccakFirstClaim inst segment lanesPt output (committedS col P inst segment lanesPt))).bind fun claim ↦
  let wo : Array E := Array.ofFn (n := 64) fun o ↦
    if 25 ≤ o.val ∧ o.val < 50 then eS.getD 0 0 * eL.getD (o.val - 25) 0 else 0
  (sumcheckBy openRound openFold (List.replicate 6 none) ⟨1, [(wo, V)]⟩).bind fun x ↦
  let word := (x.2.pairs.headD (#[], #[])).2.getD 0 0
  (Script.sendE word).bind fun _ ↦ inputProve col P claim

theorem keccakProve_eq (col : ℕ → K) (P : ℕ) (inst output : List E) : keccakProve col P inst output =
    (Script.sampleN keccakSegmentBits).bind fun segment =>
      (Script.sampleN keccakLaneBits).bind fun lanesPt =>
        (Script.sendE (committedS col P inst segment lanesPt)).bind fun _ =>
          restS col P inst output segment lanesPt := by
  unfold keccakProve
  rw [gb6]
  rfl

/-! ## The relation `kR` -/

/-- The multilinear extension of `q_keccak`'s words at `p`. -/
def colMle (col : ℕ → K) (p : List E) : E := multilinearEval ((List.range (2 ^ p.length)).map fun n ↦ ofK (col n)) p

/-- The multilinear extension of bit `z` of `q_keccak`'s words at `p`. -/
def colBitMle (col : ℕ → K) (z : ℕ) (p : List E) : E :=
  multilinearEval ((List.range (2 ^ p.length)).map fun n ↦ if (col n).toBitVec.getLsbD z then 1 else 0) p

/-- **What ring switching and the opening read of the reduction**: the ring switch's point is `open_inputs`', of
`τ + 6` coordinates, the slices `q_keccak`'s bit slices there; the column claims are `open_outputs`' opening (if a
segment's output is committed), on `q_keccak` at its point, valued `q_keccak`'s extension there. -/
structure KOut (col : ℕ → K) (τ : ℕ) (o : Openings) (k : List ColumnClaim × List E × List E) : Prop where
  point : o.inputs.map vE = k.2.1
  pointLen : k.2.1.length = τ + qkeccakSlotBits
  slices : k.2.2 = (List.range kBits).map fun z ↦ colBitMle col z k.2.1
  outputs : k.1.map (fun c ↦ (c.column, c.point)) = (o.outputs.map fun p ↦ [(qkeccak, p.map vE)]).getD []
  values : ∀ c ∈ k.1, c.value = colMle col c.point

/-- **`kR`**: the script's result is the verifier's (`alongside`), and `KOut`. -/
def kRel {D : Deps} {G : Guest} (En : Env D G) (o : Openings) (k' kc : List ColumnClaim × List E × List E) : Prop :=
  kc = k' ∧ KOut (colK En.W.cols) (tauK En.W.layout) o k'

/-! ## The premises -/

/-- **The reduction's inputs as `formal/` has them** (P3, P4, P9): the shape, the instance point, the block. -/
structure KecFacts {C : X86.Pilot.Prove2Model.Callees} (Kd : KecDeps C) (wt : C.Wt) (cl : C.Cl)
    (cols : Array (Array K)) (τ : ℕ) (inst : List E) : Prop where
  nLog : (Kd.sh wt).nLog = τ
  depth : (Kd.sh wt).depth = keccakDepth
  segs : (Kd.sh wt).segments = keccakSegments
  inst : (Kd.inst cl).map vE = inst
  instLen : (Kd.inst cl).length = τ
  cmLen : (Kd.cm wt).length = 2 ^ (τ + qkeccakSlotBits)
  col : ∀ n, n < 2 ^ (τ + qkeccakSlotBits) → colK cols n = BF64.ofBitVec ((Kd.cm wt).getD n 0)
  tau : keccakMinStepsLog ≤ τ ∧ τ + qkeccakSlotBits < 64

/-- **The head's arithmetic** (P11a): `output_words`' value at the first claim's word weights is the honest
script's `committed`. -/
def CommittedPin : Prop :=
  ∀ (sh : Shape) (cm : List (BitVec 64)) (inst seg rl : List V) (col : ℕ → K),
    sh.segments = keccakSegments → seg.length = keccakSegmentBits → rl.length = keccakLaneBits →
    inst.length = sh.nLog → keccakMinStepsLog ≤ sh.nLog → sh.nLog + qkeccakSlotBits < 64 →
    cm.length = 2 ^ (sh.nLog + qkeccakSlotBits) →
    (∀ n, n < 2 ^ (sh.nLog + qkeccakSlotBits) → col n = BF64.ofBitVec (cm.getD n 0)) →
    vE (outputWordsM sh cm inst (wordWeightsM sh (firstM inst seg rl))).2 =
      committedS col (sh.nLog - 4) (inst.map vE) (seg.map vE) (rl.map vE)

/-- **P11b to P11d at the head's cut**: from the first claim, the tables and the output words, the layers and the
openings match `formal/`'s rest, ending in `KOut`. -/
def KecRest {C : X86.Pilot.Prove2Model.Callees} (Kd : KecDeps C) (wt : C.Wt) (cl : C.Cl) (cols : Array (Array K))
    (τ : ℕ) (ev : List (List E × List E)) : Prop :=
  ∀ seg rl : List V, seg.length = keccakSegmentBits → rl.length = keccakLaneBits →
    Match (fun o k' (_ : Unit) nt => KOut (colK cols) τ o k' ∧ 1 ≤ nt) 1 false
      (fromHead Kd.callees (Kd.wk wt) (Kd.sh wt) (Kd.cm wt) (Kd.inst cl)
        (outputWordsM (Kd.sh wt) (Kd.cm wt) (Kd.inst cl) (wordWeightsM (Kd.sh wt) (firstM (Kd.inst cl) seg rl))).1
        (wordWeightsM (Kd.sh wt) (firstM (Kd.inst cl) seg rl)) 0 (firstM (Kd.inst cl) seg rl) (tablesM (Kd.sh wt)))
      (restV τ (ev.getD opKeccak ([], [])).1 (lanesK ev) (seg.map vE) (rl.map vE)
        (committedS (colK cols) (τ - 4) (ev.getD opKeccak ([], [])).1 (seg.map vE) (rl.map vE)))
      (restS (colK cols) (τ - 4) (ev.getD opKeccak ([], [])).1 (lanesK ev) (seg.map vE) (rl.map vE))

/-! ## The head -/

theorem segLog_eq {sh : Shape} (h : sh.segments = keccakSegments) : sh.segLog = keccakSegmentBits := by
  unfold Shape.segLog
  rw [h]
  decide

theorem stackLog_eq {sh : Shape} (h : sh.segments = keccakSegments) : sh.stackLog = sh.nLog + qkeccakSlotBits := by
  unfold Shape.stackLog Shape.slotLog
  rw [h]
  rfl

/-- **P11a on one run, beside the raw script**: the head (no grind, the segment's and the lanes' challenges, the
committed outputs' value), then `KecRest`. -/
theorem head_match {C : X86.Pilot.Prove2Model.Callees} (Kd : KecDeps C) (hc : CommittedPin) {wt : C.Wt} {cl : C.Cl}
    {cols : Array (Array K)} {τ : ℕ} {ev : List (List E × List E)}
    (hf : KecFacts Kd wt cl cols τ (ev.getD opKeccak ([], [])).1) (hr : KecRest Kd wt cl cols τ ev) :
    Match (fun o k' (_ : Unit) nt => KOut (colK cols) τ o k' ∧ 1 ≤ nt) 1 false (Kd.prove wt cl)
      (verifyKeccak τ (ev.getD opKeccak ([], [])).1 (lanesK ev))
      (keccakProve (colK cols) (τ - 4) (ev.getD opKeccak ([], [])).1 (lanesK ev)) := by
  have hlen : (Kd.inst cl).length = (Kd.sh wt).nLog := by rw [hf.instLen, hf.nLog]
  have hcm : (Kd.cm wt).length = 2 ^ (Kd.sh wt).stackLog := by rw [stackLog_eq hf.segs, hf.nLog, hf.cmLen]
  have hg : ¬((Kd.inst cl).length ≠ (Kd.sh wt).nLog ∨ (Kd.cm wt).length ≠ 2 ^ (Kd.sh wt).stackLog) := by
    rintro (h | h)
    · exact h hlen
    · exact h hcm
  have h1 : 1 < (Kd.sh wt).segments := by rw [hf.segs]; decide
  unfold KecDeps.prove proveM
  rw [ite_eq_right hg, verifyKeccak_eq, keccakProve_eq, segLog_eq hf.segs,
    show X86.Pilot.Prove2Model.grindBits (keccakSegmentBits + X86.Pilot.WitPModel.laneBits) = 0 by decide]
  refine Match.grind0 ?_
  refine match_sampleN _ _ _ _ (fun h => absurd h Bool.false_ne_true) fun seg hseg => ?_
  refine match_sampleN _ _ _ _ (fun h => absurd h Bool.false_ne_true) fun rl hrl => ?_
  simp only [fromFirst, h1, ite_true]
  have he := hc (Kd.sh wt) (Kd.cm wt) (Kd.inst cl) seg rl (colK cols) hf.segs hseg hrl hlen
    (by rw [hf.nLog]; exact hf.tau.1) (by rw [hf.nLog]; exact hf.tau.2) (by rw [hf.nLog]; exact hf.cmLen)
    (fun n hn => hf.col n (by rw [← hf.nLog]; exact hn))
  rw [hf.inst, hf.nLog] at he
  exact Match.send he (hr seg rl hseg hrl)

/-- **P11a on one run**: `ProvePhases.keccak`'s `Match`, at `kR := kRel`. -/
theorem keccak_match {D : Deps} {G : Guest} (Kd : KecDeps D.C) (hK : KecIs D.C Kd) (hc : CommittedPin)
    (En : Env D G) (cl : D.C.Cl) (ev' ev : List (List E × List E))
    (hev : ev'.getD opKeccak ([], []) = ev.getD opKeccak ([], []))
    (hf : KecFacts Kd (D.C.noVirt En.wt) cl En.W.cols (tauK En.W.layout) (ev.getD opKeccak ([], [])).1)
    (hr : KecRest Kd (D.C.noVirt En.wt) cl En.W.cols (tauK En.W.layout) ev) :
    Match (fun o k' kc nt => kRel En o k' kc ∧ 1 ≤ nt) 1 false (D.C.keccak (D.C.noVirt En.wt) cl)
      (keccakPhase En.W.layout ev')
      (Script.alongside (keccakPhase En.W.layout ev)
        (keccakPhaseProve (En.W.layout.tableLogHeights.getD opKeccak 0) En.W.cols ev)) := by
  have hP : keccakPhase En.W.layout ev' = keccakPhase En.W.layout ev := by
    simp only [keccakPhase_eq, lanesK, hev]
  rw [hP, hK, keccakPhaseProve_eq, keccakPhase_eq]
  refine match_mono (fun o k' kc nt h => ?_) (match_alongside (head_match Kd hc hf hr))
  obtain ⟨h1, _, h2, h3⟩ := h
  exact ⟨by unfold kRel; exact ⟨h1, h2⟩, h3⟩

/-- **P11, the field** (`ProvePhases.keccak`, `PinPhases.ProveOpen.keccak`) at `kR := kRel`, given for every run
the premises `buR` and `clR` must supply (the `KECCAK` table's evaluations, `KecFacts`) and `KecRest`. -/
theorem keccak_field {D : Deps} {G : Guest} (Kd : KecDeps D.C) (hK : KecIs D.C Kd) (hc : CommittedPin)
    (buR : Env D G → D.C.Bu → BusResult → BusResult → Prop)
    (clR : Env D G → D.C.Cl → List (List E × List E) → List (List E × List E) → Prop)
    (hcl : ∀ En bu bus' bus cl ev' ev, buR En bu bus' bus → clR En cl ev' ev →
      ev'.getD opKeccak ([], []) = ev.getD opKeccak ([], []) ∧
      KecFacts Kd (D.C.noVirt En.wt) cl En.W.cols (tauK En.W.layout) (ev.getD opKeccak ([], [])).1 ∧
      KecRest Kd (D.C.noVirt En.wt) cl En.W.cols (tauK En.W.layout) ev) :
    ∀ (En : Env D G) bu bus' bus cl ev' ev, buR En bu bus' bus → clR En cl ev' ev →
      Match (fun o k' kc nt => kRel En o k' kc ∧ 1 ≤ nt) 1 false (D.C.keccak (D.C.noVirt En.wt) cl)
        (keccakPhase En.W.layout ev')
        (Script.alongside (keccakPhase En.W.layout ev)
          (keccakPhaseProve (En.W.layout.tableLogHeights.getD opKeccak 0) En.W.cols ev)) := by
  intro En bu bus' bus cl ev' ev hb hc'
  obtain ⟨h1, h2, h3⟩ := hcl En bu bus' bus cl ev' ev hb hc'
  exact keccak_match Kd hK hc En cl ev' ev h1 h2 h3

/-- **`KecRest` fails as `Match` stands**: its script begins with the layers, stuck at the first `s`
(`grind_sample`, which `Mv` has no move for). -/
theorem kecRest_stuck {C : X86.Pilot.Prove2Model.Callees} (Kd : KecDeps C) (wt : C.Wt) (cl : C.Cl)
    (cols : Array (Array K)) (τ : ℕ) (ev : List (List E × List E)) : ¬KecRest Kd wt cl cols τ ev := by
  intro h
  refine match_not_stuck (h [0] [0, 0, 0, 0, 0] (by decide) (by decide)) ?_
  unfold restS
  exact layersProve_stuck _ _ 0 _ _ _

end X86Bridge.Pin

end
