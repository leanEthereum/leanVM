module

public import X86Bridge.PinAnnounce
public import X86Bridge.WitRelProve
public import X86.Pilot.WitPModel

/-!
# `prove_scalars`: `ProveObl` from its phases

`ProvePhases D G` splits `ProveObl` for the prover model `LeanVmCore.Prover.prove D` into one hypothesis per phase,
each to be proved on its own:

* `exec`, `run` (P1, P2): `execute_scalars` refuses where `formal/`'s execution fails, and runs where it succeeds,
  with the size checks passing and the layout's size within `2^30` exactly where `formal/`'s witness exists;
* `seedIv`, `seedPi`, `annV`, `annRet` (P5): `ProverState::new`'s words are the IV's and the statement's (so it
  holds `formal/`'s seed, `seed_env`); the announced scalars are `Witness.announce`, which the verifier reads to the
  witness's layout (so the announcement is a phase, `announce_env`);
* `commit`, `ood` (P6, P7), `bus` (P8), `table` (P9), `pub` (P10), `keccak` (P11), `ring` (P12), `opening` (P13,
  P14): each a `Match` of the model's moves with `formal/`'s phase, beside the honest script's, on a node's run
  (`Env`); `Callees.commit` splits at its definition (`add_root`, then `StackOpen.ood`), `open` at `openSplit`, and
  the phases' results related by `cmR`, `buR`, `clR`, `piR`, `kR`, `ringR`, which the adjacent phases' proofs fix.

O1 and O3 (`OpeningsObl`, `ShapeObl`) are separate: `PinProof.openings_of` proves O1 from the phases.
`PinPhases.ProveOpen` is what is left open of all this once the proved phases are plugged in.

`agree_run` composes the phases (`phase_match` each, then `runScript_honest`'s chain): the model's run and the honest
script's end together, their states related. `proveObl_of`: `ProveObl` of any record whose `prove` is the model.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Prover LeanVM.Guest LeanVM.Guest.Prover
open LeanVM.FvEntry.Phases (PState phaseRun runFromState runFromState_step' runFromState_last runFromState_bind
  vbind_assoc sbind_ret runFromState_ret runScript_eq_runFromState verifierOpeningClaims scriptOpeningClaims
  prove_eq_runScript)
open X86.Pilot.NodeAggModel (Fns Guest ProofV)
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.StackOpenModel (Mv PS hashToScalars)
open X86.Pilot.Prove2Model (Callees Res Stats IsPow2 rowCounts committedSize restBuild restCommit restBus restXi
  restClaims restSlots restOpen intoPcs xiBase proveM)
open X86.Model.LeanVmCore.Prover (Deps runM runM_bind piPair ivWords piWords proofOf)
open X86Bridge.Hash (kf eOf)
open X86Bridge.BatchAD (vE)
open X86Bridge.Wit (Honest guestProof ProveObl)

/-! ## A node's run -/

/-- **A node's run on both sides**: the hints, statement and rate, the node, `formal/`'s execution and witness, the
model's execution (refusing no read). -/
structure Env (D : Deps) (G : Guest) where
  hints : List Strm
  pi : List X86.Model.V
  rate : Nat
  s : NodeStatement
  w : NodeWitness
  t : Execution guestProgram
  W : Witness
  e : D.C.Ex
  honest : Honest hints pi s w
  exec : guestExecution guestProgram s w = .ok t
  wit : witness? guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t = some W
  rateOk : 1 ≤ rate ∧ rate ≤ 4
  ex : D.C.exec (D.inV G hints) (piPair pi) = some e
  unread : D.C.unread e = []

namespace Env

variable {D : Deps} {G : Guest} (E : Env D G)

def x : D.C.In := D.inV G E.hints
def logMem : Nat := Nat.log2 (D.C.memLen E.e)
def la : D.C.La := D.C.layoutOf (Nat.log2 G.ops.length) E.logMem (rowCounts (D.C.rowLens E.e))
def wt : D.C.Wt := D.C.build E.x E.e E.la
def st : Stats := ⟨D.C.cycles E.e, D.C.rows E.la, committedSize (D.C.places E.la), D.C.memUsed E.e⟩
/-- The statement's digest as the verifier reads it. -/
def pd : Digest := publicInputDigest (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) E.s))
/-- `formal/`'s sponge seed. -/
def seed : KeccakState := Id.run (spongeSeedWith kf (bytecodeWords guestProgram) E.pd)
/-- `ProverState::new`'s state. -/
def s0 : PS := X86.Pilot.Prove2Model.seed (ivWords G.iv) (piWords E.pi)
/-- The model's program after the checks. -/
def rest : Mv Res := restBuild D.C E.x E.wt E.la E.logMem E.rate E.st
/-- **The trees after the commitment**: the stack's level-0 tree, at height `stackLog - 6 + rate`. -/
def trees0 : Trees :=
  [Id.run (buildTreeM kf (E.W.layout.stackLog - 6 + E.rate) (stackWordFast E.W.layout.stackLog E.rate E.W.stack))]

end Env

/-! ## The phases -/

/-- **`Prove_2`'s phases**, each a hypothesis to be proved alone (see the module docstring). -/
structure ProvePhases (D : Deps) (G : Guest) : Type 1 where
  /-- The out-of-domain claim's relation to the commitment. -/
  cmR : Env D G → D.C.Cm → StackClaim → List E × E → Prop
  /-- The bus proof's relation to the verifier's and the script's results. -/
  buR : Env D G → D.C.Bu → BusResult → BusResult → Prop
  /-- The table claims'. -/
  clR : Env D G → D.C.Cl → List (List E × List E) → List (List E × List E) → Prop
  /-- `r_pi`'s, to the public input's claims. -/
  piR : Env D G → X86.Model.V → List ColumnClaim → List ColumnClaim → Prop
  /-- The Keccak reduction's openings'. -/
  kR : Env D G → X86.Pilot.Prove2Model.Openings → List ColumnClaim × List E × List E →
    List ColumnClaim × List E × List E → Prop
  /-- `stack_open::open`'s state after the ring switch's moves, and its relation to ring switching's results. -/
  RT : Type
  ringR : Env D G → RT → E × (List E → E) → RingOut → Prop
  /-- `pcs::open` at the phase boundary: ring switching, then the stacked opening. -/
  ringM : D.C.Cm → D.C.Wt → List X86.Pilot.StackOpenModel.Claim → X86.Pilot.StackOpenModel.RingOpen → Mv RT
  openRest : D.C.Cm → D.C.Wt → List X86.Pilot.StackOpenModel.Claim → X86.Pilot.StackOpenModel.RingOpen → RT →
    Mv Unit
  openSplit : ∀ cm w cls ring, D.C.openM cm w cls ring = (ringM cm w cls ring).bind (openRest cm w cls ring)
  /-- P1: the executor refuses where `formal/`'s execution fails. -/
  exec : ∀ hints pi s w, Honest hints pi s w → ∀ err, guestExecution guestProgram s w = .error err →
    ∀ e, D.C.exec (D.inV G hints) (piPair pi) = some e → D.C.unread e ≠ []
  /-- P1, P2: on an execution `formal/` makes, the executor runs, refusing no read, the sizes are powers of two, and
  the layout exceeds `2^30` exactly where `formal/` has no witness. -/
  run : ∀ hints pi rate s w t, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    1 ≤ rate ∧ rate ≤ 4 → ∃ e, D.C.exec (D.inV G hints) (piPair pi) = some e ∧ D.C.unread e = [] ∧
      IsPow2 (D.C.memLen e) ∧ IsPow2 G.ops.length ∧
      (witness? guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t = none ↔
        30 < D.C.mu (D.C.layoutOf (Nat.log2 G.ops.length) (Nat.log2 (D.C.memLen e)) (rowCounts (D.C.rowLens e))))
  /-- P5: `ProverState::new`'s IV words are `formal/`'s Fiat-Shamir IV's. -/
  seedIv : ∀ (_ : Env D G) j, j < 4 →
    (Id.run (fiatShamirIvWith kf (bytecodeWords guestProgram)))[j]! = UInt64.ofBitVec ((ivWords G.iv).getD j 0)
  /-- P5: its statement words are the statement digest's. -/
  seedPi : ∀ (E : Env D G) j, j < 4 → E.pd[j]! = UInt64.ofBitVec ((piWords E.pi).getD j 0)
  /-- P5: the announced scalars are `Witness.announce`. -/
  annV : ∀ E : Env D G,
    (X86.Pilot.Prove2Model.announce E.logMem (D.C.rows E.la) E.rate).map vE = E.W.announce E.rate
  /-- P5: the verifier reads the announcement and returns the witness's layout and the rate. -/
  annRet : ∀ E : Env D G,
    ReadsTo (readAnnouncedSizes (bytecodeWords guestProgram)) (E.W.announce E.rate) (E.W.layout, E.rate)
  /-- P6: the stack's commitment (`Callees.commit`'s `add_root`). -/
  commit : ∀ E : Env D G, Match (fun _ _ _ nt => nt = E.trees0) [] false
    (Mv.sendAll (hashToScalars (D.C.root E.wt (D.C.mu E.la) E.rate)))
    (commitStack E.W.layout.stackLog E.rate) (Script.commitS (stackWordFast E.W.layout.stackLog E.rate E.W.stack))
  /-- P7: the out-of-domain sample (`Callees.commit`'s rest). -/
  ood : ∀ E : Env D G, Match (fun cm ood oodS nt => cmR E cm ood oodS ∧ nt = E.trees0) E.trees0 false
    (X86.Model.Pcs.StackOpen.ood X86.Model.Primitives.Multilinear.eqSums (D.C.cmOf E.wt (D.C.mu E.la) E.rate)
      (D.C.q E.wt) (D.C.mu E.la))
    (readOod E.W.layout.stackLog) (oodFast E.W.layout.stackLog E.W.stack)
  /-- P8: the bus. -/
  bus : ∀ E : Env D G, Match (fun bu bus' bus nt => buR E bu bus' bus ∧ nt = E.trees0) E.trees0 false
    (D.C.balance E.x E.wt) (verifyBusBalance computedBytecodeValue E.W.layout)
    (Script.alongside (verifyBusBalance computedBytecodeValue E.W.layout) (busFast E.W.layout E.W.cols))
  /-- P9: the table sumcheck, with its grind and `xi`. -/
  table : ∀ (E : Env D G) bu bus' bus, buR E bu bus' bus →
    Match (fun cl ev' ev nt => clR E cl ev' ev ∧ nt = E.trees0) E.trees0 false
      ((X86.Pilot.StackOpenModel.Mv.grindE (X86.Pilot.Prove2Model.grindBits (xiBase + 3 - 1))).bind fun _ =>
        X86.Pilot.StackOpenModel.Mv.sampleE.bind fun xi => D.C.table E.wt bu xi)
      (tablePhase E.W.layout bus')
      (Script.alongside (tablePhase E.W.layout bus) (tableFast E.W.cols E.W.layout.tableLogHeights bus))
  /-- P10: the public input's challenge `r_pi`. -/
  pub : ∀ E : Env D G, Match (fun rpi pub' pub nt => piR E rpi pub' pub ∧ nt = E.trees0) E.trees0 false
    X86.Pilot.StackOpenModel.Mv.sampleE (publicInputPhase E.W.layout E.pd)
    (Script.alongside (publicInputPhase E.W.layout E.pd) Script.sampleE)
  /-- P11: the Keccak reduction. -/
  keccak : ∀ (E : Env D G) bu bus' bus cl ev' ev, buR E bu bus' bus → clR E cl ev' ev →
    Match (fun o k' kc nt => kR E o k' kc ∧ nt = E.trees0) E.trees0 false (D.C.keccak (D.C.noVirt E.wt) cl)
      (keccakPhase E.W.layout ev')
      (Script.alongside (keccakPhase E.W.layout ev)
        (KeccakGkr.keccakPhaseProve (E.W.layout.tableLogHeights.getD opKeccak 0) E.W.cols ev))
  /-- P12: ring switching, on the claims `finish_claims` and the Keccak reduction give. -/
  ring : ∀ (E : Env D G) cm ood oodS bu bus' bus cl ev' ev rpi pub' pub o k' kc, cmR E cm ood oodS →
    buR E bu bus' bus → clR E cl ev' ev → piR E rpi pub' pub → kR E o k' kc →
    Match (fun a rv rs nt => ringR E a rv rs ∧ nt = E.trees0) E.trees0 false
      (ringM cm (D.C.noVirt E.wt)
        (D.C.slots (D.C.noVirt E.wt) bu cl rpi ++ (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).1)
        (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).2)
      (ringSwitch k'.2.1 k'.2.2) (ringFast kc.2.1 kc.2.2)
  /-- P13, P14: the stacked opening. -/
  opening : ∀ (E : Env D G) cm ood oodS bu bus' bus cl ev' ev rpi pub' pub o k' kc a rv rs, cmR E cm ood oodS →
    buR E bu bus' bus → clR E cl ev' ev → piR E rpi pub' pub → kR E o k' kc → ringR E a rv rs →
    Match (fun _ _ _ _ => True) E.trees0 false
      (openRest cm (D.C.noVirt E.wt)
        (D.C.slots (D.C.noVirt E.wt) bu cl rpi ++ (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).1)
        (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).2 a)
      (verifyStackedOpening E.W.layout.stackLog E.rate
        (verifierOpeningClaims E.W.layout bus' ev' pub' k'.1 ood rv))
      (openingFast E.W.layout.stackLog E.rate E.W.stack
        (scriptOpeningClaims E.W.layout bus ev pub kc oodS rs))

/-! ## The composition -/

/-- **P5's seed**: `ProverState::new` holds `formal/`'s seed state. -/
theorem seed_env {D : Deps} {G : Guest} (P : ProvePhases D G) (E : Env D G) : Rel E.s0 (PState.init E.seed) := by
  unfold Env.seed
  rw [spongeSeed_kf]
  exact seed_rel _ _ _ _ (P.seedIv E) (P.seedPi E)

/-- **P5's announcement** as a phase. -/
theorem announce_env {D : Deps} {G : Guest} (P : ProvePhases D G) (E : Env D G) :
    Match (fun _ a' _ nt => a' = (E.W.layout, E.rate) ∧ nt = []) [] false
      (X86.Pilot.StackOpenModel.Mv.sendAll (X86.Pilot.Prove2Model.announce E.logMem (D.C.rows E.la) E.rate))
      (readAnnouncedSizes (bytecodeWords guestProgram)) (Script.sendList (E.W.announce E.rate)) := by
  have h := match_sendAll (nt := []) _ _ ((P.annV E).symm ▸ P.annRet E)
  rw [P.annV E] at h
  exact h

section Chain

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState) (fuel : Nat)
variable {α β γ δ ε : Type}

/-- A phase that finds no nonce, inside a program that continues: the run finds none (`PhasesHonest`'s). -/
theorem runFromState_none' {P : VerifierProgram α} {S : Script β} {σ : PState}
    (h : phaseRun F fuel P (some S) σ = pure none)
    (k : α → VerifierProgram γ) (r : γ → VerifierProgram ε) (g : β → Script δ) :
    runFromState F fuel ((P >>= k) >>= r) (some (S.bind g)) σ = pure none := by
  show runFromState F fuel ((P.bind k).bind r) _ σ = _
  rw [vbind_assoc]
  have hb := runFromState_bind F fuel (fun a ↦ (k a).bind r) g P (some S) σ
  rw [h, pure_bind] at hb
  exact hb

/-- The last phase finds no nonce: the run finds none. -/
theorem runFromState_last_none {P : VerifierProgram α} {S : Script β} {σ : PState}
    (h : phaseRun F fuel P (some S) σ = pure none) (r : α → VerifierProgram γ) :
    runFromState F fuel (P >>= r) (some S) σ = pure none := by
  have hb := runFromState_bind F fuel r Script.ret P (some S) σ
  rw [h, pure_bind] at hb
  simp only [Option.map_some, sbind_ret] at hb
  exact hb

end Chain

section ChainI

variable (fuel : Nat) {α β γ δ ε : Type} {P : VerifierProgram α} {S : Script β} {σ : PState}

/-! The steps over `Id`, from `PhaseRel`'s form of a phase's end (the conversion made on variables, where `phaseRun`
cannot compute). -/

theorem stepI {σ' : PState} {a : α} {b : β}
    (h : Id.run (phaseRun kf fuel P (some S) σ) = some (.done a (some (.ret b)) σ'))
    (k : α → VerifierProgram γ) (r : γ → VerifierProgram ε) (g : β → Script δ) :
    runFromState kf fuel ((P >>= k) >>= r) (some (S.bind g)) σ = runFromState kf fuel (k a >>= r) (some (g b)) σ' :=
  runFromState_step' kf fuel h k r g

theorem noneI (h : Id.run (phaseRun kf fuel P (some S) σ) = none)
    (k : α → VerifierProgram γ) (r : γ → VerifierProgram ε) (g : β → Script δ) :
    runFromState kf fuel ((P >>= k) >>= r) (some (S.bind g)) σ = pure none :=
  runFromState_none' kf fuel h k r g

theorem lastI {σ' : PState} {a : α} {b : β}
    (h : Id.run (phaseRun kf fuel P (some S) σ) = some (.done a (some (.ret b)) σ')) (r : α → VerifierProgram γ) :
    runFromState kf fuel (P >>= r) (some S) σ = runFromState kf fuel (r a) (some (.ret b)) σ' :=
  runFromState_last kf fuel h r

theorem lastNoneI (h : Id.run (phaseRun kf fuel P (some S) σ) = none) (r : α → VerifierProgram γ) :
    runFromState kf fuel (P >>= r) (some S) σ = pure none :=
  runFromState_last_none kf fuel h r

end ChainI

/-- **The two whole runs agree**: neither ends, or the model returns `Ok` and `formal/` the proof of a related
state. -/
def Agree (x : Option (Res × PS)) (y : Option Proof) : Prop :=
  (x = none ∧ y = none) ∨ ∃ st s' σ', x = some (.ok st, s') ∧ y = some σ'.proof ∧ Rel s' σ'

theorem agree_congr {x : Option (Res × PS)} {y y' : Option Proof} (h : y = y') (a : Agree x y') : Agree x y :=
  h ▸ a

theorem agree_congrL {x x' : Option (Res × PS)} {y : Option Proof} (h : x = x') (a : Agree x' y) : Agree x y :=
  h ▸ a

theorem runM_some {α β : Type} {A : Mv α} {f : α → Mv β} {s : PS} {r : α × PS} (h : runM A s = some r) :
    runM (A.bind f) s = runM (f r.1) r.2 := by
  rw [runM_bind, h]
  rfl

theorem runM_none {α β : Type} {A : Mv α} {f : α → Mv β} {s : PS} (h : runM A s = none) :
    runM (A.bind f) s = none := by
  rw [runM_bind, h]
  rfl

theorem bindM_eq {α β : Type} (A : Mv α) (f : α → Mv β) : (A >>= f) = A.bind f := rfl

/-- **The phases compose**: the model's run after the checks and the honest script's run agree. -/
theorem agree_run {D : Deps} {G : Guest} (P : ProvePhases D G) (E : Env D G) {fuel : Nat}
    (hfuel : fuel = fuelP) :
    Agree (runM E.rest E.s0)
      (Id.run (runScript kf (leanVmVerifierProgram (bytecodeWords guestProgram) E.pd) (honestScript E.W E.rate E.pd)
        E.seed fuel)) := by
  rw [runScript_eq_runFromState]
  unfold leanVmVerifierProgram verifyExecution honestScript
  unfold Env.rest restBuild
  simp only [bindM_eq]
  -- the announcement
  rcases phase_match (announce_env P E) hfuel (seed_env P E) rfl rfl with
    ⟨hx, hy⟩ | ⟨u1, s1, a1, b1, σ₁, hx, hy, hr1, hg1, hq1, ht1⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  subst hq1
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  rw [X86.Pilot.Prove2Model.Callees.commit, X86.Pilot.WitPModel.bind_assoc]
  -- the commitment
  rcases phase_match (P.commit E) hfuel hr1 (by rw [hg1]; rfl) ht1 with
    ⟨hx, hy⟩ | ⟨u2, s2, a2, b2, σ₂, hx, hy, hr2, hg2, hq2⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  -- the out-of-domain sample
  rcases phase_match (P.ood E) hfuel hr2 (by rw [hg2]; rfl) hq2 with
    ⟨hx, hy⟩ | ⟨cm, s3, ood, oodS, σ₃, hx, hy, hr3, hg3, ⟨hc3, hq3⟩⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  unfold restCommit
  simp only [bindM_eq]
  -- the bus
  rcases phase_match (P.bus E) hfuel hr3 (by rw [hg3]; rfl) hq3 with
    ⟨hx, hy⟩ | ⟨bu, s4, bus', bus, σ₄, hx, hy, hr4, hg4, ⟨hc4, hq4⟩⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  -- the table sumcheck
  have e5 : restBus D.C cm E.wt bu E.st =
      ((X86.Pilot.StackOpenModel.Mv.grindE (X86.Pilot.Prove2Model.grindBits (xiBase + 3 - 1))).bind fun _ =>
        X86.Pilot.StackOpenModel.Mv.sampleE.bind fun xi => D.C.table E.wt bu xi).bind
        fun cl => restClaims D.C cm (D.C.noVirt E.wt) bu cl E.st := rfl
  rw [e5]
  rcases phase_match (P.table E bu bus' bus hc4) hfuel hr4 (by rw [hg4]; rfl) hq4 with
    ⟨hx, hy⟩ | ⟨cl, s5, ev', ev, σ₅, hx, hy, hr5, hg5, ⟨hc5, hq5⟩⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  unfold restClaims
  simp only [bindM_eq]
  -- the public input
  rcases phase_match (P.pub E) hfuel hr5 (by rw [hg5]; rfl) hq5 with
    ⟨hx, hy⟩ | ⟨rpi, s6, pub', pub, σ₆, hx, hy, hr6, hg6, ⟨hc6, hq6⟩⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  unfold restSlots
  simp only [bindM_eq]
  -- the Keccak reduction
  rcases phase_match (P.keccak E bu bus' bus cl ev' ev hc4 hc5) hfuel hr6 (by rw [hg6]; rfl) hq6 with
    ⟨hx, hy⟩ | ⟨o, s7, ⟨kOut, kPoint, kSlices⟩, kc, σ₇, hx, hy, hr7, hg7, ⟨hc7, hq7⟩⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  unfold restOpen
  simp only [bindM_eq]
  rw [P.openSplit, X86.Pilot.WitPModel.bind_assoc]
  -- ring switching
  rcases phase_match (P.ring E cm ood oodS bu bus' bus cl ev' ev rpi pub' pub o (kOut, kPoint, kSlices) kc hc3 hc4
      hc5 hc6 hc7) hfuel hr7 (by rw [hg7]; rfl) hq7 with
    ⟨hx, hy⟩ | ⟨a8, s8, ⟨rt, rwt⟩, rs, σ₈, hx, hy, hr8, hg8, ⟨hc8, hq8⟩⟩
  · exact agree_congrL (runM_none hx) (agree_congr (noneI fuel hy _ _ _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (stepI fuel hy _ _ _) ?_)
  dsimp only
  -- the stacked opening
  rcases phase_match (P.opening E cm ood oodS bu bus' bus cl ev' ev rpi pub' pub o (kOut, kPoint, kSlices) kc a8
      (rt, rwt) rs hc3 hc4 hc5 hc6 hc7 hc8) hfuel hr8 (by rw [hg8]; rfl) hq8 with
    ⟨hx, hy⟩ | ⟨u9, s9, a9, b9, σ₉, hx, hy, hr9, -, -⟩
  · exact agree_congrL (runM_none hx) (agree_congr (lastNoneI fuel hy _) (Or.inl ⟨rfl, rfl⟩))
  refine agree_congrL (runM_some hx) (agree_congr (lastI fuel hy _) ?_)
  exact agree_congr (runFromState_ret kf fuel _ _ _) (Or.inr ⟨E.st, s9, σ₉, rfl, rfl, hr9⟩)

/-! ## `ProveObl` -/

/-- What `prove` returns from the run's end. -/
def resV : Option (Res × PS) → Option ProofV
  | some (.ok _, s) => some (proofOf s)
  | _ => none

theorem prove_eq (D : Deps) (G : Guest) (hints : List Strm) (pi : List X86.Model.V) (rate : Nat) :
    X86.Model.LeanVmCore.Prover.prove D G hints pi rate =
      resV (runM (proveM D.C (D.inV G hints) (piPair pi) G.ops.length rate)
        (X86.Pilot.Prove2Model.seed (ivWords G.iv) (piWords pi))) := by
  unfold X86.Model.LeanVmCore.Prover.prove resV
  rfl

theorem runM_panicM {α : Type} [Inhabited α] (s : PS) : runM (X86.Pilot.Prove2Model.panicM (α := α)) s = none :=
  rfl

/-- **Past the checks** the model's program is `Env.rest`. -/
theorem proveM_eq {D : Deps} {G : Guest} (E : Env D G) (hp : IsPow2 (D.C.memLen E.e) ∧ IsPow2 G.ops.length)
    (hmu : ¬30 < D.C.mu E.la) : proveM D.C E.x (piPair E.pi) G.ops.length E.rate = E.rest := by
  have hex : D.C.exec E.x (piPair E.pi) = some E.e := E.ex
  have hmu' : ¬30 < D.C.mu (D.C.layoutOf (Nat.log2 G.ops.length) (Nat.log2 (D.C.memLen E.e))
      (rowCounts (D.C.rowLens E.e))) := hmu
  simp only [proveM, hex, E.unread, hp, E.rateOk, hmu', ne_eq, not_true_eq_false, and_self, ↓reduceIte]
  rfl

/-- `formal/`'s proof over `kf`. -/
theorem guestProof_kf (s : NodeStatement) (t : Execution guestProgram) (rate : Nat) :
    guestProof s t rate = Id.run (LeanVM.Prover.prove (m := Id) kf guestProgram
      (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t rate fuelP) := rfl

/-- `formal/`'s proof without a witness. -/
theorem guestProof_none {s : NodeStatement} {t : Execution guestProgram} {rate : Nat}
    (h : witness? guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t = none) :
    guestProof s t rate = none := by
  rw [guestProof_kf]
  unfold LeanVM.Prover.prove
  rw [h]
  rfl

/-- `formal/`'s proof at an invalid rate. -/
theorem guestProof_rate {s : NodeStatement} {t : Execution guestProgram} {rate : Nat} (hr : ¬(1 ≤ rate ∧ rate ≤ 4)) :
    guestProof s t rate = none := by
  rw [guestProof_kf]
  unfold LeanVM.Prover.prove
  split
  · rfl
  · simp only [hr, ↓reduceIte]
    rfl

/-- **The model's proof and `formal/`'s**, on an execution `formal/` makes: both none, or the transcripts of related
states. -/
theorem prove_agree {D : Deps} {G : Guest} (P : ProvePhases D G) (hints : List Strm) (pi : List X86.Model.V)
    (rate : Nat) (s : NodeStatement) (w : NodeWitness) (t : Execution guestProgram) (hH : Honest hints pi s w)
    (hx : guestExecution guestProgram s w = .ok t) :
    (X86.Model.LeanVmCore.Prover.prove D G hints pi rate = none ∧ guestProof s t rate = none) ∨
      ∃ s9 σ9, X86.Model.LeanVmCore.Prover.prove D G hints pi rate = some (proofOf s9) ∧
        guestProof s t rate = some σ9.proof ∧ Rel s9 σ9 := by
  rw [prove_eq]
  by_cases hr : 1 ≤ rate ∧ rate ≤ 4
  · obtain ⟨e, hex, hun, hp, hpl, hiff⟩ := P.run hints pi rate s w t hH hx hr
    by_cases hmu : 30 < D.C.mu (D.C.layoutOf (Nat.log2 G.ops.length) (Nat.log2 (D.C.memLen e))
        (rowCounts (D.C.rowLens e)))
    · refine Or.inl ⟨?_, guestProof_none (hiff.2 hmu)⟩
      simp only [proveM, hex, hun, hp, hpl, hr, hmu, ne_eq, not_true_eq_false, and_self, ↓reduceIte]
      rfl
    · cases hw : witness? guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t with
      | none => exact absurd (hiff.1 hw) hmu
      | some W =>
        let E : Env D G := ⟨hints, pi, rate, s, w, t, W, e, hH, hx, hw, hr, hex, hun⟩
        have hpE : proveM D.C (D.inV G hints) (piPair pi) G.ops.length rate = E.rest := proveM_eq E ⟨hp, hpl⟩ hmu
        have hA : Agree (runM E.rest E.s0) (guestProof s t rate) := by
          rw [guestProof_kf]
          unfold LeanVM.Prover.prove
          rw [hw]
          simp only [hr, and_self, ↓reduceIte]
          exact agree_run P E rfl
        rw [hpE]
        rcases hA with ⟨h1, h2⟩ | ⟨st, s9, σ9, h1, h2, h3⟩
        · refine Or.inl ⟨?_, h2⟩
          show resV (runM E.rest E.s0) = none
          rw [h1]
          rfl
        · refine Or.inr ⟨s9, σ9, ?_, h2, h3⟩
          show resV (runM E.rest E.s0) = _
          rw [h1]
          rfl
  · refine Or.inl ⟨?_, guestProof_rate hr⟩
    simp only [proveM, hr, not_false_eq_true, ↓reduceIte]
    rfl

/-- **O1**: the Merkle openings, as `ProveObl.openings`. -/
def OpeningsObl (D : Deps) (G : Guest) : Prop :=
  ∀ hints pi rate s w t pv p, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    X86.Model.LeanVmCore.Prover.prove D G hints pi rate = some pv → guestProof s t rate = some p →
    pv.phases.map (·.map X86Bridge.Wire.openingOf) = p.openings

/-- **O3**: the paths' shape, as `ProveObl.shape`. -/
def ShapeObl (D : Deps) (G : Guest) : Prop :=
  ∀ hints pi rate pv, X86.Model.LeanVmCore.Prover.prove D G hints pi rate = some pv →
    (∀ ph ∈ pv.phases, ∀ q ∈ ph, (ph.head?.map fun r => r.sibs.length).getD 0 ≤ q.sibs.length) ∧
      ∀ ph ∈ pv.phases, ∀ q ∈ ph, ∀ s ∈ q.sibs, s.length = 32

/-- **`ProveObl` from the phases** and O1, O3, for any record whose `prove` is the model. -/
theorem proveObl_of {D : Deps} {G : Guest} (hP : Nonempty (ProvePhases D G)) (hO : OpeningsObl D G)
    (hS : ShapeObl D G) {F : Fns} (hF : F.prove = X86.Model.LeanVmCore.Prover.prove D) : ProveObl F G := by
  obtain ⟨P⟩ := hP
  refine ⟨fun hints pi rate s w hH err herr => ?_, fun hints pi rate s w t hH hx => ?_,
    fun hints pi rate s w t pv p hH hx hpv hp => ?_, fun hints pi rate s w t pv p hH hx hpv hp => ?_,
    fun hints pi rate pv hpv => ?_⟩
  · rw [hF, prove_eq]
    by_cases hr : 1 ≤ rate ∧ rate ≤ 4
    · cases hex : D.C.exec (D.inV G hints) (piPair pi) with
      | none =>
        simp only [proveM, hex, hr, not_true_eq_false, and_self, ↓reduceIte]
        rw [runM_panicM]
        rfl
      | some e =>
        have hu := P.exec hints pi s w hH err herr e hex
        simp only [proveM, hex, hr, hu, ne_eq, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte]
        rfl
    · simp only [proveM, hr, not_false_eq_true, ↓reduceIte]
      rfl
  · rw [hF]
    rcases prove_agree P hints pi rate s w t hH hx with ⟨h1, h2⟩ | ⟨s9, σ9, h1, h2, -⟩
    · rw [h1, h2]
      rfl
    · rw [h1, h2]
      rfl
  · rw [hF] at hpv
    rcases prove_agree P hints pi rate s w t hH hx with ⟨h1, -⟩ | ⟨s9, σ9, h1, h2, h3⟩
    · rw [h1] at hpv
      cases hpv
    · rw [h1] at hpv
      rw [h2] at hp
      cases hpv
      cases hp
      show (proofOf s9).stream.map _ = σ9.stream
      rw [h3.1.stream]
      unfold proofOf
      rw [List.map_map]
      rfl
  · rw [hF] at hpv
    exact hO hints pi rate s w t pv p hH hx hpv hp
  · rw [hF] at hpv
    exact hS hints pi rate pv hpv

end X86Bridge.Pin

end
