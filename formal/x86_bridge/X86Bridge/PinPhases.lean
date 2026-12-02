module

public import X86Bridge.PinLayoutRun
public import X86Bridge.PinEqSums
public import X86Bridge.PinPub
public import X86Bridge.PinProof
public import X86Bridge.PinMerkleStack

/-!
# The prover's phases: what is proved, what is open

`ProveOpen D` is `ProvePhases D` at the deployed guest (`guestP`) with every proved phase plugged in, so its fields
are only the open obligations, each named by the pin queue's row:

* `exec`, `sizes` (P1): `execute_scalars` refuses where `formal/`'s execution fails; on an execution `formal/` makes
  it runs with `formal/`'s memory size and row counts (`ExecSizes`);
* `stack` (P4, `StackFacts`): `formal/`'s stack is `w.q` zero-padded, and `w.q` is whole blocks of `1..=64` lanes
  (the part of `whir::commit`'s guard `Whir.Guard` the sizes do not give, `guard_of`);
* `bus` (P8), `table` (P9), `keccak` (P11), `ring` (P12), `opening` (P13, P14), with the relations `buR`, `clR`,
  `kR`, `ringR` and the split of `pcs::open` (`RT`, `ringM`, `openRest`, `openSplit`) chosen by those phases;
* `hints` (O1): the model's Merkle hints are `formal/`'s openings on the runs' last states (`HintsRel`);
* `shape` (O3): the paths' shape.

`ProveOpen.phases` plugs in the rest: `run` (P2, `run_of`), `seedIv`/`seedPi`/`annV`/`annRet` (P5: `seedIv_guest`,
`seedPi_of`, `annV_env`, `annRet_env`), `commit` (P6, `commit_match` with P6a/b's `rootOk_at`), `ood` (P7,
`ood_match` with `eqSums_ok` and `mu_env`, `cmR := cmRel`), `pub` (P10, `pub_match`, `piR := piRel`); O1 by
`openings_of`. `proveObl_open`: `ProveObl` of any record whose `prove` is the model.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Prover LeanVM.Guest LeanVM.Guest.Prover
open LeanVM.FvEntry.Phases (PState verifierOpeningClaims scriptOpeningClaims)
open X86.Pilot.NodeAggModel (Fns Guest)
open X86.Pilot.StackOpenModel (Mv PS)
open X86.Pilot.Prove2Model (intoPcs xiBase)
open X86.Model.LeanVmCore.Prover (Deps piPair proofOf)
open X86Bridge.Wit (Honest guestProof ProveObl)

/-- The deployed guest as `prove` reads it. -/
abbrev guestP : Guest := X86.Pilot.FvPModel.guestOfC (X86Bridge.GuestProgram.cvOf X86Bridge.Decode.guestW)

/-- **P4's facts on the stacked witness**: `formal/`'s stack is `w.q` zero-padded, and `w.q` is whole blocks of
`1..=64` lanes of `2^(mu - 6)` words. -/
structure StackFacts {D : Deps} (E : Env D guestP) : Prop where
  pad : E.W.stack = padK (D.C.q E.wt) E.W.layout.stackLog
  lanes : 1 ≤ X86.Model.Pcs.Whir.nLanes (D.C.q E.wt) (D.C.mu E.la) ∧
    X86.Model.Pcs.Whir.nLanes (D.C.q E.wt) (D.C.mu E.la) ≤ 64 ∧
    (D.C.q E.wt).length = X86.Model.Pcs.Whir.nLanes (D.C.q E.wt) (D.C.mu E.la) * 2 ^ (D.C.mu E.la - 6)

/-- **`whir::commit`'s guard** on a node's run: the sizes from the stack's bounds and the rate, the lanes from P4. -/
theorem guard_of {D : Deps} (E : Env D guestP) (hmu : D.C.mu E.la = E.W.layout.stackLog) (hs : StackFacts E) :
    X86.Model.Pcs.Whir.Guard (D.C.q E.wt) (D.C.mu E.la) E.rate := by
  have h16 := witness_stackLog E.wit
  have h30 := annRet_stackLog (annRet_env E)
  unfold Whir.minLogStack at h16
  unfold Whir.maxLogStack at h30
  obtain ⟨r1, r4⟩ := E.rateOk
  refine ⟨by omega, r1, hs.lanes.1, hs.lanes.2.1, hs.lanes.2.2, ?_⟩
  have hp : 2 ^ (D.C.mu E.la - 6 + E.rate) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
  have : 64 * 64 * 2 ^ 28 < 2 ^ 63 := by decide
  omega

/-- **The prover's open obligations** (see the module docstring), at the deployed guest. -/
structure ProveOpen (D : Deps) : Type 1 where
  /-- P1: the executor refuses where `formal/`'s execution fails. -/
  exec : ∀ hints pi s w, Honest hints pi s w → ∀ err, guestExecution guestProgram s w = .error err →
    ∀ e, D.C.exec (D.inV guestP hints) (piPair pi) = some e → D.C.unread e ≠ []
  /-- P1: on an execution `formal/` makes, the executor's sizes are `formal/`'s. -/
  sizes : ExecSizes D guestP
  /-- P4: `formal/`'s stack is the stacked witness's words, zero-padded, whole lane blocks. -/
  stack : ∀ E : Env D guestP, StackFacts E
  /-- The bus proof's relation to the verifier's and the script's results. -/
  buR : Env D guestP → D.C.Bu → BusResult → BusResult → Prop
  /-- The table claims'. -/
  clR : Env D guestP → D.C.Cl → List (List E × List E) → List (List E × List E) → Prop
  /-- The Keccak reduction's openings'. -/
  kR : Env D guestP → X86.Pilot.Prove2Model.Openings → List ColumnClaim × List E × List E →
    List ColumnClaim × List E × List E → Prop
  /-- `stack_open::open`'s state after the ring switch's moves, and its relation to ring switching's results. -/
  RT : Type
  ringR : Env D guestP → RT → E × (List E → E) → RingOut → Prop
  /-- `pcs::open` at the phase boundary: ring switching, then the stacked opening. -/
  ringM : D.C.Cm → D.C.Wt → List X86.Pilot.StackOpenModel.Claim → X86.Pilot.StackOpenModel.RingOpen → Mv RT
  openRest : D.C.Cm → D.C.Wt → List X86.Pilot.StackOpenModel.Claim → X86.Pilot.StackOpenModel.RingOpen → RT →
    Mv Unit
  openSplit : ∀ cm w cls ring, D.C.openM cm w cls ring = (ringM cm w cls ring).bind (openRest cm w cls ring)
  /-- P8: the bus. -/
  bus : ∀ E : Env D guestP,
    Match (fun bu bus' bus nt => buR E bu bus' bus ∧ nt = E.trees0) E.trees0 false (D.C.balance E.x E.wt)
    (verifyBusBalance computedBytecodeValue E.W.layout)
    (Script.alongside (verifyBusBalance computedBytecodeValue E.W.layout) (busFast E.W.layout E.W.cols))
  /-- P9: the table sumcheck, with its grind and `xi`. -/
  table : ∀ (E : Env D guestP) bu bus' bus, buR E bu bus' bus →
    Match (fun cl ev' ev nt => clR E cl ev' ev ∧ nt = E.trees0) E.trees0 false
      ((X86.Pilot.StackOpenModel.Mv.grindE (X86.Pilot.Prove2Model.grindBits (xiBase + 3 - 1))).bind fun _ =>
        X86.Pilot.StackOpenModel.Mv.sampleE.bind fun xi => D.C.table E.wt bu xi)
      (tablePhase E.W.layout bus')
      (Script.alongside (tablePhase E.W.layout bus) (tableFast E.W.cols E.W.layout.tableLogHeights bus))
  /-- P11: the Keccak reduction. -/
  keccak : ∀ (E : Env D guestP) bu bus' bus cl ev' ev, buR E bu bus' bus → clR E cl ev' ev →
    Match (fun o k' kc nt => kR E o k' kc ∧ nt = E.trees0) E.trees0 false (D.C.keccak (D.C.noVirt E.wt) cl)
      (keccakPhase E.W.layout ev')
      (Script.alongside (keccakPhase E.W.layout ev)
        (KeccakGkr.keccakPhaseProve (E.W.layout.tableLogHeights.getD opKeccak 0) E.W.cols ev))
  /-- P12: ring switching, on the claims `finish_claims` and the Keccak reduction give. -/
  ring : ∀ (E : Env D guestP) cm ood oodS bu bus' bus cl ev' ev rpi pub' pub o k' kc,
    cmRel (oodDeps D.C) E cm ood oodS →
    buR E bu bus' bus → clR E cl ev' ev → piRel E rpi pub' pub → kR E o k' kc →
    Match (fun a rv rs nt => ringR E a rv rs ∧ nt = E.trees0) E.trees0 false
      (ringM cm (D.C.noVirt E.wt)
        (D.C.slots (D.C.noVirt E.wt) bu cl rpi ++ (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).1)
        (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).2)
      (ringSwitch k'.2.1 k'.2.2) (ringFast kc.2.1 kc.2.2)
  /-- P13, P14: the stacked opening. -/
  opening : ∀ (E : Env D guestP) cm ood oodS bu bus' bus cl ev' ev rpi pub' pub o k' kc a rv rs,
    cmRel (oodDeps D.C) E cm ood oodS →
    buR E bu bus' bus → clR E cl ev' ev → piRel E rpi pub' pub → kR E o k' kc → ringR E a rv rs →
    Match (fun _ _ _ _ => True) E.trees0 false
      (openRest cm (D.C.noVirt E.wt)
        (D.C.slots (D.C.noVirt E.wt) bu cl rpi ++ (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).1)
        (intoPcs o (D.C.qOff (D.C.noVirt E.wt))).2 a)
      (verifyStackedOpening E.W.layout.stackLog E.rate
        (verifierOpeningClaims E.W.layout bus' ev' pub' k'.1 ood rv))
      (openingFast E.W.layout.stackLog E.rate E.W.stack
        (scriptOpeningClaims E.W.layout bus ev pub kc oodS rs))
  /-- O1: on the runs `prove_agree` relates, the model's Merkle hints are `formal/`'s openings. -/
  hints : ∀ hints pi rate s w t s9 σ9, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    X86.Model.LeanVmCore.Prover.prove D guestP hints pi rate = some (proofOf s9) →
    guestProof s t rate = some σ9.proof → Rel s9 σ9 → HintsRel s9 σ9
  /-- O3: the paths' shape. -/
  shape : ShapeObl D guestP

/-- **The phases**, the proved ones plugged in. -/
def ProveOpen.phases {D : Deps} (O : ProveOpen D) : ProvePhases D guestP where
  cmR := cmRel (oodDeps D.C)
  buR := O.buR
  clR := O.clR
  piR := piRel
  kR := O.kR
  RT := O.RT
  ringR := O.ringR
  ringM := O.ringM
  openRest := O.openRest
  openSplit := O.openSplit
  exec := O.exec
  run := run_of O.sizes ops_guest
  seedIv := seedIv_guest
  seedPi := seedPi_of
  annV := annV_env O.sizes
  annRet := annRet_env
  commit E := commit_match D.C.root E (annRet_stackLog (annRet_env E))
    (rootOk_at (mu_env O.sizes ops_guest E) (O.stack E).pad (guard_of E (mu_env O.sizes ops_guest E) (O.stack E)))
  ood E := ood_match (oodDeps D.C) eqSums_ok E
    ⟨mu_env O.sizes ops_guest E, (O.stack E).pad, annRet_stackLog (annRet_env E)⟩
  bus := O.bus
  table := O.table
  pub := pub_match
  keccak := O.keccak
  ring := O.ring
  opening := O.opening

/-- **`ProveObl` from the open obligations**, for any record whose `prove` is the model. -/
theorem proveObl_open {D : Deps} (hO : Nonempty (ProveOpen D)) {F : Fns}
    (hF : F.prove = X86.Model.LeanVmCore.Prover.prove D) : ProveObl F guestP := by
  obtain ⟨O⟩ := hO
  exact proveObl_of ⟨O.phases⟩ (openings_of O.phases O.hints) O.shape hF

end X86Bridge.Pin

end
