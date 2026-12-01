/-
  Rv64mc.Proof.WalkW.Model

  `Model.walkRust` cut at `walk`'s calls (index 42), for its functional proof: the run from `Transcript::new`'s
  transcript (`t0`) as a chain of continuations, one per cut of `WalkT/Cuts.lean`, each the rest of the run in the
  binary's order with the values already computed as arguments. `walkRust` is the first (`walk_eq`), by unfolding
  `walkBodyRust` and its steps and reassociating the binds. The joins of the functional proof (`Defs`) say that the
  rest of the run from the transcript at hand succeeds exactly where the whole run does (`Rest`); `run_bind_some`
  and `run_bind_none` step it across a call.

  The continuations, in program order (the cut each one starts at in brackets): `kAnn` (`I23`, `next_scalars(8)`),
  `kChk` (the announced words' checks), `kBuild` (`I73`, `build_layout`), `kLay` (`I85`, `stack_log`'s check, the root
  and `read_ood`), `kBus` (`I129`, `verify_bus_balance`), `kTab` (`I138`, the grind, `xi`, `powers`), `kDot` (`I252`,
  `dot`), `kTS` (`table_sumcheck`), `kPub` (`I285`, the column claims and the public input's claims), `kKec` (the
  `KECCAK` table's row), `kVK` (`I524`, `verify_keccak`), `kRing` (`I541`, `ring_switch`, `committed(QKECCAK)`),
  `kOpen` (`I661` to `I691`, `verify_stacked_opening` on the stack claims), `kFin` (`I702`, `finish`).

  ## Main definitions

  * `t0`, `kAnn`, `kChk`, `kBuild`, `kLay`, `kBus`, `kTab`, `kDot`, `kTS`, `kPub`, `kKec`, `kVK`, `kRing`, `kOpen`,
    `kFin`, `outClaims`, `stackClaims`, `summary`

  ## Main results

  * `walk_eq`, `verifyExecution_isSome`, `run_bind_some`, `run_bind_none`
-/

import Rv64mc.Model.Walk

namespace Rv64mc.Proof.WalkW

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Model

/-- The transcript `verify_execution` starts `walk` from: `Transcript::new(proof, bytecode.fiat_shamir_iv,
    public_input, true)`. -/
def t0 (bc : BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : TState :=
  ⟨pf, SpongeRust.new bc.fiatShamirIv pi, 0, 0, true, []⟩

/-- `walk`'s `Summary`. -/
def summary (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (bus : BusResultRust)
    (ks ke : ℕ) : SummaryRust :=
  ⟨layout.logMemory, rows, rate.toNat, bus.bytecodePoint, (ks, ke)⟩

/-- The outputs' claim on column `QKECCAK` (`4`). -/
def outClaims (openings : KeccakOpenings) : List ColumnClaim :=
  openings.outputs.toList.map fun pw ↦ (⟨4, pw.1, pw.2⟩ : ColumnClaim)

/-- The stack claims `verify_stacked_opening` opens: the placed ring claim, each column claim on the stack, the
    out-of-domain claim. -/
def stackClaims (layout : LayoutRust) (q : PlacementRust) (rw : RingWeightRust) (rt : E) (claims : List ColumnClaim)
    (oodPoint : List E) (oodValue : E) : List (StackWeightRust × E) :=
  (.placedRing q rw, rt) :: claims.filterMap (onStackRust layout) ++ [(.eq oodPoint, oodValue)]

/-- `I702`: `finish`, then the summary. -/
def kFin (s : SummaryRust) : TM SummaryRust := do
  TM.finish
  Pure.pure s

/-- `I661` to `I691`: `verify_stacked_opening`. -/
def kOpen (root : List (BitVec 8)) (stackLog logInvRate : ℕ) (cs : List (StackWeightRust × E))
    (s : SummaryRust) : TM SummaryRust := do
  verifyStackedOpeningRust root stackLog logInvRate cs
  kFin s

/-- `I541`: `ring_switch` on the Keccak inputs, the `QKECCAK` placement. -/
def kRing (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (root : List (BitVec 8))
    (oodPoint : List E) (oodValue : E) (bus : BusResultRust) (claims : List ColumnClaim) (openings : KeccakOpenings)
    (ks ke : ℕ) : TM SummaryRust := do
  let (ringTarget, ringWeight) ← ringSwitchRust openings.inputs.1 openings.inputs.2
  let qkeccak ← TM.ofOption (layout.committed 4)
  kOpen root layout.stackLog rate.toNat
    (stackClaims layout qkeccak ringWeight ringTarget (claims ++ outClaims openings) oodPoint oodValue)
    (summary layout rows rate bus ks ke)

/-- `I524`: from the `KECCAK` row `pv`, the stream's position, its output lanes, `verify_keccak`, the position. -/
def kVK (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (root : List (BitVec 8))
    (oodPoint : List E) (oodValue : E) (bus : BusResultRust) (claims : List ColumnClaim) (pv : List E × List E) :
    TM SummaryRust := do
  let ks ← TM.streamPosition
  let output ← TM.ofOption
    (if keccakOutRust + stateLanesRust ≤ pv.2.length then
      some ((pv.2.drop keccakOutRust).take stateLanesRust) else none)
  let openings ← verifyKeccakRust layout.keccak pv.1 output
  let ke ← TM.streamPosition
  kRing layout rows rate root oodPoint oodValue bus claims openings ks ke

/-- The `KECCAK` table's evaluations. -/
def kKec (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (root : List (BitVec 8))
    (oodPoint : List E) (oodValue : E) (bus : BusResultRust) (claims : List ColumnClaim)
    (evaluations : List (List E × List E)) : TM SummaryRust := do
  let pv ← TM.ofOption evaluations[opKeccakRust]?
  kVK layout rows rate root oodPoint oodValue bus claims pv

/-- `I285`: the tables' claims, the public input's claims. -/
def kPub (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64)
    (root : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (bus : BusResultRust)
    (evaluations : List (List E × List E)) : TM SummaryRust := do
  let publicClaims ← publicInputRust layout pi
  kKec layout rows rate root oodPoint oodValue bus (bus.claims ++ tableClaimsRust evaluations ++ publicClaims)
    evaluations

/-- `table_sumcheck` at the target. -/
def kTS (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64)
    (root : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (bus : BusResultRust) (xiPowers : List E)
    (target : E) : TM SummaryRust := do
  let nConstraints := (layout.tables.map TableRust.nConstraints).sum
  let evaluations ← tableSumcheckRust layout.tables layout.tableLogHeights bus.forms
    (xiPowers.take nConstraints) (xiPowers.drop nConstraints) bus.point target
  kPub pi layout rows rate root oodPoint oodValue bus evaluations

/-- `I252`: the target, `dot` of the forms' powers and the totals. -/
def kDot (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64)
    (root : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (bus : BusResultRust) (xiPowers : List E) :
    TM SummaryRust := do
  let nConstraints := (layout.tables.map TableRust.nConstraints).sum
  let target ← TM.ofOption (dotRust (xiPowers.drop nConstraints) bus.totals)
  kTS pi layout rows rate root oodPoint oodValue bus xiPowers target

/-- `I138`: the grind, `xi` and its powers. -/
def kTab (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64)
    (root : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (bus : BusResultRust) : TM SummaryRust := do
  let nConstraints := (layout.tables.map TableRust.nConstraints).sum
  let nPowers := nConstraints + 3
  TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 nPowers - 1#128))
  let xi ← TM.sample
  kDot pi layout rows rate root oodPoint oodValue bus ((powersM (limbs xi) nPowers).map ofLimbsW)

/-- `I129`: `verify_bus_balance`. -/
def kBus (bc : BytecodeRust) (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64))
    (rate : BitVec 64) (root : List (BitVec 8)) (oodPoint : List E) (oodValue : E) : TM SummaryRust := do
  let bus ← verifyBusBalanceRust layout bc
  kTab pi layout rows rate root oodPoint oodValue bus

/-- `I85`: `stack_log`'s check, the stack's root, `read_ood`. -/
def kLay (bc : BytecodeRust) (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64))
    (rate : BitVec 64) : TM SummaryRust := do
  TM.require (16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30)
  let root ← TM.commit (stackShape layout.stackLog rate.toNat).1 (stackShape layout.stackLog rate.toNat).2
  let (oodPoint, oodValue) ← readOodRust layout.stackLog 15
  kBus bc pi layout rows rate root oodPoint oodValue

/-- `I73`: `build_layout`. -/
def kBuild (bc : BytecodeRust) (pi : List (BitVec 8)) (lm : BitVec 64) (rows : List (BitVec 64))
    (rate : BitVec 64) : TM SummaryRust := do
  let layout ← TM.ofOption (buildLayoutRust bc.len lm rows)
  kLay bc pi layout rows rate

/-- The announced words' checks: every one in `K`, the rate from `1` to `4`. -/
def kChk (bc : BytecodeRust) (pi : List (BitVec 8)) (announced : List E) : TM SummaryRust := do
  TM.require (announced.all fun value ↦ (limbs value).2 = 0#64)
  let logInverseRate := (limbs (announced.getD (1 + 6) 0)).1
  TM.require (1#64 ≤ logInverseRate ∧ logInverseRate ≤ 4#64)
  kBuild bc pi (limbs (announced.getD 0 0)).1 (((announced.drop 1).take 6).map fun value ↦ (limbs value).1)
    logInverseRate

/-- `I23`: the announced words. -/
def kAnn (bc : BytecodeRust) (pi : List (BitVec 8)) : TM SummaryRust := do
  let announced ← TM.nextScalars (2 + 6)
  kChk bc pi announced

/-- **`walkRust` is the chain of continuations.** -/
theorem walk_eq (bc : BytecodeRust) (pi : List (BitVec 8)) : walkRust bc pi = kAnn bc pi := by
  simp only [walkRust, walkBodyRust, announcedRust, tablePhaseRust, keccakPhaseRust, kAnn, kChk, kBuild, kLay,
    kBus, kTab, kDot, kTS, kPub, kKec, kVK, kRing, kOpen, kFin, stackClaims, outClaims, summary, bind_assoc,
    pure_bind]

/-- **`verify_execution` succeeds exactly where the chain does from `t0`.** -/
theorem verifyExecution_isSome (bc : BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    (verifyExecutionRust bc pi pf).isSome = ((kAnn bc pi).run (t0 bc pi pf)).isSome := by
  rw [verifyExecutionRust, ← walk_eq, Option.isSome_map]
  rfl

theorem run_bind_some {α β : Type} {x : TM α} {f : α → TM β} {t t' : TState} {a : α}
    (h : x.run t = some (a, t')) : (x >>= f).run t = (f a).run t' := by
  rw [StateT.run_bind, h]
  rfl

theorem run_bind_none {α β : Type} {x : TM α} {f : α → TM β} {t : TState} (h : x.run t = none) :
    (x >>= f).run t = none := by
  rw [StateT.run_bind, h]
  rfl

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.walk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.walk_eq
