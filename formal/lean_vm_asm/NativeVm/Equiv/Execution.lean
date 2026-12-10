module

public import NativeVm.Equiv.Layout
public import NativeVm.Equiv.Stack
public import NativeVm.Equiv.Bus
public import NativeVm.Equiv.Tables
public import NativeVm.Equiv.TablesPure
public import NativeVm.Equiv.PublicInput
public import NativeVm.Equiv.KeccakGkr
public import NativeVm.Equiv.RingSwitch
public import NativeVm.Equiv.Whir
public import NativeVm.Equiv.Claims
public import NativeVm.Equiv.Program
public import NativeVm.Model.Verify
public import Mathlib.Data.List.Forall2

/-!
# The walk

`Sim.verifyExecution`: the model's walk on the prepared program simulates
`verifyExecution computedBytecodeValue` on the bytecode, the phases' simulations composed in order
(`Sim.bind`), the column claims carried through `ColumnClaimW.toSpec`, and the stacked opening's
claims related one by one (the ring-switched claim, every column claim with a placement, the
out-of-domain claim). Step 8 is the prepared program's evaluation (`Sim.computedBytecodeValue`),
at a point of the bytecode's log-length, which the layout and the bus fix.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

attribute [local irreducible] keccakF1600

/-- The claims with a placement, on the stack, are the statement's. -/
theorem forall₂_filterMap_onStack (layout : LayoutW) (bytecode : List K) :
    ∀ l : List ColumnClaimW,
    List.Forall₂ StackClaimW.Rel (l.filterMap (·.onStack layout))
      ((l.map ColumnClaimW.toSpec).filterMap (·.onStack (layout.toSpec bytecode)))
  | [] => .nil
  | c :: l => by
    have ih := forall₂_filterMap_onStack layout bytecode l
    have h := c.onStack_toSpec layout bytecode
    simp only [List.map_cons, List.filterMap_cons]
    revert h
    generalize c.onStack layout = x
    generalize c.toSpec.onStack (layout.toSpec bytecode) = y
    rintro (h | _)
    · exact .cons h ih
    · exact ih

/-- **Step 8**: the prepared program's evaluation at the bus's bytecode point is the statement's
check of the bytecode's multilinear extension there. -/
theorem Sim.computedBytecodeValue (bc : List UInt64) (bus : BusResultW)
    (hlen : bc.length = 2 ^ bus.bytecodePoint.size) (hpt : bus.bytecodePoint.size < 64) :
    Sim (do
        let value ← Model.liftOpt ((Program.mk (prepare bc).toArray).evaluate bus.bytecodePoint)
        Model.require (value == bus.bytecodeValue))
      (Verifier.computedBytecodeValue (bc.map K.ofLane) bus.toSpec.bytecodePoint
        bus.toSpec.bytecodeValue)
      fun _ _ ↦ True := by
  obtain ⟨v, hv, hvv⟩ := Prepared.evaluate_prepare bc bus.bytecodePoint hlen hpt
  rw [hv]
  simp only [Model.liftOpt, pure_bind]
  refine Sim.require ?_
  rw [EW.beq_iff_toE, hvv, List.map_map]
  rfl

/-- **The walk**: the model's `verifyExecution` on the prepared program simulates the
statement's on the bytecode, with the deployed bytecode check. -/
theorem Sim.verifyExecution (bc : List UInt64) (hbc : bc.length < 2 ^ 64)
    (publicInput : Vector UInt64 4) :
    Sim (Model.verifyExecution (Program.mk (prepare bc).toArray) publicInput)
      (Verifier.verifyExecution Verifier.computedBytecodeValue (bc.map K.ofLane) publicInput)
      fun _ _ ↦ True := by
  unfold Model.verifyExecution Verifier.verifyExecution
  rw [Prepared.len_prepare bc hbc, ← List.length_map (f := K.ofLane)]
  refine Sim.bind (Sim.readAnnouncedSizes (bc.map K.ofLane))
    fun ⟨layout, rate⟩ ⟨layout', rate'⟩ h ↦ ?_
  obtain ⟨rfl, rfl, hlanes, hlog, hlb⟩ := h
  refine Sim.bind (Sim.commitStack layout.stackLog layout.stackLanes rate hlanes) fun _ _ _ ↦ ?_
  refine Sim.bind (Sim.readOod layout.stackLog) fun ood ood' hood ↦ ?_
  refine Sim.bind (Sim.verifyBusBalance layout (bc.map K.ofLane)) fun bus bus' hbus ↦ ?_
  obtain ⟨rfl, hbp⟩ := hbus
  refine Sim.bind (Sim.tablePhase layout (bc.map K.ofLane) bus) fun ev ev' hev ↦ ?_
  refine Sim.bind (Sim.publicInputPhase layout (bc.map K.ofLane) publicInput)
    fun pc pc' hpc ↦ ?_
  refine Sim.bind (Keccak.sim_keccakPhase layout (bc.map K.ofLane) ev ev' hev)
    fun ⟨outs, kp, ks⟩ ⟨outs', kp', ks'⟩ hk ↦ ?_
  obtain ⟨ho, hkp, hks⟩ := hk
  refine Sim.bind (Sim.ringSwitch hkp hks) fun ⟨t, rp, co⟩ ⟨t', w'⟩ hrs ↦ ?_
  refine Sim.bind (Sim.verifyStackedOpening layout.stackLog rate ?_) fun _ _ _ ↦ ?_
  · have hclaims : (bus.claims ++ tableColumnClaims ev ++ pc ++ outs).toList.map
        ColumnClaimW.toSpec =
        bus.toSpec.claims ++ Verifier.tableColumnClaims ev' ++ pc' ++ outs' := by
      simp only [Array.toList_append, List.map_append, tableColumnClaims_toSpec, hev, hpc, ho,
        BusResultW.toSpec]
    have hfm := forall₂_filterMap_onStack layout (bc.map K.ofLane)
      (bus.claims ++ tableColumnClaims ev ++ pc ++ outs).toList
    rw [hclaims, ← Array.toList_filterMap] at hfm
    have hl : (#[Model.ringSwitchClaim layout t rp co] ++
        Array.filterMap (fun x ↦ x.onStack layout)
          (bus.claims ++ tableColumnClaims ev ++ pc ++ outs) ++ #[ood]).toList =
        Model.ringSwitchClaim layout t rp co ::
          ((Array.filterMap (fun x ↦ x.onStack layout)
            (bus.claims ++ tableColumnClaims ev ++ pc ++ outs)).toList ++ [ood]) := by
      simp only [Array.toList_append, List.cons_append, List.nil_append]
    rw [hl]
    dsimp only
    have hr := ringSwitchClaim_rel layout (bc.map K.ofLane) hrs
    dsimp only at hr
    exact .cons hr (List.rel_append hfm (.cons hood .nil))
  have hlen : bc.length = 2 ^ bus.bytecodePoint.size := by
    rw [hbp, ← List.length_map (f := K.ofLane), ← hlog]
  have h4 : Verifier.busBits = 4 := rfl
  exact Sim.computedBytecodeValue bc bus hlen (by dsimp only at hlb; rw [hbp]; omega)

end NativeVm.Equiv
