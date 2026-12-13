/-
  Zkvm.Piop.Wire

  leanVM's bus phase and table phase as the generic wire M3: leanVM's vocabulary and data as a
  `Snark.M3.Generic.Wire`, and the equalities of programs with the verifier's.
-/

module

public import Snark.M3.Generic.Wire
public import Zkvm.Verifier.Claims
public import Zkvm.Verifier.Gkr
public import Zkvm.EndToEnd.Sound.Moves

/-!
# leanVM's wire is the generic wire M3

`leanVmWire ev hev : Snark.M3.Generic.Wire Layout` is leanVM's data in the generic wire's
record, every field leanVM's own definition: the vocabulary (`leanVmVocab`: `Form`, `Placement`,
`BusBlock`, `busLayout`, `Table`, `ColumnClaim`, a table's column claim on its global column), the
slot bits `busBits`, the tables `tables`, each side's blocks and the tables' log-heights read off
the layout, the boundary hook (`leanVmHook`: the memory and final-counter reads and their claims,
the bytecode's share and its sumcheck, the fixed polynomial's check `ev`, and the framework
fingerprints of `fingerprints`), and no public phase: leanVM reads the public input with the Keccak
phase, in its derived columns' reduction (`pubKeccak`, `Zkvm/Piop/Reductions.lean`), whose first
challenges share the public challenge's round.

* `verifyBusBalance_eq`: the bus phase is the generic `wire`, its result read as a `BusResult`;
* `tablePhaseClaims_eq`: the table phase on the claim list is the generic `tablePhase`;
* `m3FrontProg_eq`: the M3 front is the generic core's program (`coreProg`).

The equalities are by unfolding, the GKR walk by `verifyGkrGrandProducts_eq`; no trusted
definition changes.
-/

namespace LeanVM.Protocol.Verifier

open Common

open LeanVM.Parameters LeanVM.Protocol.Compile Iop Snark.Piop Common.Grinding Common.Parameters
open Snark.M3.Generic (Vocab Wire BusOut wire gkrRoots busResult)

@[expose] public section

/-- **leanVM's vocabulary**: its forms, placements, bus blocks, bus layouts, tables and column
claims, a table's column claim on its global column. -/
abbrev leanVmVocab : Vocab where
  Form := Form
  zero := {}
  const := Form.const
  addScaled := Form.addScaled
  evaluate := Form.evaluate
  Placement := Placement
  eqAbove := Placement.eqAbove
  Block := BusBlock
  logRows := BusBlock.logRows
  rows := BusBlock.rows
  coordinates := BusBlock.coordinates
  owner := BusBlock.owner
  busLayout fr bs := let l := busLayout fr bs; ⟨l.depth, l.framework, l.tables⟩
  Table := Table
  width := Table.width
  nConstraints := Table.nConstraints
  constraints := Table.constraints
  padding := Table.padding
  Claim := ColumnClaim
  colClaim table column point value := ⟨globalColumnBases.getD table.opcode 0 + column, point, value⟩

/-- **leanVM's boundary hook's return** on what it read: the memory and final-counter claims at
the point's low coordinates, the bytecode's point and the value claimed there, and the push and
pull sides' framework fingerprints (state, memory, bytecode) with the bytecode's share. -/
def leanVmHookRet (layout : Layout) (weights point memory : List E)
    (memoryFinal bytecodeFinal share : E) (bytecodePoint : List E) (value : E) :
    List ColumnClaim × (List E × E) × List E × List E :=
  let memoryLow := point.take layout.logMemory
  let bytecodeLow := point.take layout.logBytecode
  let claims : List ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [memory0, memory1] memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩, ⟨bytecodeFinalCounters, bytecodeLow,
      bytecodeFinal⟩]
  let fp := fingerprints weights memory memoryLow bytecodeLow share
  let pcFinal := gpow (2 ^ layout.logBytecode - 1)
  (claims, (bytecodePoint, value), fp (gpow 0) 1 1, fp pcFinal memoryFinal bytecodeFinal)

/-- **leanVM's boundary hook**: the memory cell's two limbs and the two final counters at the
point's low coordinates, the bytecode's share and its sumcheck, the fixed polynomial's check `ev`,
and the return `leanVmHookRet`. -/
def leanVmHook (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (weights point : List E) :
    VerifierProgram (List ColumnClaim × (List E × E) × List E × List E) := do
  let memory ← VerifierProgram.readScalars 2
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let (share, bytecodePoint, value) ← bytecodeShare weights (point.take layout.logBytecode)
  ev layout.bytecode bytecodePoint value
  return leanVmHookRet layout weights point memory memoryFinal bytecodeFinal share bytecodePoint
    value

/-- leanVM's hook, its share's triple read by projections. -/
theorem leanVmHook_eq (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (weights point : List E) :
    leanVmHook ev layout weights point =
      (VerifierProgram.readScalars 2).bind fun memory ↦
      VerifierProgram.readScalar.bind fun memoryFinal ↦
      VerifierProgram.readScalar.bind fun bytecodeFinal ↦
      ((bytecodeShare weights (point.take layout.logBytecode)).bind fun r ↦
        (ev layout.bytecode r.2.1 r.2.2).bind fun _ ↦ VerifierProgram.ret r).bind fun r ↦
      VerifierProgram.ret
        (leanVmHookRet layout weights point memory memoryFinal bytecodeFinal r.1 r.2.1 r.2.2) := by
  unfold leanVmHook
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  rfl

theorem scalarOnly_leanVmHook {ev : List K → List E → E → VerifierProgram Unit}
    (hev : ∀ w p v, ScalarOnly (ev w p v)) (layout : Layout) (weights point : List E) :
    ScalarOnly (leanVmHook ev layout weights point) := by
  unfold leanVmHook bytecodeShare
  simp only [VerifierProgram.bind_eq]
  exact (ScalarLe.readScalars (B := grindingBits 2) _).scalarOnly.bind fun _ ↦
    (ScalarOnly.read fun x ↦ .ret x).bind fun _ ↦ (ScalarOnly.read fun x ↦ .ret x).bind fun _ ↦
      (((ScalarOnly.read fun x ↦ .ret x).bind fun _ ↦
        (ScalarLe.sumcheck (B := grindingBits 2) le_rfl _ _).scalarOnly.bind fun _ ↦
          (ScalarOnly.read fun x ↦ .ret x).bind fun _ ↦
            (ScalarLe.require (B := 0) _).scalarOnly.bind fun _ ↦ .ret _).bind fun _ ↦
        (hev _ _ _).bind fun _ ↦ .ret _)

/-- **leanVM's wire**: its vocabulary, slot bits, tables, blocks, log-heights and boundary hook,
and no public phase. -/
abbrev leanVmWire (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, ScalarOnly (ev w p v)) : Wire Layout where
  V := leanVmVocab
  slotBits := busBits
  tables := tables
  defaultTable := (default : Table)
  Extra := List E × E
  frameworkLogRows layout := [0, layout.logMemory, layout.logBytecode]
  push := Layout.push
  pull := Layout.pull
  count := Layout.count
  tableLogHeights := Layout.tableLogHeights
  hook := leanVmHook ev
  hook_scalarOnly := scalarOnly_leanVmHook hev
  pub _ := .ret []
  pub_scalarOnly _ := .ret _

/-- The generic bus's result as leanVM's. -/
def toBusResult {ev : List K → List E → E → VerifierProgram Unit}
    {hev : ∀ w p v, ScalarOnly (ev w p v)} (r : BusOut (leanVmWire ev hev)) :
    BusResult :=
  ⟨r.claims, r.extra.1, r.extra.2, r.point, r.forms, r.totals⟩

variable (ev : List K → List E → E → VerifierProgram Unit) (hev : ∀ w p v, ScalarOnly (ev w p v))

/-- **The bus phase is the generic wire's**, its result read as leanVM's. -/
theorem verifyBusBalance_eq (layout : Layout) :
    verifyBusBalanceEv ev layout =
      (wire (leanVmWire ev hev) layout).bind fun r ↦ .ret (toBusResult r) := by
  unfold verifyBusBalanceEv verifyBusBalance wire gkrRoots busResult
  simp only [verifyGkrGrandProducts_eq]
  dsimp only [leanVmWire]
  simp only [leanVmHook, leanVmHookRet, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  rfl

/-- The table loop on the claim list is the generic loop. -/
theorem tableTermsClaims_eq (cP fP point : List E) :
    ∀ rows cursor final claims,
      tableTermsClaims cP fP point rows cursor final claims =
        Snark.M3.Generic.tableTermsClaims leanVmVocab cP fP point rows cursor final claims
  | [], _, _, _ => rfl
  | (t, h, fs, w) :: rest, cursor, final, claims => by
    simp only [tableTermsClaims, Snark.M3.Generic.tableTermsClaims]
    exact congrArg _ (funext fun _ ↦ tableTermsClaims_eq cP fP point rest _ _ _)

/-- **The table phase on the claim list is the generic table phase.** -/
theorem tablePhaseClaims_eq (layout : Layout) (r : BusOut (leanVmWire ev hev)) :
    tablePhaseClaims layout (toBusResult r) =
      Snark.M3.Generic.tablePhase (leanVmWire ev hev) layout r := by
  unfold tablePhaseClaims Snark.M3.Generic.tablePhase tableSumcheckClaims
    Snark.M3.Generic.tableSumcheckClaims
  simp only [tableTermsClaims_eq]
  rfl

/-- **The bus and the table phase are the generic wire's.** -/
theorem busTable_eq (layout : Layout) :
    (verifyBusBalanceEv ev layout).bind (tablePhaseClaims layout) =
      (wire (leanVmWire ev hev) layout).bind
        (Snark.M3.Generic.tablePhase (leanVmWire ev hev) layout) := by
  rw [verifyBusBalance_eq ev hev, VerifierProgram.bind_assoc]
  simp only [VerifierProgram.ret_bind, tablePhaseClaims_eq]

/-- **The generic core at leanVM's wire is the bus and the table phase**, the wire having no
public phase. -/
theorem core_prog_eq (layout : Layout) (x : Unit) :
    (Snark.M3.Generic.core (leanVmWire ev hev) layout).prog x =
      (wire (leanVmWire ev hev) layout).bind
        (Snark.M3.Generic.tablePhase (leanVmWire ev hev) layout) := by
  show (((wire (leanVmWire ev hev) layout).bind
      (Snark.M3.Generic.tablePhase (leanVmWire ev hev) layout)).bind fun cl ↦
        VerifierProgram.ret (cl ++ [])) = _
  simp only [List.append_nil, VerifierProgram.bind_ret]

/-- **The generic core returning the hook's extra at leanVM's wire** is the bus and the table
phase, the wire having no public phase. -/
theorem coreExtra_prog_eq (layout : Layout) (x : Unit) :
    (Snark.M3.Generic.coreExtra (leanVmWire ev hev) layout).prog x =
      (wire (leanVmWire ev hev) layout).bind fun bus ↦
        (Snark.M3.Generic.tablePhase (leanVmWire ev hev) layout bus).bind fun cl ↦
          VerifierProgram.ret (cl, bus.extra) := by
  show ((wire (leanVmWire ev hev) layout).bind fun bus ↦
      (Snark.M3.Generic.tablePhase (leanVmWire ev hev) layout bus).bind fun cl ↦
        VerifierProgram.ret (cl ++ [], bus.extra)) = _
  simp only [List.append_nil]

end

end LeanVM.Protocol.Verifier
