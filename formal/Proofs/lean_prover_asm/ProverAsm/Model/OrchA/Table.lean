module

public import ProverAsm.Model.OrchA.Bus

/-!
# The table sumcheck's contracts

The orchestration's contracts on `table_sumcheck::prove` (`Stages.tableMoves`, `tableFollows`),
reduced to the table sumcheck's model at the specification's data: `layout_of`'s table heights are
the specification's (`layoutOfA_taus`), `Witness::columns` are the witness's columns, and the bus
proof's point is the verifier's (`busRelA`). The table sumcheck's model is still to come, so its
statements are hypotheses here (`TableMovesSpec`, `TableFollowsSpec`), stated on any bus proof
related to the verifier's result by `busRelA`, so that the model reads only the forms' meaning.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction ProverAsm.Model.Orch
open LeanVM.Prover.Script (FollowsUpTo VReturns)

@[expose] public section

variable {T : Types}

/-- `layout_of`'s table heights are `buildLayout`'s. -/
theorem layoutOfA_taus (blk : Layout.Block → T.Block) {bytecode : List K} {logMemory : Nat}
    {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (h : buildLayout bytecode logMemory rows = some L) :
    (layoutOfA blk L.logBytecode logMemory rows).taus = L.tableLogHeights := by
  obtain ⟨hlen, -⟩ := Layout.buildLayout_some h
  rw [← toList_rowsVec hlen] at h
  exact (Layout.layoutOf_eq h).1

/-- **The table sumcheck's moves** at the specification's heights and columns: on a bus proof
related to the verifier's bus result `a`, the moves of `tableFastAfter` (the table sumcheck's
model proves it). -/
def TableMovesSpec (C : Callees T) (W : LeanVM.Prover.Witness) : Prop :=
  ∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
    (C.tableSumcheck (tableInputs W.layout.tableLogHeights b W.cols.toList tableSpans xi)
        a.point).map (fun _ ↦ ()) = tableFastAfter W.cols W.layout.tableLogHeights a xi

/-- **The table sumcheck follows the verifier's** until it fails, at the specification's heights
and columns, its claims the verifier's evaluations (the table sumcheck's model proves it). -/
def TableFollowsSpec (C : Callees T) (W : LeanVM.Prover.Witness) : Prop :=
  ∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
    FollowsUpTo (fun ev tc ↦ tc = claimsOf ev) (tableVerifier W.layout a xi)
      (C.tableSumcheck (tableInputs W.layout.tableLogHeights b W.cols.toList tableSpans xi)
        a.point)

/-- The witness's table sumcheck inputs are the specification's. -/
private theorem inputs_eq (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    {w : Orch.Witness T} (hw : w = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks)
    (hcols : (C.columns w).toArray = W.cols) :
    w.layout.taus = W.layout.tableLogHeights ∧ C.columns w = W.cols.toList := by
  refine ⟨?_, by rw [← hcols, List.toList_toArray]⟩
  rw [hw, (hbuild _ _ _ _).1, hlayout, hlb, hlm, hrows, ← (Bus.Balance.witness_layout hW).2]
  exact layoutOfA_taus blk (buildLayout_of_witness hW)

/-- **The table sumcheck's contracts** (`Stages.tableMoves`, `tableFollows` at `busRelA`), from
the table sumcheck's statements at the specification's data, under the layout's glue
(`layout_contracts`) and the witness columns' (`hcols`). -/
theorem table_of (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    {w : Orch.Witness T} (hw : w = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks)
    (hcols : (C.columns w).toArray = W.cols) (hmoves : TableMovesSpec C W)
    (hfollows : TableFollowsSpec C W) :
    (∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
      (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point).map
        (fun _ ↦ ()) = tableFastAfter W.cols W.layout.tableLogHeights a xi) ∧
    (∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
      FollowsUpTo (fun ev tc ↦ tc = claimsOf ev) (tableVerifier W.layout a xi)
        (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point)) := by
  obtain ⟨htaus, hc⟩ := inputs_eq C blk hlayout hbuild hW hlb hlm hrows hw hcols
  refine ⟨fun a b ha hab xi ↦ ?_, fun a b ha hab xi ↦ ?_⟩
  · rw [htaus, hc, hab.2.1]; exact hmoves a b ha hab xi
  · rw [htaus, hc, hab.2.1]; exact hfollows a b ha hab xi

end

end ProverAsm.Model.OrchA
