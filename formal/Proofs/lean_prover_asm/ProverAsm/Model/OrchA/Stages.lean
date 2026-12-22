module

public import ProverAsm.Model.OrchA.Table
public import ProverAsm.Model.OrchA.Open
public import ProverAsm.Model.End.Prove

/-!
# Lane A's stages, from lane A's models

`laneAStages_of`: the end theorem's `LaneAStages` (`ProverAsm.Model.End`) at lane A's relation
`busRelA`, from the field groups' theorems (`layout_contracts`, `commit_of`, `busMoves_of`,
`busFollows_of`, `table_of`, `openBatch_of`). `verifierShapes_of`: the end theorem's
`VerifierShapes`, of every witness (`busShape_of`, `tableShape_of`).

`ModelsA` gathers that the orchestration's callees are lane A's models; `RunA` the facts of the
run and of the models still open, each a named statement of its owner.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch ProverAsm.Model.End

@[expose] public section

variable {T : Types}

/-- **The orchestration's callees are lane A's models**: `layout_of` (`layoutOfA`), `cpu::build`
keeping its layout, `prove_balance` (`proveBalanceA`), `table_sumcheck::prove`
(`tableSumcheckA`), `whir::commit` (`whirCommitA`), `ood_sample` (`oodSampleA`) and
`open_batch_mixed_whir_stacked` (`openBatchA`), with the Rust's block type through `blk` and
`toBal`, the program's stacked bytecode `stacked`, `build_leaves`' meaning `leaves`,
`mle_eval_par`'s `mle`, and the opening's threads, lanes and chunks. -/
structure ModelsA (C : Callees T) (blk : Layout.Block → T.Block)
    (toBal : T.Block → Bus.Balance.Block) (stacked : T.Program → Array K) (leaves : Leaves)
    (mle : Array K → List E → E) (threads nLanes : Nat) (chunkOf : Nat → Nat) : Prop where
  blocks : ∀ b, toBal (blk b) = blockBal b
  layout : C.layoutOf = layoutOfA blk
  build : BuildKeepsLayout C
  balance : C.proveBalance = proveBalanceA toBal stacked leaves
  table : C.tableSumcheck = tableSumcheckA
  commit : C.whirCommit = whirCommitA
  ood : C.oodSample = oodSampleA mle
  mle : MleSpec mle
  open_ : C.openBatch = openBatchA threads nLanes chunkOf

/-- **The run's facts and the open models' statements** for the witness `w` built from the run
`exec` of `program` against the specification's witness `W` of `t`, at the rate `ρ`: the
executor's sizes (`logBytecode`, `logMem`, `rows`); the witness build's columns and stack
(`cols`, `stack`); the program's stacked bytecode; the WHIR ladder of the stack; the layout's
alignment; and the statements of the models still open (the bus leaves, the bus's and the table
sumcheck's following of the verifier, the verifier's forms' degree, `Terms::project`). -/
structure RunA (C : Callees T) (stacked : T.Program → Array K) (leaves : Leaves)
    (threads : Nat) (prog : LeanIsaProgram) (t : LeanVM.Semantics.Execution prog)
    (W : LeanVM.Prover.Witness) (program : T.Program) (exec : Orch.Execution T) (w : Orch.Witness T)
    (ρ : Nat) : Prop where
  logBytecode : C.logBytecode program = prog.logSize
  logMem : C.logMemLen exec.mem = t.logMemorySize
  rows : C.rowCounts exec.trace = W.rows
  cols : (C.columns w).toArray = W.cols
  stack : StackCut w.q W.stack W.layout.stackLog
  bytecode : stacked program = W.layout.bytecode.toArray
  ladder : ∃ config, Whir.ladder W.layout.stackLog ρ = some config
  aligned : LayoutAligned W.layout
  leaves : LeavesSpec leaves W.layout W.cols
  busFollows : BusFollowsSpec W
  deg : BusFormsDeg2 W
  tableFollows : TableFollowsSpec W
  project : ∀ point descs B, Whir.StackOpen.BasisOf w.q W.layout.stackLog W.layout point descs B →
    Whir.StackOpen.ProjectSpec B.terms threads w.q

/-- **Lane A's stages** (`LaneAStages` at `busRelA`) of the witness `prove_execution` builds, from
lane A's models (`ModelsA`), the run's facts and the open models' statements (`RunA`), the stack's
bound (`LayoutFits`) and a rate of at most `4`. -/
theorem laneAStages_of (C : Callees T) {blk : Layout.Block → T.Block}
    {toBal : T.Block → Bus.Balance.Block} {stacked : T.Program → Array K} {leaves : Leaves}
    {mle : Array K → List E → E} {threads nLanes : Nat} {chunkOf : Nat → Nat}
    (hM : ModelsA C blk toBal stacked leaves mle threads nLanes chunkOf)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {hints : T.Hints} {publicInput : E × E} {exec : Orch.Execution T} {ρ : Nat} (hρ : ρ ≤ 4)
    (hfit : LayoutFits C program exec)
    (hR : RunA C stacked leaves threads prog t W program exec
      (witnessOfRun C program hints publicInput exec) ρ) :
    LaneAStages C (C.logBytecode program) program (witnessOfRun C program hints publicInput exec) W
      ρ busRelA := by
  have hw : witnessOfRun C program hints publicInput exec = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace))
      (C.executeWith program hints publicInput).2 := rfl
  obtain ⟨hlogMem, hrows, hpl, hmu⟩ := layout_contracts C blk hM.layout hM.build hW
    (blocks := (C.executeWith program hints publicInput).2) hR.logBytecode hR.logMem hR.rows
  have hμ : W.layout.stackLog ≤ Whir.maxLogStack := by
    rw [← hmu, (hM.build _ _ _ _).1]
    exact hfit
  obtain ⟨hcommit, hood⟩ := commit_of C hM.commit hM.ood hM.mle hW hR.stack hμ hρ
  have hbus := busMoves_of C blk toBal hM.blocks stacked leaves hM.layout hM.build hM.balance hW
    hR.logBytecode hR.logMem hR.rows hw hR.cols hR.bytecode hR.leaves
  obtain ⟨htm, htf⟩ := table_of C blk hM.layout hM.build hM.table hW hR.logBytecode hR.logMem
    hR.rows hw hR.cols hR.deg hR.tableFollows
  exact
    { logMem := hlogMem
      rows := hrows
      placements := hpl
      mu := hmu
      whirCommit := hcommit
      oodSample := hood
      busMoves := hbus.2
      busFollows := busFollows_of C blk toBal hM.blocks stacked leaves hM.layout hM.build hM.balance hW
        hR.logBytecode hR.logMem hR.rows hw hR.cols hR.bytecode hR.leaves hR.busFollows
      busClaims := busClaims_busRelA
      tableMoves := htm
      tableFollows := htf
      openBatch := openBatch_of C threads nLanes chunkOf hM.open_ hW hR.stack hR.aligned hR.ladder
        hR.project }

/-- **The verifier's phases' shapes** (`VerifierShapes`) of every witness. -/
theorem verifierShapes_of {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : VerifierShapes W :=
  ⟨busShape_of hW, tableShape_of hW⟩

end

end ProverAsm.Model.OrchA
