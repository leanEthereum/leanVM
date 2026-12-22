module

public import ProverAsm.Model.End.Combined
public import ProverAsm.Model.Shim.Main
public import ProverAsm.Model.Bus.Balance.Bytecode

/-!
# The end theorem on the shim's program

`ProverAsm.Model.End.modelProve_eq_specProve_all` is stated for an abstract program type. Here the
program is the shim's (`Shim.Program`, what `start` returns), the stacked bytecode is the program's
(`Program::stacked`, as `K` words) and `logBytecode` is `log2_strict(program.prog.len())`. The two
facts of `RunA` that these fix, `logBytecode` and `bytecode`, follow from `start`'s
(`Shim.start_inputAt`: `stackBytecode_map`, `log2Strict_eq`) and the layout of the witness
(`Bus.Balance.witness_layout`): `RunARest` is `RunA` without them.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch ProverAsm.Model.OrchA

@[expose] public section

variable {Trace Block : Type}

/-- The shim's program as the orchestration's: its stacked bytecode, as `K` words. -/
def shimStacked (p : ProverAsm.Model.Shim.Program) : Array K :=
  p.stacked.map ProverAsm.Model.Shim.kOf

/-- `RunA` without `logBytecode` and `bytecode`, which the shim's `start` gives. -/
structure RunARest {T : Types} (C : Callees T) (leaves : Leaves) (threads : Nat)
    (prog : LeanIsaProgram) (t : LeanVM.Semantics.Execution prog) (W : LeanVM.Prover.Witness)
    (exec : Orch.Execution T) (w : Orch.Witness T) (ρ : Nat) : Prop where
  logMem : C.logMemLen exec.mem = t.logMemorySize
  rows : C.rowCounts exec.trace = W.rows
  cols : (C.columns w).toArray = W.cols
  stack : StackCut w.q W.stack W.layout.stackLog
  ladder : ∃ config, Whir.ladder W.layout.stackLog ρ = some config
  aligned : LayoutAligned W.layout
  leaves : LeavesSpec leaves W.layout W.cols
  busFollows : BusFollowsSpec W
  deg : BusFormsDeg2 W
  tableFollows : TableFollowsSpec W
  project : ∀ point descs B, Whir.StackOpen.BasisOf w.q W.layout.stackLog W.layout point descs B →
    Whir.StackOpen.ProjectSpec B.terms threads w.q

/-- **`RunA` from the shim's `start` and the witness's layout**: the program `p` that `start`
returns for the input whose statement program is `prog` (`Shim.start_inputAt`) has the bytecode's
`K` words and log-size, and the witness `W` of `prog` has the layout's bytecode and log-size. -/
theorem RunARest.toRunA {T : Types} {C : Callees T} {leaves : Leaves} {threads : Nat}
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} {exec : Orch.Execution T} {w : Orch.Witness T} {ρ : Nat}
    {stacked : T.Program → Array K} {program : T.Program}
    (hW : witness? prog input t = some W)
    (hlog : C.logBytecode program = prog.logSize)
    (hstack : stacked program = (bytecodeWords prog).toArray)
    (r : RunARest C leaves threads prog t W exec w ρ) :
    RunA C stacked leaves threads prog t W program exec w ρ :=
  ⟨hlog, r.logMem, r.rows, r.cols, r.stack,
    by rw [hstack, (ProverAsm.Model.Bus.Balance.witness_layout hW).1], r.ladder, r.aligned,
    r.leaves, r.busFollows, r.deg, r.tableFollows, r.project⟩

/-- **The end theorem on the shim's program**: `modelProve_eq_specProve_all` with the program the
shim's, the stacked bytecode `Program::stacked` and `logBytecode` `log2_strict(prog.len())`. The
program `program` is the one `start` returns (`Shim.start_inputAt`: `hstack`, `hlog`). -/
theorem modelProve_eq_specProve_shim
    (C₀ : Callees (ModelTypes ProverAsm.Model.Shim.Program Trace Block))
    (hlogB : ∀ p, C₀.logBytecode p = ProverAsm.Model.Shim.log2Strict p.decoded.prog.length)
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {blk : Layout.Block → Block} {toBal : Block → Bus.Balance.Block}
    {leaves : Leaves} {mle : Array K → List E → E}
    {threads nLanes : Nat} {chunkOf : Nat → Nat}
    (hM : ModelsA (withKeccakModels C₀ committed len freshW freshR) blk toBal shimStacked leaves
      mle threads nLanes chunkOf)
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup)
    {program : ProverAsm.Model.Shim.Program}
    (hstack : shimStacked program = (bytecodeWords prog).toArray)
    (hlogP : ProverAsm.Model.Shim.log2Strict program.decoded.prog.length = prog.logSize)
    (hex : ExecutesAs C₀ program hints (input.word0, input.word1)
      (Execute.executeOnce G plan hints (input.word0, input.word1)))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    {exec : Orch.Execution (ModelTypes ProverAsm.Model.Shim.Program Trace Block)}
    (hrun : (C₀.executeWith program hints (input.word0, input.word1)).1 = .ok exec)
    (hfit : LayoutFits (withKeccakModels C₀ committed len freshW freshR) program exec)
    (hR : RunARest (withKeccakModels C₀ committed len freshW freshR) leaves threads prog t W exec
      (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        (input.word0, input.word1) exec) ρ)
    {steps : Nat}
    (hB : KeccakBuildA (withKeccakModels C₀ committed len freshW freshR)
      (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        (input.word0, input.word1) exec)
      (C₀.executeWith program hints (input.word0, input.word1)).2 W steps)
    (hcount : KeccakStepsCount G plan hints (input.word0, input.word1) t)
    (hagree : OpCountsAgree t) :
    let C := withKeccakModels C₀ committed len freshW freshR
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s :=
  modelProve_eq_specProve_all C₀ hM F hlog hC hP hstr hmf hw hex he hW hρ hrun hfit
    (hR.toRunA hW (by exact (hlogB program).trans hlogP) hstack) hB hcount hagree

end

end ProverAsm.Model.End
