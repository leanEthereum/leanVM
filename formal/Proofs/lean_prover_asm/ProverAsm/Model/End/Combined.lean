module

public import ProverAsm.Model.End.Count
public import ProverAsm.Model.OrchA.Stages

/-!
# The prover model's end theorem, lanes A and B together

`modelProve_eq_specProve_all`: `modelProve_eq_specProve_models` with `LaneAStages` given by lane
A's models (`OrchA.laneAStages_of`, at the bus relation `busRelA`). Its hypotheses are the open
work of both lanes, each a named statement whose docstring names its owner.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch ProverAsm.Model.OrchA

@[expose] public section

variable {Program Trace Block : Type}

/-- **The prover model computes the specification's prover**, with the executor's, the Keccak
GKR's and lane A's models. On a valid input whose `execute_with` is `execute_once`'s serial run
(`ExecutesAs`), when `Exec.execute` gives the execution `t` with the witness `W`, at a rate in
`1..=4`, with the orchestration's callees lane A's models (`ModelsA`) and the Keccak GKR's
(`withKeccakModels`): `cpu::prove`'s model returns a transcript, and `LeanVM.Prover.prove` is that
transcript run from the sponge's seed, given the open work: the stack's bound (`LayoutFits`),
the run's facts and lane A's open models (`RunA`), `cpu::build`'s Keccak data (`KeccakBuildA`),
the executor's lanes (`KeccakStepsCount`), the replay's counts (`OpCountsAgree`) and the
words-level layer prover (`LayerCalleeEnds`). -/
theorem modelProve_eq_specProve_all (C₀ : Callees (ModelTypes Program Trace Block))
    {layer : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim}
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {blk : Layout.Block → Block} {toBal : Block → Bus.Balance.Block}
    {stacked : Program → Array K} {leaves : Leaves} {mle : Array K → List E → E}
    {threads nLanes : Nat} {chunkOf : Nat → Nat}
    (hM : ModelsA (withKeccakModels C₀ layer committed len freshW freshR) blk toBal stacked leaves
      mle threads nLanes chunkOf)
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    (hex : ExecutesAs C₀ program hints (input.word0, input.word1)
      (Execute.executeOnce G plan hints (input.word0, input.word1)))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {exec : Orch.Execution (ModelTypes Program Trace Block)}
    (hrun : (C₀.executeWith program hints (input.word0, input.word1)).1 = .ok exec)
    (hfit : LayoutFits (withKeccakModels C₀ layer committed len freshW freshR) program exec)
    (hR : RunA (withKeccakModels C₀ layer committed len freshW freshR) stacked leaves threads prog
      t W program exec
      (witnessOfRun (withKeccakModels C₀ layer committed len freshW freshR) program hints
        (input.word0, input.word1) exec) ρ)
    {steps : Nat}
    (hB : KeccakBuildA (withKeccakModels C₀ layer committed len freshW freshR)
      (witnessOfRun (withKeccakModels C₀ layer committed len freshW freshR) program hints
        (input.word0, input.word1) exec)
      (C₀.executeWith program hints (input.word0, input.word1)).2 W steps)
    (hcount : KeccakStepsCount G plan hints (input.word0, input.word1) t)
    (hagree : OpCountsAgree t)
    (hL : LayerCalleeEnds layer steps (W.cols.getD qkeccak #[]) freshR) :
    let C := withKeccakModels C₀ layer committed len freshW freshR
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s := by
  have hspec := Execute.executeOnce_spec (T := G) (pi := input) hlog hC hP hstr hmf hw
  rw [he] at hspec
  obtain ⟨x, hx, -⟩ := hspec
  exact modelProve_eq_specProve_models C₀ F hlog hC hP hstr hmf hw hex he hW hρ hrun hfit
    (laneAStages_of _ hM hW hρ.2 hfit hR)
    (keccakBuildEnds_of hB (lanes_length_of C₀ hx hex hW hcount hagree)) hL

end

end ProverAsm.Model.End
