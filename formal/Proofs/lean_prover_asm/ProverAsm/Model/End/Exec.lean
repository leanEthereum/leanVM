module

public import ProverAsm.Model.End.Prove
public import ProverAsm.Model.ExecOrch.Segments

/-!
# The prover model on the statement's execution

`modelProve_eq_specProve_exec`: `modelProve_eq_specProve` with the executor's model in place of
`ExecutorEnds`. On a valid input (the hypotheses of `Execute.executeOnce_spec`), with
`execute_with` the run with segments (`ExecOrch.SegExecutesAs`, `cpu/segments.rs`), when
`Exec.execute` gives the execution `t`, the run `exec` that `execute_with` returns has no
unconstrained read (`executorEnds_of`, from `ExecOrch.segExecutesAs_ok`).

The executor's open work is the merge's claim (`Segments.DispatchSoundRel`, `hD`; owner:
ExecModel); the other hypotheses are `modelProve_eq_specProve`'s.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch

@[expose] public section

variable {Program Trace Block KeccakWitness : Type}

/-- **The executor ends**: on a valid input whose `execute_with` is the run with segments, under the
merge's claim, when `Exec.execute` gives an execution, the run `execute_with` returns read no cell
before writing it. -/
theorem executorEnds_of (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {segThreads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := G) plan) segThreads)
    (hex : SegExecutesAs C G plan segThreads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {exec : Orch.Execution (ExecTypes Program Trace Block KeccakWitness)}
    (hrun : (C.executeWith program hints (input.word0, input.word1)).1 = .ok exec) :
    ExecutorEnds C program hints (input.word0, input.word1) exec := by
  obtain ⟨x, tr, htr, hreads, -⟩ := segExecutesAs_ok C hlog hC hP hstr hmf hw hD hex he
  rw [htr] at hrun
  cases hrun
  exact ⟨by rw [htr], by simp [toOrch, hreads]⟩

/-- **`execute_with` returns a run** on a valid input whose `Exec.execute` gives an execution. -/
theorem executeWith_ok (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {segThreads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := G) plan) segThreads)
    (hex : SegExecutesAs C G plan segThreads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t) :
    ∃ exec, (C.executeWith program hints (input.word0, input.word1)).1 = .ok exec := by
  obtain ⟨x, tr, htr, -⟩ := segExecutesAs_ok C hlog hC hP hstr hmf hw hD hex he
  exact ⟨_, by rw [htr]⟩

/-- **The prover model computes the specification's prover on the statement's execution.** As
`modelProve_eq_specProve`, with the executor's model for `ExecutorEnds`: on a valid input whose
`execute_with` is the run with segments (`SegExecutesAs`), under the merge's claim (`hD`), when
`Exec.execute` gives the
execution `t` with the witness `W`, `exec` the run `execute_with` returns (one exists,
`executeWith_ok`). -/
theorem modelProve_eq_specProve_exec (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {segThreads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := G) plan) segThreads)
    (hex : SegExecutesAs C G plan segThreads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {exec : Orch.Execution (ExecTypes Program Trace Block KeccakWitness)}
    (hrun : (C.executeWith program hints (input.word0, input.word1)).1 = .ok exec)
    (hfit : LayoutFits C program exec) {busRel : BusResult → BusProof → Prop}
    (hA : LaneAStages C (C.logBytecode program) program
      (witnessOfRun C program hints (input.word0, input.word1) exec) W ρ busRel)
    {steps : Nat} {inputs : Array KeccakState}
    (hK : KeccakWitnessEnds (witnessOfRun C program hints (input.word0, input.word1) exec) W steps
      inputs)
    {fresh : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (hKC : KeccakCallees C steps (W.cols.getD qkeccak #[]) fresh) :
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s :=
  modelProve_eq_specProve C F hW hρ
    (executorEnds_of C hlog hC hP hstr hmf hw hD hex he hrun) hfit hA hK hKC

end

end ProverAsm.Model.End
