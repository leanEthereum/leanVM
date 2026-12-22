module

public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Execute.Ops
public import ProverAsm.Model.Execute.OpKeccak
public import ProverAsm.Model.Execute.GInj

/-!
# The instruction arms, assembled

`arms`: every instruction arm of the model against the statement's (`Ops.lean` for `XOR`, `MUL`,
`SET`, `DEREF` and `JUMP`, `OpKeccak.lean` for `KECCAK`) and the frame facts of the model's hints
and instructions, as `Arms`. With `gInj`, `executeOnce_spec` is `executeOnce_eq'` without
hypotheses on the model.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- The instruction arms and the model's frame facts. -/
theorem arms (T : Type) [GPowTable T] [LawfulGPowTable T] : Arms T where
  op {names C plan ks m r s op op'} hsz hsize hpc hop hs := by
    by_cases hk : ∃ mo tail b8 cap out x flags, op = .keccak mo tail b8 cap out x flags
    · obtain ⟨mo, tail, b8, cap, out, x, flags, rfl⟩ := hk
      exact runOp_keccak (memFacts T) hs hop
    · push Not at hk
      exact (runOp_sim gInj (memFacts T) hsz hsize hpc hop hk hs).mono (fun _ h ↦ h)
        fun _ _ h ↦ h.1
  opFrame {plan ks m r op m' r' ks'} h := by
    by_cases hk : ∃ mo tail b8 cap out x flags, op = .keccak mo tail b8 cap out x flags
    · obtain ⟨mo, tail, b8, cap, out, x, flags, rfl⟩ := hk
      exact runOp_keccak_reads h
    · push Not at hk
      exact runOp_frame hk h
  hintFrame h := runHint_frame h

/-- **`execute_once` computes `Exec.execute`**: on a program of fewer than `2^30` instructions
whose witness streams have distinct names, from a plan of its tabulated program. When
`Exec.execute` halts, the model's `execute_once` halts with no unwritten read, the same step count
and the same memory image; when it fails, the model fails or records an unwritten read. -/
theorem executeOnce_spec {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) :
    Outcome (fun x e ↦ x.unconstrainedReads = #[] ∧ x.cycles = e.stepCount ∧
        x.mem.len = 2 ^ e.logMemorySize ∧ ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (fun x ↦ x.unconstrainedReads ≠ #[])
      (executeOnce T plan witness (pi.word0, pi.word1)) (Exec.execute prog pi adv) :=
  executeOnce_eq' gInj (arms T) hlog hC hP hstr hmf hw

end

end ProverAsm.Model.Execute
