module

public import ProverAsm.Model.ExecOrch.Prove
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Execute.Arms

/-!
# `cpu::prove` with `execute_with` running parallel segments

`ExecutesAs` (`Prove.lean`) asks `execute_with` to be `execute_once`'s serial run. With segments
(`cpu/segments.rs`), `execute_with` is `execute_as` with segments (`Segments.ExecuteAsSeg`), which
is not the serial run: its memory's pages may differ (the merge reserves in its own order), and
where the statement fails its error need not be the serial run's. What it does compute is
`Exec.execute`, in the sense `executeOnce_spec` gives for the serial run
(`Segments.executeAsSeg_eq`), under the merge's claim (`DispatchSoundRel`).

* `SegExecutesAs`: the callee `execute_with` returns what `execute_as` with segments returns, and
  the lanes that run's `KECCAK` steps read.
* `prove_spec_of`: `prove_spec`'s conclusion from any run that computes `Exec.execute` in
  `executeOnce_spec`'s sense and that `execute_with` returns.
* `prove_spec_seg`, `prove_spec_ok_seg`: `prove_spec` and `prove_spec_ok` with `SegExecutesAs` and
  `DispatchSoundRel` in place of `ExecutesAs`.
-/

namespace ProverAsm.Model.ExecOrch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile ProverAsm.Model.Orch

@[expose] public section

variable {Program Trace Block KeccakWitness : Type}
variable (C : Callees (ExecTypes Program Trace Block KeccakWitness))

/-- **The callee `execute_with` is `execute_as` with segments** (`execute.rs:800`, `segments =
true`) on `threads` threads: its error, or its execution with some trace and the lanes its
`KECCAK` steps read. -/
def SegExecutesAs (T : Type) [Execute.GPowTable T] [Segments.SharedGPowTable T]
    (plan : Execute.Plan) (threads : Nat) (program : Program)
    (hints : List (String × List (List E))) (input : E × E) : Prop :=
  ∃ res, Segments.ExecuteAsSeg T plan (Segments.segMachine plan) threads hints input res ∧
    ExecutesAs C program hints input res

/-- **`prove_spec`'s conclusion from any run `r` that `execute_with` returns and that computes
`Exec.execute`** as `executeOnce_spec` states for the serial run. -/
theorem prove_spec_of {prog : LeanIsaProgram} {pi : PublicInput} {adv : Exec.Advice}
    {witness : List (String × List (List E))} {program : Program}
    {r : Except Execute.ExecError Execute.Execution}
    (hex : ExecutesAs C program witness (pi.word0, pi.word1) r)
    (hspec : Execute.Outcome (fun x e ↦ x.unconstrainedReads = #[] ∧ x.cycles = e.stepCount ∧
        x.mem.len = 2 ^ e.logMemorySize ∧
          ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (fun x ↦ x.unconstrainedReads ≠ #[]) r (Exec.execute prog pi adv))
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    match Exec.execute prog pi adv with
    | .ok e => ∃ x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness), ∃ blocks,
        Carries x e ∧ Orch.prove C program witness (pi.word0, pi.word1) ρ =
          Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ
    | .error _ =>
      (∃ err, Orch.prove C program witness (pi.word0, pi.word1) ρ = .error (.execution err)) ∨
      (∃ cells, cells ≠ [] ∧
        Orch.prove C program witness (pi.word0, pi.word1) ρ =
          .error (.unconstrainedReads cells)) := by
  cases hS : Exec.execute prog pi adv with
  | ok e =>
    rw [hS] at hspec
    obtain ⟨x, rfl, hreads, hcyc, hlen, hword⟩ := hspec
    obtain ⟨tr, htr⟩ := hex
    refine ⟨toOrch x tr, blocksOf x, ⟨by simp [toOrch, hreads], hcyc, hlen, hword⟩, ?_⟩
    rw [prove_eq_of C hρ htr]
  | error f =>
    rw [hS] at hspec
    cases r with
    | error err =>
      refine .inl ⟨err, ?_⟩
      rw [prove_eq_of C hρ (p := C.executeWith program witness (pi.word0, pi.word1)) rfl]
      dsimp only [ExecutesAs] at hex
      rw [hex]
    | ok x =>
      have hb := hspec x rfl
      obtain ⟨tr, htr⟩ := hex
      refine .inr ⟨x.unconstrainedReads.toList, by simpa using hb, ?_⟩
      rw [prove_eq_of C hρ htr]
      have hne : (toOrch (Trace := Trace) (Block := Block) (KeccakWitness := KeccakWitness)
          (Program := Program) x tr).unconstrainedReads.isEmpty = false := by
        simpa [toOrch] using hb
      simp only [Orch.proveExecution, hne, Bool.not_false, ↓reduceIte]
      rfl

variable {T : Type} [Execute.GPowTable T] [Execute.LawfulGPowTable T]
  [Segments.SharedGPowTable T]

/-- **`cpu::prove` on the statement's execution, with segments.** As `prove_spec`, with
`execute_with` the run with segments (`SegExecutesAs`) under the merge's claim (`hD`):

* when `Exec.execute` gives the execution `e`, `cpu::prove` is `prove_execution` on an execution
  that carries `e` (`Carries`), with the lanes of the run's `KECCAK` steps;
* when `Exec.execute` fails, `cpu::prove` fails with the executor's error, or with the
  unconstrained reads, a non-empty list. -/
theorem prove_spec_seg {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := T) plan) threads)
    {program : Program}
    (hex : SegExecutesAs C T plan threads program witness (pi.word0, pi.word1))
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    match Exec.execute prog pi adv with
    | .ok e => ∃ x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness), ∃ blocks,
        Carries x e ∧ Orch.prove C program witness (pi.word0, pi.word1) ρ =
          Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ
    | .error _ =>
      (∃ err, Orch.prove C program witness (pi.word0, pi.word1) ρ = .error (.execution err)) ∨
      (∃ cells, cells ≠ [] ∧
        Orch.prove C program witness (pi.word0, pi.word1) ρ =
          .error (.unconstrainedReads cells)) := by
  obtain ⟨res, hres, hex⟩ := hex
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hspec := Segments.executeAsSeg_eq Execute.gInj (Execute.arms T) hC hP hstr hmf
    (by rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [hs]; exact Nat.two_pow_pos _) (Execute.givenTwice_eq_false hw) hD hres
  exact prove_spec_of C hex hspec hρ

/-- **`cpu::prove` on the statement's execution, through `prove_execution`, with segments.** As
`prove_spec_ok`, with `execute_with` the run with segments under the merge's claim. -/
theorem prove_spec_ok_seg {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := T) plan) threads)
    {program : Program}
    (hex : SegExecutesAs C T plan threads program witness (pi.word0, pi.word1))
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {e : LeanVM.Semantics.Execution prog}
    (he : Exec.execute prog pi adv = .ok e) :
    ∃ x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness), ∃ blocks, Carries x e ∧
      let layout := C.layoutOf (C.logBytecode program) (C.logMemLen x.mem) (C.rowCounts x.trace)
      ((Whir.maxLogStack < layout.shape.mu ∧
          Orch.prove C program witness (pi.word0, pi.word1) ρ =
            .error (.witnessOutOfRange layout.shape.mu)) ∨
        (layout.shape.mu ≤ Whir.maxLogStack ∧
          let w := C.build program x layout blocks
          Orch.prove C program witness (pi.word0, pi.word1) ρ =
            .ok (proveScript C (C.logBytecode program) program w (pi.word0, pi.word1) ρ,
              ⟨x.cycles, w.layout.rows, C.committedSize w, x.memUsed⟩))) := by
  have h := prove_spec_seg C hlog hC hP hstr hmf hw hD hex hρ
  rw [he] at h
  obtain ⟨x, blocks, hx, hp⟩ := h
  refine ⟨x, blocks, hx, ?_⟩
  dsimp only
  rw [hp]
  by_cases hmu : Whir.maxLogStack < (C.layoutOf (C.logBytecode program) (C.logMemLen x.mem)
      (C.rowCounts x.trace)).shape.mu
  · refine .inl ⟨hmu, ?_⟩
    simp only [Orch.proveExecution, hx.1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hmu]
  · exact .inr ⟨Nat.le_of_not_lt hmu, proveExecution_of_fits C hx.1 (Nat.le_of_not_lt hmu)⟩

end

end ProverAsm.Model.ExecOrch
