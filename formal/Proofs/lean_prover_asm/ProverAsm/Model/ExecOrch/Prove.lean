module

public import ProverAsm.Model.Execute.ErrSim
public import ProverAsm.Model.Orch.End

/-!
# `cpu::prove` runs `prove_execution` on the statement's execution

The orchestration's model (`ProverAsm.Model.Orch.prove`) takes the executor abstractly: its
`Callees.executeWith` returns an `Orch.Execution` and the lanes the `KECCAK` steps read. The
executor's model (`ProverAsm.Model.Execute.executeOnce`) is `execute_once`'s serial path, which
`executeOnce_spec` relates to the statement's `Exec.execute`. This module joins the two.

* `ExecTypes`: the orchestration's types with the executor's memory (`Execute.Memory`), its error
  (`Execute.ExecError`) and its witness streams (`cpu::prove`'s `&[(String, Vec<Vec<F192>>)]`).
* `toOrch`: the executor model's result as the orchestration's `Execution`, field for field
  (`execute.rs:44`): the memory, the cycles, the cells used, the unconstrained reads; the trace,
  which the executor model does not build, is given.
* `ExecutesAs`: the callee `execute_with` returns what `execute_once`'s serial run returns, and
  the lanes that run's `KECCAK` steps read. This is the boundary the executor's model does not
  cross: `execute_with` may run the program as parallel segments (`cpu/segments.rs`), whose
  result is the serial run's (`ProverAsm.Model.Segments`, not yet joined), and it builds the
  trace's rows, which the executor model does not.
* `prove_spec`: at a rate in `1..=4`, on a valid input (the hypotheses of `executeOnce_spec`),
  `cpu::prove` either runs `prove_execution` on an execution with the statement's step count and
  memory image and no unconstrained read, when `Exec.execute` gives one; or, when `Exec.execute`
  fails, returns `ProveError::Execution` or `ProveError::UnconstrainedReads` of a non-empty list.
  `prove_spec_ok` follows `prove_execution` on to the transcript or `WitnessOutOfRange`.

Which fault the Rust reports when `Exec.execute` fails is not related to the statement's: the
executor's equivalence (`Sim`) relates the two runs' successes only.
-/

namespace ProverAsm.Model.ExecOrch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile ProverAsm.Model.Orch

@[expose] public section

/-! ## The types -/

/-- The orchestration's types with the executor model's memory, error and witness streams; the
program, the trace, a bus block and the Keccak witness stay abstract. -/
abbrev ExecTypes (Program Trace Block KeccakWitness : Type) : Types where
  Program := Program
  Hints := List (String × List (List E))
  ExecError := Execute.ExecError
  Memory := Execute.Memory
  Trace := Trace
  Block := Block
  KeccakWitness := KeccakWitness

variable {Program Trace Block KeccakWitness : Type}

/-- The executor model's run as the orchestration's `Execution`, with the trace `tr`. -/
def toOrch (x : Execute.Execution) (tr : Trace) : Orch.Execution (ExecTypes Program Trace Block KeccakWitness) :=
  ⟨x.mem, x.cycles, x.memUsed, x.unconstrainedReads.toList, tr⟩

/-- The lanes the run's `KECCAK` steps read, as `keccak::Blocks`. -/
def blocksOf (x : Execute.Execution) : Blocks := ⟨x.keccakSteps.toList⟩

/-- **The callee `execute_with` is `execute_once`'s serial run** `r`: its error, or its execution
with some trace and the lanes its `KECCAK` steps read. -/
def ExecutesAs (C : Callees (ExecTypes Program Trace Block KeccakWitness)) (program : Program) (hints : List (String × List (List E)))
    (input : E × E) (r : Except Execute.ExecError Execute.Execution) : Prop :=
  match r with
  | .ok x => ∃ tr, C.executeWith program hints input = (.ok (toOrch x tr), blocksOf x)
  | .error e => (C.executeWith program hints input).1 = .error e

/-- The orchestration's execution carries the statement's execution `e`: no unconstrained read,
the same step count, a memory of `2^logMemorySize` cells holding `e`'s words. -/
def Carries {prog : LeanIsaProgram} (x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness)) (e : LeanVM.Semantics.Execution prog) :
    Prop :=
  x.unconstrainedReads = [] ∧ x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
    ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i

/-! ## `cpu::prove` -/

variable (C : Callees (ExecTypes Program Trace Block KeccakWitness))

/-- `cpu::prove` at a rate in `1..=4`, past the callee `execute_with`. -/
theorem prove_eq_of {program : Program} {witness : List (String × List (List E))} {input : E × E}
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {p}
    (hex : C.executeWith program witness input = p) :
    Orch.prove C program witness input ρ = match p.1 with
      | .error e => .error (.execution e)
      | .ok exec => Orch.proveExecution C program exec p.2 input ρ := by
  simp only [Orch.prove, hρ, and_self, not_true_eq_false, ↓reduceIte, hex]
  obtain ⟨r, b⟩ := p
  cases r <;> rfl

/-- **`cpu::prove` on the statement's execution.** At a rate in `1..=4`, on a program of fewer
than `2^30` instructions with streams of distinct names, from a plan of its tabulated program
(`PlanRel`, `StreamRel`, the `main` frame), with `execute_with` the serial run (`ExecutesAs`):

* when `Exec.execute` gives the execution `e`, `cpu::prove` is `prove_execution` on an execution
  that carries `e` (`Carries`), with the lanes of the run's `KECCAK` steps;
* when `Exec.execute` fails, `cpu::prove` fails with the executor's error, or with the
  unconstrained reads, a non-empty list. -/
theorem prove_spec {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup)
    {program : Program}
    (hex : ExecutesAs C program witness (pi.word0, pi.word1)
      (Execute.executeOnce G plan witness (pi.word0, pi.word1)))
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    match Exec.execute prog pi adv with
    | .ok e => ∃ x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness), ∃ blocks, Carries x e ∧
        Orch.prove C program witness (pi.word0, pi.word1) ρ =
          Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ
    | .error _ =>
      (∃ err, Orch.prove C program witness (pi.word0, pi.word1) ρ = .error (.execution err)) ∨
      (∃ cells, cells ≠ [] ∧
        Orch.prove C program witness (pi.word0, pi.word1) ρ = .error (.unconstrainedReads cells)) := by
  have hspec := Execute.executeOnce_spec (T := G) (pi := pi) hlog hC hP hstr hmf hw
  revert hspec hex
  generalize Execute.executeOnce G plan witness (pi.word0, pi.word1) = r
  intro hex hspec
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

/-- **`cpu::prove` on the statement's execution, through `prove_execution`.** As `prove_spec`, when
`Exec.execute` gives `e`: `cpu::prove` refuses the stack as out of range, or returns the transcript
of `prove_execution` (`proveScript`) on the witness built from an execution carrying `e`, with
its statistics. -/
theorem prove_spec_ok {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup)
    {program : Program}
    (hex : ExecutesAs C program witness (pi.word0, pi.word1)
      (Execute.executeOnce G plan witness (pi.word0, pi.word1)))
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {e : LeanVM.Semantics.Execution prog}
    (he : Exec.execute prog pi adv = .ok e) :
    ∃ x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness), ∃ blocks, Carries x e ∧
      let layout := C.layoutOf (C.logBytecode program) (C.logMemLen x.mem) (C.rowCounts x.trace)
      ((Whir.maxLogStack < layout.shape.mu ∧
          Orch.prove C program witness (pi.word0, pi.word1) ρ = .error (.witnessOutOfRange layout.shape.mu)) ∨
        (layout.shape.mu ≤ Whir.maxLogStack ∧
          let w := C.build program x layout blocks
          Orch.prove C program witness (pi.word0, pi.word1) ρ =
            .ok (proveScript C (C.logBytecode program) program w (pi.word0, pi.word1) ρ,
              ⟨x.cycles, w.layout.rows, C.committedSize w, x.memUsed⟩))) := by
  have h := prove_spec C hlog hC hP hstr hmf hw hex hρ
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


/-- **`cpu::prove`'s outcomes against `Exec.execute`**, the model-level cases of the end statement's
`ProveOutcome` (`Bridge/ProverAsm/Statement/Prove.lean`), on a valid input whose `execute_with` is
the serial run:

* `InvalidRate` (`INVALID_RATE`) exactly at a rate outside `1..=4`;
* `UnconstrainedReads` (`UNCONSTRAINED_READS`) only at a valid rate where `Exec.execute` fails on
  an unwritten cell (`Input.ReadsUnwritten`);
* `Execution` (a `FAULT_*`, the fault's code `32` to `41`) only at a valid rate where
  `Exec.execute` fails at the model's `pc` with a fault of that code, or on an unwritten cell
  (`Input.FaultsWith`);
* `WitnessOutOfRange` and a transcript (`OK`, `BUFFER_TOO_SMALL`, or `GRIND_FAILED` when the
  transcript's grind finds no nonce) only at a valid rate where `Exec.execute` gives an execution,
  the transcript `prove_execution`'s on an execution carrying it. -/
theorem prove_outcome {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup)
    {program : Program}
    (hex : ExecutesAs C program witness (pi.word0, pi.word1)
      (Execute.executeOnce G plan witness (pi.word0, pi.word1)))
    (ρ : Nat) :
    let r := Orch.prove C program witness (pi.word0, pi.word1) ρ
    (r = .error (.invalidRate ρ) ↔ ¬(1 ≤ ρ ∧ ρ ≤ 4)) ∧
    (∀ cells, r = .error (.unconstrainedReads cells) →
      (1 ≤ ρ ∧ ρ ≤ 4) ∧ ∃ p c, Exec.execute prog pi adv = .error (p, .unwrittenRead c)) ∧
    (∀ err, r = .error (.execution err) →
      (1 ≤ ρ ∧ ρ ≤ 4) ∧ 32 ≤ err.fault.code ∧ err.fault.code ≤ 41 ∧
        ((∃ f, Exec.execute prog pi adv = .error (err.pc, f) ∧
            Execute.specCode f = some err.fault.code) ∨
          ∃ p c, Exec.execute prog pi adv = .error (p, .unwrittenRead c))) ∧
    (∀ mu, r = .error (.witnessOutOfRange mu) →
      (1 ≤ ρ ∧ ρ ≤ 4) ∧ ∃ e, Exec.execute prog pi adv = .ok e) ∧
    (∀ out, r = .ok out → (1 ≤ ρ ∧ ρ ≤ 4) ∧ ∃ e, Exec.execute prog pi adv = .ok e ∧
      ∃ x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness), ∃ blocks, Carries x e ∧
        Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ = .ok out) := by
  dsimp only
  by_cases hρ : 1 ≤ ρ ∧ ρ ≤ 4
  · have h := prove_spec C hlog hC hP hstr hmf hw hex hρ
    cases hS : Exec.execute prog pi adv with
    | ok e =>
      rw [hS] at h
      obtain ⟨x, blocks, hx, hp⟩ := h
      -- `prove_execution` on a run with no unconstrained read fails only on the stack's size.
      have hpe : ∀ err, Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ = .error err →
          ∃ mu, err = .witnessOutOfRange mu := by
        intro err he
        simp only [Orch.proveExecution, hx.1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at he
        split at he
        · cases he; exact ⟨_, rfl⟩
        · cases he
      refine ⟨⟨fun h' ↦ ?_, fun h' ↦ absurd hρ h'⟩, fun cells h' ↦ ?_, fun err h' ↦ ?_,
        fun _ _ ↦ ⟨hρ, e, rfl⟩, fun out h' ↦ ⟨hρ, e, rfl, x, blocks, hx, hp.symm.trans h'⟩⟩
      · obtain ⟨mu, hmu⟩ := hpe _ (hp.symm.trans h'); cases hmu
      · obtain ⟨mu, hmu⟩ := hpe _ (hp.symm.trans h'); cases hmu
      · obtain ⟨mu, hmu⟩ := hpe _ (hp.symm.trans h'); cases hmu
    | error f =>
      rw [hS] at h
      obtain ⟨p, f⟩ := f
      -- The model's run fails with a matching fault, or past an unwritten read.
      have hE := Execute.executeOnce_simE (T := G) (pi := pi) hlog hC hP hstr hmf hw
      rw [hS] at hE
      revert hex hE
      generalize Execute.executeOnce G plan witness (pi.word0, pi.word1) = r0
      intro hex hE
      refine ⟨⟨fun h' ↦ ?_, fun h' ↦ absurd hρ h'⟩, fun cells h' ↦ ?_, fun err h' ↦ ?_,
        fun mu h' ↦ ?_, fun out h' ↦ ?_⟩
      rotate_left
      · -- `UnconstrainedReads`: the model ran, so the statement read an unwritten cell.
        cases r0 with
        | error e =>
          dsimp only [ExecutesAs] at hex
          rw [prove_eq_of C hρ (p := C.executeWith program witness (pi.word0, pi.word1)) rfl, hex]
            at h'
          cases h'
        | ok x =>
          obtain ⟨_, he, -⟩ | ⟨⟨c, hc⟩, -⟩ := hE
          · cases he
          · exact ⟨hρ, p, c, by rw [show f = .unwrittenRead c from hc]⟩
      · -- `Execution`: the model's error, at the statement's `pc` with its fault's code.
        have hcode : 32 ≤ err.fault.code ∧ err.fault.code ≤ 41 := by
          cases err.fault <;> simp [Execute.Fault.code]
        cases r0 with
        | error e =>
          dsimp only [ExecutesAs] at hex
          rw [prove_eq_of C hρ (p := C.executeWith program witness (pi.word0, pi.word1)) rfl, hex]
            at h'
          dsimp only at h'
          cases h'
          obtain ⟨_, he, hm | ⟨hp, hc⟩⟩ | ⟨-, _, he, -⟩ := hE
          · cases he; obtain ⟨c, hc⟩ := hm
            exact ⟨hρ, hcode.1, hcode.2, .inr ⟨p, c, by rw [show f = .unwrittenRead c from hc]⟩⟩
          · cases he; exact ⟨hρ, hcode.1, hcode.2, .inl ⟨f, by rw [hp], hc⟩⟩
          · cases he
        | ok x =>
          obtain ⟨tr, htr⟩ := hex
          rw [prove_eq_of C hρ htr] at h'
          dsimp only at h'
          simp only [Orch.proveExecution] at h'
          split at h'
          · cases h'
          · split at h' <;> cases h'
      all_goals
        rcases h with ⟨err, he⟩ | ⟨cells, -, he⟩ <;> (have := he.symm.trans h'; cases this)
  · have h := prove_invalidRate C (program := program) (hints := witness)
      (publicInput := (pi.word0, pi.word1)) hρ
    refine ⟨⟨fun _ ↦ hρ, fun _ ↦ h⟩, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ h'; have := h.symm.trans h'; cases this)

end

end ProverAsm.Model.ExecOrch
