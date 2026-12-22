module

public import ProverAsm.Model.ExecOrch.Prove
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Segments.MergeStep
public import ProverAsm.Model.Execute.Arms

/-!
# `cpu::prove` with `execute_with` running parallel segments

With segments (`cpu/segments.rs`), `execute_with` is `execute_as` with segments
(`Segments.ExecuteAsSeg`), which is not `execute_once`'s serial run (`Execute.executeOnce`): its
memory's pages may differ (the merge reserves in its own order), and where the statement fails its
error need not be the serial run's. What it does compute is
`Exec.execute`, failing alike, in the sense `executeOnce_simE` gives for the serial run
(`Segments.executeAsSeg_simE`), under the merge's claim (`DispatchSoundRel`, proved by
`Segments.dispatchSoundRel_segMachine`: `dispatchSoundRel_of`).

* `SegExecutesAs`: the callee `execute_with` returns what `execute_as` with segments returns, and
  the lanes that run's `KECCAK` steps read.
* `prove_spec_of`, `prove_outcome_of`: `cpu::prove` on any run that `execute_with` returns
  (`ExecutesAs`) and that computes `Exec.execute` in `executeOnce_spec`'s sense, or fails alike
  with it in `executeOnce_simE`'s (`RunSimE`).
* `runSimE_seg`, `segExecutesAs_ok`: the run with segments fails alike, and where `Exec.execute`
  gives an execution `execute_with` returns one carrying it.
* `prove_spec_seg`, `prove_spec_ok_seg`, `prove_outcome_seg`: `cpu::prove` with `execute_with` the
  run with segments: on the statement's execution, through `prove_execution`, and its outcomes.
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

/-- **`cpu::prove` on any run `r` that `execute_with` returns and that computes `Exec.execute`**
as `executeOnce_spec` states for the serial run (`prove_spec_seg`'s conclusion). -/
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

/-- What a run that fails alike gives against `Exec.execute` (`Execute.executeOnce_simE`). -/
abbrev RunSimE (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice)
    (r : Except Execute.ExecError Execute.Execution) : Prop :=
  Execute.SimW (fun x : Execute.Execution ↦ x.unconstrainedReads ≠ #[])
    (fun x (e : LeanVM.Semantics.Execution prog) ↦ x.unconstrainedReads = #[] ∧
      x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
      ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
    r (Exec.execute prog pi adv)

/-- **`cpu::prove`'s outcomes on any run `r` that `execute_with` returns and that fails alike
with `Exec.execute`** as `executeOnce_simE` states for the serial run (`prove_outcome_seg`'s
conclusion). -/
theorem prove_outcome_of {prog : LeanIsaProgram} {pi : PublicInput} {adv : Exec.Advice}
    {witness : List (String × List (List E))} {program : Program}
    {r : Except Execute.ExecError Execute.Execution}
    (hex : ExecutesAs C program witness (pi.word0, pi.word1) r) (hE : RunSimE prog pi adv r)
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
  unfold RunSimE at hE
  by_cases hρ : 1 ≤ ρ ∧ ρ ≤ 4
  · have h := prove_spec_of C hex
      (Execute.sim_finish (Execute.SimG.sim hE) (fun _ _ h ↦ h) fun _ h ↦ h) hρ
    cases hS : Exec.execute prog pi adv with
    | ok e =>
      rw [hS] at h
      obtain ⟨x, blocks, hx, hp⟩ := h
      -- `prove_execution` on a run with no unconstrained read fails only on the stack's size.
      have hpe : ∀ err,
          Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ = .error err →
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
      rw [hS] at h hE
      obtain ⟨p, f⟩ := f
      refine ⟨⟨fun h' ↦ ?_, fun h' ↦ absurd hρ h'⟩, fun cells h' ↦ ?_, fun err h' ↦ ?_,
        fun mu h' ↦ ?_, fun out h' ↦ ?_⟩
      rotate_left
      · -- `UnconstrainedReads`: the model ran, so the statement read an unwritten cell.
        cases r with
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
        cases r with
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

variable {T : Type} [Execute.GPowTable T] [Execute.LawfulGPowTable T]
  [Segments.SharedGPowTable T] [Segments.LawfulSharedGPowTable T]

/-- **The merge's claim** on a program of fewer than `2^30` instructions, from a plan of its
tabulated program (`Segments.dispatchSoundRel_segMachine`). -/
theorem dispatchSoundRel_of {prog : LeanIsaProgram} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (threads : Nat) :
    Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := T) plan) threads := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  exact Segments.dispatchSoundRel_segMachine (Execute.arms T)
    (by unfold Execute.maxIndex; rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega))

/-- **The run with segments fails alike with `Exec.execute`** (`Segments.executeAsSeg_simE`). -/
theorem runSimE_seg {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
    {res : Except Execute.ExecError Execute.Execution}
    (h : Segments.ExecuteAsSeg T plan (Segments.segMachine plan) threads witness
      (pi.word0, pi.word1) res) :
    RunSimE prog pi adv res :=
  (Segments.executeAsSeg_simE hlog hC hP hstr hmf hw
    (dispatchSoundRel_of hlog hC hP threads) h).mono (fun _ h ↦ h)
    fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **`execute_with` with segments returns an execution carrying `Exec.execute`'s**, when
`Exec.execute` gives the execution `t`: no unconstrained read, `t`'s step
count and memory image, and the lane states of `t`'s `KECCAK` steps. -/
theorem segExecutesAs_ok {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
    {program : Program}
    (hex : SegExecutesAs C T plan threads program witness (pi.word0, pi.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog pi adv = .ok t) :
    ∃ x tr, C.executeWith program witness (pi.word0, pi.word1) =
        (.ok (toOrch x tr), blocksOf x) ∧
      x.unconstrainedReads = #[] ∧ x.cycles = t.stepCount ∧ x.mem.len = 2 ^ t.logMemorySize ∧
      (∀ i : Fin (2 ^ t.logMemorySize), x.mem.word i = t.memory i) ∧
      x.keccakSteps.size = Execute.execKeccaks prog pi adv := by
  obtain ⟨res, hres, hex⟩ := hex
  have h := Segments.executeAsSeg_simE hlog hC hP hstr hmf hw
    (dispatchSoundRel_of hlog hC hP threads) hres
  rw [he] at h
  obtain ⟨x, rfl, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨tr, htr⟩ := hex
  exact ⟨x, tr, htr, h1, h2, h3, h4, h5⟩

/-- **`cpu::prove` on the statement's execution, with segments.** At a rate in `1..=4`, on a
program of fewer than `2^30` instructions with streams of distinct names, from a plan of its
tabulated program (`PlanRel`, `StreamRel`, the `main` frame), with `execute_with` the run with
segments (`SegExecutesAs`):

* when `Exec.execute` gives the execution `e`, `cpu::prove` is `prove_execution` on an execution
  that carries `e` (`Carries`), with the lanes of the run's `KECCAK` steps;
* when `Exec.execute` fails, `cpu::prove` fails with the executor's error, or with the
  unconstrained reads, a non-empty list. -/
theorem prove_spec_seg {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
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
  exact prove_spec_of C hex (Execute.sim_finish
    (Execute.SimG.sim (runSimE_seg hlog hC hP hstr hmf hw hres)) (fun _ _ h ↦ h) fun _ h ↦ h) hρ

/-- **`cpu::prove` on the statement's execution, through `prove_execution`, with segments.** As
`prove_spec_seg`, when `Exec.execute` gives `e`: `cpu::prove` refuses the stack as out of range, or
returns the transcript of `prove_execution` (`proveScript`) on the witness built from an execution
carrying `e`, with its statistics. -/
theorem prove_spec_ok_seg {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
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
  have h := prove_spec_seg C hlog hC hP hstr hmf hw hex hρ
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
the run with segments (`SegExecutesAs`):

* `InvalidRate` (`INVALID_RATE`) exactly at a rate outside `1..=4`;
* `UnconstrainedReads` (`UNCONSTRAINED_READS`) only at a valid rate where `Exec.execute` fails on
  an unwritten cell (`Input.ReadsUnwritten`);
* `Execution` (a `FAULT_*`, the fault's code `32` to `41`) only at a valid rate where
  `Exec.execute` fails at the model's `pc` with a fault of that code, or on an unwritten cell
  (`Input.FaultsWith`);
* `WitnessOutOfRange` and a transcript (`OK`, `BUFFER_TOO_SMALL`, or `GRIND_FAILED` when the
  transcript's grind finds no nonce) only at a valid rate where `Exec.execute` gives an execution,
  the transcript `prove_execution`'s on an execution carrying it. -/
theorem prove_outcome_seg {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) {threads : Nat}
    {program : Program}
    (hex : SegExecutesAs C T plan threads program witness (pi.word0, pi.word1)) (ρ : Nat) :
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
        Orch.proveExecution C program x blocks (pi.word0, pi.word1) ρ = .ok out) :=
  let ⟨_, hres, hex⟩ := hex
  prove_outcome_of C hex (runSimE_seg hlog hC hP hstr hmf hw hres) ρ

end

end ProverAsm.Model.ExecOrch
