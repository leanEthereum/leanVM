module

public import ProverAsm.Model.End.Prove
public import ProverAsm.Model.ExecOrch.Segments
public import ProverAsm.Model.End.WitnessFits

/-!
# `cpu::prove`'s bytes against the statement's proof

The orchestration's model of `cpu::prove` (`ProverAsm.Model.Orch.prove`) returns the proof's
transcript; the bytes `cpu::prove` returns are that transcript run from the sponge's seed
(`ProverState::into_proof`), and `ProveError::GrindFailed` where a proof of work finds no nonce
(`proveBytes`). The statement's proof (`specProof`, the end statement's `Input.proof`) is
`LeanVM.Prover.prove` over Keccak-f[1600] on the execution `Exec.execute` gives.

* `proveBytes_of_runScript`: where `modelProve_eq_specProve_all`'s conclusion holds (the model's
  transcript `S`, and `LeanVM.Prover.prove` the run of `S`), `cpu::prove`'s bytes are the
  statement's proof, and a failed grind is the statement's `none`.
* `specProof_of_outOfRange`: where `cpu::prove` refuses the stack as out of range and a witness of
  the execution would make it fit (`LayoutFits`, lane A's `layout_of` against `buildLayout`), the
  execution has no witness, so the statement makes no proof.
* `witness?_isSome_iff_fits`: on an execution's replay (`ReplayFacts`, `lean_vm`'s lemmas) and
  `prove_execution`'s `mu` the stack log-size of its sizes (`MuIsStackLog`, lane A's), the
  execution has a witness exactly when the run's stack fits.
* `proveBytes_spec`: the statement's account of `cpu::prove`'s bytes, case by case, the shape of
  the end statement's `ProveOutcome` as `ProverAsm.Model.Shim.ProveSpec` asks it: the executor's
  cases from `ExecOrch.prove_outcome`, the bytes' from the two above.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch

@[expose] public section

/-- **The statement's proof** of `prog` on `input` with `adv` at the rate `ρ`: `LeanVM.Prover.prove`
with Keccak-f[1600] in `Id` on the execution `Exec.execute` gives; `none` where it fails or the
prover makes no proof (the end statement's `Input.proof`). -/
def specProof (prog : LeanIsaProgram) (input : PublicInput) (adv : Exec.Advice) (ρ : Nat) :
    Option Proof :=
  match Exec.execute prog input adv with
  | .ok t => Id.run (LeanVM.Prover.prove (m := Id) keccakF1600 prog input t ρ)
  | .error _ => none

/-- A transcript's bytes: the script run from the sponge's seed of `prog` and `input`, over
Keccak-f[1600] in `Id` (`ProverState::into_proof`); `none` where a grind finds no nonce. -/
def transcriptBytes {β : Type} (prog : LeanIsaProgram) (input : PublicInput) (S : Script β) :
    Option Proof :=
  Id.run (spongeSeedWith (m := Id) keccakF1600 (bytecodeWords prog) (publicInputDigest input) >>=
    fun s ↦ runScript (m := Id) keccakF1600
      (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input)) S s)

variable {T : Types}

/-- `prove_execution` fails only on unconstrained reads, or on a stack past `2^maxLogStack` words. -/
theorem proveExecution_error {C : Callees T} {program : T.Program} {exec : Orch.Execution T}
    {blocks : Blocks} {pi : E × E} {ρ : Nat} {e : ProveError T}
    (h : Orch.proveExecution C program exec blocks pi ρ = .error e) :
    (∃ cells, e = .unconstrainedReads cells) ∨
      (e = .witnessOutOfRange (layoutOfRun C program exec).shape.mu ∧
        Whir.maxLogStack < (layoutOfRun C program exec).shape.mu) := by
  unfold Orch.proveExecution at h
  split at h
  · cases h; exact .inl ⟨_, rfl⟩
  · dsimp only at h
    split at h
    · cases h; exact .inr ⟨rfl, by assumption⟩
    · cases h

/-- `cpu::prove`'s model succeeds only on a run whose stack fits. -/
theorem prove_ok_fits {C : Callees T} {program : T.Program} {hints : T.Hints} {pi : E × E}
    {ρ : Nat} {out : Script Unit × Stats} (h : Orch.prove C program hints pi ρ = .ok out) :
    ∃ exec, (C.executeWith program hints pi).1 = .ok exec ∧ LayoutFits C program exec := by
  unfold Orch.prove at h
  split at h
  · cases h
  · revert h
    generalize hp : C.executeWith program hints pi = p
    obtain ⟨r, b⟩ := p
    intro h
    cases r with
    | error err => cases h
    | ok exec =>
      refine ⟨exec, rfl, ?_⟩
      have h' : Orch.proveExecution C program exec b pi ρ = .ok out := h
      unfold Orch.proveExecution at h'
      split at h'
      · cases h'
      · dsimp only at h'
        split at h'
        · cases h'
        · exact Nat.not_lt.1 (by assumption)

/-! ## The witness's existence -/

/-- **The replay of an execution `Exec.execute` returns** (owner: `lean_vm`): the public boundary
(`execute_sound`'s `HoldsPublicInput`), the replay's steps ending in the final state
(`execute_sound` and `runSteps_eq`), at most `2^30` of them (`t.stepCount ≤ maxSteps`), and each
table's rows its opcode's count (`opCount_traceSteps` and the rows' lemmas of
`Proofs/lean_vm/LeanVM/Prover/Witness.lean`). -/
structure ReplayFacts (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) where
  steps : Array Step
  boundary : boundaryOK input t = true
  replay : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps
  size : steps.size ≤ 2 ^ 30
  rows : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.toList.map
    (·.size) = countsOf steps

/-- The stack log-size of the layout `buildLayout` makes of an execution's sizes. -/
def stackLogOf (prog : LeanIsaProgram) (t : Execution prog) (steps : Array Step) : Nat :=
  (placementsOf (columnKappas t.logMemorySize prog.logSize (heightsOf (countsOf steps)))).2.1

/-- **`prove_execution`'s `mu` is the statement's stack log-size** (owner: lane A, `layoutOf_eq`
on the run's sizes): the layout of the run `exec` has the stack log-size of the layout of the
execution's sizes. -/
def MuIsStackLog (C : Callees T) (program : T.Program) (exec : Orch.Execution T)
    (prog : LeanIsaProgram) (t : Execution prog) (steps : Array Step) : Prop :=
  (layoutOfRun C program exec).shape.mu = stackLogOf prog t steps

/-- **The execution has a witness exactly when the run's stack fits**, on its replay and `mu` the
statement's stack log-size. -/
theorem witness?_isSome_iff_fits {C : Callees T} {program : T.Program} {exec : Orch.Execution T}
    {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} (hlog : prog.logSize < 30)
    (R : ReplayFacts prog input t) (hmu : MuIsStackLog C program exec prog t R.steps) :
    (witness? prog input t).isSome ↔ LayoutFits C program exec := by
  rw [witness?_isSome_iff hlog R.boundary R.replay R.size R.rows, LayoutFits, hmu]
  rfl

/-- `cpu::prove`'s model fails with an invalid rate, an executor's fault, or `prove_execution`'s
error on the run. -/
theorem prove_error {C : Callees T} {program : T.Program} {hints : T.Hints} {pi : E × E} {ρ : Nat}
    {e : ProveError T} (h : Orch.prove C program hints pi ρ = .error e) :
    (e = .invalidRate ρ ∧ ¬(1 ≤ ρ ∧ ρ ≤ 4)) ∨
      ((1 ≤ ρ ∧ ρ ≤ 4) ∧ ((∃ err, e = .execution err) ∨
        ∃ exec, (C.executeWith program hints pi).1 = .ok exec ∧
          Orch.proveExecution C program exec (C.executeWith program hints pi).2 pi ρ = .error e)) := by
  unfold Orch.prove at h
  split at h
  · cases h; exact .inl ⟨rfl, by assumption⟩
  · rename_i hρ
    refine .inr ⟨not_not.1 hρ, ?_⟩
    revert h
    generalize hp : C.executeWith program hints pi = p
    obtain ⟨r, b⟩ := p
    intro h
    cases r with
    | error err => cases h; exact .inl ⟨err, rfl⟩
    | ok exec => exact .inr ⟨exec, rfl, h⟩

/-- **`cpu::prove`'s bytes**: the model's error, or its transcript's bytes, `GrindFailed` where a
grind finds no nonce. -/
def proveBytes (C : Callees T) (prog : LeanIsaProgram) (input : PublicInput) (program : T.Program)
    (hints : T.Hints) (ρ : Nat) : Except (ProveError T) Proof :=
  match Orch.prove C program hints (input.word0, input.word1) ρ with
  | .error e => .error e
  | .ok (S, _) =>
    match transcriptBytes prog input S with
    | some bytes => .ok bytes
    | none => .error .grindFailed

/-- **`cpu::prove`'s bytes are the statement's proof**, where the model's transcript `S` is the
statement's prover's (`modelProve_eq_specProve_all`'s conclusion over Keccak-f[1600] in `Id`):
`cpu::prove` returns the statement's proof, or `GrindFailed` exactly where the statement makes
none. -/
theorem proveBytes_of_runScript {C : Callees T} {prog : LeanIsaProgram} {input : PublicInput}
    {adv : Exec.Advice} {program : T.Program} {hints : T.Hints} {ρ : Nat}
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {S : Script Unit} (hS : ∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ =
      .ok (S, stats))
    (hP : LeanVM.Prover.prove (m := Id) keccakF1600 prog input t ρ =
      spongeSeedWith (m := Id) keccakF1600 (bytecodeWords prog) (publicInputDigest input) >>=
        fun s ↦ runScript (m := Id) keccakF1600
          (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
          S s) :
    proveBytes C prog input program hints ρ =
      match specProof prog input adv ρ with
      | some bytes => .ok bytes
      | none => .error .grindFailed := by
  obtain ⟨stats, hS⟩ := hS
  have hp : specProof prog input adv ρ = transcriptBytes prog input S := by
    unfold specProof transcriptBytes
    rw [he]
    dsimp only
    rw [hP]
  unfold proveBytes
  rw [hS, hp]

/-- **A stack out of range is the statement's `none`.** Where `cpu::prove`'s model refuses the
stack of the run `exec` as out of range, on an execution `t` a witness of which would make the
stack fit (`LayoutFits`, lane A's), the statement's proof is `none`. -/
theorem specProof_of_outOfRange {C : Callees T} {prog : LeanIsaProgram} {input : PublicInput}
    {adv : Exec.Advice} {program : T.Program} {exec : Orch.Execution T} {ρ : Nat}
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    (hfit : ∀ W, witness? prog input t = some W → LayoutFits C program exec)
    (hout : Whir.maxLogStack < (layoutOfRun C program exec).shape.mu) :
    specProof prog input adv ρ = none := by
  unfold specProof
  rw [he]
  dsimp only
  unfold LeanVM.Prover.prove
  cases hW : witness? prog input t with
  | none => rfl
  | some W => exact absurd (hfit W hW) (Nat.not_le.2 hout)

variable {Program Trace Block KeccakWitness : Type}

/-- **The statement's account of `cpu::prove`'s bytes**, on a valid input whose `execute_with` is
the run with segments, under the merge's claim: an invalid rate exactly outside `1..=4`;
unconstrained reads only past an unwritten read; a fault with the statement's code at its `pc`, or
past an unwritten read; a stack out of range or a failed grind only where `Exec.execute` gives an
execution of which the statement makes no proof; bytes only the statement's proof. The bytes' cases
rest on the transcript's equation where the execution has a witness (`hScript`,
`modelProve_eq_specProve_all`'s conclusion), the execution's replay (`hReplay`, `lean_vm`'s) and
`mu` the statement's stack log-size (`hMu`, lane A's): a run whose stack fits has a witness, one out
of range none (`witness?_isSome_iff_fits`). -/
theorem proveBytes_spec (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {segThreads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := G) plan) segThreads)
    (hex : SegExecutesAs C G plan segThreads program hints (input.word0, input.word1))
    (ρ : Nat)
    (hScript : ∀ t, Exec.execute prog input adv = .ok t → 1 ≤ ρ ∧ ρ ≤ 4 →
      ∀ W, witness? prog input t = some W → ∀ S stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats) →
      LeanVM.Prover.prove (m := Id) keccakF1600 prog input t ρ =
        spongeSeedWith (m := Id) keccakF1600 (bytecodeWords prog) (publicInputDigest input) >>=
          fun s ↦ runScript (m := Id) keccakF1600
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s)
    (hReplay : ∀ t, Exec.execute prog input adv = .ok t → ReplayFacts prog input t)
    (hMu : ∀ t (he : Exec.execute prog input adv = .ok t),
      ∀ exec, (C.executeWith program hints (input.word0, input.word1)).1 = .ok exec →
      MuIsStackLog C program exec prog t (hReplay t he).steps) :
    let r := proveBytes C prog input program hints ρ
    (∀ ρ', r = .error (.invalidRate ρ') → ¬(1 ≤ ρ ∧ ρ ≤ 4)) ∧
    (∀ e, r = .error e → (∀ ρ', e ≠ .invalidRate ρ') → 1 ≤ ρ ∧ ρ ≤ 4) ∧
    (∀ cells, r = .error (.unconstrainedReads cells) →
      ∃ p c, Exec.execute prog input adv = .error (p, .unwrittenRead c)) ∧
    (∀ err, r = .error (.execution err) →
      (∃ f, Exec.execute prog input adv = .error (err.pc, f) ∧
          Execute.specCode f = some err.fault.code) ∨
        ∃ p c, Exec.execute prog input adv = .error (p, .unwrittenRead c)) ∧
    (∀ mu, r = .error (.witnessOutOfRange mu) →
      (∃ t, Exec.execute prog input adv = .ok t) ∧ specProof prog input adv ρ = none) ∧
    (r = .error .grindFailed →
      (∃ t, Exec.execute prog input adv = .ok t) ∧ specProof prog input adv ρ = none) ∧
    (∀ bytes, r = .ok bytes → specProof prog input adv ρ = some bytes) := by
  dsimp only
  obtain ⟨hInv, hUnc, hExe, hOut, hOk⟩ :=
    prove_outcome_seg C hlog hC hP hstr hmf hw hD hex ρ
  -- `proveBytes` is the model's result, its transcript run.
  have hR : ∀ e, proveBytes C prog input program hints ρ = .error e →
      Orch.prove C program hints (input.word0, input.word1) ρ = .error e ∨
        (e = .grindFailed ∧ ∃ S stats, Orch.prove C program hints (input.word0, input.word1) ρ =
          .ok (S, stats) ∧ transcriptBytes prog input S = none) := by
    intro e h
    unfold proveBytes at h
    split at h
    · cases h; exact .inl (by assumption)
    · rename_i S stats hS
      split at h
      · cases h
      · cases h; exact .inr ⟨rfl, S, stats, hS, by assumption⟩
  have hO : ∀ bytes, proveBytes C prog input program hints ρ = .ok bytes →
      ∃ S stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats) ∧
        transcriptBytes prog input S = some bytes := by
    intro bytes h
    unfold proveBytes at h
    split at h
    · cases h
    · rename_i S stats hS
      split at h
      · cases h; exact ⟨S, stats, hS, by assumption⟩
      · cases h
  -- Where the model made a transcript, the statement's proof is its bytes.
  have hT : ∀ S stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats) →
      (∃ t, Exec.execute prog input adv = .ok t) ∧
        specProof prog input adv ρ = transcriptBytes prog input S := by
    intro S stats hS
    obtain ⟨hρ, t, he, -⟩ := hOk _ hS
    obtain ⟨exec, hexec, hfits⟩ := prove_ok_fits hS
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1
      ((witness?_isSome_iff_fits hlog (hReplay t he) (hMu t he exec hexec)).2 hfits)
    refine ⟨⟨t, he⟩, ?_⟩
    unfold specProof transcriptBytes
    rw [he]
    dsimp only
    rw [hScript t he hρ W hW S stats hS]
  refine ⟨fun ρ' h ↦ ?_, fun e h hne ↦ ?_, fun cells h ↦ ?_, fun err h ↦ ?_, fun mu h ↦ ?_,
    fun h ↦ ?_, fun bytes h ↦ ?_⟩
  · -- an invalid rate: the model's, at a rate outside `1..=4`
    rcases hR _ h with h' | ⟨h', -⟩
    · rcases prove_error h' with ⟨-, hρ⟩ | ⟨-, ⟨_, he⟩ | ⟨exec, -, he⟩⟩
      · exact hρ
      · cases he
      · rcases proveExecution_error he with ⟨_, he'⟩ | ⟨he', -⟩ <;> cases he'
    · cases h'
  · -- any other error: at a rate inside `1..=4`
    by_contra hρ
    have h1 : proveBytes C prog input program hints ρ = .error (.invalidRate ρ) := by
      unfold proveBytes; rw [prove_invalidRate C hρ]
    rw [h1] at h
    cases h
    exact hne ρ rfl
  · rcases hR _ h with h' | ⟨h', -⟩
    · exact (hUnc cells h').2
    · cases h'
  · rcases hR _ h with h' | ⟨h', -⟩
    · exact (hExe err h').2.2.2
    · cases h'
  · rcases hR _ h with h' | ⟨h', -⟩
    · obtain ⟨-, t, he⟩ := hOut mu h'
      refine ⟨⟨t, he⟩, ?_⟩
      rcases prove_error h' with ⟨he', -⟩ | ⟨-, ⟨_, he'⟩ | ⟨exec, hexec, he'⟩⟩
      · cases he'
      · cases he'
      · rcases proveExecution_error he' with ⟨_, he''⟩ | ⟨-, hout⟩
        · cases he''
        · refine specProof_of_outOfRange he (fun W hW ↦ ?_) hout
          exact (witness?_isSome_iff_fits hlog (hReplay t he) (hMu t he exec hexec)).1
            (by rw [hW]; rfl)
    · cases h'
  · rcases hR _ h with h' | ⟨-, S, stats, hS, hnone⟩
    · rcases prove_error h' with ⟨he', -⟩ | ⟨-, ⟨_, he'⟩ | ⟨exec, -, he'⟩⟩
      · cases he'
      · cases he'
      · rcases proveExecution_error he' with ⟨_, he''⟩ | ⟨he'', -⟩ <;> cases he''
    · obtain ⟨ht, hp⟩ := hT S stats hS
      exact ⟨ht, hp.trans hnone⟩
  · obtain ⟨S, stats, hS, hb⟩ := hO bytes h
    exact (hT S stats hS).2.trans hb

end

end ProverAsm.Model.End
