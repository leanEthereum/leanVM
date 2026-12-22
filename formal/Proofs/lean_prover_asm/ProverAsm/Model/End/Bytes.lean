module

public import ProverAsm.Model.End.Prove
public import ProverAsm.Model.ExecOrch.Prove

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
`execute_once`'s serial run: an invalid rate exactly outside `1..=4`; unconstrained reads only past
an unwritten read; a fault with the statement's code at its `pc`, or past an unwritten read; a
stack out of range or a failed grind only where `Exec.execute` gives an execution of which the
statement makes no proof; bytes only the statement's proof. The bytes' cases rest on the
transcript's equation (`hScript`, `modelProve_eq_specProve_all`'s conclusion) and on the stack's
fit (`hfit`, lane A's `LayoutFits`) wherever `Exec.execute` gives an execution. -/
theorem proveBytes_spec (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    (hex : ExecutesAs C program hints (input.word0, input.word1)
      (Execute.executeOnce G plan hints (input.word0, input.word1)))
    (ρ : Nat)
    (hScript : ∀ t, Exec.execute prog input adv = .ok t → 1 ≤ ρ ∧ ρ ≤ 4 →
      ∀ S stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats) →
      LeanVM.Prover.prove (m := Id) keccakF1600 prog input t ρ =
        spongeSeedWith (m := Id) keccakF1600 (bytecodeWords prog) (publicInputDigest input) >>=
          fun s ↦ runScript (m := Id) keccakF1600
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s)
    (hfit : ∀ t, Exec.execute prog input adv = .ok t →
      ∀ exec, (C.executeWith program hints (input.word0, input.word1)).1 = .ok exec →
      ∀ W, witness? prog input t = some W → LayoutFits C program exec) :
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
    prove_outcome C hlog hC hP hstr hmf hw hex ρ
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
    refine ⟨⟨t, he⟩, ?_⟩
    unfold specProof transcriptBytes
    rw [he]
    dsimp only
    rw [hScript t he hρ S stats hS]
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
        · exact specProof_of_outOfRange he (hfit t he exec hexec) hout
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
