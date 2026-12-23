module

public import ProverAsm.Model.End.Replay
public import LeanVM.Prover.ReplayFacts

/-!
# The replay's facts, from `lean_vm`

`lean_prover_asm`'s end theorems name what `lean_vm` proves of the execution `Exec.execute`
returns, since neither project requires the other. This module discharges them:

* `execKeccaks_eq`: the two copies of the statement's loop's `KECCAK` count agree
  (`ProverAsm.Model.Execute.execKeccaks`, `LeanVM.Prover.execKeccaks`);
* `replayKeccaks_of_execute`: `ReplayKeccaks` (`ProverAsm/Model/End/Replay.lean`), from
  `LeanVM.Prover.opCount_keccak_eq_execKeccaks`;
* `replayFactsOf`: `ReplayFacts` (`ProverAsm/Model/End/Replay.lean`), from
  `LeanVM.Prover.execute_replay`.
-/

namespace ProverEnd

open LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction

@[expose] public section

/-- The two copies of `execIsKeccak` agree. -/
theorem execIsKeccak_eq : ProverAsm.Model.Execute.execIsKeccak = LeanVM.Prover.execIsKeccak := by
  funext op
  cases op <;> rfl

/-- The two copies of `loopKeccaks` agree. -/
theorem loopKeccaks_eq (C : Exec.Ctx) :
    ∀ n s, ProverAsm.Model.Execute.loopKeccaks C n s = LeanVM.Prover.loopKeccaks C n s := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [ProverAsm.Model.Execute.loopKeccaks, LeanVM.Prover.loopKeccaks]
  | succ n ih =>
    intro s
    rw [ProverAsm.Model.Execute.loopKeccaks, LeanVM.Prover.loopKeccaks, execIsKeccak_eq]
    rcases Exec.step C s with _ | s' <;> simp only [ih]

/-- **The two copies of `execKeccaks` agree.** -/
theorem execKeccaks_eq :
    ProverAsm.Model.Execute.execKeccaks = LeanVM.Prover.execKeccaks := by
  funext prog pi adv
  unfold ProverAsm.Model.Execute.execKeccaks LeanVM.Prover.execKeccaks
  rcases Exec.Ctx.of prog adv with _ | C
  · rfl
  · dsimp only
    split <;> simp_all [loopKeccaks_eq]

/-- **`ReplayKeccaks` of an execution `Exec.execute` returns.** -/
theorem replayKeccaks_of_execute {prog : LeanIsaProgram} {input : PublicInput}
    {adv : Exec.Advice} {t : Execution prog} (h : Exec.execute prog input adv = .ok t) :
    ProverAsm.Model.End.ReplayKeccaks prog input adv t := fun _ hs ↦ by
  rw [execKeccaks_eq]
  exact opCount_keccak_eq_execKeccaks h hs

/-- **`ReplayFacts` of an execution `Exec.execute` returns**: its replay's steps, from
`execute_replay`. -/
noncomputable def replayFactsOf {prog : LeanIsaProgram} {input : PublicInput}
    {adv : Exec.Advice} {t : Execution prog} (h : Exec.execute prog input adv = .ok t) :
    ProverAsm.Model.End.ReplayFacts prog input t :=
  let R := execute_replay h
  { steps := R.2.choose
    boundary := R.1
    replay := R.2.choose_spec.1
    size := R.2.choose_spec.2.1
    rows := R.2.choose_spec.2.2 }

end

end ProverEnd
