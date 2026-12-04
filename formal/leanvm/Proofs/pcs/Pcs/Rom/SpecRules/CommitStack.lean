/-
  Pcs.Rom.SpecRules.CommitStack

  The stack's commitment in the specification calculus: from a start that is never invalid to any
  postcondition, its invalid state right after the root, and the shape of its runs.
-/

module

public import Iop.RoundByRound.SpecRules.Frame
public import Pcs.Statement.Whir
public import CompPoly.Univariate.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost

/-!
# The stack's commitment

* `commitSpec`: the stack's commitment (`commitStack`), from a start that is never invalid to any
  postcondition `Post` created at the root, and `commitSpec_invalid`, its invalid state right after the
  root;
* `commitStack_after_ret`: its runs that return are one commitment of level 0's shape.
-/

namespace Pcs.Whir.Sound

open Pcs.Parameters Iop Pcs.Verifier
open Iop.VerifierProgram (after_bind_ret)

@[expose] public section

variable {εmax T : ENNReal}

/-- **The stack's root with any postcondition**: from a start that is never invalid, the invalid
state after the root is `Post ()`, created by the commitment (the same specification as
`commitStackSpec`, with the postcondition a parameter). The boundary after the root carries the
continuation error `T`. -/
noncomputable def commitSpec (Post : Unit → List Ev → Prop) (logN logInvRate : ℕ)
    (hT : T ≤ εmax) : Spec (commitStack logN logInvRate) (fun _ ↦ False) Post εmax 0 T :=
  Spec.bind (Spec.dead : Spec _ _ (fun _ _ ↦ False) εmax 0 0) fun config ↦ by
    cases config with
    | nil => exact Spec.fail
    | cons level _ =>
      exact Spec.commitP _ _ (fun _ _ h _ ↦ h.elim) hT

/-- The invalid state of the stack's root, right after it: the postcondition. -/
theorem commitSpec_invalid (Post : Unit → List Ev → Prop) {logN logInvRate : ℕ} (hT : T ≤ εmax)
    {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder logN logInvRate = some (level :: rest)) (h₀ : List Ev) (e : Ev) :
    (commitSpec Post logN logInvRate hT).Invalid h₀ [e] ↔ Post () (h₀ ++ [e]) := by
  have hs : (liftOption (Whir.ladder logN logInvRate)).retSplit [e] =
      some (level :: rest, [], [e]) := by
    rw [hc]
    exact VerifierProgram.retSplit_of_after (VerifierProgram.ret (level :: rest)) [] [e] rfl
  rw [commitSpec, Spec.bind_invalid, Spec.bindInvalid_after hs (List.cons_ne_nil _ _)]
  simp only [List.append_nil]
  rfl

/-- **The stack's root returns after exactly one commitment**, of the shape of the ladder's first
level. -/
theorem commitStack_after_ret {logN logInvRate : ℕ} {m : List Ev}
    (h : (commitStack logN logInvRate).after m = some (.ret ())) :
    ∃ level rest W, Whir.ladder logN logInvRate = some (level :: rest) ∧
      m = [Ev.commit (levelShape logN level (2 ^ level.fold)).1
        (levelShape logN level (2 ^ level.fold)).2 W] := by
  obtain ⟨cfg, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret h
  rcases hc : Whir.ladder logN logInvRate with _ | c
  · rw [hc] at h1
    cases l₁ with
    | nil => simp [Iop.liftOption, VerifierProgram.after] at h1
    | cons e es => cases e <;> simp [Iop.liftOption, VerifierProgram.after] at h1
  · rw [hc] at h1
    obtain rfl : l₁ = [] := by
      cases l₁ with
      | nil => rfl
      | cons e es => cases e <;> simp [Iop.liftOption, VerifierProgram.after] at h1
    simp only [Iop.liftOption, VerifierProgram.after, Option.some.injEq,
        VerifierProgram.ret.injEq] at h1
    subst h1
    rcases c with _ | ⟨level, rest⟩
    · cases l₂ with
      | nil => simp [VerifierProgram.after] at h2
      | cons e es => cases e <;> simp [VerifierProgram.after] at h2
    · refine ⟨level, rest, ?_⟩
      cases l₂ with
      | nil => simp [VerifierProgram.after, VerifierProgram.readCommitment] at h2
      | cons e es =>
        cases e with
        | commit ht w W =>
          simp only [VerifierProgram.readCommitment, VerifierProgram.after] at h2
          split_ifs at h2 with hs
          · cases es with
            | nil => exact ⟨W, rfl, by simp [hs.1, hs.2]⟩
            | cons e' es' => cases e' <;> simp [VerifierProgram.after] at h2
        | _ => simp [VerifierProgram.after, VerifierProgram.readCommitment] at h2

end
end Pcs.Whir.Sound
