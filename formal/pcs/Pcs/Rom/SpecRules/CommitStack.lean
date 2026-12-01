/-
  LeanVM.Protocol.Compile.SpecRules.CommitStack

  The stack's commitment with any postcondition, a rule of the specification calculus the end-to-end
  assembly needs.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import Statement.Verifier.Whir

/-!
# The stack's commitment with any postcondition

`commitSpec`: the stack's commitment (`commitStack`), from no doom to any postcondition `Post`
created at the root, and `commitSpec_D`, its doom right after the root.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {εmax T : ENNReal}

/-- **The stack's root with any postcondition**: from no doom, the doom after the root is
`Post ()`, created by the commitment (the same specification as `commitStackSpec`, with the
postcondition a parameter). The boundary after the root carries the follower's lead `T`. -/
noncomputable def commitSpec (Post : Unit → List Ev → Prop) (logN logInvRate : ℕ)
    (hT : T ≤ εmax) : Spec (commitStack logN logInvRate) (fun _ ↦ False) Post εmax 0 T :=
  Spec.bind (Spec.dead : Spec _ _ (fun _ _ ↦ False) εmax 0 0) fun config ↦ by
    cases config with
    | nil => exact Spec.fail
    | cons level _ =>
      exact Spec.commitP _ _ (fun _ _ h _ ↦ h.elim) hT

/-- The doom of the stack's root, right after it: the postcondition. -/
theorem commitSpec_D (Post : Unit → List Ev → Prop) {logN logInvRate : ℕ} (hT : T ≤ εmax)
    {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder logN logInvRate = some (level :: rest)) (h₀ : List Ev) (e : Ev) :
    (commitSpec Post logN logInvRate hT).D h₀ [e] ↔ Post () (h₀ ++ [e]) := by
  have hs : (liftOption (Whir.ladder logN logInvRate)).retSplit [e] =
      some (level :: rest, [], [e]) := by
    rw [hc]
    exact VerifierProgram.retSplit_of_after (VerifierProgram.ret (level :: rest)) [] [e] rfl
  rw [commitSpec, Spec.bind_D, Spec.bindD_after hs (List.cons_ne_nil _ _)]
  simp only [List.append_nil]
  rfl

end

end LeanVM.Protocol.EndToEnd.Sound
