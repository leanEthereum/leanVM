/-
  LeanVM.Protocol.Verifier.StackedPhases

  The stacked opening in normal form: its checks as one condition, the challenge, then WHIR.
-/

module

public import Statement.Verifier.Whir
public import LeanVM.Protocol.Compile.Prog

/-!
# The stacked opening, in normal form

`verifyStackedOpening`: its checks as one `require (StackedOk claims)`, the challenge, then WHIR
(`verifyStackedOpening_nf`); the other phases' normal forms are `Phases.lean`'s.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The stacked opening's checks on its claims, as one condition. -/
def StackedOk (claims : List StackClaim) : Prop := claims.length ≤ maxStackedClaims

instance (claims : List StackClaim) : Decidable (StackedOk claims) :=
  inferInstanceAs (Decidable (claims.length ≤ maxStackedClaims))

theorem StackedOk.length_le {claims : List StackClaim} (h : StackedOk claims) :
    claims.length ≤ maxStackedClaims := h

theorem stackedOk_of {claims : List StackClaim} (h : claims.length ≤ maxStackedClaims) :
    StackedOk claims := h

theorem require_bind_require {β : Type} (a b : Prop) [Decidable a] [Decidable b] (k : Unit → VerifierProgram β) :
    (VerifierProgram.require a).bind (fun _ ↦ (VerifierProgram.require b).bind k) =
      (VerifierProgram.require (a ∧ b)).bind k := by
  by_cases ha : a <;> by_cases hb : b <;> simp only [VerifierProgram.require, ha, hb, and_self, and_false,
    false_and, ↓reduceIte] <;> rfl

/-- A phase whose only pure steps are checks, from its definition: consecutive `require`s merged into one. -/
macro "require_nf" : tactic => `(tactic| (simp only [VerifierProgram.bind_eq, require_bind_require] <;> rfl))

/-- **`verifyStackedOpening`, normal form**: its checks (`StackedOk`), the challenge, then WHIR on the
batched claim. -/
theorem verifyStackedOpening_nf (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    verifyStackedOpening stackLog logInvRate claims =
      (VerifierProgram.require (StackedOk claims)).bind fun _ ↦ VerifierProgram.sampleChallenge.bind fun c ↦
        verifyWhir stackLog logInvRate (dot (powers c claims.length) (claims.map (·.2)))
          fun point ↦ dot (powers c claims.length) (claims.map fun cl ↦ cl.1 point) := by
  unfold verifyStackedOpening
  require_nf

end
end LeanVM.Protocol.Verifier
