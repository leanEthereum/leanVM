/-
  Guest.Functions.Main.VerifySubGoals

  What `verify_sub`'s completeness asks of a child, and the bounds on a child's announced shape.
-/

module

public import Guest.Functions.Main.MainGoalsHL5TB
public import Guest.Functions.Main.MainGoalsDvT
public import Guest.Functions.Main.MainCoverLemmas
public import Guest.AcceptableChild
public import Guest.Facts.Guest
public import Guest.Functions.VerifySub.CompleteSpec
public import Guest.Functions.Whir.Split
public import Guest.Functions.VerifySub.Segments
public import Guest.ChildShape

/-!
# The children's `verify_sub` calls

`VsChildOk bytecode iv c`: what `verify_sub`'s completeness asks of a child. `childShape_bounds`: every child's
announced stack log is in `[20, 30]` and its rate in `[1, 4]`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.Functions (CompleteAtDTB Returns)
open LeanVM.Guest.Functions.VerifySub (vsExpLin)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- What `verify_sub`'s completeness asks of a child `c` under the IV `iv`: its announced stack
log at least `22`, its stream within the cap, its deferring verifier accepting, and its openings
agreeing in the caps. -/
def VsChildOk (bytecode : List K) (iv : Digest256) (c : Child) : Prop :=
  (∀ layout r, Verifier.announcedLayoutAndRate bytecode c.proof.stream = some (layout, r) →
      Coverage.minChildStackLog ≤ layout.stackLog) ∧
    c.proof.stream.length ≤ Coverage.childStreamCap ∧
    verifyDeferred bytecode iv (statementDigest iv c.statement) c.freshClaim c.proof = true ∧
    ∀ b ∈ Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
      (statementDigest iv c.statement)) (Coverage.childVerifierStart iv c),
      Limits.OpeningsAgree b.1 b.2

/-- `exponent_tables`' tables are `vsExpLin`'s. -/
theorem etL_eq (fs : FnId → ℕ) (fp : ℕ) (d : MainData) :
    vsExpLin (etB fs (mK0 d fs fp)) = etL d fs fp := rfl

/-- **Every child's announced stack log is in `[20, 30]` and its rate in `[1, 4]`** (`child_segments`). -/
theorem childShape_bounds (hbl : bytecode.length = 2 ^ 23) (hok : ChildrenOk bytecode iv w) {ch : Child}
    (hch : ch ∈ w.children) :
    20 ≤ (childShape bytecode ch).1 ∧ (childShape bytecode ch).1 ≤ 30 ∧
      1 ≤ (childShape bytecode ch).2 ∧ (childShape bytecode ch).2 ≤ 4 := by
  obtain ⟨S⟩ := VerifySub.child_segments hbl iv ch (hok _ hch).stackLogAtLeastMinimum (hok _ hch).verifies
    (hok _ hch).capsAgree
  rw [childShape_of S.hann]
  exact ⟨S.hmu20, S.hmu30, S.hr1, S.hr4⟩

end
end LeanVM.Guest.Functions.Main
