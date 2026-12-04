/-
  Zkvm.Verifier.Gkr

  leanVM's grand-product walk is the generic one: `verifyGkrGrandProducts` is two root reads
  followed by the GKR claim reduction over three trees (`Snark.Piop.gkrReduction`).
-/

module

public import Zkvm.Statement.Verifier.Bus
public import Snark.Piop.Gkr
public import Iop.RoundByRound.Prog

/-!
# leanVM's GKR walk is the generic one

The deployed verifier's walk (`verify_gkr_grand_products`, `crates/verifier/src/bus.rs`;
`verifyGkrGrandProducts`) reads the push and pull trees' shared root and the count tree's root,
then walks the three trees. The walk is the generic one at `n = nTrees = 3`
(`Snark.Piop.gkrLayers`), its state read across the two `GkrState`s (`GkrState.toPiop`,
`GkrState.ofPiop`):

* `gkrStep_eq`: a step is the generic step, its three child reads `readChildren` at three;
* `gkrLayers_eq`: the walk is the generic walk;
* `verifyGkrGrandProducts_eq`: the whole is the two reads, then the claim reduction
  `Snark.Piop.gkrReduction Unit 3` from the roots `[shared, shared, count]`.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters Iop

@[expose] public section

/-- The walk's state as the generic one. -/
def GkrState.toPiop (s : GkrState) : Snark.Piop.GkrState := ⟨s.values, s.point⟩

/-- The generic walk's state as leanVM's. -/
def GkrState.ofPiop (s : Snark.Piop.GkrState) : GkrState := ⟨s.values, s.point⟩

/-- Three children's reads are the generic reads at three. -/
theorem readChildren_three (k : ℕ) :
    Snark.Piop.readChildren k 3 = (do
      let c0 ← VerifierProgram.readScalars k
      let c1 ← VerifierProgram.readScalars k
      let c2 ← VerifierProgram.readScalars k
      return [c0, c1, c2]) := by
  simp only [Snark.Piop.readChildren, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  rfl

/-- **A step is the generic step** over three trees. -/
theorem gkrStep_eq (step : ℕ) (last : Bool) (s : GkrState) :
    gkrStep step last s =
      (Snark.Piop.gkrStep 3 step last s.toPiop).bind fun s' ↦ .ret (GkrState.ofPiop s') := by
  unfold gkrStep Snark.Piop.gkrStep
  rw [readChildren_three]
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, nTrees, GkrState.toPiop,
    GkrState.ofPiop]
  congr 1

/-- **The walk is the generic walk** over three trees. -/
theorem gkrLayers_eq (r : ℕ) (s : GkrState) :
    gkrLayers r s =
      (Snark.Piop.gkrLayers 3 r s.toPiop).bind fun s' ↦ .ret (GkrState.ofPiop s') := by
  induction r using Nat.strongRecOn generalizing s with
  | ind r ih =>
    match r with
    | 0 => rfl
    | 1 =>
      simp only [gkrLayers, Snark.Piop.gkrLayers, gkrStep_eq, VerifierProgram.bind_eq,
        VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
      rfl
    | r + 2 =>
      simp only [gkrLayers, Snark.Piop.gkrLayers]
      split_ifs
      · simp only [gkrStep_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
          VerifierProgram.ret_bind]
        congr 1
        funext s'
        rw [ih (r + 1) (by omega)]
        rfl
      · simp only [gkrStep_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
          VerifierProgram.ret_bind]
        congr 1
        funext s'
        rw [ih r (by omega)]
        rfl

/-- **leanVM's GKR walk is the generic walk** over three trees, after reading the shared root and
the count root. -/
theorem verifyGkrGrandProducts_walk (depth : ℕ) :
    verifyGkrGrandProducts depth = (do
      let shared ← VerifierProgram.readScalar
      let count ← VerifierProgram.readScalar
      let s ← Snark.Piop.gkrLayers 3 depth ⟨[shared, shared, count], []⟩
      return (count, s.point, s.values)) := by
  unfold verifyGkrGrandProducts
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
    gkrLayers_eq]
  rfl

/-- **leanVM's GKR walk is the generic claim reduction** over three trees, after reading the
shared root and the count root. -/
theorem verifyGkrGrandProducts_eq (depth : ℕ) :
    verifyGkrGrandProducts depth = (do
      let shared ← VerifierProgram.readScalar
      let count ← VerifierProgram.readScalar
      let y ← (Snark.Piop.gkrReduction Unit 3 depth).prog ((), ![shared, shared, count])
      return (count, y.2.1, y.2.2)) := by
  unfold verifyGkrGrandProducts Snark.Piop.gkrReduction
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
    gkrLayers_eq]
  rfl

end
end LeanVM.Protocol.Verifier
