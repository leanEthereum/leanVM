module

public import LeanVM.Pcs.Zk.Step.RefuseBound

/-!
# The refusals' step

`refuse_close : RefuseClose`: the Merkle-lazy world on the simulator's table, false when no
commitment is made, and the same world going on with the commitment that stands for none output
`true` with probabilities within `refuseError Q`.

They differ only if every masks is refused: on a valid shape the levels exist, and each
out-of-domain point is the hash of a fresh root, each coordinate in `K` with probability `2^-128`.
Both attempts are refused with probability at most the product of the two attempts' (`headRefused_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

/-- The refusals' error as a real number is the bound of `headRefused_le`. -/
theorem refuseError_eq (Q : Nat) :
    ((refuseError Q : Rat) : ℝ) = ((Q : ℝ) + 2 ^ 41) / 2 ^ 200 := by
  unfold refuseError
  push_cast
  rfl

/-- The Merkle-lazy world on the simulator's table, false or going on when no commitment is made
(`RefuseClose`). -/
theorem refuse_close : RefuseClose := by
  intro distinguisher Q hD
  have h : Pr{let z ← headRun (fun n _ ↦ fakePick n) distinguisher}[Refused z.1] ≤
      ENNReal.ofReal (refuseError Q) := by
    rw [refuseError_eq]
    refine le_trans ?_ (headRefused_le hD (fun n _ ↦ fakePick n))
    simp only [headRun, headRunS, runS, prEvent_map]
    exact le_rfl
  exact refuseClose_of_head _ distinguisher h

end LeanPcs.Zk

end
