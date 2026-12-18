module

public import LeanVM.Pcs.Zk.Step.RefuseBound

/-!
# The refusals' step

`refuse_close : RefuseClose`: the Merkle-lazy world on the simulator's table, false when no
commitment is made, and the same world going on with the commitment that stands for none output
`true` with probabilities within `refuseError Q`.

They differ only if every masks is refused: on a valid shape the levels exist, and each
out-of-domain point is the hash of a fresh root, each coordinate in `K` with probability `2^-128`.
-/

@[expose] public section

namespace LeanPcs.Zk

/-- **The error of one attempt is within the refusals' error**: `attemptError Q ≤ refuseError Q`. -/
theorem attemptError_le (Q : Nat) :
    ENNReal.ofReal (attemptError Q) ≤ ENNReal.ofReal (refuseError Q) := by
  refine ENNReal.ofReal_le_ofReal ?_
  unfold attemptError refuseError
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  push_cast
  rw [add_div, add_div]
  have h1 : (1 : ℝ) / 2 ^ 120 + 2 ^ 40 / 2 ^ 200 ≤ 2 ^ 82 / 2 ^ 190 := by norm_num
  have h2 : (Q : ℝ) / 2 ^ 200 ≤ Q / 2 ^ 190 :=
    div_le_div_of_nonneg_left hQ (by positivity) (by norm_num)
  linarith

/-- The Merkle-lazy world on the simulator's table, false or going on when no commitment is made
(`RefuseClose`). -/
theorem refuse_close : RefuseClose := by
  intro distinguisher Q hD
  have h : Pr{let z ← headRun (fun n _ ↦ fakePick n) distinguisher}[Refused z.1] ≤
      ENNReal.ofReal (refuseError Q) := by
    refine le_trans ?_ ((headRefused_le hD (fun n _ ↦ fakePick n)).trans (attemptError_le Q))
    simp only [headRun, headRunS, runS, prEvent_map]
    exact le_rfl
  exact refuseClose_of_head _ distinguisher h

end LeanPcs.Zk

end
