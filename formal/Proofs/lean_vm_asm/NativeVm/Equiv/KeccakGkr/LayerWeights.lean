module

public import NativeVm.Equiv.KeccakPure
import NativeVm.Equiv.KeccakGkr.Factored

public section

namespace NativeVm.Equiv.Keccak

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol Finset

/-- The native layer challenge maps to the statement's layer point. -/
theorem keccakLayerPoint_eq (t : EW) :
    (Model.keccakLayerPoint t).toE = Verifier.keccakLayerPoint t.toE := by
  simp only [Model.keccakLayerPoint, Verifier.keccakLayerPoint, Verifier.keccakPointOffset,
    EW.toE_square, EW.toE_mul, EW.toE_add, EW.toE_ofNat]
  rfl

private theorem toE_fold_add_range (n : ℕ) (f : ℕ → EW) :
    (Nat.fold n (fun i _ acc ↦ acc + f i) 0).toE = ∑ i ∈ range n, (f i).toE := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, EW.toE_add, ih, sum_range_succ]

/-- The lane-by-slice evaluator computes the statement's bit dot product. -/
theorem keccakLocalDot_eq (p w : Array EW) :
    (Model.keccakLocalDot (eqKernel (p.extract 6 p.size)) (eqKernel (p.extract 0 6)) w).toE =
      Verifier.dot ((Verifier.eqKernel (p.toList.map EW.toE)).take Verifier.keccakBits)
        (w.toList.map EW.toE) := by
  simpa only [Model.keccakLocalDot, toE_fold_add_range, EW.toE_mul, toE_getD,
    toList_map_eqKernel, toList_extract_zero, toList_extract_size, List.map_take, List.map_drop] using
    (localDot_factored (p.toList.map EW.toE) (w.toList.map EW.toE))

/-- Batching the lanes once and reusing each slice gives the statement's chi weights. -/
theorem keccakChiWeights_eq (p : Array EW) (beta : EW) :
    (Model.keccakChiWeights (eqKernel (p.extract 6 p.size)) (eqKernel (p.extract 0 6)) beta).toList.map
        EW.toE =
      let eq := Verifier.eqKernel (p.toList.map EW.toE)
      (List.range Verifier.keccakBits).map fun j ↦
        eq.getD j 0 + beta.toE * (eq.getD (Verifier.keccakAlong j 4) 0 +
          beta.toE * eq.getD (Verifier.keccakAlong j 3) 0) := by
  unfold Model.keccakChiWeights
  dsimp only
  simp only [Array.toList_map, Array.toList_range, List.map_map, Function.comp_def]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj : j / 64 < 25 := by
    have := List.mem_range.1 hj
    change j < 1600 at this
    omega
  rw [EW.toE_mul]
  have hlane : ((Array.range 25).map fun lane ↦
      let shifted := fun k ↦ (eqKernel (p.extract 6 p.size)).getD
        (Verifier.keccakAlong (64 * lane) k / 64) 0
      (eqKernel (p.extract 6 p.size)).getD lane 0 +
        beta * (shifted 4 + beta * shifted 3)).getD (j / 64) 0 =
      (eqKernel (p.extract 6 p.size)).getD (j / 64) 0 +
        beta * ((eqKernel (p.extract 6 p.size)).getD
          (Verifier.keccakAlong (64 * (j / 64)) 4 / 64) 0 +
          beta * (eqKernel (p.extract 6 p.size)).getD
            (Verifier.keccakAlong (64 * (j / 64)) 3 / 64) 0) := by
    simp [Array.getD_eq_getD_getElem?, hj]
  rw [hlane]
  simp only [EW.toE_add, EW.toE_mul, toE_getD, toList_map_eqKernel, toList_extract_zero,
    toList_extract_size, List.map_take, List.map_drop, eqKernel_lane_slice (p.toList.map EW.toE),
    (along_lane_slice j 4).1, (along_lane_slice j 4).2,
    (along_lane_slice j 3).1, (along_lane_slice j 3).2]
  ring

end NativeVm.Equiv.Keccak
