module

public import X86.Pilot.HasherModel

/-!
# The hasher's stream

Keccak-256 of a stream does not depend on how it is cut into updates: `updM_append` (two `update`s are one over the
joined input), `updM_nil` (`update` reads only the buffered bytes followed by the input).
-/

namespace X86.Pilot.HasherModel

open X86.Model.Keccak
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-! ## Two `update`s are one -/

theorem laneL_drop (T : List UInt8) (n t j : Nat) : laneL (T.drop (136 * n)) t j = laneL T (n + t) j := by
  unfold laneL
  refine congrArg (fun l => BitVec.ofNat 64 (Nat.ofBytes l)) (List.map_congr_left fun u _ => ?_)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 136 * n + (136 * t + 8 * j + u) = 136 * (n + t) + 8 * j + u by omega]

theorem absorbL_drop (S : KeccakState) (T : List UInt8) (n : Nat) :
    ∀ t, absorbL (absorbL S T n) (T.drop (136 * n)) t = absorbL S T (n + t)
  | 0 => rfl
  | t + 1 => by
    show keccakF1600 (xorBlock (absorbL (absorbL S T n) (T.drop (136 * n)) t) (laneL (T.drop (136 * n)) t)) =
      keccakF1600 (xorBlock (absorbL S T (n + t)) (laneL T (n + t)))
    rw [absorbL_drop S T n t, show laneL (T.drop (136 * n)) t = laneL T (n + t) from funext fun j => laneL_drop T n t j]

theorem absorbL_prefix (S : KeccakState) (T D : List UInt8) :
    ∀ t, 136 * t ≤ T.length → absorbL S (T ++ D) t = absorbL S T t
  | 0, _ => rfl
  | t + 1, h => by
    show keccakF1600 (xorBlock (absorbL S (T ++ D) t) (laneL (T ++ D) t)) =
      keccakF1600 (xorBlock (absorbL S T t) (laneL T t))
    rw [absorbL_prefix S T D t (by omega)]
    refine congrArg keccakF1600 (xorBlock_congr fun j hj => ?_)
    unfold laneL
    refine congrArg (fun l => BitVec.ofNat 64 (Nat.ofBytes l)) (List.map_congr_left fun u hu => ?_)
    have hu' := List.mem_range.mp hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- `update(D1)` then `update(D2)` is `update(D1 ++ D2)`. -/
theorem updM_append (S : KeccakState) (bs D1 D2 : List UInt8) :
    updM (updM S bs D1).1 (updM S bs D1).2 D2 = updM S bs (D1 ++ D2) := by
  have hq := Nat.div_mul_le_self (bs ++ D1).length 136
  have hT : bs ++ (D1 ++ D2) = (bs ++ D1) ++ D2 := (List.append_assoc _ _ _).symm
  have h1 : (bs ++ D1).drop (136 * ((bs ++ D1).length / 136)) ++ D2 =
      ((bs ++ D1) ++ D2).drop (136 * ((bs ++ D1).length / 136)) :=
    (List.drop_append_of_le_length (by omega)).symm
  have hl : (((bs ++ D1) ++ D2).drop (136 * ((bs ++ D1).length / 136))).length / 136 =
      ((bs ++ D1) ++ D2).length / 136 - (bs ++ D1).length / 136 := by
    rw [List.length_drop, List.length_append]
    omega
  have hq2 : ((bs ++ D1) ++ D2).length / 136 = (bs ++ D1).length / 136 +
      (((bs ++ D1) ++ D2).length / 136 - (bs ++ D1).length / 136) := by
    rw [List.length_append]
    omega
  unfold updM
  dsimp only
  rw [h1, hl, hT, ← absorbL_prefix S (bs ++ D1) D2 _ (by omega), absorbL_drop, ← hq2, List.drop_drop,
    show 136 * ((bs ++ D1).length / 136) + 136 * (((bs ++ D1) ++ D2).length / 136 - (bs ++ D1).length / 136) =
      136 * (((bs ++ D1) ++ D2).length / 136) by omega]

/-- `update` reads only the stream `bs ++ D`. -/
theorem updM_nil (S : KeccakState) (bs D : List UInt8) : updM S bs D = updM S [] (bs ++ D) := by
  unfold updM
  rw [List.nil_append]

end

end X86.Pilot.HasherModel
