/-
  Rv64mc.Proof.Whir.ExtRowW.Model

  `Model.extRowRust` as `ext_row`'s copy loop builds it, a pair at a time: the first `t + 1` pairs are the first `t`
  and the next (`take_succ`), and the full pairs of a row are all of its value (`take_half`); as the limbs the buffer
  holds (`ev`, `ev_succ`).

  ## Main definitions

  * `ev`

  ## Main results

  * `take_succ`, `take_half`, `length_extRowRust`, `ev_succ`, `length_ev`
-/

import Rv64mc.Model.Whir
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Whir.ExtRowW

/-- **The next pair**: `ws[2 t]`, `ws[2 t + 1]` as an `E`. -/
theorem take_succ : ∀ (t : Nat) (ws : List (BitVec 64)) (h : 2 * t + 1 < ws.length),
    Model.extRowRust (ws.take (2 * (t + 1))) =
      Model.extRowRust (ws.take (2 * t)) ++ [Model.ofLimbsW (ws[2 * t], ws[2 * t + 1])]
  | 0, a :: b :: rest, _ => by simp [Model.extRowRust]
  | t + 1, a :: b :: rest, h => by
    have h' : 2 * t + 1 < rest.length := by simp at h; omega
    have e1 : (a :: b :: rest).take (2 * (t + 1 + 1)) = a :: b :: rest.take (2 * (t + 1)) := by
      rw [show 2 * (t + 1 + 1) = 2 * (t + 1) + 1 + 1 by omega]; rfl
    have e2 : (a :: b :: rest).take (2 * (t + 1)) = a :: b :: rest.take (2 * t) := by
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega]; rfl
    have e3 : (a :: b :: rest)[2 * (t + 1)] = rest[2 * t] := by
      simp only [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, List.getElem_cons_succ]
    have e4 : (a :: b :: rest)[2 * (t + 1) + 1] = rest[2 * t + 1] := by
      simp only [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by omega, List.getElem_cons_succ]
    rw [e1, e2, e3, e4, Model.extRowRust, Model.extRowRust, take_succ t rest h', List.cons_append]
  | _, [], h => by simp at h
  | _, [_], h => by simp at h

/-- **The full pairs** are the whole value: the odd word left over is dropped. -/
theorem take_half : ∀ (ws : List (BitVec 64)), Model.extRowRust (ws.take (2 * (ws.length / 2))) = Model.extRowRust ws
  | a :: b :: rest => by
    rw [show 2 * ((a :: b :: rest).length / 2) = 2 * (rest.length / 2) + 2 by simp; omega, List.take_succ_cons,
      List.take_succ_cons, Model.extRowRust, Model.extRowRust, take_half rest]
  | [] => rfl
  | [_] => by simp [Model.extRowRust]

theorem length_extRowRust : ∀ (ws : List (BitVec 64)), (Model.extRowRust ws).length = ws.length / 2
  | a :: b :: rest => by
    rw [Model.extRowRust, List.length_cons, length_extRowRust rest]; simp; omega
  | [] => rfl
  | [_] => by simp [Model.extRowRust]

/-- The limbs of the first `t` pairs of `ws`: what the buffer holds after `t` passes. -/
def ev (ws : List (BitVec 64)) (t : Nat) : List (BitVec 64 × BitVec 64) :=
  (Model.extRowRust (ws.take (2 * t))).map Model.limbs

theorem ev_succ {ws : List (BitVec 64)} {t : Nat} (h : 2 * t + 1 < ws.length) :
    ev ws (t + 1) = ev ws t ++ [(ws[2 * t], ws[2 * t + 1])] := by
  rw [ev, ev, take_succ t ws h, List.map_append, List.map_singleton, Model.limbs_ofLimbsW]

theorem length_ev {ws : List (BitVec 64)} {t : Nat} (h : 2 * t ≤ ws.length) : (ev ws t).length = t := by
  rw [ev, List.length_map, length_extRowRust, List.length_take]; omega

end Rv64mc.Proof.Whir.ExtRowW
