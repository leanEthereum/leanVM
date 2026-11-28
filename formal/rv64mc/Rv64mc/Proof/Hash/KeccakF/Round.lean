/-
  Rv64mc.Proof.Hash.KeccakF.Round

  `Model.keccakRoundRust` in the stages `keccak_f`'s code computes them: θ (`thetaR`, the lanes it stores before the
  `π` loop), ρ and π (`piR`, the array the `π` loop fills), χ (`chiR`), then ι (`round_eq`). Over 25 lanes each
  stage is a list of explicit lanes (`thetaR_eq`, `piR_eq`, `chiR_eq`), so that a lane of the code is matched with one
  of the Model's.

  ## Main definitions

  * `thetaR`, `piR`, `chiR`, `cR`, `dR`

  ## Main results

  * `round_eq`, `thetaR_eq`, `piR_eq`, `chiR_eq`, `eq_lanes`
-/

import Rv64mc.Model.Hash

namespace Rv64mc.Proof.Hash.KeccakF

open Rv64mc.Model

/-- θ: each lane XORed with its column's `d`. -/
def thetaR (a : List (BitVec 64)) : List (BitVec 64) :=
  let c := (List.range 5).map fun x ↦
    a.getD x 0 ^^^ a.getD (x + 5) 0 ^^^ a.getD (x + 10) 0 ^^^ a.getD (x + 15) 0 ^^^
      a.getD (x + 20) 0
  let d := (List.range 5).map fun x ↦
    c.getD ((x + 4) % 5) 0 ^^^ (c.getD ((x + 1) % 5) 0).rotateLeft 1
  (List.range 5).foldl (fun a y ↦ (List.range 5).foldl
    (fun a x ↦ a.set (5 * y + x) (a.getD (5 * y + x) 0 ^^^ d.getD x 0)) a) a

/-- ρ and π: lane `i` rotated into `b[π i]`. -/
def piR (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).foldl (fun b i ↦
    b.set (keccakPiRust.getD i 0) ((a.getD i 0).rotateLeft (keccakRhoRust.getD i 0)))
    (List.replicate 25 0)

/-- χ, row by row from `b`, into `a`. -/
def chiR (b a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 5).foldl (fun a y ↦ (List.range 5).foldl
    (fun a x ↦ a.set (5 * y + x) (b.getD (5 * y + x) 0 ^^^
      (~~~ b.getD (5 * y + (x + 1) % 5) 0 &&& b.getD (5 * y + (x + 2) % 5) 0))) a) a

/-- **A round is θ, then ρ and π, then χ, then ι.** -/
theorem round_eq (a : List (BitVec 64)) (rc : BitVec 64) :
    keccakRoundRust a rc =
      (chiR (piR (thetaR a)) (thetaR a)).set 0 ((chiR (piR (thetaR a)) (thetaR a)).getD 0 0 ^^^ rc) := rfl

/-- A column's parity. -/
def cR (a : List (BitVec 64)) (x : Nat) : BitVec 64 :=
  a.getD x 0 ^^^ a.getD (x + 5) 0 ^^^ a.getD (x + 10) 0 ^^^ a.getD (x + 15) 0 ^^^ a.getD (x + 20) 0

/-- θ's `d` of column `x`. -/
def dR (a : List (BitVec 64)) (x : Nat) : BitVec 64 := cR a ((x + 4) % 5) ^^^ (cR a ((x + 1) % 5)).rotateLeft 1

/-- The lane indices. -/
abbrev R25 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

/-- A list of 25 lanes is its lanes. -/
theorem eq_lanes (a : List (BitVec 64)) (h : a.length = 25) :
    a = [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0, a.getD 4 0, a.getD 5 0, a.getD 6 0, a.getD 7 0, a.getD 8 0,
      a.getD 9 0, a.getD 10 0, a.getD 11 0, a.getD 12 0, a.getD 13 0, a.getD 14 0, a.getD 15 0, a.getD 16 0,
      a.getD 17 0, a.getD 18 0, a.getD 19 0, a.getD 20 0, a.getD 21 0, a.getD 22 0, a.getD 23 0, a.getD 24 0] := by
  match a, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

set_option maxRecDepth 4000 in
/-- θ over 25 lanes. -/
theorem thetaR_eq {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 :
    BitVec 64} {a : List (BitVec 64)}
    (ha : a = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16,
      t17, t18, t19, t20, t21, t22, t23, t24]) :
    thetaR a = R25.map fun j => a.getD j 0 ^^^ dR a (j % 5) := by
  subst ha
  simp only [thetaR, dR, cR, show List.range 5 = [0, 1, 2, 3, 4] from rfl, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, R25]

set_option maxRecDepth 4000 in
/-- ρ and π over 25 lanes. -/
theorem piR_eq {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 :
    BitVec 64} {a : List (BitVec 64)}
    (ha : a = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16,
      t17, t18, t19, t20, t21, t22, t23, t24]) :
    piR a =
      [t0.rotateLeft 0, t6.rotateLeft 44, t12.rotateLeft 43, t18.rotateLeft 21, t24.rotateLeft 14, t3.rotateLeft 28,
        t9.rotateLeft 20, t10.rotateLeft 3, t16.rotateLeft 45, t22.rotateLeft 61, t1.rotateLeft 1, t7.rotateLeft 6,
        t13.rotateLeft 25, t19.rotateLeft 8, t20.rotateLeft 18, t4.rotateLeft 27, t5.rotateLeft 36,
        t11.rotateLeft 10, t17.rotateLeft 15, t23.rotateLeft 56, t2.rotateLeft 62, t8.rotateLeft 55,
        t14.rotateLeft 39, t15.rotateLeft 41, t21.rotateLeft 2] := by
  subst ha
  simp only [piR, keccakPiRust, keccakRhoRust, show List.range 25 = R25 from rfl, List.foldl_cons, List.foldl_nil,
    List.getD_cons_succ, List.getD_cons_zero, List.replicate_succ, List.replicate_zero, List.set_cons_succ,
    List.set_cons_zero]

set_option maxRecDepth 4000 in
/-- χ over 25 lanes, from `b` into any 25 lanes. -/
theorem chiR_eq (b : List (BitVec 64)) {a : List (BitVec 64)} (ha : a.length = 25) :
    chiR b a =
      R25.map fun j => b.getD j 0 ^^^
      (~~~ b.getD (5 * (j / 5) + (j % 5 + 1) % 5) 0 &&& b.getD (5 * (j / 5) + (j % 5 + 2) % 5) 0) := by
  rw [eq_lanes a ha]
  simp only [chiR, show List.range 5 = [0, 1, 2, 3, 4] from rfl, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceMod, Nat.reduceDiv, R25]

/-- Lane `j` of θ. -/
theorem thetaR_lane {a : List (BitVec 64)} (ha : a.length = 25) {j : Nat} (hj : j < 25) :
    (thetaR a).getD j 0 = a.getD j 0 ^^^ dR a (j % 5) := by
  rw [thetaR_eq (eq_lanes a ha)]
  interval_cases j <;> rfl

/-- Lane `j` of χ. -/
theorem chiR_lane (b : List (BitVec 64)) {a : List (BitVec 64)} (ha : a.length = 25) {j : Nat} (hj : j < 25) :
    (chiR b a).getD j 0 = b.getD j 0 ^^^
      (~~~ b.getD (5 * (j / 5) + (j % 5 + 1) % 5) 0 &&& b.getD (5 * (j / 5) + (j % 5 + 2) % 5) 0) := by
  rw [chiR_eq b ha]
  interval_cases j <;> rfl

theorem length_thetaR {a : List (BitVec 64)} (ha : a.length = 25) : (thetaR a).length = 25 := by
  rw [thetaR_eq (eq_lanes a ha)]; rfl

theorem length_chiR (b : List (BitVec 64)) {a : List (BitVec 64)} (ha : a.length = 25) : (chiR b a).length = 25 := by
  rw [chiR_eq b ha]; rfl

/-- A round keeps 25 lanes. -/
theorem length_round {a : List (BitVec 64)} (ha : a.length = 25) (rc : BitVec 64) :
    (keccakRoundRust a rc).length = 25 := by
  rw [round_eq, List.length_set, length_chiR _ (length_thetaR ha)]

/-- A rotation by one, as the code computes it. -/
theorem rotl1 (x : BitVec 64) : x.rotateLeft 1 = x <<< 1 ||| x >>> 63 := by
  rw [BitVec.rotateLeft_def]

theorem xor_left_comm (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

/-- `π`'s inverse: the lane each array entry comes from. -/
def piInv : List Nat := [0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21]

theorem pi_piInv : ∀ q < 25, keccakPiRust.getD (piInv.getD q 0) 0 = q := by decide

theorem piInv_lt : ∀ q < 25, piInv.getD q 0 < 25 := by decide

/-- Entry `q` of the array `ρ` and `π` fill. -/
theorem piR_getD {a : List (BitVec 64)} (ha : a.length = 25) {q : Nat} (hq : q < 25) :
    (piR a).getD q 0 = (a.getD (piInv.getD q 0) 0).rotateLeft (keccakRhoRust.getD (piInv.getD q 0) 0) := by
  rw [piR_eq (eq_lanes a ha)]
  interval_cases q <;> rfl

/-- Lane `j` of a round: χ of the array, and for lane `0` the round constant. -/
theorem round_getD {a : List (BitVec 64)} (ha : a.length = 25) (rc : BitVec 64) {j : Nat} (hj : j < 25) :
    (keccakRoundRust a rc).getD j 0 =
      if j = 0 then ((piR (thetaR a)).getD 0 0 ^^^ (~~~ (piR (thetaR a)).getD 1 0 &&& (piR (thetaR a)).getD 2 0)) ^^^ rc
      else (piR (thetaR a)).getD j 0 ^^^ (~~~ (piR (thetaR a)).getD (5 * (j / 5) + (j % 5 + 1) % 5) 0 &&&
        (piR (thetaR a)).getD (5 * (j / 5) + (j % 5 + 2) % 5) 0) := by
  have hl := length_chiR (piR (thetaR a)) (length_thetaR ha)
  rw [round_eq]
  split
  · subst j
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
      chiR_lane _ (length_thetaR ha) (by decide)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      chiR_lane _ (length_thetaR ha) hj]

/-- A complemented XOR, as the code computes `!x`. -/
theorem xor_allOnes (x : BitVec 64) : x ^^^ 18446744073709551615#64 = ~~~ x := by
  rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]

end Rv64mc.Proof.Hash.KeccakF
