/-
  Rv64mc.Proof.Hash.XorBlockLanes

  What `xor_block`'s proof needs of `Model.xorBlockRust` and of the compiled byte assembly: lane `k` of the result
  (`getElem_xorBlockRust`), and a doubleword the code assembles from eight byte loads, by shifts and ORs in any
  grouping, as `Model.fromLeBytes` of the eight bytes (`fromLeBytes_eight`, then `asm` to normalize the grouping).

  ## Main results

  * `getElem_xorBlockRust`, `length_xorBlockRust`, `fromLeBytes_eight`
-/

import Rv64mc.Model.Hash

namespace Rv64mc.Proof.Hash.XorBlockLanes

open Rv64mc.Model

theorem getElem?_foldl_xor (G : ℕ → BitVec 64) (l : List (BitVec 64)) :
    ∀ (n j : ℕ), ((List.range n).foldl (fun s i ↦ s.set i (s.getD i 0 ^^^ G i)) l)[j]? =
      l[j]?.map fun x ↦ if j < n then x ^^^ G j else x
  | 0, j => by simp
  | n + 1, j => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hj : j = n
    · subst hj
      rw [List.getElem?_set_self', List.getD_eq_getElem?_getD, getElem?_foldl_xor G l j j]
      cases l[j]? <;> simp
    · rw [List.getElem?_set_ne (Ne.symm hj), getElem?_foldl_xor G l n j]
      cases l[j]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some]
        congr 1
        by_cases h : j < n
        · simp [h, show j < n + 1 by omega]
        · simp [h, show ¬ j < n + 1 by omega]

theorem length_foldl_xor (G : ℕ → BitVec 64) (l : List (BitVec 64)) (n : ℕ) :
    ((List.range n).foldl (fun s i ↦ s.set i (s.getD i 0 ^^^ G i)) l).length = l.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_set, ih]

theorem length_xorBlockRust (ws : List (BitVec 64)) (bs : List (BitVec 8)) :
    (xorBlockRust ws bs).length = ws.length := length_foldl_xor _ _ _

/-- Lane `k` of `xor_block`'s result. -/
theorem getElem_xorBlockRust (ws : List (BitVec 64)) (bs : List (BitVec 8)) {k : ℕ} (hk : k < ws.length) :
    (xorBlockRust ws bs)[k]'(by rw [length_xorBlockRust]; exact hk) =
      if k < 17 then ws[k] ^^^ fromLeBytes ((bs.drop (8 * k)).take 8) else ws[k] := by
  have h := getElem?_foldl_xor (fun i ↦ fromLeBytes ((bs.drop (8 * i)).take 8)) ws 17 k
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by rw [length_foldl_xor]; exact hk)] at h
  unfold xorBlockRust
  simpa using h

/-- Eight bytes from `8 i` of a list long enough. -/
theorem take_drop_eight (bs : List (BitVec 8)) (i : ℕ) (h : 8 * i + 8 ≤ bs.length) :
    (bs.drop (8 * i)).take 8 = [bs[8 * i], bs[8 * i + 1], bs[8 * i + 2], bs[8 * i + 3], bs[8 * i + 4],
      bs[8 * i + 5], bs[8 * i + 6], bs[8 * i + 7]] := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 _
  have : j < 8 := by simp at h1; omega
  interval_cases j <;> simp

/-- `u64::from_le_bytes` of eight bytes, as shifts and ORs. -/
theorem fromLeBytes_eight (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    fromLeBytes [b0, b1, b2, b3, b4, b5, b6, b7] =
      b0.setWidth 64 ||| b1.setWidth 64 <<< 8 ||| b2.setWidth 64 <<< 16 ||| b3.setWidth 64 <<< 24 |||
        b4.setWidth 64 <<< 32 ||| b5.setWidth 64 <<< 40 ||| b6.setWidth 64 <<< 48 ||| b7.setWidth 64 <<< 56 := by
  simp [fromLeBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]

theorem shl_shl (x : BitVec 64) (a b : ℕ) : x <<< a <<< b = x <<< (a + b) := (BitVec.shiftLeft_add x a b).symm

/-- **The code's assembly of a lane's eight bytes** is `u64::from_le_bytes`. -/
theorem asm8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((BitVec.zeroExtend 64 b7 <<< 24 ||| BitVec.zeroExtend 64 b6 <<< 16 |||
      (BitVec.zeroExtend 64 b5 <<< 8 ||| BitVec.zeroExtend 64 b4)) <<< 32 |||
      (BitVec.zeroExtend 64 b3 <<< 24 ||| BitVec.zeroExtend 64 b2 <<< 16 |||
        (BitVec.zeroExtend 64 b1 <<< 8 ||| BitVec.zeroExtend 64 b0))) =
      fromLeBytes [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [fromLeBytes_eight]
  simp only [BitVec.shiftLeft_or_distrib, shl_shl, Nat.reduceAdd, BitVec.zeroExtend_eq_setWidth]
  simp only [BitVec.or_assoc, BitVec.or_comm]

end Rv64mc.Proof.Hash.XorBlockLanes
