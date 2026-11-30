module

public import X86.Pilot.LeafBalanceDispVals

/-!
# `prove_balance`: the pass's tasks' groups and blocks as numbers

`grpOf`: a group of the pass's task (`Grp (dv d1)`) lies in its tree's spare buffer, at chunk `task` (`task` below the
count) and group `j` of it; `blkOf`: block `b`'s tasks `mx b / blocks` to `mx (b + 1) / blocks`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Cfg X86.Pilot.PushKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model

@[expose] public section

theorem and_mask10 {n : Nat} (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 1024) = 1024 * (n / 1024) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : 2 ^ 64 - 1024 = (2 ^ 54 - 1) <<< 10 := by decide
  have e2 : 1024 * (n / 1024) = (n >>> 10) <<< 10 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.testBit_and, e1, e2, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases h : 10 ≤ i
  · have e3 : 10 + (i - 10) = i := by omega
    rw [e3]
    by_cases h2 : i < 64
    · simp [h, show i - 10 < 54 by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h, this]
  · simp [h]

theorem widN_ge (L : LSt) : 64 ≤ widN L ∧ widN L ≤ 65472 := by
  have := chunkN_le (grps L 3); unfold widN; omega

/-- The count of chunks, at most the length over 64 (rounded up). -/
theorem cnt_le (L : LSt) (t : Nat) : cntN L t ≤ (spLen L t + widN L - 1) / 64 :=
  Nat.div_le_div_left (widN_ge L).1 (by decide)

/-- A chunk before the count starts inside the buffer. -/
theorem task_lt {L : LSt} {t task : Nat} (h : task < cntN L t) : widN L * task < spLen L t := by
  have hw := (widN_ge L).1
  have h1 : (task + 1) * widN L ≤ spLen L t + widN L - 1 := (Nat.le_div_iff_mul_le (by omega)).mp h
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h1
  omega

theorem mx_lt {L : LSt} (hn : ∀ t < 3, spLen L t < 2 ^ 58 + 128) : mxN L < 2 ^ 53 := by
  have hw := (widN_ge L).2
  have c0 := cnt_le L 0
  have c1 := cnt_le L 1
  have c2 := cnt_le L 2
  have n0 := hn 0 (by decide)
  have n1 := hn 1 (by decide)
  have n2 := hn 2 (by decide)
  have d0 : (spLen L 0 + widN L - 1) / 64 < 2 ^ 53 := by omega
  have d1 : (spLen L 1 + widN L - 1) / 64 < 2 ^ 53 := by omega
  have d2 : (spLen L 2 + widN L - 1) / 64 < 2 ^ 53 := by omega
  unfold mxN; omega

section
variable {m : MachineData} {point : List V} {j : Nat} {L : LSt} {p : BitVec 64} {d0 d1 : MachineData}

/-- **Block `b`'s tasks.** -/
theorem blkOf (hv : DV m point j L p d0 d1) (hn : ∀ t < 3, spLen L t < 2 ^ 58 + 128) {b : Nat} (hb : b ≤ 128) :
    bLo (dv d1) b = mxN L * b / blkN L := by
  have hm := mx_lt hn
  have hbl : blkN L ≤ 128 := by unfold blkN; omega
  unfold bLo
  rw [hv.nt, hv.nbl, ← BitVec.ofNat_mul, BitVec.toNat_udiv, lt64 (by
    have : mxN L * b ≤ mxN L * 128 := Nat.mul_le_mul_left _ hb
    omega), lt64 (by omega)]

/-- **A group of the pass's task**: in its tree's spare buffer, chunk `task`, group `j'`. -/
theorem grpOf (hv : DV m point j L p d0 d1) (hn : ∀ t < 3, spLen L t < 2 ^ 58 + 128) {b task t j' : Nat}
    (hg : Grp (dv d1) b task t j') :
    t < 3 ∧ b < blkN L ∧ task < cntN L t ∧ widN L * task + 64 * (j' + 1) ≤ spLen L t ∧ 64 * (j' + 1) ≤ widN L ∧
      grA (dv d1) t task j' =
        ptrAt d0.dmem (fa m (544 + 24 * t)) + BitVec.ofNat 64 (16 * (widN L * task) + 1024 * j') := by
  obtain ⟨-, hbe, -, -, ht, hj⟩ := hg
  have heO : eOf (dv d1) = blkN L := by
    unfold eOf; rw [dv_rdx, hv.n, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show blkN L < 2 ^ 64 by unfold blkN; omega)
  rw [heO] at hbe
  obtain ⟨v0, v8, v16, v24⟩ := hv.vw t ht
  have hs := hn t ht
  have hw := widN_ge L
  have hc : (vw (dv d1) t 24).toNat = cntN L t := by
    rw [v24, lt64 (by have := cnt_le L t; omega)]
  -- past the count a chunk has no group
  have hlt : task < cntN L t := by
    refine Classical.byContradiction fun hc' => ?_
    have e : chN (dv d1) t task = 0 := by unfold chN; rw [hc]; simp [hc']
    unfold nGr at hj
    rw [e] at hj
    simp at hj
  have hwt := task_lt hlt
  have hrem : chRem (dv d1) t task = BitVec.ofNat 64 (spLen L t - widN L * task) := by
    unfold chRem
    rw [v16, v8, ← BitVec.ofNat_mul]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, lt64 (show widN L * task < 2 ^ 64 by omega), lt64 (show spLen L t < 2 ^ 64 by omega),
      lt64 (show spLen L t - widN L * task < 2 ^ 64 by omega)]
    omega
  have hchN : chN (dv d1) t task = BitVec.ofNat 64 (min (widN L) (spLen L t - widN L * task)) := by
    unfold chN
    rw [hc, hrem, v8]
    by_cases h1 : widN L < spLen L t - widN L * task
    · simp only [hlt, ↓reduceIte, BitVec.lt_def, lt64 (show widN L < 2 ^ 64 by omega),
        lt64 (show spLen L t - widN L * task < 2 ^ 64 by omega), h1, Nat.min_eq_left (Nat.le_of_lt h1)]
    · simp only [hlt, ↓reduceIte, BitVec.lt_def, lt64 (show widN L < 2 ^ 64 by omega),
        lt64 (show spLen L t - widN L * task < 2 ^ 64 by omega), h1, Nat.min_eq_right (Nat.le_of_not_lt h1)]
  have hng : nGr (dv d1) t task = min (widN L) (spLen L t - widN L * task) / 64 := by
    unfold nGr
    rw [hchN]
    have e : (BitVec.ofNat 64 (min (widN L) (spLen L t - widN L * task)) <<< 4 &&&
        BitVec.ofNat 64 (2 ^ 64 - 1024)).toNat = 1024 * (16 * min (widN L) (spLen L t - widN L * task) / 1024) := by
      rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, lt64 (show min (widN L) (spLen L t - widN L * task) < 2 ^ 64 by
        omega), lt64 (show 2 ^ 64 - 1024 < 2 ^ 64 by decide), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show min (widN L) (spLen L t - widN L * task) * 2 ^ 4 < 2 ^ 64 by omega),
        and_mask10 (by omega)]
      congr 1
      omega
    rw [e]
    omega
  rw [hng] at hj
  refine ⟨ht, hbe, hlt, by omega, by omega, ?_⟩
  unfold grA chP
  rw [hc]
  simp only [hlt, ↓reduceIte]
  rw [v0, v8, ← BitVec.ofNat_mul, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hb1 : widN L * task * 2 ^ 4 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, lt64 (show widN L * task < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hb1, lt64 (show 1024 * j' < 2 ^ 64 by omega),
    lt64 (show 16 * (widN L * task) + 1024 * j' < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end

end

end X86.Pilot.LeafBalanceRound
