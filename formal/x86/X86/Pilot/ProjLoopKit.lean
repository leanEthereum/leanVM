module

public import X86.Pilot.ProjLoop
public import X86.Pilot.ProjCuts
public import X86.Pilot.ProjWalks
public import X86.Code.F.Project_97fe86b2
public import X86.Sym

/-!
# `Terms::project`: what the loops keep

Since `A92` only the rows were written: the parts' bytes (`lm_pb`) and the array's words (`lm_cap`, `lm_ptr`, `lm_len`)
as at `d0`, the registry as at `d0` (`lm_live`); the task's sequence below `n_sequences` (`seq_lt`); a shift by 4
(`shl4`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

theorem shl4 (q : BitVec 64) (x : Nat) :
    BinOp.apply .add .W64 q (BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4)) =
      q + BitVec.ofNat 64 (16 * x) := by
  simp only [BinOp.apply, shiftCount, shiftMask, low_W64, ext_W64]
  rw [show (low .W8 (BitVec.ofNat 64 4)).toNat &&& 63 = 4 from rfl, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
  omega

theorem seq_lt {m : MachineData} {t : Nat} (ht : t < tot m) : t / nR m < nSeq m := by
  have := nR_pos m
  unfold tot at ht
  exact (Nat.div_lt_iff_lt_mul this).mpr (by rw [Nat.mul_comm]; exact ht)

theorem seq_row {m : MachineData} {t : Nat} (ht : t < tot m) : t / nR m * row m + row m ≤ nSeq m * row m := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (seq_lt ht)

section
variable [AllocModel]

/-- A rows' byte is no part's. -/
theorem rows_npb {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} (hR : RowsB m p c q d0) {a : BitVec 64}
    (ha : PB m d0 p a) : ¬InRange q (16 * (nSeq m * row m)) a := fun hin => by
  by_cases hc : c = 0
  · have := hR.cap
    have h0 : c.toNat = 0 := by rw [hc]; rfl
    have : nSeq m * row m = 0 := by omega
    rw [this] at hin
    exact absurd hin (by unfold InRange; omega)
  · exact hR.npb hc a ha (InRange.mono hin (by have := hR.cap; omega))

theorem lm_pb {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {d : MachineData} (hR : RowsB m p c q d0)
    (hlm : LM m c q d0 d) {a : BitVec 64} (ha : PB m d0 p a) : d.dmem.get? a = d0.get? a :=
  hlm.same a (rows_npb hR ha)

/-- The array's words, as at `d0`. -/
theorem lm_word {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {d : MachineData}
    (hP : Parts X m d0 p) (hR : RowsB m p c q d0) (hlm : LM m c q d0 d) {b o : Nat} (hb : b < tot m)
    (ho : o + 8 ≤ 24) : word d.dmem (p + BitVec.ofNat 64 (24 * b + o)) = word d0 (p + BitVec.ofNat 64 (24 * b + o)) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    exact lm_pb hR hlm (pb_arr (hP.arr (by omega)).2.1.1 hb (by omega))

/-- The rows' buffer is apart from the registry. -/
theorem rows_reg {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} (hR : RowsB m p c q d0) {i : Nat}
    (hi : i < size) : ¬InRange q (16 * (nSeq m * row m)) (base + BitVec.ofNat 64 i) := fun hin => by
  by_cases hc : c = 0
  · have := hR.cap
    have h0 : c.toNat = 0 := by rw [hc]; rfl
    have : nSeq m * row m = 0 := by omega
    rw [this] at hin
    exact absurd hin (by unfold InRange; omega)
  · obtain ⟨-, hF, -⟩ := hR.blk hc
    exact not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi (InRange.mono hin (by have := hR.cap; omega))

theorem lm_live {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {d : MachineData} (hR : RowsB m p c q d0)
    (hlm : LM m c q d0 d) : ∀ a, live d.dmem a = live d0 a :=
  live_eq hlm.same fun _ hi => rows_reg hR hi

end

end

end X86.Pilot.Proj
