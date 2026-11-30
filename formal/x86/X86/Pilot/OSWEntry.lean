module

public import X86.Pilot.OSWModel
public import X86.Pilot.OSWWalks
public import X86.Code.F.Multilinear_eq_table_522dbc3e
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: the stack's numbers

`geo`: the window, the frame; `win_part`, `win_apart`: parts of the window; `pv_eval`, `ult_nat`, `ofN`: values.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

def eqL : Label := X86.Code.F.Multilinear_eq_table_522dbc3e.sym

theorem fr_eq (D : Nat) : fr D = D + 880 := rfl

/-- `pack_vars`: `n_log - 4`. -/
theorem pv_eval {x : BitVec 64} (h : 4 ≤ x.toNat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) x = BitVec.ofNat 64 (x.toNat - 4) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

theorem ofN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by simp

theorem shl4 (a : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

section
variable [AllocModel]

/-- The numbers of the stack. -/
theorem geo {D : Nat} {m : MachineData} (hs : Stk (fr D) m) :
    stack + fr D ≤ (rspOf m).toNat ∧ (W (fr D) m).toNat = (rspOf m).toNat - (stack + fr D) ∧
      (B m).toNat = (rspOf m).toNat - 144 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := hs.sp
  have h2 := hs.wNw
  obtain ⟨hW, -⟩ := hs.nat
  have e := fr_eq D
  have hB : (B m).toNat = (rspOf m).toNat - 144 := toNat_below (by omega)
  unfold NoWrap at h2
  exact ⟨h1, hW, hB, by omega_only [h1, h2, hW]⟩

/-- A part of the window: mapped in any memory keeping the entry's, not wrapping. -/
theorem win_part {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64}
    {n : Nat} (h1 : (W (fr D) m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨h0, hW, -, -⟩ := geo hs
  exact part_ok hs.wMap hs.wNw hk h1 (by omega_only [h0, hW, h2])

/-- A range apart from the window is apart from a part of it. -/
theorem win_apart {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {a b : BitVec 64} {n k : Nat}
    (ha : Apart a n (W (fr D) m) (stack + fr D + 8)) (h1 : (W (fr D) m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) : Apart a n b k := by
  obtain ⟨h0, hW, -, -⟩ := geo hs
  unfold Apart at ha ⊢
  omega_only [h0, hW, ha, h1, h2]

end

end

end X86.Pilot.OSW
