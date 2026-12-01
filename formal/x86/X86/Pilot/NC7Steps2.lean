module

public import X86.Pilot.NC7Steps1
public import X86.Pilot.NC7Conds

/-!
# `New_call_7`'s prologue

The pushes, the stack probe and the closure's words into the frame (`wE`): the first task's head (58), or the exit
(593) for an empty range.
-/

namespace X86.Pilot.NC7Steps2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1

@[expose] public section

theorem shl_eq (x : BitVec 64) {k : Nat} (hk : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, hk]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mul_comm]

theorem mul_eq (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    BinOp.apply .mul .W64 x (BitVec.ofNat 64 c) = BitVec.ofNat 64 (c * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [Nat.mul_comm]

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem g_wb [AllocModel] (m : MachineData) : G m = WB m + BitVec.ofNat 64 WIN := by
  unfold G WB
  bv_omega

theorem g_rsp (m : MachineData) : G m + BitVec.ofNat 64 41712 = rspOf m := BitVec.sub_add_cancel _ _

variable [XHostV] [AllocModel]

/-- A range apart from the frame and windows is apart from the frame. -/
theorem apartG {m : MachineData} (hpre : Pre m) {q : BitVec 64} {n : Nat} (h : Apart (WB m) (WIN + 41720) q n)
    (hq : NoWrap q n) (hn : 0 < n) : Apart (G m) 41720 q n := by
  rw [g_wb]
  exact (h.symm.part hq hpre.fNw (o := WIN) (m := 41720) (Nat.le_refl _) hn (by decide)).symm

/-- The frame's bytes from 8 are the windows'. -/
theorem fr_in {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (G m + BitVec.ofNat 64 8) (41712 - 8) p) :
    InRange (WB m) (WIN + 41712) p := by
  have hn := hpre.fNw
  unfold NoWrap at hn
  have e : (G m).toNat = (WB m).toNat + WIN := by rw [g_wb, toNat_add_ofNat _ _ (by omega)]
  have hG8 := toNat_add_ofNat (G m) 8
  have hi1 := @inRange_iff (G m + BitVec.ofNat 64 8) p 41704
  have hi2 := @inRange_iff (WB m) p (WIN + 41712)
  rw [show 41712 - 8 = 41704 from rfl] at h
  generalize (G m + BitVec.ofNat 64 8).toNat = a8 at *
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize p.toNat = q at *
  simp only [← Nat.add_assoc] at hn hi1 hi2 h ⊢
  have h8 : a8 = a + 8 := hG8 (by omega)
  subst h8
  exact (hi2 (by omega)).mpr (by have := (hi1 (by omega)).mp h; omega)

end

end X86.Pilot.NC7Steps2
