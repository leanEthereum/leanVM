module

public import X86.Pilot.IsaFromStoreLast

/-!
# `Program::from`: `fiat_shamir_iv`'s vector

From the call `malloc(9)` (`AtM`): the block holding `TAG`, the vector `Vec { cap: 9, ptr, len: 9 }` at 280, the IV's
place `out + 128` at 64, the IV loop's head at word 0 (`AtV`), `ByteVecKit.Mid` over `vm m d`, `d` the memory at the
call. `ivBytes`, `ivVec`, `ivWords`, `ivFr`: the vector, the caller's words and the frame after the walk.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From_3aa22174

@[expose] public section

theorem G_c : G.c = 440 := rfl

section
variable [AllocModel] [XHostV]

theorem wcN {m d : MachineData} (hpre : Pre m) : (Wc G (vm m d)).toNat = (rspOf m).toNat - (stack + 696) := by
  have h0 := hpre.sp
  exact toNat_below (by show stack + 440 + 256 ≤ (rspOf m).toNat; omega_only [h0])

/-- `ByteVecKit`'s window over `vm m d`, inside the stack. -/
theorem winV {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d) :
    Win G (vm m d) := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have h0 := g.h0
  have e0 := g.e0
  have kg := hpre.kG
  unfold Apart at kg
  have hW := wcN (d := d) hpre
  obtain ⟨wm, wn⟩ := part_ok hpre.kMap hpre.kNw hM.cf.kept (b := Wc G (vm m d)) (n := stack + 440 + 264)
    (by omega_only [hW, hK, h0]) (by omega_only [hW, hK, h0, e0])
  exact ⟨by decide, by decide, by show stack + 440 + 256 ≤ (rspOf m).toNat; omega_only [h0], hpre.al, wm, wn,
    by unfold Apart; omega_only [hW, hK, h0, kg, G_c], hM.cf.df.trans hpre.df⟩

omit [AllocModel] in
omit [XHostV] in
omit [AllocModel] [XHostV] in
/-- `16 n << 3`. -/
theorem shl3 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (16 * n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (128 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show 16 * n % 2 ^ 64 * 2 ^ 3 % 2 ^ 64 = 128 * n % 2 ^ 64
  omega_only []

end

end

end X86.Pilot.IsaFrom
