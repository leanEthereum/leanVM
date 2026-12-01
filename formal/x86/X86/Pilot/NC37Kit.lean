module

public import X86.Pilot.NC37Model
public import X86.Cfg.Tac2

/-!
# `induce_basis`' tables task: the frame's geometry

The frame (`B`, region 0, 384 bytes up to the return address's end), the window `Wn` below it, and the writes in the
frame as writes `XT` allows.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem geo {m : MachineData} (hpre : Pre m) :
    stack + 664 ≤ (rspOf m).toNat ∧ (Wn m).toNat = (rspOf m).toNat - (stack + 664) ∧
      (B m).toNat = (rspOf m).toNat - 376 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  have hs0 := hs.sp
  have hw := hs.wNw
  unfold NoWrap at hw
  have e1 : (Wn m).toNat = (rspOf m).toNat - (stack + 664) := toNat_below hs0
  rw [show W 664 m = Wn m from rfl, e1] at hw
  exact ⟨hs0, e1, toNat_below (by omega_only [hs0]), by omega_only [hw, hs0]⟩

/-- A part of the window, the frame and the return address. -/
theorem win_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 664) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨g0, g1, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [show W 664 m = Wn m from rfl]; omega)
    (by rw [show W 664 m = Wn m from rfl]; omega)

theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 384 ∧ NoWrap (B m) 384 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact win_part hpre hk (by omega) (by omega)

theorem apartRG {m : MachineData} (hpre : Pre m) : Apart (B m) 384 base size := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have wG := hpre.stk.wG
  rw [show W 664 m = Wn m from rfl] at wG
  unfold Apart at wG ⊢
  rw [g2]
  rw [g1] at wG
  omega_only [wG, g0, g3]

/-- A byte of a range inside the window's first `L` bytes is a byte of them. -/
theorem inW_sub {m : MachineData} (hpre : Pre m) {L : Nat} (hL : L ≤ stack + 672) {b a : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 664) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat - (stack + 664) + L)
    (h : InRange b n a) : InRange (Wn m) L a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega), g1]
  omega

/-- **Writes in the frame below the return address** are writes `XT` allows, and keep the registry. -/
theorem frame_xt {m : MachineData} (hpre : Pre m) {d d' : DataMem} (b : Nat) {o n : Nat} (hon : o + n ≤ 376)
    (hf : SameOutside d d' (InRange (B m + BitVec.ofNat 64 o) n)) :
    SameOutside d d' (XT m b) ∧ ∀ a, live d' a = live d a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have eo : (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 376 + o := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hon]), g2]
  refine ⟨hf.mono fun a h => .inr (.inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [eo, g0])
    (by omega_only [eo, g0, hon]) h))), MallocKit.live_eq hf fun i hi h => ?_⟩
  have wG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  rw [show W 664 m = Wn m from rfl] at wG
  unfold Apart at wG
  unfold NoWrap at b0
  rw [g1] at wG
  rcases Nat.eq_zero_or_pos n with hn | hn
  · unfold InRange at h
    omega
  rw [inRange_iff (by omega_only [eo, g0, g3, hon]), eo, toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
  omega_only [h, wG, g0, hi, hon]

/-- A read-only input's words through writes `XT` allows. -/
theorem ro_word {m : MachineData} (hpre : Pre m) {d : DataMem} {b : Nat} (hb : b ≤ eOf m)
    (hf : SameOutside m.dmem d (XT m b))
    {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => by
    have hnw := hr.nw
    have hw := hr.w
    have hob := hr.o
    have hg := hr.g
    have b0 := base_nw (self := ‹AllocModel›)
    have hm := hr.map (o + j) (by omega)
    have onw := hpre.oNw
    have wnw := hpre.stk.wNw
    rw [show W 664 m = Wn m from rfl] at wnw
    unfold NoWrap at hnw b0 onw wnw
    unfold Apart at hw hob hg
    have e : (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = a.toNat + (o + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx
    · have hl : 48 * (b - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
      unfold InRange at hx
      rw [BitVec.toNat_sub, e] at hx
      omega
    · unfold InRange at hx
      rw [BitVec.toNat_sub, e] at hx
      omega
    · unfold InRange at hx
      rw [BitVec.toNat_sub, e] at hx
      omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rw [hx] at hm
      exact absurd hm (by decide)

end

end

end X86.Pilot.NC37Model
