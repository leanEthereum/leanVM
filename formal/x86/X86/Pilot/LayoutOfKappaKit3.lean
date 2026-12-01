module

public import X86.Pilot.LayoutOfKappaCk
public import X86.Pilot.LayoutOfKappaWalks
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: frame words after the tables

The walks' environment over the frame (`wf0`, `ld0`), the frame words' offsets and what they miss, `col_kappa_sources`'
label (`ckL`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- `col_kappa_sources`' label. -/
def ckL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu6layout17col_kappa_sources"

theorem fb16 (m : MachineData) : Fb m + BitVec.ofNat 64 16 = F m := by
  have := Fb_add m 0
  rwa [Nat.zero_add, BitVec.add_zero] at this

/-- A table in `[lo, hi)` of the frame avoids a walk's writes outside it. -/
theorem avoid_of {tbl : List (Nat × BitVec 64)} {lo hi : Nat} (h : ∀ p ∈ tbl, lo ≤ p.1 ∧ p.1 + 8 ≤ hi)
    (hhi : hi + 16 ≤ 960) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 != 0 || decide (q.2.2 ≤ lo + 16) || decide (hi + 16 ≤ q.2.1)) = true) :
    wordsAvoid (wsh tbl) 0 960 lim = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hq' := h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, List.all_eq_true.mpr fun r hr => ?_⟩
  have := List.all_eq_true.mp hl r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this ⊢
  omega

variable [XHostV] [AllocModel]

/-- A frame word through the walks' environment. -/
theorem ld0 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ 944) :
    (Env.ofMachine d [(Fb m, 960)] vars ret).load 0 (o + 16) 8 = word d.dmem (F m + BitVec.ofNat 64 o) := by
  rw [load_eq rfl (frameM hpre hk).1 (by omega), Fb_add]

/-- The walks' environment over the frame is well formed. -/
theorem wf0 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {vars : Nat → BitVec 64}
    {ret : BitVec 64} : (Env.ofMachine d [(Fb m, 960)] vars ret).WF := by
  obtain ⟨hm, hn⟩ := frameM hpre hk
  have hn' := hn
  unfold NoWrap at hn'
  env_with [⟨hm, hn⟩] [hn']

omit [XHostV] [AllocModel] in
/-- The frame's words: their offsets. -/
theorem fws_off (m : MachineData) : ∀ p ∈ fws m, 72 ≤ p.1 ∧ p.1 + 8 ≤ 504 ∧ (p.1 + 8 ≤ 144 ∨ 168 ≤ p.1) := by
  intro p hp
  simp only [fws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
  rcases hp with (rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩ <;> simp <;> omega

omit [XHostV] [AllocModel] in
theorem ws_off (m : MachineData) : ∀ p ∈ ws m, 888 ≤ p.1 ∧ p.1 + 8 ≤ 944 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [XHostV] [AllocModel] in
theorem valW_off (m : MachineData) : ∀ p ∈ valW m, 504 ≤ p.1 ∧ p.1 + 8 ≤ 568 := by
  intro p hp
  simp only [valW, List.mem_map, List.mem_range] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  simp; omega

/-- A frame word at `o` misses a range of the frame `[lo, hi)`. -/
theorem word_miss {m : MachineData} (hpre : Pre m) {o lo hi : Nat} (h : o + 8 ≤ lo ∨ hi ≤ o) (ho : o + 8 ≤ 944)
    (hhi : hi ≤ 936) (hlo : lo ≤ hi) : ∀ j < 8,
      ¬InRange (F m + BitVec.ofNat 64 lo) (hi - lo) (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  intro j hj hin
  have h1 := toNat_add_ofNat (F m) lo (by omega)
  have h2 := toNat_add_ofNat (F m) (o + j) (by omega)
  rw [off2, inRange_iff (by rw [h1]; omega), h1, h2] at hin
  omega

/-- A frame word at `o` misses the window below `F - 8` and the registry. -/
theorem word_low {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 944) {a : BitVec 64} {n : Nat}
    (ha : a.toNat + n ≤ (F m).toNat - 8) :
    ∀ j < 8, ¬InRange a n (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  intro j hj hin
  rw [off2, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hin
  omega

theorem word_reg {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 944) :
    ∀ j < 8, ¬InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  intro j hj hin
  rw [off2, inRange_iff hbw, toNat_add_ofNat _ _ (by omega)] at hin
  omega

end

end X86.Pilot.LayoutOf
