module

public import X86.Pilot.LayoutOfKappaDefs

/-!
# `cpu::layout::layout_of`: geometry after the tables

The frame as a walk's region (`frameM`, `fb_al`, `wsh`), `Xk` misses the body (`miss_Xk`), a byte not data memory
now was not at `d0` (`fresh0`), the read-only objects and `rows` kept (`ob_get`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

theorem in_off' {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A table's offsets moved to the walks' region 0. -/
def wsh (tbl : List (Nat × BitVec 64)) : List (Nat × BitVec 64) := tbl.map fun p => (p.1 + 16, p.2)

theorem wsh_of {d : DataMem} {m : MachineData} {tbl : List (Nat × BitVec 64)} (h : WordsAt d (F m) tbl) :
    WordsAt d (Fb m) (wsh tbl) := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [Fb_add]; exact h q hq

theorem of_wsh {d : DataMem} {m : MachineData} {tbl : List (Nat × BitVec 64)} (h : WordsAt d (Fb m) (wsh tbl)) :
    WordsAt d (F m) tbl := fun p hp => by
  have := h (p.1 + 16, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rwa [Fb_add] at this

theorem cf_sh {m0 d : MachineData} {m : MachineData} {ws : List (Nat × BitVec 64)} (h : CallFrame m0 (F m) ws d) :
    CallFrame m0 (Fb m) (wsh ws) d := ⟨wsh_of h.words, h.df, h.kept⟩

theorem cf_unsh {m0 d : MachineData} {m : MachineData} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 (Fb m) (wsh ws) d) : CallFrame m0 (F m) ws d := ⟨of_wsh h.words, h.df, h.kept⟩

/-- A block not data memory is apart from a range that is. -/
theorem fresh_ap {d : DataMem} {p a : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hn : 0 < n) (hm : Mapped d a k) (hk : 0 < k) : Apart p n a k :=
  LeafCoord.apart_of_notIn hn hk hp fun i hi hin => by
    obtain ⟨i', hi', he⟩ := in_off' hin
    have := hm i' hi'
    rw [← he, hf i hi] at this
    exact absurd this (by decide)

section
variable [XHostV] [AllocModel]

theorem fb_eq (m : MachineData) (hpre : Pre m) : Fb m = W m + BitVec.ofNat 64 (wN - 952) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [g2, toNat_add_ofNat _ _ (by omega), g0]
  omega

/-- The frame, as the walks' region 0, data memory and not wrapping. -/
theorem frameM {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (Fb m) 960 ∧ NoWrap (Fb m) 960 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine ⟨?_, by unfold NoWrap; omega⟩
  rw [fb_eq m hpre]
  exact (hpre.wMap.shift (by omega)).of_kept hk

theorem fb_al {m : MachineData} (hpre : Pre m) : (Fb m).toNat % 2 ^ 4 = 0 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have := hpre.al
  omega

/-- A byte of the window and frame is data memory at the entry. -/
theorem win_some {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (W m) (wN + 8) a) :
    (m.dmem.get? a).isSome := by
  obtain ⟨i, hi, rfl⟩ := in_off' h
  exact hpre.wMap i hi

/-- **`Xk` misses the body.** -/
theorem miss_Xk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {n : Nat} (hb : Body m d0 n)
    (hk0 : Kept m.dmem d0) : Miss m d0 (Xk m d0) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  unfold Apart at hwG
  unfold NoWrap at hbw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hFn : (F m + 344#64).toNat = (F m).toNat + 344 := toNat_add_ofNat _ _ (by omega)
  have hFh : (F m + 272#64).toNat = (F m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  -- A byte of the window: data memory at the entry, so not a block's content nor a buffer's.
  have inW : ∀ a, (W m).toNat ≤ a.toNat → a.toNat < (W m).toNat + wN + 8 → (m.dmem.get? a).isSome := fun a h1 h2 =>
    win_some hpre (by rw [inRange_iff (by omega)]; omega)
  have notBuf : ∀ a, (m.dmem.get? a).isSome → ∀ v ∈ vH m, capAt d0 v ≠ 0 →
      ¬InRange (ptrAt d0 v) (capAt d0 v * 80) a := fun a ha v hv hc hin => by
    obtain ⟨-, -, -, hb4⟩ := hb.buf v hv
    obtain ⟨-, -, -, -, -, hf⟩ := hb4 hc
    obtain ⟨i, hi, rfl⟩ := in_off' hin
    rw [hf i hi] at ha; exact absurd ha (by decide)
  have notHdrW : ∀ a, (a.toNat < (F m).toNat + 272 ∨ (F m).toNat + 344 ≤ a.toNat) →
      ¬InRange (F m + 272#64) 72 a := fun a h hin => by
    rw [inRange_iff (by rw [hFh]; omega), hFh] at hin; omega
  intro a hx
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff (by omega)] at hx
    have hs := inW a (by omega) (by omega)
    refine ⟨fun hy => by rw [hy.1] at hs; exact absurd hs (by decide), notHdrW a (by omega), notBuf a hs,
      .inr (.inl (by rw [inRange_iff (by omega)]; omega))⟩
  · rw [inRange_iff (by rw [hFn]; omega), hFn] at hx
    have hs := inW a (by omega) (by omega)
    refine ⟨fun hy => by rw [hy.1] at hs; exact absurd hs (by decide), notHdrW a (by omega), notBuf a hs,
      .inr (.inl (by rw [inRange_iff (by omega)]; omega))⟩
  · have hx' := hx
    rw [inRange_iff hbw] at hx'
    refine ⟨fun hy => hy.2.2.1 hx, notHdrW a (by omega), fun v hv hc hin => ?_, .inr (.inr (.inl hx))⟩
    obtain ⟨-, -, -, hb4⟩ := hb.buf v hv
    obtain ⟨-, -, -, hnw, hap, -⟩ := hb4 hc
    unfold Apart at hap
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hin
    omega
  · have hn : m.dmem.get? a = none := by
      cases h : m.dmem.get? a with
      | none => rfl
      | some y => have := hk0 a (by rw [h]; rfl); rw [hx] at this; exact absurd this (by decide)
    refine ⟨fun hy => by have h2 := hy.2.1; rw [hx] at h2; exact absurd h2 (by decide), fun hin => ?_,
      fun v hv hc hin => ?_,
      .inr (.inr (.inr hn))⟩
    · rw [inRange_iff (by rw [hFh]; omega), hFh] at hin
      have := hk0 a (inW a (by omega) (by omega))
      rw [hx] at this; exact absurd this (by decide)
    · obtain ⟨-, -, -, hb4⟩ := hb.buf v hv
      obtain ⟨-, -, hm, -, -, -⟩ := hb4 hc
      obtain ⟨i, hi, rfl⟩ := in_off' hin
      have := hm i hi
      rw [hx] at this; exact absurd this (by decide)

/-- **A byte not data memory now** (and off the registry) was not at `d0`. -/
theorem fresh0 {m : MachineData} (hpre : Pre m) {d0 d : DataMem} (hf : SameOutside d0 d (Xk m d0))
    (hk : Kept m.dmem d) {a : BitVec 64} (hg : ¬InRange base size a) (ha : d.get? a = none) : d0.get? a = none := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hFn : (F m + 344#64).toNat = (F m).toNat + 344 := toNat_add_ofNat _ _ (by omega)
  by_cases hx : Xk m d0 a
  · rcases hx with hx | hx | hx | hx
    · rw [inRange_iff (by omega)] at hx
      have := hk a (win_some hpre (by rw [inRange_iff (by omega)]; omega))
      rw [ha] at this; exact absurd this (by decide)
    · rw [inRange_iff (by rw [hFn]; omega), hFn] at hx
      have := hk a (win_some hpre (by rw [inRange_iff (by omega)]; omega))
      rw [ha] at this; exact absurd this (by decide)
    · exact absurd hx hg
    · exact hx
  · rw [← hf a hx]; exact ha

/-- **A read-only object's bytes** (or `rows`') as at the entry, given what the function wrote so far. -/
theorem ob_get {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {a : BitVec 64}
    {n : Nat} (hmap : Mapped m.dmem a n) (hnw : NoWrap a n) (hw : Apart a n (W m) (wN + 8))
    (hg : Apart a n base size) (ho : Apart a n (outOf m) 208) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := fun i hi =>
  hf _ fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact not_inRange_of_apart ho hnw hpre.oNw hi hx
    · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hnw (hpre.wNw.mono (by omega)) hi hx
    · exact not_inRange_of_apart hg hnw AllocModel.base_nw hi hx
    · have := hmap i hi; rw [hx] at this; exact absurd this (by decide)

end

end

end X86.Pilot.LayoutOf
