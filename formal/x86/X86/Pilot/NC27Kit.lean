module

public import X86.Pilot.NC27Defs

/-!
# `New_call_27`: the geometry, the bytes the tasks do not write
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.TransformCache X86.Pilot.LeafHash

@[expose] public section

section
variable [AllocModel] [XHostV]
variable {R : Nat} {m : MachineData}

/-- The stack's places as numbers. -/
theorem geo (hpre : Pre R m) :
    (K R m).toNat = (rspOf m).toNat - (wsz R + 128) ∧ (B m).toNat = (rspOf m).toNat - 128 ∧
      wsz R + 128 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.kLo
  have hn := hpre.kNw
  have hk : (K R m).toNat = (rspOf m).toNat - (wsz R + 128) := toNat_below h
  unfold NoWrap at hn
  exact ⟨hk, toNat_below (by omega), h, by omega⟩

/-- The frame: mapped in any memory keeping the entry's, not wrapping. -/
theorem frame_ok (hpre : Pre R m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (B m) 136 ∧ NoWrap (B m) 136 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

omit [XHostV] in
theorem wr_mono {t t' : Nat} (h : t ≤ t') {q : BitVec 64} (hw : Wr R m t q) : Wr R m t' q := by
  rcases hw with ⟨k, h1, h2, hin⟩ | hw
  · exact .inl ⟨k, h1, Nat.lt_of_lt_of_le h2 h, hin⟩
  · exact .inr hw

/-- A range the task reads misses what tasks `[s, t)` write. -/
theorem ap_notWr (hpre : Pre R m) {a : BitVec 64} {n t : Nat} (h : Ap R m a n) (ht : t ≤ eOf m) :
    ∀ i < n, ¬Wr R m t (a + BitVec.ofNat 64 i) := by
  intro i hi hw
  rcases hw with ⟨k, h1, h2, hin | hin⟩ | hK | hG | hn
  · exact not_inRange_of_apart (h.b k h1 (by omega)) h.nw (hpre.blk k h1 (by omega)).nw hi hin
  · exact not_inRange_of_apart (h.o k h1 (by omega)) h.nw (hpre.out k h1 (by omega)).nw hi hin
  · exact not_inRange_of_apart (h.ks.mono (Nat.le_refl _) (by omega)) h.nw (hpre.kNw.mono (by omega)) hi hK
  · exact not_inRange_of_apart h.g h.nw base_nw hi hG
  · have := h.map i hi
    rw [hn] at this
    exact absurd this (by decide)

/-- A range that is a later task's block or `out` misses what tasks `[s, t)` write. -/
theorem wd_notWr (hpre : Pre R m) {a : BitVec 64} {n t u : Nat} (h : Wd R m a n) (htu : t ≤ u) (hu : u < eOf m)
    (hap : ∀ t', sOf m ≤ t' → t' < t → Apart a n (bT m t') (8 * bN m R) ∧ Apart a n (oT m t') (oN R)) :
    ∀ i < n, ¬Wr R m t (a + BitVec.ofNat 64 i) := by
  intro i hi hw
  rcases hw with ⟨k, h1, h2, hin | hin⟩ | hK | hG | hn
  · exact not_inRange_of_apart (hap k h1 h2).1 h.nw (hpre.blk k h1 (by omega)).nw hi hin
  · exact not_inRange_of_apart (hap k h1 h2).2 h.nw (hpre.out k h1 (by omega)).nw hi hin
  · exact not_inRange_of_apart (h.ks.mono (Nat.le_refl _) (by omega)) h.nw (hpre.kNw.mono (by omega)) hi hK
  · exact not_inRange_of_apart h.g h.nw base_nw hi hG
  · have := h.map i hi
    rw [hn] at this
    exact absurd this (by decide)

/-- Task `u`'s block misses what tasks `[s, t)` write, `t ≤ u`. -/
theorem blk_notWr (hpre : Pre R m) {t u : Nat} (hs : sOf m ≤ t) (htu : t ≤ u) (hu : u < eOf m) :
    ∀ i < 8 * bN m R, ¬Wr R m t (bT m u + BitVec.ofNat 64 i) :=
  wd_notWr hpre (hpre.blk u (by omega) hu) htu hu fun t' h1 h2 =>
    ⟨hpre.bb u t' (by omega) hu h1 (by omega) (by omega), hpre.bo u t' (by omega) hu h1 (by omega)⟩

/-- Task `u`'s `out` misses what tasks `[s, t)` write, `t ≤ u`. -/
theorem out_notWr (hpre : Pre R m) {t u : Nat} (hs : sOf m ≤ t) (htu : t ≤ u) (hu : u < eOf m) :
    ∀ i < oN R, ¬Wr R m t (oT m u + BitVec.ofNat 64 i) :=
  wd_notWr hpre (hpre.out u (by omega) hu) htu hu fun t' h1 h2 =>
    ⟨(hpre.bo t' u h1 (by omega) (by omega) hu).symm, hpre.oo u t' (by omega) hu h1 (by omega) (by omega)⟩

/-- A word the task reads, as at the entry. -/
theorem ap_word (hpre : Pre R m) {a : BitVec 64} {n t : Nat} (h : Ap R m a n) (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (Wr R m t)) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  TransformCache.word_off hf ho (ap_notWr hpre h ht)

theorem ap_word0 (hpre : Pre R m) {a : BitVec 64} {n t : Nat} (h : Ap R m a n) (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (Wr R m t)) (ho : 8 ≤ n) : word d a = word m.dmem a := by
  have := ap_word hpre h ht hf (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- Writes in the stack keep the registry. -/
theorem lv_frame {L : MachineData → MachineData → Prop} (hL : LvOk L) {d d' : MachineData} (hpre : Pre R m)
    (hk : L m d) (hf : SameOutside d.dmem d'.dmem (fun q => InRange (K R m) (wsz R + 128) q)) : L m d' := by
  have hA : Apart base size (K R m) (wsz R + 128) := (hpre.kG.mono (by omega) (Nat.le_refl _)).symm
  exact hL.congr hk (live_congr fun i hi => hf _ fun hin => not_inRange_of_apart hA base_nw (hpre.kNw.mono (by omega))
    hi hin)

end

end

end X86.Pilot.NC27
