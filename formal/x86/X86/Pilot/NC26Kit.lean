module

public import X86.Pilot.NC26Defs

/-!
# `New_call_26`: the geometry, the bytes the tasks do not write, the pairs' congruence
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg

@[expose] public section

/-! ## The pairs depend on the twiddles of their layers only -/

theorem pairsI_tw {tw tw' : Nat → BitVec 64 → BitVec 64} {g lay : Nat} {idx : BitVec 64} {i : Nat}
    (h : ∀ x, tw (lay + i) x = tw' (lay + i) x) : ∀ j, Lay.pairsI tw g lay idx i j = Lay.pairsI tw' g lay idx i j
  | 0 => rfl
  | j + 1 => by
    simp only [Lay.pairsI, Lay.pr, pairsI_tw h j, h]

theorem preP_tw {tw tw' : Nat → BitVec 64 → BitVec 64} {g lay : Nat} {idx : BitVec 64} :
    ∀ i, (∀ i' < i, ∀ x, tw (lay + i') x = tw' (lay + i') x) →
      Lay.preP tw g lay idx i = Lay.preP tw' g lay idx i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [Lay.preP, preP_tw i fun i' hi' => h i' (by omega), pairsI_tw (h i (by omega))]

section
variable [AllocModel] [XHostV]

/-! ## The stack -/

/-- The stack's places as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (K m).toNat = (rspOf m).toNat - (stack + 272) ∧ (B m).toNat = (rspOf m).toNat - 80 ∧
      stack + 272 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.kLo
  have hn := hpre.kNw
  have hk : (K m).toNat = (rspOf m).toNat - (stack + 272) := toNat_below h
  unfold NoWrap at hn
  exact ⟨hk, toNat_below (by omega), h, by omega⟩

/-- The frame: mapped in any memory keeping the entry's, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 88 ∧ NoWrap (B m) 88 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- A write in the frame below the return address: in the stack. -/
theorem in_K {m : MachineData} (hpre : Pre m) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 80) (hlo : lo < hi)
    (h : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) a) : InRange (K m) (stack + 272) a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hb : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo :=
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, hhi, hlo])
  rw [inRange_iff (by omega_only [hb, g1, g2, g3, hhi, hlo]), hb] at h
  rw [inRange_iff (by omega_only [g0, g2, g3])]
  omega_only [h, g0, g1, g2, hhi]

/-! ## What the tasks write -/

omit [AllocModel] [XHostV] in
theorem cs_mono {m : MachineData} {t : Nat} (ht : t ≤ eOf m) : cs m * t ≤ cs m * eOf m :=
  Nat.mul_le_mul_left _ ht

/-- A range the task reads misses what tasks `[s, t)` write. -/
theorem ap_notWr {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n t : Nat} (h : Ap m a n) (ht : t ≤ eOf m) :
    ∀ i < n, ¬Wr m t (a + BitVec.ofNat 64 i) := by
  intro i hi hw
  rcases hw with ⟨k, h1, h2, hin⟩ | hK | hG | hn
  · have h2' : k < cs m * eOf m := Nat.lt_of_lt_of_le h2 (cs_mono ht)
    exact not_inRange_of_apart (h.r k h1 h2') h.nw (hpre.runs k h1 h2').nw hi hin
  · exact not_inRange_of_apart (h.ks.mono (Nat.le_refl _) (by omega)) h.nw (hpre.kNw.mono (by omega)) hi hK
  · exact not_inRange_of_apart h.g h.nw base_nw hi hG
  · have := h.map i hi
    rw [hn] at this
    exact absurd this (by decide)

/-- Run `k` of a later task misses what tasks `[s, t)` write. -/
theorem run_notWr {m : MachineData} (hpre : Pre m) {k t : Nat} (h1 : cs m * t ≤ k) (h2 : k < cs m * eOf m)
    (hs : sOf m ≤ t) : ∀ i < 8 * rl m k, ¬Wr m t (rp m k + BitVec.ofNat 64 i) := by
  have hs' : cs m * sOf m ≤ k := Nat.le_trans (Nat.mul_le_mul_left _ hs) h1
  have r := hpre.runs k hs' h2
  intro i hi hw
  rcases hw with ⟨k', h1', h2', hin⟩ | hK | hG | hn
  · have h2'' : k' < cs m * eOf m := by
      have : cs m * t ≤ cs m * eOf m := by omega
      omega
    exact not_inRange_of_apart (hpre.disj k k' hs' h2 h1' h2'' (by omega)) r.nw (hpre.runs k' h1' h2'').nw hi hin
  · exact not_inRange_of_apart (r.ks.mono (Nat.le_refl _) (by omega)) r.nw (hpre.kNw.mono (by omega)) hi hK
  · exact not_inRange_of_apart r.g r.nw base_nw hi hG
  · have := r.map i hi
    rw [hn] at this
    exact absurd this (by decide)

omit [XHostV] in
theorem wr_mono {m : MachineData} {t t' : Nat} (h : t ≤ t') {q : BitVec 64} (hw : Wr m t q) : Wr m t' q := by
  rcases hw with ⟨k, h1, h2, hin⟩ | hw
  · exact .inl ⟨k, h1, Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ h), hin⟩
  · exact .inr hw

/-- A word the task reads, as at the entry. -/
theorem ap_word {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n t : Nat} (h : Ap m a n) (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (Wr m t)) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  TransformCache.word_off hf ho (ap_notWr hpre h ht)

theorem ap_word0 {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n t : Nat} (h : Ap m a n) (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (Wr m t)) (ho : 8 ≤ n) : word d a = word m.dmem a := by
  have := ap_word hpre h ht hf (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- Writes in the stack keep the registry. -/
theorem rk_frame {m d d' : MachineData} (hpre : Pre m) (hk : DispatchAlloc.RegKept m d)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange (K m) (stack + 272) q)) : DispatchAlloc.RegKept m d' := by
  intro q hq
  have hA : Apart base size (K m) (stack + 272) := (hpre.kG.mono (by omega) (Nat.le_refl _)).symm
  rw [live_congr fun i hi => hf _ fun hin => not_inRange_of_apart hA base_nw (hpre.kNw.mono (by omega)) hi hin]
  exact hk q hq

end

end

end X86.Pilot.NC26
