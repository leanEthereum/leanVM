module

public import X86.Pilot.GPowExtEntry

/-!
# `GPow::extend`: `pow.resize(upto + 1, 0)` by `spec_extend_with`

`Inv.sew`: the loop's invariant at the old length from `spec_extend_with`'s room (`Room`), its frame and the entry
walk's.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

/-- A word read through two bases with the same bytes. -/
theorem word_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (hm : Mapped d a n) (hm' : Mapped d' a' n)
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (a' + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  word_of_bytesOf (by
    unfold bytesOf
    exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]) hm hm' ho

section
variable [AllocModel]

/-- What `spec_extend_with` may change, before it runs: the header, the old buffer, the registry, its window, bytes
not data memory. -/
def XW (m : MachineData) (d1 : DataMem) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 24 q ∨ InRange (ptrW d1 (selfOf m)) (oszW 8 d1 (selfOf m)) q ∨ InRange base size q ∨
    InRange (WE m) (stack + 232) q ∨ d1.get? q = none

/-- A freed or fresh byte relative to `d1`, which `Gl` relates to the entry, is freed or fresh relative to it. -/
theorem Gl.none {d0 d : DataMem} {s W : BitVec 64} {nW : Nat} (hg : Gl d0 s W nW d) {q : BitVec 64}
    (h : d.get? q = none) : Fr d0 s q ∨ d0.get? q = none := by
  have := hg.newIn (b := q) (k := 1) fun i hi => by
    rw [show i = 0 by omega, BitVec.add_zero]
    exact h
  have h0 := this 0 (by decide)
  rwa [BitVec.add_zero] at h0

/-- The frame within the window below the return address. -/
theorem frame_win {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : InRange (F m) 48 q) :
    InRange (WE m) (stack + 280) q := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  obtain ⟨-, fN⟩ := frame_ok hpre (d := m.dmem) fun _ _ h => h
  rw [inRange_iff (fN.mono (by decide))] at hq
  rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack))]
  omega_only [hq, gf, gw, glo]

/-- The powers' header and the registry through the entry walk's frame. -/
theorem walkEq {m : MachineData} (hpre : Pre m) {d1 : DataMem} (hf1 : SameOutside m.dmem d1 (InRange (F m) 48)) :
    capW d1 (selfOf m) = capW m.dmem (selfOf m) ∧ ptrW d1 (selfOf m) = ptrW m.dmem (selfOf m) ∧
      lenW d1 (selfOf m) = a0 m ∧ ∀ q, live d1 q = live m.dmem q := by
  have wn : NoWrap (WE m) (stack + 280) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have hs1 : ∀ i < 24, ¬InRange (F m) 48 (selfOf m + BitVec.ofNat 64 i) := fun i hi hx =>
    not_inRange_of_apart (hpre.aw.hs.mono (by decide) (Nat.add_le_add_left (by decide) stack))
      (hpre.gp.sNw.mono (by decide)) wn hi (frame_win hpre hx)
  have e0 : word d1 (selfOf m) = word m.dmem (selfOf m) := hf1.word fun i hi => hs1 i (by omega)
  refine ⟨by unfold capW; rw [e0], hf1.word fun i hi => ?_, ?_, MallocKit.live_eq hf1 fun i hi hx =>
    not_inRange_of_apart (hpre.wG.symm.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) base_nw wn hi
      (frame_win hpre hx)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs1 _ (by omega)
  · unfold lenW a0 lenW
    rw [hf1.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs1 _ (by omega)]

/-- **The loop's invariant at the old length**, after `spec_extend_with(self, upto + 1 - len)`. -/
theorem Inv.sew {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem}
    (hf1 : SameOutside m.dmem d1 (InRange (F m) 48)) (hk1 : Kept m.dmem d1)
    (hroom : Room 8 (upOf m + 1 - a0 m) d1 d2 (selfOf m))
    (hlen : word d2 (selfOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (a0 m + (upOf m + 1 - a0 m)))
    (hf2 : SameOutside d1 d2 (XW m d1))
    (hk2 : ∀ q, ¬InRange (ptrW d1 (selfOf m)) (oszW 8 d1 (selfOf m)) q → (d1.get? q).isSome → (d2.get? q).isSome)
    (hle : a0 m ≤ upOf m) : Inv m (a0 m) (a0 m) d2 := by
  have gp := hpre.gp
  have aw := hpre.aw
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hup := hpre.up
  have sn' : (selfOf m).toNat + 88 ≤ 2 ^ 64 := gp.sNw
  obtain ⟨fM, fN⟩ := frame_ok hpre (d := m.dmem) fun _ _ h => h
  have wn : NoWrap (WE m) (stack + 280) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have fWin : ∀ q, InRange (F m) 48 q → InRange (WE m) (stack + 280) q := fun q hq => by
    rw [inRange_iff (fN.mono (by decide))] at hq
    rw [inRange_iff wn]
    omega_only [hq, gf, gw, glo]
  have wFr : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → Apart b k (WE m) (stack + 288) →
      ∀ i < k, ¬InRange (F m) 48 (b + BitVec.ofNat 64 i) := fun hb hA i hi hx =>
    not_inRange_of_apart (hA.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) hb wn hi (fWin _ hx)
  have hs1 := wFr (b := selfOf m) (k := 24) (gp.sNw.mono (by decide)) (aw.hs.mono (by decide) (Nat.le_refl _))
  have e0 : word d1 (selfOf m) = word m.dmem (selfOf m) := hf1.word fun i hi => hs1 i (by omega)
  have e8 : ptrW d1 (selfOf m) = ptrW m.dmem (selfOf m) := hf1.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs1 _ (by omega)
  have e16 : lenW d1 (selfOf m) = a0 m := by
    unfold lenW a0 lenW
    rw [hf1.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs1 _ (by omega)]
  have hc1 : capW d1 (selfOf m) = capW m.dmem (selfOf m) := by unfold capW; rw [e0]
  have hl1 := gp.len1
  have hll := gp.lenle
  have hcap0 : capW m.dmem (selfOf m) ≠ 0 := by omega
  have hos : oszW 8 d1 (selfOf m) = capW m.dmem (selfOf m) * 8 := by
    unfold oszW
    rw [hc1]
    simp only [hcap0, ↓reduceIte]
  have hlv1 : ∀ q, live d1 q = live m.dmem q := MallocKit.live_eq hf1 fun i hi hx =>
    not_inRange_of_apart (hpre.wG.symm.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) base_nw wn hi
      (fWin _ hx)
  have gl1 : Gl m.dmem (selfOf m) (WE m) (stack + 280) d1 :=
    ⟨hf1.mono fun q hq => .inr (.inr (.inr (.inr (.inl (fWin q hq))))), fun q _ h => hk1 q h, fun q _ _ => hlv1 q⟩
  have hroom1 := hroom.room
  rw [e16] at hroom1
  have hc2 : capW d2 (selfOf m) ≠ 0 := by omega
  obtain ⟨p2nz, p2nw, p2map, p2G, p2live⟩ := hroom.buf hc2
  have hP2 : ∀ i < capW d2 (selfOf m) * 8, InRange (ptrW m.dmem (selfOf m)) (capW m.dmem (selfOf m) * 8)
      (ptrW d2 (selfOf m) + BitVec.ofNat 64 i) ∨ d1.get? (ptrW d2 (selfOf m) + BitVec.ofNat 64 i) = none :=
    fun i hi => by
      by_cases hin : InRange (ptrW d1 (selfOf m)) (oszW 8 d1 (selfOf m)) (ptrW d2 (selfOf m) + BitVec.ofNat 64 i)
      · rw [e8, hos] at hin
        exact .inl hin
      · exact .inr (hroom.fresh i hi hin)
  have pNew : NewIn m.dmem (selfOf m) (ptrW d2 (selfOf m)) (capW d2 (selfOf m) * 8) := fun i hi => by
    rcases hP2 i hi with h | h
    · exact .inl (.inl h)
    · exact gl1.none h
  -- A range of data memory apart from the header, the old buffer, the registry and the window does not change.
  have outW : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → Mapped m.dmem b k → Apart b k (selfOf m) 24 →
      Apart b k (ptrW m.dmem (selfOf m)) (capW m.dmem (selfOf m) * 8) → Apart b k base size →
      Apart b k (WE m) (stack + 288) → ∀ q, InRange b k q → ¬(InRange (F m) 48 q ∨ XW m d1 q) :=
    fun hb hm h1 h2 h3 h4 q hq hx => by
      obtain ⟨e, hlt⟩ := inRange_at hq
      rw [e] at hx
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact wFr hb h4 _ hlt hx
      · exact not_inRange_of_apart h1 hb (gp.sNw.mono (by decide)) hlt hx
      · rw [e8, hos] at hx
        exact not_inRange_of_apart h2 hb gp.pNw hlt hx
      · exact not_inRange_of_apart h3 hb base_nw hlt hx
      · exact not_inRange_of_apart (h4.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) hb
          (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)) hlt hx
      · have h := hk1 _ (hm _ hlt)
        rw [hx] at h
        exact absurd h (by simp)
  have c1 : Apart (selfOf m + BitVec.ofNat 64 56) 32 (selfOf m) 24 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨hcrs, hcIs, hcP⟩ := gp.crs.keep (hf1.trans hf2) (fun q hq => ⟨fun h => outW
      (gp.sNw.shift (by omega) (by omega)) gp.crs.hMap c1 (apart_part gp.pS.symm gp.sNw (by omega) (by omega))
      (apart_part gp.sG gp.sNw (by omega) (by omega)) (apart_part aw.hs gp.sNw (by omega) (by omega)) q h hq,
      fun hn h => by
        obtain ⟨t1, t2, t3, -⟩ := gp.crs.tbl hn
        exact outW t2 t1 ((gp.cS hn).mono (Nat.le_refl _) (by decide)) (gp.pC hn).symm t3 (aw.hc hn) q h hq⟩)
    fun hn => by
      obtain ⟨t1, t2, -⟩ := gp.crs.tbl hn
      have hk : 0 < 24 * mN m.dmem (selfOf m + BitVec.ofNat 64 56) := by omega
      have hA := gp.pC hn
      have n0 : mP m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ ptrW d1 (selfOf m) := by
        rw [e8]
        intro h
        have := not_inRange_of_apart hA gp.pNw t2 (i := 0) (by omega)
        rw [BitVec.add_zero, ← h] at this
        exact this (by have := inRange_add t2 hk; rwa [BitVec.add_zero] at this)
      have n2 : mP m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ ptrW d2 (selfOf m) := by
        intro h
        rcases hP2 0 (by omega) with h' | h'
        · rw [BitVec.add_zero, ← h] at h'
          have := not_inRange_of_apart hA.symm t2 gp.pNw (i := 0) hk
          rw [BitVec.add_zero] at this
          exact this h'
        · rw [BitVec.add_zero, ← h] at h'
          have := hk1 _ (t1 0 hk)
          rw [BitVec.add_zero, h'] at this
          exact absurd this (by simp)
      rw [hroom.liveK _ n0 n2, hlv1]
  have hN := hcIs.1
  refine ⟨⟨(gl1.so.trans hf2).mono fun q hq => ?_, fun q hF hq => hk2 q (by rw [e8, hos]; exact fun h => hF (.inl h))
    (gl1.mp q hF hq), fun q hF hq => ?_⟩, ?_, by omega, hroom.capOk, p2nz, p2live, p2map, p2nw, p2G, pNew,
    fun j hj => ?_, hcrs, by rw [Nat.sub_self]; exact hcIs, ?_, by rw [hcIs.2.1]; exact Nat.le_add_right _ _,
    fun hn => ?_⟩
  · rcases hq with hq | hq
    · exact hq
    rcases hq with h | h | h | h | h
    · exact .inl h
    · rw [e8, hos] at h
      exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl (h.mono (by omega))))))
    · rcases gl1.none h with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr (.inr (.inr h'))))
  · have hq1 : (d1.get? q).isSome := gl1.mp q hF hq
    have n0 : q ≠ ptrW d1 (selfOf m) := fun h => hF (.inl (by
      rw [h, e8]
      have := inRange_add gp.pNw (i := 0) (by omega)
      rwa [BitVec.add_zero] at this))
    have n2 : q ≠ ptrW d2 (selfOf m) := fun h => by
      rcases pNew 0 (by omega) with h' | h'
      · rw [BitVec.add_zero, ← h] at h'
        exact hF h'
      · rw [BitVec.add_zero, ← h] at h'
        rw [h'] at hq
        exact absurd hq (by simp)
    rw [hroom.liveK q n0 n2, hlv1]
  · unfold lenW
    rw [hlen, BitVec.toNat_ofNat]
    omega
  · unfold pw
    have hm1 : Mapped d1 (ptrW d1 (selfOf m)) (lenW d1 (selfOf m) * 8) := by
      rw [e8]
      exact (gp.pMap.mono (by rw [e16]; unfold a0; omega)).of_kept hk1
    have hm2 : Mapped d2 (ptrW d2 (selfOf m)) (lenW d1 (selfOf m) * 8) := p2map.mono (by omega)
    rw [word_shift hm1 hm2 hroom.keep (o := 8 * j) (by rw [e16]; omega), e8,
      hf1.word fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact wFr gp.pNw aw.hp _ (by unfold a0 at hj; omega), powM_lt hj]
    rfl
  · rw [hcP, hN]
    intro i hi
    have hn : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 := by
      intro h0
      simp only [stOf, h0] at hi
      omega
    exact .inl (.inr (inRange_add (gp.crs.tbl hn).2.1 hi))
  · have hn' : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 := by rw [hN] at hn; exact hn
    rw [hcP, hN]
    obtain ⟨t1, t2, -⟩ := gp.crs.tbl hn'
    refine (hroom.apart (k := 24 * mN m.dmem (selfOf m + BitVec.ofNat 64 56)) (t1.of_kept hk1) t2 (by omega)
      (by omega) fun i hi hx => ?_).symm
    rw [e8, hos] at hx
    exact not_inRange_of_apart (gp.pC hn').symm t2 gp.pNw hi hx

end

end

end X86.Pilot.GPowX
