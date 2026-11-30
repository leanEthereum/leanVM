module

public import X86.Pilot.NC15Steps1

/-!
# `combine_rows`' fold block task: what every point keeps

Through a step whose writes are bytes it may write (`WOk`): the done slots (`done_keep`), a block allocated since the
entry (`Blk.keep`), the vector's slots (`vals_keep`); the read-only inputs as the entry had them (`ro_word`).
-/

namespace X86.Pilot.NC15Steps2

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.ne, h.al, h.nw, h.map.of_kept hk, h.rg, h.fresh, hl.trans h.lv⟩

omit [AllocModel] in
theorem add_off (a : BitVec 64) (o j : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An output word of a slot before `b`, kept. -/
theorem out_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {b b' : Nat}
    (h1 : sOf m ≤ b') (h2 : b' < b) (hb : b < eOf m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m d b q) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (outE m b' + BitVec.ofNat 64 o) = word d (outE m b' + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => out_notW hpre hkm h1 h2 hb (o := o + j) (by omega) (hX _ (by rwa [add_off] at hx))

/-- A word of a block allocated since the entry, apart from the vector's, kept. -/
theorem blk_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m)
    {p' : BitVec 64} (hB : Blk m d p' (32 * wA m)) (hap : ∀ q, AccB m d b q → ¬InRange p' (32 * wA m) q)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → WOk m d b q) {o : Nat}
    (ho : o + 8 ≤ 32 * wA m) : word d' (p' + BitVec.ofNat 64 o) = word d (p' + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => blk_notW hpre hs hb hB hap (i := o + j) (by omega) (hX _ (by rwa [add_off] at hx))

/-- A done slot's block is apart from the vector's. -/
theorem done_ap {m : MachineData} {d : DataMem} {b b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < b)
    (hB : Blk m d (slotP m d b') (32 * wA m)) : ∀ q, AccB m d b q → ¬InRange (slotP m d b') (32 * wA m) q := by
  rintro q ⟨p, -, hin, hP, hap⟩ hq
  have a := hap b' h1 h2
  have n1 := hB.nw
  have n2 := hP.nw
  unfold NoWrap at n1 n2
  unfold Apart at a
  rw [inRange_iff n1] at hq
  rw [inRange_iff n2] at hin
  omega

/-- **The done slots, through a step** whose writes it may make, the done blocks' registry entries kept. -/
theorem done_keep {m : MachineData} (hpre : Pre m) {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m) {d d' : DataMem}
    (hkm : Kept m.dmem d) (h : Done m d b) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m d b q) (hk : Kept d d')
    (hlv : ∀ b', sOf m ≤ b' → b' < b → wA m ≠ 0 → live d' (slotP m d b') = live d (slotP m d b')) :
    Done m d' b := by
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keep hpre hkm h1 h2 hb hf hX (o := 8) (by decide)
  refine ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hw => ?_⟩
  · have hS := h.slot b' h1 h2
    refine ⟨?_, (out_keep hpre hkm h1 h2 hb hf hX (o := 16) (by decide)).trans hS.len, fun hw => ?_, fun hw => ?_,
      fun t ht j hj => ?_⟩
    · have := out_keep hpre hkm h1 h2 hb hf hX (o := 0) (by decide)
      simp only [BitVec.add_zero] at this
      exact this.trans hS.cap
    · rw [hP b' h1 h2]; exact hS.z hw
    · rw [hP b' h1 h2]; exact Blk.keep (hS.blk hw) hk (hlv b' h1 h2 hw)
    · have hw : wA m ≠ 0 := by omega
      rw [hP b' h1 h2, blk_keep hpre hs hb (hS.blk hw) (done_ap h1 h2 (hS.blk hw)) hf hX (by omega)]
      exact hS.val t ht j hj
  · rw [hP b1 h1 (by omega), hP b2 (by omega) h3]
    exact h.ap b1 b2 h1 h2 h3 hw

/-- **The vector's slots, through writes** that miss its block. -/
theorem vals_keep {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : DataMem} {f : Nat → Nat}
    (hblk : wA m ≠ 0 → Blk m d p (32 * wA m)) (h : Vals m b p d f) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → ¬InRange p (32 * wA m) q) : Vals m b p d' f := fun t ht j hj => by
  have hB := hblk (by omega)
  have hn := hB.nw
  unfold NoWrap at hn
  rw [hf.word fun i hi hx => hX _ hx (by
    rw [add_off, inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
    omega)]
  exact h t ht j hj

/-- A block allocated since the entry and a byte of data memory at the entry: the byte is not the block's. -/
theorem blk_notM {m : MachineData} {d : DataMem} {p q : BitVec 64} {n : Nat} (hB : Blk m d p n)
    (hq : (m.dmem.get? q).isSome) : ¬InRange p n q := by
  intro h
  have hn := hB.nw
  unfold NoWrap at hn
  rw [inRange_iff hn] at h
  have := hB.fresh (q.toNat - p.toNat) (by omega)
  rw [show p + BitVec.ofNat 64 (q.toNat - p.toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- **The stack window's bytes miss a block** allocated since the entry. -/
theorem T_notBlk {m : MachineData} (hpre : Pre m) {d : DataMem} {p q : BitVec 64} {n : Nat} (hB : Blk m d p n)
    (hq : InRange (T m) (stack + 304) q) : ¬InRange p n q := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  simp only [← Nat.add_assoc] at k0
  rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)] at hq
  exact blk_notM hB (some_of_mapped hpre.kMap hpre.kNw (by omega) (by aomega))

/-- A read-only input's word, as the entry had it. -/
theorem ro_word {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : DataMem}
    (hfr : SameOutside m.dmem d (XT m b)) {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have hk := hr.k
  have hO := hr.o
  have hg := hr.g
  have hn := hr.nw
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hk hO hg
  unfold NoWrap at hn o0 k0 b0
  simp only [← Nat.add_assoc] at hk k0
  have h24 : 24 * (b - sOf m) ≤ 24 * (eOf m - sOf m) := by omega
  refine hfr.word fun j hj hx => ?_
  rw [add_off] at hx
  have hq : (a + BitVec.ofNat 64 (o + j)).toNat = a.toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff (by omega), hq] at hx; omega
  · rw [inRange_iff b0, hq] at hx; omega
  · rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega), hq] at hx; omega
  · have := hr.map (o + j) (by omega)
    rw [hx] at this
    exact absurd this (by decide)

/-- An input word through `Bs`. -/
theorem ro_wd {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : MachineData} (h : Bs m b d)
    {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := ro_word hpre hb h.frame hr ho

theorem ro_wd0 {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : MachineData} (h : Bs m b d)
    {a : BitVec 64} {n : Nat} (hr : Ro m a n) (ho : 8 ≤ n) : word d.dmem a = word m.dmem a := by
  have := ro_wd hpre hb h hr (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- An input stays mapped. -/
theorem ro_map {m : MachineData} {b : Nat} {d : MachineData} (h : Bs m b d) {a : BitVec 64} {n : Nat}
    (hr : Ro m a n) : Mapped d.dmem a n := hr.map.of_kept h.cf.kept

/-- **The task's frame, through a step** whose writes it may make (bar output slot `b`). -/
theorem xt_keep {m : MachineData} {b : Nat} {d d' : DataMem} (hkm : Kept m.dmem d)
    (hfr : SameOutside m.dmem d (XT m b)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (T m) (stack + 304) q ∨ InRange base size q ∨ d.get? q = none ∨ AccB m d b q) :
    SameOutside m.dmem d' (XT m b) := (hfr.trans hf).mono fun q hq => by
  rcases hq with hq | hq
  · exact hq
  · rcases hX q hq with h | h | h | ⟨p, -, hin, hB, -⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · have := hkm q (by rw [hm]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · exact absurd hin (blk_notM hB (by rw [hm]; rfl))

end

end X86.Pilot.NC15Steps2
