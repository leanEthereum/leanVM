module

public import X86.Pilot.NC37Cuts

/-!
# `induce_basis`' tables task: `Bs` through a walk and through a call

`Bs.frame`: through writes in the frame below the return address that miss the closure's fields. `Bs.call`: through a
callee that writes bytes that were no data memory, the registry and its window below the call's return slot, keeping
data memory and the registry's entries the task needs.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

theorem in_rep {a p : BitVec 64} {n : Nat} (h : InRange a n p) : ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem mapped_at {d : DataMem} {a p : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n p) :
    (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := in_rep h
  exact hm i hi

/-- Ranges apart share no byte. -/
theorem not_both {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

theorem fw_le {m : MachineData} : ∀ p ∈ fw m, 24 ≤ p.1 ∧ p.1 + 8 ≤ 216 := by
  intro p hp
  simp only [fw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem ws_le {m : MachineData} : ∀ p ∈ ws m, 328 ≤ p.1 ∧ p.1 + 8 ≤ 384 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩

section
variable [XHostV] [AllocModel]

omit [XHostV] in
theorem blk_none {m : MachineData} {d : DataMem} {p a : BitVec 64} {n : Nat} (h : Blk m d p n) (ha : InRange p n a) :
    m.dmem.get? a = none := by
  obtain ⟨i, hi, rfl⟩ := in_rep ha
  exact h.fresh i hi

theorem win_some {m : MachineData} (hpre : Pre m) {L : Nat} (hL : L ≤ stack + 672) {a : BitVec 64}
    (h : InRange (Wn m) L a) : (m.dmem.get? a).isSome :=
  have h' : InRange (W 664 m) L a := h
  mapped_at (n := stack + 664 + 8) hpre.stk.wMap (by unfold InRange at h' ⊢; omega)

omit [XHostV] in
theorem win_wide {m : MachineData} {L L' : Nat} (hL : L ≤ L') {a : BitVec 64} (h : InRange (Wn m) L a) :
    InRange (Wn m) L' a := by
  unfold InRange at h ⊢
  omega

/-- A byte of the frame at an offset apart from `o..o + n`. -/
theorem fr_not {m : MachineData} (hpre : Pre m) {o n p j : Nat} (hon : o + n ≤ 376) (hp : p + 8 ≤ 384) (hj : j < 8)
    (h : o + n ≤ p ∨ p + 8 ≤ o) :
    ¬InRange (B m + BitVec.ofNat 64 o) n (B m + BitVec.ofNat 64 p + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e1 : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hon])
  have e2 : (B m + BitVec.ofNat 64 p + BitVec.ofNat 64 j).toNat = (B m).toNat + (p + j) := by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hp, hj])]
  intro hx
  rw [inRange_iff (by show (B m + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64; rw [e1]; omega_only [g0, g2, g3, hon]),
    e1, e2] at hx
  omega

/-- A byte of the frame's range `o..o + n` below the return address is in the window. -/
theorem fr_win {m : MachineData} (hpre : Pre m) {o n : Nat} (hon : o + n ≤ 376) {a : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 o) n a) : InRange (Wn m) (stack + 664) a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e1 : (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 376 + o := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hon]), g2]
  exact inW_sub hpre (by omega_only []) (by omega_only [e1, g0]) (by omega_only [e1, g0, hon]) h

omit [XHostV] [AllocModel] in
/-- The outputs `s..b` within `s..e`. -/
theorem out_sub {m : MachineData} {b : Nat} (hb : b ≤ eOf m) {a : BitVec 64}
    (h : InRange (outE m (sOf m)) (48 * (b - sOf m)) a) : InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) a := by
  have hl : 48 * (b - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  unfold InRange at h ⊢
  omega

/-- The registry's entries through writes in the frame. -/
theorem live_frame {m : MachineData} (hpre : Pre m) {d d' : DataMem} {o n : Nat} (hon : o + n ≤ 376)
    (hf : SameOutside d d' (InRange (B m + BitVec.ofNat 64 o) n)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi h => by
    have hw := hpre.stk.wNw
    rw [show W 664 m = Wn m from rfl] at hw
    have hg := hpre.stk.wG
    rw [show W 664 m = Wn m from rfl] at hg
    exact not_both hg hw base_nw (win_wide (by omega) (fr_win hpre hon h)) (inRange_add base_nw hi)

/-- **`Bs` through writes in the frame** below the return address, apart from the closure's fields. -/
theorem Bs.frame {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (hbs : Bs m b d) (hb : b ≤ eOf m)
    (hcf : CallFrame m (B m) (ws m) d') (hk : Kept d.dmem d'.dmem) {o n : Nat} (hon : o + n ≤ 376)
    (hf : SameOutside d.dmem d'.dmem (InRange (B m + BitVec.ofNat 64 o) n))
    (hfw : ∀ p ∈ NC37Model.fw m, o + n ≤ p.1 ∨ p.1 + 8 ≤ o) : Bs m b d' := by
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  have hl := live_frame hpre hon hf
  refine ⟨hcf, hbs.fw.keep hf fun p hp j hj => fr_not hpre hon
    (Nat.le_trans (fw_le p hp).2 (by omega)) hj (hfw p hp),
    hbs.done.keep hpre hb hk hf (fun a ha hx => not_both hpre.oW hpre.oNw hw (out_sub hb ha)
      (win_wide (by omega) (fr_win hpre hon hx))) (fun i h1 h2 x hx a ha hx' => ?_) (fun i _ _ x _ => hl x.1),
    (hbs.fr.trans hf).mono fun a h => h.elim id fun h => .inr (.inr (.inl (fr_win hpre hon h))),
    fun a ha => (hl a).trans (hbs.lv a ha)⟩
  · have hs := hbs.done.slot i h1 h2
    have hn : m.dmem.get? a = none := by
      simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact blk_none hs.lblk ha
      · exact blk_none hs.hblk ha
    have := win_some hpre (by omega) (fr_win hpre hon hx')
    rw [hn] at this
    exact absurd this (by decide)

omit [XHostV] [AllocModel] in
/-- No data memory where a later memory has none, through `Kept`. -/
theorem none_back {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} (h : d'.get? a = none) : d.get? a = none := by
  rcases hd : d.get? a with _ | x
  · rfl
  · have := hk a (by rw [hd]; rfl)
    rw [h] at this
    exact absurd this (by decide)

theorem fb_in {m : MachineData} (hpre : Pre m) {p j : Nat} (hp : p + j < 384) :
    InRange (B m) 384 (B m + BitVec.ofNat 64 p + BitVec.ofNat 64 j) := by
  rw [← add_ofNat_add]
  exact inRange_add (frame_ok hpre (Kept.refl _)).2 hp

/-- **`Bs` through a call** that writes bytes that were no data memory, the registry and its window below the call's
return slot, keeping data memory and the registry's entries at the entry's data memory and at the slots' blocks. -/
theorem Bs.call {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (hbs : Bs m b d) (hb : b ≤ eOf m)
    (hcf : CallFrame m (B m) (ws m) d') (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ a, X a → d.dmem.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a)
    (hlv : ∀ a, (m.dmem.get? a).isSome → live d'.dmem a = live d.dmem a)
    (hld : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d.dmem i, live d'.dmem x.1 = live d.dmem x.1) :
    Bs m b d' := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre hbs.cf.kept
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  have hkm := hbs.cf.kept
  refine ⟨hcf, hbs.fw.keep hf fun p hp j hj hx => ?_, hbs.done.keep hpre hb hk hf (fun a ha hx => ?_)
    (fun i h1 h2 x hx a ha hx' => ?_) hld, (hbs.fr.trans hf).mono fun a h => h.elim id fun h => ?_,
    fun a ha => (hlv a ha).trans (hbs.lv a ha)⟩
  · have hpl := fw_le p hp
    have hin := fb_in hpre (p := p.1) (j := j) (by omega)
    rcases hX _ hx with h | h | h
    · have := mapped_at fm hin
      rw [h] at this
      exact absurd this (by decide)
    · exact not_both (apartRG hpre) fn base_nw hin h
    · have e2 : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hpl.2, hj])]
      have hw' := hw
      unfold NoWrap at hw'
      rw [inRange_iff (show NoWrap (Wn m) (stack + 296) by unfold NoWrap; omega_only [hw']), e2, g1, g2] at h
      omega_only [h, g0, hpl.1]
  · rcases hX a hx with h | h | h
    · have := mapped_at (hpre.oMap.of_kept hkm) (out_sub hb ha)
      rw [h] at this
      exact absurd this (by decide)
    · exact not_both hpre.oG hpre.oNw base_nw (out_sub hb ha) h
    · exact not_both hpre.oW hpre.oNw hw (out_sub hb ha) (win_wide (by omega) h)
  · have hs := hbs.done.slot i h1 h2
    have hB : Blk m d.dmem x.1 x.2 := by
      simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hs.lblk
      · exact hs.hblk
    rcases hX a hx' with h | h | h
    · have := mapped_at hB.map ha
      rw [h] at this
      exact absurd this (by decide)
    · exact not_both hB.rg hB.nw base_nw ha h
    · have := win_some hpre (by omega) h
      rw [blk_none hB ha] at this
      exact absurd this (by decide)
  · rcases hX a h with h | h | h
    · exact .inr (.inr (.inr (none_back hkm h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (win_wide (by omega) h)))

end

end

end X86.Pilot.NC37Model
