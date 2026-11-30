module

public import X86.Pilot.DRdDefs

/-!
# `round`'s heap: the layout through moves, allocations and frees

`Lay K m d ps`: at data memory `d`, the entry's fixed ranges (`Fx`: the state, the four headers, the stack) and the
registry, then the blocks `ps` that are data memory (each vector's current block, and an old block not yet freed),
pairwise apart; the fixed ranges and the blocks data memory, not wrapping; each block new since the entry (`NewB`)
and live at its size. `lay_swap` replaces the first block by one in it or not data memory (a move: `reserve`,
`grow_one`), `lay_add` adds a fresh block (`fold`), `lay_drop` drops the first block (`free`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks)

@[expose] public section

theorem inRange_get {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact hm _ h

theorem not_both {a b q : BitVec 64} {n n' : Nat} (hA : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h1 : InRange a n q) : ¬InRange b n' q := by
  unfold NoWrap at ha hb
  unfold Apart at hA
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb]
  omega

/-- The relation `Sep` asks of two ranges. -/
def SepR (a b : BitVec 64 × Nat) : Prop := a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

theorem sepR_symm {a b : BitVec 64 × Nat} (h : SepR a b) : SepR b a := fun hb ha => (h ha hb).symm

section
variable [AllocModel]

/-- The entry's fixed ranges. -/
def Fx (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(selfOf m, 232), (msOf m, 24), (csOf m, 24), (uOf m, 24), (mOf m, 24), (W K m, stack + K + 8)]

/-- **The layout at `d`** with the blocks `ps`. -/
structure Lay (K : Nat) (m : MachineData) (d : DataMem) (ps : List (BitVec 64 × Nat)) : Prop where
  sep : Sep (Fx K m ++ (base, size) :: ps)
  fx : ∀ r ∈ Fx K m, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2
  map : ∀ r ∈ ps, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2
  nb : ∀ r ∈ ps, NewB m r
  lv : ∀ r ∈ ps, r.2 ≠ 0 → live d r.1 = some r.2

variable {K : Nat} {m : MachineData}

omit [AllocModel] in
theorem sep_perm {l l' : List (BitVec 64 × Nat)} (h : Sep l) (hp : l.Perm l') : Sep l' :=
  (List.Pairwise.perm h hp fun {_ _} h => sepR_symm h :)

theorem Lay.perm {d : DataMem} {ps ps' : List (BitVec 64 × Nat)} (h : Lay K m d ps) (hp : ps.Perm ps') :
    Lay K m d ps' :=
  ⟨sep_perm h.sep (List.Perm.append_left _ (List.Perm.cons _ hp)), h.fx,
    fun r hr => h.map r (hp.mem_iff.mpr hr), fun r hr => h.nb r (hp.mem_iff.mpr hr),
    fun r hr => h.lv r (hp.mem_iff.mpr hr)⟩

theorem Lay.keep {d d' : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) (hk : Kept d d')
    (hl : ∀ q, live d' q = live d q) : Lay K m d' ps :=
  ⟨h.sep, fun r hr => ⟨(h.fx r hr).1.of_kept hk, (h.fx r hr).2⟩,
    fun r hr => ⟨(h.map r hr).1.of_kept hk, (h.map r hr).2⟩, h.nb, fun r hr h0 => (hl _).trans (h.lv r hr h0)⟩

/-- An empty block at the front. -/
theorem Lay.cons0 {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) (p : BitVec 64) :
    Lay K m d ((p, 0) :: ps) := by
  refine ⟨?_, h.fx, ?_, ?_, ?_⟩
  · have hs := h.sep
    rw [ADCallees.Sep] at hs ⊢
    rw [List.pairwise_append] at hs ⊢
    obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨h1, ?_, ?_⟩
    · rw [List.pairwise_cons] at h2 ⊢
      refine ⟨fun b hb => ?_, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact fun _ h0 => absurd rfl h0
        · exact h2.1 b hb
      · rw [List.pairwise_cons]
        exact ⟨fun _ _ h0 => absurd rfl h0, h2.2⟩
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h3 a ha _ (List.mem_cons_self ..)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun _ h0 => absurd rfl h0
      · exact h3 a ha b (List.mem_cons_of_mem _ hb)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by unfold NoWrap; have := p.isLt; simp; omega⟩
    · exact h.map r hr
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun _ h => absurd h (Nat.not_lt_zero _)
    · exact h.nb r hr
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun h0 => absurd rfl h0
    · exact h.lv r hr

/-- The first block's partner in `Sep`: every other range of the layout. -/
theorem Lay.sepx {d : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} (h : Lay K m d (x :: ps))
    {a : BitVec 64 × Nat} (ha : a ∈ Fx K m ++ (base, size) :: ps) : SepR a x := by
  have hs := h.sep
  rw [ADCallees.Sep, List.pairwise_append] at hs
  obtain ⟨-, h2, h3⟩ := hs
  rcases List.mem_append.mp ha with ha | ha
  · exact h3 a ha x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.rel_of_pairwise_cons h2 (List.mem_cons_self ..)
  · exact sepR_symm (List.rel_of_pairwise_cons (List.Pairwise.of_cons h2) ha)

theorem Lay.sep_tail {d : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} (h : Lay K m d (x :: ps)) :
    Sep (Fx K m ++ (base, size) :: ps) := by
  have hs := h.sep
  rw [ADCallees.Sep] at hs ⊢
  exact hs.sublist (List.Sublist.append_left (List.Sublist.cons_cons _ (List.sublist_cons_self x ps)) _)

theorem Lay.mem_map {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {a : BitVec 64 × Nat}
    (ha : a ∈ Fx K m ++ ps) : Mapped d a.1 a.2 ∧ NoWrap a.1 a.2 := by
  rcases List.mem_append.mp ha with ha | ha
  · exact h.fx a ha
  · exact h.map a ha

/-- A range of the layout but the registry is apart from a block in the first block or not data memory. -/
theorem Lay.apart_new {d : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} (h : Lay K m d (x :: ps))
    {r : BitVec 64 × Nat} (hr0 : 0 < r.2)
    (hnew : ∀ i < r.2, InRange x.1 x.2 (r.1 + BitVec.ofNat 64 i) ∨ d.get? (r.1 + BitVec.ofNat 64 i) = none)
    {a : BitVec 64 × Nat} (ha : a ∈ Fx K m ++ ps) : SepR a r := by
  intro ha0 _
  obtain ⟨hm, hn⟩ := h.mem_map (ps := x :: ps) (by
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  have hax : SepR a x := h.sepx (by
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  refine apart_of_out hn (Nat.pos_of_ne_zero ha0) hr0 fun i hi hin => ?_
  rcases hnew i hi with hx | hx
  · have hx0 : x.2 ≠ 0 := by intro h0; unfold InRange at hx; omega
    have hxn := (h.map x (List.mem_cons_self ..)).2
    exact not_both (hax ha0 hx0) hn hxn hin hx
  · have := inRange_get hm hin
    rw [hx] at this
    exact absurd this (by simp)

/-- **A move**: the first block replaced by one each byte of which was in it or not data memory. -/
theorem Lay.swap {d d' : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} (h : Lay K m d (x :: ps))
    (hkm : KeptOut m.dmem d (InAny (blks m))) {r : BitVec 64 × Nat} (hr0 : 0 < r.2) (hrn : NoWrap r.1 r.2)
    (hrm : Mapped d' r.1 r.2) (hrb : Apart r.1 r.2 base size)
    (hnew : ∀ i < r.2, InRange x.1 x.2 (r.1 + BitVec.ofNat 64 i) ∨ d.get? (r.1 + BitVec.ofNat 64 i) = none)
    (hko : KeptOut d d' (InRange x.1 x.2))
    (hlv : ∀ q, (x.2 ≠ 0 → q ≠ x.1) → q ≠ r.1 → live d' q = live d q) (hlr : live d' r.1 = some r.2) :
    Lay K m d' (ps ++ [r]) := by
  have hxn := (h.map x (List.mem_cons_self ..)).2
  have hfar : ∀ a ∈ Fx K m ++ ps, a.2 ≠ 0 → ∀ i < a.2, ¬InRange x.1 x.2 (a.1 + BitVec.ofNat 64 i) := by
    intro a ha ha0 i hi hin
    have hx0 : x.2 ≠ 0 := by intro h0; unfold InRange at hin; omega
    have hax : SepR a x := h.sepx (by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    have hn := (h.mem_map (ps := x :: ps) (by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))).2
    exact not_both (hax ha0 hx0).symm hxn hn hin (by
      unfold NoWrap at hn
      rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]; omega)
  have hmap' : ∀ a ∈ Fx K m ++ ps, Mapped d' a.1 a.2 ∧ NoWrap a.1 a.2 := by
    intro a ha
    obtain ⟨hm, hn⟩ := h.mem_map (ps := x :: ps) (by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    refine ⟨fun i hi => hko _ ?_ (hm i hi), hn⟩
    exact hfar a ha (by omega) i hi
  refine ⟨?_, fun a ha => hmap' a (List.mem_append_left _ ha), ?_, ?_, ?_⟩
  · rw [ADCallees.Sep, ← List.cons_append, ← List.append_assoc, List.pairwise_append]
    refine ⟨h.sep_tail, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    rcases List.mem_append.mp ha with ha' | ha'
    · exact h.apart_new hr0 hnew (List.mem_append_left _ ha')
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact fun _ _ => hrb.symm
    · exact h.apart_new hr0 hnew (List.mem_append_right _ ha')
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hmap' a (List.mem_append_right _ ha)
    · rw [List.mem_singleton] at ha; subst ha; exact ⟨hrm, hrn⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.nb a (List.mem_cons_of_mem _ ha)
    · rw [List.mem_singleton] at ha
      subst ha
      intro i hi
      rcases hnew i hi with hx | hx
      · have hx0 : x.2 ≠ 0 := by intro h0; unfold InRange at hx; omega
        have e : x.1 + BitVec.ofNat 64 (a.1 + BitVec.ofNat 64 i - x.1).toNat = a.1 + BitVec.ofNat 64 i := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [← e]
        exact h.nb x (List.mem_cons_self ..) _ hx
      · by_cases hb : InAny (blks m) (a.1 + BitVec.ofNat 64 i)
        · exact .inl hb
        · refine .inr ?_
          cases hq : m.dmem.get? (a.1 + BitVec.ofNat 64 i) with
          | none => rfl
          | some v =>
            have := hkm _ hb (by rw [hq]; rfl)
            rw [hx] at this
            exact absurd this (by simp)
  · intro a ha ha0
    rcases List.mem_append.mp ha with ha | ha
    · have hm := h.map a (List.mem_cons_of_mem _ ha)
      rw [hlv a.1 (fun hx0 he => ?_) (fun he => ?_)]
      · exact h.lv a (List.mem_cons_of_mem _ ha) ha0
      · have := hfar a (List.mem_append_right _ ha) ha0 0 (Nat.pos_of_ne_zero ha0)
        rw [BitVec.add_zero, he] at this
        exact this (by unfold InRange; rw [BitVec.sub_self]; simp; omega)
      · have := h.apart_new hr0 hnew (List.mem_append_right _ ha) ha0 (by omega)
        have hn := hm.2
        have hr' := hrn
        unfold NoWrap at hn hr'
        unfold Apart at this
        rw [he] at this
        omega
    · rw [List.mem_singleton] at ha; subst ha; exact hlr

/-- **A fresh block** added at the end. -/
theorem Lay.add {d d' : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps)
    (hkm : KeptOut m.dmem d (InAny (blks m))) {r : BitVec 64 × Nat} (hr0 : 0 < r.2) (hrn : NoWrap r.1 r.2)
    (hrm : Mapped d' r.1 r.2) (hrb : Apart r.1 r.2 base size)
    (hnew : ∀ i < r.2, d.get? (r.1 + BitVec.ofNat 64 i) = none) (hk : Kept d d')
    (hlv : ∀ q, q ≠ r.1 → live d' q = live d q) (hlr : live d' r.1 = some r.2) : Lay K m d' (ps ++ [r]) :=
  (h.cons0 r.1).swap hkm hr0 hrn hrm hrb (fun i hi => .inr (hnew i hi)) (KeptOut.of_kept hk _)
    (fun q _ hq => hlv q hq) hlr

/-- **A free**: the first block dropped. -/
theorem Lay.drop {d d' : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} (h : Lay K m d (x :: ps))
    (hko : KeptOut d d' (InRange x.1 x.2)) (hlv : ∀ q, q ≠ x.1 → live d' q = live d q) (hx0 : x.2 ≠ 0) :
    Lay K m d' ps := by
  have hxn := (h.map x (List.mem_cons_self ..)).2
  have hfar : ∀ a ∈ Fx K m ++ ps, a.2 ≠ 0 → ∀ i < a.2, ¬InRange x.1 x.2 (a.1 + BitVec.ofNat 64 i) := by
    intro a ha ha0 i hi hin
    have hax : SepR a x := h.sepx (by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    have hn := (h.mem_map (ps := x :: ps) (by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))).2
    exact not_both (hax ha0 hx0).symm hxn hn hin (by
      unfold NoWrap at hn
      rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]; omega)
  have hmap' : ∀ a ∈ Fx K m ++ ps, Mapped d' a.1 a.2 ∧ NoWrap a.1 a.2 := by
    intro a ha
    obtain ⟨hm, hn⟩ := h.mem_map (ps := x :: ps) (by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    exact ⟨fun i hi => hko _ (hfar a ha (by omega) i hi) (hm i hi), hn⟩
  refine ⟨h.sep_tail, fun a ha => hmap' a (List.mem_append_left _ ha),
    fun a ha => hmap' a (List.mem_append_right _ ha), fun a ha => h.nb a (List.mem_cons_of_mem _ ha),
    fun a ha ha0 => ?_⟩
  rw [hlv a.1 fun he => ?_]
  · exact h.lv a (List.mem_cons_of_mem _ ha) ha0
  · have := hfar a (List.mem_append_right _ ha) ha0 0 (Nat.pos_of_ne_zero ha0)
    rw [BitVec.add_zero, he] at this
    exact this (by unfold InRange; rw [BitVec.sub_self]; simp; omega)

end

end

end X86.Pilot.DRd
