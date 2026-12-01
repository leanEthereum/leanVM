module

public import X86.Auto.HintFld
public import X86.Pilot.MallocKit

/-!
# `Reader::hint`: the `ret` leaves of the cases that read nothing more

`retLeaf`: a leaf passing `retK` in case `t` of the record's tag: `Some` (`RecOk` of the model's hint, the reader as it
was, the registry kept) or `None` (the tag word `-1`), the writes only the result's and the frame's.
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Hint_ff2c07b7 X86.Pilot.IsaFrom X86.Pilot.FvPModel
  X86.Pilot.FvPH X86.Pilot.NodeAggCallees X86.Pilot.MallocKit
open X86.Pilot.RHint (lay)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- The footprint of a `ret` leaf: the result and the frame. -/
theorem frameOk {t : Nat} {d' : DataMem}
    (h4 : SameOutside m.dmem d' (fun a => Foot m 112 [] ((cE t).H k (entryG m 112 labs) m) a ∨
      ∃ r ∈ [1], ∃ b n, ((cE t).regions (entryG m 112 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    SameOutside m.dmem d' (fun a => InRange (outP m) 40 a ∨ InRange (F m) 112 a) :=
  h4.mono fun a h => by
    rcases h with (h | ⟨o, ho, _⟩ | ⟨o, ho, _⟩) | ⟨r, hr, b, n, hb, h⟩
    · exact .inr h
    · exact absurd ho List.not_mem_nil
    · exact absurd ho List.not_mem_nil
    · rw [List.mem_singleton] at hr
      subst hr
      have hb' : some (outP m, 40) = some (b, n) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact .inl h

/-- A range apart from the result and the frame has no byte of either. -/
theorem notP0 (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (ho : Apart a n (outP m) 40)
    (hk : Apart a n (F m) 120) {i : Nat} (hi : i < n) :
    ¬(InRange (outP m) 40 (a + BitVec.ofNat 64 i) ∨ InRange (F m) 112 (a + BitVec.ofNat 64 i)) := by
  rintro (h | h)
  · exact not_inRange_of_apart ho hn hpre.oNw hi h
  · exact not_inRange_of_apart (hk.mono (Nat.le_refl _) (by omega)) hn
      (by have := hpre.kNw; unfold NoWrap at *; omega) hi h

/-- What a change in the result and the frame leaves: the registry, the reader's words and bytes. -/
theorem keep {d' : DataMem} (hpre : Pre m)
    (h : SameOutside m.dmem d' (fun a => InRange (outP m) 40 a ∨ InRange (F m) 112 a)) :
    (∀ q, live d' q = live m.dmem q) ∧ rdG d' m = rdG m.dmem m := by
  have hb := (AllocModel.base_nw : NoWrap base size)
  refine ⟨live_eq h fun i hi => notP0 hpre hb hpre.oG.symm hpre.kG.symm hi, ?_⟩
  have w1 : word d' (selfP m) = word m.dmem (selfP m) :=
    h.word fun i hi => notP0 hpre hpre.sNw hpre.so hpre.ks.symm (by omega)
  have w2 : word d' (selfP m + BitVec.ofNat 64 8) = word m.dmem (selfP m + BitVec.ofNat 64 8) :=
    h.word fun i hi => by
      rw [← add_ofNat_add]
      exact notP0 hpre hpre.sNw hpre.so hpre.ks.symm (by omega)
  unfold rdG
  rw [w1, w2]
  exact h.bytesOf fun i hi => notP0 hpre hpre.dNw (hpre.dO (by unfold rl; omega)) (hpre.dK (by unfold rl; omega)) hi

omit [XHostV] in
theorem post_weak {d' : DataMem}
    (h : SameOutside m.dmem d' (fun a => InRange (outP m) 40 a ∨ InRange (F m) 112 a)) :
    SameOutside m.dmem d' (fun a => InRange (outP m) 40 a ∨ InRange (selfP m) 16 a ∨ InRange (F m) 112 a ∨
      InRange (winBase m 112 cw) (stack + cw) a ∨ InRange base size a ∨ m.dmem.get? a = none) :=
  h.mono fun a ha => by
    rcases ha with ha | ha
    · exact .inl ha
    · exact .inr (.inr (.inl ha))

/-- **A `ret` leaf of a case that reads nothing more.** -/
theorem retLeaf (hpre : Pre m) {t : Nat} (ht : t ∈ pureTags) (hc0 : caseOf m = t)
    (hasm : CondsOk (E k m t) (asmA t)) (hiff : hintOk ((wl m).drop 1) = true ↔ CondsOk (E k m t) (okA t))
    {lf : Leaf} (hr : retK t lf = true) {st' : MachineState} (hm : Match (E k m t) lf.S st'.data)
    (hc : CondsOk (E k m t) lf.conds) (hpc : st'.pc = X86.retOf m) (hsp : rspOf st'.data = rspOf m + 8#64)
    (h3 : Saved m st'.data)
    (h4 : SameOutside m.dmem st'.data.dmem (fun a => Foot m 112 [] ((cE t).H k (entryG m 112 labs) m) a ∨
      ∃ r ∈ [1], ∃ b n, ((cE t).regions (entryG m 112 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    Ret m st' := by
  have hf := frameOk h4
  obtain ⟨hL, hRd⟩ := keep hpre hf
  have hw := post_weak hf
  unfold retK at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hr
  obtain ⟨hreg, hr⟩ := hr
  rcases hr with ⟨⟨hT, hlay⟩, hsub⟩ | ⟨hT, hhit⟩
  · -- `Some`
    have hok : hintOk ((wl m).drop 1) = true := hiff.mpr (condsSub_ok hsub hc)
    have hu := wg (m := m) (j := 0) (by decide)
    have hcase : (u32At m.dmem (wP m) 4 < 16 ∧ u32At m.dmem (wP m) 4 = t) ∨
        (¬ u32At m.dmem (wP m) 4 < 16 ∧ t = 16) := by
      unfold caseOf at hc0
      by_cases hu : u32At m.dmem (wP m) 4 < 16
      · left
        simp only [hu, ↓reduceIte] at hc0
        exact ⟨hu, hc0⟩
      · right
        simp only [hu, ↓reduceIte] at hc0
        exact ⟨hu, hc0.symm⟩
    have ht16 : t < 16 := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, rfl⟩
      · omega
      · have := condsSub_ok hsub hc
        simp_all [okA, asmA, CondsOk, AllOf]
    have hu0 : u32At m.dmem (wP m) 4 = t := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, rfl⟩
      · exact h2
      · omega
    have htag : ((wl m).drop 1).getD 0 0 = t := by rw [hu]; exact hu0
    have hrun := hintR_pure ht ht16 hok htag (rdG m.dmem m)
    refine ⟨hpc, hsp, ?_, fun h => ?_, hw, h3⟩
    · intro hv g' h'
      rw [hrun] at h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      unfold layOk at hlay
      refine ⟨⟨(wl m).drop 1, by simp [wl], fun x hx => ?_, ⟨rdG m.dmem m, rdG m.dmem m, hrun⟩, fun p hp => ?_,
        fun o e h => ?_⟩, hRd, fun q hq => absurd (hL q) hq⟩
      · unfold wl at hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hx)
        exact u32_lt hpre (by have := List.mem_range.mp hj; omega)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · show (rvOut _ m).getD (0 / 4) 0 = _
          rw [rvOut_get (by decide), htag]
          exact tagVal hpre hm hreg (by omega) hT
        · rw [htag] at hp'
          have hp2 := lay_sub ht16 _ hp'
          obtain ⟨h1, h9, h4, h40⟩ := lay_facts t ht16 p hp2
          have hd : kind t p.1 ≠ .cpy → u32At m.dmem (wP m) (4 * (p.1 + 1)) < 2 := fun hk => by
            have := hd_of_ok hok htag hk
            rwa [wg (m := m) (by omega)] at this
          rw [rvOut_get (by omega), show 4 * (p.2 / 4) = p.2 by omega,
            fld_val hpre hm hreg h1 h9 h40 hd (List.all_eq_true.mp hlay p hp2), wg (m := m) (by omega)]
      · rw [htag, rhVec_none t ht] at h
        cases h
    · rw [hrun] at h
      cases h
  · -- `None`
    have hbad : hintOk ((wl m).drop 1) = false := by
      cases hk : hintOk ((wl m).drop 1)
      · rfl
      · exact (condsHit_false hhit (hiff.mp hk) hc).elim
    have hnone : (hintR ((wl m).drop 1)).run (rdG m.dmem m) = none := by
      unfold hintR
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨hpc, hsp, fun hv g' h => ?_, fun _ => ⟨tagVal hpre hm hreg (by decide) hT, fun q => .inl (hL q)⟩, hw, h3⟩
    rw [hnone] at h
    cases h

end

end

end X86.Auto.Hint
