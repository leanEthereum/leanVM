module

public import X86.Pilot.LayoutOfMidS280

/-!
# `cpu::layout::layout_of`: the body after the three `table_blocks` calls and the row's `free`

The three sides done are the model's blocks of the tables below `t + 1` (`side3_push`, `side3_pull`, `side3_count`);
through `free` of the row and a callee window below the frame, the calls' state with every side done gives the body
(`bodyFin`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS)

@[expose] public section

section
variable [XHost]

theorem side3_push (m : MachineData) (t : Nat) : sideB m t 3 0 = pushOf m (t + 1) := by
  simp only [sideB, show (0 : Nat) < 3 from by decide, ite_true, oldB, newB, css, pushOf, pushM_succ]
  congr 1
  simp [pushCs, pushT, nFl, List.map_map]

theorem side3_pull (m : MachineData) (t : Nat) : sideB m t 3 1 = pullOf m (t + 1) := by
  simp only [sideB, show (1 : Nat) < 3 from by decide, ite_true, oldB, newB, css, pullOf, pullM_succ]
  congr 1
  simp [pullCs, pullT, nFl, List.map_map]

theorem side3_count (m : MachineData) (t : Nat) : sideB m t 3 2 = countOf m (t + 1) := by
  simp only [sideB, show (2 : Nat) < 3 from by decide, ite_true, oldB, newB, css, countOf, countM_succ]
  congr 1
  simp [cntCs, countT, colC, nCc, ccS, List.map_map]

end

variable [XHost] [AllocModel]

/-- **The body after the row's `free`**: every side done, the row's bytes and a window below the frame changed, the
registry's entries other than the row's kept. -/
theorem bodyFin {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d d' : DataMem} (h : MS m t d0 3 d)
    {Wn : BitVec 64 → Prop} (hWn : ∀ x, Wn x → InRange (W m) wN x ∧ x.toNat < (F m).toNat)
    (hf : SameOutside d d' fun x => InRange (rowP m d) (rowC m d * 8) x ∨ InRange base size x ∨ Wn x)
    (hk : ∀ q, ¬InRange (rowP m d) (rowC m d * 8) q → (d.get? q).isSome → (d'.get? q).isSome)
    (hlv : ∀ q, q ≠ rowP m d → live d' q = live d q) : Body m d' (t + 1) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hr := h.row
  have hrc := hr.cap
  have hwp := widths_pos h.t6
  have rF : ∀ b < rowC m d * 8, m.dmem.get? (rowP m d + BitVec.ofNat 64 b) = none := fun b hb =>
    fresh_of_kept h.k0 (hr.f0 b hb)
  -- What the change misses: bytes fresh at the entry off the row and the registry; frame bytes.
  have hWf : ∀ x, m.dmem.get? x = none → ¬Wn x := fun x hx hw => by
    obtain ⟨i, hi, e⟩ := in_off' (hWn x hw).1
    have := hpre.wMap i (by omega_only [hi])
    rw [← e, hx] at this
    exact absurd this (by decide)
  have hfr : ∀ o, o + 24 ≤ 944 → ∀ j < 24, ¬(InRange (rowP m d) (rowC m d * 8) (F m + BitVec.ofNat 64 (o + j)) ∨
      InRange base size (F m + BitVec.ofNat 64 (o + j)) ∨ Wn (F m + BitVec.ofNat 64 (o + j))) := by
    intro o ho j hj hx
    have hm : (m.dmem.get? (F m + BitVec.ofNat 64 (o + j))).isSome := by
      have := frM hpre (o := o + j) (n := 1) (by omega_only [ho, hj]) 0 (by decide)
      rwa [BitVec.add_zero] at this
    rcases hx with hx | hx | hx
    · exact notIn_some rF hm hx
    · have hwG := hpre.wG
      have hbw := AllocModel.base_nw
      unfold Apart at hwG
      unfold NoWrap at hbw
      rw [inRange_iff hbw, toNat_add_ofNat _ _ (by omega_only [g1, g4, ho, hj])] at hx
      omega_only [hx, hwG, g0, g1, g3, g5, ho, hj]
    · have := (hWn _ hx).2
      rw [toNat_add_ofNat _ _ (by omega_only [g1, g4, ho, hj])] at this
      omega_only [this]
  have hH : ∀ o, o + 24 ≤ 944 → capAt d' (F m + BitVec.ofNat 64 o) = capAt d (F m + BitVec.ofNat 64 o) ∧
      ptrAt d' (F m + BitVec.ofNat 64 o) = ptrAt d (F m + BitVec.ofNat 64 o) ∧
      lenAt d' (F m + BitVec.ofNat 64 o) = lenAt d (F m + BitVec.ofNat 64 o) := fun o ho => by
    have wk : ∀ j, j + 8 ≤ 24 → word d' (F m + BitVec.ofNat 64 (o + j)) = word d (F m + BitVec.ofNat 64 (o + j)) :=
      fun j hj => hf.word fun i hi => by rw [off2, Nat.add_assoc]; exact hfr o ho (j + i) (by omega_only [hj, hi])
    refine ⟨by unfold capAt; have := wk 0 (by omega_only []); rw [Nat.add_zero] at this; rw [this], ?_, ?_⟩
    · unfold PushKit.ptrAt; rw [off2]; exact wk 8 (by omega_only [])
    · unfold lenAt; rw [off2, wk 16 (by omega_only [])]
  have hO : ∀ i < 3, capAt d' (vo m i) = capAt d (vo m i) ∧ ptrAt d' (vo m i) = ptrAt d (vo m i) ∧
      lenAt d' (vo m i) = lenAt d (vo m i) := fun i hi => hH _ (by omega_only [hi])
  -- A byte of a buffer fresh at the entry and off the row is kept.
  have hkB : ∀ x, m.dmem.get? x = none → ¬InRange (rowP m d) (rowC m d * 8) x → ¬InRange base size x →
      d'.get? x = d.get? x := fun x h1 h2 h3 => hf x fun hx => by
    rcases hx with hx | hx | hx
    · exact h2 hx
    · exact h3 hx
    · exact hWf x h1 hx
  have hYc : ∀ a, YM m 3 d a → Yc m d' a := fun a ⟨y1, y2, y3, y4, y5, _⟩ =>
    ⟨y1, by rw [hkB a y1 y4 y3]; exact y2, y3, fun v hv hc => by
      obtain ⟨i, hi, rfl⟩ := vH_vo hv
      rw [(hO i hi).1] at hc
      rw [(hO i hi).1, (hO i hi).2.1]
      exact y5 i hi hc⟩
  have hbl : ∀ i < 3, ∀ {bs : List BlockM}, BlocksAt d (YM m 3 d) (vo m i) bs → BlocksAt d' (Yc m d') (vo m i) bs := by
    intro i hi bs ⟨hl, hb⟩
    obtain ⟨c1, c2, c3⟩ := hO i hi
    obtain ⟨b1, -, -, b4⟩ := h.buf i hi
    refine ⟨c3.trans hl, fun j hj => ?_⟩
    rw [c2]
    have hc : capAt d (vo m i) ≠ 0 := by rw [← hl] at hj; omega_only [hj, b1]
    obtain ⟨-, -, -, bn, bg, bf⟩ := b4 hc
    refine BlockAt.keep hf (hb j hj) (fun o ho hx => ?_) (fun a ha hx => ?_) hYc
    · rw [off2] at hx
      rw [← hl] at hj
      have hb' : 80 * j + o < capAt d (vo m i) * 80 := by omega_only [hj, b1, ho]
      rcases hx with hx | hx | hx
      · exact ap_out (h.rb i hi hc) hr.nw bn (in_self bn hb') hx
      · exact not_inRange_of_apart bg bn AllocModel.base_nw hb' hx
      · exact hWf _ (bf _ hb') hx
    · rcases hx with hx | hx | hx
      · exact ha.2.2.2.1 hx
      · exact ha.2.2.1 hx
      · exact hWf a ha.1 hx
  refine ⟨?_, ?_, ?_, fun v hv => ?_, fun v hv v' hv' hne hc hc' => ?_, (h.fr.trans hf).mono fun a ha => ?_,
    fun q hq => hk q (notIn_some rF hq) (h.kp q hq), fun q hq => ?_⟩
  · have := hbl 0 (by decide) (h.bl 0 (by decide)); rwa [side3_push] at this
  · have := hbl 1 (by decide) (h.bl 1 (by decide)); rwa [side3_pull] at this
  · have := hbl 2 (by decide) (h.bl 2 (by decide)); rwa [side3_count] at this
  · obtain ⟨i, hi, rfl⟩ := vH_vo hv
    obtain ⟨c1, c2, c3⟩ := hO i hi
    obtain ⟨b1, b2, b3, b4⟩ := h.buf i hi
    unfold BufOk
    rw [c1, c2, c3]
    refine ⟨b1, b2, b3, fun hc => ?_⟩
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := b4 hc
    have hne : ptrAt d (vo m i) ≠ rowP m d := fun e => by
      have h1 := in_self hr.nw (b := 0) (by omega_only [hrc, hwp])
      have h2 := in_self d4 (b := 0) (by omega_only [hc])
      rw [BitVec.add_zero] at h1 h2
      have := ap_out (h.rb i hi hc) hr.nw d4 h2
      rw [e] at this
      exact this h1
    refine ⟨d1, by rw [hlv _ hne]; exact d2, fun b hb => ?_, d4, d5, d6⟩
    · exact hk _ (ap_out (h.rb i hi hc) hr.nw d4 (in_self d4 hb)) (d3 b hb)
  · obtain ⟨i, hi, rfl⟩ := vH_vo hv
    obtain ⟨j, hj, rfl⟩ := vH_vo hv'
    rw [(hO i hi).1] at hc ⊢; rw [(hO j hj).1] at hc' ⊢; rw [(hO i hi).2.1, (hO j hj).2.1]
    exact h.ap i hi j hj (fun e => hne (by rw [e])) hc hc'
  · rcases ha with ha | ha
    · exact ha
    · rcases ha with hx | hx | hx
      · obtain ⟨i, hi, rfl⟩ := in_off' hx
        exact .inr (.inr (.inr (rF i hi)))
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inl (hWn _ hx).1)
  · have hne : q ≠ rowP m d := fun e => by
      rw [e] at hq
      have := rF 0 (by omega_only [hrc, hwp])
      rw [BitVec.add_zero] at this
      rw [this] at hq
      exact absurd hq (by decide)
    rw [hlv q hne]
    exact h.lv q hq

end

end X86.Pilot.LayoutOf
