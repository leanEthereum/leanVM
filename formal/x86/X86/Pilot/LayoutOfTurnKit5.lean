module

public import X86.Pilot.LayoutOfTurnKit4

/-!
# `cpu::layout::layout_of`: the flush loop's state through the pulled side's store

With a `Vec<Coord>` stored in the pulled side's spare slot `iq` and its length word `iq + 1`, by a change `XOkS` for
that slot, the loop's state has one more pulled (`FS.pullS`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- **One more pulled**: the `Vec<Coord>` at `e` stored in the pulled side's slot `iq`, its length word `iq + 1`. -/
theorem FS.pullS {m : MachineData} {t : Nat} {d0 : DataMem} {ip iq : Nat} {st st' : MachineState}
    (h : FS m t d0 ip iq st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : XOkS m st.data.dmem (InRange (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * iq)) 24) X)
    (hw : ∀ o ∈ fsW, o ≠ 48 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (h48 : word st'.data.dmem (F m + 48#64) = BitVec.ofNat 64 (iq + 1))
    (hroom : iq < capAt st.data.dmem (F m + 32#64)) {e : BitVec 64}
    (he : VCAt m d0 st.data.dmem (hs0 m) e (pullC m t iq))
    (hw0 : word st'.data.dmem (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * iq)) = word st.data.dmem e)
    (hw8 : word st'.data.dmem (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * iq) + 8#64) =
      word st.data.dmem (e + 8#64))
    (hw16 : word st'.data.dmem (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * iq) + 16#64) =
      word st.data.dmem (e + 16#64))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) (hfx : TFix m t d0 st') (hsp : rspOf st'.data = F m)
    (h13 : reg st'.data .r13 = F m + 160#64) : FS m t d0 ip (iq + 1) st' := by
  have hk0 := h.fx.k0
  have wk : ∀ o ∈ fsW, o ≠ 48 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho hne => hf.word (hw o ho hne)
  have hc0 : capAt st.data.dmem (F m + 32#64) ≠ 0 := by omega
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.pull.own hc0
  have hql := h.pull.len
  rw [pullCs_len] at hql
  have hmiss : ∀ a, d0.get? a = none → ¬InRange base size a → (st.data.dmem.get? a).isSome →
      ¬InRange (ptrAt st.data.dmem (F m + 32#64)) (capAt st.data.dmem (F m + 32#64) * 24) a → ¬X a :=
    fun a h0 hg hs hb => hX.miss hk0 h0 hg hs fun hS => hb (slot_in q4 hroom hS)
  have hYX : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → ¬X a := fun a ha =>
    hmiss a ha.1 ha.2.2.1 ha.2.1 (ha.2.2.2.2 _ (by simp [hs0]) hc0)
  have hh := hs0_keep (m := m) (d := st.data.dmem) (d' := st'.data.dmem) fun o ho => wk o (by
    simp only [fsW, List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by unfold rowP; exact wk 352 (by simp [fsW]) (by omega)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; rw [wk 344 (by simp [fsW]) (by omega)]
  have hY : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → Yn m d0 st'.data.dmem (hs0 m) a := fun a ha =>
    ha.keepH hf hp hc hh (hYX a ha)
  have hrow := h.row
  have hrp := h.rp _ (by simp [hs0]) hc0
  have hrow' : RowAt m t d0 st'.data.dmem := by
    refine hrow.keepG hf (fun j hj => ?_) (fun i hi => hmiss _ (hrow.f0 i hi)
      (not_inRange_of_apart hrow.rg hrow.nw AllocModel.base_nw hi) (hrow.map i hi)
      (not_inRange_of_apart hrp.symm hrow.nw q4 hi)) (hlv _ ?_)
    · have e : F m + 344#64 + BitVec.ofNat 64 j =
          F m + BitVec.ofNat 64 (344 + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8) := by
        rw [show (344#64 : BitVec 64) = BitVec.ofNat 64 344 from rfl, off2, off2]; congr 2; omega
      rw [e]
      refine hw _ ?_ ?_ _ (by omega)
      · rcases (show j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 by omega) with h' | h' | h' <;> rw [h'] <;> simp [fsW]
      · omega
    · have := hrow.map 0 (by have := hrow.cap; have := widths_pos h.t6; omega)
      rwa [BitVec.add_zero] at this
  have hpull : VVAt m d0 st'.data.dmem (hs0 m) (F m + 32#64) (pullCs m t (iq + 1)) := by
    rw [pullCs_succ]
    refine h.pull.pushG hf hYX hY hk (hh _ (by simp [hs0])).1 (hh _ (by simp [hs0])).2 ?_ (by rw [pullCs_len]; omega)
      (fun j hj => ?_) (by rw [pullCs_len]; exact hw0) (by rw [pullCs_len]; exact hw8)
      (by rw [pullCs_len]; exact hw16) (hlv _ ?_) he
    · rw [pullCs_len]; unfold lenAt; rw [show F m + 32#64 + BitVec.ofNat 64 16 = F m + 48#64 by rw [off2], h48]
      rw [BitVec.toNat_ofNat]; have := h.pull.c63; omega
    · rw [pullCs_len] at hj
      intro hx
      rcases hX _ hx with h1 | h1 | h1 | h1
      · have := hk0 _ h1; rw [q6 j (by omega)] at this; exact absurd this (by decide)
      · exact not_inRange_of_apart q5 q4 AllocModel.base_nw (by omega) h1
      · have := q3 j (by omega); rw [h1] at this; exact absurd this (by decide)
      · exact slot_miss q4 hroom hj h1
    · have := q3 0 (by omega); rwa [BitVec.add_zero] at this
  have hpush : VVAt m d0 st'.data.dmem (hs0 m) (F m + 104#64) (pushCs m t ip) := by
    refine h.push.keepG hf hYX hY hk (hh _ (by simp [hs0])).1 (hh _ (by simp [hs0])).2
      (by unfold lenAt; rw [off2]; exact congrArg BitVec.toNat (wk 120 (by simp [fsW]) (by omega)))
      (fun j hj => ?_) (fun hp0 => hlv _ ?_)
    · have hp0 : capAt st.data.dmem (F m + 104#64) ≠ 0 := fun z => by
        have := h.push.le; have := h.push.len; omega
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.push.own hp0
      have := h.push.le
      have := h.push.len
      have hj' : j < capAt st.data.dmem (F m + 104#64) * 24 := by omega
      refine hmiss _ (p6 j hj') (not_inRange_of_apart p5 p4 AllocModel.base_nw hj') (p3 j hj') ?_
      exact not_inRange_of_apart (h.ap hp0 hc0) p4 q4 hj'
    · obtain ⟨-, -, p3, -⟩ := h.push.own hp0
      have := p3 0 (by omega); rwa [BitVec.add_zero] at this
  refine ⟨h.t6, hsp, hfx, hrow', h13, h.tw.keep hf fun p hp' j hj => ?_, hpush, hpull, ?_, ?_⟩
  · simp only [twS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> exact hw _ (by simp [fsW]) (by omega) j hj
  · rw [(hh _ (by simp [hs0])).1, (hh _ (by simp [hs0])).2, (hh (F m + 32#64) (by simp [hs0])).1,
      (hh (F m + 32#64) (by simp [hs0])).2]
    exact h.ap
  · intro v hv
    rw [(hh v hv).1, (hh v hv).2, hp, hc]
    exact h.rp v hv

end

end X86.Pilot.LayoutOf
