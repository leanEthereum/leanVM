module

public import X86.Pilot.LayoutOfTurnS185a

/-!
# `cpu::layout::layout_of`: the swap

The flushes' state with the headers moved (`swapFSC`: the push side's from 104 to 32, the pulled side's from 32 to
80, each coordinate's bytes now off the buffers of the moved headers), and the swap's step to `__rust_alloc`
(`stepT185`, to `AC`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS ralL)
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A header's three words from three words equal to another's. -/
theorem hdr_of {d d' : DataMem} {a a' : BitVec 64}
    (h : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → word d' (a' + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o)) :
    capAt d' a' = capAt d a ∧ ptrAt d' a' = ptrAt d a ∧ lenAt d' a' = lenAt d a := by
  refine ⟨?_, h 8 (.inr (.inl rfl)), by unfold lenAt; rw [h 16 (.inr (.inr rfl))]⟩
  unfold capAt
  have := h 0 (.inl rfl)
  rw [BitVec.add_zero, BitVec.add_zero] at this
  rw [this]

variable [XHost] [AllocModel]

/-- The swap's writes are data bytes at the turn's base. -/
theorem x185_d0 {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {a : BitVec 64}
    (hx : X185 m a) : (d0.get? a).isSome := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  refine hk0 _ (win_some hpre ?_)
  rw [inRange_iff (by omega)]
  unfold X185 at hx
  omega

/-- **The flushes' state with the headers moved.** -/
theorem swapFSC {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {st st1 : MachineState}
    (h : FS m t d0 (nFl t) (nFl t) st) (hfx : TFix m t d0 st1) (h13 : reg st1.data .r13 = F m + 160#64)
    (hsw : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 →
      word st1.data.dmem (F m + BitVec.ofNat 64 (32 + o)) = word st.data.dmem (F m + BitVec.ofNat 64 (104 + o)) ∧
      word st1.data.dmem (F m + BitVec.ofNat 64 (80 + o)) = word st.data.dmem (F m + BitVec.ofNat 64 (32 + o)))
    (hf : SameOutside st.data.dmem st1.data.dmem (X185 m)) (hk : Kept st.data.dmem st1.data.dmem)
    (hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q) : FSC m t d0 (hs1 m) st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 := h.fx.k0
  have hmiss : ∀ a, d0.get? a = none → ¬X185 m a := fun a h0 hx => by
    have := x185_d0 hpre hk0 hx; rw [h0] at this; exact absurd this (by decide)
  have hfw : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 32 ∨ 56 ≤ o) → (o + 8 ≤ 80 ∨ 104 ≤ o) → (o + 8 ≤ 368 ∨ 416 ≤ o) →
      ∀ j < 8, ¬X185 m (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho h1 h2 h3 j hj hx => by
    unfold X185 at hx
    rw [off2, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have e32 : capAt st1.data.dmem (F m + 32#64) = capAt st.data.dmem (F m + 104#64) ∧
      ptrAt st1.data.dmem (F m + 32#64) = ptrAt st.data.dmem (F m + 104#64) ∧
      lenAt st1.data.dmem (F m + 32#64) = lenAt st.data.dmem (F m + 104#64) :=
    hdr_of fun o ho => by rw [off2, off2]; exact (hsw o ho).1
  have e80 : capAt st1.data.dmem (F m + 80#64) = capAt st.data.dmem (F m + 32#64) ∧
      ptrAt st1.data.dmem (F m + 80#64) = ptrAt st.data.dmem (F m + 32#64) ∧
      lenAt st1.data.dmem (F m + 80#64) = lenAt st.data.dmem (F m + 32#64) :=
    hdr_of fun o ho => by rw [off2, off2]; exact (hsw o ho).2
  have wk : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 32 ∨ 56 ≤ o) → (o + 8 ≤ 80 ∨ 104 ≤ o) → (o + 8 ≤ 368 ∨ 416 ≤ o) →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 h3 => hf.word (hfw o ho h1 h2 h3)
  have hc : rowC m st1.data.dmem = rowC m st.data.dmem := by
    unfold rowC; rw [wk 344 (by omega) (by omega) (by omega) (by omega)]
  have hp : rowP m st1.data.dmem = rowP m st.data.dmem := wk 352 (by omega) (by omega) (by omega) (by omega)
  have hY : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → Yn m d0 st1.data.dmem (hs1 m) a := by
    intro a ⟨y1, y2, y3, y4, y5⟩
    refine ⟨y1, by rw [hf a (hmiss a y1)]; exact y2, y3, by rw [hp, hc]; exact y4, fun v hv => ?_⟩
    simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rw [e32.1, e32.2.1]; exact y5 _ (by simp [hs0])
    · rw [e80.1, e80.2.1]; exact y5 _ (by simp [hs0])
  have hYX : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → ¬X185 m a := fun a ha => hmiss a ha.1
  have hbuf : ∀ {v : BitVec 64} {css : List (List Coord)}, VVAt m d0 st.data.dmem (hs0 m) v css →
      ∀ j < 24 * lenAt st.data.dmem v, ¬X185 m (ptrAt st.data.dmem v + BitVec.ofNat 64 j) := by
    intro v css hv j hj
    have hl := hv.len
    have hle := hv.le
    obtain ⟨-, -, -, -, -, o6⟩ := hv.own (by omega)
    exact hmiss _ (o6 j (by omega))
  have hlvb : ∀ {v : BitVec 64} {css : List (List Coord)}, VVAt m d0 st.data.dmem (hs0 m) v css →
      capAt st.data.dmem v ≠ 0 → live st1.data.dmem (ptrAt st.data.dmem v) = live st.data.dmem (ptrAt st.data.dmem v) :=
    fun _ _ => hlv _
  have hrow := h.row.keepG hf (fhdr fun o ho => hfw o (by omega) (by omega) (by omega) (by omega))
    (fun i hi => hmiss _ (h.row.f0 i hi)) (hlv _)
  have htw : WordsAt st1.data.dmem (F m) (twS t) := h.tw.keep hf fun p hp' j hj => by
    simp only [twS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> exact hfw _ (by omega) (by omega) (by omega) (by omega) j hj
  refine ⟨h.t6, hfx, hrow, h13, fun p hp' => htw p (by
      simp only [twW, twS, List.mem_cons, List.not_mem_nil, or_false] at hp' ⊢
      rcases hp' with h1 | h1 | h1 <;> simp [h1]),
    h.push.moveH hf hYX hY hk e32.1 e32.2.1 e32.2.2 (hbuf h.push) (hlvb h.push),
    h.pull.moveH hf hYX hY hk e80.1 e80.2.1 e80.2.2 (hbuf h.pull) (hlvb h.pull), ?_, ?_⟩
  · rw [e32.1, e32.2.1, e80.1, e80.2.1]
    exact h.ap
  · intro v hv
    rw [hp, hc]
    simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rw [e32.1, e32.2.1]; exact h.rp _ (by simp [hs0])
    · rw [e80.1, e80.2.1]; exact h.rp _ (by simp [hs0])

/-- **The swap**, to the count columns' `__rust_alloc`. -/
theorem stepT185 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    (st : MachineState) (h : B185 k m t d0 st) : Eventually stepX (AC k m t d0) st := by
  refine walk185 hp hpre st h fun st1 env hok hfx hsp hdi hsi hbx hbp h12 h15 h13 hsw hf hk hlv => .done _ ?_
  have w16 : word st.data.dmem (F m + BitVec.ofNat 64 16) = baseT t := h.fs.tw (16, baseT t) (by simp [twS])
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine ⟨⟨env, hok⟩, swapFSC hpre h.fs hfx h13 hsw hf hk hlv, hsp, ?_, hdi, hsi, hbx, hbp, h12, h15⟩
  refine (hf.word fun j hj hx => ?_).trans w16
  unfold X185 at hx
  rw [off2, toNat_add_ofNat _ _ (by omega)] at hx
  omega

end

end X86.Pilot.LayoutOf
