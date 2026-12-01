module

public import X86.Pilot.LayoutOfTurnDefs5

/-!
# `cpu::layout::layout_of`: the flushes' state after the swap, through a change

A `Vec<Coord>` and a `Vec<Vec<Coord>>` read at another header, the headers their coordinates' bytes miss changed
(`VCAt.moveH`, `VVAt.moveH`). The state after the swap (`FSC`) through a change missing its frame words, the
coordinates' bytes, the buffers and the row (`FSC.keepG`), or one whose bytes are the entry's data bytes, the
registry or bytes not data memory before it (`FSC.keepX`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **A `Vec<Coord>` read at another header**, the headers its bytes miss changed. -/
theorem VCAt.moveH {m : MachineData} {d0 d d' : DataMem} {hs hs' : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs' a) {e e' : BitVec 64} (h0 : word d' e' = word d e)
    (h8 : word d' (e' + 8#64) = word d (e + 8#64)) (h16 : word d' (e' + 16#64) = word d (e + 16#64))
    {cs : List Coord} (h : VCAt m d0 d hs e cs) : VCAt m d0 d' hs' e' cs := by
  refine ⟨h0.trans h.cap, h16.trans h.len, fun z => h8.trans (h.dg z), h.l63, by rw [h8]; exact h.nw,
    fun j hj => by rw [h8]; exact hY _ (h.y j hj), fun j hj => ?_⟩
  rw [h8]
  refine CoordAt.mono hY (CoordAt.congr hf (fun a ha _ => hYX a ha) (h.c j hj) fun i hi => ?_)
  rw [off2]
  exact hYX _ (h.y _ (by omega))

/-- **A `Vec<Vec<Coord>>` read at another header**: the header's words, its elements' bytes missed, its buffer's
entry kept. -/
theorem VVAt.moveH {m : MachineData} {d0 d d' : DataMem} {hs hs' : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs' a) (hk : Kept d d') {h h' : BitVec 64}
    (h0 : capAt d' h' = capAt d h) (h8 : ptrAt d' h' = ptrAt d h) (h16 : lenAt d' h' = lenAt d h)
    (hbuf : ∀ j < 24 * lenAt d h, ¬X (ptrAt d h + BitVec.ofNat 64 j))
    (hlv : capAt d h ≠ 0 → live d' (ptrAt d h) = live d (ptrAt d h)) {css : List (List Coord)}
    (hv : VVAt m d0 d hs h css) : VVAt m d0 d' hs' h' css := by
  refine ⟨h16.trans hv.len, by rw [h0]; exact hv.le, by rw [h0]; exact hv.c63,
    fun z => by rw [h8]; exact hv.dg (by rw [← h0]; exact z), fun z => ?_, fun i hi => ?_⟩
  · rw [h0] at z
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own z
    rw [h0, h8]
    exact ⟨o1, (hlv z).trans o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [h8]
    have hl := hv.len
    have hi' : i < lenAt d h := by omega
    refine (hv.el i hi).moveH hf hYX hY ?_ (el_words hf hbuf hi' (o := 8) (by omega))
      (el_words hf hbuf hi' (o := 16) (by omega))
    have := el_words hf hbuf hi' (o := 0) (by omega)
    rwa [BitVec.add_zero] at this

omit [AllocModel] in
/-- A header's three words kept by a change missing its 24 bytes. -/
theorem hdr3 {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {h : BitVec 64}
    (hhd : ∀ j < 24, ¬X (h + BitVec.ofNat 64 j)) :
    capAt d' h = capAt d h ∧ ptrAt d' h = ptrAt d h ∧ lenAt d' h = lenAt d h := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (h + BitVec.ofNat 64 o) = word d (h + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun j hj => by rw [off2]; exact hhd _ (by omega)
  refine ⟨by unfold capAt; have := hw 0 (by omega); rw [BitVec.add_zero] at this; rw [this], hw 8 (by omega), ?_⟩
  unfold lenAt; rw [hw 16 (by omega)]

omit [AllocModel] in
/-- A frame header's 24 bytes from its three frame words. -/
theorem fhdr {m : MachineData} {X : BitVec 64 → Prop} {v : Nat}
    (hw : ∀ o, o = v ∨ o = v + 8 ∨ o = v + 16 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) :
    ∀ j < 24, ¬X (F m + BitVec.ofNat 64 v + BitVec.ofNat 64 j) := by
  intro j hj
  have e : F m + BitVec.ofNat 64 v + BitVec.ofNat 64 j =
      F m + BitVec.ofNat 64 (v + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8) := by rw [off2, off2]; congr 2; omega
  rw [e]
  refine hw _ ?_ _ (by omega)
  rcases (show j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 by omega) with h | h | h <;> rw [h] <;> omega

/-- The frame words the flushes' state after the swap reads. -/
def fcW : List Nat := [24, 32, 40, 48, 64, 80, 88, 96, 136, 344, 352, 360]

/-- **The flushes' state after the swap kept** by a change missing its frame words, its coordinates' bytes, the two
buffers' and the row's, keeping the registry's entries at data bytes, with `TFix` and R13 after it. -/
theorem FSC.keepG [XHostV] {m : MachineData} {t : Nat} {d0 : DataMem} {hs hs' : List (BitVec 64)}
    {st st' : MachineState} (h : FSC m t d0 hs st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hYX : ∀ a, Yn m d0 st.data.dmem hs a → ¬X a)
    (hY : ∀ a, Yn m d0 st.data.dmem hs a → Yn m d0 st'.data.dmem hs' a)
    (hbuf : ∀ v ∈ hs1 m, capAt st.data.dmem v ≠ 0 →
      ∀ j < capAt st.data.dmem v * 24, ¬X (ptrAt st.data.dmem v + BitVec.ofNat 64 j))
    (hrow : ∀ i < rowC m st.data.dmem * 8, ¬X (rowP m st.data.dmem + BitVec.ofNat 64 i))
    (hw : ∀ o ∈ fcW, ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) (hfx : TFix m t d0 st') (h13 : reg st'.data .r13 = F m + 160#64) :
    FSC m t d0 hs' st' := by
  have wk : ∀ o ∈ fcW, word st'.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word (hw o ho)
  have h344 := fhdr (m := m) (X := X) (v := 344) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW])
  have h32 := hdr3 hf (fhdr (m := m) (X := X) (v := 32) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW]))
  have h80 := hdr3 hf (fhdr (m := m) (X := X) (v := 80) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW]))
  have hw0 : 0 < rowC m st.data.dmem * 8 := by
    have := h.row.cap
    have := widths_pos h.t6
    omega
  have hr0 : (st.data.dmem.get? (rowP m st.data.dmem)).isSome := by
    have := h.row.map 0 hw0; rwa [BitVec.add_zero] at this
  have hrow' := h.row.keepG hf h344 hrow (hlv _ hr0)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; have := wk 344 (by simp [fcW]); rw [this]
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by
    unfold rowP; exact wk 352 (by simp [fcW])
  have vv : ∀ {v : BitVec 64} {css : List (List Coord)}, v ∈ hs1 m →
      capAt st'.data.dmem v = capAt st.data.dmem v ∧ ptrAt st'.data.dmem v = ptrAt st.data.dmem v ∧
        lenAt st'.data.dmem v = lenAt st.data.dmem v →
      VVAt m d0 st.data.dmem hs v css → VVAt m d0 st'.data.dmem hs' v css := by
    intro v css hv e hvv
    refine hvv.moveH hf hYX hY hk e.1 e.2.1 e.2.2 (fun j hj => ?_) fun z => ?_
    · have hl := hvv.len
      have hle := hvv.le
      exact hbuf v hv (by omega) j (by omega)
    · obtain ⟨o1, -, o3, -⟩ := hvv.own z
      refine hlv _ ?_
      have := o3 0 (by omega); rwa [BitVec.add_zero] at this
  refine ⟨h.t6, hfx, hrow', h13, h.tw.keep hf fun p hp' j hj => ?_,
    vv (by simp [hs1]) h32 h.push, vv (by simp [hs1]) h80 h.pull, ?_, ?_⟩
  · refine hw p.1 ?_ j hj
    simp only [twW, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> simp [fcW]
  · rw [h32.1, h32.2.1, h80.1, h80.2.1]
    exact h.ap
  · intro v hv
    have e : capAt st'.data.dmem v = capAt st.data.dmem v ∧ ptrAt st'.data.dmem v = ptrAt st.data.dmem v := by
      simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨h32.1, h32.2.1⟩
      · exact ⟨h80.1, h80.2.1⟩
    rw [e.1, e.2, hp, hc]
    exact h.rp v hv

/-- **The flushes' state after the swap kept** by a change whose bytes are the entry's data bytes, the registry or
not data memory before it. -/
theorem FSC.keepX [XHostV] {m : MachineData} {t : Nat} {d0 : DataMem} {hs : List (BitVec 64)} {st st' : MachineState}
    (h : FSC m t d0 hs st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : XOk m st.data.dmem X)
    (hh : ∀ v ∈ hs, capAt st'.data.dmem v = capAt st.data.dmem v ∧ ptrAt st'.data.dmem v = ptrAt st.data.dmem v)
    (hw : ∀ o ∈ fcW, ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) (hfx : TFix m t d0 st') (h13 : reg st'.data .r13 = F m + 160#64) :
    FSC m t d0 hs st' := by
  have hk0 := h.fx.k0
  have wk : ∀ o ∈ fcW, word st'.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word (hw o ho)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; have := wk 344 (by simp [fcW]); rw [this]
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by
    unfold rowP; exact wk 352 (by simp [fcW])
  refine h.keepG hf (fun a ha => ha.miss hX hk0) (fun a ha => ha.keepH hf hp hc hh (ha.miss hX hk0))
    (fun v hv z => ?_) (hX.missB hk0 h.row.f0 h.row.nw h.row.rg
    h.row.map) hw hlv hk hfx h13
  simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · obtain ⟨-, -, o3, o4, o5, o6⟩ := h.push.own z
    exact hX.missB hk0 o6 o4 o5 o3
  · obtain ⟨-, -, o3, o4, o5, o6⟩ := h.pull.own z
    exact hX.missB hk0 o6 o4 o5 o3

end

end X86.Pilot.LayoutOf
