module

public import X86.Pilot.LayoutOfTurnDefs2

/-!
# `cpu::layout::layout_of`: the flush loop's state through writes that miss it

A change whose bytes are the entry's data bytes (the frame and the window), the registry, or bytes not data memory
before it (`XOk`) misses every byte new since the turn's base: the coordinates (`Yn.keep`), the two buffers and the
row's. With the headers' frame words kept, the row (`RowAt.keep`), each `Vec<Coord>` (`VCAt.keep`), each
`Vec<Vec<Coord>>` (`VVAt.keep`) and the loop's state (`FS.keep`) are kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- A change whose bytes are the entry's data bytes, the registry, or not data memory at `d`. -/
def XOk (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none

/-- A byte new since `d0`, off the registry, data memory at `d`, misses such a change. -/
theorem XOk.miss {m : MachineData} {d0 d : DataMem} {X : BitVec 64 → Prop} (hX : XOk m d X) (hk0 : Kept m.dmem d0)
    {a : BitVec 64} (h0 : d0.get? a = none) (hg : ¬InRange base size a) (hs : (d.get? a).isSome) : ¬X a := by
  intro hx
  rcases hX a hx with h | h | h
  · have := hk0 a h; rw [h0] at this; exact absurd this (by decide)
  · exact hg h
  · rw [h] at hs; exact absurd hs (by decide)

/-- A block new since `d0`, off the registry, data memory at `d`, misses such a change. -/
theorem XOk.missB {m : MachineData} {d0 d : DataMem} {X : BitVec 64 → Prop} (hX : XOk m d X) (hk0 : Kept m.dmem d0)
    {p : BitVec 64} {n : Nat} (h0 : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hnw : NoWrap p n)
    (hg : Apart p n base size) (hm : Mapped d p n) : ∀ i < n, ¬X (p + BitVec.ofNat 64 i) := fun i hi =>
  hX.miss hk0 (h0 i hi) (not_inRange_of_apart hg hnw AllocModel.base_nw hi) (hm i hi)

/-- **A coordinates' byte kept** with the row's and the buffers' headers. -/
theorem Yn.keep {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : XOk m d X) (hk0 : Kept m.dmem d0) (hr : rowP m d' = rowP m d)
    (hc : rowC m d' = rowC m d) (hh : ∀ h ∈ hs, capAt d' h = capAt d h ∧ ptrAt d' h = ptrAt d h) {a : BitVec 64}
    (ha : Yn m d0 d hs a) : Yn m d0 d' hs a := by
  obtain ⟨y1, y2, y3, y4, y5⟩ := ha
  refine ⟨y1, by rw [hf a (hX.miss hk0 y1 y3 y2)]; exact y2, y3, by rw [hr, hc]; exact y4, fun h hh' => ?_⟩
  rw [(hh h hh').1, (hh h hh').2]
  exact y5 h hh'

theorem Yn.miss {m : MachineData} {d0 d : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hX : XOk m d X) (hk0 : Kept m.dmem d0) {a : BitVec 64} (ha : Yn m d0 d hs a) : ¬X a :=
  hX.miss hk0 ha.1 ha.2.2.1 ha.2.1

/-- **A `Vec<Coord>` kept**: its header's bytes missed, the row's and the buffers' headers kept. -/
theorem VCAt.keep {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : XOk m d X) (hk0 : Kept m.dmem d0) (hr : rowP m d' = rowP m d)
    (hc : rowC m d' = rowC m d) (hh : ∀ h ∈ hs, capAt d' h = capAt d h ∧ ptrAt d' h = ptrAt d h) {e : BitVec 64}
    (he : ∀ j < 24, ¬X (e + BitVec.ofNat 64 j)) {cs : List Coord} (h : VCAt m d0 d hs e cs) :
    VCAt m d0 d' hs e cs := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (e + BitVec.ofNat 64 o) = word d (e + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun j hj => by rw [off2]; exact he _ (by omega)
  have w0 : word d' e = word d e := by have := hw 0 (by omega); rwa [BitVec.add_zero] at this
  have w8 : word d' (e + 8#64) = word d (e + 8#64) := hw 8 (by omega)
  have w16 : word d' (e + 16#64) = word d (e + 16#64) := hw 16 (by omega)
  have hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs a := fun a ha => ha.keep hf hX hk0 hr hc hh
  refine ⟨w0.trans h.cap, w16.trans h.len, fun h0 => w8.trans (h.dg h0), h.l63, by rw [w8]; exact h.nw,
    fun j hj => by rw [w8]; exact hY _ (h.y j hj), fun j hj => ?_⟩
  rw [w8]
  refine CoordAt.mono hY (CoordAt.congr hf (fun a ha _ => ha.miss hX hk0) (h.c j hj) fun i hi => ?_)
  rw [off2]
  exact (h.y _ (by omega)).miss hX hk0

/-- **A `Vec<Vec<Coord>>` kept**: its header's bytes missed, its buffer's registry entry kept. -/
theorem VVAt.keep {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : XOk m d X) (hk0 : Kept m.dmem d0) (hr : rowP m d' = rowP m d)
    (hc : rowC m d' = rowC m d) (hh : ∀ h ∈ hs, capAt d' h = capAt d h ∧ ptrAt d' h = ptrAt d h) {h : BitVec 64}
    (hhd : ∀ j < 24, ¬X (h + BitVec.ofNat 64 j))
    (hlv : capAt d h ≠ 0 → live d' (ptrAt d h) = live d (ptrAt d h)) {css : List (List Coord)}
    (hv : VVAt m d0 d hs h css) : VVAt m d0 d' hs h css := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (h + BitVec.ofNat 64 o) = word d (h + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun j hj => by rw [off2]; exact hhd _ (by omega)
  have hcap : capAt d' h = capAt d h := by
    unfold capAt; have := hw 0 (by omega); rw [BitVec.add_zero] at this; rw [this]
  have hptr : ptrAt d' h = ptrAt d h := hw 8 (by omega)
  have hlen : lenAt d' h = lenAt d h := by unfold lenAt; rw [hw 16 (by omega)]
  refine ⟨hlen.trans hv.len, by rw [hcap]; exact hv.le, by rw [hcap]; exact hv.c63,
    fun h0 => by rw [hptr]; exact hv.dg (by rw [← hcap]; exact h0), fun h0 => ?_, fun i hi => ?_⟩
  · rw [hcap] at h0
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
    have hb := hX.missB hk0 o6 o4 o5 o3
    rw [hcap, hptr]
    exact ⟨o1, (hlv h0).trans o2, fun i hi => by rw [hf _ (hb i hi)]; exact o3 i hi, o4, o5, o6⟩
  · rw [hptr]
    refine (hv.el i hi).keep hf hX hk0 hr hc hh fun j hj => ?_
    have hc0 : capAt d h ≠ 0 := fun e => by have := hv.le; have := hv.len; omega
    obtain ⟨-, -, o3, o4, o5, o6⟩ := hv.own hc0
    have := hv.le
    rw [off2]
    exact hX.missB hk0 o6 o4 o5 o3 _ (by omega)

/-- **The row kept**: its header's frame words missed, its buffer's registry entry kept. -/
theorem RowAt.keep {m : MachineData} {t : Nat} {d0 d d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : XOk m d X) (hk0 : Kept m.dmem d0)
    (hhd : ∀ j < 24, ¬X (F m + 344#64 + BitVec.ofNat 64 j)) (hlv : live d' (rowP m d) = live d (rowP m d))
    (h : RowAt m t d0 d) : RowAt m t d0 d' := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (F m + 344#64 + BitVec.ofNat 64 o) = word d (F m + 344#64 + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [off2]; exact hhd _ (by omega)
  have hc : rowC m d' = rowC m d := by
    unfold rowC; have := hw 0 (by omega); rw [BitVec.add_zero] at this; rw [this]
  have hp : rowP m d' = rowP m d := by unfold rowP; have := hw 8 (by omega); rwa [off2] at this
  have hl : word d' (F m + 360#64) = word d (F m + 360#64) := by have := hw 16 (by omega); rwa [off2] at this
  have hb := hX.missB hk0 h.f0 h.nw h.rg h.map
  have hmap : Mapped d' (rowP m d') (rowC m d' * 8) := by
    rw [hp, hc]
    exact fun i hi => by rw [hf _ (hb i hi)]; exact h.map i hi
  refine ⟨hl.trans h.len, by rw [hc]; exact h.cap, by rw [hc]; exact h.c63, by rw [hp]; exact h.ne,
    by rw [hp, hc]; exact h.nw, by rw [hp, hc]; exact h.f0, hmap, by rw [hp, hc]; exact h.rg,
    by rw [hp, hc, hlv]; exact h.lv, fun i hi => ?_⟩
  have := h.cap
  rw [hp, hf.word fun j hj => by rw [off2]; exact hb _ (by omega)]
  exact h.val i hi

omit [AllocModel] in
theorem widths_pos {t : Nat} (ht : t < 6) : 0 < widths.getD t 0 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- The frame words the flush loop's state reads. -/
def fsW : List Nat := [16, 24, 32, 40, 48, 64, 104, 112, 120, 136, 344, 352, 360]

/-- **The flush loop's state kept** by a change that is `XOk`, misses its frame words, keeps the registry's entries
at data bytes, with `TFix`, RSP and R13 after it. -/
theorem FS.keep [XHostV] {m : MachineData} {t : Nat} {d0 : DataMem} {ip iq : Nat} {st st' : MachineState}
    (h : FS m t d0 ip iq st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : XOk m st.data.dmem X) (hw : ∀ o ∈ fsW, ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hfx : TFix m t d0 st') (hsp : rspOf st'.data = F m) (h13 : reg st'.data .r13 = F m + 160#64) :
    FS m t d0 ip iq st' := by
  have hk0 := h.fx.k0
  have wk : ∀ o ∈ fsW, word st'.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word (hw o ho)
  have hdr : ∀ v, v = 104 ∨ v = 32 ∨ v = 344 → ∀ j < 24, ¬X (F m + BitVec.ofNat 64 v + BitVec.ofNat 64 j) := by
    intro v hv j hj
    have e : F m + BitVec.ofNat 64 v + BitVec.ofNat 64 j =
        F m + BitVec.ofNat 64 (v + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8) := by rw [off2, off2]; congr 2; omega
    rw [e]
    refine hw _ ?_ _ (by omega)
    rcases hv with rfl | rfl | rfl <;>
      rcases (show j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 by omega) with h | h | h <;> rw [h] <;> simp [fsW]
  have hw0 : 0 < rowC m st.data.dmem * 8 := by
    have := h.row.cap
    have := widths_pos h.t6
    omega
  have hr0 : (st.data.dmem.get? (rowP m st.data.dmem)).isSome := by
    have := h.row.map 0 hw0; rwa [BitVec.add_zero] at this
  have hrow := h.row.keep hf hX hk0 (hdr 344 (.inr (.inr rfl))) (hlv _ hr0)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; have := wk 344 (by simp [fsW]); rw [this]
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by
    unfold rowP; exact wk 352 (by simp [fsW])
  have hh : ∀ v ∈ hs0 m, capAt st'.data.dmem v = capAt st.data.dmem v ∧
      ptrAt st'.data.dmem v = ptrAt st.data.dmem v := by
    intro v hv
    simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · refine ⟨by unfold capAt; rw [wk 104 (by simp [fsW])], ?_⟩
      unfold PushKit.ptrAt; rw [off2]; exact wk 112 (by simp [fsW])
    · refine ⟨by unfold capAt; rw [wk 32 (by simp [fsW])], ?_⟩
      unfold PushKit.ptrAt; rw [off2]; exact wk 40 (by simp [fsW])
  have hlvb : ∀ v ∈ hs0 m, capAt st.data.dmem v ≠ 0 →
      live st'.data.dmem (ptrAt st.data.dmem v) = live st.data.dmem (ptrAt st.data.dmem v) := by
    intro v hv hc0
    refine hlv _ ?_
    simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · obtain ⟨o1, -, o3, -⟩ := h.push.own hc0
      have := o3 0 (by omega); rwa [BitVec.add_zero] at this
    · obtain ⟨o1, -, o3, -⟩ := h.pull.own hc0
      have := o3 0 (by omega); rwa [BitVec.add_zero] at this
  refine ⟨h.t6, hsp, hfx, hrow, h13, h.tw.keep hf fun p hp' j hj => ?_,
    h.push.keep hf hX hk0 hp hc hh (hdr 104 (.inl rfl)) (hlvb _ (by simp [hs0])),
    h.pull.keep hf hX hk0 hp hc hh (hdr 32 (.inr (.inl rfl))) (hlvb _ (by simp [hs0])), ?_, ?_⟩
  · refine hw p.1 ?_ j hj
    simp only [twS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp [fsW]
  · rw [(hh _ (by simp [hs0])).1, (hh _ (by simp [hs0])).2, (hh (F m + 32#64) (by simp [hs0])).1,
      (hh (F m + 32#64) (by simp [hs0])).2]
    exact h.ap
  · intro v hv
    rw [(hh v hv).1, (hh v hv).2, hp, hc]
    exact h.rp v hv

end

end X86.Pilot.LayoutOf
