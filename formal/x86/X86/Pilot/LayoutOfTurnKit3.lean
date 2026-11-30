module

public import X86.Pilot.LayoutOfTurnKit2

/-!
# `cpu::layout::layout_of`: the flush loop's vectors through stores, moves and growth

General forms of the keeps: a coordinates' byte through a change missing it, the buffers' new ranges missing it
(`Yn.keepB`); a `Vec<Coord>` read at another header with equal words (`VCAt.moveG`); a `Vec<Vec<Coord>>` kept
(`VVAt.keepG`), one element longer after a store into its spare capacity (`VVAt.pushG`), its elements moved to a
grown buffer (`VVAt.growG`); the row kept by a change missing its buffer (`RowAt.keepG`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **A coordinates' byte kept**: the change misses it, the row's header kept, the buffers' ranges after it miss
it. -/
theorem Yn.keepB {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hr : rowP m d' = rowP m d) (hc : rowC m d' = rowC m d) {a : BitVec 64}
    (ha : Yn m d0 d hs a) (hx : ¬X a)
    (hb : ∀ h ∈ hs, capAt d' h ≠ 0 → ¬InRange (ptrAt d' h) (capAt d' h * 24) a) : Yn m d0 d' hs a := by
  obtain ⟨y1, y2, y3, y4, -⟩ := ha
  exact ⟨y1, by rw [hf a hx]; exact y2, y3, by rw [hr, hc]; exact y4, hb⟩

/-- A coordinates' byte kept with the buffers' headers. -/
theorem Yn.keepH {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hr : rowP m d' = rowP m d) (hc : rowC m d' = rowC m d)
    (hh : ∀ h ∈ hs, capAt d' h = capAt d h ∧ ptrAt d' h = ptrAt d h) {a : BitVec 64} (ha : Yn m d0 d hs a)
    (hx : ¬X a) : Yn m d0 d' hs a :=
  ha.keepB hf hr hc hx fun h hh' => by rw [(hh h hh').1, (hh h hh').2]; exact ha.2.2.2.2 h hh'

/-- **A `Vec<Coord>` read at another header** whose three words equal the old ones. -/
theorem VCAt.moveG {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs a) {e e' : BitVec 64} (h0 : word d' e' = word d e)
    (h8 : word d' (e' + 8#64) = word d (e + 8#64)) (h16 : word d' (e' + 16#64) = word d (e + 16#64))
    {cs : List Coord} (h : VCAt m d0 d hs e cs) : VCAt m d0 d' hs e' cs := by
  refine ⟨h0.trans h.cap, h16.trans h.len, fun z => h8.trans (h.dg z), h.l63, by rw [h8]; exact h.nw,
    fun j hj => by rw [h8]; exact hY _ (h.y j hj), fun j hj => ?_⟩
  rw [h8]
  refine CoordAt.mono hY (CoordAt.congr hf (fun a ha _ => hYX a ha) (h.c j hj) fun i hi => ?_)
  rw [off2]
  exact hYX _ (h.y _ (by omega))

omit [AllocModel] in
/-- The words of a `Vec<Vec<Coord>>`'s element kept by a change missing its first `24 n` bytes. -/
theorem el_words {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n i : Nat}
    (hbuf : ∀ j < 24 * n, ¬X (p + BitVec.ofNat 64 j)) (hi : i < n) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
      word d (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by rw [off2, off2]; exact hbuf _ (by omega)

/-- **A `Vec<Vec<Coord>>` kept**: its header's words, its elements' bytes missed, its buffer's entry kept. -/
theorem VVAt.keepG {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs a) (hk : Kept d d') {h : BitVec 64} (h0 : capAt d' h = capAt d h)
    (h8 : ptrAt d' h = ptrAt d h) (h16 : lenAt d' h = lenAt d h)
    (hbuf : ∀ j < 24 * lenAt d h, ¬X (ptrAt d h + BitVec.ofNat 64 j))
    (hlv : capAt d h ≠ 0 → live d' (ptrAt d h) = live d (ptrAt d h)) {css : List (List Coord)}
    (hv : VVAt m d0 d hs h css) : VVAt m d0 d' hs h css := by
  refine ⟨h16.trans hv.len, by rw [h0]; exact hv.le, by rw [h0]; exact hv.c63,
    fun z => by rw [h8]; exact hv.dg (by rw [← h0]; exact z), fun z => ?_, fun i hi => ?_⟩
  · rw [h0] at z
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own z
    rw [h0, h8]
    exact ⟨o1, (hlv z).trans o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [h8]
    have hl := hv.len
    have hi' : i < lenAt d h := by omega
    refine (hv.el i hi).moveG hf hYX hY ?_ (el_words hf hbuf hi' (o := 8) (by omega))
      (el_words hf hbuf hi' (o := 16) (by omega))
    have := el_words hf hbuf hi' (o := 0) (by omega)
    rwa [BitVec.add_zero] at this

/-- **A `Vec<Vec<Coord>>` one element longer**: the `Vec<Coord>` at `e` stored in its spare slot, the length word
one more, the other elements' bytes missed. -/
theorem VVAt.pushG {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs a) (hk : Kept d d') {h e : BitVec 64} {css : List (List Coord)}
    {cs : List Coord} (h0 : capAt d' h = capAt d h) (h8 : ptrAt d' h = ptrAt d h)
    (h16 : lenAt d' h = css.length + 1) (hroom : css.length < capAt d h)
    (hbuf : ∀ j < 24 * css.length, ¬X (ptrAt d h + BitVec.ofNat 64 j))
    (hw0 : word d' (ptrAt d h + BitVec.ofNat 64 (24 * css.length)) = word d e)
    (hw8 : word d' (ptrAt d h + BitVec.ofNat 64 (24 * css.length) + 8#64) = word d (e + 8#64))
    (hw16 : word d' (ptrAt d h + BitVec.ofNat 64 (24 * css.length) + 16#64) = word d (e + 16#64))
    (hlv : live d' (ptrAt d h) = live d (ptrAt d h)) (he : VCAt m d0 d hs e cs) (hv : VVAt m d0 d hs h css) :
    VVAt m d0 d' hs h (css ++ [cs]) := by
  have hl := hv.len
  have hc0 : capAt d h ≠ 0 := by omega
  refine ⟨by rw [h16]; simp, by rw [h0]; simp; omega, by rw [h0]; exact hv.c63,
    fun z => absurd (by rw [← h0]; exact z) hc0, fun _ => ?_, fun i hi => ?_⟩
  · obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own hc0
    rw [h0, h8]
    exact ⟨o1, hlv.trans o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [h8]
    rw [List.length_append, List.length_singleton] at hi
    by_cases hin : i < css.length
    · rw [List.getElem_append_left hin]
      refine (hv.el i hin).moveG hf hYX hY ?_ (el_words hf hbuf hin (o := 8) (by omega))
        (el_words hf hbuf hin (o := 16) (by omega))
      have := el_words hf hbuf hin (o := 0) (by omega)
      rwa [BitVec.add_zero] at this
    · have e1 : (css ++ [cs])[i] = cs := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [e1, show i = css.length by omega]
      exact he.moveG hf hYX hY hw0 hw8 hw16

/-- **A `Vec<Vec<Coord>>` grown**: its elements' bytes copied to the new buffer, which it owns. -/
theorem VVAt.growG {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs a) {h : BitVec 64} {css : List (List Coord)}
    (hcap : capAt d h ≤ capAt d' h) (h16 : lenAt d' h = lenAt d h) (hc63 : capAt d' h * 24 < 2 ^ 63)
    (hdg : capAt d' h = 0 → ptrAt d' h = 8#64)
    (hown : capAt d' h ≠ 0 → ptrAt d' h ≠ 0 ∧ live d' (ptrAt d' h) = some (capAt d' h * 24) ∧
      Mapped d' (ptrAt d' h) (capAt d' h * 24) ∧ NoWrap (ptrAt d' h) (capAt d' h * 24) ∧
      Apart (ptrAt d' h) (capAt d' h * 24) base size ∧
      ∀ i < capAt d' h * 24, d0.get? (ptrAt d' h + BitVec.ofNat 64 i) = none)
    (hcp : ∀ j < 24 * lenAt d h, d'.get? (ptrAt d' h + BitVec.ofNat 64 j) = d.get? (ptrAt d h + BitVec.ofNat 64 j))
    (hv : VVAt m d0 d hs h css) : VVAt m d0 d' hs h css := by
  have hl := hv.len
  refine ⟨h16.trans hl, Nat.le_trans hv.le hcap, hc63, hdg, hown, fun i hi => ?_⟩
  have hb : ∀ j < 24, d'.get? (ptrAt d' h + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) =
      d.get? (ptrAt d h + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [off2, off2]; exact hcp _ (by omega)
  refine (hv.el i hi).moveG hf hYX hY ?_ (X86.Pilot.Coord.word_move hb (o := 8) (by omega))
    (X86.Pilot.Coord.word_move hb (o := 16) (by omega))
  have := X86.Pilot.Coord.word_move hb (o := 0) (by omega)
  rwa [BitVec.add_zero, BitVec.add_zero] at this

/-- **The row kept** by a change missing its header's frame words and its buffer. -/
theorem RowAt.keepG {m : MachineData} {t : Nat} {d0 d d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hhd : ∀ j < 24, ¬X (F m + 344#64 + BitVec.ofNat 64 j))
    (hb : ∀ i < rowC m d * 8, ¬X (rowP m d + BitVec.ofNat 64 i)) (hlv : live d' (rowP m d) = live d (rowP m d))
    (h : RowAt m t d0 d) : RowAt m t d0 d' := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (F m + 344#64 + BitVec.ofNat 64 o) = word d (F m + 344#64 + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [off2]; exact hhd _ (by omega)
  have hc : rowC m d' = rowC m d := by
    unfold rowC; have := hw 0 (by omega); rw [BitVec.add_zero] at this; rw [this]
  have hp : rowP m d' = rowP m d := by unfold rowP; have := hw 8 (by omega); rwa [off2] at this
  have hl : word d' (F m + 360#64) = word d (F m + 360#64) := by have := hw 16 (by omega); rwa [off2] at this
  have hmap : Mapped d' (rowP m d') (rowC m d' * 8) := by
    rw [hp, hc]
    exact fun i hi => by rw [hf _ (hb i hi)]; exact h.map i hi
  refine ⟨hl.trans h.len, by rw [hc]; exact h.cap, by rw [hc]; exact h.c63, by rw [hp]; exact h.ne,
    by rw [hp, hc]; exact h.nw, by rw [hp, hc]; exact h.f0, hmap, by rw [hp, hc]; exact h.rg,
    by rw [hp, hc, hlv]; exact h.lv, fun i hi => ?_⟩
  have := h.cap
  rw [hp, hf.word fun j hj => by rw [off2]; exact hb _ (by omega)]
  exact h.val i hi

end

end X86.Pilot.LayoutOf
