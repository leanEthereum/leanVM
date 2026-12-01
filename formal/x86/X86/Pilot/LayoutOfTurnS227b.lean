module

public import X86.Pilot.LayoutOfTurnS227a

/-!
# `cpu::layout::layout_of`: into the count columns

Back from the count columns' `__rust_alloc` to the first column's head (`stepT227`, to `CL 0`): the buffer tested
(nonnull), its header at 504 (capacity `n`, length 0), the base plus the first count column at 16. The flushes' state
with the count buffer among the headers its coordinates' bytes miss (`fsc3`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS ralL T227 ok227 famLW tc3)
open X86.Code.F.Layout_layout_of_b7fbef7d (code jumps)

@[expose] public section

/-- `test x, x` of a nonzero word. -/
theorem andSelf_ne2 {x : BitVec 64} (hx : x ≠ 0) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
  exact hx

theorem addB2 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem none_kept {d0 d : DataMem} (hk : Kept d0 d) {a : BitVec 64} (h : d.get? a = none) : d0.get? a = none := by
  cases e : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [e]; rfl)
    rw [h] at this; exact absurd this (by decide)

variable [XHostV] [AllocModel]

/-- `__rust_alloc`'s writes miss the frame. -/
theorem xa_frame {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o : Nat} (ho : o + 8 ≤ 944) :
    ∀ j < 8, ¬XA m d (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj hx => by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  rcases hx with hx | hx | hx
  · have := frame_some hpre hk (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
  · exact word_reg hpre ho j hj hx
  · have := (xa_win hpre hx).2
    rw [off2, toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **The flushes' state with the count buffer**: a change whose bytes are the entry's data bytes, the registry or
not data memory before it, the count header at 504 a block not data memory before it. -/
theorem fsc3 {m : MachineData} {t : Nat} {d0 : DataMem} {st st' : MachineState} (h : FSC m t d0 (hs1 m) st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : XOk m st.data.dmem X)
    (hw : ∀ o ∈ fcW, ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) {n : Nat} {p : BitVec 64}
    (h504 : capAt st'.data.dmem (F m + 504#64) = n) (h512 : ptrAt st'.data.dmem (F m + 504#64) = p)
    (hp0 : ∀ i < 24 * n, st.data.dmem.get? (p + BitVec.ofNat 64 i) = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) (hfx : TFix m t d0 st') (h13 : reg st'.data .r13 = F m + 160#64) :
    FSC m t d0 (hs3 m) st' := by
  have hk0 := h.fx.k0
  have wk : ∀ o ∈ fcW, word st'.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word (hw o ho)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; have := wk 344 (by simp [fcW]); rw [this]
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by
    unfold rowP; exact wk 352 (by simp [fcW])
  have h32 := hdr3 hf (fhdr (m := m) (X := X) (v := 32) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW]))
  have h80 := hdr3 hf (fhdr (m := m) (X := X) (v := 80) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW]))
  refine h.keepG hf (fun a ha => ha.miss hX hk0) (fun a ha => ?_) (fun v hv z => ?_)
    (hX.missB hk0 h.row.f0 h.row.nw h.row.rg h.row.map) hw hlv hk hfx h13
  · obtain ⟨y1, y2, y3, y4, y5⟩ := ha
    refine ⟨y1, by rw [hf a (Yn.miss hX hk0 ⟨y1, y2, y3, y4, y5⟩)]; exact y2, y3, by rw [hp, hc]; exact y4,
      fun v hv => ?_⟩
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [h32.1, h32.2.1]; exact y5 _ (by simp [hs1])
    · rw [h80.1, h80.2.1]; exact y5 _ (by simp [hs1])
    · rw [h504, h512]
      intro _ hin
      obtain ⟨i, hi, rfl⟩ := in_off' hin
      rw [hp0 i (by omega)] at y2
      exact absurd y2 (by decide)
  · simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · obtain ⟨-, -, o3, o4, o5, o6⟩ := h.push.own z
      exact hX.missB hk0 o6 o4 o5 o3
    · obtain ⟨-, -, o3, o4, o5, o6⟩ := h.pull.own z
      exact hX.missB hk0 o6 o4 o5 o3

end

end X86.Pilot.LayoutOf
