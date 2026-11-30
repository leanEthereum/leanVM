module

public import X86.Pilot.LayoutOfTurnDefs4

/-!
# `cpu::layout::layout_of`: back from the push side's `from_iter`

To the push side's store (146) when the vector has room, else through `grow_one` (`stepT141`); back from `grow_one`
to the store (`stepT145`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **Back from the push side's `from_iter`.** -/
theorem stepT141 {k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label go18L) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) {m : MachineData} (hpre : Pre m)
    {t : Nat} {d0 : DataMem} {i : Nat} (st : MachineState) (h : R1 k m t d0 i st) :
    Eventually stepX (fun s => G1 k m t d0 i s ∨ ST k m t d0 i s) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fs.fx.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 145)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hal := fb_al hpre
  have hm : Match E VF st.data := by match_with using [VF] [hrsp, hr13] [hal]
  ok_split u141_ok with a0kp a0sp a0r13 a0ww a0rg a1kp a1di a1sp a1r13 a1ra a1ww a1rg
  have hlen : lenAt st.data.dmem (F m + 104#64) = i := by have := h.fs.push.len; rwa [pushCs_len] at this
  have hle : i ≤ capAt st.data.dmem (F m + 104#64) := by have := h.fs.push.le; rwa [pushCs_len] at this
  have hnf := nFl_le h.fs.t6
  have hil := h.ilt
  have hc : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.load 0 120 8))).eval E = b →
      (b = true ↔ i ≠ capAt st.data.dmem (F m + 104#64)) := by
    intro b hb
    have e : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rbp) (E.load 0 (104 + 16) 8))) = b := hb
    rw [ld0 hpre hk (by omega), show st.data.regs.get64 .rbp = _ from h.rbp, eqN] at e
    subst e
    unfold capAt
    rw [BitVec.toNat_ofNat]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    constructor <;> intro h' <;> omega
  walk_open hp u141 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hroom : i < capAt st.data.dmem (F m + 104#64) := by
      have := (hc true (hc1.of_mem (by simp))).1 rfl
      omega
    have hf := frR hm1 hwf a0ww (r := 0) rfl (by decide)
    have hmem : st1.data.dmem = st.data.dmem := mem_nil hf
    have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf a0ww (by decide) (by simp [wordsAvoid, wsh, ws])
      (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
    have hfs1 : FS m t d0 i i st1 := h.fs.keep hf (fun a ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil)
      (fun o _ j _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil) (fun q _ => by rw [hmem]) hfx1
      (((reg_of hm1 a0sp).trans (eval_ptr rfl 16)).trans (fb16 m))
      (((reg_of hm1 a0r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
    refine .done _ (.inr ⟨hpc1, hil, hfs1, ?_, ?_, ?_, ?_, ?_, by rw [hmem]; exact hroom, by rw [hmem]; exact h.el,
      by rw [hmem]; exact h.sl⟩)
    · exact (reg_all hm1 a0kp (q := .rbp) (by simp)).trans h.rbp
    · rw [hmem]; exact (reg_all hm1 a0kp (q := .rbx) (by simp)).trans h.rbx
    · exact (reg_all hm1 a0kp (q := .r12) (by simp)).trans h.r12
    · exact (reg_all hm1 a0kp (q := .r14) (by simp)).trans h.r14
    · exact (reg_all hm1 a0kp (q := .r15) (by simp)).trans h.r15
  · have hfull : lenAt st.data.dmem (F m + BitVec.ofNat 64 104) = capAt st.data.dmem (F m + BitVec.ofNat 64 104) := by
      have := hc false (hc1.of_mem (by simp))
      have h2 : ¬i ≠ capAt st.data.dmem (F m + 104#64) := fun h' => absurd (this.2 h') (by decide)
      rw [hlen]; omega
    refine growVV hgo hpre h.fs (hv := 104) (.inl rfl) hfull (by rw [← hfull, hlen]; omega) hm1 hwf a1ww a1sp a1r13 a1di
      hpc1 fun st2 hpc2 hfs2 hlen2 kb2 hcs2 hvc2 => .done _ (.inl ⟨hpc2, hil, hfs2, ?_, ?_, ?_, ?_, ?_, hvc2 _ h.el,
        fun s hs b hb => (kb2 _ (by omega) (.inr (by omega))).trans (h.sl s hs b hb)⟩)
    · exact (hcs2 .rbp rfl).trans ((reg_all hm1 a1kp (q := .rbp) (by simp)).trans h.rbp)
    · exact (hcs2 .r12 rfl).trans ((reg_all hm1 a1kp (q := .r12) (by simp)).trans h.r12)
    · exact (hcs2 .r14 rfl).trans ((reg_all hm1 a1kp (q := .r14) (by simp)).trans h.r14)
    · exact (hcs2 .r15 rfl).trans ((reg_all hm1 a1kp (q := .r15) (by simp)).trans h.r15)
    · have := hfs2.push.len
      rw [pushCs_len] at this
      rw [← this]; exact hlen2

/-- **Back from the push side's `grow_one`** to the store. -/
theorem stepT145 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat}
    (st : MachineState) (h : G1 k m t d0 i st) : Eventually stepX (ST k m t d0 i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fs.fx.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 146)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hal := fb_al hpre
  have hm : Match E VF st.data := by match_with using [VF] [hrsp, hr13] [hal]
  ok_split u145_ok with a0kp a0bx a0sp a0r13 a0ww a0rg
  walk_open hp u145 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := frR hm1 hwf a0ww (r := 0) rfl (by decide)
  have hmem : st1.data.dmem = st.data.dmem := mem_nil hf
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf a0ww (by decide) (by simp [wordsAvoid, wsh, ws])
    (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have hfs1 : FS m t d0 i i st1 := h.fs.keep hf (fun a ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil)
    (fun o _ j _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil) (fun q _ => by rw [hmem]) hfx1
    (((reg_of hm1 a0sp).trans (eval_ptr rfl 16)).trans (fb16 m))
    (((reg_of hm1 a0r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  refine .done _ ⟨hpc1, h.ilt, hfs1, ?_, ?_, ?_, ?_, ?_, by rw [hmem]; exact h.room, by rw [hmem]; exact h.el,
    by rw [hmem]; exact h.sl⟩
  · exact (reg_all hm1 a0kp (q := .rbp) (by simp)).trans h.rbp
  · rw [hmem]
    refine (reg_of hm1 a0bx).trans ?_
    show E.load 0 (112 + 16) 8 = _
    rw [ld0 hpre hk (by omega)]
    unfold PushKit.ptrAt; rw [off2]
  · exact (reg_all hm1 a0kp (q := .r12) (by simp)).trans h.r12
  · exact (reg_all hm1 a0kp (q := .r14) (by simp)).trans h.r14
  · exact (reg_all hm1 a0kp (q := .r15) (by simp)).trans h.r15

end

end X86.Pilot.LayoutOf
