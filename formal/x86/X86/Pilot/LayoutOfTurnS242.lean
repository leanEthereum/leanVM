module

public import X86.Pilot.LayoutOfTurnS227b

/-!
# `cpu::layout::layout_of`: a count column's `malloc(32)`, the call

From a count column's head (242) to its `malloc(32)` (`stepT242`, to `CM`): the return address pushed, nothing
else written.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS VF u242 u242_ok)
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **A count column's `malloc(32)`**, the call. -/
theorem stepT242 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    {p : BitVec 64} {j : Nat} (st : MachineState) (h : CL k m t d0 p j st) :
    Eventually stepX (CM k m t d0 p j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fs.fx.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 245)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hal := fb_al hpre
  have hm : Match E VF st.data := by match_with using [VF] [hrsp, hr13] [hal]
  walk_open hp u242 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split u242_ok with kp di sp r13 ra ww rg
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have f1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hXb : ∀ a : BitVec 64, (∃ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (Fb m).toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < (Fb m).toNat + q.2.2) → (F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat := fun a ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hXm : ∀ o, o + 8 ≤ 944 → ∀ i < 8, ¬(∃ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Fb m).toNat + q.2.1 ≤ (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat ∧
      (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat < (Fb m).toNat + q.2.2) := fun o ho i hi hx => by
    have := hXb _ hx
    rw [off2, toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq f1 fun i hi hx => by
    have := hpre.wG
    unfold Apart at this
    have hbw := AllocModel.base_nw
    unfold NoWrap at hbw
    have h2 := hXb _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at h2
    omega
  have hX : XOk m st.data.dmem (fun a => ∃ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) := fun a ha => by
    have := hXb a ha
    exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
  have hw : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => f1.word (hXm o ho)
  have hh : ∀ v ∈ hs3 m, capAt st1.data.dmem v = capAt st.data.dmem v ∧
      ptrAt st1.data.dmem v = ptrAt st.data.dmem v := by
    intro v hv
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      exact ⟨by unfold capAt; rw [hw _ (by omega)], by unfold PushKit.ptrAt; rw [off2, hw _ (by omega)]⟩
  have hfs : FSC m t d0 (hs3 m) st1 := h.fs.keepX f1 hX hh (fun o ho => hXm o (by simp [fcW] at ho; omega))
    (fun q _ => hlv q) (hm1.kept hwf) hfx1 (((reg_of hm1 r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  have hcb : CB d0 st1.data.dmem p (nCc t) :=
    ⟨h.cb.ne, h.cb.nw, h.cb.f0, h.cb.map.of_kept (hm1.kept hwf), h.cb.rg, (hlv p).trans h.cb.lv⟩
  have hrc : rowC m st1.data.dmem = rowC m st.data.dmem := by unfold rowC; rw [hw 344 (by omega)]
  have hrp : rowP m st1.data.dmem = rowP m st.data.dmem := hw 352 (by omega)
  refine .done _ ⟨⟨E, hpc1⟩, h.jlt, hfs, ((reg_of hm1 sp).trans (eval_ptr rfl 8)).trans (fb8 hpre), reg_of hm1 di,
    hcb, ⟨fun v hv => ?_, by rw [hrc, hrp]; exact h.ap.2⟩, (hw 504 (by omega)).trans h.w504,
    (hw 512 (by omega)).trans h.w512, (hw 520 (by omega)).trans h.w520, (hw 16 (by omega)).trans h.w16,
    (reg_all hm1 kp (q := .rbx) (by simp)).trans h.rbx, (reg_all hm1 kp (q := .rbp) (by simp)).trans h.rbp,
    (reg_all hm1 kp (q := .r12) (by simp)).trans h.r12, (reg_all hm1 kp (q := .r14) (by simp)).trans h.r14,
    (reg_all hm1 kp (q := .r15) (by simp)).trans h.r15, fun c hc => ?_⟩
  · have e := hh v (by
      simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [hs3, List.mem_cons, List.not_mem_nil, or_false]
      rcases hv with h1 | h1 <;> simp [h1])
    rw [e.1, e.2]
    exact h.ap.1 v hv
  · have hc0 := h.fs.fx.k0
    refine (h.el c hc).keep f1 hX hc0 hrp hrc hh fun i hi => ?_
    have := h.jlt
    rw [off2]
    exact hX.missB hc0 h.cb.f0 h.cb.nw h.cb.rg h.cb.map _ (by omega)

end

end X86.Pilot.LayoutOf
