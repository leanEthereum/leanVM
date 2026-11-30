module

public import X86.Pilot.LayoutOfTurnS107a

/-!
# `cpu::layout::layout_of`: the pull loop's first entry, the step

From the pull loop's head at entry 0 to its head at entry 1 (`stepT107a`): entry 0's `C` in slot `at`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A slot store's range: in the frame above the headers, off the caller's words, the body's words and the order. -/
theorem slot_lims : ∀ a < 16, limOk [(0, 520 + 24 * a, 544 + 24 * a)] = true ∧
    [(0, 520 + 24 * a, 544 + 24 * a)].all (fun q => q.1 != 0 || decide (q.2.2 ≤ 888 + 16) ||
      decide (944 + 16 ≤ q.2.1)) = true ∧
    [(0, 520 + 24 * a, 544 + 24 * a)].all (fun q => q.1 != 0 || decide (q.2.2 ≤ 72 + 16) ||
      decide (504 + 16 ≤ q.2.1)) = true ∧ odOk [(0, 520 + 24 * a, 544 + 24 * a)] = true := by decide

variable [XHost] [AllocModel]

/-- **The pull loop's first entry.** -/
theorem stepT107a {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat}
    (st : MachineState) (h : PL k m t d0 i 0 st) : Eventually stepX (PL k m t d0 i 1) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk := h.fs.fx.cf.kept
  obtain ⟨he0, hw0, ha16, hc0⟩ := pull_at hpre ht6 hil (e := 0) (by decide)
  generalize hA : ((flOf m t i).pull[0]).1 = a at hw0 ha16
  obtain ⟨ls, hw, hok⟩ := famL p0_ok ha16
  rcases ls with _ | ⟨⟨q0, S0, z0⟩, _ | ⟨⟨q1, S1, z1⟩, _ | ⟨⟨q2, S2, z2⟩, _ | ⟨_, _⟩⟩⟩⟩
  · simp [ok0] at hok
  · simp [ok0] at hok
  · simp [ok0] at hok
  rotate_left
  · simp [ok0] at hok
  ok_split (show _ from by simp only [ok0] at hok; exact hok) with c0 c1 s0 s1 c2 s2 kp ax cx sp r13 so ww rg
  change z0 = _ at s0
  change z1 = _ at s1
  change z2 = _ at s2
  change q2 = _ at c2
  subst s0 s1 s2 c2
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hlm : Mapped st.data.dmem (flA t i) 456 := by
    have := flMap hpre hk ht6 hil (o := 0) (n := 456) (by omega); rwa [BitVec.add_zero] at this
  obtain ⟨hln, hla⟩ := flNw hpre ht6 hil (o := 0) (n := 456) (by omega) (by decide)
  rw [BitVec.add_zero] at hln hla
  have hfw : Apart (lab (flL t)) (456 * flN.getD t 0) (W m) (wN + 8) := hpre.obW (.fl t) ht6
  have hil' : 456 * (i + 1) ≤ 456 * flN.getD t 0 := Nat.mul_le_mul_left 456 hil
  have hFn' := hFn
  have hln' := hln
  unfold Apart at hfw
  unfold NoWrap at hFn' hln'
  let E := Env.ofMachine st.data [(Fb m, 960), (flA t i, 456)] (fun _ => 0) (Host.addrOf (k + 141)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hlm, hln⟩] [hfw, hil', hla, g0, g2, g3, g5, hFn', hln']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hr12 : st.data.regs.get64 .r12 = flA t i := h.r12
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 0 := h.rcx
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := h.rax
  have hal := fb_al hpre
  -- The entries' bytes in the frame, from the flush.
  have hk0 : Kept m.dmem m.dmem := fun _ h => h
  have hpe : ∀ b, b < 64 → E.mem0.get? (E.base 0 + BitVec.ofNat 64 (176 + b)) =
      m.dmem.get? (flA t i + BitVec.ofNat 64 (384 + b)) := fun b hb => by
    rw [show E.base 0 = Fb m from rfl, show 176 + b = (160 + b) + 16 by omega, Fb_add]
    exact h.pe b hb
  have hm : Match E (T107 0 a) st.data := by
    refine Match.withKnownBytes (by match_with using [] [hrsp, hr13, hrcx, hrax] [hal]) fun b hb => ?_
    rw [show 176 + 32 * 0 + b = 176 + b by omega, hpe b (by omega), ← off2,
      get?_of_word ((flMap hpre hk0 ht6 hil (o := 384) (n := 8) (by omega))) hb]
    rw [Nat.mul_zero, Nat.add_zero] at hw0
    rw [hw0]
    rfl
  have htag : E.load 0 184 4 = BitVec.ofNat 64 ((flOf m t i).pull[0]).2.tag := by
    refine load4_tag (C.tag_lt5 _) fun b hb => ?_
    rw [show 184 + b = 176 + (8 + b) by omega, hpe _ (by omega), show 384 + (8 + b) = 392 + 32 * 0 + b by omega,
      ← off2]
    exact hc0.tag b hb
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have := cond_of hc1 c0
    rw [tagN_false (j := 0) (C.tag_lt5 _) htag] at this
    exact absurd this (by decide)
  · exfalso
    have := cond_of hc1 c1
    rw [tagN_false (j := 0) (C.tag_lt5 _) htag] at this
    exact absurd this (by decide)
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf ww
    (slot_lims a ha16).1 (avoid_of (ws_off m) (by decide) (slot_lims a ha16).2.1)
    (avoid_of (fun p hp => ⟨(fws_off m p hp).1, (fws_off m p hp).2.1⟩) (by decide) (slot_lims a ha16).2.2.1)
    (slot_lims a ha16).2.2.2
  have f1 := frR hm1 hwf ww (r := 0) rfl (by simp)
  have hXw : ∀ x : BitVec 64, (∃ p ∈ [((0 : Nat), 520 + 24 * a, 544 + 24 * a)], (Fb m).toNat + p.2.1 ≤ x.toNat ∧
      x.toNat < (Fb m).toNat + p.2.2) → (F m).toNat + 504 + 24 * a ≤ x.toNat ∧ x.toNat < (F m).toNat + 528 + 24 * a :=
    fun x ⟨p, hp', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      simp only at h1 h2
      omega
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hfs1 : FS m t d0 i i st1 := h.fs.keep f1 (fun x hx => by
      have := hXw x hx
      exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega)))
    (fun o ho j hj hx => by
      have := hXw _ hx
      have hoo : o ≤ 360 := by simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega)
    (fun q _ => MallocKit.live_eq f1 (fun j hj hx => by
      have := hXw _ hx
      have hwG := hpre.wG
      have hbw := AllocModel.base_nw
      unfold Apart at hwG
      unfold NoWrap at hbw
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega) q) hfx1
    (((reg_of hm1 sp).trans (eval_ptr rfl 16)).trans (fb16 m))
    (((reg_of hm1 r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  have hkeep : ∀ o, o + 1 ≤ 944 → (o + 1 ≤ 504 + 24 * a ∨ 528 + 24 * a ≤ o) →
      st1.data.dmem.get? (F m + BitVec.ofNat 64 o) = st.data.dmem.get? (F m + BitVec.ofNat 64 o) := fun o ho hoo =>
    f1 _ fun hx => by
      have := hXw _ hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
  have hp112 : ptrAt st1.data.dmem (F m + 104#64) = ptrAt st.data.dmem (F m + 104#64) := by
    unfold PushKit.ptrAt; rw [off2]
    exact f1.word fun j hj hx => by
      have := hXw _ hx
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine .done _ ⟨hpc1, hil, by decide, hfs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b hb => ?_, fun s hs b hb => ?_⟩
  · exact (reg_all hm1 kp (q := .rbp) (by simp)).trans h.rbp
  · exact ((reg_all hm1 kp (q := .rbx) (by simp)).trans h.rbx).trans hp112.symm
  · exact (reg_all hm1 kp (q := .r12) (by simp)).trans h.r12
  · exact (reg_all hm1 kp (q := .r14) (by simp)).trans h.r14
  · exact (reg_all hm1 kp (q := .r15) (by simp)).trans h.r15
  · exact reg_of hm1 cx
  · exact reg_of hm1 ax
  · rw [hkeep (160 + b) (by omega) (.inl (by omega))]
    exact h.pe b hb
  · have hsrc : srcP m t i 1 s = if a = s then flA t i + BitVec.ofNat 64 392 else srcP m t i 0 s := by
      show (if ((flOf m t i).pull.getD 0 (0, .K 0)).1 = s then flA t i + BitVec.ofNat 64 (392 + 32 * 0)
        else srcP m t i 0 s) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he0, Option.getD_some, hA]
    rw [hsrc]
    by_cases hs' : a = s
    · subst hs'
      simp only [↓reduceIte]
      have := NewCall0XCopy.Match.copyX hm1 so (bd := Fb m) (szd := 960) rfl (by omega) (bs := Fb m) (szs := 960)
        rfl hb
      rw [show Fb m + BitVec.ofNat 64 (520 + 24 * a + b) = F m + BitVec.ofNat 64 (504 + 24 * a + b) by
        rw [show 520 + 24 * a + b = (504 + 24 * a + b) + 16 by omega, Fb_add]] at this
      rw [this, show (184 + 32 * 0 + b) = 176 + (8 + b) by omega, ← show E.base 0 = Fb m from rfl,
        hpe _ (by omega), show 384 + (8 + b) = 392 + b by omega, ← off2]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hc0.mapped b hb)
      rw [show (392 : Nat) = 392 + 32 * 0 from rfl, hy]
      rfl
    · simp only [hs', ↓reduceIte]
      rw [hkeep _ (by omega) (by omega)]
      exact h.sl s hs b hb

end

end X86.Pilot.LayoutOf
